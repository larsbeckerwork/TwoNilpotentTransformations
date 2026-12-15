module

import Lean.Replay
import Lean.Util.Sorry
import Lake.Load.Manifest
-- Load the executable code as well, for invocation with `lean --run`.
meta import Lean.Replay
meta import Lean.Util.Sorry
meta import Lake.Load.Manifest

/-!
# Kernel replay

After `lake build`, run `lake env lean --run scripts/Replay.lean` from the project root.
Pass `Solution` to include the public theorem wrappers, or a module name such as
`Nilpotent.Statements` to check just its dependency closure.

The kernel starts with the installed dependencies in the manifest. Project declarations
are read as data and checked in dependency order, including private proofs.
-/

open Lean

namespace ProjectReplay

private def isProject (name : Name) : Bool :=
  (`Nilpotent).isPrefixOf name || name == `Solution

/-- Use the default Lake layout of this project. Exclude the project build
directory and any extra entries in LEAN_PATH from external module resolution. -/
private def externalPath (manifest : Lake.Manifest) : IO SearchPath := do
  let packages := manifest.packagesDir?.getD (manifest.lakeDir / "packages")
  let mut paths ← getBuiltinSearchPath (← findSysroot)
  for dep in manifest.packages do
    let .git _ rev _ subDir? := dep.src |
      throw <| IO.userError s!"Expected a pinned Git dependency for {dep.name}"
    unless rev.length == 40 do
      throw <| IO.userError s!"Expected a full revision for {dep.name}"
    let root := packages / dep.dirName
    let dir := (subDir?.map (root / ·)).getD root
    paths := (dir / ".lake" / "build" / "lib" / "lean") :: paths
  return paths

/-- The private part contains the full proofs when a file uses Lean's module system. -/
private def readProject (build : System.FilePath) (name : Name) : IO ModuleData := do
  let file := modToFilePath build name "olean"
  unless ← file.pathExists do
    throw <| IO.userError s!"Missing {file}. Build {name} with Lake first."
  let server := OLeanLevel.server.adjustFileName file
  let proofs := OLeanLevel.private.adjustFileName file
  unless (← server.pathExists) && (← proofs.pathExists) do
    throw <| IO.userError s!"Missing private module data for {name}. Build {name} with Lake first."
  let parts ← readModuleDataParts #[file, server, proofs]
  let some (data, _) := parts.back? |
    throw <| IO.userError s!"Empty module data for {name}"
  return data

structure Project where
  imports : Array Import
  modules : Array (Name × ModuleData)

/-- Collect external imports and put project modules in dependency order.
The explicit stack also handles long chains without recursive IO calls. -/
private def collect (build : System.FilePath) (targets : List Name) : IO Project := do
  let mut todo : List (Name × Option ModuleData) := targets.map (·, none)
  let mut active : NameSet := {}
  let mut done : NameSet := {}
  let mut external : NameSet := {}
  let mut imports := #[]
  let mut modules := #[]
  repeat
    let (name, state) :: rest := todo | break
    todo := rest
    if done.contains name then continue
    if let some data := state then
      active := active.erase name
      done := done.insert name
      modules := modules.push (name, data)
      continue
    if active.contains name then
      throw <| IO.userError s!"Cyclic project dependency at {name}"
    active := active.insert name
    let data ← readProject build name
    todo := (name, some data) :: todo
    for dep in data.imports do
      if isProject dep.module then
        todo := (dep.module, none) :: todo
      else if !external.contains dep.module then
        external := external.insert dep.module
        imports := imports.push dep
  return ⟨imports, modules⟩

/-- Distinct modules can generate the same equation theorem. Replay normally
reuses a matching statement. Check each further proof under a fresh name in
a temporary kernel environment so none of these proofs bypass the kernel. -/
private def checkCopy (k : Kernel.Environment) (name : Name) (proof : TheoremVal) : IO Unit := do
  let copy := name ++ `_replayCopy ++ proof.name
  if (k.find? copy).isSome then
    throw <| IO.userError s!"Name already used for repeated theorem {copy}"
  let ci := ConstantInfo.thmInfo { proof with name := copy, all := [copy] }
  discard <| k.replay (({} : Std.HashMap Name ConstantInfo).insert copy ci)

private def checkModule (k : Kernel.Environment) (name : Name) (data : ModuleData) :
    IO (Kernel.Environment × Nat × Nat × Nat) := do
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut copies := #[]
  let mut theorems := 0
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then continue
    if ci.isAxiom || ci.type.hasSorry || (ci.value? true).any (·.hasSorry) then
      throw <| IO.userError s!"Unexpected axiom or placeholder in {name}, declaration {ci.name}"
    if constants.contains ci.name then
      throw <| IO.userError s!"Duplicate declaration {ci.name} in {name}"
    if let some prev := k.find? ci.name then
      match ci, prev with
      | .thmInfo a, .thmInfo b =>
        unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
          throw <| IO.userError s!"Conflicting theorem {ci.name} in {name}"
        copies := copies.push a
      | _, _ => throw <| IO.userError s!"Duplicate declaration {ci.name} in {name}"
    else
      constants := constants.insert ci.name ci
    if ci.isTheorem then theorems := theorems + 1
  let checked ← k.replay constants
  for (decl, ci) in constants do
    unless checked.find? decl == some ci do
      throw <| IO.userError s!"Replayed declaration differs from {name}, declaration {decl}"
  for proof in copies do
    checkCopy checked name proof
  return (checked, constants.size + copies.size, theorems, copies.size)

private def progress (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

private def run (targets : List Name) : IO Unit := do
  let start ← IO.monoMsNow
  let manifest ← Lake.Manifest.load "lake-manifest.json"
  let project ← collect (manifest.lakeDir / "build" / "lib" / "lean") targets
  progress s!"Project modules {project.modules.size}, direct external imports {project.imports.size}."
  searchPathRef.set (← externalPath manifest)
  let base ← importModules project.imports {} (trustLevel := 0) (loadExts := false)
  for name in base.header.moduleNames do
    if isProject name then
      throw <| IO.userError s!"Unexpected project module in external environment: {name}"
  let loaded ← IO.monoMsNow
  progress s!"Loaded {base.header.moduleNames.size} external modules in {loaded - start} ms."
  let mut kernel := base.toKernelEnv
  let mut count := 0
  let mut checked := 0
  let mut theorems := 0
  let mut skipped := 0
  let mut copies := 0
  for (name, data) in project.modules do
    let (next, n, t, c) ← checkModule kernel name data
    kernel := next
    copies := copies + c
    checked := checked + n
    theorems := theorems + t
    skipped := skipped + (data.constants.size - n)
    count := count + 1
    if count % 10 == 0 then
      progress s!"Checked {count}/{project.modules.size} modules and {checked} declarations."
  if checked == 0 then throw <| IO.userError "No project declarations to replay"
  let stop ← IO.monoMsNow
  IO.println s!"The kernel accepted {checked} safe declarations, including {theorems} theorems."
  if copies > 0 then
    IO.println s!"Checked {copies} repeated proofs under fresh names."
  if skipped > 0 then
    IO.println s!"Skipped {skipped} partial or unsafe constants."
  IO.println s!"Replay took {stop - loaded} ms, {stop - start} ms total."

end ProjectReplay

public def main (args : List String) : IO Unit := do
  let targets := if args.isEmpty then [`Nilpotent] else args.map String.toName
  for name in targets do
    unless ProjectReplay.isProject name do
      throw <| IO.userError s!"Expected Solution or a Nilpotent module, got {name}"
  ProjectReplay.run targets
