module

public import Nilpotent.Statements

/-!
# Actions
-/

@[expose] public section

section
namespace NilpotentActions

theorem ClassLE.mono {G : Type*} [Group G] {s t : Set G} {d e : ℕ}
    (h : ClassLE d t) (hst : s ⊆ t) (hde : d ≤ e) : ClassLE e s := by
  unfold ClassLE at h ⊢
  apply le_antisymm _ bot_le
  calc
    (Subgroup.closure s).lowerCentralSeries e ≤
        (Subgroup.closure s).lowerCentralSeries d :=
      (Subgroup.closure s).lowerCentralSeries_antitone hde
    _ ≤ (Subgroup.closure t).lowerCentralSeries d :=
      Subgroup.lowerCentralSeries_mono d (Subgroup.closure_mono hst)
    _ = ⊥ := h

theorem generated_lowerCentralSeries_map {G : Type*} [Group G] (s : Set G) (d : ℕ) :
    ((⊤ : Subgroup (Subgroup.closure s)).lowerCentralSeries d).map
      (Subgroup.closure s).subtype = (Subgroup.closure s).lowerCentralSeries d :=
  Subgroup.top_subtype_lowerCentralSeries (Subgroup.closure s) d

theorem ClassLE.map {G H : Type*} [Group G] [Group H] {s : Set G} {d : ℕ}
    (h : ClassLE d s) (f : G →* H) : ClassLE d (f '' s) := by
  unfold ClassLE at *
  rw [← MonoidHom.map_closure, ← Subgroup.map_lowerCentralSeries, h, Subgroup.map_bot]

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def Preserves.toMeasurableEquiv {μ : Measure Ω} {T : Equiv.Perm Ω} (h : Preserves μ T) :
    Ω ≃ᵐ Ω where
  toEquiv := T
  measurable_toFun := h.1.measurable
  measurable_invFun := h.2.measurable

/-- The group of permutations preserving the measure in both directions. -/
def preservingSubgroup (μ : Measure Ω) : Subgroup (Equiv.Perm Ω) where
  carrier := {T | Preserves μ T}
  one_mem' := ⟨MeasurePreserving.id μ, MeasurePreserving.id μ⟩
  mul_mem' := by
    intro U V hU hV
    exact ⟨hU.1.comp hV.1, hV.2.comp hU.2⟩
  inv_mem' := by
    intro U hU
    exact ⟨hU.2, hU.1⟩

theorem preserves_of_mem_closure {μ : Measure Ω} {s : Set (Equiv.Perm Ω)}
    (h : ∀ T ∈ s, Preserves μ T) {T : Equiv.Perm Ω} (hT : T ∈ Subgroup.closure s) :
    Preserves μ T :=
  ((Subgroup.closure_le (preservingSubgroup μ)).mpr (fun U hU => h U hU) :
    Subgroup.closure s ≤ preservingSubgroup μ) hT

end NilpotentActions
end
