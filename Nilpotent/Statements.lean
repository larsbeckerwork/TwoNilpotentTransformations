module

public import Mathlib

/-!
# Statements
-/

@[expose] public section

/-! The main theorems concern the jump count and pointwise convergence. The testing inequality uses the same grid origins at all scales. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace NilpotentActions

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

def ClassLE {G : Type*} [Group G] (d : ℕ) (s : Set G) : Prop :=
  (Subgroup.closure s).lowerCentralSeries d = ⊥

def Preserves (μ : Measure Ω) (T : Equiv.Perm Ω) : Prop :=
  MeasurePreserving T μ μ ∧ MeasurePreserving T.symm μ μ

structure Flow (μ : Measure Ω) where
  act : ℝ → Equiv.Perm Ω
  zero : act 0 = 1
  add : ∀ s t, act (s + t) = act s * act t
  joint : Measurable (fun p : ℝ × Ω => act p.1 p.2)
  mp : ∀ t, Preserves μ (act t)

/-- Touching endpoints are allowed. Strict size and positive endpoints matter. -/
def Jumps {ι : Type*} [LinearOrder ι] [Zero ι] (δ : ℝ) (J : ℕ) (a : ι → ℂ) : Prop :=
  ∃ l r : Fin J → ι, (∀ i, 0 < l i ∧ l i < r i ∧ δ < ‖a (r i) - a (l i)‖) ∧
    ∀ i j, i < j → r i ≤ l j

def disc (U V : Equiv.Perm Ω) (F G : Ω → ℂ) (x : Ω) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, F ((U ^ n) x) * G ((V ^ n) x)

def cont {μ : Measure Ω} (T S : Flow μ) (F G : Ω → ℂ) (x : Ω) (R : ℝ) : ℂ :=
  (R : ℂ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) R, F (T.act t x) * G (S.act t x)

def Admissible (p q : ℝ≥0∞) : Prop := 1 ≤ p ∧ 1 ≤ q ∧ p⁻¹ + q⁻¹ ≤ 1

def Rate (J : ℕ) : ℝ := Real.log (2 + (J : ℝ)) / Real.sqrt J

def UnitInput (μ : Measure Ω) (F : Ω → ℂ) : Prop :=
  AEStronglyMeasurable F μ ∧ ∀ᵐ x ∂μ, ‖F x‖ ≤ 1

def JumpBound {ι : Type*} [LinearOrder ι] [Zero ι] (μ : Measure Ω)
    (a : Ω → ι → ℂ) (C δ : ℝ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → μ.real {x | Jumps δ J (a x)} ≤ C * Rate J

def ConvergesAE {ι : Type*} [Preorder ι] (μ : Measure Ω) (a : Ω → ι → ℂ) : Prop :=
  ∀ᵐ x ∂μ, ∃ z : ℂ, Tendsto (a x) atTop (nhds z)

/-- The constant precedes the probability space and both transformations. -/
def DiscreteJumps : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∀ F G : X → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (disc U V F G) C δ

def DiscreteLimit : Prop :=
  ∀ (d : ℕ) (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
    ∀ (p q : ℝ≥0∞), Admissible p q → ∀ F G : X → ℂ, MemLp F p μ → MemLp G q μ →
    ConvergesAE μ (disc U V F G)

def ContinuousJumps : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T S : Flow μ), ClassLE d (Set.range T.act ∪ Set.range S.act) →
      ∀ F G : X → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (cont T S F G) C δ

def ContinuousLimit : Prop :=
  ∀ (d : ℕ) (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T S : Flow μ), ClassLE d (Set.range T.act ∪ Set.range S.act) →
    ∀ (p q : ℝ≥0∞), Admissible p q → ∀ F G : X → ℂ, MemLp F p μ → MemLp G q μ →
    ConvergesAE μ (cont T S F G)

section Testing

/-- Keep an independent value for d in the sign, and q for the homogeneous dimension. -/
structure Geometry (ν : Type) where
  d : ℕ
  q : ℕ
  vertical : ℕ → Finset ν
  shift : ℤ → ℤ → ν → ν

variable {ν : Type}
abbrev Kernel (ν : Type) := ℤ → ℤ → ν → ℂ
abbrev Triple := ℕ × ℤ × ℤ × ℤ
abbrev Origins := ℤ × ℤ × ℤ

def InBox (A : Geometry ν) (D : ℕ) (F : Kernel ν) : Prop :=
  ∀ x y u, ‖F x y u‖ ≤ 1 ∧ (F x y u ≠ 0 →
    |x| ≤ (D : ℤ) ∧ |y| ≤ (D : ℤ) ∧ u ∈ A.vertical D)

def scale (L kmax k : ℕ) : ℕ := L ^ (kmax + 1 - k)

def grid (γ : Origins) (t : ℕ) (h : Triple) : Origins :=
  (γ.1 + h.2.1 * t, γ.2.1 + h.2.2.1 * t, γ.2.2 + h.2.2.2 * t)

def Allowed (L kmax C₀ : ℕ) (γ : Origins) (h : Triple) : Prop :=
  let t := scale L kmax h.1
  let a := grid γ t h
  h.1 ≤ kmax ∧ |a.1 + a.2.1 + a.2.2| ≤ (C₀ : ℤ) * t

/-- Evaluated only on offsets in [0,t). -/
def sign (d t : ℕ) (i : ℕ) : ℂ :=
  ∏ r ∈ Finset.range d, (-1 : ℂ) ^ (2 ^ (r+1) * i / t)

def form (A : Geometry ν) (D t : ℕ) (a : Origins) (P H S : Kernel ν) : ℂ :=
  (t : ℂ)⁻¹ * ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t, ∑ l ∈ Finset.range t,
    ∑ u ∈ A.vertical D,
      let x := a.1 + (i : ℤ)
      let y := a.2.1 + (j : ℤ)
      let z := a.2.2 + (l : ℤ)
      star (P x z u) * H x y u * S y z (A.shift x y u) *
        sign A.d t i * sign 1 t j * sign 1 t l

def CostLE (A : Geometry ν) (D L kmax C₀ : ℕ) (P S : Kernel ν)
    (H : ℕ → Kernel ν) (b : ℝ) : Prop :=
  ∀ (γ : Origins) (R : Finset Triple), (∀ h ∈ R, Allowed L kmax C₀ γ h) →
    (∑ h ∈ R, ‖form A D (scale L kmax h.1)
      (grid γ (scale L kmax h.1) h) P (H h.1) S‖) ≤ b

def Vary (kmax : ℕ) (H : ℕ → Kernel ν) (J : ℝ) : Prop :=
  ∀ x y u, (∑ k ∈ Finset.range kmax, ‖H (k+1) x y u - H k x y u‖) ≤ 2 * J

open scoped Classical in
def mask (E : Finset (ℤ × ℤ × ν)) (H : Kernel ν) : Kernel ν :=
  fun x y u => if (x,y,u) ∈ E then 0 else H x y u

/-- The testing estimate at a chosen ratio. Natural C₀ and D suffice by rounding upwards. -/
def TestingAt (A : Geometry ν) (L : ℕ) : Prop :=
  ∀ C₀ : ℕ, 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
    ∀ D kmax : ℕ, 1 ≤ D → scale L kmax 0 ≤ D →
    ∀ P S : Kernel ν, InBox A D P → InBox A D S →
    (∀ H : Kernel ν, InBox A D H →
      CostLE A D L kmax C₀ P S (fun _ => H) (C * (D : ℝ)^A.q)) ∧
    (∀ J : ℝ, 1 ≤ J → ∃ E : Finset (ℤ × ℤ × ν),
      (E.card : ℝ) ≤ C * (D : ℝ)^A.q / J ∧
      ∀ H : ℕ → Kernel ν, (∀ k ≤ kmax, InBox A D (H k)) → Vary kmax H J →
        CostLE A D L kmax C₀ P S (fun k => mask E (H k))
          (C * (D : ℝ)^A.q * Real.sqrt J * Real.log (2+J)))

def Testing (A : Geometry ν) : Prop :=
  ∃ n₀ : ℕ, A.d ≤ n₀ ∧ ∀ n ≥ n₀, TestingAt A (2^n)

end Testing
end NilpotentActions
end
