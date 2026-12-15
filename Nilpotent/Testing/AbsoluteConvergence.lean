module

public import Nilpotent.Main

/-!
# The testing estimate for the full series of triples

The finite estimates use integer box radii and offsets. Rounding these bounds
up preserves the allowed tests. A uniform bound on finite sums of the
nonnegative terms gives summability over the whole set of triples.
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions

/-- The grid condition with a real offset bound. The three integer origins
are fixed across the levels. -/
def RealAllowed (L K : ℕ) (C₀ : ℝ) (γ : Origins) (h : Triple) : Prop :=
  let t := scale L K h.1
  let a := grid γ t h
  h.1 ≤ K ∧ |((a.1+a.2.1+a.2.2 : ℤ) : ℝ)| ≤ C₀ * (t : ℝ)

theorem RealAllowed.ceil {L K : ℕ} {C₀ : ℝ} {γ : Origins} {h : Triple}
    (ha : RealAllowed L K C₀ γ h) : Allowed L K ⌈C₀⌉₊ γ h := by
  let t := scale L K h.1
  let a := grid γ t h
  refine ⟨ha.1,?_⟩
  have he : |((a.1+a.2.1+a.2.2 : ℤ) : ℝ)| ≤ (⌈C₀⌉₊ : ℝ) * (t : ℝ) :=
    ha.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C₀) (Nat.cast_nonneg _))
  change |a.1+a.2.1+a.2.2| ≤ (⌈C₀⌉₊ : ℤ) * (t : ℤ)
  exact_mod_cast he

/-- The sum over all allowed triples and levels, with absolute values
inside the series. The bound is uniform in all three grid origins. -/
def SeriesCostLE {ν : Type} (A : Geometry ν) (D : ℝ) (L K : ℕ) (C₀ : ℝ)
    (P S : Kernel ν) (H : ℕ → Kernel ν) (b : ℝ) : Prop :=
  ∀ γ : Origins,
    let f := fun i : {h : Triple // RealAllowed L K C₀ γ h} =>
      let h := i.val
      let t := scale L K h.1
      ‖form A ⌈D⌉₊ t (grid γ t h) P (H h.1) S‖
    Summable f ∧ (∑' i, f i) ≤ b

theorem seriesCostLE_of_costLE {ν : Type} {A : Geometry ν} {D C₀ : ℝ} {L K : ℕ}
    {P S : Kernel ν} {H : ℕ → Kernel ν} {a b : ℝ}
    (h : CostLE A ⌈D⌉₊ L K ⌈C₀⌉₊ P S H a) (hab : a ≤ b) :
    SeriesCostLE A D L K C₀ P S H b := by
  intro γ f
  let I := {h : Triple // RealAllowed L K C₀ γ h}
  let e : I ↪ Triple := ⟨Subtype.val,Subtype.val_injective⟩
  have hf (i : I) : 0 ≤ f i := norm_nonneg _
  have hs (R : Finset I) : (∑ i ∈ R, f i) ≤ b := by
    have hm (j) (hj : j ∈ R.map e) : Allowed L K ⌈C₀⌉₊ γ j := by
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact i.property.ceil
    have ht := h γ (R.map e) hm
    rw [sum_map] at ht
    exact ht.trans hab
  exact ⟨summable_of_sum_le hf hs,Real.tsum_le_of_sum_le hf hs⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- The vertical radius is measured in the homogeneous gauge. -/
def InRealBox (D : ℝ) (F : Kernel (M.Vertical (R := ℤ))) : Prop :=
  ∀ x y u, ‖F x y u‖ ≤ 1 ∧ (F x y u ≠ 0 →
    |(x : ℝ)| ≤ D ∧ |(y : ℝ)| ≤ D ∧
    ∀ i, |(u.val.coord i : ℝ)| ≤ D ^ M.weight i)

theorem inBox_of_real {D : ℝ} (hD : 0 ≤ D) {F : Kernel (M.Vertical (R := ℤ))}
    (hf : M.InRealBox D F) : InBox M.geometry ⌈D⌉₊ F := by
  intro x y u
  refine ⟨(hf x y u).1,?_⟩
  intro hn
  obtain ⟨hx,hy,hu⟩ := (hf x y u).2 hn
  have h := Nat.le_ceil D
  refine ⟨?_,?_,(M.mem_integerVerticalBox _ _).mpr ?_⟩
  · exact_mod_cast hx.trans h
  · exact_mod_cast hy.trans h
  · intro i
    exact_mod_cast (hu i).trans (pow_le_pow_left₀ hD h (M.weight i))

set_option maxHeartbeats 800000 in
/-- A first kernel supported at radius D makes the form independent
of the choice of any enclosing integer radius. -/
theorem form_eq_of_realBox {D : ℝ} (hD : 0 ≤ D) {R : ℕ} (hR : D ≤ (R : ℝ))
    {P : Kernel (M.Vertical (R := ℤ))} (hp : M.InRealBox D P)
    (t : ℕ) (a : Origins) (H S : Kernel (M.Vertical (R := ℤ))) :
    form M.geometry ⌈D⌉₊ t a P H S = form M.geometry R t a P H S := by
  have hs : M.geometry.vertical ⌈D⌉₊ ⊆ M.geometry.vertical R := by
    intro u hu
    apply (M.mem_integerVerticalBox R u).mpr
    intro i
    exact ((M.mem_integerVerticalBox ⌈D⌉₊ u).mp hu i).trans
      (pow_le_pow_left₀ (by positivity) (Int.ofNat_le.mpr (Nat.ceil_le.mpr hR)) _)
  exact (form_eq_wideForm_of_inBox (H := H) (S := S) (t := t) (a := a)
    (M.inBox_of_real hD hp) hs).trans (form_eq_wideForm M.geometry R t a P H S).symm

/-- The testing estimate with real radii and the full series of allowed triples.
The exceptional set is chosen before the varying tests and the grid origins. -/
theorem testingSeries [M.AxisLaws] [M.BracketLaws] (hd : 2 ≤ d) :
    ∃ n₀ ≥ d, ∀ n ≥ n₀, ∀ C₀ ≥ (1 : ℝ), ∃ C > (0 : ℝ),
    ∀ D ≥ (1 : ℝ), ∀ K : ℕ, (scale (2^n) K 0 : ℝ) ≤ D →
    ∀ P S : Kernel (M.Vertical (R := ℤ)), M.InRealBox D P → M.InRealBox D S →
    (∀ H, M.InRealBox D H →
      SeriesCostLE M.geometry D (2^n) K C₀ P S (fun _ => H)
        (C * D^M.homogeneousDimension)) ∧
    (∀ J ≥ (1 : ℝ), ∃ E : Finset (ℤ × ℤ × M.Vertical (R := ℤ)),
      (E.card : ℝ) ≤ C * D^M.homogeneousDimension / J ∧
      ∀ H : ℕ → Kernel (M.Vertical (R := ℤ)), (∀ k ≤ K, M.InRealBox D (H k)) → Vary K H J →
      SeriesCostLE M.geometry D (2^n) K C₀ P S (fun k => mask E (H k))
        (C * D^M.homogeneousDimension * Real.sqrt J * Real.log (2+J))) := by
  obtain ⟨n₀,hn₀,ht⟩ := M.testing hd
  refine ⟨n₀,hn₀,?_⟩
  intro n hn C₀ hC₀
  have hc : 1 ≤ ⌈C₀⌉₊ := by exact_mod_cast hC₀.trans (Nat.le_ceil C₀)
  obtain ⟨B,hB,h⟩ := ht n hn ⌈C₀⌉₊ hc
  refine ⟨B * (2 : ℝ)^M.homogeneousDimension,by positivity,?_⟩
  intro D hD K hK P S hp hs
  have hD₀ := zero_le_one.trans hD
  obtain ⟨hceil,hvol⟩ := ceil_radius_cost hD M.homogeneousDimension
  have hD' : 1 ≤ ⌈D⌉₊ := by exact_mod_cast hD.trans hceil
  have hK' : scale (2^n) K 0 ≤ ⌈D⌉₊ := by exact_mod_cast hK.trans hceil
  have hb : B * (⌈D⌉₊ : ℝ)^M.geometry.q ≤
      B * (2 : ℝ)^M.homogeneousDimension * D^M.homogeneousDimension := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hvol hB.le
  obtain ⟨hf,hm⟩ := h _ _ hD' hK' P S (M.inBox_of_real hD₀ hp) (M.inBox_of_real hD₀ hs)
  constructor
  · intro H hH
    exact seriesCostLE_of_costLE (hf H (M.inBox_of_real hD₀ hH)) hb
  · intro J hJ
    obtain ⟨E,he,hh⟩ := hm J hJ
    refine ⟨E,he.trans (div_le_div_of_nonneg_right hb (zero_le_one.trans hJ)),?_⟩
    intro H hH hv
    exact seriesCostLE_of_costLE (hh H (fun k hk => M.inBox_of_real hD₀ (hH k hk)) hv)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
        (Real.log_nonneg (by linarith)))

end GradedModel
end NilpotentActions
end
