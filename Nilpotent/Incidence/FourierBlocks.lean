module

public import Nilpotent.Incidence.RealKernel
public import Nilpotent.Maximal.FixedInput

/-!
# Fourier blocks
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Fourier

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {q r : ℕ} [NeZero q] [NeZero r]

/-- Pullback on coordinate functions along reduction modulo a divisor. -/
def coordinatePullback (h : q ∣ r) :
    EuclideanSpace ℂ (ι → ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod r) where
  toFun f := WithLp.toLp 2 fun x => f (reduceCoordinates h ι x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinatePullback_inner (h : q ∣ r) (f g : EuclideanSpace ℂ (ι → ZMod q)) :
    (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ⟪coordinatePullback h f, coordinatePullback h g⟫_ℂ =
    (Fintype.card (ι → ZMod q) : ℂ)⁻¹ * ⟪f, g⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  exact normalized_sum_comp_surjective _ (reduceCoordinates_surjective h ι)
    (fun x => star (f x) * g x)

theorem coordinatePullback_energy (h : q ∣ r) (f : EuclideanSpace ℂ (ι → ZMod q)) :
    (Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ‖coordinatePullback h f‖ ^ 2 =
    (Fintype.card (ι → ZMod q) : ℝ)⁻¹ * ‖f‖ ^ 2 := by
  have hi := coordinatePullback_inner h f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  push_cast
  exact hi

theorem coordinatePullback_mode (h : q ∣ r) (a : ι → ZMod q) :
    coordinatePullback h (coordinateModeVector a) = coordinateModeVector (liftFrequency r ∘ a) := by
  ext x
  exact (finiteCoordinateCharacter_lift h a x).symm

theorem coordinatePullback_order (h : q ∣ r) (s : ℕ) :
    (coordinateOrderSpace (ι := ι) (r := q) s) ≤
      (coordinateOrderSpace s).comap (coordinatePullback h) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change coordinatePullback h (coordinateModeVector a) ∈ coordinateOrderSpace s
  rw [coordinatePullback_mode]
  exact Submodule.subset_span ⟨_,(coordinateLift_order h a).trans ha,rfl⟩

set_option maxHeartbeats 800000 in
theorem coordinateFourier_sum (f : EuclideanSpace ℂ (ι → ZMod r)) :
    ∑ a, coordinateOrderCoeff a f • coordinateModeVector a = f := by
  ext x
  let ev : EuclideanSpace ℂ (ι → ZMod r) →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : ι → ZMod r => ℂ) x
  change ev _ = f x
  unfold coordinateOrderCoeff
  simp only [map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply']
  let c := (Fintype.card (ι → ZMod r) : ℂ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast Fintype.card_ne_zero
  change (∑ a : ι → ZMod r, (c⁻¹ * ∑ y, star (finiteCoordinateCharacter a y) * f y) *
    finiteCoordinateCharacter a x) = f x
  calc
    _ = ∑ y, c⁻¹ * (∑ a, finiteCoordinateCharacter a (x-y)) * f y := by
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
      rw [sub_eq_add_neg, finiteCoordinateCharacter_add, coordinateCharacter_neg]
      ring
    _ = f x := by
      have hcard : (r : ℂ) ^ Fintype.card ι = c := by simp [c,ZMod.card]
      simp only [finiteCoordinateCharacter_sum, hcard, sub_eq_zero]
      rw [sum_eq_single x]
      · rw [ite_eq_left rfl, inv_mul_cancel₀ hc, one_mul]
      · intro y _ hy
        rw [ite_eq_right hy.symm, mul_zero, zero_mul]
      · simp

theorem coordinateOrderSpace_inner_zero {s : ℕ} {f : EuclideanSpace ℂ (ι → ZMod r)}
    (hf : f ∈ coordinateOrderSpace s) (a : ι → ZMod r) (ha : addOrderOf a ≠ s) :
    ⟪coordinateModeVector a, f⟫_ℂ = 0 := by
  have h : (coordinateOrderSpace (ι := ι) (r := r) s) ≤
      (innerSL ℂ (coordinateModeVector a)).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    change ⟪coordinateModeVector a, coordinateModeVector b⟫_ℂ = 0
    rw [coordinateModeVector_inner, ite_eq_right (show a ≠ b from fun e => ha (e ▸ hb))]
  exact h hf

/-- The primitive space is orthogonal to the pullbacks from all proper divisors.
When r = 1 the condition on pullbacks is vacuous. -/
theorem coordinateOrderSpace_iff_pullback (f : EuclideanSpace ℂ (ι → ZMod r)) :
    f ∈ coordinateOrderSpace r ↔ ∀ (s : ℕ) [NeZero s] (h : s ∣ r), s ≠ r →
      ∀ g : EuclideanSpace ℂ (ι → ZMod s), ⟪coordinatePullback h g, f⟫_ℂ = 0 := by
  constructor
  · intro hf s _ h hs g
    rw [← coordinateFourier_sum g, map_sum, sum_inner]
    refine sum_eq_zero fun a _ => ?_
    have ha : addOrderOf (liftFrequency r ∘ a) ≠ r := by
      rw [coordinateLift_order h]
      intro e
      exact hs (Nat.dvd_antisymm h (e ▸ coordinate_addOrderOf_dvd a))
    rw [map_smul, inner_smul_left, coordinatePullback_mode,
      coordinateOrderSpace_inner_zero hf _ ha, mul_zero]
  · intro hf
    rw [← coordinateFourier_sum f]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : addOrderOf a = r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,ha,rfl⟩)
    · have h := coordinate_addOrderOf_dvd a
      let : NeZero (addOrderOf a) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne r) h⟩
      obtain ⟨b,_,hb⟩ := order_eq_liftFrequency h a rfl
      have hz := hf _ h ha (coordinateModeVector b)
      rw [coordinatePullback_mode, hb] at hz
      rw [coordinateOrderCoeff, hz, mul_zero, zero_smul]
      exact Submodule.zero_mem _

/-- If the adjoint descends to each divisor, the operator preserves the primitive space. -/
theorem coordinateOrderSpace_of_adjoint
    (T : EuclideanSpace ℂ (ι → ZMod r) →ₗ[ℂ] EuclideanSpace ℂ (κ → ZMod r))
    (hT : ∀ (s : ℕ) [NeZero s] (h : s ∣ r) (g : EuclideanSpace ℂ (κ → ZMod s)),
      ∃ u : EuclideanSpace ℂ (ι → ZMod s), T.adjoint (coordinatePullback h g) =
        coordinatePullback h u)
    {f : EuclideanSpace ℂ (ι → ZMod r)} (hf : f ∈ coordinateOrderSpace r) :
    T f ∈ coordinateOrderSpace r := by
  rw [coordinateOrderSpace_iff_pullback] at hf ⊢
  intro s _ h hs g
  obtain ⟨u,hu⟩ := hT s h g
  rw [← LinearMap.adjoint_inner_left, hu]
  exact hf s h hs u

end Fourier

-- Match the coordinate enumeration in the Fourier projections before specializing
-- its index type to the horizontal coordinate and the vertical indices.
local instance (priority := high) rowDecidableEq (ι : Type*) : DecidableEq (Option ι) :=
  fun _ _ => Classical.propDecidable _

section Rows

variable {ι : Type*} [Fintype ι] {q r : ℕ} [NeZero q] [NeZero r]

/-- In both row charts the free horizontal variable has index none. -/
def residueRow (x : ZMod r) (u : ι → ZMod r) : Option ι → ZMod r :=
  fun j => Option.casesOn j x u

theorem residueRow_sum (f : (Option ι → ZMod r) → ℂ) :
    ∑ a, f a = ∑ x, ∑ u, f (residueRow x u) := by
  let e : (Option ι → ZMod r) ≃ ZMod r × (ι → ZMod r) :=
    Equiv.piOptionEquivProd (β := fun _ => ZMod r)
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] [NeZero q] [NeZero r] in
theorem residueRow_reduce (h : q ∣ r) (x : ZMod r) (u : ι → ZMod r) :
    reduceCoordinates h (Option ι) (residueRow x u) =
      residueRow (ZMod.castHom h (ZMod q) x) (reduceCoordinates h ι u) := by
  funext j
  cases j <;> rfl

abbrev ResidueRowSpace (ι : Type*) [Fintype ι] (r : ℕ) [NeZero r] :=
  EuclideanSpace ℂ (Option ι → ZMod r)

def incidenceAverage (κ : ZMod r → ZMod r → Equiv.Perm (ι → ZMod r)) :
    ResidueRowSpace ι r →ₗ[ℂ] ResidueRowSpace ι r where
  toFun f := WithLp.toLp 2 fun z =>
    (r : ℂ)⁻¹ * ∑ y, f (residueRow y (κ (z none) y (z ∘ some)))
  map_add' f g := by
    ext z
    simp [sum_add_distrib,mul_add]
  map_smul' c f := by
    ext z
    simp [← mul_sum, mul_left_comm]

theorem incidenceAverage_apply (κ : ZMod r → ZMod r → Equiv.Perm (ι → ZMod r))
    (f : ResidueRowSpace ι r) (x : ZMod r) (u : ι → ZMod r) :
    incidenceAverage κ f (residueRow x u) =
      (r : ℂ)⁻¹ * ∑ y, f (residueRow y (κ x y u)) := rfl

theorem incidenceAverage_adjoint (κ : ZMod r → ZMod r → Equiv.Perm (ι → ZMod r)) :
    (incidenceAverage κ).adjoint = incidenceAverage (fun y x => (κ x y).symm) := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro g f
  rw [PiLp.inner_apply, PiLp.inner_apply, residueRow_sum, residueRow_sum]
  simp only [RCLike.inner_apply',starRingEnd_apply,incidenceAverage_apply]
  have h := rowSample_adjoint (r : ℝ) 1 κ (fun _ _ _ => 1)
    (fun y v => f (residueRow y v)) (fun x u => g (residueRow x u))
  simpa only [rowSample,rowSampleTranspose,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_one,one_mul] using h.symm

theorem incidenceAverage_pair (κ : ZMod r → ZMod r → Equiv.Perm (ι → ZMod r))
    (g f : ResidueRowSpace ι r) :
    ⟪incidenceAverage (fun y x => (κ x y).symm) g,f⟫_ℂ = ⟪g,incidenceAverage κ f⟫_ℂ := by
  rw [← incidenceAverage_adjoint, LinearMap.adjoint_inner_left]

theorem incidenceAverage_reduce (h : q ∣ r)
    (K : ZMod r → ZMod r → Equiv.Perm (ι → ZMod r))
    (k : ZMod q → ZMod q → Equiv.Perm (ι → ZMod q))
    (hk : ∀ x y u, reduceCoordinates h ι (K x y u) =
      k (ZMod.castHom h (ZMod q) x) (ZMod.castHom h (ZMod q) y) (reduceCoordinates h ι u))
    (f : ResidueRowSpace ι q) :
    incidenceAverage K (coordinatePullback h f) = coordinatePullback h (incidenceAverage k f) := by
  ext z
  let φ := ZMod.castHom h (ZMod q)
  let F (y : ZMod q) := f (residueRow y (k (φ (z none)) y (reduceCoordinates h ι (z ∘ some))))
  change (r : ℂ)⁻¹ * (∑ y, f (reduceCoordinates h (Option ι)
    (residueRow y (K (z none) y (z ∘ some))))) = (q : ℂ)⁻¹ * ∑ y, F y
  simp only [residueRow_reduce, hk]
  have H := normalized_sum_comp_surjective φ.toAddMonoidHom (ZMod.castHom_surjective h) F
  rw [ZMod.card, ZMod.card] at H
  exact H

theorem incidenceAverage_adjoint_reduce (h : q ∣ r)
    (K : ZMod r → ZMod r → Equiv.Perm (ι → ZMod r))
    (k : ZMod q → ZMod q → Equiv.Perm (ι → ZMod q))
    (hk : ∀ x y u, reduceCoordinates h ι (K x y u) =
      k (ZMod.castHom h (ZMod q) x) (ZMod.castHom h (ZMod q) y) (reduceCoordinates h ι u))
    (f : ResidueRowSpace ι q) :
    (incidenceAverage K).adjoint (coordinatePullback h f) =
      coordinatePullback h ((incidenceAverage k).adjoint f) := by
  rw [incidenceAverage_adjoint, incidenceAverage_adjoint]
  refine incidenceAverage_reduce _ _ _ ?_ _
  intro y x v
  apply (k (ZMod.castHom h (ZMod q) x) (ZMod.castHom h (ZMod q) y)).injective
  rw [← hk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Rows

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {q r : ℕ}

local instance (priority := high) rowVerticalDecidableEq : DecidableEq M.verticalIndices :=
  fun _ _ => Classical.propDecidable _

/-- The non-horizontal coordinates of a vertical group element modulo r. -/
def residueVerticalCoordinates (r : ℕ) :
    (M.verticalIndices → ZMod r) ≃ M.Vertical (R := ZMod r) where
  toFun a := ⟨⟨fun i => if h : i ≠ M.xIndex ∧ i ≠ M.yIndex then a ⟨i,h⟩ else 0⟩, by
    change Multiplicative.ofAdd
      ((if h : M.xIndex ≠ M.xIndex ∧ M.xIndex ≠ M.yIndex then a ⟨M.xIndex,h⟩ else 0),
       (if h : M.yIndex ≠ M.xIndex ∧ M.yIndex ≠ M.yIndex then a ⟨M.yIndex,h⟩ else 0)) = 1
    simp⟩
  invFun u i := u.val.coord i.val
  left_inv a := by
    funext i
    exact dite_eq_left i.property
  right_inv u := by
    apply Subtype.ext
    ext i
    have hu : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) :=
      congrArg Multiplicative.toAdd u.property
    by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · exact dite_eq_left hi
    · simp only [not_and_or,not_not] at hi
      rcases hi with rfl | rfl
      · simpa using (congrArg Prod.fst hu).symm
      · simpa using (congrArg Prod.snd hu).symm

def residueShift (x y : ZMod r) : Equiv.Perm (M.verticalIndices → ZMod r) :=
  (M.residueVerticalCoordinates r).trans
    ((M.verticalShift (x,y)).trans (M.residueVerticalCoordinates r).symm)

theorem verticalShift_natural {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : R) (u : M.Vertical (R := R)) :
    M.verticalCoefficientHom φ (M.verticalShift (x,y) u) =
      M.verticalShift (φ x,φ y) (M.verticalCoefficientHom φ u) := by
  apply Subtype.ext
  change M.coefficientHom φ ((M.rowSwitchFactor (x,y)).val*u.val) =
    (M.rowSwitchFactor (φ x,φ y)).val*M.coefficientHom φ u.val
  rw [map_mul,M.rowSwitchFactor_val,M.rowSwitchFactor_val,map_mul,map_inv,map_mul,map_mul]
  change (M.coeffMap φ (M.xAxis x)*M.coeffMap φ (M.yAxis y))⁻¹*
    (M.coeffMap φ (M.yAxis y)*M.coeffMap φ (M.xAxis x))*_ = _
  rw [M.coeffMap_coordinateAxis,M.coeffMap_coordinateAxis]

theorem residueShift_reduce (h : q ∣ r) (x y : ZMod r) (u : M.verticalIndices → ZMod r) :
    reduceCoordinates h M.verticalIndices (M.residueShift x y u) =
      M.residueShift (ZMod.castHom h (ZMod q) x) (ZMod.castHom h (ZMod q) y)
        (reduceCoordinates h M.verticalIndices u) := by
  let φ := ZMod.castHom h (ZMod q)
  let U := M.residueVerticalCoordinates r
  let V := M.residueVerticalCoordinates q
  have hU : M.verticalCoefficientHom φ (U u) = V (reduceCoordinates h M.verticalIndices u) := by
    apply V.symm.injective
    rw [Equiv.symm_apply_apply]
    exact congrArg (reduceCoordinates h M.verticalIndices) (U.symm_apply_apply u)
  change V.symm (M.verticalCoefficientHom φ (M.verticalShift (x,y) (U u))) =
    V.symm (M.verticalShift (φ x,φ y) (V (reduceCoordinates h M.verticalIndices u)))
  rw [M.verticalShift_natural, hU]

variable [Fintype M.verticalIndices] [NeZero q] [NeZero r]

/-- Hᵣ in the local rows, with uniform probability in the averaged variable. -/
def finiteIncidence (r : ℕ) [NeZero r] :
    ResidueRowSpace M.verticalIndices r →ₗ[ℂ] ResidueRowSpace M.verticalIndices r :=
  incidenceAverage M.residueShift

theorem finiteIncidence_apply (f : ResidueRowSpace M.verticalIndices r) (x : ZMod r)
    (u : M.verticalIndices → ZMod r) :
    M.finiteIncidence r f (residueRow x u) =
      (r : ℂ)⁻¹ * ∑ y, f (residueRow y (M.residueShift x y u)) := rfl

theorem finiteIncidence_adjoint (r : ℕ) [NeZero r] :
    (M.finiteIncidence r).adjoint =
      incidenceAverage (r := r) (fun y x => (M.residueShift x y).symm) := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro g f
  exact incidenceAverage_pair M.residueShift g f

theorem finiteIncidence_adjoint_apply (g : ResidueRowSpace M.verticalIndices r) (y : ZMod r)
    (v : M.verticalIndices → ZMod r) :
    (M.finiteIncidence r).adjoint g (residueRow y v) =
      (r : ℂ)⁻¹ * ∑ x, g (residueRow x ((M.residueShift x y).symm v)) := by
  rw [M.finiteIncidence_adjoint]
  rfl

theorem finiteIncidence_reduce (h : q ∣ r) (f : ResidueRowSpace M.verticalIndices q) :
    M.finiteIncidence r (coordinatePullback h f) =
      coordinatePullback h (M.finiteIncidence q f) :=
  incidenceAverage_reduce h _ _ (M.residueShift_reduce h) f

theorem finiteIncidence_adjoint_reduce (h : q ∣ r) (f : ResidueRowSpace M.verticalIndices q) :
    (M.finiteIncidence r).adjoint (coordinatePullback h f) =
      coordinatePullback h ((M.finiteIncidence q).adjoint f) := by
  rw [M.finiteIncidence_adjoint, M.finiteIncidence_adjoint]
  refine incidenceAverage_reduce _ _ _ ?_ _
  intro y x v
  apply (M.residueShift (ZMod.castHom h (ZMod q) x) (ZMod.castHom h (ZMod q) y)).injective
  rw [← M.residueShift_reduce, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem incidence_order_primitive {f : ResidueRowSpace M.verticalIndices r}
    (hf : f ∈ coordinateOrderSpace r) : M.finiteIncidence r f ∈ coordinateOrderSpace r := by
  rw [coordinateOrderSpace_iff_pullback] at hf ⊢
  intro s _ h hs g
  rw [← LinearMap.adjoint_inner_left, M.finiteIncidence_adjoint_reduce]
  exact hf s h hs _

/-- Incidence preserves each character order,
including after both vertices have been lifted to a common multiple. -/
theorem incidence_order (s : ℕ) {f : ResidueRowSpace M.verticalIndices r}
    (hf : f ∈ coordinateOrderSpace s) : M.finiteIncidence r f ∈ coordinateOrderSpace s := by
  suffices (coordinateOrderSpace s) ≤ (coordinateOrderSpace s).comap (M.finiteIncidence r) from
    this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change M.finiteIncidence r (coordinateModeVector a) ∈ coordinateOrderSpace s
  have h : s ∣ r := ha ▸ coordinate_addOrderOf_dvd a
  let : NeZero s := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne r) h⟩
  obtain ⟨b,hb,he⟩ := order_eq_liftFrequency h a ha
  rw [← he, ← coordinatePullback_mode h, M.finiteIncidence_reduce]
  have hm : coordinateModeVector b ∈ coordinateOrderSpace s :=
    Submodule.subset_span ⟨b,hb,rfl⟩
  exact coordinatePullback_order h s (M.incidence_order_primitive hm)

def incidenceFourierEntry (a b : Option M.verticalIndices → ZMod r) : ℂ :=
  coordinateOrderCoeff a (M.finiteIncidence r (coordinateModeVector b))

/-- The matrix entry is the uniform average over the edges (x,y,u). -/
theorem incidenceFourierEntry_formula (a b : Option M.verticalIndices → ZMod r) :
    M.incidenceFourierEntry a b =
    (Fintype.card (Option M.verticalIndices → ZMod r) : ℂ)⁻¹ * (r : ℂ)⁻¹ *
      ∑ x, ∑ u, ∑ y, star (finiteCoordinateCharacter a (residueRow x u)) *
        finiteCoordinateCharacter b (residueRow y (M.residueShift x y u)) := by
  rw [incidenceFourierEntry, coordinateOrderCoeff, PiLp.inner_apply, residueRow_sum, mul_assoc]
  simp only [RCLike.inner_apply',starRingEnd_apply,M.finiteIncidence_apply]
  change _ * (∑ x, ∑ u, star (finiteCoordinateCharacter a (residueRow x u)) *
    ((r : ℂ)⁻¹ * ∑ y, finiteCoordinateCharacter b (residueRow y (M.residueShift x y u)))) = _
  apply congrArg ((Fintype.card (Option M.verticalIndices → ZMod r) : ℂ)⁻¹ * ·)
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum, mul_left_comm]

theorem incidenceFourierEntry_reduce (h : q ∣ r) (a b : Option M.verticalIndices → ZMod q) :
    M.incidenceFourierEntry (liftFrequency r ∘ a) (liftFrequency r ∘ b) = M.incidenceFourierEntry a b := by
  unfold incidenceFourierEntry coordinateOrderCoeff
  rw [← coordinatePullback_mode h, ← coordinatePullback_mode h, M.finiteIncidence_reduce,
    coordinatePullback_inner]

theorem incidenceFourierEntry_zero (a b : Option M.verticalIndices → ZMod r)
    (hne : addOrderOf a ≠ addOrderOf b) : M.incidenceFourierEntry a b = 0 := by
  have hm : coordinateModeVector b ∈ coordinateOrderSpace (addOrderOf b) :=
    Submodule.subset_span ⟨b,rfl,rfl⟩
  rw [incidenceFourierEntry, coordinateOrderCoeff,
    coordinateOrderSpace_inner_zero (M.incidence_order _ hm) a hne, mul_zero]

theorem incidenceFourierEntry_lcm_zero (a : Option M.verticalIndices → ZMod q)
    (b : Option M.verticalIndices → ZMod r) (ha : addOrderOf a = q)
    (hb : addOrderOf b = r) (hne : q ≠ r) :
    letI : NeZero (Nat.lcm q r) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne r)⟩
    M.incidenceFourierEntry (liftFrequency (Nat.lcm q r) ∘ a) (liftFrequency (Nat.lcm q r) ∘ b) = 0 := by
  let : NeZero (Nat.lcm q r) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne r)⟩
  apply M.incidenceFourierEntry_zero
  rw [coordinateLift_order (Nat.dvd_lcm_left q r), coordinateLift_order (Nat.dvd_lcm_right q r),
    ha, hb]
  exact hne

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Fibers

variable {T G : Type*} [Fintype T] [Fintype G] {q : ℕ} [NeZero q] (e : ZMod q × T ≃ G)

/-- The second component of e⁻¹ is held fixed on the fiber. -/
def finiteFiberLift : EuclideanSpace ℂ T →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun x => f (e.symm x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] [Fintype G] [NeZero q] in
theorem finiteFiberLift_apply (f : EuclideanSpace ℂ T) (x : ZMod q) (t : T) :
    finiteFiberLift e f (e (x,t)) = f t := by
  change f (e.symm (e (x,t))).2 = _
  rw [e.symm_apply_apply]

def finiteFiberMean (F : EuclideanSpace ℂ G) : EuclideanSpace ℂ T :=
  WithLp.toLp 2 fun t => (q : ℂ)⁻¹ * ∑ x, F (e (x,t))

omit [Fintype T] [Fintype G] in
theorem finiteFiberMean_lift (f : EuclideanSpace ℂ T) :
    finiteFiberMean e (finiteFiberLift e f) = f := by
  ext t
  change (q : ℂ)⁻¹ * ∑ x, finiteFiberLift e f (e (x,t)) = _
  simp only [finiteFiberLift_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne q) _

theorem finiteFiberLift_energy (f : EuclideanSpace ℂ T) :
    ‖finiteFiberLift e f‖ ^ 2 = (q : ℝ) * ‖f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← e.sum_comp (fun x => ‖finiteFiberLift e f x‖ ^ 2),Fintype.sum_prod_type]
  simp only [finiteFiberLift_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem finiteFiberLift_isometry (f : EuclideanSpace ℂ T) :
    (Fintype.card G : ℝ)⁻¹ * ‖finiteFiberLift e f‖ ^ 2 =
      (Fintype.card T : ℝ)⁻¹ * ‖f‖ ^ 2 := by
  rw [finiteFiberLift_energy, ← Fintype.card_congr e, Fintype.card_prod, ZMod.card,
    Nat.cast_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne q)]

theorem finiteFiberMean_pair (F : EuclideanSpace ℂ G) (f : EuclideanSpace ℂ T) :
    ⟪F,finiteFiberLift e f⟫_ℂ = (q : ℂ) * ⟪finiteFiberMean e F,f⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← e.sum_comp (fun z => ⟪F z,finiteFiberLift e f z⟫_ℂ),
    Fintype.sum_prod_type,sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [finiteFiberLift_apply,RCLike.inner_apply']
  change _ = (q : ℂ) * ((starRingEnd ℂ) ((q : ℂ)⁻¹ * ∑ x, F (e (x,t))) * f t)
  rw [map_mul,map_inv₀,map_natCast,map_sum,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast NeZero.ne q),one_mul,sum_mul]

/-- With uniform probability on both spaces the adjoint averages over
the omitted variable. -/
theorem finiteFiberMean_adjoint (F : EuclideanSpace ℂ G) (f : EuclideanSpace ℂ T) :
    (Fintype.card G : ℂ)⁻¹ * ⟪F,finiteFiberLift e f⟫_ℂ =
      (Fintype.card T : ℂ)⁻¹ * ⟪finiteFiberMean e F,f⟫_ℂ := by
  rw [finiteFiberMean_pair, ← Fintype.card_congr e, Fintype.card_prod, ZMod.card,
    Nat.cast_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne q)]

end Fibers

section Reduction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r q : ℕ} [NeZero r] [NeZero q]
  (e : ZMod r × (ι → ZMod r) ≃ (κ → ZMod r))

omit [Fintype ι] [Fintype κ] [NeZero r] [NeZero q] in
theorem finiteFiberLift_reduce (h : q ∣ r)
    (d : ZMod q × (ι → ZMod q) ≃ (κ → ZMod q))
    (hd : ∀ x t, reduceCoordinates h κ (e (x,t)) =
      d (ZMod.castHom h (ZMod q) x,reduceCoordinates h ι t))
    (f : EuclideanSpace ℂ (ι → ZMod q)) :
    finiteFiberLift e (coordinatePullback h f) = coordinatePullback h (finiteFiberLift d f) := by
  ext z
  obtain ⟨⟨x,t⟩,rfl⟩ := e.surjective z
  rw [finiteFiberLift_apply]
  change f (reduceCoordinates h ι t) = finiteFiberLift d f (reduceCoordinates h κ (e (x,t)))
  rw [hd,finiteFiberLift_apply]

omit [Fintype ι] [Fintype κ] in
theorem finiteFiberMean_reduce (h : q ∣ r)
    (d : ZMod q × (ι → ZMod q) ≃ (κ → ZMod q))
    (hd : ∀ x t, reduceCoordinates h κ (e (x,t)) =
      d (ZMod.castHom h (ZMod q) x,reduceCoordinates h ι t))
    (F : EuclideanSpace ℂ (κ → ZMod q)) :
    finiteFiberMean e (coordinatePullback h F) = coordinatePullback h (finiteFiberMean d F) := by
  ext t
  change (r : ℂ)⁻¹ * (∑ x, F (reduceCoordinates h κ (e (x,t)))) =
    (q : ℂ)⁻¹ * ∑ x, F (d (x,reduceCoordinates h ι t))
  simp only [hd]
  have hs := normalized_sum_comp_surjective (ZMod.castHom h (ZMod q)).toAddMonoidHom
    (ZMod.castHom_surjective h) (fun x => F (d (x,reduceCoordinates h ι t)))
  rw [ZMod.card, ZMod.card] at hs
  exact hs

theorem finiteFiberLift_primitive
    (hd : ∀ s : ℕ, ∀ h : s ∣ r, ∃ d : ZMod s × (ι → ZMod s) ≃ (κ → ZMod s),
      ∀ x t, reduceCoordinates h κ (e (x,t)) =
        d (ZMod.castHom h (ZMod s) x,reduceCoordinates h ι t))
    {f : EuclideanSpace ℂ (ι → ZMod r)} (hf : f ∈ coordinateOrderSpace r) :
    finiteFiberLift e f ∈ coordinateOrderSpace r := by
  rw [coordinateOrderSpace_iff_pullback] at hf ⊢
  intro s _ h hs g
  obtain ⟨d,he⟩ := hd s h
  rw [finiteFiberMean_pair,finiteFiberMean_reduce e h d he,hf s h hs,mul_zero]

end Reduction

namespace GradedModel

attribute [local instance high] rowDecidableEq rowVerticalDecidableEq
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {q r : ℕ}

def residueRowSplit (q : ℕ) :
    (Option M.verticalIndices → ZMod q) ≃ (ZMod q × M.Vertical (R := ZMod q)) :=
  (Equiv.piOptionEquivProd (β := fun _ => ZMod q)).trans
    (Equiv.prodCongr (Equiv.refl _) (M.residueVerticalCoordinates q))

/-- For the first chart e(y,(x,u)) = Y_y X_x u.
For the second chart e(x,(y,v)) = X_x Y_y v. -/
def finiteRowChart (first : Bool) (q : ℕ) :
    ZMod q × (Option M.verticalIndices → ZMod q) ≃ M.Point (ZMod q) :=
  let e := (Equiv.prodCongr (Equiv.refl (ZMod q)) (M.residueRowSplit q)).trans
    (Equiv.prodAssoc _ _ _).symm
  if first then e.trans ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans M.rowYX)
  else e.trans M.rowXY

def finiteCoordChart (first : Bool) (q : ℕ) :
    ZMod q × (Option M.verticalIndices → ZMod q) ≃ (M.Index → ZMod q) :=
  (M.finiteRowChart first q).trans ⟨Point.coord,fun z => ⟨z⟩,fun _ => rfl,fun _ => rfl⟩

theorem residueVertical_reduce (h : q ∣ r) (u : M.verticalIndices → ZMod r) :
    M.verticalCoefficientHom (ZMod.castHom h (ZMod q)) (M.residueVerticalCoordinates r u) =
      M.residueVerticalCoordinates q (reduceCoordinates h M.verticalIndices u) := by
  apply (M.residueVerticalCoordinates q).symm.injective
  rw [Equiv.symm_apply_apply]
  exact congrArg (reduceCoordinates h M.verticalIndices)
    ((M.residueVerticalCoordinates r).symm_apply_apply u)

theorem finiteCoordChart_reduce [M.AxisLaws] (first : Bool) (h : q ∣ r)
    (x : ZMod r) (t : Option M.verticalIndices → ZMod r) :
    reduceCoordinates h M.Index (M.finiteCoordChart first r (x,t)) =
      M.finiteCoordChart first q
        (ZMod.castHom h (ZMod q) x,reduceCoordinates h (Option M.verticalIndices) t) := by
  let φ := ZMod.castHom h (ZMod q)
  obtain ⟨⟨y,u⟩,rfl⟩ := (Equiv.piOptionEquivProd (β := fun _ : Option M.verticalIndices => ZMod r)).symm.surjective t
  change reduceCoordinates h M.Index (M.finiteCoordChart first r (x,residueRow y u)) =
    M.finiteCoordChart first q (φ x,reduceCoordinates h (Option M.verticalIndices) (residueRow y u))
  rw [residueRow_reduce]
  have hV : M.coefficientHom φ (M.residueVerticalCoordinates r u).val =
      (M.residueVerticalCoordinates q (reduceCoordinates h M.verticalIndices u)).val :=
    congrArg Subtype.val (M.residueVertical_reduce h u)
  cases first
  · change (M.coefficientHom φ (M.xAxis x*M.yAxis y*(M.residueVerticalCoordinates r u).val)).coord =
      (M.xAxis (φ x)*M.yAxis (φ y)*(M.residueVerticalCoordinates q (reduceCoordinates h M.verticalIndices u)).val).coord
    rw [map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis,hV]
  · change (M.coefficientHom φ (M.yAxis x*M.xAxis y*(M.residueVerticalCoordinates r u).val)).coord =
      (M.yAxis (φ x)*M.xAxis (φ y)*(M.residueVerticalCoordinates q (reduceCoordinates h M.verticalIndices u)).val).coord
    rw [map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis,hV]

variable [M.AxisLaws]

theorem finiteRowChart_step (a b x y : ZMod q) (v : M.verticalIndices → ZMod q) :
    M.horizontalPoint a b * M.finiteRowChart false q (x,residueRow y v) =
      M.finiteRowChart true q (b+y,residueRow (a+x) ((M.residueShift (a+x) y).symm v)) := by
  let V := M.residueVerticalCoordinates q
  have hU : V ((M.residueShift (a+x) y).symm v) = (M.rowSwitchFactor (a+x,y))⁻¹ * V v :=
    V.apply_symm_apply ((M.rowSwitchFactor (a+x,y))⁻¹ * V v)
  change M.yAxis b * M.xAxis a * (M.xAxis x * M.yAxis y * (V v).val) =
    M.yAxis (b+y) * M.xAxis (a+x) * (V ((M.residueShift (a+x) y).symm v)).val
  rw [hU,Subgroup.coe_mul,Subgroup.coe_inv,M.rowSwitchFactor_val]
  change _ = M.yAxis (b+y) * M.xAxis (a+x) *
    (((M.xAxis (a+x) * M.yAxis y)⁻¹ * (M.yAxis y * M.xAxis (a+x)))⁻¹ * (V v).val)
  rw [M.xAxis_add,M.yAxis_add]
  group

attribute [local instance] GradedModel.finiteIndex
variable [Fintype M.verticalIndices] [NeZero q]
local instance rowPeriodFintype : Fintype (M.Point (ZMod q)) := M.periodFintype

theorem finiteRowLift_primitive (first : Bool) {f : ResidueRowSpace M.verticalIndices q}
    (hf : f ∈ coordinateOrderSpace q) :
    finiteFiberLift (M.finiteCoordChart first q) f ∈ coordinateOrderSpace q :=
  finiteFiberLift_primitive _ (fun s h => ⟨M.finiteCoordChart first s,
    M.finiteCoordChart_reduce first h⟩) hf

theorem finiteRowLift_projection (first : Bool) {f : ResidueRowSpace M.verticalIndices q}
    (hf : f ∈ coordinateOrderSpace q) :
    M.finiteOrderProjectionOperator q (finiteFiberLift (M.finiteRowChart first q) f) =
      finiteFiberLift (M.finiteRowChart first q) f := by
  ext x
  rw [finiteOrderProjectionOperator,finiteLeftSampleOperator_apply,
    M.orderProjection_sample q (dvd_refl q),M.orderProjection_coordinates]
  change coordinateOrderProjection q (finiteFiberLift (M.finiteCoordChart first q) f) x.coord = _
  rw [coordinateOrderProjection_isProjection,
    Submodule.starProjection_eq_self_iff.mpr (M.finiteRowLift_primitive first hf)]
  rfl

/-- The average of the first lift is independent of the omitted x coordinate
in the second chart. Hence it is itself a second lift. -/
theorem finiteIncidence_lift (f : ResidueRowSpace M.verticalIndices q) :
    finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹)
      M.finiteHorizontalDensity (finiteFiberLift (M.finiteRowChart true q) f) =
      finiteFiberLift (M.finiteRowChart false q) ((M.finiteIncidence q).adjoint f) := by
  ext z
  obtain ⟨⟨x,t⟩,rfl⟩ := (M.finiteRowChart false q).surjective z
  obtain ⟨⟨y,v⟩,rfl⟩ := (Equiv.piOptionEquivProd (β := fun _ : Option M.verticalIndices => ZMod q)).symm.surjective t
  rw [finiteLeftSampleOperator_apply,M.finiteHorizontalSample,finiteFiberLift_apply]
  let F (u : ZMod q) := f (residueRow u ((M.residueShift u y).symm v))
  change (q : ℂ)^(-2 : ℤ) * (∑ ab : ZMod q × ZMod q,
    finiteFiberLift (M.finiteRowChart true q) f (M.horizontalPoint ab.1 ab.2 *
      M.finiteRowChart false q (x,residueRow y v))) =
    (M.finiteIncidence q).adjoint f (residueRow y v)
  rw [M.finiteIncidence_adjoint_apply,Fintype.sum_prod_type]
  simp only [M.finiteRowChart_step,finiteFiberLift_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  change (q : ℂ)^(-2 : ℤ) * (∑ a, (q : ℂ)*F (a+x)) = (q : ℂ)⁻¹ * ∑ u, F u
  have hF : (∑ a, F (a+x)) = ∑ u, F u := Equiv.sum_comp (Equiv.addRight x) F
  rw [← mul_sum,hF,_root_.zpow_neg,zpow_ofNat]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

/-- With probability measures on the group
and row spaces, the second lift's adjoint compresses the average to H*. -/
theorem finite_incidence_compress (f : ResidueRowSpace M.verticalIndices q) :
    finiteFiberMean (M.finiteRowChart false q)
      (finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹)
        M.finiteHorizontalDensity (finiteFiberLift (M.finiteRowChart true q) f)) =
      (M.finiteIncidence q).adjoint f := by
  rw [M.finiteIncidence_lift,finiteFiberMean_lift]

theorem finiteIncidence_lift_order {f : ResidueRowSpace M.verticalIndices q}
    (hf : f ∈ coordinateOrderSpace q) :
    finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹)
      (M.horizontalOrderDensity q) (finiteFiberLift (M.finiteRowChart true q) f) =
      finiteFiberLift (M.finiteRowChart false q) ((M.finiteIncidence q).adjoint f) := by
  let c := (Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹
  have hT : finiteLeftSampleOperator c (M.finiteHorizontalDensity (r := q)) * M.finiteOrderProjectionOperator q =
      finiteLeftSampleOperator c (M.horizontalOrderDensity q) := by
    rw [finiteOrderProjectionOperator,finiteLeftSampleOperator_mul]
    rfl
  rw [← hT,mul_apply_eq_comp,M.finiteRowLift_projection true hf,M.finiteIncidence_lift]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ContDiff InnerProductSpace
namespace NilpotentActions

section Primitive

variable {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]

abbrev PrimitiveLabel (ι : Type*) (q : ℕ) := {a : ι → ZMod q // addOrderOf a = q}

def primitiveSynthesis (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) :
    EuclideanSpace ℂ (ι → ZMod q) :=
  ∑ i, v i • coordinateModeVector i.val

theorem primitiveSynthesis_mem (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) :
    primitiveSynthesis v ∈ coordinateOrderSpace q :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i.val,i.property,rfl⟩)

theorem primitiveSynthesis_energy (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) :
    ‖primitiveSynthesis v‖ ^ 2 = (Fintype.card (ι → ZMod q) : ℝ) * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.norm_sq_eq, mul_sum]
  unfold primitiveSynthesis
  rw [sum_inner,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_sum,sum_eq_single i]
  · rw [inner_smul_right,coordinateModeVector_inner,ite_eq_left rfl,← mul_assoc,
      mul_comm _ (v i), Complex.mul_conj]
    change (↑(Complex.normSq (v i)) * (Fintype.card (ι → ZMod q) : ℂ)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.natCast_re,Complex.normSq_eq_norm_sq,mul_comm]
  · intro j _ hj
    rw [inner_smul_right,coordinateModeVector_inner,
      ite_eq_right (show i.val ≠ j.val from fun h => hj (Subtype.ext h.symm)),mul_zero]
  · simp

def primitiveMatrix (T : EuclideanSpace ℂ (ι → ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod q)) :
    Matrix (PrimitiveLabel ι q) (PrimitiveLabel ι q) ℂ :=
  fun i j => coordinateOrderCoeff i.val (T (coordinateModeVector j.val))

theorem primitiveMatrix_synthesis
    (T : EuclideanSpace ℂ (ι → ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod q))
    (hT : ∀ f ∈ coordinateOrderSpace q, T f ∈ coordinateOrderSpace q)
    (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) :
    primitiveSynthesis (blockMatrixOperator (primitiveMatrix T) v) = T (primitiveSynthesis v) := by
  have hP : coordinateOrderProjection q (T (primitiveSynthesis v)) = T (primitiveSynthesis v) := by
    rw [coordinateOrderProjection_isProjection,
      Submodule.starProjection_eq_self_iff.mpr (hT _ (primitiveSynthesis_mem v))]
  refine Eq.trans ?_ hP
  unfold coordinateOrderProjection
  rw [← sum_subtype_eq_sum_filter,subtype_univ]
  unfold primitiveSynthesis
  refine sum_congr rfl fun i _ => ?_
  change (∑ j, primitiveMatrix T i j * v j) • coordinateModeVector i.val = _
  congr 1
  simp only [primitiveMatrix,coordinateOrderCoeff,map_sum,map_smul,inner_sum,
    inner_smul_right,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem primitiveMatrix_norm
    (T : EuclideanSpace ℂ (ι → ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod q))
    (hT : ∀ f ∈ coordinateOrderSpace q, T f ∈ coordinateOrderSpace q)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ f ∈ coordinateOrderSpace q, ‖T f‖ ≤ B * ‖f‖) :
    ‖blockMatrixOperator (primitiveMatrix T)‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h _ (primitiveSynthesis_mem v)) 2
  rw [← primitiveMatrix_synthesis T hT, primitiveSynthesis_energy,mul_pow,primitiveSynthesis_energy,
    mul_left_comm (B ^ 2)] at h₂
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card (ι → ZMod q) : ℝ))).mp h₂

end Primitive

attribute [local instance high] rowDecidableEq GradedModel.rowVerticalDecidableEq

theorem residueRow_energy {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (f : ResidueRowSpace ι q) :
    ‖f‖ ^ 2 = ∑ x, ∑ u, ‖f (residueRow x u)‖ ^ 2 := by
  let e : (Option ι → ZMod q) ≃ ZMod q × (ι → ZMod q) :=
    Equiv.piOptionEquivProd (β := fun _ => ZMod q)
  rw [EuclideanSpace.norm_sq_eq,← e.symm.sum_comp (fun z => ‖f z‖ ^ 2),Fintype.sum_prod_type]
  rfl

theorem incidenceAverage_contraction {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (κ : ZMod q → ZMod q → Equiv.Perm (ι → ZMod q)) (f : ResidueRowSpace ι q) :
    ‖incidenceAverage κ f‖ ≤ ‖f‖ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc : (Fintype.card (ZMod q) : ℝ) ≤ q := by rw [ZMod.card]
  have h := rowSample_energy q hq κ (fun _ _ _ => 1) (by intros; norm_num) hc hc
    (fun x u => f (residueRow x u))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [residueRow_energy,residueRow_energy]
  simpa only [rowSample,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_one,one_mul,incidenceAverage_apply] using h

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [Fintype M.verticalIndices]
  {q : ℕ} [NeZero q]
attribute [local instance] rowPeriodFintype

def finiteIncidenceBlock (q : ℕ) [NeZero q] :
    EuclideanSpace ℂ (PrimitiveLabel (Option M.verticalIndices) q) →L[ℂ]
      EuclideanSpace ℂ (PrimitiveLabel (Option M.verticalIndices) q) :=
  blockMatrixOperator (primitiveMatrix (M.finiteIncidence q))

theorem finiteIncidenceBlock_apply (v : EuclideanSpace ℂ (PrimitiveLabel (Option M.verticalIndices) q))
    (i : PrimitiveLabel (Option M.verticalIndices) q) :
    M.finiteIncidenceBlock q v i = ∑ j, M.incidenceFourierEntry i.val j.val * v j := rfl

theorem finiteIncidenceBlock_contraction (q : ℕ) [NeZero q] :
    ‖M.finiteIncidenceBlock q‖ ≤ 1 := by
  apply primitiveMatrix_norm _ (fun _ hf => M.incidence_order_primitive hf) zero_le_one
  intro f _
  rw [one_mul]
  exact incidenceAverage_contraction M.residueShift f

variable [M.AxisLaws]

/-- The two lifts multiply counting square norms by the same factor q. -/
theorem finiteIncidence_adjoint_bound {f : ResidueRowSpace M.verticalIndices q}
    (hf : f ∈ coordinateOrderSpace q) :
    ‖(M.finiteIncidence q).adjoint f‖ ≤ M.horizontalQuotientNorm q q * ‖f‖ := by
  let T := finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹)
    (M.horizontalOrderDensity (r := q) q)
  let L := finiteFiberLift (M.finiteRowChart true q)
  have h : ‖T (L f)‖ ≤ M.horizontalQuotientNorm q q * ‖L f‖ :=
    T.toContinuousLinearMap.le_opNorm _
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold T L at h₂
  rw [M.finiteIncidence_lift_order hf,finiteFiberLift_energy,mul_pow,finiteFiberLift_energy,
    mul_left_comm (M.horizontalQuotientNorm q q ^ 2)] at h₂
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hT : 0 ≤ M.horizontalQuotientNorm q q := norm_nonneg T.toContinuousLinearMap
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg _))).mp
  rw [mul_pow]
  exact (mul_le_mul_iff_right₀ hq).mp h₂

theorem finiteIncidence_bound {f : ResidueRowSpace M.verticalIndices q}
    (hf : f ∈ coordinateOrderSpace q) :
    ‖M.finiteIncidence q f‖ ≤ M.horizontalQuotientNorm q q * ‖f‖ := by
  have hT : 0 ≤ M.horizontalQuotientNorm q q := by
    unfold horizontalQuotientNorm finiteEuclideanOperatorNorm
    exact norm_nonneg _
  by_cases hz : M.finiteIncidence q f = 0
  · rw [hz,norm_zero]
    exact mul_nonneg hT (norm_nonneg _)
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
  calc
    _ = ‖⟪M.finiteIncidence q f,M.finiteIncidence q f⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _),sq]
    _ = ‖⟪(M.finiteIncidence q).adjoint (M.finiteIncidence q f),f⟫_ℂ‖ := by
      rw [LinearMap.adjoint_inner_left]
    _ ≤ _ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_left_comm ‖M.finiteIncidence q f‖,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (M.finiteIncidence_adjoint_bound (M.incidence_order_primitive hf)) (norm_nonneg _)

theorem finiteIncidenceBlock_bound (q : ℕ) [NeZero q] :
    ‖M.finiteIncidenceBlock q‖ ≤ M.horizontalQuotientNorm q q := by
  apply primitiveMatrix_norm _ (fun _ hf => M.incidence_order_primitive hf) _ (fun _ hf =>
    M.finiteIncidence_bound hf)
  unfold horizontalQuotientNorm finiteEuclideanOperatorNorm
  exact norm_nonneg _

/-- The block norm is at most one at all
orders and decays with the exponent from the finite horizontal estimate. -/
theorem finite_block_decay [M.BracketLaws] (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ q : ℕ, ∀ [NeZero q],
      ‖M.finiteIncidenceBlock q‖ ≤ 1 ∧ ‖M.finiteIncidenceBlock q‖ ≤ C * (q : ℝ)^(-c) := by
  obtain ⟨c,hc,C,hC,hT⟩ := M.horizontalFinite ψ hd hψ h0 hB hs
  exact ⟨c,hc,C,hC,fun q _ => ⟨M.finiteIncidenceBlock_contraction q,
    (M.finiteIncidenceBlock_bound q).trans (hT (dvd_refl q))⟩⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace NilpotentActions

/-- The label comprises one interval on the horizontal axis and one on each
vertical axis. -/
abbrev RealCellIndex (ι : Type*) (J : ℕ) := Fin J × (ι → Fin J)

theorem card_realCellIndex (ι : Type*) [Fintype ι] [DecidableEq ι] (J : ℕ) :
    Fintype.card (RealCellIndex ι J) = J^(Fintype.card ι+1) := by
  simp [RealCellIndex,pow_succ']

def verticalCellInterval (B J : ℕ) (i : Fin J) : Set ℝ :=
  Ico (2*B*horizontalKnot J i-B) (2*B*horizontalKnot J (i.val+1)-B)

theorem verticalCellInterval_iff {B J : ℕ} (hB : 0 < B) (i : Fin J) (x : ℝ) :
    x ∈ verticalCellInterval B J i ↔ (x+B)/(2*B) ∈ signCell J i := by
  have h : 0 < 2*(B:ℝ) := by positivity
  rw [verticalCellInterval,signCell,mem_Ico,mem_Ico,le_div_iff₀ h,div_lt_iff₀ h]
  rw [mul_comm _ (horizontalKnot J i),mul_comm _ (horizontalKnot J (i.val+1))]
  exact and_congr sub_le_iff_le_add lt_sub_iff_add_lt

theorem verticalCellInterval_subset {B J : ℕ} (hB : 0 < B) (i : Fin J) :
    verticalCellInterval B J i ⊆ Ico (-(B:ℝ)) B := by
  intro x hx
  have h : 0 < 2*(B:ℝ) := by positivity
  have hs := signCell_subset i.isLt ((verticalCellInterval_iff hB i x).mp hx)
  have h₀ := (le_div_iff₀ h).mp hs.1
  have h₁ := (div_lt_iff₀ h).mp hs.2
  exact ⟨by linarith,by linarith⟩

theorem verticalCellInterval_unique {B J : ℕ} (hB : 0 < B) (hJ : 0 < J) {x : ℝ}
    (hx : x ∈ Ico (-(B:ℝ)) B) : ∃! i : Fin J, x ∈ verticalCellInterval B J i := by
  have h : 0 < 2*(B:ℝ) := by positivity
  have h' : (x+B)/(2*B) ∈ Ico (0:ℝ) 1 :=
    ⟨(le_div_iff₀ h).mpr (by linarith [hx.1]),(div_lt_iff₀ h).mpr (by linarith [hx.2])⟩
  obtain ⟨hi,hxi⟩ := signCellIndex_mem hJ h'
  refine ⟨⟨_,hi⟩,(verticalCellInterval_iff hB _ _).mpr hxi,?_⟩
  intro j hj
  exact Fin.ext (signCellIndex_eq hJ ((verticalCellInterval_iff hB j x).mp hj)).symm

theorem signCell_length (J i : ℕ) :
    horizontalKnot J (i+1)-horizontalKnot J i = (J:ℝ)⁻¹ := by
  unfold horizontalKnot
  push_cast
  ring

theorem verticalCellInterval_volume (B J : ℕ) (i : Fin J) :
    volume (verticalCellInterval B J i) = ENNReal.ofReal (2*B*(J:ℝ)⁻¹) := by
  rw [verticalCellInterval,Real.volume_Ico,sub_sub_sub_cancel_right,← mul_sub,signCell_length]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d)

abbrev CellIndex (J : ℕ) := RealCellIndex M.verticalIndices J

def incidenceCell (B J : ℕ) (i : M.CellIndex J) : Set M.RealIncidenceRow :=
  signCell J i.1 ×ˢ Set.pi univ (fun k => verticalCellInterval B J (i.2 k))

theorem incidenceCell_measurable (B J : ℕ) (i : M.CellIndex J) :
    MeasurableSet (M.incidenceCell B J i) := by
  let := M.finiteIndex
  exact measurableSet_Ico.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

theorem incidenceCell_subset {B : ℕ} (hB : 0 < B) {J : ℕ} (i : M.CellIndex J) :
    M.incidenceCell B J i ⊆ M.incidenceWindowSet B := by
  intro p hp
  exact ⟨signCell_subset i.1.isLt hp.1,fun k hk => verticalCellInterval_subset hB _ (hp.2 k hk)⟩

theorem incidenceCell_unique {B J : ℕ} (hB : 0 < B) (hJ : 0 < J)
    {p : M.RealIncidenceRow} (hp : p ∈ M.incidenceWindowSet B) :
    ∃! i, p ∈ M.incidenceCell B J i := by
  obtain ⟨hi,hxi⟩ := signCellIndex_mem hJ hp.1
  have hv (k : M.verticalIndices) := verticalCellInterval_unique hB hJ (hp.2 k (mem_univ _))
  choose j hj hj' using hv
  refine ⟨(⟨_,hi⟩,j),⟨hxi,fun k _ => hj k⟩,?_⟩
  intro l hl
  exact Prod.ext (Fin.ext (signCellIndex_eq hJ hl.1).symm)
    (funext fun k => hj' k _ (hl.2 k (mem_univ _)))

theorem incidenceCell_probability {B J : ℕ} (hB : 0 < B) (hJ : 0 < J) (i : M.CellIndex J) :
    letI := M.finiteIndex
    (M.incidenceProbability B).real (M.incidenceCell B J i) =
      (Fintype.card (M.CellIndex J) : ℝ)⁻¹ := by
  let := M.finiteIndex
  have h₀ : incidenceHorizontal (signCell J i.1) = ENNReal.ofReal (J:ℝ)⁻¹ := by
    rw [incidenceHorizontal,Measure.restrict_apply (show MeasurableSet (signCell J i.1) from measurableSet_Ico),
      inter_eq_left.mpr (signCell_subset i.1.isLt),signCell,Real.volume_Ico,signCell_length]
  rw [Measure.real,incidenceProbability,Measure.restrict_apply (M.incidenceCell_measurable _ _ _),
    inter_eq_left.mpr (M.incidenceCell_subset hB i),incidenceRowVolume,incidenceCell,
    Measure.prod_prod,h₀,incidenceVertical,smul_apply,smul_eq_mul,
    M.incidenceCube_volume,volume_pi_pi,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  simp only [verticalCellInterval_volume,Finset.prod_const,Finset.card_univ,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (J:ℝ)⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*B*(J:ℝ)⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*(B:ℝ))^Fintype.card M.verticalIndices)]
  have hc : Fintype.card (M.CellIndex J) = J^(Fintype.card M.verticalIndices+1) :=
    card_realCellIndex M.verticalIndices J
  rw [hc,Nat.cast_pow,pow_succ,mul_pow (2*(B:ℝ))]
  field_simp
  rw [← mul_pow,one_div,inv_mul_cancel₀ (by positivity),one_pow]

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) {B J : ℕ}
local instance cellIndexFintype : Fintype M.Index := M.finiteIndex

theorem cellIndex_card_pos (hJ : 0 < J) : 0 < Fintype.card (M.CellIndex J) := by
  have hc : Fintype.card (M.CellIndex J) = J^(Fintype.card M.verticalIndices+1) :=
    card_realCellIndex M.verticalIndices J
  rw [hc]
  positivity

/-- An indicator divided by the square root of the cell probability. -/
def cellBasis (B J : ℕ) (i : M.CellIndex J) : M.RealIncidenceRow → ℂ :=
  (M.incidenceCell B J i).indicator (fun _ => (Real.sqrt (Fintype.card (M.CellIndex J)) : ℂ))

def cellFunction (B J : ℕ) (w : M.CellIndex J → ℂ) : M.RealIncidenceRow → ℂ :=
  ∑ i, w i • M.cellBasis B J i

theorem cellBasis_memLp (hB : 0 < B) (i : M.CellIndex J) :
    MemLp (M.cellBasis B J i) 2 (M.incidenceProbability B) := by
  let := M.incidenceProbability_isProbability hB
  exact (memLp_const _).indicator (M.incidenceCell_measurable B J i).nullMeasurableSet

theorem cellFunction_memLp (hB : 0 < B) (w : M.CellIndex J → ℂ) :
    MemLp (M.cellFunction B J w) 2 (M.incidenceProbability B) :=
  memLp_finsetSum' _ fun i _ => (M.cellBasis_memLp hB i).const_smul (w i)

theorem cellFunction_apply (hB : 0 < B) (hJ : 0 < J) (w : M.CellIndex J → ℂ)
    {i : M.CellIndex J} {p : M.RealIncidenceRow} (hp : p ∈ M.incidenceCell B J i) :
    M.cellFunction B J w p = w i * (Real.sqrt (Fintype.card (M.CellIndex J)) : ℂ) := by
  have hu := M.incidenceCell_unique hB hJ (M.incidenceCell_subset hB i hp)
  rw [cellFunction,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [Pi.smul_apply,cellBasis,indicator_of_mem hp,smul_eq_mul]
  · intro j _ hji
    have hn : p ∉ M.incidenceCell B J j := fun hj => hji (hu.unique hj hp)
    rw [Pi.smul_apply,cellBasis,indicator_of_notMem hn,smul_zero]
  · simp

theorem cellFunction_off (hB : 0 < B) (w : M.CellIndex J → ℂ)
    {p : M.RealIncidenceRow} (hp : p ∉ M.incidenceWindowSet B) : M.cellFunction B J w p = 0 := by
  rw [cellFunction,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hn : p ∉ M.incidenceCell B J i := fun hi => hp (M.incidenceCell_subset hB i hi)
  rw [Pi.smul_apply,cellBasis,indicator_of_notMem hn,smul_zero]

theorem cellFunction_norm_sq (hB : 0 < B) (hJ : 0 < J) (w : M.CellIndex J → ℂ)
    (p : M.RealIncidenceRow) :
    ‖M.cellFunction B J w p‖^2 = ∑ i, (M.incidenceCell B J i).indicator
      (fun _ => ‖w i‖^2 * (Fintype.card (M.CellIndex J) : ℝ)) p := by
  by_cases hp : p ∈ M.incidenceWindowSet B
  · obtain ⟨i,hi,hu⟩ := M.incidenceCell_unique hB hJ hp
    rw [M.cellFunction_apply hB hJ w hi,Finset.sum_eq_single i]
    · rw [indicator_of_mem hi,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
    · exact fun j _ hji => indicator_of_notMem (fun hj => hji (hu j hj)) _
    · simp
  · rw [M.cellFunction_off hB w hp,norm_zero,zero_pow two_ne_zero]
    exact (Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun hi => hp (M.incidenceCell_subset hB i hi)) _).symm

/-- The normalized indicator map sends the Euclidean norm to the probability
\(L^2\) norm. -/
theorem cellFunction_isometry (hB : 0 < B) (hJ : 0 < J)
    (w : EuclideanSpace ℂ (M.CellIndex J)) :
    (eLpNorm (M.cellFunction B J w) 2 (M.incidenceProbability B)).toReal = ‖w‖ := by
  let := M.incidenceProbability_isProbability hB
  have hn : 0 < (Fintype.card (M.CellIndex J) : ℝ) := by exact_mod_cast M.cellIndex_card_pos hJ
  rw [eLpNorm_two_real (M.cellFunction_memLp hB w),← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,M.cellFunction_norm_sq hB hJ]
  rw [integral_finsetSum]
  · have hs : (∑ i, ∫ p, (M.incidenceCell B J i).indicator
        (fun _ => ‖w i‖^2 * (Fintype.card (M.CellIndex J) : ℝ)) p ∂M.incidenceProbability B) =
        ‖w‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator_const _ (M.incidenceCell_measurable _ _ _),
        M.incidenceCell_probability hB hJ i,smul_eq_mul]
      field_simp
    rw [hs,Real.sqrt_sq (norm_nonneg _)]
  · intro i _
    exact (integrable_const _).indicator (M.incidenceCell_measurable _ _ _)

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Matrix
namespace NilpotentActions

def cellMean (D : Type*) [Fintype D] : Matrix D D ℂ := fun _ _ => (Fintype.card D : ℂ)⁻¹

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {B J : ℕ}
local instance incidenceCellFintype : Fintype M.Index := M.finiteIndex

def cellMatrix (B J : ℕ) : Matrix (M.CellIndex J) (M.CellIndex J) ℂ :=
  fun i j => M.incidencePairing B (M.cellBasis B J i) (M.cellBasis B J j)

def cellOperator (B J : ℕ) :
    EuclideanSpace ℂ (M.CellIndex J) →L[ℂ] EuclideanSpace ℂ (M.CellIndex J) :=
  blockMatrixOperator (M.cellMatrix B J)

theorem cellOperator_apply (B J : ℕ) (v : EuclideanSpace ℂ (M.CellIndex J)) (i : M.CellIndex J) :
    M.cellOperator B J v i = ∑ j, M.cellMatrix B J i j * v j := rfl

/-- The edge measure contains the factor given by the reciprocal volume
of the vertical cube. The two normalization factors give the cell count. -/
theorem cellMatrix_entry (hB : M.IsIncidenceRadius B) (i j : M.CellIndex J) :
    M.cellMatrix B J i j = (Fintype.card (M.CellIndex J) : ℂ) *
      ∫ p, (M.incidenceCell B J i).indicator (fun _ => (1:ℂ)) (M.incidenceLeft p) *
        (M.incidenceWeight p : ℂ) *
        (M.incidenceCell B J j).indicator (fun _ => (1:ℂ)) (M.incidenceRight p)
        ∂M.incidenceEdges B := by
  rw [cellMatrix,incidencePairing,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  have he : M.incidenceIntegrand B (M.cellBasis B J i) (M.cellBasis B J j) p =
      star (M.cellBasis B J i (M.incidenceLeft p)) * (M.incidenceWeight p : ℂ) *
        M.cellBasis B J j (M.incidenceRight p) := M.incidenceIntegrand_apply hB _ _ _ _ _
  rw [he]
  have hs : (Real.sqrt (Fintype.card (M.CellIndex J)) : ℂ)^2 = Fintype.card (M.CellIndex J) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  by_cases hi : M.incidenceLeft p ∈ M.incidenceCell B J i <;>
    by_cases hj : M.incidenceRight p ∈ M.incidenceCell B J j <;>
    simp only [cellBasis,indicator,hi,hj,ite_true,ite_false,star_zero,Complex.star_def,
      Complex.conj_ofReal,one_mul,mul_one,zero_mul,mul_zero]
  linear_combination (M.incidenceWeight p : ℂ) * hs

theorem incidencePairing_congr_window {f g f' g' : M.RealIncidenceRow → ℂ}
    (hf : EqOn f f' (M.incidenceWindowSet B)) (hg : EqOn g g' (M.incidenceWindowSet B)) :
    M.incidencePairing B f g = M.incidencePairing B f' g' := by
  have hind {a b : M.RealIncidenceRow → ℂ} (h : EqOn a b (M.incidenceWindowSet B)) :
      M.extendIncidence B a = M.extendIncidence B b := by
    funext p
    by_cases hp : p ∈ M.incidenceWindowSet B
    · simp [extendIncidence,hp,h hp]
    · simp [extendIncidence,hp]
  unfold incidencePairing incidenceIntegrand
  rw [hind hf,hind hg]

variable [M.AxisLaws]

theorem incidencePairing_sum_left {ι : Type*} (hB : M.IsIncidenceRadius B)
    (s : Finset ι) {f : ι → M.RealIncidenceRow → ℂ} {g : M.RealIncidenceRow → ℂ}
    (hf : ∀ i, MemLp (f i) 2 (M.incidenceProbability B))
    (hg : MemLp g 2 (M.incidenceProbability B)) :
    M.incidencePairing B (∑ i ∈ s, f i) g = ∑ i ∈ s, M.incidencePairing B (f i) g := by
  induction s using Finset.induction_on with
  | empty => simp [incidencePairing,incidenceIntegrand,extendIncidence]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      M.incidencePairing_add_left hB (hf i) (memLp_finsetSum' s fun j _ => hf j) hg,ih]

theorem incidencePairing_sum_right {ι : Type*} (hB : M.IsIncidenceRadius B)
    (s : Finset ι) {f : M.RealIncidenceRow → ℂ} {g : ι → M.RealIncidenceRow → ℂ}
    (hf : MemLp f 2 (M.incidenceProbability B))
    (hg : ∀ j, MemLp (g j) 2 (M.incidenceProbability B)) :
    M.incidencePairing B f (∑ j ∈ s, g j) = ∑ j ∈ s, M.incidencePairing B f (g j) := by
  induction s using Finset.induction_on with
  | empty => simp [incidencePairing,incidenceIntegrand,extendIncidence]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,
      M.incidencePairing_add_right hB hf (hg j) (memLp_finsetSum' s fun i _ => hg i),ih]

theorem cellOperator_pairing (hB : M.IsIncidenceRadius B)
    (w v : EuclideanSpace ℂ (M.CellIndex J)) :
    ⟪w,M.cellOperator B J v⟫_ℂ = M.incidencePairing B (M.cellFunction B J w) (M.cellFunction B J v) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',cellOperator_apply,Finset.mul_sum]
  rw [cellFunction,M.incidencePairing_sum_left hB _
    (fun i => (M.cellBasis_memLp hB.1 i).const_smul (w i)) (M.cellFunction_memLp hB.1 v)]
  apply Finset.sum_congr rfl
  intro i _
  rw [cellFunction,M.incidencePairing_sum_right hB _
    ((M.cellBasis_memLp hB.1 i).const_smul (w i))
    (fun j => (M.cellBasis_memLp hB.1 j).const_smul (v j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [M.incidencePairing_smul hB]
  change star (w i) * (M.cellMatrix B J i j * v j) = star (w i) * v j * M.cellMatrix B J i j
  ring

theorem cellOperator_bound (hB : M.IsIncidenceRadius B) (hJ : 0 < J)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ C) :
    ‖M.cellOperator B J‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have h := (M.incidencePairing_bound hC hw
    (M.cellFunction_memLp hB.1 (M.cellOperator B J v)) (M.cellFunction_memLp hB.1 v)).2
  rw [← M.cellOperator_pairing hB,M.cellFunction_isometry hB.1 hJ,
    M.cellFunction_isometry hB.1 hJ,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_norm,sq,mul_comm C,mul_assoc] at h
  rcases (norm_nonneg (M.cellOperator B J v)).eq_or_lt with he|hp
  · rw [← he]; positivity
  · exact (mul_le_mul_iff_right₀ hp).mp h

omit [M.ProductLaws] [M.AxisLaws] in
theorem cellBasis_sum (hB : 0 < B) (hJ : 0 < J) :
    EqOn (∑ i, M.cellBasis B J i)
      ((Real.sqrt (Fintype.card (M.CellIndex J)) : ℂ) • (1 : M.RealIncidenceRow → ℂ))
      (M.incidenceWindowSet B) := by
  intro p hp
  obtain ⟨i,hi,_⟩ := M.incidenceCell_unique hB hJ hp
  simpa [cellFunction] using M.cellFunction_apply hB hJ 1 hi

theorem cellMatrix_sum_left (hB : M.IsIncidenceRadius B) (hJ : 0 < J) (j : M.CellIndex J) :
    ∑ i, M.cellMatrix B J i j = 0 := by
  unfold cellMatrix
  rw [← M.incidencePairing_sum_left hB _ (M.cellBasis_memLp hB.1) (M.cellBasis_memLp hB.1 j)]
  rw [M.incidencePairing_congr_window (M.cellBasis_sum hB.1 hJ) (show EqOn (M.cellBasis B J j) (M.cellBasis B J j) _ from fun _ _ => rfl)]
  simpa [M.incidencePairing_one_left hB (M.cellBasis_memLp hB.1 j)] using
    M.incidencePairing_smul hB 1 (M.cellBasis B J j)
      (Real.sqrt (Fintype.card (M.CellIndex J)) : ℂ) 1

theorem cellMatrix_sum_right (hB : M.IsIncidenceRadius B) (hJ : 0 < J) (i : M.CellIndex J) :
    ∑ j, M.cellMatrix B J i j = 0 := by
  unfold cellMatrix
  rw [← M.incidencePairing_sum_right hB _ (M.cellBasis_memLp hB.1 i) (M.cellBasis_memLp hB.1)]
  rw [M.incidencePairing_congr_window (show EqOn (M.cellBasis B J i) (M.cellBasis B J i) _ from fun _ _ => rfl) (M.cellBasis_sum hB.1 hJ)]
  simpa [M.incidencePairing_one_right hB (M.cellBasis_memLp hB.1 i)] using
    M.incidencePairing_smul hB (M.cellBasis B J i) 1 1
      (Real.sqrt (Fintype.card (M.CellIndex J)) : ℂ)

theorem cellMatrix_mean_zero (hB : M.IsIncidenceRadius B) (hJ : 0 < J) :
    cellMean (M.CellIndex J) * M.cellMatrix B J = 0 ∧
    M.cellMatrix B J * cellMean (M.CellIndex J) = 0 := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply,cellMean,← Finset.mul_sum,M.cellMatrix_sum_left hB hJ,mul_zero,
      Matrix.zero_apply]
  · ext i j
    simp only [Matrix.mul_apply,cellMean,← Finset.sum_mul,M.cellMatrix_sum_right hB hJ,zero_mul,
      Matrix.zero_apply]

theorem cellMatrix_one (hB : M.IsIncidenceRadius B) : M.cellMatrix B 1 = 0 := by
  ext i j
  have h := M.cellMatrix_sum_right hB (by decide : 0 < 1) i
  rw [Finset.sum_eq_single j] at h
  · exact h
  · exact fun k _ hkj => False.elim (hkj (Subsingleton.elim _ _))
  · simp

/-- The cell operator is uniformly bounded for all positive resolutions.
Removing the constant input and output modes leaves its matrix unchanged. -/
theorem cellIncidence (hB : M.IsIncidenceRadius B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ℕ, 0 < J →
      ‖M.cellOperator B J‖ ≤ C ∧
      M.cellMatrix B J = (1 - cellMean (M.CellIndex J)) * M.cellMatrix B J *
        (1 - cellMean (M.CellIndex J)) := by
  obtain ⟨C,hC,hw⟩ := M.incidenceCutoff_bounded
  refine ⟨C,hC,fun J hJ => ⟨M.cellOperator_bound hB hJ hC hw,?_⟩⟩
  obtain ⟨hL,hR⟩ := M.cellMatrix_mean_zero hB hJ
  rw [sub_mul,one_mul,hL,sub_zero,mul_sub,mul_one,hR,sub_zero]

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Blocks

variable {E I : Type*} {D : I → Type*} [Fintype E] [Fintype I] [∀ i, Fintype (D i)]
  (e : (Σ i, D i) ≃ E)

def blockSlice (v : EuclideanSpace ℂ E) (i : I) : EuclideanSpace ℂ (D i) :=
  WithLp.toLp 2 fun j => v (e ⟨i,j⟩)

theorem blockSlice_inner (w v : EuclideanSpace ℂ E) :
    ⟪w,v⟫_ℂ = ∑ i, ⟪blockSlice e w i,blockSlice e v i⟫_ℂ := by
  rw [PiLp.inner_apply,← e.sum_comp (fun z => ⟪w z,v z⟫_ℂ),Fintype.sum_sigma]
  rfl

theorem blockSlice_energy (v : EuclideanSpace ℂ E) :
    ‖v‖^2 = ∑ i, ‖blockSlice e v i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← e.sum_comp (fun z => ‖v z‖^2),Fintype.sum_sigma]
  simp only [EuclideanSpace.norm_sq_eq,blockSlice]

variable (T : ∀ i, EuclideanSpace ℂ (D i) →L[ℂ] EuclideanSpace ℂ (D i))

def alongBlocks : EuclideanSpace ℂ E →L[ℂ] EuclideanSpace ℂ E :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun z => T (e.symm z).1 (blockSlice e v (e.symm z).1) (e.symm z).2
    map_add' v w := by
      have h (i : I) : blockSlice e (v+w) i = blockSlice e v i + blockSlice e w i := rfl
      ext z
      simp only [h,map_add,PiLp.add_apply]
    map_smul' c v := by
      have h (i : I) : blockSlice e (c • v) i = c • blockSlice e v i := rfl
      ext z
      simp only [h,map_smul,RingHom.id_apply,PiLp.smul_apply]
  }

omit [Fintype I] [∀ i, Fintype (D i)] in
theorem blockSlice_alongBlocks (v : EuclideanSpace ℂ E) (i : I) :
    blockSlice e (alongBlocks e T v) i = T i (blockSlice e v i) := by
  ext j
  change (fun z : Σ k, D k => T z.1 (blockSlice e v z.1) z.2) (e.symm (e ⟨i,j⟩)) = _
  rw [e.symm_apply_apply]

theorem alongBlocks_bound {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖T i‖ ≤ C) :
    ‖alongBlocks e T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,blockSlice_energy e,blockSlice_energy e v,mul_sum]
  apply sum_le_sum
  intro i _
  rw [blockSlice_alongBlocks,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (h i) _) _

theorem alongBlocks_adjoint :
    (alongBlocks e T).adjoint = alongBlocks e (fun i => (T i).adjoint) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,blockSlice_inner e,blockSlice_inner e v]
  simp only [blockSlice_alongBlocks,ContinuousLinearMap.adjoint_inner_right]

omit [Fintype I] [∀ i, Fintype (D i)] in
theorem alongBlocks_comp (S : ∀ i, EuclideanSpace ℂ (D i) →L[ℂ] EuclideanSpace ℂ (D i)) :
    alongBlocks e T ∘L alongBlocks e S = alongBlocks e (fun i => T i ∘L S i) := by
  apply ContinuousLinearMap.ext
  intro v
  ext z
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
  change blockSlice e (alongBlocks e T (alongBlocks e S v)) i j =
    blockSlice e (alongBlocks e (fun k => T k ∘L S k) v) i j
  simp only [blockSlice_alongBlocks,ContinuousLinearMap.comp_apply]

omit [Fintype I] [∀ i, Fintype (D i)] in
theorem alongBlocks_one : alongBlocks e (fun _ => 1) = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  ext z
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
  change blockSlice e (alongBlocks e (fun _ => 1) v) i j = blockSlice e v i j
  rw [blockSlice_alongBlocks]
  rfl

end Blocks

section Cells
variable (D I : Type*) [Fintype D] [Fintype I]

def sliceCells : (Σ _ : I, D) ≃ D × I where
  toFun p := (p.2,p.1)
  invFun p := ⟨p.2,p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sliceLabels : (Σ _ : D, I) ≃ D × I where
  toFun p := (p.1,p.2)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {D I}

def alongCells (I : Type*) [Fintype I] (A : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D) :=
  alongBlocks (sliceCells D I) (fun _ => A)

def alongLabels (D : Type*) [Fintype D] (G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :=
  alongBlocks (sliceLabels D I) (fun _ => G)

theorem alongCells_apply (A : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D)
    (w : EuclideanSpace ℂ (D × I)) (d : D) (i : I) :
    alongCells I A w (d,i) = A (WithLp.toLp 2 fun x => w (x,i)) d := rfl

theorem alongLabels_apply (G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
    (w : EuclideanSpace ℂ (D × I)) (d : D) (i : I) :
    alongLabels D G w (d,i) = G (WithLp.toLp 2 fun j => w (d,j)) i := rfl

theorem alongCells_adjoint (A : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D) :
    (alongCells I A).adjoint = alongCells I A.adjoint :=
  alongBlocks_adjoint _ _

theorem alongLabels_adjoint (G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    (alongLabels D G).adjoint = alongLabels D G.adjoint :=
  alongBlocks_adjoint _ _

theorem alongCells_bound (A : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D) :
    ‖alongCells I A‖ ≤ ‖A‖ := alongBlocks_bound _ _ (norm_nonneg _) (fun _ => le_rfl)

theorem alongLabels_bound (G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    ‖alongLabels D G‖ ≤ ‖G‖ := alongBlocks_bound _ _ (norm_nonneg _) (fun _ => le_rfl)

end Cells

/-- The first index adds one to select an order in 1 through Q. -/
abbrev RetainedLabel (ι : Type*) (Q : ℕ) := Σ n : Fin Q, PrimitiveLabel ι (n.val+1)

section Labels
variable {ι : Type*} [Fintype ι] {Q : ℕ}

theorem primitiveLabel_card (ι : Type*) [Fintype ι] (q : ℕ) [NeZero q] :
    Fintype.card (PrimitiveLabel ι q) ≤ q^Fintype.card ι := by
  refine (Fintype.card_le_of_injective (fun a : PrimitiveLabel ι q => a.val)
    Subtype.val_injective).trans_eq ?_
  rw [Fintype.card_fun,ZMod.card]

theorem retainedLabel_card (ι : Type*) [Fintype ι] (Q : ℕ) :
    Fintype.card (RetainedLabel ι Q) ≤ Q^(Fintype.card ι+1) := by
  unfold RetainedLabel
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _n : Fin Q, Q^Fintype.card ι := sum_le_sum fun n _ =>
      (primitiveLabel_card ι (n.val+1)).trans (Nat.pow_le_pow_left n.isLt _)
    _ = _ := by simp [pow_succ']

def alongOrders (T : ∀ q : ℕ, ∀ [NeZero q],
    EuclideanSpace ℂ (PrimitiveLabel ι q) →L[ℂ] EuclideanSpace ℂ (PrimitiveLabel ι q))
    (Q : ℕ) : EuclideanSpace ℂ (RetainedLabel ι Q) →L[ℂ] EuclideanSpace ℂ (RetainedLabel ι Q) :=
  alongBlocks (Equiv.refl (RetainedLabel ι Q)) (fun n => T (n.val+1))

theorem alongOrders_apply (T : ∀ q : ℕ, ∀ [NeZero q],
    EuclideanSpace ℂ (PrimitiveLabel ι q) →L[ℂ] EuclideanSpace ℂ (PrimitiveLabel ι q))
    (v : EuclideanSpace ℂ (RetainedLabel ι Q))
    (n : Fin Q) (i : PrimitiveLabel ι (n.val+1)) :
    alongOrders T Q v ⟨n,i⟩ = T (n.val+1) (WithLp.toLp 2 fun j => v ⟨n,j⟩) i := rfl

theorem alongOrders_bound (T : ∀ q : ℕ, ∀ [NeZero q],
    EuclideanSpace ℂ (PrimitiveLabel ι q) →L[ℂ] EuclideanSpace ℂ (PrimitiveLabel ι q))
    (h : ∀ q : ℕ, ∀ [NeZero q], ‖T q‖ ≤ 1) (Q : ℕ) : ‖alongOrders T Q‖ ≤ 1 :=
  alongBlocks_bound _ _ zero_le_one fun n => h (n.val+1)

end Labels

end NilpotentActions
end

noncomputable section
open scoped InnerProductSpace
namespace NilpotentActions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {e : ℝ}

private theorem abs_re_quadratic_le (T : E →L[ℂ] E) (hT : ‖T‖ ≤ e) (x : E) :
    |RCLike.re ⟪T x,x⟫_ℂ| ≤ e * ‖x‖ ^ 2 := by
  refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (T.le_of_opNorm_le hT x) (norm_nonneg _)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (L : E →L[ℂ] F)

/-- The Gram error controls squared norms on the coefficient space. -/
theorem near_isometry_gram (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (x : E) :
    |‖L x‖ ^ 2 - ‖x‖ ^ 2| ≤ e * ‖x‖ ^ 2 := by
  have hq := abs_re_quadratic_le _ h x
  rw [sub_apply, one_apply_eq_self, inner_sub_left,
    map_sub, ← L.apply_norm_sq_eq_inner_adjoint_left, ← norm_sq_eq_re_inner] at hq
  exact hq

theorem near_isometry_singular (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (he : e ≤ 1 / 2)
    (i : SingularIndex E) :
    |L.toLinearMap.singularValues i ^ 2 - 1| ≤ e ∧ 0 < L.toLinearMap.singularValues i := by
  have hi := near_isometry_gram L h (singularInputBasis L.toLinearMap i)
  change |‖L.toLinearMap (singularInputBasis L.toLinearMap i)‖ ^ 2 - _| ≤ _ at hi
  rw [norm_apply_singularInput, (singularInputBasis L.toLinearMap).orthonormal.norm_eq_one,
    one_pow, mul_one] at hi
  refine ⟨hi, (L.toLinearMap.singularValues_nonneg _).lt_of_ne ?_⟩
  intro hz
  rw [← hz] at hi
  norm_num at hi
  linarith

set_option maxHeartbeats 800000 in
/-- The range projection defect has norm at most the Gram defect.
Write D = P − LL*. Apply L* to D²v = ‖D‖²v at a top right singular vector.
The identity L*D = (I − L*L)L* gives the bound if L*v ≠ 0, and Dv = 0 otherwise. -/
theorem near_isometry_projection (h : ‖L.adjoint ∘L L - 1‖ ≤ e) :
    ‖L.toLinearMap.range.starProjection - L ∘L L.adjoint‖ ≤ e := by
  let P := L.toLinearMap.range.starProjection
  let D := P - L ∘L L.adjoint
  have he : 0 ≤ e := (norm_nonneg _).trans h
  have hP : P.adjoint = P := isSelfAdjoint_starProjection _
  have hD : D.adjoint = D := by
    unfold D
    rw [map_sub, hP, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hLP (x : F) : L.adjoint (P x) = L.adjoint x := by
    have hx : x - P x ∈ L.toLinearMap.rangeᗮ := Submodule.sub_starProjection_mem_orthogonal _
    rw [L.orthogonal_range, LinearMap.mem_ker] at hx
    change L.adjoint (x - P x) = 0 at hx
    rw [map_sub, sub_eq_zero] at hx
    exact hx.symm
  have hStep (x : F) : ‖L.adjoint (D x)‖ ≤ e * ‖L.adjoint x‖ := by
    change ‖L.adjoint (P x - L (L.adjoint x))‖ ≤ _
    rw [map_sub, hLP, norm_sub_rev]
    exact ContinuousLinearMap.le_of_opNorm_le _ h _
  change ‖D.toLinearMap.toContinuousLinearMap‖ ≤ _
  rw [norm_eq_first_singularValue]
  by_cases hn : 0 < Module.finrank ℂ F
  · let i : SingularIndex F := ⟨0, hn⟩
    let v := singularInputBasis D.toLinearMap i
    let s := D.toLinearMap.singularValues i
    change s ≤ e
    by_cases hv : L.adjoint v = 0
    · have hPv : P v = 0 := by
        apply (L.toLinearMap.range.starProjection_apply_eq_zero_iff).mpr
        rw [L.orthogonal_range, LinearMap.mem_ker]
        exact hv
      have hz : D v = 0 := by
        change P v - L (L.adjoint v) = 0
        rw [hPv, hv, map_zero, sub_zero]
      calc
        s = ‖D v‖ := (norm_apply_singularInput D.toLinearMap i).symm
        _ ≤ e := by rw [hz, norm_zero]; exact he
    · have hsq := adjoint_apply_singularInput D.toLinearMap i
      rw [ContinuousLinearMap.adjoint_toLinearMap, hD] at hsq
      change D (D v) = s ^ 2 • v at hsq
      apply (sq_le_sq₀ (D.toLinearMap.singularValues_nonneg _) he).mp
      apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp
      calc
        s ^ 2 * ‖L.adjoint v‖ = ‖L.adjoint (D (D v))‖ := by
          rw [hsq, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
            norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
        _ ≤ e * ‖L.adjoint (D v)‖ := hStep _
        _ ≤ e * (e * ‖L.adjoint v‖) := mul_le_mul_of_nonneg_left (hStep _) he
        _ = e ^ 2 * ‖L.adjoint v‖ := by rw [sq, mul_assoc]
  · rw [D.toLinearMap.singularValues_of_finrank_le (le_of_not_gt hn)]
    exact he

theorem near_isometry_energy (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (a : F) :
    |‖L.adjoint a‖ ^ 2 - ‖L.toLinearMap.range.starProjection a‖ ^ 2| ≤ e * ‖a‖ ^ 2 := by
  have hq := abs_re_quadratic_le _ (near_isometry_projection L h) a
  rw [sub_apply, inner_sub_left, map_sub,
    Submodule.re_inner_starProjection_eq_normSq, abs_sub_comm] at hq
  rw [L.adjoint.apply_norm_sq_eq_inner_adjoint_left, ContinuousLinearMap.adjoint_adjoint]
  exact hq

theorem near_isometry_bounds (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (he : e ≤ 1 / 2)
    (x : E) : ‖x‖ ≤ 2 * ‖L x‖ ∧ ‖L x‖ ≤ 2 * ‖x‖ := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((near_isometry_gram L h x).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [sq_nonneg ‖x‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [sq_nonneg ‖x‖]

theorem near_isometry_injective (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (he : e ≤ 1 / 2) :
    Function.Injective L := by
  intro x y hxy
  have hb := (near_isometry_bounds L h he (x - y)).1
  rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

/-- Invert synthesis on its range and extend by zero on the orthogonal complement. -/
theorem near_isometry_inverse (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (he : e ≤ 1 / 2) :
    ∃ R : F →L[ℂ] E, R ∘L L = 1 ∧ ‖R‖ ≤ 2 ∧
      L ∘L R = L.toLinearMap.range.starProjection ∧
      L.adjoint ∘L R.adjoint = 1 ∧ ‖R.adjoint‖ ≤ 2 := by
  have hL := near_isometry_injective L h he
  let U := LinearEquiv.ofInjective L.toLinearMap hL
  let R := U.symm.toLinearMap.toContinuousLinearMap ∘L L.toLinearMap.range.orthogonalProjectionOnto
  have hLR (a : F) : L (R a) = L.toLinearMap.range.starProjection a :=
    congrArg Subtype.val (U.apply_symm_apply (L.toLinearMap.range.orthogonalProjectionOnto a))
  have hRL : R ∘L L = 1 := by
    ext x
    apply hL
    change L (R (L x)) = L x
    rw [hLR, Submodule.starProjection_eq_self_iff]
    exact ⟨x,rfl⟩
  have hR : ‖R‖ ≤ 2 := by
    apply R.opNorm_le_bound (by norm_num)
    intro a
    refine (near_isometry_bounds L h he (R a)).1.trans ?_
    rw [hLR]
    exact mul_le_mul_of_nonneg_left
      (L.toLinearMap.range.norm_orthogonalProjectionOnto_apply_le a) (by norm_num)
  refine ⟨R, hRL, hR, ContinuousLinearMap.ext hLR, ?_, ?_⟩
  · rw [← ContinuousLinearMap.adjoint_comp, hRL, ContinuousLinearMap.adjoint_one]
  · rw [LinearIsometryEquiv.norm_map]
    exact hR

/-- The near-isometry estimate applies to both synthesis operators and to
the comparison of coefficient spaces at consecutive resolutions. -/
theorem near_isometry (h : ‖L.adjoint ∘L L - 1‖ ≤ e) (he : e ≤ 1 / 2) :
    ‖L.toLinearMap.range.starProjection - L ∘L L.adjoint‖ ≤ e ∧ ‖L‖ ≤ 2 ∧
    (∃ R : F →L[ℂ] E, R ∘L L = 1 ∧ ‖R‖ ≤ 2 ∧ L.adjoint ∘L R.adjoint = 1 ∧ ‖R.adjoint‖ ≤ 2) ∧
    ∀ a : F, |‖L.adjoint a‖ ^ 2 - ‖L.toLinearMap.range.starProjection a‖ ^ 2| ≤ e * ‖a‖ ^ 2 := by
  obtain ⟨R,hRL,hR,_,hAdj,hRAdj⟩ := near_isometry_inverse L h he
  refine ⟨near_isometry_projection L h, ?_, ⟨R,hRL,hR,hAdj,hRAdj⟩, near_isometry_energy L h⟩
  exact L.opNorm_le_bound (by norm_num) fun x => (near_isometry_bounds L h he x).2

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Synthesis

variable {X D I : Type*} [Fintype X] [Fintype D] [Fintype I]
  (N : ℕ) (cell : X → D) (χ : I → X → ℂ)

def synthesisFiber (d : D) : Finset X := univ.filter (fun x => cell x = d)

def synthesisGramEntry (d : D) (i j : I) :=
  (N : ℂ)⁻¹ * ∑ x ∈ synthesisFiber cell d, star (χ i x) * χ j x

/-- Normalized coordinates for equal cell mass and N rows per cell.
The coefficient space has counting measure in the character index. -/
def cellSynthesis : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap {
    toFun w := WithLp.toLp 2 fun x =>
      (Real.sqrt N : ℂ)⁻¹ * ∑ i, χ i x * w (cell x,i)
    map_add' w v := by ext x; simp [mul_add,sum_add_distrib]
    map_smul' c w := by ext x; simp [mul_sum,mul_left_comm c]
  }

theorem cellSynthesis_apply (w : EuclideanSpace ℂ (D × I)) (x : X) :
    cellSynthesis N cell χ w x = (Real.sqrt N : ℂ)⁻¹ * ∑ i, χ i x * w (cell x,i) := rfl

theorem cellSynthesis_single (d : D) (i : I) (x : X) :
    cellSynthesis N cell χ (EuclideanSpace.single (d,i) 1) x =
      if cell x = d then (Real.sqrt N : ℂ)⁻¹ * χ i x else 0 := by
  rw [cellSynthesis_apply]
  by_cases h : cell x = d <;> simp [h]

theorem cellSynthesis_adjoint (g : EuclideanSpace ℂ X) (d : D) (i : I) :
    (cellSynthesis N cell χ).adjoint g (d,i) =
      (Real.sqrt N : ℂ)⁻¹ * ∑ x ∈ synthesisFiber cell d, star (χ i x) * g x := by
  let f := EuclideanSpace.single (d,i) (1 : ℂ)
  have hh (w : EuclideanSpace ℂ (D × I)) : ⟪f,w⟫_ℂ = w (d,i) := by
    simp [f,PiLp.inner_apply]
  rw [← hh,ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,synthesisFiber,
    sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold f
  rw [cellSynthesis_single]
  split_ifs <;> simp
  ring

/-- In function values, synthesis is unscaled and the adjoint is a cell average. -/
theorem cellSynthesis_weighted {c : ℝ} (hc : 0 < c) (hN : 0 < N)
    (w : D × I → ℂ) (g : X → ℂ) :
    let u := weightedCoordinates (fun _ : D × I => c) (fun _ => hc)
    let v := weightedCoordinates (fun _ : X => c/N) (fun _ => by positivity)
    cellSynthesis N cell χ (u w) =
      v (fun x => ∑ i, χ i x * w (cell x,i)) ∧
    (cellSynthesis N cell χ).adjoint (v g) =
      u (fun z => (N : ℂ)⁻¹ * ∑ x ∈ synthesisFiber cell z.1, star (χ z.2 x)*g x) := by
  intro u v
  have hs : (Real.sqrt N : ℂ)*(Real.sqrt N : ℂ) = N := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  have hs' : (Real.sqrt (c/N) : ℂ) = (Real.sqrt c : ℂ)/(Real.sqrt N : ℂ) := by
    rw [Real.sqrt_div hc.le,Complex.ofReal_div]
  constructor
  · ext x
    rw [cellSynthesis_apply]
    change (Real.sqrt N : ℂ)⁻¹ *
      (∑ i, χ i x*((Real.sqrt c : ℂ)*w (cell x,i))) = (Real.sqrt (c/N) : ℂ) * _
    rw [hs',mul_sum,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · ext ⟨d,i⟩
    rw [cellSynthesis_adjoint]
    change (Real.sqrt N : ℂ)⁻¹ * (∑ x ∈ synthesisFiber cell d, star (χ i x) *
        ((Real.sqrt (c/N) : ℂ)*g x)) = (Real.sqrt c : ℂ) *
      ((N : ℂ)⁻¹ * ∑ x ∈ synthesisFiber cell d, star (χ i x)*g x)
    rw [hs',← hs,mul_inv,mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem cellSynthesis_gram_apply (w : EuclideanSpace ℂ (D × I)) (d : D) (i : I) :
    (cellSynthesis N cell χ).adjoint (cellSynthesis N cell χ w) (d,i) =
      ∑ j, synthesisGramEntry N cell χ d i j * w (d,j) := by
  rw [cellSynthesis_adjoint]
  unfold synthesisGramEntry
  have hs : (Real.sqrt N : ℂ)⁻¹*(Real.sqrt N : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [cellSynthesis_apply,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2,← hs]
  ring

theorem cellSynthesis_gram_sub (w : EuclideanSpace ℂ (D × I)) (d : D) (i : I) :
    ((cellSynthesis N cell χ).adjoint ∘L cellSynthesis N cell χ - 1) w (d,i) =
    ∑ j, (synthesisGramEntry N cell χ d i j - (if i = j then 1 else 0))*w (d,j) := by
  change (cellSynthesis N cell χ).adjoint (cellSynthesis N cell χ w) (d,i) - w (d,i) = _
  rw [cellSynthesis_gram_apply]
  simp [sub_mul,sum_sub_distrib]

theorem cellSynthesis_gram_norm {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ d i j, ‖synthesisGramEntry N cell χ d i j - (if i = j then 1 else 0)‖ ≤ ε) :
    ‖(cellSynthesis N cell χ).adjoint ∘L cellSynthesis N cell χ - 1‖ ≤
      (Fintype.card I : ℝ)*ε := by
  let T := (cellSynthesis N cell χ).adjoint ∘L cellSynthesis N cell χ - 1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hs (d : D) (i : I) : ‖T w (d,i)‖^2 ≤
      ε^2 * ((Fintype.card I : ℝ) * ∑ j, ‖w (d,j)‖^2) := by
    have h₁ : ‖T w (d,i)‖ ≤ ε * ∑ j, ‖w (d,j)‖ := by
      unfold T
      rw [cellSynthesis_gram_sub,mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h d i j) (norm_nonneg _)
    have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ)) (fun j => ‖w (d,j)‖)
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h₂
    refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun d _ => (sum_le_sum fun i _ => hs d i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end Synthesis

section Residues

variable {X D I ι : Type*} [Fintype X] [Fintype ι] [Fintype I]
  {N J t : ℕ} {C : ℝ} (cell : X → D) (p : X → ι → ℤ)

def cellResidue (h : ℕ) (x : X) : ι → ZMod h := fun k => (p x k : ZMod h)

/-- The relative frequency of residues in a cell, in local or physical coordinates. -/
def CellFrequencies (N J t : ℕ) (C : ℝ) : Prop :=
  ∀ (h : ℕ) [NeZero h], 0 < h → h*J ≤ t → ∀ (d : D) (z : ι → ZMod h),
    ∃ e : ℝ, |e| ≤ C*((h : ℝ)*J/t) ∧
      (((synthesisFiber cell d).filter (fun x => cellResidue p h x = z)).card : ℝ)/N =
        ((h : ℝ)^Fintype.card ι)⁻¹*(1+e)

def rowFrequencyConstant (ι : Type*) [Fintype ι] :=
  max (Fintype.card ι : ℝ) ((2 : ℝ)^Fintype.card ι-1)

theorem cellFrequencies_of_trees (ht : 0 < t) (hN : 0 < N)
    (hTree : ∀ (h : ℕ) [NeZero h], 0 < h → h*J ≤ t → ∀ (d : D) (z : ι → ZMod h),
      ∃ (T : ResidueCountTree) (a : List ℝ), a.length = Fintype.card ι ∧
        T.leaves = ((synthesisFiber cell d).filter (fun x => cellResidue p h x = z)).card ∧
        (∀ v ∈ a, 0 ≤ v) ∧ T.relativeBranches ((h : ℝ)*J/t) a ∧
        a.prod = (N : ℝ)/(h : ℝ)^a.length) :
    CellFrequencies cell p N J t (rowFrequencyConstant ι) := by
  intro h _ hh hJ d z
  obtain ⟨T,a,ha,hleaf,hpos,hbranch,hprod⟩ := hTree h hh hJ d z
  have hε : (h : ℝ)*J/t ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hJ)
  simpa only [rowFrequencyConstant,hleaf,ha] using rowCell_residue T (by positivity) hε a
    hpos hbranch (by positivity : (0 : ℝ) < N) (by positivity : (0 : ℝ) < h) hprod

omit [Fintype X] in
theorem cellFrequency_mean {Z : Type*} [Fintype Z] [Nonempty Z]
    {ε : ℝ} (S : Finset X) (res : X → Z)
    (hres : ∀ z, ∃ e : ℝ, |e| ≤ ε ∧ ((S.filter (fun x => res x = z)).card : ℝ)/N =
      (Fintype.card Z : ℝ)⁻¹*(1+e))
    (F : Z → ℂ) (hF : ∀ z, ‖F z‖ = 1) (hZero : ∑ z, F z = 0) :
    ‖(N : ℂ)⁻¹ * ∑ x ∈ S, F (res x)‖ ≤ ε := by
  let m := Fintype.card Z
  have hm : 0 < m := Fintype.card_pos
  have h (z : Z) :
      ‖(N : ℂ)⁻¹ * (∑ x ∈ S.filter (fun x => res x = z), F (res x)) -
          (m : ℂ)⁻¹ * F z‖ ≤ (m : ℝ)⁻¹ * ε := by
    obtain ⟨e,he,hfreq⟩ := hres z
    let A := S.filter (fun x => res x = z)
    have hc : (A.card : ℂ)/(N : ℂ) = (m : ℂ)⁻¹*(1+(e : ℂ)) := by
      simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_add,
        Complex.ofReal_one,Complex.ofReal_inv] using congrArg Complex.ofReal hfreq
    have hsum : (∑ x ∈ A, F (res x)) = (A.card : ℂ)*F z := by
      rw [sum_congr rfl (g := fun _ => F z) (fun x hx => congrArg F (mem_filter.mp hx).2),
        sum_const,nsmul_eq_mul]
    rw [hsum,← mul_assoc,← div_eq_inv_mul,hc]
    rw [show (m : ℂ)⁻¹*(1+(e : ℂ))*F z-(m : ℂ)⁻¹*F z =
      (m : ℂ)⁻¹*(e : ℂ)*F z by ring,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs,hF,mul_one]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hz : ∑ z, (m : ℂ)⁻¹ * F z = 0 := by rw [← mul_sum,hZero,mul_zero]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← sum_fiberwise_of_maps_to (s := S) (t := univ) (g := res)
    (fun x _ => mem_univ _) (fun x => F (res x)),mul_sum,← sub_zero (∑ _z : Z, _),← hz,
    ← sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (sum_le_sum fun z _ => h z)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel_left₀ hm']

variable {r : ℕ} [NeZero r] (freq : I → ι → ZMod r)

def synthesisCharacters (i : I) (x : X) :=
  finiteCoordinateCharacter (freq i) (cellResidue p r x)

private theorem unit_rowCharacter {q : ℕ} [NeZero q] (a b : ι → ZMod q) :
    ‖finiteCoordinateCharacter a b‖ = 1 := by
  simp only [finiteCoordinateCharacter,norm_prod,ZMod.stdAddChar_apply,Circle.norm_coe,prod_const_one]

omit [Fintype I] in
theorem synthesisGramEntry_diag (hd : ∀ d, (synthesisFiber cell d).card = N)
    (hN : 0 < N) (d : D) (i : I) :
    synthesisGramEntry N cell (synthesisCharacters p freq) d i i = 1 := by
  have h (x : X) : star (synthesisCharacters p freq i x)*synthesisCharacters p freq i x = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [synthesisCharacters,unit_rowCharacter]
  simp only [synthesisGramEntry,h,sum_const,nsmul_eq_mul,hd,mul_one,
    inv_mul_cancel₀ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]

omit [Fintype X] in
theorem cellCharacter_reduce {h : ℕ} [NeZero h] (hh : h ∣ r)
    (a : ι → ZMod h) (x : X) :
    finiteCoordinateCharacter (liftFrequency r ∘ a) (cellResidue p r x) =
      finiteCoordinateCharacter a (cellResidue p h x) := by
  rw [finiteCoordinateCharacter_lift hh]
  congr 1
  funext k
  change ZMod.castHom hh (ZMod h) (p x k : ZMod r) = (p x k : ZMod h)
  exact map_intCast _ _

omit [Fintype I] in
theorem synthesisGramEntry_offDiagonal {Q : ℕ} (hC : 0 ≤ C)
    (hQ : Q^2*J ≤ t) (hfreq : Function.Injective freq)
    (hOrd : ∀ i, addOrderOf (freq i) ≤ Q) (hRes : CellFrequencies cell p N J t C)
    (d : D) (i j : I) (hne : i ≠ j) :
    ‖synthesisGramEntry N cell (synthesisCharacters p freq) d i j‖ ≤
        C*((Q : ℝ)^2*J/t) := by
  let h := Nat.lcm (addOrderOf (freq i)) (addOrderOf (freq j))
  have hd : h ∣ r := Nat.lcm_dvd (coordinate_addOrderOf_dvd _) (coordinate_addOrderOf_dvd _)
  have h₀ : 0 < h := Nat.pos_of_dvd_of_pos hd (NeZero.pos r)
  let _ : NeZero h := ⟨h₀.ne'⟩
  have hpos (k : I) : 0 < addOrderOf (freq k) :=
    Nat.pos_of_dvd_of_pos (coordinate_addOrderOf_dvd _) (NeZero.pos r)
  have hh : h ≤ Q^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul (hpos i) (hpos j)).trans (Nat.mul_le_mul (hOrd i) (hOrd j))
  obtain ⟨a,ha⟩ := frequency_of_order_dvd hd (freq i) (Nat.dvd_lcm_left _ _)
  obtain ⟨b,hb⟩ := frequency_of_order_dvd hd (freq j) (Nat.dvd_lcm_right _ _)
  have hab : a ≠ b := fun e => hne (hfreq ((ha.symm.trans (congrArg (liftFrequency r ∘ ·) e)).trans hb))
  let F (z : ι → ZMod h) := star (finiteCoordinateCharacter a z) * finiteCoordinateCharacter b z
  have hF (z) : ‖F z‖ = 1 := by
    simp only [F,norm_mul,norm_star,unit_rowCharacter,one_mul]
  have hz : ∑ z, F z = 0 := (coordinateCharacter_orthogonal a b).trans (ite_eq_right hab)
  have hR := hRes h h₀ ((Nat.mul_le_mul_right J hh).trans hQ) d
  have hcard : (Fintype.card (ι → ZMod h) : ℝ) = (h : ℝ)^Fintype.card ι := by simp [ZMod.card]
  have hmean := cellFrequency_mean (N := N) (ε := C*((h : ℝ)*J/t))
    (synthesisFiber cell d) (cellResidue p h) (by
      rw [hcard]
      intro z
      obtain ⟨e,he,he'⟩ := hR z
      refine ⟨e,he,?_⟩
      convert he' using 1
      congr!) F hF hz
  unfold synthesisGramEntry synthesisCharacters
  simp only [← ha,← hb,cellCharacter_reduce p hd]
  refine hmean.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) hC)
  exact_mod_cast hh

variable [Fintype D]

/-- The modulus r may be any common
multiple. Each pair uses only the least common multiple of its own orders.
Equal fiber sizes and the residue estimates suffice, also for an empty list. -/
theorem synthesis_gram {Q : ℕ} (hC : 0 ≤ C) (ht : 0 < t) (hN : 0 < N)
    (hd : ∀ d, (synthesisFiber cell d).card = N)
    (hfreq : Function.Injective freq) (hOrd : ∀ i, addOrderOf (freq i) ≤ Q)
    (hRes : CellFrequencies cell p N J t C)
    (hScale : max 1 (4*C)*(Fintype.card I : ℝ)*(Q : ℝ)^2*J ≤ t) :
    let L := cellSynthesis N cell (synthesisCharacters p freq)
    let e := C*(Fintype.card I : ℝ)*(Q : ℝ)^2*J/t
    ‖L.adjoint ∘L L - 1‖ ≤ e ∧ e ≤ 1/4 ∧ ‖L‖ ≤ 2 := by
  intro L e
  let ε := C*((Q : ℝ)^2*J/t)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hGram : ‖L.adjoint ∘L L - 1‖ ≤ e := by
    have he : e = (Fintype.card I : ℝ) * ε := by dsimp [e,ε]; ring
    rw [he]
    apply cellSynthesis_gram_norm _ _ _ hε
    intro d i j
    by_cases h : i = j
    · subst j
      rw [synthesisGramEntry_diag cell p freq hd hN,ite_eq_left rfl,sub_self,norm_zero]
      exact hε
    rw [ite_eq_right h,sub_zero]
    have hI : (1 : ℝ) ≤ Fintype.card I := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
    have hQ : (Q : ℝ)^2*J ≤ t := by
      refine le_trans ?_ hScale
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hI)) (by positivity)
    exact synthesisGramEntry_offDiagonal cell p freq hC (by exact_mod_cast hQ)
      hfreq hOrd hRes d i j h
  have he : e ≤ 1/4 := by
    have h : 4*C*(Fintype.card I : ℝ)*(Q : ℝ)^2*J ≤ t := by
      refine le_trans ?_ hScale
      gcongr
      exact le_max_right _ _
    dsimp [e]
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨hGram,he,ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun x => (near_isometry_bounds L hGram (by linarith) x).2)⟩

end Residues

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Characters
variable {ι X D : Type*} [Fintype ι] [Fintype X] [Fintype D] {Q r : ℕ} [NeZero r]

def retainedFrequency (r : ℕ) [NeZero r] (a : RetainedLabel ι Q) : ι → ZMod r :=
  liftFrequency r ∘ a.2.val

omit [Fintype ι] in
theorem retainedFrequency_order (hr : ∀ n : Fin Q, n.val+1 ∣ r) (a : RetainedLabel ι Q) :
    addOrderOf (retainedFrequency r a) = a.1.val + 1 :=
  (coordinateLift_order (hr a.1) _).trans a.2.property

omit [Fintype ι] in
theorem retainedFrequency_injective (hr : ∀ n : Fin Q, n.val+1 ∣ r) :
    Function.Injective (retainedFrequency r : RetainedLabel ι Q → ι → ZMod r) := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  have hn : n = m := Fin.ext (Nat.succ.inj ((retainedFrequency_order hr ⟨n,a⟩).symm.trans
    ((congrArg addOrderOf h).trans (retainedFrequency_order hr ⟨m,b⟩))))
  subst m
  exact congrArg (Sigma.mk n) (Subtype.ext (funext fun i =>
    liftFrequency_injective (hr n) (congrFun h i)))

def retainedCharacter (p : X → ι → ℤ) (a : RetainedLabel ι Q) (x : X) : ℂ :=
  finiteCoordinateCharacter a.2.val (cellResidue p (a.1.val+1) x)

omit [Fintype X] in
theorem retainedCharacter_common (hr : ∀ n : Fin Q, n.val+1 ∣ r) (p : X → ι → ℤ) :
    (retainedCharacter p : RetainedLabel ι Q → X → ℂ) =
      synthesisCharacters p (retainedFrequency r) := by
  funext a x
  exact (cellCharacter_reduce p (hr a.1) a.2.val x).symm

def incidenceSynthesis (Q N : ℕ) (cell : X → D) (p : X → ι → ℤ) :
    EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ] EuclideanSpace ℂ X :=
  cellSynthesis N cell (retainedCharacter p)

/-- The coordinates multiply cell values by the square root of their mass
and row values by the square root of the corresponding row mass. -/
theorem incidenceSynthesis_weighted [Nonempty D] {N : ℕ} (hN : 0 < N) (cell : X → D)
    (p : X → ι → ℤ) (w : D × RetainedLabel ι Q → ℂ) (g : X → ℂ) :
    let c := (Fintype.card D : ℝ)⁻¹
    let u := weightedCoordinates (fun _ : D × RetainedLabel ι Q => c) (fun _ => by dsimp [c]; positivity)
    let v := weightedCoordinates (fun _ : X => c/N) (fun _ => by dsimp [c]; positivity)
    incidenceSynthesis Q N cell p (u w) =
      v (fun x => ∑ i, retainedCharacter p i x * w (cell x,i)) ∧
    (incidenceSynthesis Q N cell p).adjoint (v g) =
      u (fun z => (N : ℂ)⁻¹ * ∑ x ∈ synthesisFiber cell z.1, star (retainedCharacter p z.2 x)*g x) :=
  cellSynthesis_weighted N cell (retainedCharacter p)
    (by positivity : 0 < (Fintype.card D : ℝ)⁻¹) hN w g

end Characters

section Constant
variable {I D : Type*} [Fintype D] [Fintype I]

def constantCells (D : Type*) [Fintype D] (u : EuclideanSpace ℂ I) : EuclideanSpace ℂ (D × I) :=
  WithLp.toLp 2 fun z => u z.2

theorem alongLabels_constant (G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
    (u : EuclideanSpace ℂ I) :
    alongLabels D G (constantCells D u) = constantCells D (G u) := rfl

theorem alongCells_constant (A : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D)
    (h : ∀ c : ℂ, A (WithLp.toLp 2 fun _ => c) = 0) (u : EuclideanSpace ℂ I) :
    alongCells I A (constantCells D u) = 0 := by
  ext ⟨d,i⟩
  rw [alongCells_apply]
  exact congrArg (fun w : EuclideanSpace ℂ D => w d) (h (u i))

end Constant

attribute [local instance high] rowDecidableEq
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {B J Q : ℕ}
local instance blockIndexFintype : Fintype M.Index := M.finiteIndex

abbrev IncidenceLabel (Q : ℕ) := RetainedLabel (Option M.verticalIndices) Q
abbrev IncidenceCoefficients (Q J : ℕ) := EuclideanSpace ℂ (M.CellIndex J × M.IncidenceLabel Q)

omit [M.ProductLaws] in
theorem incidenceLabel_card (Q : ℕ) :
    Fintype.card (M.IncidenceLabel Q) ≤ Q^(Fintype.card M.verticalIndices + 2) := by
  simpa only [Fintype.card_option] using retainedLabel_card (Option M.verticalIndices) Q

/-- The same real matrix acts in every character. At a fixed cell each
order is then acted on by its own finite incidence operator. -/
def coefficientModel (B Q J : ℕ) :
    M.IncidenceCoefficients Q J →L[ℂ] M.IncidenceCoefficients Q J :=
  alongLabels (M.CellIndex J) (alongOrders M.finiteIncidenceBlock Q) ∘L
    alongCells (M.IncidenceLabel Q) (M.cellOperator B J)

theorem coefficientModel_apply (B : ℕ) (v : M.IncidenceCoefficients Q J)
    (a : M.CellIndex J) (n : Fin Q) (i : PrimitiveLabel (Option M.verticalIndices) (n.val+1)) :
    M.coefficientModel B Q J v (a,⟨n,i⟩) =
      ∑ j : PrimitiveLabel (Option M.verticalIndices) (n.val+1), M.incidenceFourierEntry i.val j.val *
        (∑ b, M.cellMatrix B J a b * v (b,⟨n,j⟩)) := rfl

theorem coefficientModel_bound (B Q J : ℕ) :
    ‖M.coefficientModel B Q J‖ ≤ ‖M.cellOperator B J‖ := by
  have hG : ‖alongLabels (M.CellIndex J) (alongOrders M.finiteIncidenceBlock Q)‖ ≤ 1 :=
    (alongLabels_bound _).trans (alongOrders_bound _ M.finiteIncidenceBlock_contraction Q)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hG).trans (alongCells_bound _))

/-- Select a cell from the shifted real coordinates of a sampled row. -/
def sampledCell {X : Type*} (hB : 0 < B) (hJ : 0 < J)
    (p : X → M.RealIncidenceRow) (hp : ∀ x, p x ∈ M.incidenceWindowSet B)
    (x : X) : M.CellIndex J :=
  (M.incidenceCell_unique hB hJ (hp x)).exists.choose

omit [M.ProductLaws] in
theorem sampledCell_mem {X : Type*} (hB : 0 < B) (hJ : 0 < J)
    (p : X → M.RealIncidenceRow) (hp : ∀ x, p x ∈ M.incidenceWindowSet B)
    (x : X) : p x ∈ M.incidenceCell B J (M.sampledCell hB hJ p hp x) :=
  (M.incidenceCell_unique hB hJ (hp x)).exists.choose_spec

def sampledModel {X Y : Type*} [Fintype X] [Fintype Y] (B Q J N : ℕ)
    (cX : X → M.CellIndex J) (cY : Y → M.CellIndex J)
    (pX : X → Option M.verticalIndices → ℤ) (pY : Y → Option M.verticalIndices → ℤ) :
    EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X :=
  incidenceSynthesis Q N cX pX ∘L M.coefficientModel B Q J ∘L
    (incidenceSynthesis Q N cY pY).adjoint

variable [M.AxisLaws]

theorem cellOperator_constant (hB : M.IsIncidenceRadius B) (hJ : 0 < J) (c : ℂ) :
    M.cellOperator B J (WithLp.toLp 2 fun _ => c) = 0 := by
  ext i
  rw [cellOperator_apply]
  change (∑ j, M.cellMatrix B J i j * c) = 0
  rw [← sum_mul,M.cellMatrix_sum_right hB hJ,zero_mul]

theorem cellOperator_adjoint_constant (hB : M.IsIncidenceRadius B) (hJ : 0 < J) (c : ℂ) :
    (M.cellOperator B J).adjoint (WithLp.toLp 2 fun _ => c) = 0 := by
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
  simp only [PiLp.inner_apply,RCLike.inner_apply',cellOperator_apply,mul_sum]
  change (∑ i, ∑ j, star c * (M.cellMatrix B J i j * v j)) = 0
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_sum,← sum_mul,M.cellMatrix_sum_left hB hJ,zero_mul,mul_zero]

theorem coefficientModel_constant (hB : M.IsIncidenceRadius B) (hJ : 0 < J)
    (u : EuclideanSpace ℂ (M.IncidenceLabel Q)) :
    M.coefficientModel B Q J (constantCells _ u) = 0 ∧
      (M.coefficientModel B Q J).adjoint (constantCells _ u) = 0 := by
  constructor
  · rw [coefficientModel,ContinuousLinearMap.comp_apply,
      alongCells_constant _ (M.cellOperator_constant hB hJ),map_zero]
  · rw [coefficientModel,ContinuousLinearMap.adjoint_comp,alongCells_adjoint,
      alongLabels_adjoint,ContinuousLinearMap.comp_apply,alongLabels_constant,
      alongCells_constant _ (M.cellOperator_adjoint_constant hB hJ)]

theorem coefficient_model (hB : M.IsIncidenceRadius B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q J : ℕ, 0 < J → ‖M.coefficientModel B Q J‖ ≤ C ∧
      ∀ u : EuclideanSpace ℂ (M.IncidenceLabel Q),
        M.coefficientModel B Q J (constantCells _ u) = 0 ∧
        (M.coefficientModel B Q J).adjoint (constantCells _ u) = 0 := by
  obtain ⟨C,hC,h⟩ := M.cellIncidence hB
  exact ⟨C,hC,fun Q J hJ => ⟨(M.coefficientModel_bound _ _ _).trans (h J hJ).1,
    M.coefficientModel_constant hB hJ⟩⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

/-- A permutation of integral row coordinates which descends modulo every
positive integer. Both directions then commute with all divisor reductions. -/
structure IntegralRowChart (ι : Type*) where
  integer : Equiv.Perm (ι → ℤ)
  residue : ∀ q : ℕ, Equiv.Perm (ι → ZMod q)
  cast : ∀ (q : ℕ) (p : ι → ℤ), (fun i => (integer p i : ZMod q)) =
    residue q (fun i => (p i : ZMod q))

namespace IntegralRowChart

variable {ι : Type*} (e : IntegralRowChart ι) {q r Q : ℕ}

def symm : IntegralRowChart ι where
  integer := e.integer.symm
  residue n := (e.residue n).symm
  cast n p := by
    apply (e.residue n).injective
    rw [← e.cast,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem reduce (h : q ∣ r) (z : ι → ZMod r) :
    reduceCoordinates h ι (e.residue r z) = e.residue q (reduceCoordinates h ι z) := by
  choose p hp using fun i => ZMod.intCast_surjective (z i)
  have he : (fun i => (p i : ZMod r)) = z := funext hp
  have hr (x : ι → ℤ) :
      reduceCoordinates h ι (fun i => (x i : ZMod r)) = (fun i => (x i : ZMod q)) :=
    funext fun i => map_intCast (ZMod.castHom h (ZMod q)) (x i)
  rw [← he,← e.cast,hr,hr,e.cast]

variable [Fintype ι] [NeZero q] [NeZero r]

def pull (q : ℕ) [NeZero q] :
    EuclideanSpace ℂ (ι → ZMod q) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod q) where
  toFun f := WithLp.toLp 2 fun x => f (e.residue q x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_adjoint (q : ℕ) [NeZero q] :
    (e.pull q).adjoint = e.symm.pull q := by
  apply LinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [LinearMap.adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  change (∑ x, ⟪f x,g (e.residue q x)⟫_ℂ) =
    ∑ y, ⟪f ((e.residue q).symm y),g y⟫_ℂ
  rw [← Equiv.sum_comp (e.residue q) (fun y => ⟪f ((e.residue q).symm y),g y⟫_ℂ)]
  simp

omit [Fintype ι] in
theorem pull_reduce (h : q ∣ r) (f : EuclideanSpace ℂ (ι → ZMod q)) :
    e.pull r (coordinatePullback h f) = coordinatePullback h (e.pull q f) := by
  ext x
  exact congrArg f (e.reduce h x)

theorem pull_primitive (f : EuclideanSpace ℂ (ι → ZMod q)) (hf : f ∈ coordinateOrderSpace q) :
    e.pull q f ∈ coordinateOrderSpace q := by
  apply coordinateOrderSpace_of_adjoint (e.pull q) _ hf
  intro s _ h g
  rw [e.pull_adjoint]
  exact ⟨_,e.symm.pull_reduce h g⟩

def primitive (q : ℕ) [NeZero q] :
    EuclideanSpace ℂ (PrimitiveLabel ι q) →L[ℂ] EuclideanSpace ℂ (PrimitiveLabel ι q) :=
  blockMatrixOperator (primitiveMatrix (e.pull q))

theorem primitive_synthesis (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) :
    primitiveSynthesis (e.primitive q v) = e.pull q (primitiveSynthesis v) :=
  primitiveMatrix_synthesis _ e.pull_primitive v

theorem primitive_isometry (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) :
    ‖e.primitive q v‖ = ‖v‖ := by
  have hp (f : EuclideanSpace ℂ (ι → ZMod q)) : ‖e.pull q f‖^2 = ‖f‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (e.residue q) (fun x => ‖f x‖^2)
  have hs := hp (primitiveSynthesis v)
  rw [← e.primitive_synthesis,primitiveSynthesis_energy,primitiveSynthesis_energy] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (mul_left_cancel₀ (by positivity : (Fintype.card (ι → ZMod q) : ℝ) ≠ 0) hs)

def onLabels (Q : ℕ) := alongOrders e.primitive Q

theorem onLabels_isometry (v : EuclideanSpace ℂ (RetainedLabel ι Q)) :
    ‖e.onLabels Q v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [blockSlice_energy (Equiv.refl (RetainedLabel ι Q)),
    blockSlice_energy (Equiv.refl (RetainedLabel ι Q)) v]
  simp only [onLabels,alongOrders,blockSlice_alongBlocks,e.primitive_isometry]

variable {D X : Type*} [Fintype D] [Fintype X]

/-- The same unitary is used at every cell. Each retained order sees
only the corresponding residue permutation. -/
def onCells (D : Type*) [Fintype D] (Q : ℕ) := alongLabels D (e.onLabels Q)

theorem onCells_apply (v : EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (d : D) (n : Fin Q) (i : PrimitiveLabel ι (n.val+1)) :
    e.onCells D Q v (d,⟨n,i⟩) =
      e.primitive (n.val+1) (WithLp.toLp 2 fun j => v (d,⟨n,j⟩)) i := rfl

theorem onCells_isometry (v : EuclideanSpace ℂ (D × RetainedLabel ι Q)) :
    ‖e.onCells D Q v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [blockSlice_energy (sliceLabels D (RetainedLabel ι Q)),
    blockSlice_energy (sliceLabels D (RetainedLabel ι Q)) v]
  simp only [onCells,alongLabels,blockSlice_alongBlocks,e.onLabels_isometry]

theorem onCells_unitary (D : Type*) [Fintype D] (Q : ℕ) :
    (e.onCells D Q).adjoint ∘L e.onCells D Q = 1 ∧
    e.onCells D Q ∘L (e.onCells D Q).adjoint = 1 := by
  let U := e.onCells D Q
  have h : U.adjoint ∘L U = 1 := (U.norm_map_iff_adjoint_comp_self).mp e.onCells_isometry
  refine ⟨h,?_⟩
  have hi : Function.Injective U := (U.isometry_iff_adjoint_comp_self.mpr h).injective
  have hs : Function.Surjective U := LinearMap.surjective_of_injective (f := U.toLinearMap) hi
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := hs v
  change U ((U.adjoint ∘L U) w) = U w
  rw [h]
  rfl

theorem onCells_constant (u : EuclideanSpace ℂ (RetainedLabel ι Q)) :
    e.onCells D Q (constantCells D u) = constantCells D (e.onLabels Q u) :=
  alongLabels_constant _ _

theorem onCells_adjoint_constant (u : EuclideanSpace ℂ (RetainedLabel ι Q)) :
    (e.onCells D Q).adjoint (constantCells D u) = constantCells D ((e.onLabels Q).adjoint u) := by
  rw [onCells,alongLabels_adjoint,alongLabels_constant]

theorem primitive_sum (v : EuclideanSpace ℂ (PrimitiveLabel ι q)) (z : ι → ZMod q) :
    (∑ i : PrimitiveLabel ι q, finiteCoordinateCharacter i.val (e.residue q z) * v i) =
      ∑ i : PrimitiveLabel ι q, finiteCoordinateCharacter i.val z * e.primitive q v i := by
  have hs := congrArg (fun w : EuclideanSpace ℂ (ι → ZMod q) => w z) (e.primitive_synthesis v)
  change primitiveSynthesis (e.primitive q v) z = primitiveSynthesis v (e.residue q z) at hs
  simpa only [primitiveSynthesis,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,coordinateModeVector,
    WithLp.equiv_symm_apply,mul_comm] using hs.symm

set_option maxHeartbeats 700000 in
theorem synthesis_chart (Q N : ℕ) (c : X → D) (p : X → ι → ℤ) :
    incidenceSynthesis Q N c (e.integer ∘ p) =
      incidenceSynthesis Q N c p ∘L e.onCells D Q := by
  apply ContinuousLinearMap.ext
  intro v
  ext x
  rw [incidenceSynthesis,ContinuousLinearMap.comp_apply,incidenceSynthesis,
    cellSynthesis_apply,cellSynthesis_apply]
  apply congrArg ((Real.sqrt N : ℂ)⁻¹ * ·)
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  have hs : cellResidue (e.integer ∘ p) (n.val+1) x =
      e.residue (n.val+1) (cellResidue p (n.val+1) x) := e.cast _ _
  simp only [retainedCharacter,hs,e.onCells_apply]
  exact e.primitive_sum (WithLp.toLp 2 fun i => v (c x,⟨n,i⟩)) (cellResidue p (n.val+1) x)

end IntegralRowChart

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def latticeRowSplit : (Option M.verticalIndices → ℤ) ≃ (ℤ × M.Vertical (R := ℤ)) :=
  (Equiv.piOptionEquivProd (β := fun _ => ℤ)).trans
    (Equiv.prodCongr (Equiv.refl _) M.verticalLatticeCoordinates)

theorem residueRowSplit_cast (q : ℕ) (z : Option M.verticalIndices → ℤ) :
    M.residueRowSplit q (fun i => (z i : ZMod q)) =
      (((M.latticeRowSplit z).1 : ZMod q),M.verticalCoefficientHom (Int.castRingHom (ZMod q))
        (M.latticeRowSplit z).2) := by
  obtain ⟨w,rfl⟩ := M.latticeRowSplit.symm.surjective z
  rw [Equiv.apply_symm_apply]
  apply (M.residueRowSplit q).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  cases i <;> rfl

variable [M.AxisLaws]

def recenterChart (first : Bool) (g : M.Point ℤ) :
    IntegralRowChart (Option M.verticalIndices) where
  integer := M.latticeRowSplit.trans
    ((if first then M.recenterRowsX g else M.recenterRowsY g).trans M.latticeRowSplit.symm)
  residue q :=
    let h := M.coefficientHom (Int.castRingHom (ZMod q)) g
    (M.residueRowSplit q).trans ((if first then M.recenterRowsX h else M.recenterRowsY h).trans
      (M.residueRowSplit q).symm)
  cast q p := by
    apply (M.residueRowSplit q).injective
    simp only [Equiv.trans_apply,M.residueRowSplit_cast,Equiv.apply_symm_apply]
    cases first
    · exact M.recenterRowsY_natural (Int.castRingHom (ZMod q)) g (M.latticeRowSplit p).1 (M.latticeRowSplit p).2
    · exact M.recenterRowsX_natural (Int.castRingHom (ZMod q)) g (M.latticeRowSplit p).1 (M.latticeRowSplit p).2

/-- Given local row coordinates, recover the physical ones before evaluating
the physical character. -/
def physicalChart (first : Bool) (g : M.Point ℤ) :
    IntegralRowChart (Option M.verticalIndices) :=
  (M.recenterChart first g).symm

theorem physicalChart_countable (first : Bool) :
    (Set.range (M.physicalChart first)).Countable := by
  let := M.finiteIndex
  let : Countable (M.Point ℤ) :=
    (show Function.Injective (Point.coord : M.Point ℤ → M.Index → ℤ) by
      intro x y h; cases x; cases y; cases h; rfl).countable
  exact Set.countable_range _

end GradedModel

namespace IntegralRowChart

variable {ι D X Y : Type*} [Fintype ι] [Fintype D] [Fintype X] [Fintype Y] {Q : ℕ}
  (e f : IntegralRowChart ι)

/-- Averaging over the real cells commutes with the chart unitary. -/
theorem onCells_mean (v : EuclideanSpace ℂ (D × RetainedLabel ι Q)) :
    let E := alongCells (RetainedLabel ι Q) (blockMatrixOperator (cellMean D))
    e.onCells D Q (E v) = E (e.onCells D Q v) := by
  intro E
  let w := fun d : D => (WithLp.toLp 2 fun i => v (d,i) : EuclideanSpace ℂ (RetainedLabel ι Q))
  have he (a : EuclideanSpace ℂ (D × RetainedLabel ι Q)) (d : D) :
      (WithLp.toLp 2 fun i => E a (d,i) : EuclideanSpace ℂ (RetainedLabel ι Q)) =
        (Fintype.card D : ℂ)⁻¹ • ∑ b, (WithLp.toLp 2 fun i => a (b,i) :
          EuclideanSpace ℂ (RetainedLabel ι Q)) := by
    ext i
    change (∑ b, (Fintype.card D : ℂ)⁻¹ * a (b,i)) = _
    rw [← mul_sum,PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  ext ⟨d,i⟩
  rw [onCells,alongLabels_apply,he,map_smul,map_sum]
  change ((Fintype.card D : ℂ)⁻¹ • ∑ b, e.onLabels Q (w b)) i =
    (WithLp.toLp 2 fun j => E (e.onCells D Q v) (d,j) :
      EuclideanSpace ℂ (RetainedLabel ι Q)) i
  rw [he]
  rfl

def transport (T : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
    EuclideanSpace ℂ (D × RetainedLabel ι Q)) :=
  (e.onCells D Q).adjoint ∘L T ∘L f.onCells D Q

theorem transport_bound (T : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
    EuclideanSpace ℂ (D × RetainedLabel ι Q)) :
    ‖e.transport f T‖ ≤ ‖T‖ := by
  have hu (g : IntegralRowChart ι) : ‖g.onCells D Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [g.onCells_isometry,one_mul]
  have he : ‖(e.onCells D Q).adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map _).trans_le (hu e)
  have ht : ‖T ∘L f.onCells D Q‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu f))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans ht)

theorem transport_constant (T : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
    EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0)
    (u : EuclideanSpace ℂ (RetainedLabel ι Q)) :
    e.transport f T (constantCells D u) = 0 ∧
    (e.transport f T).adjoint (constantCells D u) = 0 := by
  constructor
  · simp only [transport,ContinuousLinearMap.comp_apply,onCells_constant,(h _).1,map_zero]
  · simp only [transport,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply,onCells_constant,(h _).2,map_zero]

theorem transport_synthesis (Q N : ℕ) (cX : X → D) (cY : Y → D)
    (pX : X → ι → ℤ) (pY : Y → ι → ℤ)
    (T : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q)) :
    (incidenceSynthesis Q N cX (e.integer ∘ pX) ∘L e.transport f T ∘L
      (incidenceSynthesis Q N cY (f.integer ∘ pY)).adjoint) =
    (incidenceSynthesis Q N cX pX ∘L T ∘L (incidenceSynthesis Q N cY pY).adjoint) := by
  have hu (g : IntegralRowChart ι) (v : EuclideanSpace ℂ (D × RetainedLabel ι Q)) :
      g.onCells D Q ((g.onCells D Q).adjoint v) = v := by
    rw [← ContinuousLinearMap.comp_apply,(g.onCells_unitary D Q).2]
    rfl
  rw [e.synthesis_chart,f.synthesis_chart]
  apply ContinuousLinearMap.ext
  intro v
  simp only [transport,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,hu]

end IntegralRowChart

attribute [local instance high] rowDecidableEq
namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
  {B Q J : ℕ}
local instance chartIndexFintype : Fintype M.Index := M.finiteIndex

def physicalModel (g : M.Point ℤ) (B Q J : ℕ) :
    M.IncidenceCoefficients Q J →L[ℂ] M.IncidenceCoefficients Q J :=
  (M.physicalChart true g).transport (M.physicalChart false g) (M.coefficientModel B Q J)

theorem physicalModel_bound (g : M.Point ℤ) (B Q J : ℕ) :
    ‖M.physicalModel g B Q J‖ ≤ ‖M.cellOperator B J‖ :=
  ((M.physicalChart true g).transport_bound _ _).trans (M.coefficientModel_bound B Q J)

theorem physicalModel_constant (g : M.Point ℤ) (hB : M.IsIncidenceRadius B) (hJ : 0 < J)
    (u : EuclideanSpace ℂ (M.IncidenceLabel Q)) :
    M.physicalModel g B Q J (constantCells _ u) = 0 ∧
    (M.physicalModel g B Q J).adjoint (constantCells _ u) = 0 :=
  (M.physicalChart true g).transport_constant (M.physicalChart false g) _
    (M.coefficientModel_constant hB hJ) u

/-- Using physical characters and conjugating the middle factor gives
the same sampled operator on the two finite row windows. -/
theorem physical_conjugation {X Y : Type*} [Fintype X] [Fintype Y]
    (g : M.Point ℤ) (B Q J N : ℕ) (cX : X → M.CellIndex J) (cY : Y → M.CellIndex J)
    (pX : X → Option M.verticalIndices → ℤ) (pY : Y → Option M.verticalIndices → ℤ) :
    (incidenceSynthesis Q N cX ((M.physicalChart true g).integer ∘ pX) ∘L
      M.physicalModel g B Q J ∘L
      (incidenceSynthesis Q N cY ((M.physicalChart false g).integer ∘ pY)).adjoint) =
      M.sampledModel B Q J N cX cY pX pY :=
  (M.physicalChart true g).transport_synthesis (M.physicalChart false g) Q N cX cY pX pY _

end GradedModel

end NilpotentActions
end
