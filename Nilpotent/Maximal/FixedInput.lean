module

public import Nilpotent.Maximal.ComparisonWalk

/-!
# Fixed input
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical ContDiff InnerProductSpace
namespace NilpotentActions

/-- Frequencies are recorded in one common modulus. Their additive orders
recover the summands in the direct sum. -/
abbrev QuotientLabel (ι : Type*) (r : ℕ) (S : Finset ℕ) :=
  {a : ι → ZMod r // addOrderOf a ∈ S}

section Labels

variable {ι : Type*} [Fintype ι] {r : ℕ} [NeZero r] {S : Finset ℕ}

def quotientFiber (ι : Type*) [Fintype ι] (r : ℕ) [NeZero r] (S : Finset ℕ) (q : ℕ) :=
  univ.filter (fun i : QuotientLabel ι r S => addOrderOf i.val = q)

theorem sum_quotientFiber {A : Type*} [AddCommMonoid A] {q : ℕ} (hq : q ∈ S)
    (f : (ι → ZMod r) → A) :
    ∑ i ∈ quotientFiber ι r S q, f i.val =
      ∑ a ∈ univ.filter (fun a : ι → ZMod r => addOrderOf a = q), f a := by
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro a ha
    have h := (mem_filter.mp ha).2
    exact ⟨⟨a,by rw [h]; exact hq⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem sum_quotientFibers {A : Type*} [AddCommMonoid A] (f : QuotientLabel ι r S → A) :
    (∑ q ∈ S, ∑ i ∈ quotientFiber ι r S q, f i) = ∑ i, f i :=
  sum_fiberwise_of_maps_to (s := univ) (t := S) (g := fun i : QuotientLabel ι r S =>
    addOrderOf i.val) (fun i _ => i.property) f

theorem quotientLabel_card (ι : Type*) [Fintype ι] {B : ℕ} (hS : S ⊆ Icc 1 B)
    (hd : ∀ q ∈ S, q ∣ r) : Fintype.card (QuotientLabel ι r S) ≤ B ^ (Fintype.card ι + 1) := by
  have hq (q : ℕ) (hq : q ∈ S) : (quotientFiber ι r S q).card ≤ B ^ Fintype.card ι := by
    have hqB := mem_Icc.mp (hS hq)
    let : NeZero q := ⟨Nat.ne_of_gt hqB.1⟩
    let U := univ.filter (fun a : ι → ZMod r => addOrderOf a = q)
    have hU : U ⊆ univ.image (fun a : ι → ZMod q => liftFrequency r ∘ a) := by
      intro a ha
      obtain ⟨b,_,hb⟩ := order_eq_liftFrequency (hd q hq) a (mem_filter.mp ha).2
      exact mem_image.mpr ⟨b,mem_univ _,hb⟩
    have hc : (quotientFiber ι r S q).card = U.card := by
      simpa [U] using sum_quotientFiber hq (fun _ : ι → ZMod r => (1 : ℕ))
    rw [hc]
    refine (card_le_card hU).trans (card_image_le.trans ?_)
    rw [card_univ,Fintype.card_fun,ZMod.card]
    exact Nat.pow_le_pow_left hqB.2 _
  have hs : S.card ≤ B := by simpa [Nat.card_Icc] using card_le_card hS
  calc
    _ = ∑ q ∈ S, (quotientFiber ι r S q).card := by
      simpa using (sum_quotientFibers (fun _ : QuotientLabel ι r S => (1 : ℕ))).symm
    _ ≤ ∑ _q ∈ S, B ^ Fintype.card ι := sum_le_sum hq
    _ ≤ _ := by rw [sum_const,smul_eq_mul,pow_succ']; exact Nat.mul_le_mul_right _ hs

end Labels

def blockMatrixOperator {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  A.toEuclideanLin.toContinuousLinearMap

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {r : ℕ} [NeZero r] {S : Finset ℕ}
local instance quotientIndexFintype : Fintype M.Index := M.finiteIndex
local instance quotientPointFintype : Fintype (M.Point (ZMod r)) := M.periodFintype

abbrev QuotientData (r : ℕ) [NeZero r] := EuclideanSpace ℂ (M.Point (ZMod r))
abbrev QuotientCoeffs (r : ℕ) [NeZero r] (S : Finset ℕ) :=
  EuclideanSpace ℂ (QuotientLabel M.Index r S)

def quotientCharacter (a : M.Index → ZMod r) : M.QuotientData r :=
  WithLp.toLp 2 fun x => finiteCoordinateCharacter a x.coord

def quotientCoeff (a : M.Index → ZMod r) (f : M.QuotientData r) : ℂ :=
  (Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹ * ⟪M.quotientCharacter a,f⟫_ℂ

def quotientSynthesis (q : ℕ) (v : M.QuotientCoeffs r S) : M.QuotientData r :=
  ∑ i ∈ quotientFiber M.Index r S q, v i • M.quotientCharacter i.val

omit [M.ProductLaws] in
theorem quotientSynthesis_apply (q : ℕ) (v : M.QuotientCoeffs r S) (x : M.Point (ZMod r)) :
    M.quotientSynthesis q v x =
      ∑ i ∈ quotientFiber M.Index r S q, M.quotientCharacter i.val x * v i := by
  simp only [quotientSynthesis,WithLp.ofLp_sum,Finset.sum_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [M.ProductLaws] in
theorem quotientCharacter_inner (a b : M.Index → ZMod r) :
    ⟪M.quotientCharacter a, M.quotientCharacter b⟫_ℂ =
      if a = b then (Fintype.card (M.Point (ZMod r)) : ℂ) else 0 := by
  let e : M.Point (ZMod r) ≃ (M.Index → ZMod r) :=
    ⟨Point.coord,fun z => ⟨z⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e, ← coordinateCharacter_orthogonal, PiLp.inner_apply]
  simp only [RCLike.inner_apply',starRingEnd_apply]
  exact Equiv.sum_comp e (fun x => star (finiteCoordinateCharacter a x) * finiteCoordinateCharacter b x)

omit [M.ProductLaws] in
theorem quotientSynthesis_inner (q : ℕ) (v : M.QuotientCoeffs r S)
    (i : QuotientLabel M.Index r S) (hi : i ∈ quotientFiber M.Index r S q) :
    ⟪M.quotientCharacter i.val,M.quotientSynthesis q v⟫_ℂ =
      v i * (Fintype.card (M.Point (ZMod r)) : ℂ) := by
  rw [quotientSynthesis, inner_sum, sum_eq_single_of_mem i hi]
  · rw [inner_smul_right, M.quotientCharacter_inner, ite_eq_left rfl]
  · intro j _ hj
    rw [inner_smul_right, M.quotientCharacter_inner,
      ite_eq_right (show i.val ≠ j.val from fun h => hj (Subtype.ext h.symm)), mul_zero]

omit [M.ProductLaws] in
theorem quotientSynthesis_energy (q : ℕ) (v : M.QuotientCoeffs r S) :
    ‖M.quotientSynthesis q v‖ ^ 2 =
      (Fintype.card (M.Point (ZMod r)) : ℝ) * ∑ i ∈ quotientFiber M.Index r S q, ‖v i‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), mul_sum]
  nth_rw 1 [quotientSynthesis]
  rw [sum_inner, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_smul_left, M.quotientSynthesis_inner q v i hi, ← mul_assoc,
    mul_comm _ (v i), Complex.mul_conj]
  change (↑(Complex.normSq (v i)) * (Fintype.card (M.Point (ZMod r)) : ℂ)).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.natCast_re,Complex.normSq_eq_norm_sq,mul_comm]

theorem quotientProjection_sum {q : ℕ} (hq : q ∈ S) (hd : q ∣ r) (f : M.QuotientData r)
    (x : M.Point (ZMod r)) :
    M.finiteOrderProjectionOperator q f x =
      ∑ i ∈ quotientFiber M.Index r S q, M.quotientCharacter i.val x * M.quotientCoeff i.val f := by
  rw [finiteOrderProjectionOperator,finiteLeftSampleOperator_apply,M.orderProjection_sample q hd]
  rw [sum_quotientFiber hq (fun a => M.quotientCharacter a x * M.quotientCoeff a f)]
  unfold orderProjection orderPairKernel orderKernel quotientCoeff
  simp only [PiLp.inner_apply,RCLike.inner_apply',starRingEnd_apply,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [sub_eq_add_neg, finiteCoordinateCharacter_add,coordinateCharacter_neg]
  change _ = finiteCoordinateCharacter a x.coord *
    ((Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹ * (star (finiteCoordinateCharacter a y.coord) * f y))
  ring

theorem quotientProjection_synthesis {q : ℕ} (hq : q ∈ S) (hd : q ∣ r) (v : M.QuotientCoeffs r S) :
    M.finiteOrderProjectionOperator q (M.quotientSynthesis q v) = M.quotientSynthesis q v := by
  ext x
  rw [M.quotientProjection_sum hq hd, M.quotientSynthesis_apply]
  refine sum_congr rfl fun i hi => ?_
  have hc : (Fintype.card (M.Point (ZMod r)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [quotientCoeff,M.quotientSynthesis_inner _ _ i hi,mul_comm (v i),inv_mul_cancel_left₀ hc]

def quotientAverage (r : ℕ) [NeZero r] : M.QuotientData r →ₗ[ℂ] M.QuotientData r :=
  finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) M.finiteHorizontalDensity

/-- The matrix uses probability-normalized Fourier coefficients on the quotient. -/
def quotientMatrix (r : ℕ) [NeZero r] (S : Finset ℕ) :
    Matrix (QuotientLabel M.Index r S) (QuotientLabel M.Index r S) ℂ :=
  fun i j => if addOrderOf j.val = addOrderOf i.val then
    M.quotientCoeff i.val (M.quotientAverage r (M.quotientCharacter j.val)) else 0

def quotientOperator (r : ℕ) [NeZero r] (S : Finset ℕ) :
    M.QuotientCoeffs r S →L[ℂ] M.QuotientCoeffs r S :=
  blockMatrixOperator (M.quotientMatrix r S)

theorem quotientOperator_apply (v : M.QuotientCoeffs r S) (i : QuotientLabel M.Index r S) :
    M.quotientOperator r S v i = M.quotientCoeff i.val
      (M.quotientAverage r (M.quotientSynthesis (addOrderOf i.val) v)) := by
  change (∑ j, M.quotientMatrix r S i j * v j) = _
  simp only [quotientMatrix,ite_mul,zero_mul,← sum_filter,quotientCoeff,quotientSynthesis,
    quotientFiber,map_sum,map_smul,inner_sum,inner_smul_right,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem quotientSynthesis_operator {q : ℕ} (hq : q ∈ S) (hd : q ∣ r)
    (v : M.QuotientCoeffs r S) :
    M.quotientSynthesis q (M.quotientOperator r S v) =
      M.quotientAverage r (M.quotientSynthesis q v) := by
  let P := M.finiteOrderProjectionOperator (r := r) q
  let U := M.quotientAverage r
  have hc : Commute P U := M.finiteOrderProjection_commuteSample q hd _ _
  calc
    _ = P (U (M.quotientSynthesis q v)) := by
      ext x
      rw [M.quotientSynthesis_apply, M.quotientProjection_sum hq hd]
      refine sum_congr rfl fun i hi => ?_
      rw [M.quotientOperator_apply, (mem_filter.mp hi).2]
    _ = U (P (M.quotientSynthesis q v)) := DFunLike.congr_fun hc.eq _
    _ = _ := by rw [show P (M.quotientSynthesis q v) = _ from M.quotientProjection_synthesis hq hd v]

theorem quotientSynthesis_orderDensity {q : ℕ} (hq : q ∈ S) (hd : q ∣ r)
    (v : M.QuotientCoeffs r S) :
    M.quotientSynthesis q (M.quotientOperator r S v) =
      finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
        (M.horizontalOrderDensity q) (M.quotientSynthesis q v) := by
  have hT : M.quotientAverage r * M.finiteOrderProjectionOperator q =
      finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
        (M.horizontalOrderDensity q) := by
    rw [quotientAverage, finiteOrderProjectionOperator, finiteLeftSampleOperator_mul]
    rfl
  rw [M.quotientSynthesis_operator hq hd, ← hT]
  change _ = M.quotientAverage r (M.finiteOrderProjectionOperator q (M.quotientSynthesis q v))
  rw [M.quotientProjection_synthesis hq hd]

theorem quotientOperator_norm (hd : ∀ q ∈ S, q ∣ r) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ q ∈ S, M.horizontalQuotientNorm q r ≤ B) :
    ‖M.quotientOperator r S‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← sum_quotientFibers, ← sum_quotientFibers (fun i => ‖v i‖^2), mul_sum]
  refine sum_le_sum fun q hq => ?_
  let T := finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
    (M.horizontalOrderDensity (r := r) q)
  have h : ‖T (M.quotientSynthesis q v)‖ ≤ B * ‖M.quotientSynthesis q v‖ :=
    T.toContinuousLinearMap.le_of_opNorm_le (hT q hq) _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold T at h2
  rw [← M.quotientSynthesis_orderDensity hq (hd q hq), M.quotientSynthesis_energy,
    mul_pow, M.quotientSynthesis_energy, mul_left_comm (B^2)] at h2
  exact (mul_le_mul_iff_right₀ (by positivity :
    0 < (Fintype.card (M.Point (ZMod r)) : ℝ))).mp h2

theorem quotientSynthesis_conjugate {q : ℕ} (hq : q ∈ S) (hd : q ∣ r)
    (x z : M.Point (ZMod r)) :
    M.quotientSynthesis q (WithLp.toLp 2 fun i : QuotientLabel M.Index r S =>
      star (M.quotientCharacter i.val z)) x = M.orderDelta q (z*x⁻¹) := by
  rw [← M.orderPairKernel_eq_delta q hd, M.orderPairKernel_symm q hd, M.quotientSynthesis_apply]
  change (∑ i ∈ quotientFiber M.Index r S q,
    M.quotientCharacter i.val x * star (M.quotientCharacter i.val z)) = _
  rw [sum_quotientFiber hq (fun a => M.quotientCharacter a x * star (M.quotientCharacter a z))]
  unfold orderPairKernel orderKernel
  refine sum_congr rfl fun a _ => ?_
  rw [sub_eq_add_neg,finiteCoordinateCharacter_add,coordinateCharacter_neg]
  rfl

/-- Evaluate at output g and input hg. The inverse in the convolution then
removes the common factor g. -/
theorem quotientKernel (hd : ∀ q ∈ S, q ∣ r) (g h : M.Point (ZMod r)) :
    (∑ q ∈ S, M.horizontalOrderDensity q h) =
      ∑ i, M.quotientCharacter i.val g * (M.quotientOperator r S (WithLp.toLp 2
        fun j => star (M.quotientCharacter j.val (h*g)))) i := by
  rw [← sum_quotientFibers]
  refine sum_congr rfl fun q hq => ?_
  rw [← M.quotientSynthesis_apply, M.quotientSynthesis_operator hq (hd q hq),
    quotientAverage, finiteLeftSampleOperator_apply, finiteLeftSample,
    horizontalOrderDensity, finiteSampleConvolution]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [M.quotientSynthesis_conjugate hq (hd q hq),mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def quotientOrderEntry (q : ℕ) (a b : M.Index → ZMod r) : ℂ :=
  M.quotientCoeff a (finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
    (M.horizontalOrderDensity q) (M.quotientCharacter b))

theorem quotientMatrix_entry (i j : QuotientLabel M.Index r S) :
    M.quotientMatrix r S i j = if addOrderOf j.val = addOrderOf i.val then
      M.quotientOrderEntry (addOrderOf j.val) i.val j.val else 0 := by
  let q := addOrderOf j.val
  have hq := coordinate_addOrderOf_dvd j.val
  have hP : M.finiteOrderProjectionOperator q (M.quotientCharacter j.val) =
      M.quotientCharacter j.val := by
    ext x
    rw [finiteOrderProjectionOperator, finiteLeftSampleOperator_apply, M.orderProjection_sample q hq,
      M.orderProjection_coordinates]
    change coordinateOrderProjection q (coordinateModeVector j.val) x.coord = _
    rw [coordinateOrderProjection_mode,ite_eq_left (show addOrderOf j.val = q from rfl)]
    rfl
  have hT : M.quotientAverage r * M.finiteOrderProjectionOperator q =
      finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
        (M.horizontalOrderDensity q) := by
    rw [quotientAverage, finiteOrderProjectionOperator, finiteLeftSampleOperator_mul]
    rfl
  unfold quotientMatrix quotientOrderEntry
  rw [← hT]
  simp only [mul_apply_eq_comp, hP]

variable [M.AxisLaws]

omit [M.AxisLaws] in
theorem quotientMean_reduce {q : ℕ} [NeZero q] (hd : q ∣ r) (f : M.Point (ZMod q) → ℂ) :
    (Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹ * (∑ x, f (M.reducePeriod hd x)) =
      (Fintype.card (M.Point (ZMod q)) : ℂ)⁻¹ * ∑ x, f x := by
  let G := M.Point (ZMod r)
  let H := M.Point (ZMod q)
  let π := M.reducePeriod hd
  have he := normalized_sum_comp_surjective (G := Additive G) (H := Additive H)
    π.toAdditive (M.reducePeriod_surjective hd) (fun a => f a.toMul)
  let eG : G ≃ Additive G := ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
  let eH : H ≃ Additive H := ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_congr eG,← Fintype.card_congr eH,
    ← eG.sum_comp (fun a : Additive G => f ((π.toAdditive a).toMul)),
    ← eH.sum_comp (fun a : Additive H => f a.toMul)] at he
  exact he

omit [M.AxisLaws] [M.ProductLaws] in
theorem quotientCharacter_reduce {q : ℕ} [NeZero q] (hd : q ∣ r) (a : M.Index → ZMod q)
    (x : M.Point (ZMod r)) :
    M.quotientCharacter (liftFrequency r ∘ a) x =
      M.quotientCharacter a ⟨reduceCoordinates hd M.Index x.coord⟩ :=
  finiteCoordinateCharacter_lift hd a x.coord

/-- On characters of order q each nonzero block is computed on Γ_q itself. -/
theorem quotientOrderEntry_reduce {q : ℕ} [NeZero q] (hd : q ∣ r) (a b : M.Index → ZMod q) :
    M.quotientOrderEntry q (liftFrequency r ∘ a) (liftFrequency r ∘ b) =
      M.quotientOrderEntry q a b := by
  have hχ (c : M.Index → ZMod q) (x : M.Point (ZMod r)) :
      M.quotientCharacter (liftFrequency r ∘ c) x =
        M.quotientCharacter c (M.reducePeriod hd x) := M.quotientCharacter_reduce hd c x
  have hT (x : M.Point (ZMod r)) :
      finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
        (M.horizontalOrderDensity q) (M.quotientCharacter (liftFrequency r ∘ b)) x =
      finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹)
        (M.horizontalOrderDensity q) (M.quotientCharacter b) (M.reducePeriod hd x) := by
    simp only [finiteLeftSampleOperator_apply,finiteLeftSample,Complex.ofReal_inv,
      Complex.ofReal_natCast,hχ,map_mul]
    rw [← M.quotientMean_reduce hd (fun y => M.horizontalOrderDensity q y *
      M.quotientCharacter b (y * M.reducePeriod hd x))]
    exact congrArg (_ * ·) (sum_congr rfl fun y _ => by rw [M.horizontalOrderDensity_reduce hd y])
  simp only [quotientOrderEntry,quotientCoeff,PiLp.inner_apply,RCLike.inner_apply',
    starRingEnd_apply,hχ,hT]
  exact M.quotientMean_reduce hd (fun x => star (M.quotientCharacter a x) *
    finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod q)) : ℝ)⁻¹)
      (M.horizontalOrderDensity q) (M.quotientCharacter b) x)

/-- The q block on the common quotient is the matrix of R(m_q) on the
primitive characters modulo q, in the same order on the two sides. -/
theorem quotientMatrix_block {q : ℕ} [NeZero q] (hq : q ∈ S) (hd : q ∣ r)
    (a b : M.Index → ZMod q) (ha : addOrderOf a = q) (hb : addOrderOf b = q) :
    M.quotientMatrix r S ⟨liftFrequency r ∘ a,by rw [coordinateLift_order hd,ha]; exact hq⟩
      ⟨liftFrequency r ∘ b,by rw [coordinateLift_order hd,hb]; exact hq⟩ =
      M.quotientOrderEntry q a b := by
  rw [M.quotientMatrix_entry]
  simp only [coordinateLift_order hd,ha,hb,ite_true]
  exact M.quotientOrderEntry_reduce hd a b

theorem quotientKernel_lattice (hd : ∀ q ∈ S, q ∣ r) (g h : M.Point ℤ) :
    (∑ q ∈ S, M.latticeHorizontalOrder q h.coord) =
      ∑ i, M.latticeCoordinateCharacter i.val g * (M.quotientOperator r S (WithLp.toLp 2
        fun j => star (M.latticeCoordinateCharacter j.val (h*g)))) i := by
  have hS (q : ℕ) (hq : q ∈ S) :
      M.latticeHorizontalOrder q h.coord = M.horizontalOrderDensity q (M.reduceIntegerPoint r h) := by
    have hq₀ := Nat.pos_of_dvd_of_pos (hd q hq) (NeZero.pos r)
    let : NeZero q := ⟨hq₀.ne'⟩
    rw [latticeHorizontalOrder, dite_eq_left hq₀, M.horizontalOrderDensity_reduce (hd q hq),
      M.reducePeriod_integer]
  rw [sum_congr rfl hS, M.quotientKernel hd, ← map_mul]
  rfl

theorem quotientMatrix_kernel (hd : ∀ q ∈ S, q ∣ r) (g h : M.Point ℤ) :
    (∑ q ∈ S, M.latticeHorizontalOrder q h.coord) =
      ∑ i : QuotientLabel M.Index r S, ∑ j : QuotientLabel M.Index r S,
        M.latticeCoordinateCharacter i.val g * M.quotientMatrix r S i j *
          star (M.latticeCoordinateCharacter j.val (h*g)) := by
  rw [M.quotientKernel_lattice hd]
  refine sum_congr rfl fun i _ => ?_
  change M.latticeCoordinateCharacter i.val g *
    (∑ j, M.quotientMatrix r S i j * star (M.latticeCoordinateCharacter j.val (h*g))) = _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

def horizontalBlockOrders (Q : ℕ) (high : Bool) : Finset ℕ :=
  if high then Ioc Q (2*Q) else Icc 1 Q

/-- The factorial is a common period only. The size of the coefficient space
is controlled by the orders of the individual frequencies. -/
def QuotientBlockBounds (c C : ℝ) (Q : ℕ) (high : Bool) : Prop :=
    let r := (2*Q).factorial
    letI : NeZero r := ⟨(Nat.factorial_pos _).ne'⟩
    let S := horizontalBlockOrders Q high
    let n := Fintype.card M.Index
    let I := QuotientLabel M.Index r S
    let freq : I → M.Index → ZMod r := Subtype.val
    Function.Injective freq ∧ (∀ i, addOrderOf (freq i) ≤ 2*Q) ∧
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^(n+1) * (Q : ℝ)^(n+1) ∧
    ‖M.quotientOperator r S‖ ≤ (if high then C*(Q : ℝ)^(-c) else C) ∧
    (∀ g h : M.Point ℤ, (∑ q ∈ S, M.latticeHorizontalOrder q h.coord) =
      ∑ i : I, ∑ j : I, M.latticeCoordinateCharacter (freq i) g * M.quotientMatrix r S i j *
        star (M.latticeCoordinateCharacter (freq j) (h*g))) ∧
    ∀ g h : M.Point ℤ, (∑ q ∈ S, M.latticeHorizontalOrder q h.coord) =
      ∑ i : I, M.latticeCoordinateCharacter (freq i) g * (M.quotientOperator r S (WithLp.toLp 2
        fun j => star (M.latticeCoordinateCharacter (freq j) (h*g)))) i

set_option maxHeartbeats 900000 in
theorem quotientBlocks_of_bound {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hT : ∀ {q r : ℕ} [NeZero r], q ∣ r → M.horizontalQuotientNorm q r ≤ C*(q : ℝ)^(-c))
    (Q : ℕ) (hQ : 2 ≤ Q) (high : Bool) : M.QuotientBlockBounds c C Q high := by
  unfold QuotientBlockBounds
  intro r S n I freq
  let : NeZero r := ⟨(Nat.factorial_pos _).ne'⟩
  have hS : S ⊆ Icc 1 (2*Q) := by
    intro q hq
    cases high <;> simp [S,horizontalBlockOrders] at hq ⊢ <;> omega
  have hd (q : ℕ) (hq : q ∈ S) : q ∣ r :=
    Nat.dvd_factorial (mem_Icc.mp (hS hq)).1 (mem_Icc.mp (hS hq)).2
  refine ⟨Subtype.val_injective,fun i => (mem_Icc.mp (hS i.property)).2, ?_, ?_,
    M.quotientMatrix_kernel hd,M.quotientKernel_lattice hd⟩
  · rw [← mul_pow]
    exact_mod_cast quotientLabel_card M.Index hS hd
  · have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    apply M.quotientOperator_norm hd (by split <;> positivity)
    intro q hq
    refine (hT (hd q hq)).trans ?_
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp (hS hq)).1
    split
    · rename_i hhigh
      have hQq : Q ≤ q := (mem_Ioc.mp (show q ∈ Ioc Q (2*Q) by
        simpa [S,horizontalBlockOrders,hhigh] using hq)).1.le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast hQq) (by linarith)) hC
    · exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hq₁ (by linarith))

/-- Both intervals use the same exponent
and constant from the finite horizontal estimate. -/
theorem quotientBlocks [M.BracketLaws] (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ Q : ℕ, 2 ≤ Q → ∀ high : Bool,
      M.QuotientBlockBounds c C Q high := by
  obtain ⟨c,hc,C,hC,hT⟩ := M.horizontalFinite ψ hd hψ h0 hB hs
  exact ⟨c,hc,C,hC,M.quotientBlocks_of_bound hc hC hT⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ENNReal InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {I : Type*} [Fintype I] {r Q : ℕ} [NeZero r]

def boxCoefficient (freq : I → M.Index → ZMod r) (Q : ℕ)
    (F : M.Point ℤ → ℂ) (g : M.Point ℤ) (i : I) : ℂ :=
  letI := M.finiteIndex
  let n := Fintype.card M.Index
  let H := Q^(n+6)
  let μ := ((H : ℝ)^n)⁻¹
  ∑ u ∈ naturalCoordinateBox M.Index H, (μ : ℂ)*
    star (M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g))*F (M.latticeBoxPoint u*g)

def boxSynthesis (freq : I → M.Index → ZMod r) (g : M.Point ℤ)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (a : EuclideanSpace ℂ I) (u : M.Index → ℕ) : ℂ :=
  ∑ i, M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g)*(D a) i

theorem boxSynthesis_sup (freq : I → M.Index → ZMod r) (g : M.Point ℤ)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (a : EuclideanSpace ℂ I) (u : M.Index → ℕ) :
    ‖M.boxSynthesis freq g D a u‖ ≤ Real.sqrt (Fintype.card I)*(‖D‖*‖a‖) := by
  unfold boxSynthesis
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,M.norm_latticeCoordinateCharacter]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : I => (1 : ℝ)) (fun i => ‖D a i‖)
  rw [← EuclideanSpace.norm_sq_eq,Real.sqrt_sq (norm_nonneg _)] at h
  simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (D.le_opNorm a) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1500000 in
/-- Use the same box in the demodulated averages and the synthesis map.
The analysis estimate holds for every counting square-summable input. -/
theorem boxAnalysisSynthesis (hQ : 2 ≤ Q)
    (freq : I → M.Index → ZMod r) (hfreq : Function.Injective freq)
    (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q) {C : ℝ} (hC : 0 ≤ C)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let H := Q^(n+6)
    let U := naturalCoordinateBox M.Index H
    let μ := ((H : ℝ)^n)⁻¹
    let K : ℝ := 1+4*n*C
    (Fintype.card I : ℝ) ≤ C*(Q : ℝ)^(n+1) →
    (∀ F : M.LatticeL2, Summable (fun g => ∑ i, ‖M.boxCoefficient freq Q F g i‖^2) ∧
      (∑' g, ∑ i, ‖M.boxCoefficient freq Q F g i‖^2) ≤ K*‖F‖^2) ∧
    (∀ g a, (∑ u ∈ U, μ*‖M.boxSynthesis freq g D a u‖^2) ≤ K*(‖D‖*‖a‖)^2) ∧
    ∀ g a u, ‖M.boxSynthesis freq g D a u‖ ≤ Real.sqrt (Fintype.card I)*(‖D‖*‖a‖) := by
  letI := M.finiteIndex
  intro n H U μ K hCount
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨?_,?_,fun g => M.boxSynthesis_sup freq g D⟩
  · intro F
    let E (g : M.Point ℤ) := ∑ i, ‖M.boxCoefficient freq Q F g i‖^2
    have hE : 0 ≤ E := fun _ => sum_nonneg fun _ _ => sq_nonneg _
    have hF : HasSum (fun g => ‖F g‖^2) (‖F‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) F
    have hWindow (S : Finset (M.Point ℤ)) : ∑ g ∈ S, E g ≤ K*‖F‖^2 := by
      calc
        _ ≤ ∑ g ∈ S, K*(∑ u ∈ U, μ*‖F (M.latticeBoxPoint u*g)‖^2) := by
          refine sum_le_sum fun g _ => ?_
          exact (M.boxBessel hQ freq hfreq hOrder hC g hCount).2 (fun u => F (M.latticeBoxPoint u*g))
        _ = K*(∑ u ∈ U, μ*(∑ g ∈ S, ‖F (M.latticeBoxPoint u*g)‖^2)) := by
          rw [← mul_sum,sum_comm]
          simp_rw [mul_sum]
        _ ≤ K*(∑ _ ∈ U, μ*‖F‖^2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left ?_ (by dsimp [μ]; positivity)) hK
          let e := Equiv.mulLeft (M.latticeBoxPoint u)
          have h := hF.summable.sum_le_tsum (S.map e.toEmbedding) (fun g _ => sq_nonneg _)
          rw [sum_map,hF.tsum_eq] at h
          exact h
        _ = _ := by
          have hH : 0 < H := pow_pos (by omega) _
          have hMass : (∑ _ ∈ U, μ) = 1 := by
            rw [sum_const,nsmul_eq_mul,card_naturalCoordinateBox,Nat.cast_pow]
            exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hH.ne'))
          rw [← sum_mul,hMass,one_mul]
    exact ⟨summable_of_sum_le hE hWindow,Real.tsum_le_of_sum_le hE hWindow⟩
  · intro g a
    have h := (M.boxBessel hQ freq hfreq hOrder hC g hCount).1 (D a)
    rw [← EuclideanSpace.norm_sq_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm a) 2) hK)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E]

/-- A maximal separated subset covers the path. Ordering its indices lets
the variation control its size, with no choice of a greedy enumeration. -/
theorem variationNet {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht₁ : t ≤ 1)
    (T : Finset ι) (a : ι → E) (hV : 0 < finiteVariation r T a) :
    ∃ S ⊆ T, (S.card : ℝ) ≤ 2*t^(-r) ∧
      ∀ i ∈ T, ∃ j ∈ S, ‖a i - a j‖ ≤ t*finiteVariation r T a := by
  let V := finiteVariation r T a
  let sep (S : Finset ι) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t*V ≤ ‖a i-a j‖
  let P := T.powerset.filter sep
  have hP : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun i hi => (notMem_empty i hi).elim⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image P card hP
  obtain ⟨hs,hsep⟩ := mem_filter.mp hS
  have hST := mem_powerset.mp hs
  refine ⟨S,hST,?_,?_⟩
  · have h := finiteVariation_separated hr hST a (δ := t*V) (mul_nonneg ht.le hV.le) (by
      intro p hp
      obtain ⟨hi,hj,hij,_⟩ := mem_variationEdges.mp hp
      exact hsep _ hj _ hi hij.ne')
    rw [Real.mul_rpow ht.le hV.le,← mul_assoc] at h
    have h' : ((S.card-1 : ℕ) : ℝ) * t^r ≤ 1 := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hV r)
      rw [one_mul]
      exact h
    have hh : ((S.card-1 : ℕ) : ℝ) ≤ t^(-r) := by
      rw [Real.rpow_neg ht.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos ht r)]
      exact h'
    have hc : (S.card : ℝ) ≤ ((S.card-1 : ℕ) : ℝ)+1 := by exact_mod_cast (by omega : S.card ≤ S.card-1+1)
    have hu : 1 ≤ t^(-r) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr hr.le)
    linarith
  · intro i hi
    by_contra! h
    have hn : i ∉ S := fun his => (h i his).not_ge (by rw [sub_self,norm_zero]; exact mul_nonneg ht.le hV.le)
    have hx : insert i S ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hST),?_⟩
      intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
      · exact (hjk rfl).elim
      · exact (h k hk').le
      · rw [norm_sub_rev]; exact (h j hj').le
      · exact hsep _ hj' _ hk' hjk
    have := hmax _ hx
    rw [card_insert_of_notMem hn] at this
    omega

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {Ω ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E]

theorem chain_add_sq (U : Finset Ω) {μ A B : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : Ω → ℝ) (hf : (∑ u ∈ U, μ*(f u)^2) ≤ A^2)
    (hg : (∑ u ∈ U, μ*(g u)^2) ≤ B^2) :
    (∑ u ∈ U, μ*(f u+g u)^2) ≤ (A+B)^2 := by
  let F u := Real.sqrt μ * f u
  let G u := Real.sqrt μ * g u
  have hF : Real.sqrt (∑ u ∈ U, (F u)^2) ≤ A := by
    simp only [F,mul_pow,Real.sq_sqrt hμ]
    exact Real.sqrt_le_iff.mpr ⟨hA,hf⟩
  have hG : Real.sqrt (∑ u ∈ U, (G u)^2) ≤ B := by
    simp only [G,mul_pow,Real.sq_sqrt hμ]
    exact Real.sqrt_le_iff.mpr ⟨hB,hg⟩
  have hs := (Real.sum_mul_le_sqrt_mul_sqrt U F G).trans
    (mul_le_mul hF hG (Real.sqrt_nonneg _) hA)
  have he (u : Ω) : μ*(f u+g u)^2 = μ*(f u)^2+μ*(g u)^2+2*(F u*G u) := by
    have hx : F u*G u = μ*(f u*g u) := by
      dsimp only [F,G]
      rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hμ]
    rw [hx]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum (a := (2:ℝ))]
  linarith

def chainCost (r : ℝ) : ℝ := 3/(1-2^(1-r/2))

theorem chainCost_pos {r : ℝ} (hr : 2 < r) : 0 < chainCost r :=
  div_pos (by norm_num) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

theorem chainCost_step {r t : ℝ} (hr : 2 < r) (ht : 0 < t) :
    chainCost r * (2*t)^(1-r/2) + 3*t^(1-r/2) = chainCost r * t^(1-r/2) := by
  have h : (2:ℝ)^(1-r/2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]
  have hn := (sub_pos.mpr h).ne'
  have hc : chainCost r * (1-2^(1-r/2)) = 3 := div_mul_cancel₀ _ hn
  linear_combination -(t^(1-r/2))*hc

omit [LinearOrder ι] in
theorem chain_links (U : Finset Ω) {μ K t V r : ℝ} (_hμ : 0 ≤ μ)
    (ht : 0 < t) (hK : 0 ≤ K)
    (L : E → Ω → ℂ) (hL : ∀ v, (∑ u ∈ U, μ*‖L v u‖^2) ≤ (K*‖v‖)^2)
    (S : Finset ι) (hs : (S.card : ℝ) ≤ 2*t^(-r))
    (b : ι → E) (hb : ∀ i ∈ S, ‖b i‖ ≤ 2*t*V) :
    (∑ u ∈ U, μ*(Real.sqrt (∑ i ∈ S, ‖L (b i) u‖^2))^2) ≤
      (3*t^(1-r/2)*(K*V))^2 := by
  have he : (t^(1-r/2))^2 = t^(-r)*t^2 := by
    rw [← Real.rpow_mul_natCast ht.le]
    rw [show (1-r/2)*(↑(2:ℕ):ℝ) = -r+2 by norm_num; ring,
      Real.rpow_add ht,Real.rpow_two]
  calc
    _ = ∑ i ∈ S, ∑ u ∈ U, μ*‖L (b i) u‖^2 := by
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum]
    _ ≤ ∑ _i ∈ S, (K*(2*t*V))^2 := by
      exact sum_le_sum fun i hi => (hL _).trans
        (pow_le_pow_left₀ (mul_nonneg hK (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hb i hi) hK) _)
    _ ≤ (2*t^(-r))*(K*(2*t*V))^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow (3*t^(1-r/2)),mul_pow (3:ℝ),he]
      linarith [show 0 ≤ t^(-r)*t^2*K^2*V^2 by positivity]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {Ω ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E]

/-- Build a common pointwise majorant for all net representatives, starting
at the coarsest scale. Its cost is a geometric sum with ratio 2^(1-r/2). -/
theorem chain_approx (U : Finset Ω) {μ K r : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    (hr : 2 < r) (T : Finset ι) (a : ι → E) (hV : 0 < finiteVariation r T a)
    (L : E → Ω → ℂ) (hsub : ∀ a b u, L (a-b) u = L a u-L b u)
    (hL : ∀ v, (∑ u ∈ U, μ*‖L v u‖^2) ≤ (K*‖v‖)^2)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (hn : 1 ≤ 2^n*t) :
    let V := finiteVariation r T a
    ∃ F : Ω → ℝ, (∑ u ∈ U, μ*(F u)^2) ≤ (chainCost r*t^(1-r/2)*(K*V))^2 ∧
      ∀ i ∈ T, ∃ v, ‖a i-v‖ ≤ t*V ∧ ∀ u, ‖L v u‖ ≤ F u := by
  intro V
  induction n generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hn
    refine ⟨fun _ => 0,by simp [sq_nonneg],?_⟩
    intro i hi
    refine ⟨0,?_,?_⟩
    · rw [sub_zero]
      exact (norm_le_finiteVariation hi r a).trans (le_mul_of_one_le_left hV.le hn)
    · intro u
      have hz := hsub 0 0 u
      rw [sub_zero,sub_self] at hz
      rw [hz,norm_zero]
  | succ n ih =>
    have hn' : 1 ≤ 2^n*(2*t) := by rw [pow_succ,mul_assoc] at hn; exact hn
    by_cases h1 : 1 ≤ t
    · refine ⟨fun _ => 0,by simp [sq_nonneg],?_⟩
      intro i hi
      refine ⟨0,?_,?_⟩
      · rw [sub_zero]
        exact (norm_le_finiteVariation hi r a).trans (le_mul_of_one_le_left hV.le h1)
      · intro u
        have hz := hsub 0 0 u
        rw [sub_zero,sub_self] at hz
        rw [hz,norm_zero]
    obtain ⟨F,hF,hcov⟩ := ih (by positivity : 0 < 2*t) hn'
    obtain ⟨S,hST,hs,hS⟩ := variationNet (by linarith : 0 < r) ht (le_of_not_ge h1) T a hV
    choose! v hv hvF using hcov
    let b i := a i-v i
    let G u := Real.sqrt (∑ i ∈ S, ‖L (b i) u‖^2)
    have hG : (∑ u ∈ U, μ*(G u)^2) ≤ (3*t^(1-r/2)*(K*V))^2 :=
      chain_links U hμ ht hK L hL S hs b (fun i hi => hv i (hST hi))
    have hC := chainCost_pos hr
    have hV' : 0 < V := hV
    refine ⟨fun u => F u+G u,?_,?_⟩
    · refine (chain_add_sq U hμ (by positivity) (by positivity) F G hF hG).trans_eq ?_
      rw [← add_mul,chainCost_step hr ht]
    · intro i hi
      obtain ⟨j,hj,hij⟩ := hS i hi
      refine ⟨a j,hij,?_⟩
      intro u
      have hjG : ‖L (b j) u‖ ≤ G u := by
        dsimp only [G]
        rw [Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)]
        exact single_le_sum (f := fun k => ‖L (b k) u‖^2) (fun _ _ => sq_nonneg _) hj
      have he : L (a j) u = L (v j) u+L (b j) u := by dsimp only [b]; rw [hsub]; abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (hvF j (hST hj) u) hjG)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {Ω ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E]

theorem chain_maximum (U : Finset Ω) {μ K R r : ℝ} (hμ : 0 ≤ μ)
    (hm : (U.card : ℝ)*μ ≤ 1) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hr : 2 < r) (T : Finset ι) (a : ι → E)
    (L : E → Ω → ℂ) (hsub : ∀ a b u, L (a-b) u = L a u-L b u)
    (hL : ∀ v, (∑ u ∈ U, μ*‖L v u‖^2) ≤ (K*‖v‖)^2)
    (hsup : ∀ v u, ‖L v u‖ ≤ Real.sqrt R * (K*‖v‖)) :
    (∑ u ∈ U, μ*(variationPeak T fun i => L (a i) u)^2) ≤
      ((chainCost r+1)*R^(1/2-1/r)*(K*finiteVariation r T a))^2 := by
  let V := finiteVariation r T a
  let P (u) := variationPeak T fun i => L (a i) u
  have hV : 0 ≤ V := finiteVariation_nonneg _ _ _
  have htriv (hz : R = 0 ∨ V = 0) : ∀ u, P u = 0 := by
    intro u
    refine le_antisymm (variationPeak_le le_rfl ?_) (variationPeak_nonneg _ _)
    intro i hi
    refine (hsup _ _).trans ?_
    rcases hz with h | h
    · simp [h]
    have he : ‖a i‖ = 0 := le_antisymm ((norm_le_finiteVariation hi r a).trans_eq h) (norm_nonneg _)
    simp [he]
  by_cases hz : R = 0 ∨ V = 0
  · change (∑ u ∈ U, μ*(P u)^2) ≤ _
    simp [htriv hz,sq_nonneg]
  push Not at hz
  have hR' := hR.lt_of_ne hz.1.symm
  have hV' := hV.lt_of_ne hz.2.symm
  have hr' : 0 < r := by linarith
  let t := R^(-(1/r))
  have ht : 0 < t := Real.rpow_pos_of_pos hR' _
  have he : t^(1-r/2) = R^(1/2-1/r) := by
    rw [show t = R^(-(1/r)) from rfl,← Real.rpow_mul hR]
    congr 1
    field_simp
    ring
  have he' : Real.sqrt R*t = R^(1/2-1/r) := by
    rw [Real.sqrt_eq_rpow,show t = R^(-(1/r)) from rfl,← Real.rpow_add hR',sub_eq_add_neg]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t⁻¹ (by norm_num : (1:ℝ) < 2)
  have hn' : 1 ≤ 2^n*t := by rw [← div_le_iff₀ ht,one_div]; exact hn.le
  obtain ⟨F,hF,hcov⟩ := chain_approx U hμ hK hr T a hV' L hsub hL n ht hn'
  let B := R^(1/2-1/r)*(K*V)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF' : (∑ u ∈ U, μ*(F u)^2) ≤ (chainCost r*B)^2 := by
    rw [he,mul_assoc] at hF
    exact hF
  have hP (u) : P u ≤ |F u|+B := by
    apply variationPeak_le (by positivity)
    intro i hi
    obtain ⟨v,hv,hvF⟩ := hcov i hi
    have hb : ‖L (a i-v) u‖ ≤ B := by
      refine ((hsup _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hK)
        (Real.sqrt_nonneg _))).trans_eq ?_
      dsimp only [B,V]
      rw [← he']
      ring
    rw [show L (a i) u = L v u + L (a i-v) u by rw [hsub]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((hvF u).trans (le_abs_self _)) hb)
  have hc := chainCost_pos hr
  have hcst : (∑ _u ∈ U, μ*B^2) ≤ B^2 := by
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg B) hm
  have hfa : (∑ u ∈ U, μ*|F u|^2) ≤ (chainCost r*B)^2 := by simpa only [sq_abs] using hF'
  refine le_trans (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (variationPeak_nonneg _ _) (hP u) 2) hμ)) ?_
  refine (chain_add_sq U hμ (mul_nonneg hc.le hB) hB (fun u => |F u|) (fun _ => B) hfa hcst).trans_eq ?_
  dsimp only [B,V]
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {I ι : Type*} [Fintype I] [LinearOrder ι] {m Q : ℕ} [NeZero m]

/-- The coefficient space enters the estimate only through the number of
characters to the power 1/2 - 1/r and the norm of the block operator. -/
theorem boxChain (hQ : 2 ≤ Q) (freq : I → M.Index → ZMod m)
    (hfreq : Function.Injective freq) (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 2 < r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
    (g : M.Point ℤ) (T : Finset ι) (a : ι → EuclideanSpace ℂ I) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let H := Q^(n+6)
    let U := naturalCoordinateBox M.Index H
    let μ := ((H : ℝ)^n)⁻¹
    let K : ℝ := 1+4*n*C
    (Fintype.card I : ℝ) ≤ C*(Q : ℝ)^(n+1) →
    Real.sqrt (∑ u ∈ U, μ*(variationPeak T fun j => M.boxSynthesis freq g D (a j) u)^2) ≤
      (chainCost r+1)*Real.sqrt K*(Fintype.card I : ℝ)^(1/2-1/r)*‖D‖*finiteVariation r T a := by
  let _ := M.finiteIndex
  intro n H U μ K hCount
  have hK : 1 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  obtain ⟨_,hL,hsup⟩ := M.boxAnalysisSynthesis hQ freq hfreq hOrder hC D hCount
  have hm : (U.card : ℝ)*μ ≤ 1 := by
    dsimp only [U,μ]
    rw [card_naturalCoordinateBox,Nat.cast_pow]
    have hH : 0 < H := pow_pos (by omega : 0 < Q) _
    exact (mul_inv_cancel₀ (by positivity : (H : ℝ)^n ≠ 0)).le
  have hsub (a b : EuclideanSpace ℂ I) (u : M.Index → ℕ) :
      M.boxSynthesis freq g D (a-b) u = M.boxSynthesis freq g D a u - M.boxSynthesis freq g D b u := by
    simp only [boxSynthesis,map_sub,PiLp.sub_apply,mul_sub,sum_sub_distrib]
  have h := chain_maximum U (μ := μ) (by dsimp [μ]; positivity) hm
    (K := Real.sqrt K*‖D‖) (by positivity) (R := Fintype.card I) (by positivity) hr T a
    (M.boxSynthesis freq g D) hsub
    (fun v => by
      rw [mul_assoc,mul_pow,Real.sq_sqrt (zero_le_one.trans hK)]
      exact hL g v)
    (fun v u => (hsup g v u).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg D) hs)
        (norm_nonneg v)) (Real.sqrt_nonneg _)))
  have hc := chainCost_pos hr
  have hv := finiteVariation_nonneg r T a
  refine Real.sqrt_le_iff.mpr ⟨by positivity,h.trans_eq ?_⟩
  ring

end NilpotentActions.GradedModel
end

/-! Input and output translation estimates for smooth profile kernels. -/

noncomputable section
open Finset
open scoped Classical NNReal ENNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

omit [M.ProductLaws] in
theorem mem_lattice_of_summable {f : M.Point ℤ → ℂ}
    (hf : Summable (fun g => ‖f g‖^2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hf

def shiftLattice (u : M.Point ℤ) (f : M.LatticeL2) : M.LatticeL2 :=
  ⟨fun g => f (u*g), M.mem_lattice_of_summable
    ((M.latticeL2_hasSum_norm f).summable.comp_injective (Equiv.mulLeft u).injective)⟩

theorem shiftLattice_norm (u : M.Point ℤ) (f : M.LatticeL2) :
    ‖M.shiftLattice u f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← (M.latticeL2_hasSum_norm _).tsum_eq, ← (M.latticeL2_hasSum_norm f).tsum_eq]
  exact (Equiv.mulLeft u).tsum_eq (fun g => ‖f g‖^2)

def demodulateLattice {r : ℕ} [NeZero r] (ξ : M.Index → ZMod r) (f : M.LatticeL2) :
    M.LatticeL2 := by
  refine ⟨fun g => star (M.latticeCoordinateCharacter ξ g) * f g, M.mem_lattice_of_summable ?_⟩
  simp only [norm_mul,norm_star,M.norm_latticeCoordinateCharacter,one_mul]
  exact (M.latticeL2_hasSum_norm f).summable

theorem demodulateLattice_norm {r : ℕ} [NeZero r] (ξ : M.Index → ZMod r) (f : M.LatticeL2) :
    ‖M.demodulateLattice ξ f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← (M.latticeL2_hasSum_norm _).tsum_eq, ← (M.latticeL2_hasSum_norm f).tsum_eq]
  simp only [demodulateLattice,norm_mul,norm_star,M.norm_latticeCoordinateCharacter,one_mul]

namespace ScaleKernel

variable {M} (k : ScaleKernel M)

def shift (e : M.Point ℤ ≃ M.Point ℤ) : ScaleKernel M where
  value x := k.value (e x)
  window := k.window.map e.symm.toEmbedding
  outside x hx := k.outside (e x) fun h => hx
    (mem_map.mpr ⟨e x,h,e.symm_apply_apply x⟩)

theorem op_shift_left (u : M.Point ℤ) (f : M.LatticeL2) :
    (k.shift (Equiv.mulLeft u)).op (M.shiftLattice u f) = k.op f := by
  ext g
  rw [op_apply,op_apply,← (Equiv.mulLeft u).tsum_eq (fun a => k.value a * f (a*g))]
  refine tsum_congr fun x => ?_
  change k.value (u*x) * f (u*(x*g)) = k.value (u*x) * f (u*x*g)
  rw [mul_assoc]

theorem op_shift_right (u : M.Point ℤ) (f : M.LatticeL2) :
    M.shiftLattice u ((k.shift (Equiv.mulRight u)).op f) = k.op f := by
  ext g
  change (k.shift (Equiv.mulRight u)).op f (u*g) = _
  rw [op_apply,op_apply,← (Equiv.mulRight u).tsum_eq (fun a => k.value a * f (a*g))]
  refine tsum_congr fun x => ?_
  change k.value (x*u) * f (x*(u*g)) = k.value (x*u) * f (x*u*g)
  rw [mul_assoc]

/-- Left and right L¹ differences for every translation in the same box. -/
def BoxRegular (H : ℕ) (L : ℝ) : Prop :=
  letI := M.finiteIndex
  ∀ u ∈ naturalCoordinateBox M.Index H, ∀ s : Bool,
    let a := M.latticeBoxPoint u
    let e := if s then Equiv.mulLeft a else Equiv.mulRight a
    (∑' x, ‖(k.shift e).value x - k.value x‖) ≤ L

variable {k} {H : ℕ} {L : ℝ}

theorem BoxRegular.input (h : k.BoxRegular H L) (u : M.Index → ℕ)
    (hu : letI := M.finiteIndex; u ∈ naturalCoordinateBox M.Index H) (f : M.LatticeL2) :
    ‖k.op f - k.op (M.shiftLattice (M.latticeBoxPoint u) f)‖ ≤ L*‖f‖ := by
  let a := M.latticeBoxPoint u
  let d := (k.shift (Equiv.mulLeft a)).diff k
  have hD : ‖d.op‖ ≤ L := d.op_norm.trans (h u hu true)
  have hn := (d.op.le_opNorm (M.shiftLattice a f)).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  unfold d at hn
  rw [shiftLattice_norm, op_diff, sub_apply,op_shift_left] at hn
  exact hn

theorem BoxRegular.output (h : k.BoxRegular H L) (u : M.Index → ℕ)
    (hu : letI := M.finiteIndex; u ∈ naturalCoordinateBox M.Index H) (f : M.LatticeL2) :
    ‖M.shiftLattice (M.latticeBoxPoint u) (k.op f) - k.op f‖ ≤ L*‖f‖ := by
  let a := M.latticeBoxPoint u
  let d := (k.shift (Equiv.mulRight a)).diff k
  have hD : ‖d.op‖ ≤ L := d.op_norm.trans (h u hu false)
  have he : k.op f - M.shiftLattice a (k.op f) = M.shiftLattice a (d.op f) := by
    unfold d
    rw [op_diff,sub_apply]
    have he := k.op_shift_right a f
    ext g
    change k.op f g - k.op f (a*g) = (k.shift (Equiv.mulRight a)).op f (a*g) - k.op f (a*g)
    exact congrArg (fun x : M.LatticeL2 => x g - k.op f (a*g)) he.symm
  rw [norm_sub_rev,he,shiftLattice_norm]
  exact (d.op.le_opNorm f).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

theorem BoxRegular.diff {l : ScaleKernel M} (hk : k.BoxRegular H L) (hl : l.BoxRegular H L) :
    (k.diff l).BoxRegular H (2*L) := by
  let _ := M.finiteIndex
  intro u hu s a e
  let k' := (k.shift e).diff k
  let l' := (l.shift e).diff l
  let d := ((k.diff l).shift e).diff (k.diff l)
  change (∑' x, ‖d.value x‖) ≤ _
  have h (x) : ‖d.value x‖ ≤ ‖k'.value x‖ + ‖l'.value x‖ := by
    simp only [d,k',l',ScaleKernel.diff,shift]
    rw [sub_sub_sub_comm]
    exact norm_sub_le _ _
  refine (d.norm_summable.tsum_le_tsum h (k'.norm_summable.add l'.norm_summable)).trans ?_
  rw [k'.norm_summable.tsum_add l'.norm_summable,two_mul]
  exact add_le_add (hk u hu s) (hl u hu s)

end ScaleKernel

variable {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {R : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

set_option maxHeartbeats 700000 in
/-- The profile estimate controls both translations by H/t uniformly over the box. -/
theorem profileBand_regular :
    ∃ A ≥ (0:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool) (j H : ℕ),
      (H:ℝ) ≤ (2:ℝ)^j → (M.profileBand hR hReg Q hQ band j).BoxRegular H
        (A*(Q:ℝ)^(M.homogeneousDimension+d)*((H:ℝ)/(2:ℝ)^j)) := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,h⟩ := M.sampledKernel_translation hR
  let p := M.homogeneousDimension+d
  let B := C * K * (2:ℝ)^p
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2*B,by positivity,?_⟩
  intro Q hQ band j H hH
  let t := (2:ℝ)^j
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht₀ := zero_lt_one.trans_le ht
  let L := B*(Q:ℝ)^p*((H:ℝ)/t)
  have hL : 0 ≤ L := by unfold L; positivity
  have hOne (q : ℕ) (hq : 1 ≤ q) (hqq : q ≤ 2*Q) :
      (M.profileScale hR hReg q hq j).BoxRegular H L := by
    let F := M.horizontalSmoothProfile ψ ρ q
    let Kq := K*(q:ℝ≥0)^p
    obtain ⟨_,_,hLip,_,_,hSupp,_⟩ := hReg q hq
    have hLip' : LipschitzWith Kq (fun x => (F x : ℂ)) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
        exact hLip.norm_sub_le x y
    have hSupp' (x) (hx : R < ‖x‖) : (F x : ℂ) = 0 := by
      rw [show F x = 0 from hSupp x hx, Complex.ofReal_zero]
    intro u hu s a e
    have hShift := (h _ hLip' hSupp' ht (show 0 ≤ (H:ℝ)/t by positivity)
      ((div_le_one ht₀).mpr hH) a s (M.scaledRealPoint_latticeBoxPoint_bound ht u hu)).2
    have hA : C*Kq*((H:ℝ)/t) ≤ L := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [Kq,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast]
      calc
        _ ≤ C*((K:ℝ)*(2*(Q:ℝ))^p) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqq) _) (by positivity)) hC
        _ = _ := by unfold B; rw [mul_pow]; ring
    cases s <;> exact hShift.trans hA
  have he : 2*B*(Q:ℝ)^(M.homogeneousDimension+d)*((H:ℝ)/(2:ℝ)^j) = 2*L := by
    unfold L p t
    ring
  rw [he]
  cases band
  · intro u hu s
    exact (hOne (2*Q) (by omega) le_rfl u hu s).trans (by linarith)
  · exact (hOne (2*Q) (by omega) le_rfl).diff (hOne Q (by omega) (by omega))

end NilpotentActions.GradedModel
end

/-! Lattice inputs obtained by averaging demodulated functions in the common box. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

def boxSide (Q : ℕ) : ℕ :=
  letI := M.finiteIndex
  Q^(Fintype.card M.Index+6)

def boxGrid (Q : ℕ) : Finset (M.Index → ℕ) :=
  letI := M.finiteIndex
  naturalCoordinateBox M.Index (M.boxSide Q)

def boxWeight (Q : ℕ) : ℝ := M.latticeBoxWeight (M.boxSide Q)

theorem boxWeight_nonneg (Q : ℕ) : 0 ≤ M.boxWeight Q := by
  unfold boxWeight latticeBoxWeight
  positivity

variable [M.ProductLaws]

theorem boxWeight_total {Q : ℕ} (hQ : 2 ≤ Q) :
    (∑ _ ∈ M.boxGrid Q, M.boxWeight Q) = 1 := by
  have hH : 0 < M.boxSide Q := pow_pos (by omega) _
  have h := M.latticeBoxWeight_sum hH
  rw [latticeBox, sum_map] at h
  exact h

variable {I : Type*} {r Q : ℕ} [NeZero r]

def inputAverage (Q : ℕ) (f : M.LatticeL2) : M.LatticeL2 :=
  ∑ u ∈ M.boxGrid Q, (M.boxWeight Q : ℂ) • M.shiftLattice (M.latticeBoxPoint u) f

def boxInput (freq : I → M.Index → ZMod r) (Q : ℕ) (F : M.LatticeL2) (i : I) : M.LatticeL2 :=
  M.inputAverage Q (M.demodulateLattice (freq i) F)

theorem boxInput_apply (freq : I → M.Index → ZMod r) (Q : ℕ) (F : M.LatticeL2)
    (i : I) (g : M.Point ℤ) :
    M.boxInput freq Q F i g = M.boxCoefficient freq Q F g i := by
  simp only [boxInput,inputAverage,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,boxCoefficient,mul_assoc]
  rfl

theorem inputAverage_error (hQ : 2 ≤ Q) (k : ScaleKernel M) {L : ℝ}
    (hk : k.BoxRegular (M.boxSide Q) L) (f : M.LatticeL2) :
    ‖k.op f - k.op (M.inputAverage Q f)‖ ≤ L*‖f‖ := by
  have hMass : (∑ _ ∈ M.boxGrid Q, (M.boxWeight Q : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,M.boxWeight_total hQ,Complex.ofReal_one]
  let v u := M.shiftLattice (M.latticeBoxPoint u) f
  have he : k.op f - k.op (M.inputAverage Q f) =
      ∑ u ∈ M.boxGrid Q, (M.boxWeight Q : ℂ) • (k.op f - k.op (v u)) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hMass,one_smul,inputAverage,map_sum,map_smul,v]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ M.boxGrid Q, M.boxWeight Q * (L*‖f‖) := by
      refine sum_le_sum fun u hu => ?_
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (M.boxWeight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hk.input u hu f) (M.boxWeight_nonneg _)
    _ = _ := by rw [← sum_mul,M.boxWeight_total hQ,one_mul]

variable [Fintype I]

theorem boxInput_energy (hQ : 2 ≤ Q) (freq : I → M.Index → ZMod r)
    (hfreq : Function.Injective freq) (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q)
    {C : ℝ} (hC : 0 ≤ C) (F : M.LatticeL2) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    (Fintype.card I : ℝ) ≤ C*(Q:ℝ)^(n+1) →
    (∑ i, ‖M.boxInput freq Q F i‖^2) ≤ (1+4*n*C)*‖F‖^2 := by
  let _ := M.finiteIndex
  intro n hCount
  have ha := ((M.boxAnalysisSynthesis hQ freq hfreq hOrder hC 0 hCount).1 F).2
  have hs (i : I) := M.latticeL2_hasSum_norm (M.boxInput freq Q F i)
  refine le_trans (le_of_eq ?_) ha
  simp_rw [← M.boxInput_apply]
  rw [Summable.tsum_finsetSum (fun i _ => (hs i).summable)]
  exact sum_congr rfl fun i _ => (hs i).tsum_eq.symm

/-- Synthesis at g. Evaluating at ug gives the map in the box chaining estimate. -/
def phaseSynthesis (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (g : M.Point ℤ) :
    EuclideanSpace ℂ I →ₗ[ℂ] ℂ where
  toFun a := ∑ i, M.latticeCoordinateCharacter (freq i) g * (D a) i
  map_add' a b := by simp [mul_add,sum_add_distrib]
  map_smul' c a := by simp [mul_sum,mul_left_comm]

theorem phaseSynthesis_box (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (g : M.Point ℤ)
    (a : EuclideanSpace ℂ I) (u : M.Index → ℕ) :
    M.phaseSynthesis freq D (M.latticeBoxPoint u*g) a = M.boxSynthesis freq g D a u := rfl

theorem phaseSynthesis_bound (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (g : M.Point ℤ)
    (a : EuclideanSpace ℂ I) :
    ‖M.phaseSynthesis freq D g a‖ ≤ Real.sqrt (Fintype.card I)*(‖D‖*‖a‖) := by
  have he : M.latticeBoxPoint 0 = 1 := by ext; simp [latticeBoxPoint]; rfl
  have h := M.boxSynthesis_sup freq g D a 0
  rwa [← phaseSynthesis_box,he,one_mul] at h

/-- Z is the synthesized output with the demodulated inputs averaged over the box. -/
def boxOutput (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (Q : ℕ)
    (k : ScaleKernel M) (F : M.LatticeL2) (g : M.Point ℤ) : ℂ :=
  M.phaseSynthesis freq D g (M.kernelVector k (M.boxInput freq Q F) g)

end NilpotentActions.GradedModel
end

/-! The matrix expansion of the lattice kernel and the input averaging error. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*} [Fintype I]
  {r Q : ℕ} [NeZero r]

namespace ScaleKernel

variable {M} (k : ScaleKernel M)

def twist (m : M.Point ℤ → ℂ) : ScaleKernel M where
  value x := k.value x * m x
  window := k.window
  outside x hx := by rw [k.outside x hx,zero_mul]

theorem op_sum (F : M.LatticeL2) (g : M.Point ℤ) :
    k.op F g = ∑ h ∈ k.window, k.value h * F (h*g) := by
  rw [k.op_apply]
  exact tsum_eq_sum fun h hh => by rw [k.outside h hh,zero_mul]

end ScaleKernel

def latticeBlock (S : Finset ℕ) (h : M.Point ℤ) : ℂ :=
  ∑ q ∈ S, M.latticeHorizontalOrder q h.coord

def RepresentsBlock (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (m : M.Point ℤ → ℂ) : Prop :=
  ∀ g h, m h = M.phaseSynthesis freq D g
    (WithLp.toLp 2 fun i => star (M.latticeCoordinateCharacter (freq i) (h*g)))

theorem quotient_representsBlock [M.AxisLaws] {S : Finset ℕ} (hd : ∀ q ∈ S, q ∣ r) :
    letI := M.finiteIndex
    M.RepresentsBlock (fun i : QuotientLabel M.Index r S => i.val)
      (M.quotientOperator r S) (M.latticeBlock S) := by
  let _ := M.finiteIndex
  exact M.quotientKernel_lattice hd

theorem twist_op_phase (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (m : M.Point ℤ → ℂ)
    (hm : M.RepresentsBlock freq D m) (k : ScaleKernel M) (F : M.LatticeL2) (g : M.Point ℤ) :
    (k.twist m).op F g = M.phaseSynthesis freq D g
      (M.kernelVector k (fun i => M.demodulateLattice (freq i) F) g) := by
  let b (h : M.Point ℤ) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 fun i => star (M.latticeCoordinateCharacter (freq i) (h*g))
  have he : M.kernelVector k (fun i => M.demodulateLattice (freq i) F) g =
      ∑ h ∈ k.window, (k.value h * F (h*g)) • b h := by
    ext i
    rw [M.kernelVector_apply,k.op_sum]
    simp only [WithLp.ofLp_sum,Finset.sum_apply]
    refine sum_congr rfl fun h _ => ?_
    change k.value h * (star (M.latticeCoordinateCharacter (freq i) (h*g)) * F (h*g)) =
      (k.value h * F (h*g)) * star (M.latticeCoordinateCharacter (freq i) (h*g))
    ring
  rw [he,map_sum,ScaleKernel.op_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [map_smul,smul_eq_mul,← show m h = M.phaseSynthesis freq D g (b h) from hm g h]
  change k.value h * m h * F (h*g) = k.value h * F (h*g) * m h
  ring

theorem phaseSynthesis_window (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)
    (p : M.Point ℤ → M.Point ℤ) (x : I → M.LatticeL2) (S : Finset (M.Point ℤ)) :
    (∑ g ∈ S, ‖M.phaseSynthesis freq D (p g) (WithLp.toLp 2 fun i => x i g)‖^2) ≤
      (Fintype.card I:ℝ) * ‖D‖^2 * ∑ i, ‖x i‖^2 := by
  calc
    _ ≤ ∑ g ∈ S, (Fintype.card I:ℝ)*‖D‖^2 * ∑ i, ‖x i g‖^2 := by
      refine sum_le_sum fun g _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (M.phaseSynthesis_bound freq D (p g) _) 2).trans_eq ?_
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,EuclideanSpace.norm_sq_eq,← mul_assoc]
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      have h := M.latticeL2_hasSum_norm (x i)
      exact (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

set_option maxHeartbeats 700000 in
theorem inputBoxError (hQ : 2 ≤ Q) (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (m : M.Point ℤ → ℂ)
    (hm : M.RepresentsBlock freq D m) (k : ScaleKernel M) {L : ℝ}
    (hk : k.BoxRegular (M.boxSide Q) L) (F : M.LatticeL2) :
    let E := fun g => (k.twist m).op F g - M.boxOutput freq D Q k F g
    Summable (fun g => ‖E g‖^2) ∧
      (∑' g, ‖E g‖^2) ≤ ((Fintype.card I:ℝ)*‖D‖*L*‖F‖)^2 := by
  intro E
  let x i := k.op (M.demodulateLattice (freq i) F) - k.op (M.boxInput freq Q F i)
  have he (g) : E g = M.phaseSynthesis freq D g (WithLp.toLp 2 fun i => x i g) := by
    unfold E boxOutput
    rw [M.twist_op_phase freq D m hm,← map_sub]
    rfl
  have hx (i) : ‖x i‖ ≤ L*‖F‖ := by
    have hh := M.inputAverage_error hQ k hk (M.demodulateLattice (freq i) F)
    rw [M.demodulateLattice_norm] at hh
    exact hh
  have hB : (∑ i, ‖x i‖^2) ≤ (Fintype.card I:ℝ)*(L*‖F‖)^2 := by
    refine (sum_le_sum fun i (_ : i ∈ univ) => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hS (S : Finset (M.Point ℤ)) : (∑ g ∈ S, ‖E g‖^2) ≤ ((Fintype.card I:ℝ)*‖D‖*L*‖F‖)^2 := by
    simp_rw [he]
    refine (M.phaseSynthesis_window freq D id x S).trans ?_
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

end NilpotentActions.GradedModel
end

/-! Right translation controls the effect of moving the coefficients at the output. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*} [Fintype I]
  {r Q : ℕ} [NeZero r]

def boxOutputError (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (Q : ℕ)
    (k : ScaleKernel M) (F : M.LatticeL2) (u : M.Index → ℕ) (g : M.Point ℤ) : ℂ :=
  M.boxOutput freq D Q k F (M.latticeBoxPoint u*g) -
    M.boxSynthesis freq g D (M.kernelVector k (M.boxInput freq Q F) g) u

theorem outputBoxError_one (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (k : ScaleKernel M) {L : ℝ}
    (hk : k.BoxRegular (M.boxSide Q) L) (F : M.LatticeL2) (u : M.Index → ℕ)
    (hu : u ∈ M.boxGrid Q) :
    let E := M.boxOutputError freq D Q k F u
    let f := M.boxInput freq Q F
    Summable (fun g => ‖E g‖^2) ∧
      (∑' g, ‖E g‖^2) ≤ (Fintype.card I:ℝ)*‖D‖^2 * (L^2 * ∑ i, ‖f i‖^2) := by
  intro E f
  let p (g : M.Point ℤ) := M.latticeBoxPoint u*g
  let x i := M.shiftLattice (M.latticeBoxPoint u) (k.op (f i)) - k.op (f i)
  have he (g) : E g = M.phaseSynthesis freq D (p g) (WithLp.toLp 2 fun i => x i g) := by
    unfold E boxOutputError boxOutput
    rw [← phaseSynthesis_box,← map_sub]
    rfl
  have hx : (∑ i, ‖x i‖^2) ≤ L^2 * ∑ i, ‖f i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk.output u hu (f i)) 2
  have hS (S : Finset (M.Point ℤ)) : (∑ g ∈ S, ‖E g‖^2) ≤
      (Fintype.card I:ℝ)*‖D‖^2 * (L^2 * ∑ i, ‖f i‖^2) := by
    simp_rw [he]
    exact (M.phaseSynthesis_window freq D p x S).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

omit [M.ProductLaws] in
theorem peak_sq_le_sum (T : Finset ℕ) (a : ℕ → ℂ) :
    (variationPeak T a)^2 ≤ ∑ j ∈ T, ‖a j‖^2 := by
  have h : variationPeak T a ≤ Real.sqrt (∑ j ∈ T, ‖a j‖^2) :=
    variationPeak_le (Real.sqrt_nonneg _) fun j hj => Real.le_sqrt_of_sq_le
      (single_le_sum (f := fun i => ‖a i‖^2) (fun _ _ => sq_nonneg _) hj)
  exact (pow_le_pow_left₀ (variationPeak_nonneg _ _) h 2).trans_eq
    (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))

omit [M.ProductLaws] in
theorem peak_l2_budget {G : Type*} (T : Finset ℕ) (f : ℕ → G → ℂ) (W : ℕ → ℝ)
    (hW : ∀ j, 0 ≤ W j) {B : ℝ} (hs : (∑ j ∈ T, W j) ≤ B)
    (hf : ∀ j ∈ T, Summable (fun g => ‖f j g‖^2) ∧ (∑' g, ‖f j g‖^2) ≤ (W j)^2) :
    let E := fun g => variationPeak T (fun j => f j g)
    Summable (fun g => (E g)^2) ∧ (∑' g, (E g)^2) ≤ B^2 := by
  intro E
  have hB := (sum_nonneg fun j (_ : j ∈ T) => hW j).trans hs
  have hS (S : Finset G) : (∑ g ∈ S, (E g)^2) ≤ B^2 := by
    calc
      _ ≤ ∑ g ∈ S, ∑ j ∈ T, ‖f j g‖^2 := sum_le_sum fun g _ =>
        peak_sq_le_sum T (fun j => f j g)
      _ ≤ ∑ j ∈ T, B * W j := by
        rw [sum_comm]
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hsu,hu⟩ := hf j hj
        refine (hsu.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans (hu.trans ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          ((single_le_sum (f := W) (fun i _ => hW i) hj).trans hs) (hW j)
      _ ≤ _ := by rw [← mul_sum,sq]; exact mul_le_mul_of_nonneg_left hs hB
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

theorem boxAverage_invariant (hQ : 2 ≤ Q) (a : M.Point ℤ → ℝ) (ha : Summable a) :
    let b := fun g => ∑ u ∈ M.boxGrid Q, M.boxWeight Q * a (M.latticeBoxPoint u*g)
    Summable b ∧ (∑' g, b g) = ∑' g, a g := by
  intro b
  have hs (u) (_ : u ∈ M.boxGrid Q) :
      Summable (fun g => M.boxWeight Q * a (M.latticeBoxPoint u*g)) :=
    (ha.comp_injective (Equiv.mulLeft (M.latticeBoxPoint u)).injective).mul_left _
  refine ⟨summable_sum hs,?_⟩
  unfold b
  rw [Summable.tsum_finsetSum hs]
  have he (u) : (∑' g, a (M.latticeBoxPoint u*g)) = ∑' g, a g :=
    (Equiv.mulLeft (M.latticeBoxPoint u)).tsum_eq a
  simp_rw [tsum_mul_left,he]
  rw [← sum_mul,M.boxWeight_total hQ,one_mul]


/-- Translation preserves the squared norm of the maximum, with box probability. -/
theorem boxOutputPeak_invariant (hQ : 2 ≤ Q) (Z : ℕ → M.Point ℤ → ℂ)
    (T : Finset ℕ) (hZ : ∀ j ∈ T, Summable (fun g => ‖Z j g‖^2)) :
    let V := fun g => variationPeak T (fun j => Z j g)
    let W := fun g : M.Point ℤ => ∑ u ∈ M.boxGrid Q, M.boxWeight Q * (V (M.latticeBoxPoint u*g))^2
    Summable (fun g => (V g)^2) ∧ Summable W ∧ (∑' g, W g) = ∑' g, (V g)^2 := by
  intro V W
  let b (j : ℕ) := Real.sqrt (∑' g, ‖Z j g‖^2)
  have hb (j) (hj : j ∈ T) : Summable (fun g => ‖Z j g‖^2) ∧ (∑' g, ‖Z j g‖^2) ≤ (b j)^2 := by
    refine ⟨hZ j hj,?_⟩
    unfold b
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have hs := (peak_l2_budget T Z b (fun _ => Real.sqrt_nonneg _) le_rfl hb).1
  exact ⟨hs,M.boxAverage_invariant hQ (fun g => (V g)^2) hs⟩

theorem boxOutput_summable (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (Q : ℕ)
    (k : ScaleKernel M) (F : M.LatticeL2) :
    Summable (fun g => ‖M.boxOutput freq D Q k F g‖^2) := by
  let x (i : I) := k.op (M.boxInput freq Q F i)
  let a (g : M.Point ℤ) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => x i g)
  let f g := ‖M.phaseSynthesis freq D g (a g)‖^2
  let B := (Fintype.card I:ℝ) * ‖D‖^2 * ∑ i, ‖x i‖^2
  have hs (S : Finset (M.Point ℤ)) : ∑ g ∈ S, f g ≤ B := by
    exact M.phaseSynthesis_window freq D id x S
  have hf : Summable f := summable_of_sum_le (fun _ => sq_nonneg _) hs
  exact hf

end NilpotentActions.GradedModel
end

/-! A polynomial cutoff that absorbs both errors on every finite dyadic tail. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*} [Fintype I]
  {r Q : ℕ} [NeZero r]

private theorem boxError_one (hQ : 2 ≤ Q)
    (freq : I → M.Index → ZMod r) (hfreq : Function.Injective freq)
    (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q) {C : ℝ} (hC : 1 ≤ C)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (hD : ‖D‖ ≤ C)
    (m : M.Point ℤ → ℂ) (hm : M.RepresentsBlock freq D m)
    (k : ScaleKernel M) {L : ℝ} (hL : 0 ≤ L) (hk : k.BoxRegular (M.boxSide Q) L)
    (F : M.LatticeL2) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let P := C*(Q:ℝ)^(n+1)
    let K := 1+4*n*C
    let W := P*C*K*L*‖F‖
    let X := fun g => (k.twist m).op F g - M.boxOutput freq D Q k F g
    let Y := M.boxOutputError freq D Q k F
    (Fintype.card I:ℝ) ≤ P →
    (Summable (fun g => ‖X g‖^2) ∧ (∑' g, ‖X g‖^2) ≤ W^2) ∧
    ∀ u ∈ M.boxGrid Q, Summable (fun g => ‖Y u g‖^2) ∧ (∑' g, ‖Y u g‖^2) ≤ W^2 := by
  let _ := M.finiteIndex
  intro n P K W X Y hCount
  have hC₀ := zero_le_one.trans hC
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hQ₁)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hP₀ := zero_le_one.trans hP
  have hK₀ := zero_le_one.trans hK
  obtain ⟨hs,hx⟩ := M.inputBoxError hQ freq D m hm k hk F
  refine ⟨⟨hs,hx.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩,?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) (norm_nonneg _)
    exact (mul_le_mul hCount hD (norm_nonneg _) hP₀).trans (le_mul_of_one_le_right (by positivity) hK)
  intro u hu
  obtain ⟨hs',hy⟩ := M.outputBoxError_one freq D k hk F u hu
  have hf := M.boxInput_energy hQ freq hfreq hOrder hC₀ F hCount
  have hP' : (Fintype.card I:ℝ) ≤ P^2 := hCount.trans (by nlinarith)
  have hf' : (∑ i, ‖M.boxInput freq Q F i‖^2) ≤ K^2 * ‖F‖^2 :=
    hf.trans (mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) (sq_nonneg _))
  refine ⟨hs',hy.trans ?_⟩
  calc
    _ ≤ P^2*C^2*(L^2*(K^2*‖F‖^2)) :=
      mul_le_mul (mul_le_mul hP' (pow_le_pow_left₀ (norm_nonneg _) hD 2)
        (sq_nonneg _) (sq_nonneg _)) (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))
          (by positivity) (by positivity)
    _ = _ := by unfold W; ring

variable {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {R c : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

set_option maxHeartbeats 1400000 in
/-- For both choices of profile, the maximum of the input error and the maximum
of the output error at each box point have norm at most 2 Q^(-c) ‖F‖. -/
theorem boxError_tail (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^d₀ ≤ (2:ℝ)^j) →
      ∀ {I : Type*} [Fintype I] {r : ℕ} [NeZero r]
      (freq : I → M.Index → ZMod r), Function.Injective freq →
      (∀ i, addOrderOf (freq i) ≤ 2*Q) →
      ∀ (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I), ‖D‖ ≤ C →
      ∀ (m : M.Point ℤ → ℂ), M.RepresentsBlock freq D m →
      ∀ F : M.LatticeL2,
      letI := M.finiteIndex
      let n := Fintype.card M.Index
      let k := M.profileBand hR hReg Q hQ band
      let X := fun j g => ((k j).twist m).op F g - M.boxOutput freq D Q (k j) F g
      let Y := fun j => M.boxOutputError freq D Q (k j) F
      let V := fun g => variationPeak T (fun j => X j g)
      let W := fun u g => variationPeak T (fun j => Y j u g)
      (Fintype.card I:ℝ) ≤ C*(Q:ℝ)^(n+1) →
      (Summable (fun g => (V g)^2) ∧ (∑' g, (V g)^2) ≤ (2*(Q:ℝ)^(-c)*‖F‖)^2) ∧
      ∀ u ∈ M.boxGrid Q, Summable (fun g => (W u g)^2) ∧
        (∑' g, (W u g)^2) ≤ (2*(Q:ℝ)^(-c)*‖F‖)^2 := by
  let _ := M.finiteIndex
  obtain ⟨A,hA,ha⟩ := M.profileBand_regular hR hReg
  let n := Fintype.card M.Index
  let p := n+1 + (M.homogeneousDimension+d) + (n+6)
  let J := 1+4*(n:ℝ)*C
  let B := C*C*J*A
  have hC₀ := zero_le_one.trans hC
  have hJ : 0 ≤ J := by unfold J; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨d₀,hd₀,hcut⟩ := dyadic_cutoff (A := B) (C := (↑(n+6:ℕ):ℝ)) (c := c) p
  refine ⟨d₀,hd₀,?_⟩
  intro Q hQ band T hT I inst r inst' freq hf ho D hD m hm F n' k X Y V W hCount
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  obtain ⟨hH,hTail⟩ := hcut Q hQ₁
  rw [Real.rpow_natCast] at hH
  have he : (M.boxSide Q:ℝ) = (Q:ℝ)^(n+6) := Nat.cast_pow _ _
  have hSide : (M.boxSide Q:ℝ) ≤ (2*(Q:ℝ))^d₀ := by
    rw [he]
    exact (le_mul_of_one_le_left (by positivity) (by norm_cast; omega)).trans hH
  let P := C*(Q:ℝ)^(n+1)
  let L j := A*(Q:ℝ)^(M.homogeneousDimension+d)*((M.boxSide Q:ℝ)/(2:ℝ)^(j:ℕ))
  let w j := P*C*J*L j*‖F‖
  have hP : 0 ≤ P := by unfold P; positivity
  have hL (j) : 0 ≤ L j := by unfold L; positivity
  have hw (j) : 0 ≤ w j := mul_nonneg
    (mul_nonneg (by positivity) (hL j)) (norm_nonneg _)
  have hsum : (∑ j ∈ T, w j) ≤ 2*(Q:ℝ)^(-c)*‖F‖ := by
    unfold w
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right
      (dyadic_mass_tail (by positivity) (by positivity) hTail T hT _ ?_) (norm_nonneg _)
    intro j _
    unfold B P L p
    rw [he,pow_add,pow_add]
    exact le_of_eq (by ring)
  have hOne (j) (hj : j ∈ T) := M.boxError_one hQ freq hf ho hC D hD m hm (k j) (hL j)
    (ha Q hQ band j _ (hSide.trans (hT j hj))) F hCount
  refine ⟨peak_l2_budget T X w hw hsum (fun j hj => (hOne j hj).1),?_⟩
  exact fun u hu => peak_l2_budget T (fun j => Y j u) w hw hsum
    (fun j hj => (hOne j hj).2 u hu)

end NilpotentActions.GradedModel
end

/-! Reduce the maximum of the original lattice operators to the local
box synthesis maximum, with both approximation errors included. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

private theorem peak_decomp_sq (T : Finset ℕ) (a b : ℕ → ℂ) :
    (variationPeak T a)^2 ≤ 2*((variationPeak T (fun j => a j-b j))^2 + (variationPeak T b)^2) := by
  let c := fun j => a j-b j
  have h : variationPeak T a ≤ variationPeak T c + variationPeak T b := by
    refine variationPeak_le (add_nonneg (variationPeak_nonneg _ _) (variationPeak_nonneg _ _)) ?_
    intro j hj
    have he : a j = c j + b j := (sub_add_cancel _ _).symm
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_le_variationPeak hj c) (norm_le_variationPeak hj b))
  refine (pow_le_pow_left₀ (variationPeak_nonneg _ _) h 2).trans ?_
  change (variationPeak T c + variationPeak T b)^2 ≤ 2*((variationPeak T c)^2+(variationPeak T b)^2)
  nlinarith only [sq_nonneg (variationPeak T c - variationPeak T b)]

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*} [Fintype I]
  {r Q : ℕ} [NeZero r]

theorem box_peak_reduction (hQ : 2 ≤ Q) (T : Finset ℕ)
    (A Z : ℕ → M.Point ℤ → ℂ) (P : ℕ → M.Point ℤ → (M.Index → ℕ) → ℂ)
    (hZ : ∀ j ∈ T, Summable (fun g => ‖Z j g‖^2)) {E B : ℝ}
    (hx : let x := fun g => variationPeak T (fun j => A j g - Z j g)
      Summable (fun g => (x g)^2) ∧ (∑' g, (x g)^2) ≤ E)
    (hy : ∀ u ∈ M.boxGrid Q,
      let y := fun g => variationPeak T (fun j => Z j (M.latticeBoxPoint u*g) - P j g u)
      Summable (fun g => (y g)^2) ∧ (∑' g, (y g)^2) ≤ E)
    (hb : ∀ S : Finset (M.Point ℤ),
      (∑ g ∈ S, ∑ u ∈ M.boxGrid Q, M.boxWeight Q*(variationPeak T (fun j => P j g u))^2) ≤ B) :
    let a := fun g => variationPeak T (fun j => A j g)
    Summable (fun g => (a g)^2) ∧ (∑' g, (a g)^2) ≤ 6*E+4*B := by
  intro a
  let z g := variationPeak T (fun j => Z j g)
  let x g := variationPeak T (fun j => A j g - Z j g)
  let y u g := variationPeak T (fun j => Z j (M.latticeBoxPoint u*g) - P j g u)
  let p g u := variationPeak T (fun j => P j g u)
  let w := M.boxWeight Q
  have hw := M.boxWeight_nonneg Q
  have hY (S : Finset (M.Point ℤ)) : (∑ g ∈ S, ∑ u ∈ M.boxGrid Q, w*(y u g)^2) ≤ E := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ M.boxGrid Q, w*E := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨hs,h⟩ := hy u hu
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans h) hw
      _ = E := by rw [← sum_mul,M.boxWeight_total hQ,one_mul]
  let W (g : M.Point ℤ) : ℝ := ∑ u ∈ M.boxGrid Q, w*(z (M.latticeBoxPoint u*g))^2
  have hW (S : Finset (M.Point ℤ)) : (∑ g ∈ S, W g) ≤ 2*(E+B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hY S) (hb S)) (by norm_num))
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun g _ => ?_
    unfold W
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun u _ => ?_
    have h := peak_decomp_sq T (fun j => Z j (M.latticeBoxPoint u*g)) (fun j => P j g u)
    refine (mul_le_mul_of_nonneg_left h hw).trans_eq ?_
    unfold w y
    ring
  obtain ⟨hs,_,he⟩ := M.boxOutputPeak_invariant hQ Z T hZ
  have hz : (∑' g, (z g)^2) ≤ 2*(E+B) := he.symm.trans_le
    (Real.tsum_le_of_sum_le (fun _ => sum_nonneg fun _ _ => mul_nonneg hw (sq_nonneg _)) hW)
  have hS (S : Finset (M.Point ℤ)) : (∑ g ∈ S, (a g)^2) ≤ 6*E+4*B := by
    have hx' := (hx.1.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hx.2
    have hz' := (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hz
    refine (sum_le_sum fun g (_ : g ∈ S) => peak_decomp_sq T (fun j => A j g) (fun j => Z j g)).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add hx' hz') (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
      (by ring)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

/-- The local square of the chained maximum in the common box. -/
def synthesisPeakEnergy (freq : I → M.Index → ZMod r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (Q : ℕ) (T : Finset ℕ)
    (k : ℕ → ScaleKernel M) (F : M.LatticeL2) (g : M.Point ℤ) : ℝ :=
  ∑ u ∈ M.boxGrid Q, M.boxWeight Q * (variationPeak T fun j =>
    M.boxSynthesis freq g D (M.kernelVector (k j) (M.boxInput freq Q F) g) u)^2

variable {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {R : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

set_option maxHeartbeats 1200000 in
/-- The two errors together cost at most 24 Q^(-2c) times the input energy.
The local maximum is controlled by the variation of the coefficient path. -/
theorem outputBoxError (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^d₀ ≤ (2:ℝ)^j) →
      ∀ {I : Type*} [Fintype I] {r : ℕ} [NeZero r]
      (freq : I → M.Index → ZMod r), Function.Injective freq →
      (∀ i, addOrderOf (freq i) ≤ 2*Q) →
      ∀ (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I), ‖D‖ ≤ C →
      ∀ (m : M.Point ℤ → ℂ), M.RepresentsBlock freq D m →
      ∀ F : M.LatticeL2,
      letI := M.finiteIndex
      let n := Fintype.card M.Index
      let k := M.profileBand hR hReg Q hQ band
      let V := fun g => variationPeak T (fun j => ((k j).twist m).op F g)
      (Fintype.card I:ℝ) ≤ C*(Q:ℝ)^(n+1) →
      ∀ B : ℝ, (∀ S : Finset (M.Point ℤ), (∑ g ∈ S, M.synthesisPeakEnergy freq D Q T k F g) ≤ B) →
      Summable (fun g => (V g)^2) ∧
        (∑' g, (V g)^2) ≤ 24*((Q:ℝ)^(-c)*‖F‖)^2 + 4*B := by
  let _ := M.finiteIndex
  obtain ⟨d₀,hd₀,h⟩ := M.boxError_tail hR hReg c hC
  refine ⟨d₀,hd₀,?_⟩
  intro Q hQ band T hT I inst r inst' freq hf ho D hD m hm F n k V hCount B hB
  let A := fun j g => ((k j).twist m).op F g
  let Z := fun j => M.boxOutput freq D Q (k j) F
  let P := fun j g => M.boxSynthesis freq g D (M.kernelVector (k j) (M.boxInput freq Q F) g)
  have hs (j) (_ : j ∈ T) : Summable (fun g => ‖Z j g‖^2) :=
    M.boxOutput_summable freq D Q (k j) F
  obtain ⟨hx,hy⟩ := h Q hQ band T hT freq hf ho D hD m hm F hCount
  obtain ⟨hsu,hv⟩ := M.box_peak_reduction hQ T A Z P hs (E := (2*(Q:ℝ)^(-c)*‖F‖)^2) (B := B) hx hy hB
  exact ⟨hsu,hv.trans_eq (by ring)⟩

end NilpotentActions.GradedModel
end

/-! Estimate the local synthesis maximum by the variation of the coefficient path. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {I : Type*} [Fintype I] {m Q : ℕ} [NeZero m]

theorem synthesisPeakEnergy_bound (hQ : 2 ≤ Q) (freq : I → M.Index → ZMod m)
    (hfreq : Function.Injective freq) (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 2 < r)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (T : Finset ℕ)
    (k : ℕ → ScaleKernel M) (F : M.LatticeL2) (g : M.Point ℤ) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let K : ℝ := 1+4*n*C
    let R : ℝ := Fintype.card I
    let a := fun j => M.kernelVector (k j) (M.boxInput freq Q F) g
    R ≤ C*(Q:ℝ)^(n+1) →
    M.synthesisPeakEnergy freq D Q T k F g ≤
      ((chainCost r+1)*Real.sqrt K * R^(1/2-1/r) * ‖D‖)^2 * (finiteVariation r T a)^2 := by
  let _ := M.finiteIndex
  intro n K R a hCount
  have h := M.boxChain hQ freq hfreq hOrder hC hr D g T a hCount
  have hn : 0 ≤ M.synthesisPeakEnergy freq D Q T k F g :=
    sum_nonneg fun _ _ => mul_nonneg (M.boxWeight_nonneg _) (sq_nonneg _)
  rw [← mul_pow]
  exact (Real.sq_sqrt hn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

set_option maxHeartbeats 700000 in
theorem synthesisPeakEnergy_total (hQ : 2 ≤ Q) (freq : I → M.Index → ZMod m)
    (hfreq : Function.Injective freq) (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q)
    {C r H b : ℝ} (hC : 0 ≤ C) (hr : 2 < r) (hH : 0 ≤ H)
    (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (T : Finset ℕ)
    (k : ℕ → ScaleKernel M) (F : M.LatticeL2) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let K : ℝ := 1+4*n*C
    let R : ℝ := Fintype.card I
    let f := M.boxInput freq Q F
    let V := fun g => finiteVariation r T (fun j => M.kernelVector (k j) f g)
    R ≤ C*(Q:ℝ)^(n+1) →
    (Summable (fun g => (V g)^2) ∧
      (∑' g, (V g)^2) ≤ H * (b^2 * Real.log (2*(Q:ℝ))) * ∑ i, ‖f i‖^2) →
    ∀ S : Finset (M.Point ℤ), (∑ g ∈ S, M.synthesisPeakEnergy freq D Q T k F g) ≤
      ((chainCost r+1)^2 * K^2 * H) *
        ((R^(1/2-1/r))^2 * (‖D‖*b)^2 * Real.log (2*(Q:ℝ))) * ‖F‖^2 := by
  let _ := M.finiteIndex
  intro n K R f V hCount hv S
  let A := (chainCost r+1)*Real.sqrt K * R^(1/2-1/r) * ‖D‖
  have hK : 0 ≤ K := by unfold K; positivity
  have hz := zero_le_one.trans (one_le_profileLog hQ)
  have hf := M.boxInput_energy hQ freq hfreq hOrder hC F hCount
  have hV : (∑ g ∈ S, (V g)^2) ≤ H * (b^2 * Real.log (2*(Q:ℝ))) * (K * ‖F‖^2) :=
    (hv.1.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans
      (hv.2.trans (mul_le_mul_of_nonneg_left hf (by positivity)))
  calc
    _ ≤ ∑ g ∈ S, A^2*(V g)^2 := sum_le_sum fun g _ =>
      M.synthesisPeakEnergy_bound hQ freq hfreq hOrder hC hr D T k F g hCount
    _ ≤ A^2*(H * (b^2 * Real.log (2*(Q:ℝ))) * (K * ‖F‖^2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    _ = _ := by
      unfold A
      simp only [mul_pow,Real.sq_sqrt hK]
      ring

end NilpotentActions.GradedModel
end

/-! Choose the variation exponent before estimating the number of frequencies. -/

noncomputable section
open Real
namespace NilpotentActions.GradedModel

theorem choose_chain_exponent (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 2 < r ∧ 0 ≤ 1/2-1/r ∧ ((n+1:ℕ):ℝ)*(1/2-1/r) ≤ c/4 := by
  let m : ℝ := ↑(n+1:ℕ)
  have hm : 0 < m := by unfold m; positivity
  let r := 2+c/m
  have hr : 2 < r := by unfold r; exact lt_add_of_pos_right _ (by positivity)
  have hr₀ : 0 < r := by linarith
  refine ⟨r,hr,sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr.le),?_⟩
  have he : m*(1/2-1/r) = c/(2*r) := by
    field_simp
    have hx : r*m = 2*m+c := by unfold r; field_simp
    nlinarith
  exact he.trans_le (div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith))

private theorem chain_log_bound {Q c : ℝ} (hQ : 1 ≤ Q) (hc : 0 < c) :
    log (2*Q) ≤ ((2:ℝ)^(c/2)/(c/2)) * Q^(c/2) := by
  have hQ₀ := zero_lt_one.trans_le hQ
  have hc₀ : 0 < c/2 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (2*Q)^(c/2) by positivity)
  rw [Real.log_rpow (by positivity),Real.mul_rpow (by positivity) hQ₀.le] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hc₀]
  linarith

theorem chain_loss_bound (n : ℕ) {c α C : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hα' : ((n+1:ℕ):ℝ)*α ≤ c/4) (hC : 1 ≤ C) :
    ∃ L ≥ (0:ℝ), ∀ Q : ℕ, 2 ≤ Q → ∀ R D b : ℝ, 0 ≤ R → R ≤ C*(Q:ℝ)^(n+1) →
      0 ≤ D → 0 ≤ b → D*b ≤ C*(Q:ℝ)^(-c) →
      (R^α)^2 * (D*b)^2 * log (2*(Q:ℝ)) ≤ L*((Q:ℝ)^(-(c/2)))^2 := by
  let J := (2:ℝ)^(c/2)/(c/2)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hC₀ := zero_le_one.trans hC
  refine ⟨(C^α)^2*C^2*J,by positivity,?_⟩
  intro Q hQ R D b hR hR' hD hb hDb
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hRα : R^α ≤ C^α * (Q:ℝ)^(c/4) := by
    refine (Real.rpow_le_rpow hR hR' hα).trans ?_
    rw [Real.mul_rpow hC₀ (by positivity), ← Real.rpow_natCast_mul hQ₀.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ₁ hα') (by positivity)
  have he : ((Q:ℝ)^(c/4))^2 * ((Q:ℝ)^(-c))^2 * (Q:ℝ)^(c/2) = ((Q:ℝ)^(-(c/2)))^2 := by
    simp only [← Real.rpow_mul_natCast hQ₀.le,← Real.rpow_add hQ₀, Nat.cast_ofNat]
    congr 1
    ring
  calc
    _ ≤ (C^α * (Q:ℝ)^(c/4))^2 * (C*(Q:ℝ)^(-c))^2 * (J*(Q:ℝ)^(c/2)) :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hRα 2)
        (pow_le_pow_left₀ (by positivity) hDb 2) (sq_nonneg _) (sq_nonneg _))
          (chain_log_bound hQ₁ hc) (zero_le_one.trans (one_le_profileLog hQ)) (by positivity)
    _ = _ := by rw [← he]; ring

end NilpotentActions.GradedModel
end

/-! One large-scale block, allowing the gain to come from either factor. -/

noncomputable section
open Finset
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

set_option maxHeartbeats 1500000 in
theorem largeBlock (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc : 0 < c) {U : ℝ} (hU : 1 ≤ U) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∃ A ≥ (0:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (band : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^d₀ ≤ (2:ℝ)^j) →
      ∀ {I : Type*} [Fintype I] {m : ℕ} [NeZero m]
      (freq : I → M.Index → ZMod m), Function.Injective freq →
      (∀ i, addOrderOf (freq i) ≤ 2*Q) →
      ∀ (D : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I), ‖D‖ ≤ U →
      ‖D‖*profileGain Q c band ≤ U*(Q:ℝ)^(-c) →
      ∀ (l : M.Point ℤ → ℂ), M.RepresentsBlock freq D l →
      ∀ F : M.LatticeL2,
      letI := M.finiteIndex
      let n := Fintype.card M.Index
      let k := M.profileBand hR hReg Q hQ band
      let V := fun g => variationPeak T (fun j => ((k j).twist l).op F g)
      (Fintype.card I:ℝ) ≤ U*(Q:ℝ)^(n+1) →
      Summable (fun g => (V g)^2) ∧
        (∑' g, (V g)^2) ≤ A*((Q:ℝ)^(-(c/2))*‖F‖)^2 := by
  let _ := M.finiteIndex
  let n := Fintype.card M.Index
  let J := 1+4*(n:ℝ)*U
  have hU₀ := zero_le_one.trans hU
  obtain ⟨r,hr,hα,hα'⟩ := choose_chain_exponent n hc
  obtain ⟨L,hL,hLoss⟩ := chain_loss_bound n hc hα hα' hU
  obtain ⟨d₁,hd₁,hv⟩ := M.vectorProfileVariation_sq hR hReg hScale hC hc le_rfl
  obtain ⟨H,hH,hVar⟩ := hv r hr
  obtain ⟨d₂,hd₂,hOut⟩ := M.outputBoxError hR hReg c hU
  let A := (chainCost r+1)^2*J^2*H
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨max d₁ d₂,hd₁.trans (le_max_left _ _),24+4*A*L,by positivity,?_⟩
  intro Q hQ band T hT I inst m inst' freq hf ho D hD hGain l hl F n' k V hCount
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hbase : 1 ≤ 2*(Q:ℝ) := by linarith
  have h₁ (j) (hj : j ∈ T) := (pow_le_pow_right₀ hbase (le_max_left d₁ d₂)).trans (hT j hj)
  have h₂ (j) (hj : j ∈ T) := (pow_le_pow_right₀ hbase (le_max_right d₁ d₂)).trans (hT j hj)
  let b := profileGain Q c band
  obtain ⟨hp,hb,_⟩ := profileGain_bounds hQ hc band
  have hW := hLoss Q hQ (Fintype.card I) ‖D‖ b (by positivity) hCount (norm_nonneg _) (hp.le.trans hb) hGain
  have hv' := hVar Q hQ band T h₁ (M.boxInput freq Q F)
  have hE := M.synthesisPeakEnergy_total (b := b) hQ freq hf ho hU₀ hr hH D T k F hCount hv'
  have hS (S : Finset (M.Point ℤ)) :
      (∑ g ∈ S, M.synthesisPeakEnergy freq D Q T k F g) ≤
        A*(L*((Q:ℝ)^(-(c/2)))^2)*‖F‖^2 :=
    (hE S).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hA) (sq_nonneg _))
  obtain ⟨hs,hb'⟩ := hOut Q hQ band T h₂ freq hf ho D hD l hl F hCount _ hS
  refine ⟨hs,hb'.trans ?_⟩
  have hdec := Real.rpow_le_rpow_of_exponent_le hQ₁ (show -c ≤ -(c/2) by linarith)
  have hdec' := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hdec (norm_nonneg F)) 2
  exact (add_le_add (mul_le_mul_of_nonneg_left hdec' (show (0:ℝ) ≤ 24 by norm_num))
    le_rfl).trans_eq (by ring)

end NilpotentActions.GradedModel
end

/-! Finite kernels implementing the low part at each dyadic time. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def stepScale (ψ : ℝ → ℝ) (B : ℝ) (j : ℕ) : ScaleKernel M where
  value g := M.horizontalStepKernel ψ B ((2:ℝ)^j) g.coord
  window := (wordBox 2 ((2:ℝ)^j) B).image (M.wordPoint horizontalDirectLetters)
  outside g hg := by
    have he : (wordBox 2 ((2:ℝ)^j) B).filter
        (fun z => M.wordPoint horizontalDirectLetters z = g) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz => hg
        (mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    change M.normalizedHorizontalWordFiber horizontalDirectLetters ψ ((2:ℝ)^j) B g = 0
    rw [normalizedHorizontalWordFiber,he,sum_empty,mul_zero]

variable {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

def liftScale (Q : ℕ) (hQ : 1 ≤ Q) (j : ℕ) : ScaleKernel M :=
  (M.profileScale hR hReg Q hQ j).twist (M.latticeBlock (Icc 1 Q))

def lowScale (B : ℝ) (D Q : ℕ) (hQ : 1 ≤ Q) (j : ℕ) : ScaleKernel M :=
  if (2:ℝ)^j < (Q:ℝ)^D then M.stepScale ψ B j else M.liftScale hR hReg Q hQ j

def orderScale (Q : ℕ) (hQ : 2 ≤ Q) (high : Bool) (j : ℕ) : ScaleKernel M :=
  (M.profileBand hR hReg Q hQ (!high) j).twist (M.latticeBlock (horizontalBlockOrders Q high))

theorem latticeBlock_double (Q : ℕ) (g : M.Point ℤ) :
    M.latticeBlock (Icc 1 (2*Q)) g =
      M.latticeBlock (Icc 1 Q) g + M.latticeBlock (Ioc Q (2*Q)) g := by
  have hu : Icc 1 (2*Q) = Icc 1 Q ∪ Ioc Q (2*Q) := by
    ext q
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 Q) (Ioc Q (2*Q)) := by
    refine disjoint_left.mpr fun q h₁ h₂ => ?_
    exact (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2
  unfold latticeBlock
  rw [hu,sum_union hd]

theorem liftScale_doubling (Q : ℕ) (hQ : 2 ≤ Q) (j : ℕ) :
    (M.liftScale hR hReg (2*Q) (by omega) j).op - (M.liftScale hR hReg Q (by omega) j).op =
    (M.orderScale hR hReg Q hQ true j).op + (M.orderScale hR hReg Q hQ false j).op := by
  apply sub_eq_iff_eq_add'.mp
  rw [← ScaleKernel.op_diff,← ScaleKernel.op_diff]
  ext F g
  rw [ScaleKernel.op_apply,ScaleKernel.op_apply]
  refine tsum_congr fun x => ?_
  simp only [liftScale,orderScale,profileBand,horizontalBlockOrders,ScaleKernel.diff,
    ScaleKernel.twist,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,M.latticeBlock_double]
  ring

theorem lowScale_doubling {D Q : ℕ} (hQ : 2 ≤ Q) (j : ℕ)
    (h : (2*(Q:ℝ))^D ≤ (2:ℝ)^j) :
    (M.lowScale hR hReg B D (2*Q) (by omega) j).op -
      (M.lowScale hR hReg B D Q (by omega) j).op =
    (M.orderScale hR hReg Q hQ true j).op + (M.orderScale hR hReg Q hQ false j).op := by
  have h' := (pow_le_pow_left₀ (show 0 ≤ (Q:ℝ) by positivity)
    (show (Q:ℝ) ≤ 2*Q by linarith [Nat.cast_nonneg (α := ℝ) Q]) D).trans h
  rw [lowScale,Nat.cast_mul,Nat.cast_ofNat,ite_eq_right (not_lt.mpr h),
    lowScale,ite_eq_right (not_lt.mpr h')]
  exact M.liftScale_doubling hR hReg Q hQ j

variable [M.AxisLaws] [M.BracketLaws]

theorem liftScale_value (Q : ℕ) (hQ : 1 ≤ Q) (j : ℕ) (g : M.Point ℤ) :
    (M.liftScale hR hReg Q hQ j).value g =
      M.horizontalLiftSum ψ (fun y => (M.dilatedProfile Q ρ y : ℂ)) ((2:ℝ)^j) Q g.coord := by
  rw [horizontalLiftSum_eq_profile,funext (hReg Q hQ).1]
  simp only [liftScale,profileScale,smoothScale,ScaleKernel.twist,latticeBlock,sampledProfile,mul_one]

theorem lowScale_value (B : ℝ) (D Q : ℕ) (hQ : 1 ≤ Q) (j : ℕ) (g : M.Point ℤ) :
    (M.lowScale hR hReg B D Q hQ j).value g =
      M.horizontalLow ψ B ρ D Q ((2:ℝ)^j) g.coord := by
  unfold lowScale horizontalLow
  split
  · rfl
  · exact M.liftScale_value hR hReg Q hQ j g

theorem liftScale_apply (Q : ℕ) (hQ : 1 ≤ Q) (j : ℕ) (F : M.LatticeL2) (g : M.Point ℤ) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    (M.liftScale hR hReg Q hQ j).op F g =
      leftSample Measure.count (fun x : M.Point ℤ => M.horizontalLiftSum ψ
        (fun y => (M.dilatedProfile Q ρ y : ℂ)) ((2:ℝ)^j) Q x.coord) F g := by
  let _ : MeasurableSpace (M.Point ℤ) := ⊤
  simp_rw [← M.liftScale_value hR hReg Q hQ j]
  rfl

theorem stepScale_apply (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (j : ℕ) (F : M.LatticeL2) (g : M.Point ℤ) :
    (M.stepScale ψ B j).op F g = M.sampledHorizontalAverage ψ B ((2:ℝ)^j) F g :=
  M.horizontalStepKernel_apply ψ hB (by positivity) hψ h0 F g

end NilpotentActions.GradedModel
end

/-! The maximal estimate for a doubling above the larger cutoff. -/

noncomputable section
open Finset
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

set_option maxHeartbeats 1400000 in
theorem largeOrderScale (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hBlock : ∀ Q : ℕ, 2 ≤ Q → ∀ high : Bool, M.QuotientBlockBounds c C Q high) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∃ A ≥ (0:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (high : Bool)
      (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^d₀ ≤ (2:ℝ)^j) →
      ∀ F : M.LatticeL2,
      let V := fun g => variationPeak T
        (fun j => (M.orderScale hR hReg Q hQ high j).op F g)
      Summable (fun g => (V g)^2) ∧
        (∑' g, (V g)^2) ≤ A*((Q:ℝ)^(-(c/2))*‖F‖)^2 := by
  let _ := M.finiteIndex
  let n := Fintype.card M.Index
  let U := max C ((2:ℝ)^(n+1))
  have hCU : C ≤ U := le_max_left _ _
  have hC₀ := zero_le_one.trans hC
  obtain ⟨d₀,hd₀,A,hA,h⟩ := M.largeBlock hR hReg hScale hC hc (hC.trans hCU)
  refine ⟨d₀,hd₀,A,hA,?_⟩
  intro Q hQ high T hT F
  let m := (2*Q).factorial
  let _ : NeZero m := ⟨(Nat.factorial_pos _).ne'⟩
  let S := horizontalBlockOrders Q high
  let I := QuotientLabel M.Index m S
  let freq : I → M.Index → ZMod m := Subtype.val
  let D := M.quotientOperator m S
  obtain ⟨hf,ho,hCount,hD,_,hm⟩ := hBlock Q hQ high
  have hsize : (Fintype.card I:ℝ) ≤ U*(Q:ℝ)^(n+1) :=
    hCount.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hrep : M.RepresentsBlock freq D (M.latticeBlock S) := hm
  have hp := (profileGain_bounds hQ hc true).1
  have hq : (Q:ℝ)^(-c) ≤ 1 := (profileGain_bounds hQ hc true).2.2
  have hNorm : ‖D‖ ≤ U := by
    refine hD.trans ?_
    split
    · exact (mul_le_of_le_one_right hC₀ hq).trans hCU
    · exact hCU
  have hGain : ‖D‖ * profileGain Q c (!high) ≤ U*(Q:ℝ)^(-c) := by
    have hD' : ‖D‖ ≤ (if high then C*(Q:ℝ)^(-c) else C) := hD
    have hstep := mul_le_mul_of_nonneg_right hCU hp.le
    cases high
    · exact mul_le_mul_of_nonneg_right hNorm hp.le
    · rw [show profileGain Q c (!true) = 1 by rfl,mul_one]
      exact hD'.trans hstep
  exact h Q hQ (!high) T hT freq hf ho D hNorm hGain _ hrep F hsize

/-- The two maxima are combined only after the block norm and profile gain
have been paired at their respective orders. Any larger cutoff is allowed. -/
theorem largeDoubling (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hBlock : ∀ Q : ℕ, 2 ≤ Q → ∀ high : Bool, M.QuotientBlockBounds c C Q high) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∃ A ≥ (0:ℝ), ∀ D : ℕ, d₀ ≤ D →
      ∀ (Q : ℕ) (hQ : 2 ≤ Q) (T : Finset ℕ), (∀ j ∈ T, (2*(Q:ℝ))^D ≤ (2:ℝ)^j) →
      ∀ F : M.LatticeL2,
      let V := fun g => variationPeak T (fun j =>
        (M.lowScale hR hReg B D (2*Q) (by omega) j).op F g -
          (M.lowScale hR hReg B D Q (by omega) j).op F g)
      Summable (fun g => (V g)^2) ∧
        (∑' g, (V g)^2) ≤ 4*A*((Q:ℝ)^(-(c/2))*‖F‖)^2 := by
  obtain ⟨d₀,hd₀,A,hA,h⟩ := M.largeOrderScale hR hReg hScale hC hc hBlock
  refine ⟨d₀,hd₀,A,hA,?_⟩
  intro D hD Q hQ T hT F V
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hT' (j) (hj : j ∈ T) :=
    (pow_le_pow_right₀ (show 1 ≤ 2*(Q:ℝ) by linarith) hD).trans (hT j hj)
  let x (b : Bool) (j : ℕ) := (M.orderScale hR hReg Q hQ b j).op F
  let W b g := variationPeak T (fun j => x b j g)
  have hOne (g) : (V g)^2 ≤ 2*((W true g)^2 + (W false g)^2) := by
    have hv : V g ≤ W true g + W false g := by
      refine variationPeak_le (add_nonneg (variationPeak_nonneg _ _) (variationPeak_nonneg _ _)) ?_
      intro j hj
      have he := congrArg (fun A : M.LatticeL2 →L[ℂ] M.LatticeL2 => A F g)
        (M.lowScale_doubling (B := B) hR hReg hQ j (hT j hj))
      change (M.lowScale hR hReg B D (2*Q) (by omega) j).op F g -
        (M.lowScale hR hReg B D Q (by omega) j).op F g = x true j g + x false j g at he
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_le_variationPeak hj (fun j => x true j g)) (norm_le_variationPeak hj (fun j => x false j g)))
    refine (pow_le_pow_left₀ (variationPeak_nonneg _ _) hv 2).trans ?_
    nlinarith only [sq_nonneg (W true g-W false g)]
  obtain ⟨hst,ht⟩ := h Q hQ true T hT' F
  obtain ⟨hsf,hf⟩ := h Q hQ false T hT' F
  have hS (S : Finset (M.Point ℤ)) : (∑ g ∈ S, (V g)^2) ≤ 4*A*((Q:ℝ)^(-(c/2))*‖F‖)^2 := by
    refine (sum_le_sum fun g (_ : g ∈ S) => hOne g).trans ?_
    rw [← mul_sum,sum_add_distrib]
    have ht' := (hst.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans ht
    have hf' := (hsf.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hf
    exact (mul_le_mul_of_nonneg_left (add_le_add ht' hf') (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
      (by ring)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

end NilpotentActions.GradedModel
end

/-! Combine the transition interval with the large-scale doubling. -/

noncomputable section
open Finset
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

theorem middleDyadics_card {Q D : ℕ} (T : Finset ℕ)
    (h : ∀ j ∈ T, (Q:ℝ)^D ≤ (2:ℝ)^j ∧ (2:ℝ)^j < (2*(Q:ℝ))^D) :
    T.card ≤ D := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  let i := T.min' hT
  have hi := (h i (min'_mem _ _)).1
  have hsub : T ⊆ Ico i (i+D) := by
    intro j hj
    refine mem_Ico.mpr ⟨min'_le T j hj,?_⟩
    by_contra! hij
    have hle := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hij
    rw [pow_add,mul_comm] at hle
    have hv := (h j hj).2
    rw [mul_pow] at hv
    exact hv.not_ge ((mul_le_mul_of_nonneg_left hi (by positivity)).trans hle)
  exact (card_le_card hsub).trans_eq (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])

theorem choose_low_cutoff (d₀ : ℕ) (C : ℝ) :
    ∃ D : ℕ, d₀ ≤ D ∧ ∀ Q : ℕ, 2 ≤ Q → C*(Q:ℝ)^C ≤ (Q:ℝ)^D := by
  obtain ⟨e,_,h⟩ := dyadic_cutoff (A := 1) (C := C) (c := 1) 0
  refine ⟨max d₀ (2*e),le_max_left _ _,?_⟩
  intro Q hQ
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq₁ : (1:ℝ) ≤ Q := by linarith
  refine (h Q hq₁).1.trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ hq₁ (le_max_right d₀ (2*e)))
  rw [pow_mul,sq]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hq (by positivity)) e

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

theorem step_lift_error (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {Q : ℕ} (hQ : 2 ≤ Q) (j : ℕ) (ht : C*(Q:ℝ)^C ≤ (2:ℝ)^j) :
    ‖(M.stepScale ψ B j).op - (M.liftScale hR hReg Q (by omega) j).op‖ ≤ C*(Q:ℝ)^(-c) := by
  obtain ⟨T,A,Φ₁,Φ₂,hT,hA,_,_,hE⟩ := hScale hQ ht
  have he : (M.stepScale ψ B j).op = T := by
    ext F g
    exact (M.stepScale_apply hB hψ h0 j F g).trans (hT F g).symm
  have he' : (M.liftScale hR hReg Q (by omega) j).op = A := by
    ext F g
    exact (M.liftScale_apply hR hReg Q (by omega) j F g).trans (hA F g).symm
  rw [he,he']
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans hE

set_option maxHeartbeats 1300000 in
theorem allDyadicDoubling (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hBlock : ∀ Q : ℕ, 2 ≤ Q → ∀ high : Bool, M.QuotientBlockBounds c C Q high) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ A ≥ (0:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (T : Finset ℕ) (F : M.LatticeL2),
      let V := fun g => variationPeak T (fun j =>
        (M.lowScale hR hReg B D (2*Q) (by omega) j).op F g -
          (M.lowScale hR hReg B D Q (by omega) j).op F g)
      Summable (fun g => (V g)^2) ∧ (∑' g, (V g)^2) ≤ A*((Q:ℝ)^(-(c/2))*‖F‖)^2 := by
  obtain ⟨d₀,hd₀,A,hA,h⟩ := M.largeDoubling hR hReg hScale hC hc hBlock
  obtain ⟨D,hD,hCut⟩ := choose_low_cutoff d₀ C
  refine ⟨D,hd₀.trans hD,4*A+D*C^2,by positivity,?_⟩
  intro Q hQ T F V
  let U j := (M.lowScale hR hReg B D (2*Q) (by omega) j).op -
    (M.lowScale hR hReg B D Q (by omega) j).op
  let L := T.filter (fun j => (2*(Q:ℝ))^D ≤ (2:ℝ)^j)
  let J := T.filter (fun j => (Q:ℝ)^D ≤ (2:ℝ)^j ∧ (2:ℝ)^j < (2*(Q:ℝ))^D)
  let W g := variationPeak L (fun j => U j F g)
  let E := (Q:ℝ)^(-(c/2))*‖F‖
  have hC₀ := zero_le_one.trans hC
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hLarge (j) (hj : j ∈ L) := (mem_filter.mp hj).2
  have hMid (j) (hj : j ∈ J) := (mem_filter.mp hj).2
  have hCard : (J.card:ℝ) ≤ D := by exact_mod_cast middleDyadics_card J hMid
  obtain ⟨hs,hv⟩ := h D hD Q hQ L hLarge F
  have hJ (j) (hj : j ∈ J) : ‖U j F‖ ≤ C*E := by
    obtain ⟨hl,hu⟩ := hMid j hj
    have he : ‖U j‖ ≤ C*(Q:ℝ)^(-c) := by
      unfold U
      rw [lowScale,Nat.cast_mul,Nat.cast_ofNat,ite_eq_left hu,
        lowScale,ite_eq_right (not_lt.mpr hl)]
      exact M.step_lift_error hR hReg hScale hB hψ h0 hQ j ((hCut Q hQ).trans hl)
    have hdec := Real.rpow_le_rpow_of_exponent_le hQ₁ (show -c ≤ -(c/2) by linarith)
    unfold E
    rw [← mul_assoc]
    exact ((U j).le_opNorm F).trans (mul_le_mul_of_nonneg_right
      (he.trans (mul_le_mul_of_nonneg_left hdec hC₀)) (norm_nonneg _))
  have hOne (g) : (V g)^2 ≤ (W g)^2 + ∑ j ∈ J, ‖U j F g‖^2 := by
    let b := (W g)^2 + ∑ j ∈ J, ‖U j F g‖^2
    have hb : 0 ≤ b := by unfold b; positivity
    suffices hv : V g ≤ Real.sqrt b from
      (pow_le_pow_left₀ (variationPeak_nonneg _ _) hv 2).trans_eq (Real.sq_sqrt hb)
    refine variationPeak_le (Real.sqrt_nonneg _) fun j hj => Real.le_sqrt_of_sq_le ?_
    change ‖U j F g‖^2 ≤ _
    rcases le_or_gt ((2*(Q:ℝ))^D) ((2:ℝ)^j) with h₁ | h₁
    · exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_variationPeak (mem_filter.mpr ⟨hj,h₁⟩ : j ∈ L) (fun j => U j F g)) 2).trans
          (le_add_of_nonneg_right (by positivity))
    rcases le_or_gt ((Q:ℝ)^D) ((2:ℝ)^j) with h₂ | h₂
    · exact (single_le_sum (f := fun j => ‖U j F g‖^2) (fun _ _ => sq_nonneg _)
        (mem_filter.mpr ⟨hj,h₂,h₁⟩ : j ∈ J)).trans (le_add_of_nonneg_left (sq_nonneg _))
    · have he : U j = 0 := by
        unfold U
        rw [lowScale,Nat.cast_mul,Nat.cast_ofNat,ite_eq_left h₁,lowScale,ite_eq_left h₂,sub_self]
      simpa [he] using hb
  have hS (S : Finset (M.Point ℤ)) : (∑ g ∈ S, (V g)^2) ≤ (4*A+D*C^2)*E^2 := by
    refine (sum_le_sum fun g (_ : g ∈ S) => hOne g).trans ?_
    rw [sum_add_distrib,add_mul,sum_comm (s := S) (t := J)]
    refine add_le_add ((hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hv) ?_
    calc
      _ ≤ ∑ _ ∈ J, (C*E)^2 := by
        refine sum_le_sum fun j hj => ?_
        have hu := M.latticeL2_hasSum_norm (U j F)
        exact ((hu.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq hu.tsum_eq).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hJ j hj) 2)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hCard (sq_nonneg _)).trans_eq (by ring)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hS,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

end NilpotentActions.GradedModel
end

/-! Telescope the cutoff on a finite time set. The geometric series
is summed before taking the supremum over finite sets. -/

noncomputable section
open Finset
open scoped Classical NNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C : ℝ} {K N : ℝ≥0}
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

def highScale (B : ℝ) (D Q : ℕ) (hQ : 2 ≤ Q) (j : ℕ) : ScaleKernel M :=
  (M.stepScale ψ B j).diff (M.lowScale hR hReg B D Q (by omega) j)

theorem highScale_apply (B : ℝ) (D Q : ℕ) (hQ : 2 ≤ Q) (j : ℕ)
    (F : M.LatticeL2) (g : M.Point ℤ) :
    (M.highScale hR hReg B D Q hQ j).op F g =
      (M.stepScale ψ B j).op F g - (M.lowScale hR hReg B D Q (by omega) j).op F g := by
  rw [highScale,ScaleKernel.op_diff]
  rfl

set_option maxHeartbeats 1200000 in
theorem scalarHighMax [M.AxisLaws] [M.BracketLaws]
    (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hBlock : ∀ Q : ℕ, 2 ≤ Q → ∀ high : Bool, M.QuotientBlockBounds c C Q high) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ H ≥ (0:ℝ), ∀ (Q : ℕ) (hQ : 2 ≤ Q) (T : Finset ℕ)
      (F : M.LatticeL2) (S : Finset (M.Point ℤ)),
      let V := fun g => variationPeak T (fun j => (M.highScale hR hReg B D Q hQ j).op F g)
      (∑ g ∈ S, (V g)^2) ≤ (H*(Q:ℝ)^(-(c/2))*‖F‖)^2 := by
  obtain ⟨D,hD,A,hA,h⟩ := M.allDyadicDoubling hR hReg hScale hB hψ h0 hC hc hBlock
  let z := (2:ℝ)^(-(c/2))
  have hz : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hz' : 0 < 1-z := sub_pos.mpr hz
  let H := Real.sqrt A / (1-z)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨D,hD,H,hH,?_⟩
  intro Q hQ T F S
  let V (q : ℕ) (hq : 2 ≤ q) (g : M.Point ℤ) :=
    variationPeak T (fun j => (M.highScale hR hReg B D q hq j).op F g)
  let W (q : ℕ) := H*(q:ℝ)^(-(c/2))*‖F‖
  have hi (n : ℕ) (q : ℕ) (hq : 2 ≤ q)
      (ht : ∀ j ∈ T, (2:ℝ)^j < ((2:ℝ)^n * q)^D) :
      (∑ g ∈ S, (V q hq g)^2) ≤ (W q)^2 := by
    induction n generalizing q with
    | zero =>
      have he (g) : V q hq g ≤ 0 := by
        refine variationPeak_le le_rfl fun j hj => ?_
        have hj' := ht j hj
        rw [pow_zero,one_mul] at hj'
        rw [highScale_apply,lowScale,ite_eq_left hj',sub_self,norm_zero]
      have hv (g) : V q hq g = 0 := le_antisymm (he g) (variationPeak_nonneg _ _)
      simp [hv,sq_nonneg]
    | succ n ih =>
      have hq' : 2 ≤ 2*q := by omega
      have ht' (j) (hj : j ∈ T) : (2:ℝ)^j < ((2:ℝ)^n * ((2*q:ℕ):ℝ))^D := by
        rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,← pow_succ]
        exact ht j hj
      let x j := (M.lowScale hR hReg B D (2*q) (by omega) j).op F
      let y j := (M.lowScale hR hReg B D q (by omega) j).op F
      let E g := variationPeak T (fun j => x j g - y j g)
      let L := Real.sqrt A * ((q:ℝ)^(-(c/2))*‖F‖)
      have hL : 0 ≤ L := by unfold L; positivity
      obtain ⟨hs,hv⟩ := h q hq T F
      have hs' : (∑ g ∈ S, (E g)^2) ≤ L^2 := by
        unfold L
        rw [mul_pow, Real.sq_sqrt hA]
        exact (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans hv
      have hw : W (2*q) + L = W q := by
        unfold W L
        rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
        have he : H * z + Real.sqrt A = H := by
          unfold H
          field_simp
          ring
        change H * (z * _) * _ + _ = _
        linear_combination (q:ℝ)^(-(c/2))*‖F‖ * he
      have hOne (g) : V q hq g ≤ V (2*q) hq' g + E g := by
        refine variationPeak_le (add_nonneg (variationPeak_nonneg _ _) (variationPeak_nonneg _ _)) ?_
        intro j hj
        have he : (M.highScale hR hReg B D q hq j).op F g =
            (M.highScale hR hReg B D (2*q) hq' j).op F g + (x j g - y j g) := by
          rw [highScale_apply,highScale_apply]
          unfold x y
          ring
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add
          (norm_le_variationPeak hj (fun j => (M.highScale hR hReg B D (2*q) hq' j).op F g))
          (norm_le_variationPeak hj (fun j => x j g - y j g)))
      refine (sum_le_sum fun g (_ : g ∈ S) => pow_le_pow_left₀
        (variationPeak_nonneg _ _) (hOne g) 2).trans ?_
      have hW : 0 ≤ W (2*q) := by unfold W; positivity
      have hsum := chain_add_sq S (μ := 1) zero_le_one hW hL (V (2*q) hq') E
        (by simpa only [one_mul] using ih (2*q) hq' ht') (by simpa only [one_mul] using hs')
      simpa only [one_mul,hw] using hsum
  refine hi (T.sup id + 1) Q hQ ?_
  intro j hj
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hj' : j < T.sup id + 1 := Nat.lt_succ_of_le (le_sup (f := id) hj)
  have hOne : (1:ℝ) ≤ (2:ℝ)^(T.sup id + 1) := one_le_pow₀ (by norm_num)
  refine (pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) hj').trans_le ?_
  exact (le_mul_of_one_le_right (by positivity) hq).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOne hq) (by omega))

end NilpotentActions.GradedModel
end

/-! Lift the fixed-input estimate to a Hilbert space. For a finite
test window take the span of the tested outputs. The projected inputs
remain square summable by Bessel's inequality. -/

noncomputable section
open Finset
open scoped Classical InnerProductSpace

namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def ScaleKernel.act (k : ScaleKernel M) (F : M.Point ℤ → E) (g : M.Point ℤ) : E :=
  ∑ a ∈ k.window, k.value a • F (a*g)

theorem ScaleKernel.act_tsum (k : ScaleKernel M) (F : M.Point ℤ → E) (g : M.Point ℤ) :
    k.act F g = ∑' a, k.value a • F (a*g) :=
  (tsum_eq_sum fun a ha => by rw [k.outside a ha,zero_smul]).symm

theorem ScaleKernel.act_inner (k : ScaleKernel M) (F : M.Point ℤ → E) (e : E)
    (f : M.LatticeL2) (hf : ∀ g, f g = ⟪e,F g⟫_ℂ) (g : M.Point ℤ) :
    ⟪e,k.act F g⟫_ℂ = k.op f g := by
  rw [ScaleKernel.act,inner_sum,k.op_sum]
  exact sum_congr rfl fun a _ => by rw [inner_smul_right,hf]

variable (M)

omit [M.ProductLaws] in
theorem packInnerInputs {I : Type*} [Fintype I] (e : I → E) (he : Orthonormal ℂ e)
    (F : M.Point ℤ → E) (hF : Summable (fun g => ‖F g‖^2)) :
    ∃ f : I → M.LatticeL2, (∀ i g, f i g = ⟪e i,F g⟫_ℂ) ∧
      (∑ i, ‖f i‖^2) ≤ ∑' g, ‖F g‖^2 := by
  let a (g : M.Point ℤ) (i : I) := ⟪e i,F g⟫_ℂ
  have h (g) : (∑ i, ‖a g i‖^2) ≤ ‖F g‖^2 := he.sum_inner_products_le (s := univ) _
  have hs := Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) h hF
  obtain ⟨f,hf,hE⟩ := M.packLatticeCoefficients a hs
  exact ⟨f,hf,hE.trans_le (hs.tsum_le_tsum h hF)⟩

set_option maxHeartbeats 800000 in
theorem vectorPeak_window (k : ℕ → ScaleKernel M) (T : Finset ℕ) (S : Finset (M.Point ℤ))
    {L : ℝ} (h : ∀ f : M.LatticeL2,
      (∑ g ∈ S, (variationPeak T fun j => (k j).op f g)^2) ≤ L^2 * ‖f‖^2)
    (F : M.Point ℤ → E) (hF : Summable (fun g => ‖F g‖^2)) :
    (∑ g ∈ S, (variationPeak T fun j => (k j).act F g)^2) ≤ L^2 * ∑' g, ‖F g‖^2 := by
  let X := (S ×ˢ T).image (fun p => (k p.2).act F p.1)
  let P := Submodule.span ℂ (X : Set E)
  let _ : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ X.finite_toSet
  let I := Fin (Module.finrank ℂ P)
  let b := stdOrthonormalBasis ℂ P
  let e : I → E := fun i => (b i : E)
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  obtain ⟨f,hf,henergy⟩ := M.packInnerInputs e he F hF
  let V i g := variationPeak T (fun j => (k j).op (f i) g)
  have hOne (g) (hg : g ∈ S) : (variationPeak T fun j => (k j).act F g)^2 ≤ ∑ i, (V i g)^2 := by
    have hx : variationPeak T (fun j => (k j).act F g) ≤ Real.sqrt (∑ i, (V i g)^2) := by
      refine variationPeak_le (Real.sqrt_nonneg _) fun j hj => Real.le_sqrt_of_sq_le ?_
      have hP : (k j).act F g ∈ P :=
        Submodule.subset_span (mem_image.mpr ⟨(g,j),mem_product.mpr ⟨hg,hj⟩,rfl⟩ : (k j).act F g ∈ X)
      have hb : (∑ i, ‖⟪e i,(k j).act F g⟫_ℂ‖^2) = ‖(k j).act F g‖^2 :=
        b.sum_sq_norm_inner_right ⟨_,hP⟩
      rw [← hb]
      refine sum_le_sum fun i _ => ?_
      rw [ScaleKernel.act_inner _ F (e i) (f i) (hf i)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_variationPeak hj (fun j => (k j).op (f i) g)) 2
    exact (pow_le_pow_left₀ (variationPeak_nonneg _ _) hx 2).trans_eq
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum hOne).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun i (_ : i ∈ univ) => h (f i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left henergy (sq_nonneg _)

open Filter Topology

/-- Monotone convergence of the finite time maxima. The bound includes
pointwise boundedness, so the conditional supremum is well defined. -/
theorem peak_l2_iSup {G : Type*} {X : Type*} [NormedAddCommGroup X]
    (a : ℕ → G → X) {A : ℝ}
    (h : ∀ (T : Finset ℕ) (S : Finset G), (∑ g ∈ S, (variationPeak T fun j => a j g)^2) ≤ A) :
    let V := fun g => ⨆ j : ℕ, ‖a j g‖
    (∀ g, BddAbove (Set.range fun j => ‖a j g‖)) ∧
    Summable (fun g => (V g)^2) ∧ (∑' g, (V g)^2) ≤ A := by
  intro V
  let w g (T : Finset ℕ) := variationPeak T (fun j => a j g)
  have hle g T : w g T ≤ Real.sqrt A := by
    apply Real.le_sqrt_of_sq_le
    simpa only [sum_singleton,w] using h T {g}
  have hb (g : G) : BddAbove (Set.range (w g)) :=
    ⟨Real.sqrt A,by rintro _ ⟨T,rfl⟩; exact hle g T⟩
  have ha (g : G) : BddAbove (Set.range fun j => ‖a j g‖) := by
    refine ⟨Real.sqrt A,?_⟩
    rintro _ ⟨j,rfl⟩
    exact (norm_le_variationPeak (mem_singleton_self j) (fun j => a j g)).trans (hle g {j})
  have ht (g : G) : Tendsto (w g) atTop (𝓝 (V g)) := by
    have h₀ : 0 ≤ V g := (norm_nonneg _).trans (le_ciSup (ha g) 0)
    have he : (⨆ T, w g T) = V g := by
      apply le_antisymm
      · exact ciSup_le fun T => variationPeak_le h₀ fun j _ => le_ciSup (ha g) j
      · exact ciSup_le fun j =>
          (norm_le_variationPeak (mem_singleton_self j) (fun j => a j g)).trans (le_ciSup (hb g) {j})
    rw [← he]
    refine tendsto_atTop_ciSup ?_ (hb g)
    intro U T hUT
    exact variationPeak_le (variationPeak_nonneg _ _) fun j hj =>
      norm_le_variationPeak (hUT hj) (fun j => a j g)
  have hS (S : Finset G) : (∑ g ∈ S, (V g)^2) ≤ A :=
    le_of_tendsto (tendsto_finsetSum S (fun g _ => (ht g).pow 2))
      (Eventually.of_forall fun T => h T S)
  exact ⟨ha,summable_of_sum_le (fun _ => sq_nonneg _) hS,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hS⟩

end NilpotentActions.GradedModel
end

/-! The fixed-input maximal estimate.
The same cutoff D gives the local support and size bounds for the low part. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff

namespace NilpotentActions.GradedModel

universe u v

variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]
  {ψ : ℝ → ℝ} {ρ : (M.Index → ℝ) → ℝ} {B R c C : ℝ} {K N : ℝ≥0}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def horizontalHigh (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (D Q : ℕ) (t : ℝ) (z : M.Index → ℤ) : ℂ :=
  M.horizontalStepKernel ψ B t z - M.horizontalLow ψ B ρ D Q t z

def highAverage (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (D Q j : ℕ) (F : M.Point ℤ → E) (g : M.Point ℤ) : E :=
  ∑' a : M.Point ℤ, M.horizontalHigh ψ B ρ D Q ((2:ℝ)^j) a.coord • F (a*g)

/-- Sums are with counting measure. The same input F is used at every time. -/
def HighMaxEstimate (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (D : ℕ)
    (c H : ℝ) : Prop :=
  ∀ (Q : ℕ), 2 ≤ Q →
    ∀ {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (F : M.Point ℤ → X),
    Summable (fun g => ‖F g‖^2) →
    let V := fun g => ⨆ j : ℕ, ‖M.highAverage ψ B ρ D Q j F g‖
    (∀ j g, Summable (fun a : M.Point ℤ =>
      M.horizontalHigh ψ B ρ D Q ((2:ℝ)^j) a.coord • F (a*g))) ∧
    (∀ g, BddAbove (Set.range fun j => ‖M.highAverage ψ B ρ D Q j F g‖)) ∧
    Summable (fun g => (V g)^2) ∧
    (∑' g, (V g)^2) ≤ (H*(Q:ℝ)^(-c))^2 * ∑' g, ‖F g‖^2 ∧
    Real.sqrt (∑' g, (V g)^2) ≤ H*(Q:ℝ)^(-c)*Real.sqrt (∑' g, ‖F g‖^2)

variable [M.AxisLaws] [M.BracketLaws]
  (hR : 1 ≤ R) (hReg : M.HorizontalRegular ψ ρ R K N)

theorem highScale_value (B : ℝ) (D Q : ℕ) (hQ : 2 ≤ Q) (j : ℕ) (a : M.Point ℤ) :
    (M.highScale hR hReg B D Q hQ j).value a =
      M.horizontalHigh ψ B ρ D Q ((2:ℝ)^j) a.coord := by
  unfold highScale horizontalHigh
  simp only [ScaleKernel.diff,stepScale,M.lowScale_value hR hReg]

theorem highScale_act (B : ℝ) (D Q : ℕ) (hQ : 2 ≤ Q) (j : ℕ) (F : M.Point ℤ → E) (g : M.Point ℤ) :
    (M.highScale hR hReg B D Q hQ j).act F g = M.highAverage ψ B ρ D Q j F g := by
  rw [ScaleKernel.act_tsum]
  simp only [M.highScale_value hR hReg, highAverage]

include hR hReg in
theorem highMax_of_regular (hScale : M.HorizontalScaleEstimate ψ B ρ c C)
    (hB : 0 ≤ B) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hBlock : ∀ Q : ℕ, 2 ≤ Q → ∀ high : Bool, M.QuotientBlockBounds c C Q high) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ H ≥ (0:ℝ), HighMaxEstimate.{u,v} M ψ B ρ D (c/2) H := by
  obtain ⟨D,hD,H,hH,h⟩ := M.scalarHighMax hR hReg hScale hB hψ h0 hC hc hBlock
  refine ⟨D,hD,H,hH,?_⟩
  intro Q hQ X inst inst' F hF V
  let L := H*(Q:ℝ)^(-(c/2))
  let k := M.highScale hR hReg B D Q hQ
  have hL : 0 ≤ L := by unfold L; positivity
  have hS (T : Finset ℕ) (S : Finset (M.Point ℤ)) :
      (∑ g ∈ S, (variationPeak T fun j => M.highAverage ψ B ρ D Q j F g)^2) ≤
        L^2 * ∑' g, ‖F g‖^2 := by
    simp_rw [← M.highScale_act hR hReg B D Q hQ]
    refine M.vectorPeak_window k T S (L := L) ?_ F hF
    intro f
    rw [← mul_pow]
    exact h Q hQ T f S
  obtain ⟨hb,hs,hv⟩ := peak_l2_iSup (fun j => M.highAverage ψ B ρ D Q j F) hS
  refine ⟨?_,hb,hs,hv,?_⟩
  · intro j g
    refine summable_of_ne_finset_zero (s := (k j).window) fun a ha => ?_
    rw [← M.highScale_value hR hReg B D Q hQ j a, (k j).outside a ha,zero_smul]
  · refine (Real.sqrt_le_sqrt hv).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL]

/-- Fixed-input maximal estimate and support and size estimates for the same low kernel.
The estimate holds for all integer cutoffs Q ≥ 2 and all dyadic lengths 2^j, j ≥ 0. -/
theorem fixedInputMax
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ c > (0:ℝ), ∃ H ≥ (0:ℝ), ∃ C ≥ (1:ℝ), ∃ A : ℕ, 1 ≤ A ∧
      HighMaxEstimate.{u,v} M ψ B ρ D c H ∧
      ∀ {Q : ℕ}, 1 ≤ Q → ∀ {t : ℝ}, 1 ≤ t → ∀ z : M.Index → ℤ,
        let k := M.horizontalLow ψ B ρ D Q t z
        (k ≠ 0 → M.gauge (M.coefficientHom (Int.castRingHom ℝ) ⟨z⟩) ≤ C*t) ∧
          ‖k‖ ≤ C*(Q:ℝ)^A/t^M.homogeneousDimension := by
  obtain ⟨c,hc,C,hC,S,hS,K,hReg,hScale,hFin⟩ :=
    M.horizontalSingle ψ hψd hψ h0 hB hψS ρ L N hρd hρL hρ hρN hρM hR hρS
  obtain ⟨D,hD,H,hH,hMax⟩ := highMax_of_regular.{u,v} M hS hReg hScale hB hψ h0 hC hc
    (M.quotientBlocks_of_bound hc (zero_le_one.trans hC) hFin)
  obtain ⟨U,hU,A,hA,hLow⟩ := M.lowKernel_of_regular ψ hB hψ h0 ρ hS hReg D
  exact ⟨D,hD,c/2,by positivity,H,hH,U,hU,A,hA,hMax,hLow⟩

end NilpotentActions.GradedModel
end
