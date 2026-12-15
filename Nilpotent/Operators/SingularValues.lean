module

public import Nilpotent.Statements

/-!
# Singular values
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped ComplexConjugate
namespace NilpotentActions

def weightRoot {ι : Type*} (w : ι → ℝ) (i : ι) : ℂ := (Real.sqrt (w i) : ℂ)

theorem weightRoot_mul_self {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    weightRoot w i * weightRoot w i = (w i : ℂ) := by
  rw [weightRoot, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]

theorem weightRoot_ne_zero {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) :
    weightRoot w i ≠ 0 := by
  unfold weightRoot
  exact_mod_cast (Real.sqrt_pos.2 (hw i)).ne'

/-- Coordinates of a function in the orthonormal basis for strictly positive row weights. -/
def weightedCoordinates {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun f := WithLp.toLp 2 (fun i => weightRoot w i * f i)
  invFun x i := x i / weightRoot w i
  left_inv f := by
    funext i
    change weightRoot w i * f i / weightRoot w i = f i
    rw [mul_comm, mul_div_cancel_right₀ _ (weightRoot_ne_zero hw i)]
  right_inv x := by
    ext i
    change weightRoot w i * (x i / weightRoot w i) = x i
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (weightRoot_ne_zero hw i)]
  map_add' f g := by
    ext i
    exact mul_add _ _ _
  map_smul' a f := by
    ext i
    change weightRoot w i * (a*f i) = a*(weightRoot w i*f i)
    ring

theorem weightedCoordinates_inner {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (f g : ι → ℂ) : inner ℂ (weightedCoordinates w hw f) (weightedCoordinates w hw g) =
      ∑ i, (w i : ℂ) * (star (f i) * g i) := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  rw [RCLike.inner_apply']
  change star (weightRoot w i * f i) * (weightRoot w i * g i) = _
  simp only [star_mul, weightRoot, Complex.star_def, Complex.conj_ofReal]
  rw [show ((starRingEnd ℂ) (f i) * (Real.sqrt (w i) : ℂ)) * ((Real.sqrt (w i) : ℂ) * g i) =
      ((Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ)) * ((starRingEnd ℂ) (f i) * g i) by ring,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i).le]

def weightedKernelMatrix {R Z : Type*} (wr : R → ℝ) (wz : Z → ℝ) (K : Matrix R Z ℂ) : Matrix R Z ℂ :=
  fun r z => weightRoot wr r * K r z * weightRoot wz z

def weightedEntryMatrix {R Z : Type*} (wr : R → ℝ) (wz : Z → ℝ) (A : Matrix R Z ℂ) : Matrix R Z ℂ :=
  fun r z => (weightRoot wr r / weightRoot wz z) * A r z

def weightedKernelApply {R Z : Type*} [Fintype Z] (wz : Z → ℝ) (K : Matrix R Z ℂ) (f : Z → ℂ) : R → ℂ :=
  fun r => ∑ z, (wz z : ℂ) * K r z * f z

theorem weightedKernelMatrix_apply {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    {wr : R → ℝ} {wz : Z → ℝ} (hr : ∀ r, 0 < wr r) (hz : ∀ z, 0 < wz z)
    (K : Matrix R Z ℂ) (f : Z → ℂ) :
    (weightedKernelMatrix wr wz K).toEuclideanLin (weightedCoordinates wz hz f) =
      weightedCoordinates wr hr (weightedKernelApply wz K f) := by
  ext r
  change (∑ z, (weightRoot wr r * K r z * weightRoot wz z) * (weightRoot wz z * f z)) =
    weightRoot wr r * ∑ z, (wz z : ℂ) * K r z * f z
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [show (wz z : ℂ) = weightRoot wz z * weightRoot wz z from
    (weightRoot_mul_self (fun z => (hz z).le) z).symm]
  ring

theorem weightedEntryMatrix_eq {R Z : Type*} {wr : R → ℝ} {wz : Z → ℝ} (hz : ∀ z, 0 < wz z)
    (K : Matrix R Z ℂ) : weightedEntryMatrix wr wz (fun r z => (wz z : ℂ) * K r z) =
      weightedKernelMatrix wr wz K := by
  ext r z
  change weightRoot wr r / weightRoot wz z * ((wz z : ℂ) * K r z) = _
  unfold weightedKernelMatrix
  rw [← weightRoot_mul_self (fun z => (hz z).le)]
  have h := weightRoot_ne_zero hz z
  field_simp

theorem weightedKernelMatrix_mul {R Y Z : Type*} [Fintype Y] {wr : R → ℝ} {wy : Y → ℝ} {wz : Z → ℝ}
    (hy : ∀ y, 0 ≤ wy y) (K : Matrix R Y ℂ) (H : Matrix Y Z ℂ) :
    weightedKernelMatrix wr wy K * weightedKernelMatrix wy wz H =
      weightedKernelMatrix wr wz (fun r z => ∑ y : Y, (wy y : ℂ) * K r y * H y z) := by
  ext r z
  simp only [Matrix.mul_apply, weightedKernelMatrix, mul_sum, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [← weightRoot_mul_self hy]
  ring

theorem weightedKernelMatrix_conjTranspose {R Z : Type*} (wr : R → ℝ) (wz : Z → ℝ) (K : Matrix R Z ℂ) :
    (weightedKernelMatrix wr wz K)ᴴ = weightedKernelMatrix wz wr Kᴴ := by
  ext z r
  simp only [Matrix.conjTranspose_apply, weightedKernelMatrix, star_mul, weightRoot,
    Complex.star_def, Complex.conj_ofReal]
  ring

end NilpotentActions
end

noncomputable section
open Finset Matrix
namespace NilpotentActions

def matrixHSsq {R Z : Type*} [Fintype R] [Fintype Z] (A : Matrix R Z ℂ) : ℝ :=
  ∑ r, ∑ z, ‖A r z‖^2

theorem matrixHSsq_weighted {R Z : Type*} [Fintype R] [Fintype Z] {wr : R → ℝ} {wz : Z → ℝ}
    (hr : ∀ r, 0 ≤ wr r) (hz : ∀ z, 0 ≤ wz z) (K : Matrix R Z ℂ) :
    matrixHSsq (weightedKernelMatrix wr wz K) = ∑ r, ∑ z, wr r*wz z*‖K r z‖^2 := by
  unfold matrixHSsq weightedKernelMatrix
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro z _
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  simp only [weightRoot, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hr r), Real.sq_sqrt (hz z)]
  ring

theorem matrixHSsq_conjTranspose {R Z : Type*} [Fintype R] [Fintype Z] (A : Matrix R Z ℂ) :
    matrixHSsq Aᴴ = matrixHSsq A := by
  unfold matrixHSsq
  simp_rw [Matrix.conjTranspose_apply, norm_star]
  exact sum_comm

/-- Restriction by row and column selectors with the ambient weights. -/
def restrictMatrix {R Z : Type*} (P : R → Prop) (Q : Z → Prop) [DecidablePred P] [DecidablePred Q]
    (A : Matrix R Z ℂ) : Matrix R Z ℂ := fun r z => if P r ∧ Q z then A r z else 0

theorem matrixHSsq_restrict_le {R Z : Type*} [Fintype R] [Fintype Z]
    (P : R → Prop) (Q : Z → Prop) [DecidablePred P] [DecidablePred Q] (A : Matrix R Z ℂ) :
    matrixHSsq (restrictMatrix P Q A) ≤ matrixHSsq A := by
  unfold matrixHSsq
  refine sum_le_sum fun r _ => sum_le_sum fun z _ => ?_
  by_cases h : P r ∧ Q z
  · simp [restrictMatrix, h]
  · simp [restrictMatrix, h]

def coordinateProjection {R : Type*} [Fintype R] (P : R → Prop) [DecidablePred P] :
    EuclideanSpace ℂ R →ₗ[ℂ] EuclideanSpace ℂ R where
  toFun a := WithLp.toLp 2 (fun r => if P r then a r else 0)
  map_add' a b := by
    ext r
    change (if P r then a r+b r else 0) = (if P r then a r else 0)+(if P r then b r else 0)
    split <;> simp_all
  map_smul' c a := by
    ext r
    change (if P r then c*a r else 0) = c*(if P r then a r else 0)
    split <;> simp_all

theorem coordinateProjection_norm_le {R : Type*} [Fintype R]
    (P : R → Prop) [DecidablePred P] (a : EuclideanSpace ℂ R) :
    ‖coordinateProjection P a‖ ≤ ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro r _
  change ‖(if P r then a r else 0)‖^2 ≤ ‖a r‖^2
  split <;> simp

theorem restrictMatrix_toEuclideanLin {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (P : R → Prop) (Q : Z → Prop) [DecidablePred P] [DecidablePred Q] (A : Matrix R Z ℂ) :
    (restrictMatrix P Q A).toEuclideanLin =
      (coordinateProjection P).comp (A.toEuclideanLin.comp (coordinateProjection Q)) := by
  ext f r
  change (∑ z, (if P r ∧ Q z then A r z else 0)*f z) =
    if P r then ∑ z, A r z*(if Q z then f z else 0) else 0
  by_cases hp : P r
  · simp only [hp, true_and, ite_true]
    exact sum_congr rfl fun z _ => by by_cases hq : Q z <;> simp [hq]
  · simp [hp]

theorem restrictMatrix_rank_le {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (P : R → Prop) (Q : Z → Prop) [DecidablePred P] [DecidablePred Q] (A : Matrix R Z ℂ) :
    (restrictMatrix P Q A).toEuclideanLin.rank ≤ A.toEuclideanLin.rank := by
  rw [restrictMatrix_toEuclideanLin]
  exact (LinearMap.rank_comp_le_right _ _).trans (LinearMap.rank_comp_le_left _ _)

theorem restrictMatrix_opNorm_le {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (P : R → Prop) (Q : Z → Prop) [DecidablePred P] [DecidablePred Q] (A : Matrix R Z ℂ) :
    ‖(restrictMatrix P Q A).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖(restrictMatrix P Q A).toEuclideanLin f‖ ≤ _
  rw [restrictMatrix_toEuclideanLin]
  change ‖coordinateProjection P (A.toEuclideanLin (coordinateProjection Q f))‖ ≤ _
  exact (coordinateProjection_norm_le P _).trans
    ((A.toEuclideanLin.toContinuousLinearMap.le_opNorm (coordinateProjection Q f)).trans
      (mul_le_mul_of_nonneg_left (coordinateProjection_norm_le Q f) (norm_nonneg _)))

theorem weightedKernelMatrix_const {R Z : Type*} (r z : ℝ) (K : Matrix R Z ℂ) :
    weightedKernelMatrix (fun _ => r) (fun _ => z) K =
      ((Real.sqrt r * Real.sqrt z : ℝ) : ℂ) • K := by
  ext i j
  change (Real.sqrt r : ℂ)*K i j*(Real.sqrt z : ℂ) =
    ((Real.sqrt r * Real.sqrt z : ℝ) : ℂ)*K i j
  push_cast
  ring

/-- Changing both counting measures to uniform probability rescales the operator norm. -/
theorem weightedKernelMatrix_prob_opNorm {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (K : Matrix R Z ℂ) :
    ‖(weightedKernelMatrix (fun _ => (Fintype.card R : ℝ)⁻¹) (fun _ => (Fintype.card Z : ℝ)⁻¹)
      K).toEuclideanLin.toContinuousLinearMap‖ =
      ‖K.toEuclideanLin.toContinuousLinearMap‖ / Real.sqrt ((Fintype.card R : ℝ)*Fintype.card Z) := by
  rw [weightedKernelMatrix_const, map_smul]
  change ‖(((Real.sqrt ((Fintype.card R : ℝ)⁻¹) * Real.sqrt ((Fintype.card Z : ℝ)⁻¹) : ℝ) : ℂ) •
    K.toEuclideanLin.toContinuousLinearMap)‖ = _
  rw [norm_smul]
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [Real.sqrt_inv, Real.sqrt_inv, ← mul_inv, ← Real.sqrt_mul (by positivity)]
  rw [div_eq_inv_mul]

theorem matrixHSsq_eq_sum_column_norms {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (A : Matrix R Z ℂ) : matrixHSsq A = ∑ z, ‖A.toEuclideanLin (EuclideanSpace.single z 1)‖^2 := by
  unfold matrixHSsq
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_congr rfl
  intro r _
  congr 2
  simp [Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single]

theorem matrixHSsq_mul_le {R Y Z : Type*} [Fintype R] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (A : Matrix R Y ℂ) (B : Matrix Y Z ℂ) :
    matrixHSsq (A*B) ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖^2 * matrixHSsq B := by
  rw [matrixHSsq_eq_sum_column_norms, matrixHSsq_eq_sum_column_norms, mul_sum]
  apply sum_le_sum
  intro z _
  have hcomp (v : EuclideanSpace ℂ Z) : (A*B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp, ← mul_pow]
  have h := A.toEuclideanLin.toContinuousLinearMap.le_opNorm (B.toEuclideanLin (EuclideanSpace.single z 1))
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem matrixHSsq_mul_le_right {R Y Z : Type*} [Fintype R] [Fintype Y] [Fintype Z]
    [DecidableEq R] [DecidableEq Y] [DecidableEq Z] (A : Matrix R Y ℂ) (B : Matrix Y Z ℂ) :
    matrixHSsq (A*B) ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖^2 * matrixHSsq A := by
  have h := matrixHSsq_mul_le Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, matrixHSsq_conjTranspose, matrixHSsq_conjTranspose,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap,
    LinearIsometryEquiv.norm_map] at h
  exact h

end NilpotentActions
end

noncomputable section
open Finset
open scoped ComplexConjugate
namespace NilpotentActions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

abbrev SingularIndex (E : Type*) [AddCommGroup E] [Module ℂ E] := Fin (Module.finrank ℂ E)

def singularInputBasis (A : E →ₗ[ℂ] F) : OrthonormalBasis (SingularIndex E) ℂ E :=
  A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

set_option maxRecDepth 2048 in
theorem adjoint_apply_singularInput (A : E →ₗ[ℂ] F) (i : SingularIndex E) :
    A.adjoint (A (singularInputBasis A i)) = ((A.singularValues i)^2 : ℝ) • singularInputBasis A i := by
  rw [A.sq_singularValues_fin rfl i]
  exact A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i

theorem singularInput_images_inner (A : E →ₗ[ℂ] F) (i j : SingularIndex E) :
    inner ℂ (A (singularInputBasis A i)) (A (singularInputBasis A j)) =
      ((A.singularValues j : ℂ)^2) * (if i = j then 1 else 0) := by
  rw [← LinearMap.adjoint_inner_right, adjoint_apply_singularInput]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    orthonormal_iff_ite.mp (singularInputBasis A).orthonormal]
  change (↑((A.singularValues j)^2) : ℂ) * _ = _
  rw [Complex.ofReal_pow]

theorem norm_apply_singularInput (A : E →ₗ[ℂ] F) (i : SingularIndex E) :
    ‖A (singularInputBasis A i)‖ = A.singularValues i := by
  have hi := singularInput_images_inner A i i
  simp only [ite_true, mul_one, ← Complex.ofReal_pow] at hi
  have hre := congrArg Complex.re hi
  change RCLike.re (inner ℂ (A (singularInputBasis A i)) (A (singularInputBasis A i))) =
    A.singularValues i ^ 2 at hre
  rw [← norm_sq_eq_re_inner] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg i)).mp hre

abbrev PositiveSingularIndex (A : E →ₗ[ℂ] F) := {i : SingularIndex E // 0 < A.singularValues i}

def singularOutput (A : E →ₗ[ℂ] F) (i : PositiveSingularIndex A) : F :=
  (↑((A.singularValues i.val)⁻¹) : ℂ) • A (singularInputBasis A i.val)

theorem orthonormal_singularOutput (A : E →ₗ[ℂ] F) : Orthonormal ℂ (singularOutput A) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  unfold singularOutput
  rw [inner_smul_left, inner_smul_right, singularInput_images_inner]
  simp only [Subtype.ext_iff]
  by_cases h : i.val = j.val
  · have he : i = j := Subtype.ext h
    subst j
    have hn : (A.singularValues i.val : ℂ) ≠ 0 := by exact_mod_cast i.property.ne'
    simp only [ite_eq_left rfl]
    change (starRingEnd ℂ) (↑((A.singularValues i.val)⁻¹) : ℂ) *
      ((↑((A.singularValues i.val)⁻¹) : ℂ) * (((A.singularValues i.val : ℂ)^2) * 1)) = 1
    rw [Complex.conj_ofReal, Complex.ofReal_inv, mul_one]
    field_simp
  · simp [h]

theorem singularOutput_scaled (A : E →ₗ[ℂ] F) (i : PositiveSingularIndex A) :
    (A.singularValues i.val : ℂ) • singularOutput A i = A (singularInputBasis A i.val) := by
  have hn : (A.singularValues i.val : ℂ) ≠ 0 := by exact_mod_cast i.property.ne'
  rw [singularOutput, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hn, one_smul]

theorem singularInput_image_eq_zero (A : E →ₗ[ℂ] F) (i : SingularIndex E)
    (h : A.singularValues i = 0) : A (singularInputBasis A i) = 0 :=
  norm_eq_zero.mp ((norm_apply_singularInput A i).trans h)

theorem singular_expansion (A : E →ₗ[ℂ] F) (x : E) :
    A x = ∑ i : PositiveSingularIndex A,
      (inner ℂ (singularInputBasis A i.val) x * (A.singularValues i.val : ℂ)) • singularOutput A i := by
  classical
  nth_rw 1 [← (singularInputBasis A).sum_repr' x, map_sum]
  simp only [map_smul]
  let T : Finset (SingularIndex E) := univ.filter (fun i : SingularIndex E => 0 < A.singularValues i.val)
  rw [← sum_subset (s₁ := T) (s₂ := univ) (filter_subset _ _)]
  · unfold T
    rw [← sum_subtype_eq_sum_filter, subtype_univ]
    apply sum_congr rfl
    intro i _
    rw [mul_smul, singularOutput_scaled]
  · intro i _ hi
    have hle : A.singularValues i ≤ 0 := le_of_not_gt (fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩))
    have hz := le_antisymm hle (A.singularValues_nonneg i)
    rw [singularInput_image_eq_zero A i hz, smul_zero]

theorem card_positiveSingularIndex (A : E →ₗ[ℂ] F) :
    Fintype.card (PositiveSingularIndex A) = Module.finrank ℂ A.range := by
  classical
  let e : PositiveSingularIndex A ≃ Fin (Module.finrank ℂ A.range) :=
    ⟨fun i => ⟨i.val.val, A.singularValues_pos_iff_lt_finrank_range.mp i.property⟩,
      fun i => ⟨⟨i.val, i.isLt.trans_le (LinearMap.finrank_range_le A)⟩,
        A.singularValues_pos_iff_lt_finrank_range.mpr i.isLt⟩,
      fun i => Subtype.ext (Fin.ext rfl), fun i => Fin.ext rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [FiniteDimensional ℂ F] in
theorem norm_sq_orthonormal_sum {ι : Type*} [Fintype ι]
    {u : ι → F} (hu : Orthonormal ℂ u) (c : ι → ℂ) :
    ‖∑ i, c i • u i‖^2 = ∑ i, ‖c i‖^2 := by
  have hre : ‖∑ i, c i • u i‖^2 = RCLike.re (inner ℂ (∑ i, c i • u i) (∑ i, c i • u i)) :=
    @InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ _
  rw [hre, hu.inner_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj]
  change (Complex.normSq (c i) : ℝ) = _
  exact Complex.normSq_eq_norm_sq _

theorem norm_eq_first_singularValue (A : E →ₗ[ℂ] F) :
    ‖A.toContinuousLinearMap‖ = A.singularValues 0 := by
  classical
  apply le_antisymm
  · apply A.toContinuousLinearMap.opNorm_le_bound (A.singularValues_nonneg 0)
    intro x
    change ‖A x‖ ≤ _
    have hBessel := (singularInputBasis A).orthonormal.sum_inner_products_le (s := (univ : Finset (SingularIndex E))) x
    have h := calc
      ‖A x‖^2 = ∑ i : PositiveSingularIndex A,
          ‖inner ℂ (singularInputBasis A i.val) x * (A.singularValues i.val : ℂ)‖^2 := by
        rw [singular_expansion A x, norm_sq_orthonormal_sum (orthonormal_singularOutput A)]
      _ ≤ ∑ i : PositiveSingularIndex A, (A.singularValues 0)^2 * ‖inner ℂ (singularInputBasis A i.val) x‖^2 := by
        apply sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.singularValues_nonneg _), mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (A.singularValues_nonneg _) (A.singularValues_antitone (Nat.zero_le i.val.val)) 2)
          (sq_nonneg _)
      _ ≤ (A.singularValues 0)^2 * ‖x‖^2 := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ = ∑ i ∈ univ.filter (fun i : SingularIndex E => 0 < A.singularValues i),
                ‖inner ℂ (singularInputBasis A i) x‖^2 := by
              rw [← sum_subtype_eq_sum_filter, subtype_univ]
          _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _).trans hBessel
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (A.singularValues_nonneg _) (norm_nonneg _))).mp
      (by simpa only [mul_pow] using h)
  · by_cases h : 0 < Module.finrank ℂ E
    · let i : SingularIndex E := ⟨0,h⟩
      rw [← norm_apply_singularInput A i]
      exact A.toContinuousLinearMap.unit_le_opNorm _ ((singularInputBasis A).orthonormal.norm_eq_one i).le
    · rw [A.singularValues_of_finrank_le (Nat.eq_zero_of_not_pos h).le]
      exact norm_nonneg _

end NilpotentActions
end

noncomputable section
open Finset InnerProductSpace
namespace NilpotentActions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def nuclearNorm (A : E →ₗ[ℂ] F) : ℝ := ∑ i : PositiveSingularIndex A, A.singularValues i.val

def singularPartialIsometry (A : E →ₗ[ℂ] F) : E →L[ℂ] F :=
  ∑ i : PositiveSingularIndex A, rankOne ℂ (singularOutput A i) (singularInputBasis A i.val)

theorem singularPartialIsometry_apply (A : E →ₗ[ℂ] F) (x : E) : singularPartialIsometry A x =
    ∑ i : PositiveSingularIndex A, inner ℂ (singularInputBasis A i.val) x • singularOutput A i := by
  simp [singularPartialIsometry]

theorem norm_singularPartialIsometry_le_one (A : E →ₗ[ℂ] F) : ‖singularPartialIsometry A‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), singularPartialIsometry_apply,
    norm_sq_orthonormal_sum (orthonormal_singularOutput A)]
  have hb := (singularInputBasis A).orthonormal.sum_inner_products_le
    (s := (univ : Finset (SingularIndex E))) x
  calc
    _ = ∑ i ∈ univ.filter (fun i : SingularIndex E => 0 < A.singularValues i.val),
        ‖inner ℂ (singularInputBasis A i) x‖^2 := by rw [← sum_subtype_eq_sum_filter, subtype_univ]
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sq_nonneg _).trans hb

theorem singularPartialIsometry_apply_basis (A : E →ₗ[ℂ] F) (i : PositiveSingularIndex A) :
    singularPartialIsometry A (singularInputBasis A i.val) = singularOutput A i := by
  classical
  rw [singularPartialIsometry_apply, sum_eq_single i]
  · simp [orthonormal_iff_ite.mp (singularInputBasis A).orthonormal i.val i.val]
  · intro j _ hji
    have h : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    rw [(singularInputBasis A).orthonormal.inner_eq_zero h, zero_smul]
  · simp

theorem trace_adjoint_comp_singular (A B : E →ₗ[ℂ] F) :
    LinearMap.trace ℂ E (B.adjoint ∘ₗ A) = ∑ i : PositiveSingularIndex A,
      (A.singularValues i.val : ℂ) * inner ℂ (B (singularInputBasis A i.val)) (singularOutput A i) := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (singularInputBasis A)]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  let s : Finset (SingularIndex E) := univ.filter fun i => 0 < A.singularValues i.val
  rw [← sum_subset (s₁ := s) (s₂ := univ) (filter_subset _ _)]
  · unfold s
    rw [← sum_subtype_eq_sum_filter, subtype_univ]
    exact sum_congr rfl fun i _ => by rw [← singularOutput_scaled A i, inner_smul_right]
  · intro i _ hi
    have h : ¬ 0 < A.singularValues i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [singularInput_image_eq_zero A i (le_antisymm (le_of_not_gt h) (A.singularValues_nonneg _)), inner_zero_right]

theorem norm_trace_adjoint_comp_le (A B : E →ₗ[ℂ] F) :
    ‖LinearMap.trace ℂ E (B.adjoint ∘ₗ A)‖ ≤ ‖B.toContinuousLinearMap‖ * nuclearNorm A := by
  rw [trace_adjoint_comp_singular, nuclearNorm, mul_sum]
  apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.singularValues_nonneg _), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (A.singularValues_nonneg _)
  exact (norm_inner_le_norm _ _).trans (by
    rw [(orthonormal_singularOutput A).norm_eq_one, mul_one]
    exact B.toContinuousLinearMap.unit_le_opNorm _ ((singularInputBasis A).orthonormal.norm_eq_one _).le)

theorem trace_singularPartialIsometry (A : E →ₗ[ℂ] F) :
    LinearMap.trace ℂ E ((singularPartialIsometry A).toLinearMap.adjoint ∘ₗ A) = (nuclearNorm A : ℂ) := by
  rw [trace_adjoint_comp_singular, nuclearNorm, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  change _ * inner ℂ (singularPartialIsometry A (singularInputBasis A i.val)) (singularOutput A i) = _
  rw [singularPartialIsometry_apply_basis, orthonormal_iff_ite.mp (orthonormal_singularOutput A) i i]
  simp

/-- The trace pairing is maximized over contractions by the singular partial isometry. -/
theorem trace_duality (A : E →ₗ[ℂ] F) : IsGreatest
    {r : ℝ | ∃ B : E →ₗ[ℂ] F, ‖B.toContinuousLinearMap‖ ≤ 1 ∧
      r = ‖LinearMap.trace ℂ E (B.adjoint ∘ₗ A)‖} (nuclearNorm A) := by
  have hn : 0 ≤ nuclearNorm A := sum_nonneg fun _ _ => A.singularValues_nonneg _
  refine ⟨⟨(singularPartialIsometry A).toLinearMap, norm_singularPartialIsometry_le_one A, ?_⟩, ?_⟩
  · rw [trace_singularPartialIsometry, Complex.norm_real, Real.norm_of_nonneg hn]
  · rintro r ⟨B,hB,rfl⟩
    exact (norm_trace_adjoint_comp_le A B).trans ((mul_le_mul_of_nonneg_right hB hn).trans_eq (one_mul _))

theorem nuclearNorm_le_rank_mul_norm (A : E →ₗ[ℂ] F) :
    nuclearNorm A ≤ (Module.finrank ℂ A.range : ℝ)*‖A.toContinuousLinearMap‖ := by
  unfold nuclearNorm
  calc
    _ ≤ ∑ _i : PositiveSingularIndex A, A.singularValues 0 :=
      sum_le_sum fun i _ => A.singularValues_antitone (Nat.zero_le i.val.val)
    _ = _ := by simp [card_positiveSingularIndex, norm_eq_first_singularValue, nsmul_eq_mul]

theorem nuclearNorm_nonneg (A : E →ₗ[ℂ] F) : 0 ≤ nuclearNorm A :=
  sum_nonneg fun _ _ => A.singularValues_nonneg _

theorem nuclearNorm_eq_norm_trace (A : E →ₗ[ℂ] F) :
    nuclearNorm A = ‖LinearMap.trace ℂ E ((singularPartialIsometry A).toLinearMap.adjoint ∘ₗ A)‖ := by
  rw [trace_singularPartialIsometry, Complex.norm_real, Real.norm_of_nonneg (nuclearNorm_nonneg A)]

theorem nuclearNorm_add_le (A B : E →ₗ[ℂ] F) : nuclearNorm (A+B) ≤ nuclearNorm A+nuclearNorm B := by
  let C := (singularPartialIsometry (A+B)).toLinearMap
  have hC : ‖C.toContinuousLinearMap‖ ≤ 1 := norm_singularPartialIsometry_le_one (A+B)
  have htrace : nuclearNorm (A+B) = ‖LinearMap.trace ℂ E (C.adjoint ∘ₗ (A+B))‖ := nuclearNorm_eq_norm_trace _
  rw [htrace, LinearMap.comp_add, map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_trace_adjoint_comp_le A C).trans ((mul_le_mul_of_nonneg_right hC (nuclearNorm_nonneg A)).trans_eq (one_mul _))
  · exact (norm_trace_adjoint_comp_le B C).trans ((mul_le_mul_of_nonneg_right hC (nuclearNorm_nonneg B)).trans_eq (one_mul _))

section Products

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

theorem nuclearNorm_comp_le (A : E →ₗ[ℂ] F) (B : F →ₗ[ℂ] K) (C : H →ₗ[ℂ] E) :
    nuclearNorm (B ∘ₗ A ∘ₗ C) ≤ ‖B.toContinuousLinearMap‖ * nuclearNorm A * ‖C.toContinuousLinearMap‖ := by
  let P : H →ₗ[ℂ] K := (singularPartialIsometry (B ∘ₗ A ∘ₗ C)).toLinearMap
  let Q : E →ₗ[ℂ] F := B.adjoint ∘ₗ P ∘ₗ C.adjoint
  have hP : ‖P.toContinuousLinearMap‖ ≤ 1 := norm_singularPartialIsometry_le_one _
  have hQ : ‖Q.toContinuousLinearMap‖ ≤ ‖B.toContinuousLinearMap‖ * ‖C.toContinuousLinearMap‖ := by
    change ‖B.adjoint.toContinuousLinearMap.comp
      (P.toContinuousLinearMap.comp C.adjoint.toContinuousLinearMap)‖ ≤ _
    calc
      _ ≤ ‖B.adjoint.toContinuousLinearMap‖ *
          (‖P.toContinuousLinearMap‖ * ‖C.adjoint.toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        rw [LinearMap.adjoint_toContinuousLinearMap, LinearMap.adjoint_toContinuousLinearMap,
          LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _)) (norm_nonneg _)
  have ht : LinearMap.trace ℂ H (P.adjoint ∘ₗ (B ∘ₗ A ∘ₗ C)) =
      LinearMap.trace ℂ E (Q.adjoint ∘ₗ A) := by
    unfold Q
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    rw [show P.adjoint ∘ₗ (B ∘ₗ A ∘ₗ C) = (P.adjoint ∘ₗ B ∘ₗ A) ∘ₗ C by simp [LinearMap.comp_assoc],
      LinearMap.trace_comp_comm']
    simp [LinearMap.comp_assoc]
  calc
    _ = ‖LinearMap.trace ℂ H (P.adjoint ∘ₗ (B ∘ₗ A ∘ₗ C))‖ := nuclearNorm_eq_norm_trace _
    _ = ‖LinearMap.trace ℂ E (Q.adjoint ∘ₗ A)‖ := by rw [ht]
    _ ≤ ‖Q.toContinuousLinearMap‖ * nuclearNorm A := norm_trace_adjoint_comp_le A Q
    _ ≤ _ := (mul_le_mul_of_nonneg_right hQ (nuclearNorm_nonneg A)).trans_eq (by ring)

theorem nuclearNorm_comp_adjoint_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (A : E →ₗ[ℂ] F) (C : E →ₗ[ℂ] H) :
    nuclearNorm (A ∘ₗ C.adjoint) ≤ Real.sqrt (∑ i, ‖A (b i)‖^2)*Real.sqrt (∑ i, ‖C (b i)‖^2) := by
  let P : H →ₗ[ℂ] F := (singularPartialIsometry (A ∘ₗ C.adjoint)).toLinearMap
  have hP : ‖P.toContinuousLinearMap‖ ≤ 1 := norm_singularPartialIsometry_le_one _
  have ht : LinearMap.trace ℂ H (P.adjoint ∘ₗ (A ∘ₗ C.adjoint)) =
      ∑ i, inner ℂ (P (C (b i))) (A (b i)) := by
    rw [show P.adjoint ∘ₗ (A ∘ₗ C.adjoint) = (P.adjoint ∘ₗ A) ∘ₗ C.adjoint by simp [LinearMap.comp_assoc],
      LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b]
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  calc
    _ = ‖LinearMap.trace ℂ H (P.adjoint ∘ₗ (A ∘ₗ C.adjoint))‖ := nuclearNorm_eq_norm_trace _
    _ ≤ ∑ i, ‖A (b i)‖*‖C (b i)‖ := by
      rw [ht]
      apply (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      apply (norm_inner_le_norm _ _).trans
      rw [mul_comm (‖A (b i)‖)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (P.toContinuousLinearMap.le_opNorm (C (b i))).trans
        ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem re_trace_positive_comp_gram_le (P : F →ₗ[ℂ] F) (hP : P.IsPositive) (A : E →ₗ[ℂ] F) :
    RCLike.re (LinearMap.trace ℂ F (P ∘ₗ A ∘ₗ A.adjoint)) ≤
      RCLike.re (LinearMap.trace ℂ F P) * ‖A.toContinuousLinearMap‖^2 := by
  let b := hP.isSymmetric.eigenvectorBasis rfl
  let l := hP.isSymmetric.eigenvalues rfl
  have hb (i : SingularIndex F) : P (b i) = (l i) • b i := hP.isSymmetric.apply_eigenvectorBasis rfl i
  have hinner (i : SingularIndex F) : inner ℂ (b i) (b i) = 1 := by
    simpa using (orthonormal_iff_ite.mp b.orthonormal i i)
  have hpos (i : SingularIndex F) : 0 ≤ l i := by
    have h := hP.re_inner_nonneg_right (b i)
    rw [hb, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, hinner, mul_one] at h
    exact h
  rw [hP.isSymmetric.re_trace_eq_sum_eigenvalues rfl, LinearMap.trace_eq_sum_inner _ b, map_sum, sum_mul]
  apply sum_le_sum
  intro i _
  change RCLike.re (inner ℂ (b i) (P (A (A.adjoint (b i))))) ≤ l i*‖A.toContinuousLinearMap‖^2
  rw [← hP.isSymmetric, hb, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, ← LinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  change RCLike.re ((starRingEnd ℂ) (↑(l i) : ℂ) * (↑‖A.adjoint (b i)‖ : ℂ)^2) ≤ _
  rw [← Complex.ofReal_pow]
  have hnorm : ‖A.adjoint (b i)‖ ≤ ‖A.toContinuousLinearMap‖ := by
    calc
      _ ≤ ‖A.adjoint.toContinuousLinearMap‖ := A.adjoint.toContinuousLinearMap.unit_le_opNorm _ (b.orthonormal.norm_eq_one i).le
      _ = _ := by rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]
  have he : RCLike.re ((starRingEnd ℂ) (↑(l i) : ℂ) * (↑(‖A.adjoint (b i)‖^2) : ℂ)) =
      l i*‖A.adjoint (b i)‖^2 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    rfl
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (hpos i)

end Products

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def singularPower (p : ℝ) (A : E →ₗ[ℂ] F) : ℝ :=
  (∑ i : PositiveSingularIndex A, A.singularValues i.val ^ p) ^ p⁻¹

theorem trace_adjoint_mul_pow (A : E →ₗ[ℂ] F) (m : ℕ) :
    LinearMap.trace ℂ E ((A.adjoint ∘ₗ A)^m) =
      ∑ i : SingularIndex E, (((A.singularValues i)^(2*m) : ℝ) : ℂ) := by
  have h (i : SingularIndex E) : ∀ m : ℕ,
      ((A.adjoint ∘ₗ A)^m) (singularInputBasis A i) =
        ((A.singularValues i)^(2*m) : ℝ) • singularInputBasis A i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,ih,LinearMap.map_smul_of_tower,Nat.mul_succ,pow_add]
      change _ • A.adjoint (A (singularInputBasis A i)) = _
      rw [adjoint_apply_singularInput,smul_smul]
  rw [LinearMap.trace_eq_sum_inner _ (singularInputBasis A)]
  apply sum_congr rfl
  intro i _
  rw [h,RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,
    orthonormal_iff_ite.mp (singularInputBasis A).orthonormal]
  simp

theorem trace_mul_adjoint_pow (A : E →ₗ[ℂ] F) {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.trace ℂ F ((A ∘ₗ A.adjoint)^m) =
      LinearMap.trace ℂ E ((A.adjoint ∘ₗ A)^m) := by
  have h (n : ℕ) : ((A ∘ₗ A.adjoint)^n) ∘ₗ A = A ∘ₗ ((A.adjoint ∘ₗ A)^n) := by
    induction n with
    | zero => ext x; rfl
    | succ n ih =>
      simp only [pow_succ',Module.End.mul_eq_comp]
      rw [LinearMap.comp_assoc A ((A ∘ₗ A.adjoint)^n) (A ∘ₗ A.adjoint),ih]
      simp only [LinearMap.comp_assoc]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [show ((A ∘ₗ A.adjoint)^(k+1)) = (((A ∘ₗ A.adjoint)^k) ∘ₗ A) ∘ₗ A.adjoint by
    rw [pow_succ,Module.End.mul_eq_comp,LinearMap.comp_assoc],h,LinearMap.trace_comp_comm']
  rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_assoc]

theorem trace_adjoint_mul_even (A : E →ₗ[ℂ] F) {m : ℕ} (hm : 1 ≤ m) :
    LinearMap.trace ℂ E ((A.adjoint ∘ₗ A)^m) = (((singularPower (2*m) A)^(2*m) : ℝ) : ℂ) := by
  classical
  have he : 0 < 2*m := by omega
  have h₀ : (2*(m : ℝ)) ≠ 0 := by positivity
  let f (i : SingularIndex E) : ℝ := A.singularValues i ^ (2*m)
  have hSum : (∑ i : SingularIndex E, f i) = ∑ i : PositiveSingularIndex A, f i.val := by
    let T := univ.filter fun i : SingularIndex E => 0 < A.singularValues i
    calc
      _ = ∑ i ∈ T, f i := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        have hz : A.singularValues i = 0 := le_antisymm
          (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (A.singularValues_nonneg i)
        simp [f,hz,zero_pow he.ne']
      _ = _ := by unfold T; rw [← sum_subtype_eq_sum_filter,subtype_univ]
  rw [trace_adjoint_mul_pow]
  change (∑ i : SingularIndex E, (f i : ℂ)) = _
  rw [← Complex.ofReal_sum,hSum]
  congr 1
  unfold singularPower f
  simp_rw [show (2 : ℝ)*m = ((2*m : ℕ) : ℝ) by norm_cast,Real.rpow_natCast]
  rw [← Real.rpow_natCast,← Real.rpow_mul (sum_nonneg fun i _ => pow_nonneg (A.singularValues_nonneg _) _),
    inv_mul_cancel₀ (by exact_mod_cast he.ne'),Real.rpow_one]

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem sum_rpow_le_max_rpow_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a X : ℝ} (ha : 2 ≤ a) (hX : 0 ≤ X) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ X) :
    ∑ i ∈ s, x i ^ a ≤ X^(a-2) * ∑ i ∈ s, (x i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ = x i ^ (a-2)*(x i)^2 := by
      rw [← Real.rpow_two (x i),← Real.rpow_add' (hx i hi).1 (by linarith : a-2+2 ≠ 0)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hx i hi).1 (hx i hi).2 (sub_nonneg.mpr ha)) (sq_nonneg _)

theorem scalar_schatten_interpolation {ι : Type*} (s : Finset ι) (σ x y : ι → ℝ)
    {p X Y U V : ℝ} (hp : 1 < p) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hσ : ∀ i ∈ s, 0 ≤ σ i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ X) (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ Y)
    (hU₂ : (∑ i ∈ s, (x i)^2) ≤ U^2) (hV₂ : (∑ i ∈ s, (y i)^2) ≤ V^2) :
    (∑ i ∈ s, σ i*(x i*y i)) ≤ (∑ i ∈ s, σ i^p)^p⁻¹*(X*Y)^p⁻¹*(U*V)^(1-p⁻¹) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hExp : q⁻¹ = 1-p⁻¹ := by linarith [(Real.holderConjugate_iff.mp hpq).2]
  have hExp' : (2*q-2)*(2*q)⁻¹ = p⁻¹ := by
    rw [show p⁻¹ = 1-q⁻¹ by linarith]
    field_simp [hq₀.ne']
    <;> ring
  have hScale (a : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
      (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ A) (hB₂ : (∑ i ∈ s, (a i)^2) ≤ B^2) :
      (∑ i ∈ s, a i^(2*q))^(2*q)⁻¹ ≤ A^p⁻¹*B^(1-p⁻¹) := by
    have h := (sum_rpow_le_max_rpow_mul_sum_sq s a (by linarith : 2 ≤ 2*q) hA ha).trans
      (mul_le_mul_of_nonneg_left hB₂ (by positivity))
    refine (Real.rpow_le_rpow (sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi).1 _) h
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),← Real.rpow_mul hA,hExp',← Real.rpow_two B,
      ← Real.rpow_mul hB,show 2*(2*q)⁻¹ = q⁻¹ by field_simp,hExp]
  have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (f := σ) (g := fun i => x i*y i) hpq hσ
    (fun i hi => mul_nonneg (hx i hi).1 (hy i hi).1)
  have hTriple : (2*q).HolderTriple (2*q) q := ⟨by field_simp; ring,by positivity,by positivity⟩
  have hCS := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg s hTriple
    (fun i hi => (hx i hi).1) (fun i hi => (hy i hi).1)
  have hXS : 0 ≤ ∑ i ∈ s, x i^(2*q) := sum_nonneg fun i hi => Real.rpow_nonneg (hx i hi).1 _
  have hYS : 0 ≤ ∑ i ∈ s, y i^(2*q) := sum_nonneg fun i hi => Real.rpow_nonneg (hy i hi).1 _
  rw [one_div,one_div] at hHolder
  refine hHolder.trans ?_
  have hNonneg : 0 ≤ ∑ i ∈ s, σ i^p := sum_nonneg fun i hi => Real.rpow_nonneg (hσ i hi) _
  have hXY := Real.rpow_le_rpow (sum_nonneg fun i hi => Real.rpow_nonneg (mul_nonneg (hx i hi).1 (hy i hi).1) _)
    hCS (by positivity : 0 ≤ q⁻¹)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity),show q/(2*q)*q⁻¹ = (2*q)⁻¹ by field_simp] at hXY
  calc
    _ ≤ (∑ i ∈ s, σ i^p)^p⁻¹ * ((∑ i ∈ s, x i^(2*q))^(2*q)⁻¹*(∑ i ∈ s, y i^(2*q))^(2*q)⁻¹) :=
      mul_le_mul_of_nonneg_left hXY (Real.rpow_nonneg hNonneg _)
    _ ≤ (∑ i ∈ s, σ i^p)^p⁻¹ * ((X^p⁻¹*U^(1-p⁻¹))*(Y^p⁻¹*V^(1-p⁻¹))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNonneg _)
      exact mul_le_mul (hScale x hX hU hx hU₂) (hScale y hY hV hy hV₂) (by positivity) (by positivity)
    _ = _ := by rw [Real.mul_rpow hX hY,Real.mul_rpow hU hV]; ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def hilbertSchmidtNorm (A : E →ₗ[ℂ] F) : ℝ :=
  Real.sqrt (∑ i, ‖A ((stdOrthonormalBasis ℂ E) i)‖^2)

theorem sum_sq_norm_adjoint_orthonormal_le {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℂ] F) {v : ι → F} (hv : Orthonormal ℂ v) :
    ∑ i, ‖A.adjoint (v i)‖^2 ≤ hilbertSchmidtNorm A ^ 2 := by
  unfold hilbertSchmidtNorm
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  let b := stdOrthonormalBasis ℂ E
  simp_rw [← b.sum_sq_norm_inner_right (A.adjoint (v _)),LinearMap.adjoint_inner_right]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  simpa only [norm_inner_symm] using hv.sum_inner_products_le (s := (univ : Finset ι)) (A (b j))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem norm_adjoint_le_opNorm (A : E →ₗ[ℂ] F) (u : F) :
    ‖A.adjoint u‖ ≤ ‖A.toContinuousLinearMap‖*‖u‖ := by
  have h := A.adjoint.toContinuousLinearMap.le_opNorm u
  rw [LinearMap.adjoint_toContinuousLinearMap,ContinuousLinearMap.adjoint.norm_map] at h
  exact h

theorem schatten_trace_interpolation {p : ℝ} (hp : 1 < p)
    (P : H →ₗ[ℂ] F) (T : E →ₗ[ℂ] F) (S : H →ₗ[ℂ] E) (D : H →ₗ[ℂ] H)
    (hD : ‖D.toContinuousLinearMap‖ ≤ 1) :
    ‖LinearMap.trace ℂ H (P.adjoint ∘ₗ T ∘ₗ S ∘ₗ D)‖ ≤
      singularPower p T * (‖P.toContinuousLinearMap‖*‖S.toContinuousLinearMap‖)^p⁻¹ *
        (hilbertSchmidtNorm P*hilbertSchmidtNorm S)^(1-p⁻¹) := by
  let Q := P ∘ₗ D.adjoint ∘ₗ S.adjoint
  have hTrace : LinearMap.trace ℂ H (P.adjoint ∘ₗ T ∘ₗ S ∘ₗ D) =
      LinearMap.trace ℂ E (Q.adjoint ∘ₗ T) := by
    have h := LinearMap.trace_comp_comm' (S ∘ₗ D) (P.adjoint ∘ₗ T)
    simpa only [Q,LinearMap.adjoint_comp,LinearMap.adjoint_adjoint,LinearMap.comp_assoc] using h
  let u (i : PositiveSingularIndex T) := singularInputBasis T i.val
  let v := singularOutput T
  let x (i : PositiveSingularIndex T) := ‖P.adjoint (v i)‖
  let y (i : PositiveSingularIndex T) := ‖S.adjoint (u i)‖
  have hu : Orthonormal ℂ u := (singularInputBasis T).orthonormal.comp Subtype.val Subtype.val_injective
  have hv : Orthonormal ℂ v := orthonormal_singularOutput T
  rw [hTrace,trace_adjoint_comp_singular]
  calc
    _ ≤ ∑ i : PositiveSingularIndex T, T.singularValues i.val*(x i*y i) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (T.singularValues_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (T.singularValues_nonneg _)
      change ‖inner ℂ (P (D.adjoint (S.adjoint (u i)))) (v i)‖ ≤ _
      rw [← LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_left]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm (x i)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (D.toContinuousLinearMap.le_opNorm _).trans ?_
      exact (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ _ := by
      unfold singularPower
      apply scalar_schatten_interpolation univ (fun i : PositiveSingularIndex T => T.singularValues i.val)
        x y hp (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · exact fun i _ => T.singularValues_nonneg _
      · intro i _
        exact ⟨norm_nonneg _,(norm_adjoint_le_opNorm P _).trans_eq (by rw [hv.norm_eq_one,mul_one])⟩
      · intro i _
        exact ⟨norm_nonneg _,(norm_adjoint_le_opNorm S _).trans_eq (by rw [hu.norm_eq_one,mul_one])⟩
      · exact sum_sq_norm_adjoint_orthonormal_le P hv
      · exact sum_sq_norm_adjoint_orthonormal_le S hu

end NilpotentActions
end
