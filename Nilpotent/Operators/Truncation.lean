module

public import Nilpotent.Geometry.ProductTiles
public import Nilpotent.Operators.Incidence

/-!
# Truncation
-/

@[expose] public section

noncomputable section
open Finset InnerProductSpace Module
open scoped Classical
namespace NilpotentActions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The partial singular expansion on a specified set of positive singular values. -/
def singularPart (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A)) : E →L[ℂ] F :=
  ∑ i ∈ s, (A.singularValues i.val : ℂ) • rankOne ℂ (singularOutput A i) (singularInputBasis A i.val)

theorem singularPart_apply (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A)) (x : E) :
    singularPart A s x = ∑ i ∈ s,
      (inner ℂ (singularInputBasis A i.val) x * (A.singularValues i.val : ℂ)) • singularOutput A i := by
  simp only [singularPart,_root_.sum_apply,smul_apply,rankOne_apply,smul_smul,mul_comm]

theorem singularPart_univ (A : E →ₗ[ℂ] F) :
    singularPart A univ = A.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  rw [singularPart_apply]
  exact (singular_expansion A x).symm

theorem singularPart_compl (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A)) :
    A.toContinuousLinearMap - singularPart A s = singularPart A sᶜ := by
  rw [← singularPart_univ,sub_eq_iff_eq_add]
  unfold singularPart
  rw [add_comm,sum_add_sum_compl]

theorem singularPart_input (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A))
    (i : PositiveSingularIndex A) (hi : i ∈ s) :
    singularPart A s (singularInputBasis A i.val) = (A.singularValues i.val : ℂ) • singularOutput A i := by
  rw [singularPart_apply,sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hj
    have h : j.val ≠ i.val := fun h => hj (Subtype.ext h)
    rw [(singularInputBasis A).orthonormal.inner_eq_zero h,zero_mul,zero_smul]

theorem singularPart_rank (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A)) :
    finrank ℂ (singularPart A s).toLinearMap.range = s.card := by
  let v : s → F := fun i => singularOutput A i.val
  have hv : Orthonormal ℂ v := (orthonormal_singularOutput A).comp _ Subtype.val_injective
  have h : (singularPart A s).toLinearMap.range = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change singularPart A s x ∈ _
      rw [singularPart_apply]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (f := v) (⟨i,hi⟩ : s)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine ⟨((A.singularValues i.val.val : ℂ)⁻¹) • singularInputBasis A i.val.val,?_⟩
      change singularPart A s _ = singularOutput A i.val
      rw [map_smul,singularPart_input A s i.val i.property,inv_smul_smul₀]
      exact_mod_cast i.val.property.ne'
  rw [h,finrank_span_eq_card hv.linearIndependent,Fintype.card_coe]

theorem singularPart_norm (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A)) {c : ℝ}
    (hc : 0 ≤ c) (hs : ∀ i ∈ s, A.singularValues i.val ≤ c) : ‖singularPart A s‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  let u : s → E := fun i => singularInputBasis A i.val.val
  let v : s → F := fun i => singularOutput A i.val
  have hu : Orthonormal ℂ u := (singularInputBasis A).orthonormal.comp
    (fun i : s => i.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  have hv : Orthonormal ℂ v := (orthonormal_singularOutput A).comp _ Subtype.val_injective
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),singularPart_apply,
    sum_subtype s (fun _ => Iff.rfl),mul_pow]
  rw [norm_sq_orthonormal_sum hv (fun i => inner ℂ (u i) x * (A.singularValues i.val.val : ℂ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu.sum_inner_products_le (s := univ) x) (sq_nonneg c))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (A.singularValues_nonneg _),mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (A.singularValues_nonneg _) (hs _ i.property) _) (sq_nonneg _)

theorem singularPart_adjoint_sq (A : E →ₗ[ℂ] F) (s : Finset (PositiveSingularIndex A)) (y : F) :
    ‖(singularPart A s).adjoint y‖^2 =
      ∑ i ∈ s, A.singularValues i.val ^ 2 * ‖inner ℂ (singularOutput A i) y‖^2 := by
  let u : s → E := fun i => singularInputBasis A i.val.val
  have hu : Orthonormal ℂ u := (singularInputBasis A).orthonormal.comp
    (fun i : s => i.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  let b (i : s) := (A.singularValues i.val.val : ℂ)*inner ℂ (singularOutput A i.val) y
  have h : (singularPart A s).adjoint y = ∑ i, b i • u i := by
    simp only [singularPart,map_sum,map_smulₛₗ,Complex.conj_ofReal,adjoint_rankOne,
      _root_.sum_apply,smul_apply,rankOne_apply,smul_smul]
    exact (sum_attach s (fun i => ((A.singularValues i.val : ℂ) *
      inner ℂ (singularOutput A i) y) • singularInputBasis A i.val)).symm
  rw [h,norm_sq_orthonormal_sum hu,sum_subtype s (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => by
    dsimp only [b]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (A.singularValues_nonneg _),mul_pow]

end NilpotentActions
end

noncomputable section
open Finset InnerProductSpace Module Matrix
open scoped Classical
namespace NilpotentActions

variable {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq R] [DecidableEq Z]

theorem rowEnergy_eq_adjoint (P : Matrix R Z ℂ) (r : R) :
    ∑ z, ‖P r z‖^2 = ‖P.toEuclideanLin.toContinuousLinearMap.adjoint (EuclideanSpace.single r 1)‖^2 := by
  rw [← LinearMap.adjoint_toContinuousLinearMap,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun z _ => by
    simp [Matrix.toLpLin_apply,PiLp.ofLp_single,Matrix.mulVec_single]

def singularSubmatrix (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) :
    Matrix R Z ℂ :=
  Matrix.toEuclideanLin.symm (singularPart P.toEuclideanLin s).toLinearMap

set_option maxHeartbeats 1200000 in
theorem singularSubmatrix_apply (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) :
    (singularSubmatrix P s).toEuclideanLin.toContinuousLinearMap = singularPart P.toEuclideanLin s := by
  rw [singularSubmatrix,LinearEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem singularSubmatrix_univ (P : Matrix R Z ℂ) : singularSubmatrix P univ = P := by
  rw [singularSubmatrix,singularPart_univ]
  exact LinearEquiv.symm_apply_apply _ _

theorem singularSubmatrix_row (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) (r : R) :
    (∑ z, ‖singularSubmatrix P s r z‖^2) =
      ∑ i ∈ s, P.toEuclideanLin.singularValues i.val ^ 2 * ‖singularOutput P.toEuclideanLin i r‖^2 := by
  rw [rowEnergy_eq_adjoint,singularSubmatrix_apply,singularPart_adjoint_sq]
  simp only [EuclideanSpace.inner_single_right,one_mul,RCLike.norm_conj]

theorem singularSubmatrix_row_le (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) (r : R) :
    (∑ z, ‖singularSubmatrix P s r z‖^2) ≤ ∑ z, ‖P r z‖^2 := by
  have h := singularSubmatrix_row P univ r
  rw [singularSubmatrix_univ] at h
  rw [singularSubmatrix_row,h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

theorem singularSubmatrix_energy (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) :
    matrixHSsq (singularSubmatrix P s) = ∑ i ∈ s, P.toEuclideanLin.singularValues i.val ^ 2 := by
  unfold matrixHSsq
  simp_rw [singularSubmatrix_row]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,← EuclideanSpace.norm_sq_eq,(orthonormal_singularOutput P.toEuclideanLin).norm_eq_one i,
    one_pow,mul_one]

theorem singularSubmatrix_drop (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) :
    matrixHSsq P - matrixHSsq (singularSubmatrix P s) =
      ∑ i ∈ sᶜ, P.toEuclideanLin.singularValues i.val ^ 2 := by
  have h := singularSubmatrix_energy P univ
  rw [singularSubmatrix_univ] at h
  rw [singularSubmatrix_energy,h,sub_eq_iff_eq_add,add_comm,sum_add_sum_compl]

theorem singularSubmatrix_rank (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) :
    finrank ℂ (P - singularSubmatrix P s).toEuclideanLin.range = sᶜ.card := by
  have h : (P - singularSubmatrix P s).toEuclideanLin = (singularPart P.toEuclideanLin sᶜ).toLinearMap := by
    rw [map_sub,← singularPart_compl,singularSubmatrix,LinearEquiv.apply_symm_apply]
    rfl
  rw [h,singularPart_rank]

def tileRoot (R Z : Type*) [Fintype R] [Fintype Z] : ℝ :=
  Real.sqrt ((Fintype.card R : ℝ)*Fintype.card Z)

def tileSingularValue (P : Matrix R Z ℂ) (i : PositiveSingularIndex P.toEuclideanLin) : ℝ :=
  P.toEuclideanLin.singularValues i.val / tileRoot R Z

def retainedSingular (P : Matrix R Z ℂ) (σ : ℝ) : Finset (PositiveSingularIndex P.toEuclideanLin) :=
  univ.filter (fun i => tileSingularValue P i ≤ σ)

def truncateTile (P : Matrix R Z ℂ) (σ : ℝ) : Matrix R Z ℂ :=
  singularSubmatrix P (retainedSingular P σ)

def removedSingular (P : Matrix R Z ℂ) (σ : ℝ) : Finset (PositiveSingularIndex P.toEuclideanLin) :=
  univ.filter (fun i => σ < tileSingularValue P i)

theorem retainedSingular_compl (P : Matrix R Z ℂ) (σ : ℝ) :
    (retainedSingular P σ)ᶜ = removedSingular P σ := by
  ext
  simp [retainedSingular,removedSingular]

variable [Nonempty R] [Nonempty Z]

theorem tileRoot_pos : 0 < tileRoot R Z := by
  unfold tileRoot
  positivity

theorem tileEnergy_normalize (P : Matrix R Z ℂ) (s : Finset (PositiveSingularIndex P.toEuclideanLin)) :
    (∑ i ∈ s, P.toEuclideanLin.singularValues i.val ^ 2) =
      ((Fintype.card R : ℝ)*Fintype.card Z)*∑ i ∈ s, tileSingularValue P i ^ 2 := by
  have h : 0 < (Fintype.card R : ℝ)*Fintype.card Z := by positivity
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tileSingularValue,div_pow,tileRoot,Real.sq_sqrt h.le,mul_div_cancel₀ _ h.ne']

/-- Singular values are expressed in the uniform probability normalization.
The row and total energy identities use counting measure. -/
theorem delete_singular (P : Matrix R Z ℂ) {σ : ℝ} (hσ : 0 ≤ σ) :
    let U := truncateTile P σ
    let s := removedSingular P σ
    let V := (Fintype.card R : ℝ)*Fintype.card Z
    ‖(weightedKernelMatrix (fun _ => (Fintype.card R : ℝ)⁻¹) (fun _ => (Fintype.card Z : ℝ)⁻¹)
      U).toEuclideanLin.toContinuousLinearMap‖ ≤ σ ∧
    finrank ℂ (P - U).toEuclideanLin.range = s.card ∧
    (∀ r, (∑ z, ‖U r z‖^2) ≤ ∑ z, ‖P r z‖^2) ∧
    matrixHSsq P - matrixHSsq U = V*(∑ i ∈ s, tileSingularValue P i ^ 2) ∧
    V*σ^2*s.card ≤ matrixHSsq P - matrixHSsq U := by
  intro U s V
  have hd : matrixHSsq P - matrixHSsq U = V*(∑ i ∈ s, tileSingularValue P i ^ 2) := by
    rw [show U = singularSubmatrix P (retainedSingular P σ) from rfl,
      singularSubmatrix_drop,retainedSingular_compl,tileEnergy_normalize]
  refine ⟨?_,?_,singularSubmatrix_row_le P (retainedSingular P σ),hd,?_⟩
  · rw [weightedKernelMatrix_prob_opNorm]
    apply (div_le_iff₀ (tileRoot_pos (R := R) (Z := Z))).mpr
    rw [show U = singularSubmatrix P (retainedSingular P σ) from rfl,singularSubmatrix_apply]
    exact singularPart_norm _ _ (mul_nonneg hσ tileRoot_pos.le)
      (fun i hi => (div_le_iff₀ tileRoot_pos).mp (mem_filter.mp hi).2)
  · rw [show U = singularSubmatrix P (retainedSingular P σ) from rfl,singularSubmatrix_rank,
      retainedSingular_compl]
  · rw [hd,mul_assoc,mul_comm (σ^2)]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [V]; positivity)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => pow_le_pow_left₀ hσ (mem_filter.mp hi).2.le 2


theorem truncateTile_zero (σ : ℝ) : truncateTile (0 : Matrix R Z ℂ) σ = 0 := by
  ext r z
  have h := singularSubmatrix_row_le (0 : Matrix R Z ℂ) (retainedSingular 0 σ) r
  have hz := (single_le_sum (s := univ) (f := fun w => ‖truncateTile (0 : Matrix R Z ℂ) σ r w‖^2)
    (fun i _ => sq_nonneg _) (mem_univ z)).trans h
  simp only [Matrix.zero_apply,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),sum_const_zero] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

theorem truncateTile_one (P : Matrix R Z ℂ) (h : ∀ r z, ‖P r z‖ ≤ 1) : truncateTile P 1 = P := by
  have hHS : matrixHSsq P ≤ (Fintype.card R : ℝ)*Fintype.card Z := by
    calc
      _ ≤ ∑ _ : R, ∑ _ : Z, (1 : ℝ)^2 :=
        sum_le_sum fun r _ => sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (h r z) 2
      _ = _ := by simp
  have hu := singularSubmatrix_energy P univ
  rw [singularSubmatrix_univ] at hu
  have hs : retainedSingular P 1 = univ := by
    apply eq_univ_of_forall
    intro i
    refine mem_filter.mpr ⟨mem_univ _,(div_le_iff₀ tileRoot_pos).mpr ?_⟩
    rw [one_mul,tileRoot]
    apply Real.le_sqrt_of_sq_le
    rw [hu] at hHS
    exact (single_le_sum (s := univ) (f := fun j : PositiveSingularIndex P.toEuclideanLin =>
      P.toEuclideanLin.singularValues j.val ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hHS
  rw [truncateTile,hs,singularSubmatrix_univ]

end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions

theorem sum_scale_prefix_le {L K n : ℕ} (hL : 2 ≤ L) (hn : n ≤ K+1) :
    ∑ k ∈ range n, scale L K k ≤ 2 * scale L K 0 := by
  suffices (∑ k ∈ range n, scale L K k) + 2 * scale L K n ≤ 2 * scale L K 0 by omega
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (by omega)
    have he : scale L K n = L * scale L K (n+1) := by
      unfold scale
      rw [show K+1-n = K+1-(n+1)+1 by omega,pow_succ']
    have hstep := Nat.mul_le_mul_right (scale L K (n+1)) hL
    rw [sum_range_succ]
    omega

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev EntryKernel := M.MatrixEntry → ℂ

def matrixBox (D : ℕ) : Finset M.MatrixEntry :=
  let I := Icc (-(D : ℤ)) (D : ℤ)
  (I ×ˢ M.integerVerticalBox D) ×ˢ I

theorem mem_matrixBox (D : ℕ) (p : M.MatrixEntry) :
    p ∈ M.matrixBox D ↔
      |p.1.1| ≤ D ∧ |p.2| ≤ D ∧ p.1.2 ∈ M.integerVerticalBox D := by
  simp only [matrixBox,mem_product,mem_Icc,← abs_le]
  tauto

def kernelEntries (F : ℤ → ℤ → M.Vertical (R := ℤ) → ℂ) : M.EntryKernel :=
  fun p => F p.1.1 p.2 p.1.2

def entrySupported (W : Finset M.MatrixEntry) (F : M.EntryKernel) : Prop :=
  ∀ p, F p ≠ 0 → p ∈ W

theorem inBox_entries {M : GradedModel.{0} d} [M.ProductLaws] {D : ℕ}
    {F : Kernel (M.Vertical (R := ℤ))} (h : InBox M.geometry D F) :
    M.entrySupported (M.matrixBox D) (M.kernelEntries F) ∧ ∀ p, ‖M.kernelEntries F p‖ ≤ 1 := by
  exact ⟨fun p hp => (M.mem_matrixBox D p).mpr ((h _ _ _).2 hp),fun p => (h _ _ _).1⟩

theorem matrixPoint_factor (side : ProductTileSide) (p : M.MatrixEntry) :
    M.productTilePoint side p = M.tileBaseAnchor side p.1.1 p.2 * p.1.2.val := by
  cases side <;> rfl

private theorem tileBaseAnchor_gauge (side : ProductTileSide) (x z : ℤ) :
    M.latticeGauge (M.tileBaseAnchor side x z) ≤
      M.gaugeConstant*(|((-x-z : ℤ) : ℝ)|+|(x : ℝ)|) := by
  cases side with
  | P =>
    refine (M.latticeGauge_mul (M.yAxis (-x-z)) (M.xAxis x)).trans_eq ?_
    rw [M.latticeGauge_coordinateAxis _ M.yWeight,M.latticeGauge_coordinateAxis _ M.xWeight]
  | S =>
    refine (M.latticeGauge_mul (M.xAxis (-x-z)) (M.yAxis x)).trans_eq ?_
    rw [M.latticeGauge_coordinateAxis _ M.xWeight,M.latticeGauge_coordinateAxis _ M.yWeight]

theorem matrixBox_point_bound [M.AxisLaws] (side : ProductTileSide) {D : ℕ} {p : M.MatrixEntry}
    (hp : p ∈ M.matrixBox D) : M.gauge (M.matrixPoint side p) ≤ M.productTileRadius*D := by
  obtain ⟨hx,hz,hu⟩ := (M.mem_matrixBox D p).mp hp
  have h : |((-p.1.1-p.2 : ℤ) : ℝ)| + |(p.1.1 : ℝ)| ≤ 3*D := by
    have hsum : |-p.1.1-p.2| ≤ |p.1.1|+|p.2| := by
      simpa [sub_eq_add_neg] using abs_add_le (-p.1.1) (-p.2)
    exact_mod_cast (show |-p.1.1-p.2|+|p.1.1| ≤ 3*(D:ℤ) by omega)
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hBase := (M.tileBaseAnchor_gauge side p.1.1 p.2).trans (mul_le_mul_of_nonneg_left h hG)
  change M.latticeGauge (M.productTilePoint side p) ≤ _
  rw [M.matrixPoint_factor]
  exact (M.latticeGauge_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hBase (M.latticeGauge_le_of_verticalBox hu)) hG).trans_eq
      (by unfold productTileRadius; ring))

theorem matrixBox_card_le [M.AxisLaws] {D : ℕ} (hD : 1 ≤ D) :
    ((M.matrixBox D).card : ℝ) ≤ M.matrixBallConstant M.productTileRadius * (D:ℝ)^M.homogeneousDimension := by
  refine M.matrixWindow_card .P (by exact_mod_cast hD) M.productTileRadius_nonneg 1 _ ?_
  intro p hp
  rw [gaugeDist,inv_one,mul_one]
  exact M.matrixBox_point_bound .P hp

private theorem matrixPoint_horizontal (side : ProductTileSide) (p : M.MatrixEntry) :
    (M.horizontalHom (M.productTilePoint side p)).toAdd =
      match side with
      | .P => (p.1.1,-p.1.1-p.2)
      | .S => (-p.1.1-p.2,p.1.1) := by
  rw [M.matrixPoint_factor,map_mul,p.1.2.property,mul_one]
  cases side <;> simp [tileBaseAnchor,map_mul]

private theorem matrixPoint_coordinates (side : ProductTileSide) (p : M.MatrixEntry) {R : ℝ}
    (hR : 0 ≤ R) (hp : M.gauge (M.matrixPoint side p) ≤ R) :
    |(p.1.1 : ℝ)| ≤ R ∧ |((-p.1.1-p.2 : ℤ) : ℝ)| ≤ R := by
  have hc (j : M.Index) (hj : M.weight j = 1) :
      |((M.productTilePoint side p).coord j : ℝ)| ≤ R := by
    have h := (M.gauge_le_iff _ hR).mp hp j
    rw [hj,pow_one] at h
    exact h
  have h : |((M.horizontalHom (M.productTilePoint side p)).toAdd.1 : ℝ)| ≤ R ∧
      |((M.horizontalHom (M.productTilePoint side p)).toAdd.2 : ℝ)| ≤ R :=
    ⟨hc _ M.xWeight,hc _ M.yWeight⟩
  rw [M.matrixPoint_horizontal] at h
  cases side with
  | P => exact h
  | S => exact h.symm

theorem matrixPoint_mem_box [M.AxisLaws] (side : ProductTileSide) (p : M.MatrixEntry) {R : ℝ} {D : ℕ}
    (hR : 0 ≤ R) (hp : M.gauge (M.matrixPoint side p) ≤ R)
    (hD : max 2 (M.gaugeConstant*(2*M.gaugeConstant+1))*R ≤ D) :
    p ∈ M.matrixBox D := by
  obtain ⟨hx,hy⟩ := M.matrixPoint_coordinates side p hR hp
  have h₂ : 2*R ≤ D := (mul_le_mul_of_nonneg_right (le_max_left _ _) hR).trans hD
  have hz : |(p.2 : ℝ)| ≤ 2*R := by
    rw [show (p.2 : ℝ) = -((-p.1.1-p.2 : ℤ) : ℝ) + -(p.1.1 : ℝ) by push_cast; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_neg,two_mul]
    exact add_le_add hy hx
  refine (M.mem_matrixBox D p).mpr ⟨?_,?_,?_⟩
  · exact_mod_cast (show |(p.1.1 : ℝ)| ≤ D by linarith)
  · exact_mod_cast hz.trans h₂
  · apply M.mem_verticalBox_of_latticeGauge_le
    let a := M.tileBaseAnchor side p.1.1 p.2
    have he : p.1.2.val = a⁻¹*M.productTilePoint side p := by
      rw [M.matrixPoint_factor]
      exact (inv_mul_cancel_left a p.1.2.val).symm
    have hG := zero_le_one.trans M.one_le_gaugeConstant
    have ha : M.latticeGauge a⁻¹ ≤ M.gaugeConstant*(R+R) := by
      have hi : M.latticeGauge a⁻¹ = M.latticeGauge a := by
        change M.gauge (M.coefficientHom (Int.castRingHom ℝ) a⁻¹) = _
        rw [map_inv,M.gauge_inv]; rfl
      rw [hi]
      exact (M.tileBaseAnchor_gauge side _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hy hx) hG)
    rw [he]
    have hq : M.latticeGauge (M.productTilePoint side p) ≤ R := hp
    refine (M.latticeGauge_mul _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add ha hq) hG).trans ?_)
    exact le_trans (le_of_eq (show M.gaugeConstant*(M.gaugeConstant*(R+R)+R) =
      M.gaugeConstant*(2*M.gaugeConstant+1)*R by ring))
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hR).trans hD)

variable [M.AxisLaws]

/-- Following nonzero entries backwards gives a product of left increments.
The initial matrix point is the last factor in the product. -/
theorem entryChain_product (side : ProductTileSide) {D L K : ℕ} (F : ℕ → M.EntryKernel)
    (h₀ : M.entrySupported (M.matrixBox D) (F 0))
    (hstep : ∀ k ≤ K, ∀ p, F (k+1) p ≠ 0 → ∃ q, F k q ≠ 0 ∧
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤
        M.productTileDiameter*scale L K k)
    {n : ℕ} (hn : n ≤ K+1) (p : M.MatrixEntry) (hp : F n p ≠ 0) :
    ∃ l : List (M.Point ℝ), l.prod = M.matrixPoint side p ∧
      M.gaugeSum l ≤ M.productTileRadius*D + M.productTileDiameter*(∑ k ∈ range n, scale L K k : ℕ) := by
  induction n generalizing p with
  | zero =>
    refine ⟨[M.matrixPoint side p], by simp, ?_⟩
    simpa [gaugeSum] using M.matrixBox_point_bound side (h₀ p hp)
  | succ n ih =>
    obtain ⟨q,hq,hpq⟩ := hstep n (by omega) p hp
    obtain ⟨l,he,hg⟩ := ih (by omega) q hq
    let a := M.matrixPoint side p*(M.matrixPoint side q)⁻¹
    refine ⟨a::l,?_,?_⟩
    · rw [List.prod_cons,he]
      exact inv_mul_cancel_right _ _
    · change M.gauge a ≤ _ at hpq
      rw [M.gaugeSum_cons,sum_range_succ,Nat.cast_add]
      exact (add_le_add hpq hg).trans_eq (by ring)

/-- A single box, independent of the side, depth and truncation threshold,
contains every state with the stated predecessor property. -/
theorem entryChain_support :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (side : ProductTileSide) {D L K : ℕ}, 2 ≤ L → scale L K 0 ≤ D →
      ∀ F : ℕ → M.EntryKernel, M.entrySupported (M.matrixBox D) (F 0) →
      (∀ k ≤ K, ∀ p, F (k+1) p ≠ 0 → ∃ q, F k q ≠ 0 ∧
        M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤
          M.productTileDiameter*scale L K k) →
      ∀ n ≤ K+1, M.entrySupported (M.matrixBox (B*D)) (F n) := by
  obtain ⟨C,hC,hprod⟩ := M.gauge_product_sum
  let J := max 2 (M.gaugeConstant*(2*M.gaugeConstant+1))
  let A := C*(M.productTileRadius+2*M.productTileDiameter)
  have hA : 0 ≤ A := by
    unfold A
    positivity [M.productTileRadius_nonneg,M.productTileDiameter_nonneg]
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (J*A))
  have hb : (1 : ℝ) ≤ B := (le_max_left _ _).trans hB.le
  have hbound : J*A ≤ (B : ℝ) := (le_max_right _ _).trans hB.le
  refine ⟨B,by exact_mod_cast hb,?_⟩
  intro side D L K hL hD F h₀ hstep n hn p hp
  obtain ⟨l,he,hg⟩ := M.entryChain_product side F h₀ hstep hn p hp
  have hsum : ((∑ k ∈ range n, scale L K k : ℕ) : ℝ) ≤ 2*D := by
    exact_mod_cast (sum_scale_prefix_le hL hn).trans (Nat.mul_le_mul_left 2 hD)
  refine M.matrixPoint_mem_box side p (R := A*D) (by positivity) ?_ ?_
  · rw [← he]
    refine (hprod l).trans (le_trans (mul_le_mul_of_nonneg_left
      (hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum M.productTileDiameter_nonneg)))
      (zero_le_one.trans hC)) ?_)
    unfold A
    exact le_of_eq (by ring)
  · rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical
namespace NilpotentActions

section ProbabilityNorm

variable {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq R] [DecidableEq Z]

def tileProbabilityNorm (P : Matrix R Z ℂ) : ℝ :=
  ‖(weightedKernelMatrix (fun _ => (Fintype.card R : ℝ)⁻¹)
    (fun _ => (Fintype.card Z : ℝ)⁻¹) P).toEuclideanLin.toContinuousLinearMap‖

theorem truncateTile_probabilityNorm [Nonempty R] [Nonempty Z] (P : Matrix R Z ℂ)
    {σ : ℝ} (hσ : 0 ≤ σ) : tileProbabilityNorm (truncateTile P σ) ≤ σ :=
  (delete_singular P hσ).1

end ProbabilityNorm

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def tileMatrix (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) (F : M.EntryKernel) :
    Matrix (M.productTileRows side s i) (tileInterval s i.col) ℂ :=
  Matrix.of fun r z => F (r.val,z.val)

theorem productTileRows_nonempty (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) : Nonempty (M.productTileRows side s i : Type _) := by
  rw [nonempty_coe_sort,← Finset.card_pos,M.productTileRows_card]
  exact pow_pos hs _

theorem tileInterval_nonempty {s : ℕ} (hs : 0 < s) (i : ℤ) :
    Nonempty (tileInterval s i : Type _) := by
  rw [nonempty_coe_sort,← Finset.card_pos,tileInterval_card]
  exact hs

/-- Apply singular value deletion to the restriction of the current kernel
to the unique tile containing the entry. -/
def truncateLayer (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) (σ : ℝ) : M.EntryKernel := fun p =>
  let i := M.productTileAddress side hs p.1 p.2
  have hp : p ∈ M.productTile side s i := (M.mem_productTile_iff_address side hs i p.1 p.2).mpr rfl
  truncateTile (M.tileMatrix side s i F) σ
    ⟨p.1,(mem_product.mp hp).1⟩ ⟨p.2,(mem_product.mp hp).2⟩

theorem truncateLayer_apply (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) (σ : ℝ)
    (r : M.productTileRows side s i) (z : tileInterval s i.col) :
    M.truncateLayer side hs F σ (r.val,z.val) = truncateTile (M.tileMatrix side s i F) σ r z := by
  obtain ⟨r,hr⟩ := r
  obtain ⟨z,hz⟩ := z
  have he := (M.mem_productTile_iff_address side hs i r z).mp (mem_product.mpr ⟨hr,hz⟩)
  subst i
  rfl

theorem tileMatrix_truncateLayer (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) (σ : ℝ) :
    M.tileMatrix side s i (M.truncateLayer side hs F σ) = truncateTile (M.tileMatrix side s i F) σ := by
  ext r z
  exact M.truncateLayer_apply side hs i F σ r z

theorem truncateLayer_one (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) (hF : ∀ p, ‖F p‖ ≤ 1) : M.truncateLayer side hs F 1 = F := by
  funext p
  obtain ⟨i,hp,_⟩ := M.productTile_partition side hs p.1 p.2
  let : Nonempty (M.productTileRows side s i : Type _) := M.productTileRows_nonempty side hs i
  let : Nonempty (tileInterval s i.col : Type _) := tileInterval_nonempty hs _
  let r : M.productTileRows side s i := ⟨p.1,(mem_product.mp hp).1⟩
  let z : tileInterval s i.col := ⟨p.2,(mem_product.mp hp).2⟩
  have he := M.truncateLayer_apply side hs i F 1 r z
  rw [truncateTile_one (M.tileMatrix side s i F) (fun a b => hF (a.val,b.val))] at he
  exact he

theorem truncateLayer_predecessor (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) (σ : ℝ) (p : M.MatrixEntry) (hp : M.truncateLayer side hs F σ p ≠ 0) :
    ∃ i, p ∈ M.productTile side s i ∧ ∃ q ∈ M.productTile side s i, F q ≠ 0 := by
  obtain ⟨i,hi,_⟩ := M.productTile_partition side hs p.1 p.2
  refine ⟨i,hi,?_⟩
  by_contra! h
  let : Nonempty (M.productTileRows side s i : Type _) := M.productTileRows_nonempty side hs i
  let : Nonempty (tileInterval s i.col : Type _) := tileInterval_nonempty hs _
  have hz : M.tileMatrix side s i F = 0 := by
    ext r z
    exact h (r.val,z.val) (mem_product.mpr ⟨r.property,z.property⟩)
  have he := M.truncateLayer_apply side hs i F σ ⟨p.1,(mem_product.mp hi).1⟩ ⟨p.2,(mem_product.mp hi).2⟩
  rw [hz,truncateTile_zero,Matrix.zero_apply] at he
  exact hp he

theorem truncateLayer_displacement [M.AxisLaws] (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) (σ : ℝ) (p : M.MatrixEntry) (hp : M.truncateLayer side hs F σ p ≠ 0) :
    ∃ q, F q ≠ 0 ∧ M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤
      M.productTileDiameter*s := by
  obtain ⟨i,hi,q,hq,hF⟩ := M.truncateLayer_predecessor side hs F σ p hp
  exact ⟨q,hF,M.productTile_diameter side hs i hi hq⟩

def deletedTileRank (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (F : M.EntryKernel) (σ : ℝ) : ℕ :=
  (removedSingular (M.tileMatrix side s i F) σ).card

theorem deletedTileRank_eq (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) (σ : ℝ) :
    finrank ℂ ((M.tileMatrix side s i F -
      M.tileMatrix side s i (M.truncateLayer side hs F σ)).toEuclideanLin.range) =
      M.deletedTileRank side s i F σ := by
  rw [M.tileMatrix_truncateLayer,truncateTile,singularSubmatrix_rank,retainedSingular_compl]
  rfl

theorem deletedTileRank_eq_zero (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) {W : Finset M.MatrixEntry} {F : M.EntryKernel}
    (hF : M.entrySupported W F) (hi : i ∉ M.meetingTiles side hs W) (σ : ℝ) :
    M.deletedTileRank side s i F σ = 0 := by
  let : Nonempty (M.productTileRows side s i : Type _) := M.productTileRows_nonempty side hs i
  let : Nonempty (tileInterval s i.col : Type _) := tileInterval_nonempty hs _
  have hz : M.tileMatrix side s i F = 0 := by
    ext r z
    change F (r.val,z.val) = 0
    by_contra hn
    exact hi ((M.mem_meetingTiles side hs W i).mpr
      ⟨_,hF _ hn,mem_product.mpr ⟨r.property,z.property⟩⟩)
  rw [← M.deletedTileRank_eq side hs,M.tileMatrix_truncateLayer,hz,truncateTile_zero,
    sub_zero,map_zero,LinearMap.range_zero,finrank_bot]

def entryEnergy (W : Finset M.MatrixEntry) (F : M.EntryKernel) : ℝ :=
  ∑ p ∈ W, ‖F p‖^2

theorem entryEnergy_nonneg (W : Finset M.MatrixEntry) (F : M.EntryKernel) :
    0 ≤ M.entryEnergy W F := sum_nonneg fun _ _ => sq_nonneg _

theorem tileMatrix_energy (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) (F : M.EntryKernel) :
    matrixHSsq (M.tileMatrix side s i F) = M.entryEnergy (M.productTile side s i) F := by
  rw [entryEnergy,productTile,sum_product]
  simp only [matrixHSsq,tileMatrix,Matrix.of_apply,Finset.univ_eq_attach]
  rw [← sum_attach (M.productTileRows side s i) (fun r =>
    ∑ z ∈ tileInterval s i.col, ‖F (r,z)‖^2)]
  exact sum_congr rfl fun r _ => sum_attach (tileInterval s i.col) (fun z => ‖F (r.val,z)‖^2)

theorem sum_tileMatrix_energy (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {W : Finset M.MatrixEntry} {F : M.EntryKernel} (hF : M.entrySupported W F) :
    (∑ i ∈ M.meetingTiles side hs W, matrixHSsq (M.tileMatrix side s i F)) = M.entryEnergy W F := by
  let S := M.meetingTiles side hs W
  have hdis : Set.PairwiseDisjoint (↑S : Set M.ProductTileIndex) (M.productTile side s) :=
    fun _ _ _ _ hij => M.productTile_disjoint side hs hij
  have hsub : W ⊆ S.biUnion (M.productTile side s) := by
    intro p hp
    obtain ⟨i,hi,_⟩ := M.productTile_partition side hs p.1 p.2
    exact mem_biUnion.mpr ⟨i,(M.mem_meetingTiles side hs W i).mpr ⟨p,hp,hi⟩,hi⟩
  simp_rw [M.tileMatrix_energy]
  unfold entryEnergy
  rw [← sum_biUnion hdis]
  symm
  apply sum_subset hsub
  intro p _ hp
  have hz : F p = 0 := Classical.byContradiction fun hn => hp (hF p hn)
  simp [hz]

def layerRankCost (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.MatrixEntry) (F : M.EntryKernel) (σ : ℝ) : ℝ :=
  ∑ i ∈ M.meetingTiles side hs W,
    ((M.productTile side s i).card : ℝ)*M.deletedTileRank side s i F σ

theorem layerRankCost_nonneg (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.MatrixEntry) (F : M.EntryKernel) (σ : ℝ) :
    0 ≤ M.layerRankCost side hs W F σ := sum_nonneg fun _ _ => by positivity

theorem layerRankCost_le (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {W : Finset M.MatrixEntry} {F : M.EntryKernel} {σ : ℝ} (hσ : 0 ≤ σ)
    (hF : M.entrySupported W F) (hU : M.entrySupported W (M.truncateLayer side hs F σ)) :
    M.layerRankCost side hs W F σ*σ^2 ≤
      M.entryEnergy W F - M.entryEnergy W (M.truncateLayer side hs F σ) := by
  rw [← M.sum_tileMatrix_energy side hs hF,← M.sum_tileMatrix_energy side hs hU,← sum_sub_distrib,
    layerRankCost,sum_mul]
  apply sum_le_sum
  intro i _
  let : Nonempty (M.productTileRows side s i : Type _) := M.productTileRows_nonempty side hs i
  let : Nonempty (tileInterval s i.col : Type _) := tileInterval_nonempty hs _
  have h := (delete_singular (M.tileMatrix side s i F) hσ).2.2.2.2
  rw [M.tileMatrix_truncateLayer,productTile,card_product,Nat.cast_mul,mul_right_comm]
  simp only [Fintype.card_coe] at h
  exact h

theorem truncateLayer_norm (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ) :
    tileProbabilityNorm (M.tileMatrix side s i (M.truncateLayer side hs F σ)) ≤ σ := by
  let : Nonempty (M.productTileRows side s i : Type _) := M.productTileRows_nonempty side hs i
  let : Nonempty (tileInterval s i.col : Type _) := tileInterval_nonempty hs _
  rw [M.tileMatrix_truncateLayer]
  exact truncateTile_probabilityNorm _ hσ

theorem truncateLayer_row (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) (σ : ℝ)
    {r : M.IncidenceRow} (hr : r ∈ M.productTileRows side s i) :
    (∑ z ∈ tileInterval s i.col, ‖M.truncateLayer side hs F σ (r,z)‖^2) ≤
      ∑ z ∈ tileInterval s i.col, ‖F (r,z)‖^2 := by
  let u : M.productTileRows side s i := ⟨r,hr⟩
  have h : (∑ z, ‖M.tileMatrix side s i (M.truncateLayer side hs F σ) u z‖^2) ≤
      ∑ z, ‖M.tileMatrix side s i F u z‖^2 := by
    rw [M.tileMatrix_truncateLayer]
    exact singularSubmatrix_row_le _ _ _
  rw [← sum_attach (tileInterval s i.col) (fun z => ‖M.truncateLayer side hs F σ (r,z)‖^2),
    ← sum_attach (tileInterval s i.col) (fun z => ‖F (r,z)‖^2)]
  exact h

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem truncationScale_pos {L : ℕ} (hL : 2 ≤ L) (K k : ℕ) : 0 < scale L K k :=
  pow_pos (show 0 < L by omega) _

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- State zero is the input. State `k+1` is the result after updating the
restriction of state `k` on each tile of side length `scale L K k`. -/
def truncateLevels (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) : ℕ → M.EntryKernel
  | 0 => F
  | k+1 => M.truncateLayer side (truncationScale_pos hL K k)
      (truncateLevels side hL K F σ k) σ

theorem truncateLevels_zero (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) : M.truncateLevels side hL K F σ 0 = F := by
  rw [truncateLevels]

theorem truncateLevels_succ (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) :
    M.truncateLevels side hL K F σ (k+1) =
      M.truncateLayer side (truncationScale_pos hL K k) (M.truncateLevels side hL K F σ k) σ := by
  rw [truncateLevels]

theorem truncateLevels_one (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (hF : ∀ p, ‖F p‖ ≤ 1) (n : ℕ) :
    M.truncateLevels side hL K F 1 n = F := by
  induction n with
  | zero => exact M.truncateLevels_zero side hL K F _
  | succ n ih => rw [M.truncateLevels_succ,ih,M.truncateLayer_one side _ F hF]

theorem truncateLevels_tile (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (i : M.ProductTileIndex) :
    M.tileMatrix side (scale L K k) i (M.truncateLevels side hL K F σ (k+1)) =
      truncateTile (M.tileMatrix side (scale L K k) i (M.truncateLevels side hL K F σ k)) σ := by
  rw [M.truncateLevels_succ,M.tileMatrix_truncateLayer]

theorem truncateLevels_norm (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) (i : M.ProductTileIndex) :
    tileProbabilityNorm (M.tileMatrix side (scale L K k) i
      (M.truncateLevels side hL K F σ (k+1))) ≤ σ := by
  rw [M.truncateLevels_succ]
  exact M.truncateLayer_norm side _ i _ hσ

theorem truncateLevels_rank (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (i : M.ProductTileIndex) :
    let P := M.truncateLevels side hL K F σ
    let s := scale L K k
    Module.finrank ℂ ((M.tileMatrix side s i (P k) -
      M.tileMatrix side s i (P (k+1))).toEuclideanLin.range) =
      M.deletedTileRank side s i (P k) σ := by
  dsimp only
  rw [M.truncateLevels_succ,M.deletedTileRank_eq]

theorem truncateLevels_budget (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ) (W : Finset M.MatrixEntry)
    (n : ℕ) (hW : ∀ k ≤ n, M.entrySupported W (M.truncateLevels side hL K F σ k)) :
    let P := M.truncateLevels side hL K F σ
    M.entryEnergy W (P n) +
      (∑ k ∈ range n, M.layerRankCost side (truncationScale_pos hL K k) W (P k) σ)*σ^2 ≤
      M.entryEnergy W F := by
  intro P
  have hsum :
      (∑ k ∈ range n, M.layerRankCost side (truncationScale_pos hL K k) W (P k) σ)*σ^2 ≤
      ∑ k ∈ range n, (M.entryEnergy W (P k)-M.entryEnergy W (P (k+1))) := by
    rw [sum_mul]
    apply sum_le_sum
    intro k hk
    have hkn := mem_range.mp hk
    have hu := hW (k+1) hkn
    rw [M.truncateLevels_succ] at hu
    dsimp only [P]
    rw [M.truncateLevels_succ]
    exact M.layerRankCost_le side _ hσ (hW k hkn.le) hu
  have he : (∑ k ∈ range n, (M.entryEnergy W (P k)-M.entryEnergy W (P (k+1)))) =
      M.entryEnergy W F - M.entryEnergy W (P n) := by
    rw [sum_range_sub' (fun k => M.entryEnergy W (P k)),
      show P 0 = F from M.truncateLevels_zero side hL K F σ]
  rw [add_comm]
  exact le_sub_iff_add_le.mp (hsum.trans_eq he)

theorem truncateLevels_support [M.AxisLaws] :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L),
      scale L K 0 ≤ D → ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F →
      ∀ (σ : ℝ) (n : ℕ), n ≤ K+1 →
        M.entrySupported (M.matrixBox (B*D)) (M.truncateLevels side hL K F σ n) := by
  obtain ⟨B,hB,hsupp⟩ := M.entryChain_support
  refine ⟨B,hB,?_⟩
  intro side D L K hL hD F hF σ n hn
  refine hsupp side hL hD (M.truncateLevels side hL K F σ) ?_ ?_ n hn
  · rw [M.truncateLevels_zero]
    exact hF
  · intro k _ p hp
    rw [M.truncateLevels_succ] at hp
    exact M.truncateLayer_displacement side _ _ _ p hp

theorem entryEnergy_in_box [M.AxisLaws] {D : ℕ} (hD : 1 ≤ D) (W : Finset M.MatrixEntry)
    (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F) (hmax : ∀ p, ‖F p‖ ≤ 1) :
    M.entryEnergy W F ≤ M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension := by
  unfold entryEnergy
  have hs : ∑ p ∈ W ∩ M.matrixBox D, ‖F p‖^2 = ∑ p ∈ W, ‖F p‖^2 := by
    apply sum_subset inter_subset_left
    intro p hp hn
    have hz : F p = 0 := Classical.byContradiction fun he => hn (mem_inter.mpr ⟨hp,hF p he⟩)
    simp [hz]
  rw [← hs]
  calc
    _ ≤ ∑ _p ∈ W ∩ M.matrixBox D, (1 : ℝ)^2 :=
      sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hmax p) _
    _ = ((W ∩ M.matrixBox D).card : ℝ) := by simp
    _ ≤ ((M.matrixBox D).card : ℝ) := by exact_mod_cast card_le_card inter_subset_right
    _ ≤ _ := M.matrixBox_card_le hD

/-- Both partitions use one enlarged box. The sum includes all tiles with
nonzero deletion rank, and the same bound holds for each partial run. -/
theorem truncate_levels [M.AxisLaws] :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L),
      scale L K 0 ≤ D → ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F →
      (∀ p, ‖F p‖ ≤ 1) → ∀ {σ : ℝ}, 0 < σ →
      let W := M.matrixBox (B*D)
      let P := M.truncateLevels side hL K F σ
      let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
      (∀ n ≤ K+1, M.entrySupported W (P n) ∧ M.entryEnergy W (P n) ≤ V ∧
        (∑ k ∈ range n, M.layerRankCost side (truncationScale_pos hL K k) W (P k) σ) ≤ V/σ^2) ∧
      (∀ k ≤ K, ∀ i, i ∉ M.meetingTiles side (truncationScale_pos hL K k) W →
        M.deletedTileRank side (scale L K k) i (P k) σ = 0) ∧
      (σ = 1 → ∀ n, P n = F) := by
  obtain ⟨B,hB,hsupp⟩ := M.truncateLevels_support
  refine ⟨B,hB,?_⟩
  intro side D L K hL hD F hF hmax σ hσ W P V
  have hW : ∀ n ≤ K+1, M.entrySupported W (P n) := hsupp side hL hD F hF σ
  have hD' : 1 ≤ D := (truncationScale_pos hL K 0).trans_le hD
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have h := (M.truncateLevels_budget side hL K F hσ.le W n
      (fun k hk => hW k (hk.trans hn))).trans (M.entryEnergy_in_box hD' W F hF hmax)
    have hb := sum_nonneg (s := range n) fun k _ =>
      M.layerRankCost_nonneg side (truncationScale_pos hL K k) W (P k) σ
    exact ⟨hW n hn,(le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg σ))).trans h,
      (le_div_iff₀ (sq_pos_of_pos hσ)).mpr
        ((le_add_of_nonneg_left (M.entryEnergy_nonneg W (P n))).trans h)⟩
  · intro k hk i hi
    exact M.deletedTileRank_eq_zero side _ i (hW k (by omega)) hi σ
  · intro he n
    dsimp only [P]
    rw [he,M.truncateLevels_one side hL K F hmax]

theorem entryEnergy_tsum {W : Finset M.MatrixEntry} {F : M.EntryKernel} (hF : M.entrySupported W F) :
    (∑' p, ‖F p‖^2) = M.entryEnergy W F := by
  apply tsum_eq_sum
  intro p hp
  have hz : F p = 0 := Classical.byContradiction fun he => hp (hF p he)
  simp [hz]

theorem layerRankCost_tsum (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {W : Finset M.MatrixEntry} {F : M.EntryKernel} (hF : M.entrySupported W F) (σ : ℝ) :
    (∑' i, ((M.productTile side s i).card : ℝ)*M.deletedTileRank side s i F σ) =
      M.layerRankCost side hs W F σ := by
  apply tsum_eq_sum
  intro i hi
  rw [M.deletedTileRank_eq_zero side hs i hF hi σ,Nat.cast_zero,mul_zero]

/-- Apply the finite budget to a kernel satisfying the public input-box
hypothesis. Both infinite sums reduce to finite sums in the common box. -/
theorem truncate_levels_global (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L),
      scale L K 0 ≤ D → ∀ F : Kernel (M.Vertical (R := ℤ)), InBox M.geometry D F →
      ∀ {σ : ℝ}, 0 < σ → ∀ n ≤ K+1,
      let P := M.truncateLevels side hL K (M.kernelEntries F) σ
      let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
      M.entrySupported (M.matrixBox (B*D)) (P n) ∧
      (∑' p, ‖P n p‖^2) ≤ V ∧
      (∑ k ∈ range n, ∑' i, ((M.productTile side (scale L K k) i).card : ℝ)*
        M.deletedTileRank side (scale L K k) i (P k) σ) ≤ V/σ^2 := by
  obtain ⟨B,hB,h⟩ := M.truncate_levels
  refine ⟨B,hB,?_⟩
  intro side D L K hL hD F hF σ hσ n hn P V
  obtain ⟨hf,hmax⟩ := inBox_entries hF
  have hb := (h side hL hD _ hf hmax hσ).1
  obtain ⟨hs,he,hr⟩ := hb n hn
  refine ⟨hs,(M.entryEnergy_tsum hs).trans_le he,?_⟩
  refine le_trans (le_of_eq ?_) hr
  exact sum_congr rfl fun k hk =>
    M.layerRankCost_tsum side (truncationScale_pos hL K k)
      (hb k ((mem_range.mp hk).le.trans hn)).1 σ

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical
namespace NilpotentActions

section MatrixBounds

variable {R Z ι : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]

def tileCountingNorm (A : Matrix R Z ℂ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

def tileLinearRank (A : Matrix R Z ℂ) : ℕ :=
  finrank ℂ A.toEuclideanLin.range

theorem tileProbabilityNorm_eq (A : Matrix R Z ℂ) :
    tileProbabilityNorm A = tileCountingNorm A / tileRoot R Z :=
  weightedKernelMatrix_prob_opNorm A

theorem tileCountingNorm_sum_le (S : Finset ι) (A : ι → Matrix R Z ℂ) :
    tileCountingNorm (∑ i ∈ S, A i) ≤ ∑ i ∈ S, tileCountingNorm (A i) := by
  let T (i : ι) := (A i).toEuclideanLin.toContinuousLinearMap
  have he : (∑ i ∈ S, A i).toEuclideanLin.toContinuousLinearMap = ∑ i ∈ S, T i := by
    rw [map_sum]
    ext x
    simp [T]
  rw [tileCountingNorm,he]
  exact norm_sum_le _ _

omit [Fintype R] in
theorem tileLinearRank_sum_le (S : Finset ι) (A : ι → Matrix R Z ℂ) :
    tileLinearRank (∑ i ∈ S, A i) ≤ ∑ i ∈ S, tileLinearRank (A i) := by
  have h := LinearMap.rank_finsetSum_le S (fun i => (A i).toEuclideanLin)
  simp only [LinearMap.rank,← finrank_eq_rank,← Nat.cast_sum,Nat.cast_le] at h
  rw [tileLinearRank,map_sum]
  exact h

end MatrixBounds

section ChangeWindows

variable {R Z : Type*} [DecidableEq R] [DecidableEq Z]

def entryMatrix (B : Finset R) (K : Finset Z) (F : R × Z → ℂ) : Matrix B K ℂ :=
  Matrix.of fun r z => F (r.val,z.val)

omit [DecidableEq R] in
theorem tileProbabilityNorm_entryMatrix (B : Finset R) (K : Finset Z) (F : R × Z → ℂ) :
    tileProbabilityNorm (entryMatrix B K F) =
      tileCountingNorm (entryMatrix B K F) / Real.sqrt ((B ×ˢ K).card : ℝ) := by
  rw [tileProbabilityNorm_eq,tileRoot,Fintype.card_coe,Fintype.card_coe,card_product,Nat.cast_mul]

theorem tileProbabilityNorm_unit (B : Finset R) (K : Finset Z) (F : R × Z → ℂ)
    (hF : ∀ p, ‖F p‖ ≤ 1) : tileProbabilityNorm (entryMatrix B K F) ≤ 1 := by
  by_cases h : (B ×ˢ K).Nonempty
  · obtain ⟨⟨r,z⟩,hp⟩ := h
    let : Nonempty (B : Type _) := ⟨⟨r,(mem_product.mp hp).1⟩⟩
    let : Nonempty (K : Type _) := ⟨⟨z,(mem_product.mp hp).2⟩⟩
    have ht := truncateTile_probabilityNorm (entryMatrix B K F) zero_le_one
    rw [truncateTile_one (entryMatrix B K F) (fun r z => hF (r.val,z.val))] at ht
    exact ht
  · rw [tileProbabilityNorm_entryMatrix,not_nonempty_iff_eq_empty.mp h]
    simp

def overlapMatrix (B : Finset R) (K : Finset Z) (C : Finset R) (J : Finset Z)
    (F : R × Z → ℂ) : Matrix B K ℂ :=
  Matrix.of fun r z => if (r.val,z.val) ∈ C ×ˢ J then F (r.val,z.val) else 0

def extendWindow (B : Finset R) (x : EuclideanSpace ℂ B) (r : R) : ℂ :=
  if h : r ∈ B then x ⟨r,h⟩ else 0

@[simp] theorem extendWindow_val (B : Finset R) (x : EuclideanSpace ℂ B) (r : B) :
    extendWindow B x r.val = x r := by simp [extendWindow,r.property]

def switchWindow (B C : Finset R) : EuclideanSpace ℂ B →ₗ[ℂ] EuclideanSpace ℂ C where
  toFun x := WithLp.toLp 2 (fun r => extendWindow B x r.val)
  map_add' x y := by
    ext r
    change extendWindow B (x+y) r.val = extendWindow B x r.val + extendWindow B y r.val
    simp only [extendWindow]
    split <;> simp
  map_smul' c x := by
    ext r
    change extendWindow B (c • x) r.val = c*extendWindow B x r.val
    simp only [extendWindow]
    split <;> simp

theorem switchWindow_norm (B C : Finset R) (x : EuclideanSpace ℂ B) :
    ‖switchWindow B C x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  let f (r : R) := ‖extendWindow B x r‖^2
  have he : (∑ r ∈ B, f r) = ∑ r : B, ‖x r‖^2 := by
    rw [← sum_attach B f,univ_eq_attach]
    simp only [f,extendWindow_val]
  rw [← he,univ_eq_attach]
  change (∑ r ∈ C.attach, f r.val) ≤ _
  rw [sum_attach]
  have hz : (∑ r ∈ C ∩ B, f r) = ∑ r ∈ C, f r := by
    apply sum_subset inter_subset_left
    intro r hr h
    have hb : r ∉ B := fun hb => h (mem_inter.mpr ⟨hr,hb⟩)
    simp [f,extendWindow,hb]
  rw [← hz]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)

private theorem overlapMatrix_fiber (K J : Finset Z) (x : EuclideanSpace ℂ K) (f : Z → ℂ) :
    (∑ z : K, (if z.val ∈ J then f z.val else 0) * x z) =
      ∑ z : J, f z.val * extendWindow K x z.val := by
  let g (z : Z) := f z * extendWindow K x z
  have he : (∑ z : K, (if z.val ∈ J then f z.val else 0) * x z) =
      ∑ z ∈ K, if z ∈ J then g z else 0 := by
    rw [← sum_attach K (fun z => if z ∈ J then g z else 0),univ_eq_attach]
    simp only [g,extendWindow_val,ite_mul,zero_mul]
  rw [he,← sum_filter,univ_eq_attach]
  change _ = ∑ z ∈ J.attach, g z.val
  rw [sum_attach]
  apply sum_subset
  · intro z hz
    exact (mem_filter.mp hz).2
  · intro z hz h
    have hk : z ∉ K := fun hk => h (mem_filter.mpr ⟨hk,hz⟩)
    simp [g,extendWindow,hk]

/-- Changing the two windows amounts to extending by zero and restricting on
each side. This keeps the original counting weights on every overlap. -/
theorem overlapMatrix_linear (B : Finset R) (K : Finset Z) (C : Finset R) (J : Finset Z)
    (F : R × Z → ℂ) :
    (overlapMatrix B K C J F).toEuclideanLin =
      (switchWindow C B).comp ((entryMatrix C J F).toEuclideanLin.comp (switchWindow K J)) := by
  ext x r
  change (∑ z : K, (if (r.val,z.val) ∈ C ×ˢ J then F (r.val,z.val) else 0) * x z) =
    extendWindow C ((entryMatrix C J F).toEuclideanLin (switchWindow K J x)) r.val
  by_cases hr : r.val ∈ C
  · simp only [mem_product,hr,true_and,extendWindow,dite_eq_left]
    exact overlapMatrix_fiber K J x (fun z => F (r.val,z))
  · simp [hr,extendWindow]

theorem overlapMatrix_countingNorm_le (B : Finset R) (K : Finset Z) (C : Finset R) (J : Finset Z)
    (F : R × Z → ℂ) :
    tileCountingNorm (overlapMatrix B K C J F) ≤ tileCountingNorm (entryMatrix C J F) := by
  unfold tileCountingNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖(overlapMatrix B K C J F).toEuclideanLin x‖ ≤ _
  rw [overlapMatrix_linear]
  refine (switchWindow_norm C B _).trans ?_
  exact ((entryMatrix C J F).toEuclideanLin.toContinuousLinearMap.le_opNorm
    (switchWindow K J x)).trans (mul_le_mul_of_nonneg_left (switchWindow_norm K J x) (norm_nonneg _))

theorem overlapMatrix_rank_le (B : Finset R) (K : Finset Z) (C : Finset R) (J : Finset Z)
    (F : R × Z → ℂ) :
    tileLinearRank (overlapMatrix B K C J F) ≤ tileLinearRank (entryMatrix C J F) := by
  unfold tileLinearRank
  rw [overlapMatrix_linear,LinearMap.range_comp]
  apply (Submodule.finrank_map_le _ _).trans
  rw [LinearMap.range_comp]
  exact Submodule.finrank_mono LinearMap.map_le_range

end ChangeWindows
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem entryMatrix_sum_meeting (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) (F : M.EntryKernel) :
    entryMatrix B K F = ∑ i ∈ M.meetingTiles side hs (B ×ˢ K),
      overlapMatrix B K (M.productTileRows side s i) (tileInterval s i.col) F := by
  ext r z
  let p : M.MatrixEntry := (r.val,z.val)
  obtain ⟨i,hp,hu⟩ := M.productTile_partition side hs r.val z.val
  have hi : i ∈ M.meetingTiles side hs (B ×ˢ K) :=
    (M.mem_meetingTiles side hs _ _).mpr ⟨p,mem_product.mpr ⟨r.property,z.property⟩,hp⟩
  rw [Matrix.sum_apply,sum_eq_single_of_mem i hi]
  · change F p = if p ∈ M.productTile side s i then F p else 0
    exact (ite_eq_left hp).symm
  · intro j _ hji
    change (if p ∈ M.productTile side s j then F p else 0) = 0
    exact ite_eq_right fun h => hji (hu j h)

theorem tileProbabilityNorm_tileMatrix (side : ProductTileSide) (s : ℕ)
    (i : M.ProductTileIndex) (F : M.EntryKernel) :
    tileProbabilityNorm (M.tileMatrix side s i F) =
      tileCountingNorm (M.tileMatrix side s i F) / Real.sqrt ((M.productTile side s i).card : ℝ) :=
  tileProbabilityNorm_entryMatrix (M.productTileRows side s i) (tileInterval s i.col) F

/-- Each meeting tile is restricted using counting measure. The square-root
ratio comes from changing the two probability normalizations. -/
theorem productWindow_norm_sum (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) (F : M.EntryKernel) :
    tileProbabilityNorm (entryMatrix B K F) ≤
      ∑ i ∈ M.meetingTiles side hs (B ×ˢ K),
        Real.sqrt (((M.productTile side s i).card : ℝ)/(B ×ˢ K).card) *
          tileProbabilityNorm (M.tileMatrix side s i F) := by
  rw [tileProbabilityNorm_entryMatrix,M.entryMatrix_sum_meeting side hs B K F]
  refine (div_le_div_of_nonneg_right (tileCountingNorm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [sum_div]
  apply sum_le_sum
  intro i _
  have ht : Real.sqrt ((M.productTile side s i).card : ℝ) ≠ 0 := by
    rw [M.productTile_card]
    positivity
  rw [M.tileProbabilityNorm_tileMatrix,Real.sqrt_div (Nat.cast_nonneg _),
    div_mul_eq_mul_div,mul_div_cancel₀ _ ht]
  exact div_le_div_of_nonneg_right (overlapMatrix_countingNorm_le _ _ _ _ F) (Real.sqrt_nonneg _)

theorem productWindow_rank_sum (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) (F : M.EntryKernel) :
    tileLinearRank (entryMatrix B K F) ≤ ∑ i ∈ M.meetingTiles side hs (B ×ˢ K),
      tileLinearRank (M.tileMatrix side s i F) := by
  rw [M.entryMatrix_sum_meeting side hs B K F]
  refine (tileLinearRank_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact overlapMatrix_rank_le B K (M.productTileRows side s i) (tileInterval s i.col) F

theorem productWindow_update_rank (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) {F : M.EntryKernel} {W : Finset M.MatrixEntry}
    (hF : M.entrySupported W F) (σ : ℝ) :
    tileLinearRank (entryMatrix B K (F - M.truncateLayer side hs F σ)) ≤
      ∑ i ∈ M.meetingTiles side hs W,
        if i ∈ M.meetingTiles side hs (B ×ˢ K) then M.deletedTileRank side s i F σ else 0 := by
  have h := M.productWindow_rank_sum side hs B K (F - M.truncateLayer side hs F σ)
  let S := M.meetingTiles side hs (B ×ˢ K)
  let T := M.meetingTiles side hs W
  calc
    _ ≤ ∑ i ∈ S, M.deletedTileRank side s i F σ := h.trans (sum_le_sum fun i _ =>
      (M.deletedTileRank_eq side hs i F σ).le)
    _ = ∑ i ∈ T ∩ S, M.deletedTileRank side s i F σ := by
      symm
      apply sum_subset inter_subset_right
      intro i hi hnot
      exact M.deletedTileRank_eq_zero side hs i hF
        (fun hT => hnot (mem_inter.mpr ⟨hT,hi⟩)) σ
    _ = _ := by
      rw [← sum_filter]
      have he : T ∩ S = T.filter (fun i => i ∈ S) := by ext; simp
      rw [he]

def productWindowNormConstant (A c : ℝ) : ℝ :=
  M.windowPackingConstant M.productTileDiameter A * Real.sqrt (1/c)

/-- The window need only be contained in a ball and have volume at least
`c*s^q`. Its intersections with individual tiles can be arbitrarily short. -/
theorem truncateLayer_window_norm [M.AxisLaws] (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (g : M.Point ℝ) (hW : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*s)
    (hV : c*(s:ℝ)^M.homogeneousDimension ≤ ((B ×ˢ K).card : ℝ)) :
    tileProbabilityNorm (entryMatrix B K (M.truncateLayer side hs F σ)) ≤
      M.productWindowNormConstant A c*σ := by
  have hpos : 0 < ((B ×ˢ K).card : ℝ) := lt_of_lt_of_le (by positivity) hV
  have hS := M.meetingTiles_card side hs hA g (B ×ˢ K) hW
  refine (M.productWindow_norm_sum side hs B K (M.truncateLayer side hs F σ)).trans ?_
  calc
    _ ≤ ∑ _i ∈ M.meetingTiles side hs (B ×ˢ K), Real.sqrt (1/c) * σ := by
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left (M.truncateLayer_norm side hs i F hσ) (Real.sqrt_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hσ
      apply Real.sqrt_le_sqrt
      rw [M.productTile_card,Nat.cast_pow,div_le_div_iff₀ hpos hc,mul_comm,one_mul]
      exact hV
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,productWindowNormConstant,mul_assoc]
      exact mul_le_mul_of_nonneg_right hS (by positivity)

theorem truncateLevels_window_norm [M.AxisLaws] (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (N k : ℕ) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (g : M.Point ℝ) (hW : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*scale L N k)
    (hV : c*(scale L N k : ℝ)^M.homogeneousDimension ≤ ((B ×ˢ K).card : ℝ)) :
    tileProbabilityNorm (entryMatrix B K (M.truncateLevels side hL N F σ (k+1))) ≤
      M.productWindowNormConstant A c*σ := by
  rw [M.truncateLevels_succ]
  exact M.truncateLayer_window_norm side _ _ hσ B K hA hc g hW hV

/-- On products one level finer, the lower volume ratio is reduced by
`L^q`, while the ball at the update scale still contains the product. -/
theorem truncateLevels_finer_norm [M.AxisLaws] (side : ProductTileSide) {L N k : ℕ}
    (hL : 2 ≤ L) (hk : k ≤ N) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (g : M.Point ℝ) (hW : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*scale L N (k+1))
    (hV : c*(scale L N (k+1) : ℝ)^M.homogeneousDimension ≤ ((B ×ˢ K).card : ℝ)) :
    tileProbabilityNorm (entryMatrix B K (M.truncateLevels side hL N F σ (k+1))) ≤
      M.productWindowNormConstant A (c/(L:ℝ)^M.homogeneousDimension)*σ := by
  have hl : 0 < L := by omega
  have he : scale L N k = L * scale L N (k+1) := by
    unfold scale
    rw [show N+1-k = N+1-(k+1)+1 by omega,pow_succ']
  refine M.truncateLevels_window_norm side hL N k F hσ B K hA (by positivity) g ?_ ?_
  · intro p hp
    refine (hW p hp).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [he]
    exact_mod_cast Nat.le_mul_of_pos_left _ hl
  · rw [he,Nat.cast_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact hV

theorem truncateLevels_initial_norm (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (N : ℕ) (F : M.EntryKernel) (hF : ∀ p, ‖F p‖ ≤ 1) (σ : ℝ)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) :
    tileProbabilityNorm (entryMatrix B K (M.truncateLevels side hL N F σ 0)) ≤ 1 := by
  rw [M.truncateLevels_zero]
  exact tileProbabilityNorm_unit B K F hF

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

/-- Charge the rank on each window to the tiles meeting it. A tile is
charged in proportion to the total volume of the windows it meets. -/
theorem windowRank_integral {I J : Type*} [MeasurableSpace J] (μ : Measure J)
    (S : Finset I) (v n : I → ℕ) (w r : J → ℕ) (E : I → Set J)
    (hE : ∀ i, MeasurableSet (E i)) (hw : Measurable (fun j => (w j : ℝ≥0∞)))
    (hr : ∀ j, r j ≤ ∑ i ∈ S, if j ∈ E i then n i else 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hvol : ∀ i, (∫⁻ j in E i, (w j : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (C * v i)) :
    (∫⁻ j, (w j : ℝ≥0∞) * r j ∂μ) ≤ ENNReal.ofReal (C * ∑ i ∈ S, (v i : ℝ) * n i) := by
  let f (i : I) := (E i).indicator (fun j => (w j : ℝ≥0∞))
  have hm (i : I) : Measurable (f i) := hw.indicator (hE i)
  have hterm (j : J) : (w j : ℝ≥0∞) * r j ≤ ∑ i ∈ S, f i j * n i := by
    have h : (r j : ℝ≥0∞) ≤ ((∑ i ∈ S, if j ∈ E i then n i else 0 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hr j
    refine (mul_le_mul_right h (w j : ℝ≥0∞)).trans_eq ?_
    rw [Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : j ∈ E i <;> simp [f,he]
  calc
    _ ≤ ∫⁻ j, ∑ i ∈ S, f i j * n i ∂μ := lintegral_mono hterm
    _ = ∑ i ∈ S, ∫⁻ j, f i j * n i ∂μ :=
      lintegral_finsetSum _ fun i _ => (hm i).mul measurable_const
    _ ≤ ∑ i ∈ S, ENNReal.ofReal (C * ((v i : ℝ) * n i)) := by
      apply sum_le_sum
      intro i _
      rw [lintegral_mul_const _ (hm i),← mul_assoc,ENNReal.ofReal_mul' (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      refine mul_le_mul_left ?_ _
      rw [show f i = (E i).indicator (fun j => (w j : ℝ≥0∞)) from rfl,lintegral_indicator (hE i)]
      exact hvol i
    _ = _ := by
      rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def productUpdateRank (B : Finset M.IncidenceRow) (K : Finset ℤ)
    (F U : M.EntryKernel) : ℕ := tileLinearRank (entryMatrix B K (F-U))

theorem truncateLayer_rank_integral {J : Type*} [MeasurableSpace J] (μ : Measure J)
    (side : ProductTileSide) {s : ℕ} (hs : 0 < s) {F : M.EntryKernel}
    {W : Finset M.MatrixEntry} (hF : M.entrySupported W F) (σ : ℝ)
    (B : J → Finset M.IncidenceRow) (K : J → Finset ℤ)
    {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hDiam : ∀ j, ∀ p ∈ B j ×ˢ K j, ∀ q ∈ B j ×ˢ K j,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s)
    (hm : ∀ p, MeasurableSet {j | p ∈ B j ×ˢ K j})
    (hOverlap : ∀ p, μ {j | p ∈ B j ×ˢ K j} ≤ ENNReal.ofReal H) :
    (∫⁻ j, ((B j ×ˢ K j).card : ℝ≥0∞) *
      M.productUpdateRank (B j) (K j) F (M.truncateLayer side hs F σ) ∂μ) ≤
      ENNReal.ofReal (M.windowPackingConstant D M.productTileRadius * H *
        M.layerRankCost side hs W F σ) := by
  let U (j : J) := B j ×ˢ K j
  let E (i : M.ProductTileIndex) := windowMeetingSet (M.productTile side s i) U
  let S := M.meetingTiles side hs W
  let v (i : M.ProductTileIndex) := (M.productTile side s i).card
  let n (i : M.ProductTileIndex) := M.deletedTileRank side s i F σ
  let r (j : J) := M.productUpdateRank (B j) (K j) F (M.truncateLayer side hs F σ)
  have hw : Measurable (fun j => ((U j).card : ℝ≥0∞)) := by
    let := M.finiteIndex
    let : Countable (M.Point ℤ) :=
      (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) by
        intro x y h; cases x; cases y; cases h; rfl).countable
    let : Countable M.MatrixEntry := (M.productTilePoint side).injective.countable
    exact measurable_of_finite_windows U U hm hm (fun X _ _ => (X.card : ℝ≥0∞))
      (fun _ _ => measurable_const)
  have hE (i) : MeasurableSet (E i) := measurableSet_windowMeeting _ _ hm
  have hr (j : J) : r j ≤ ∑ i ∈ S, if j ∈ E i then n i else 0 := by
    refine (M.productWindow_update_rank side hs (B j) (K j) hF σ).trans_eq ?_
    apply sum_congr rfl
    intro i _
    have he : i ∈ M.meetingTiles side hs (B j ×ˢ K j) ↔ j ∈ E i := by
      rw [M.mem_meetingTiles]
      exact exists_congr fun p => and_comm
    simp only [he,n]
  have hC := mul_nonneg (M.windowPackingConstant_nonneg hD M.productTileRadius_nonneg) hH
  refine windowRank_integral μ S v n (fun j => (U j).card) r E hE hw hr hC ?_
  intro i
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hvol := (M.windowMeeting_measure μ side hs' hD M.productTileRadius_nonneg hH
    (M.latticeReal (M.productTileAnchor side s i)) (M.productTile side s i)
    (fun _ hp => M.productTile_point_bound side hs i hp) U hDiam hm hOverlap).1
  unfold v
  rw [M.productTile_card,Nat.cast_pow]
  exact hvol

theorem truncateLayer_rank_sum {J : Type*} (S : Finset J)
    (side : ProductTileSide) {s : ℕ} (hs : 0 < s) {F : M.EntryKernel}
    {W : Finset M.MatrixEntry} (hF : M.entrySupported W F) (σ : ℝ)
    (B : J → Finset M.IncidenceRow) (K : J → Finset ℤ)
    {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hDiam : ∀ j, ∀ p ∈ B j ×ˢ K j, ∀ q ∈ B j ×ˢ K j,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s)
    (hOverlap : ∀ p, ((S.filter fun j => p ∈ B j ×ˢ K j).card : ℝ) ≤ H) :
    (∑ j ∈ S, ((B j ×ˢ K j).card : ℝ) *
      M.productUpdateRank (B j) (K j) F (M.truncateLayer side hs F σ)) ≤
      M.windowPackingConstant D M.productTileRadius * H * M.layerRankCost side hs W F σ := by
  let : MeasurableSpace J := ⊤
  let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  let μ : Measure J := Measure.count.restrict (S : Set J)
  have hO (p) : μ {j | p ∈ B j ×ˢ K j} ≤ ENNReal.ofReal H := by
    have he : {j | p ∈ B j ×ˢ K j} ∩ (S : Set J) = ↑(S.filter fun j => p ∈ B j ×ˢ K j) := by
      ext j
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,mem_coe,mem_filter,and_comm]
    unfold μ
    rw [Measure.restrict_apply (by trivial),he,Measure.count_apply_finset]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hOverlap p)
  have h := M.truncateLayer_rank_integral μ side hs hF σ B K hD hH hDiam (fun _ => by trivial) hO
  unfold μ at h
  rw [lintegral_finset] at h
  simp only [Measure.count_singleton,mul_one] at h
  have hC := mul_nonneg (mul_nonneg (M.windowPackingConstant_nonneg hD
    M.productTileRadius_nonneg) hH) (M.layerRankCost_nonneg side hs W F σ)
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact h

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- On a product of volume at least `c*s^q` inside a ball of radius `A*s`,
the new kernel has operator norm at most `C(A,c)*σ` in probability. The
old kernel has the one-level-finer bound, except before the first update. -/
theorem truncation_bounds (side : ProductTileSide) {L N k : ℕ} (hL : 2 ≤ L) (hk : k ≤ N)
    (F : M.EntryKernel) (hF : ∀ p, ‖F p‖ ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    (B : Finset M.IncidenceRow) (K : Finset ℤ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (g : M.Point ℝ) (hW : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*scale L N k)
    (hV : c*(scale L N k : ℝ)^M.homogeneousDimension ≤ ((B ×ˢ K).card : ℝ)) :
    let P := M.truncateLevels side hL N F σ
    tileProbabilityNorm (entryMatrix B K (P (k+1))) ≤ M.productWindowNormConstant A c*σ ∧
    tileProbabilityNorm (entryMatrix B K (P k)) ≤
      if k = 0 then 1 else M.productWindowNormConstant A (c/(L:ℝ)^M.homogeneousDimension)*σ := by
  intro P
  refine ⟨M.truncateLevels_window_norm side hL N k F hσ B K hA hc g hW hV,?_⟩
  cases k with
  | zero => exact M.truncateLevels_initial_norm side hL N F hF σ B K
  | succ k =>
    exact M.truncateLevels_finer_norm side hL (Nat.le_of_succ_le hk) F hσ B K hA hc g hW hV

/-- The total volume-weighted update rank over a finite family of product
windows at each level. The factor `H` is the overlap at one level. -/
theorem truncation_rank_budget {J : Type*} (side : ProductTileSide) {D L N : ℕ}
    (hL : 2 ≤ L) (hD : scale L N 0 ≤ D) (F : M.EntryKernel)
    (hF : M.entrySupported (M.matrixBox D) F) (hmax : ∀ p, ‖F p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (S : ℕ → Finset J)
    (B : ℕ → J → Finset M.IncidenceRow) (K : ℕ → J → Finset ℤ)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hDiam : ∀ k ≤ N, ∀ j ∈ S k, ∀ p ∈ B k j ×ˢ K k j, ∀ q ∈ B k j ×ˢ K k j,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ A*scale L N k)
    (hOverlap : ∀ k ≤ N, ∀ p, (((S k).filter fun j => p ∈ B k j ×ˢ K k j).card : ℝ) ≤ H) :
    let P := M.truncateLevels side hL N F σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∑ k ∈ range (N+1), ∑ j ∈ S k, ((B k j ×ˢ K k j).card : ℝ) *
      M.productUpdateRank (B k j) (K k j) (P k) (P (k+1))) ≤
      M.windowPackingConstant A M.productTileRadius * H * (V/σ^2) := by
  intro P V
  obtain ⟨b,_,hb⟩ := M.truncate_levels
  let W := M.matrixBox (b*D)
  have h := (hb side hL hD F hF hmax hσ).1
  have hC := mul_nonneg (M.windowPackingConstant_nonneg hA M.productTileRadius_nonneg) hH
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (N+1) le_rfl).2.2 hC)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  let B' (j : J) := if j ∈ S k then B k j else ∅
  have hD' (j : J) : ∀ p ∈ B' j ×ˢ K k j, ∀ q ∈ B' j ×ˢ K k j,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ A*scale L N k := by
    by_cases hj : j ∈ S k
    · simpa only [B',ite_eq_left hj] using hDiam k hkn j hj
    · simp [B',hj]
  have hO' (p) : (((S k).filter fun j => p ∈ B' j ×ˢ K k j).card : ℝ) ≤ H := by
    have he : ((S k).filter fun j => p ∈ B' j ×ˢ K k j) =
        ((S k).filter fun j => p ∈ B k j ×ˢ K k j) :=
      filter_congr fun j hj => by simp [B',hj]
    rw [he]
    exact hOverlap k hkn p
  have hs : M.entrySupported W (P k) := (h k (by omega)).1
  refine le_trans (le_of_eq ?_) (M.truncateLayer_rank_sum (S k) side
    (truncationScale_pos hL N k) hs σ B' (K k) hA hH hD' hO')
  apply sum_congr rfl
  intro j hj
  simp only [P,B',ite_eq_left hj,M.truncateLevels_succ]

/-- The same estimate for measured families. The overlap is the measure of
the parameters whose product contains a given entry. -/
theorem truncation_rank_integral {J : Type*} [MeasurableSpace J] (μ : ℕ → Measure J)
    (side : ProductTileSide) {D L N : ℕ}
    (hL : 2 ≤ L) (hD : scale L N 0 ≤ D) (F : M.EntryKernel)
    (hF : M.entrySupported (M.matrixBox D) F) (hmax : ∀ p, ‖F p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (B : ℕ → J → Finset M.IncidenceRow) (K : ℕ → J → Finset ℤ)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hDiam : ∀ k ≤ N, ∀ j, ∀ p ∈ B k j ×ˢ K k j, ∀ q ∈ B k j ×ˢ K k j,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ A*scale L N k)
    (hm : ∀ k ≤ N, ∀ p, MeasurableSet {j | p ∈ B k j ×ˢ K k j})
    (hOverlap : ∀ k ≤ N, ∀ p, μ k {j | p ∈ B k j ×ˢ K k j} ≤ ENNReal.ofReal H) :
    let P := M.truncateLevels side hL N F σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∑ k ∈ range (N+1), ∫⁻ j, ((B k j ×ˢ K k j).card : ℝ≥0∞) *
      M.productUpdateRank (B k j) (K k j) (P k) (P (k+1)) ∂μ k) ≤
      ENNReal.ofReal (M.windowPackingConstant A M.productTileRadius * H * (V/σ^2)) := by
  intro P V
  obtain ⟨b,_,hb⟩ := M.truncate_levels
  let W := M.matrixBox (b*D)
  have h := (hb side hL hD F hF hmax hσ).1
  have hC := mul_nonneg (M.windowPackingConstant_nonneg hA M.productTileRadius_nonneg) hH
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h (N+1) le_rfl).2.2 hC))
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    mul_nonneg hC (M.layerRankCost_nonneg side (truncationScale_pos hL N k) W (P k) σ))]
  apply sum_le_sum
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs : M.entrySupported W (P k) := (h k (by omega)).1
  have he : P (k+1) = M.truncateLayer side (truncationScale_pos hL N k) (P k) σ :=
    M.truncateLevels_succ side hL N F σ k
  rw [he]
  exact M.truncateLayer_rank_integral (μ k) side (truncationScale_pos hL N k) hs σ
    (B k) (K k) hA hH (hDiam k hkn) (hm k hkn) (hOverlap k hkn)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem truncateLayer_tile_energy (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (F : M.EntryKernel) (σ : ℝ) :
    M.entryEnergy (M.productTile side s i) (M.truncateLayer side hs F σ) ≤
      M.entryEnergy (M.productTile side s i) F := by
  unfold entryEnergy productTile
  rw [sum_product,sum_product]
  exact sum_le_sum fun _ hr => M.truncateLayer_row side hs i F σ hr

/-- An entry chosen for a charge at a previous level is omitted from subsequent sums. -/
def unspentKernel (T : Finset M.MatrixEntry) (F : M.EntryKernel) : M.EntryKernel :=
  fun p => if p ∈ T then 0 else F p

private theorem unspentKernel_support {W : Finset M.MatrixEntry} {F : M.EntryKernel}
    (hF : M.entrySupported W F) (T : Finset M.MatrixEntry) :
    M.entrySupported W (M.unspentKernel T F) := by
  intro p hp
  exact hF p fun h => hp (by simp [unspentKernel,h])

private theorem truncateLayer_unspent (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {W : Finset M.MatrixEntry} {F : M.EntryKernel} {σ : ℝ}
    (hF : M.entrySupported W F) (hU : M.entrySupported W (M.truncateLayer side hs F σ))
    (T : Finset M.MatrixEntry)
    (hwhole : ∀ (r : M.IncidenceRow) (a : ℤ), ∀ z ∈ tileInterval s a, (r,z) ∈ T →
      ∀ w ∈ tileInterval s a, (r,w) ∈ T) :
    M.entryEnergy W (M.unspentKernel T (M.truncateLayer side hs F σ)) ≤
      M.entryEnergy W (M.unspentKernel T F) := by
  rw [← M.sum_tileMatrix_energy side hs (M.unspentKernel_support hU T),
    ← M.sum_tileMatrix_energy side hs (M.unspentKernel_support hF T)]
  apply sum_le_sum
  intro i _
  rw [M.tileMatrix_energy,M.tileMatrix_energy]
  unfold entryEnergy productTile
  rw [sum_product,sum_product]
  apply sum_le_sum
  intro r hr
  by_cases h : ∃ z ∈ tileInterval s i.col, (r,z) ∈ T
  · obtain ⟨z,hz,ht⟩ := h
    apply le_trans (b := 0)
    · exact le_of_eq (sum_eq_zero fun w hw => by
        simp [unspentKernel,hwhole r _ z hz ht w hw])
    · exact sum_nonneg fun _ _ => sq_nonneg _
  · have he (G : M.EntryKernel) :
        (∑ z ∈ tileInterval s i.col, ‖M.unspentKernel T G (r,z)‖^2) =
          ∑ z ∈ tileInterval s i.col, ‖G (r,z)‖^2 :=
      sum_congr rfl fun z hz => by
        simp [unspentKernel,show (r,z) ∉ T from fun ht => h ⟨z,hz,ht⟩]
    rw [he,he]
    exact M.truncateLayer_row side hs i F σ hr

variable {J : Type*}

private theorem unspent_add (W : Finset M.MatrixEntry) (S : Finset J)
    (T : J → Finset M.MatrixEntry) (hdis : Set.PairwiseDisjoint (↑S : Set J) T)
    (hsub : ∀ j ∈ S, T j ⊆ W) (F : M.EntryKernel) :
    (∑ j ∈ S, M.entryEnergy (T j) F) + M.entryEnergy W (M.unspentKernel (S.biUnion T) F) =
      M.entryEnergy W F := by
  have hf : W.filter (· ∈ S.biUnion T) = S.biUnion T := by
    ext p
    rw [mem_filter,and_iff_right_iff_imp]
    intro hp
    obtain ⟨j,hj,ht⟩ := mem_biUnion.mp hp
    exact hsub j hj ht
  unfold entryEnergy
  rw [← sum_biUnion hdis,← hf,sum_filter,← sum_add_distrib,hf]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ S.biUnion T <;> simp [unspentKernel,hp]

private theorem whole_column_union (side : ProductTileSide) {L K n : ℕ}
    (S : Finset J) (k : J → ℕ) (i : J → M.ProductTileIndex) :
    let T := fun j => M.productTile side (scale L K (k j)) (i j)
    let U := (S.filter (fun j => k j < n+1)).biUnion T
    ∀ (r : M.IncidenceRow) (a : ℤ), ∀ z ∈ tileInterval (scale L K n) a, (r,z) ∈ U →
      ∀ w ∈ tileInterval (scale L K n) a, (r,w) ∈ U := by
  intro T U r a z hz ht w hw
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp ht
  obtain ⟨hr,hc⟩ := mem_product.mp hp
  have hkn : k j ≤ n := Nat.le_of_lt_succ (mem_filter.mp hj).2
  exact mem_biUnion.mpr ⟨j,hj,mem_product.mpr
    ⟨hr,productTileColumns_nested hkn hz hc hw⟩⟩

private theorem charge_increment (S : Finset J) (k : J → ℕ) (n : ℕ) (f g : J → ℝ)
    (h : ∀ j, k j = n → f j = g j) :
    let A := fun m => S.filter (fun j => k j < m)
    (∑ j ∈ A (n+1), f j) - (∑ j ∈ A n, f j) =
      (∑ j ∈ A (n+1), g j) - (∑ j ∈ A n, g j) := by
  simp only [sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (k j) n with ht|ht|ht
  · simp [ht,ht.trans (Nat.lt_succ_self n)]
  · simp [h j ht]
  · simp [not_lt.mpr ht.le,not_lt.mpr (Nat.succ_le_of_lt ht)]

/-- The early tiles are charged before their level is updated. Their discarded rows are
unions of current columns even if the row partitions change from level to level. -/
theorem disjointTileEnergy_pre (side : ProductTileSide) {L K : ℕ} (hL : 2 ≤ L)
    (F : M.EntryKernel) (σ : ℝ) (W : Finset M.MatrixEntry)
    (hW : ∀ n ≤ K+1, M.entrySupported W (M.truncateLevels side hL K F σ n))
    (S : Finset J) (k : J → ℕ) (i : J → M.ProductTileIndex) (hk : ∀ j ∈ S, k j ≤ K)
    (hdis : Set.PairwiseDisjoint (↑S : Set J)
      (fun j => M.productTile side (scale L K (k j)) (i j))) :
    (∑ j ∈ S, M.entryEnergy (M.productTile side (scale L K (k j)) (i j))
      (M.truncateLevels side hL K F σ (k j))) ≤ M.entryEnergy W F := by
  let P := M.truncateLevels side hL K F σ
  let A := fun n => S.filter (fun j => k j < n)
  let T := fun j => M.productTile side (scale L K (k j)) (i j)
  let U := W ∪ S.biUnion T
  let e := fun j => M.entryEnergy (T j) (P (k j))
  have hU (n : ℕ) (hn : n ≤ K+1) : M.entrySupported U (P n) :=
    fun p hp => mem_union_left _ (hW n hn p hp)
  have hadd (n : ℕ) (G : M.EntryKernel) :
      (∑ j ∈ A n, M.entryEnergy (T j) G) +
        M.entryEnergy U (M.unspentKernel ((A n).biUnion T) G) = M.entryEnergy U G := by
    refine M.unspent_add U (A n) T ?_ ?_ G
    · exact fun _ hj _ hl h => hdis (mem_filter.mp hj).1 (mem_filter.mp hl).1 h
    · exact fun j hj _ hp => mem_union_right _ (mem_biUnion.mpr ⟨j,(mem_filter.mp hj).1,hp⟩)
  have hbound (n : ℕ) (hn : n ≤ K+1) :
      (∑ j ∈ A n, e j) + M.entryEnergy U (M.unspentKernel ((A n).biUnion T) (P n)) ≤
        M.entryEnergy U F := by
    induction n with
    | zero =>
      have hzero : P 0 = F := M.truncateLevels_zero _ _ _ _ _
      have hmask : M.unspentKernel ∅ F = F := by ext p; simp [unspentKernel]
      simp [A,hzero,hmask]
    | succ n ih =>
      have hn' : n ≤ K+1 := by omega
      have hnext : P (n+1) =
          M.truncateLayer side (truncationScale_pos hL K n) (P n) σ :=
        M.truncateLevels_succ _ _ _ _ _ _
      have hrem :
          M.entryEnergy U (M.unspentKernel ((A (n+1)).biUnion T) (P (n+1))) ≤
          M.entryEnergy U (M.unspentKernel ((A (n+1)).biUnion T) (P n)) := by
        rw [hnext]
        exact M.truncateLayer_unspent side _ (hU n hn') (hnext ▸ hU (n+1) hn) _
          (M.whole_column_union side S k i)
      have hcharge := charge_increment S k n e (fun j => M.entryEnergy (T j) (P n))
        (fun j hj => by simp [e,hj])
      linarith only [ih hn',hadd n (P n),hadd (n+1) (P n),hrem,hcharge]
  have hlast := hbound (K+1) le_rfl
  rw [show A (K+1) = S from filter_eq_self.mpr fun j hj => Nat.lt_succ_of_le (hk j hj)] at hlast
  have hF := hW 0 (Nat.zero_le _)
  have hF' : M.entrySupported U F := by
    simpa only [P,truncateLevels_zero] using hU 0 (Nat.zero_le _)
  rw [M.truncateLevels_zero] at hF
  rw [← M.entryEnergy_tsum hF,M.entryEnergy_tsum hF']
  exact (le_add_of_nonneg_right (M.entryEnergy_nonneg _ _)).trans hlast

theorem truncateLevels_tile_energy (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (i : M.ProductTileIndex) (post : Bool) :
    M.entryEnergy (M.productTile side (scale L K k) i)
        (M.truncateLevels side hL K F σ (k + post.toNat)) ≤
      M.entryEnergy (M.productTile side (scale L K k) i)
        (M.truncateLevels side hL K F σ k) := by
  cases post with
  | false => exact le_rfl
  | true =>
    rw [Bool.toNat_true,M.truncateLevels_succ]
    exact M.truncateLayer_tile_energy side _ i _ _

/-- Each tile in the disjoint family can use the kernel either before or after the update
at its own level, with a common threshold throughout. -/
theorem disjointTileEnergy [M.AxisLaws] (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (σ : ℝ) (S : Finset J) (k : J → ℕ) (i : J → M.ProductTileIndex) (post : J → Bool)
    (hk : ∀ j ∈ S, k j ≤ K) (hdis : Set.PairwiseDisjoint (↑S : Set J)
      (fun j => M.productTile side (scale L K (k j)) (i j))) :
    (∑ j ∈ S, M.entryEnergy (M.productTile side (scale L K (k j)) (i j))
      (M.truncateLevels side hL K F σ (k j + (post j).toNat))) ≤
       M.entryEnergy (M.matrixBox D) F := by
  obtain ⟨B,_,hB⟩ := M.truncateLevels_support
  have hs := hB side hL hD F hF σ
  have hs₀ := hs 0 (Nat.zero_le _)
  rw [M.truncateLevels_zero] at hs₀
  rw [← M.entryEnergy_tsum hF,M.entryEnergy_tsum hs₀]
  exact (sum_le_sum fun j _ =>
    M.truncateLevels_tile_energy side hL K F σ (k j) (i j) (post j)).trans
      (M.disjointTileEnergy_pre side hL F σ _ hs S k i hk hdis)

theorem disjointTileEnergy_le [M.AxisLaws] (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ : ℝ) (S : Finset J) (k : J → ℕ)
    (i : J → M.ProductTileIndex) (post : J → Bool) (hk : ∀ j ∈ S, k j ≤ K)
    (hdis : Set.PairwiseDisjoint (↑S : Set J)
      (fun j => M.productTile side (scale L K (k j)) (i j))) :
    (∑ j ∈ S, M.entryEnergy (M.productTile side (scale L K (k j)) (i j))
      (M.truncateLevels side hL K F σ (k j + (post j).toNat))) ≤
       M.matrixBallConstant M.productTileRadius * (D:ℝ)^M.homogeneousDimension :=
  (M.disjointTileEnergy side hL hD F hF σ S k i post hk hdis).trans
    (M.entryEnergy_in_box ((truncationScale_pos hL K 0).trans_le hD) _ F hF hmax)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {J X : Type*}

/-- A disjoint subfamily chosen by decreasing size meets every member of the original
family in a member of at least its size. Different indices may give the same tile. -/
theorem disjointTileSelection (s : J → ℕ) (T : J → Finset X) (S : Finset J)
    (hne : ∀ j ∈ S, (T j).Nonempty) :
    ∃ R ⊆ S, Set.PairwiseDisjoint (↑R : Set J) T ∧
      ∀ j ∈ S, ∃ l ∈ R, s j ≤ s l ∧ ∃ p ∈ T j, p ∈ T l := by
  revert hne
  refine Finset.strongInductionOn S ?_
  intro S ih hne
  rcases S.eq_empty_or_nonempty with hs|hs
  · subst S
    exact ⟨∅,Subset.rfl,fun _ h => False.elim (notMem_empty _ h),
      fun _ h => False.elim (notMem_empty _ h)⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S s hs
  let S' := S.filter (fun j => Disjoint (T j) (T a))
  have hsub : S' ⊂ S := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    obtain ⟨p,hp⟩ := hne a ha
    exact disjoint_left.mp (mem_filter.mp (h ha)).2 hp hp
  obtain ⟨R,hR,hd,hc⟩ := ih S' hsub (fun j hj => hne j (hsub.1 hj))
  have hsep (j : J) (hj : j ∈ R) : Disjoint (T j) (T a) := (mem_filter.mp (hR hj)).2
  refine ⟨insert a R,insert_subset ha (hR.trans hsub.1),?_,?_⟩
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with hj|hj
    · exact False.elim (hij hj.symm)
    · exact (hsep j hj).symm
    · subst j
      exact hsep i hi
    · exact hd hi hj hij
  · intro j hj
    by_cases h : Disjoint (T j) (T a)
    · obtain ⟨l,hl,hjl,hp⟩ := hc j (mem_filter.mpr ⟨hj,h⟩)
      exact ⟨l,mem_insert_of_mem hl,hjl,hp⟩
    · exact ⟨a,mem_insert_self _ _,hmax j hj,not_disjoint_iff.mp h⟩

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def entryMeanSquare (W : Finset M.MatrixEntry) (F : M.EntryKernel) : ℝ :=
  M.entryEnergy W F / W.card

theorem entryMeanSquare_nonneg (W : Finset M.MatrixEntry) (F : M.EntryKernel) :
    0 ≤ M.entryMeanSquare W F :=
  div_nonneg (M.entryEnergy_nonneg _ _) (Nat.cast_nonneg _)

/-- The chart and its enlargement share a ball. The proof uses a lower volume
bound only for the enlargement. -/
structure ChartEnlargement (side : ProductTileSide) (s : ℕ) (A c : ℝ)
    (Q W : Finset M.MatrixEntry) (g : M.Point ℝ) : Prop where
  chart : ∀ p ∈ Q, M.gaugeDist (M.matrixPoint side p) g ≤ A*s
  enlarged : ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ A*s
  volume : c*(s:ℝ)^M.homogeneousDimension ≤ W.card

def chartsMeetingBall (side : ProductTileSide) (s : J → ℕ) (Q : J → Finset M.MatrixEntry)
    (S : Finset J) (g : M.Point ℝ) (r : ℝ) : Finset J :=
  S.filter (fun j => s j ≤ r ∧ ∃ p ∈ Q j, M.gaugeDist (M.matrixPoint side p) g ≤ r)

structure ChartPacking (side : ProductTileSide) (s : J → ℕ) (Q : J → Finset M.MatrixEntry)
    (S : Finset J) (B : ℝ) (D : ℕ) : Prop where
  total : (∑ j ∈ S, ((Q j).card:ℝ)) ≤ B*(D:ℝ)^M.homogeneousDimension
  ball : ∀ (g : M.Point ℝ) (r : ℝ), 1 ≤ r →
    (∑ j ∈ M.chartsMeetingBall side s Q S g r, ((Q j).card:ℝ)) ≤ B*r^M.homogeneousDimension

theorem entryEnergy_cover (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.MatrixEntry) (F : M.EntryKernel) :
    M.entryEnergy W F ≤ ∑ i ∈ M.meetingTiles side hs W,
      M.entryEnergy (M.productTile side s i) F := by
  have hd : Set.PairwiseDisjoint (↑(M.meetingTiles side hs W) : Set M.ProductTileIndex)
      (M.productTile side s) := fun _ _ _ _ hij => M.productTile_disjoint side hs hij
  unfold entryEnergy
  rw [← sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro p hp
  obtain ⟨i,hi,_⟩ := M.productTile_partition side hs p.1 p.2
  exact mem_biUnion.mpr ⟨i,(M.mem_meetingTiles side hs W i).mpr ⟨p,hp,hi⟩,hi⟩

variable [M.AxisLaws]

def chartWitnessConstant (A c : ℝ) : ℝ :=
  M.windowPackingConstant M.productTileDiameter A / c

omit [M.AxisLaws] in
theorem chartWitnessConstant_nonneg {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    0 ≤ M.chartWitnessConstant A c :=
  div_nonneg (M.windowPackingConstant_nonneg M.productTileDiameter_nonneg hA) hc.le

/-- A chart above the threshold gives an actual tile carrying a comparable
pre-update mass, even if the chart mean is computed after the update. -/
theorem chartWitness (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (post : Bool)
    {A c ν : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hν : 0 < ν)
    {Q W : Finset M.MatrixEntry} {g : M.Point ℝ}
    (hQ : M.ChartEnlargement side (scale L K k) A c Q W g)
    (hmean : ν < M.entryMeanSquare W (M.truncateLevels side hL K F σ (k + post.toNat))) :
    ∃ i ∈ M.meetingTiles side (truncationScale_pos hL K k) W,
      ν*(scale L K k:ℝ)^M.homogeneousDimension ≤ M.chartWitnessConstant A c *
        M.entryEnergy (M.productTile side (scale L K k) i) (M.truncateLevels side hL K F σ k) := by
  let s := scale L K k
  let P := M.truncateLevels side hL K F σ
  let e := fun i => M.entryEnergy (M.productTile side s i) (P k)
  have hs : 0 < s := truncationScale_pos hL K k
  have hw : 0 < (W.card:ℝ) :=
    (mul_pos hc (pow_pos (Nat.cast_pos.mpr hs) _)).trans_le hQ.volume
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hw)
  obtain ⟨i,hi,_⟩ := M.productTile_partition side hs p.1 p.2
  let T := M.meetingTiles side hs W
  have ht : T.Nonempty := ⟨i,(M.mem_meetingTiles side hs W i).mpr ⟨p,hp,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image T e ht
  refine ⟨j,hj,?_⟩
  rw [chartWitnessConstant,div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  calc
    _ = ν * (c * (s:ℝ)^M.homogeneousDimension) := by dsimp [s]; ring
    _ ≤ ν * W.card := mul_le_mul_of_nonneg_left hQ.volume hν.le
    _ ≤ M.entryEnergy W (P (k + post.toNat)) := ((lt_div_iff₀ hw).mp hmean).le
    _ ≤ ∑ i ∈ T, M.entryEnergy (M.productTile side s i) (P (k + post.toNat)) :=
      M.entryEnergy_cover side hs W _
    _ ≤ ∑ _i ∈ T, e j := sum_le_sum fun l hl =>
      (M.truncateLevels_tile_energy side hL K F σ k l post).trans (hmax l hl)
    _ = (T.card:ℝ) * e j := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (M.meetingTiles_card side hs hA g W hQ.enlarged)
      (M.entryEnergy_nonneg _ _)

def packedChartRadius (A : ℝ) : ℝ :=
  max 1 (M.gaugeConstant * (M.gaugeConstant * (A+A) +
    M.gaugeConstant * (M.productTileDiameter + M.productTileRadius)))

omit [M.ProductLaws] [M.AxisLaws] in
theorem one_le_packedChartRadius (A : ℝ) : 1 ≤ M.packedChartRadius A := le_max_left _ _

theorem chart_near_selected (side : ProductTileSide) {s t : ℕ} (hs : 0 < s) (hst : s ≤ t)
    {A c : ℝ} (hA : 0 ≤ A) {Q W : Finset M.MatrixEntry} {g : M.Point ℝ}
    (hQ : M.ChartEnlargement side s A c Q W g) {i : M.ProductTileIndex}
    (hi : i ∈ M.meetingTiles side hs W) {l : M.ProductTileIndex}
    (hmeet : ∃ z ∈ M.productTile side s i, z ∈ M.productTile side t l) :
    ∀ p ∈ Q, M.gaugeDist (M.matrixPoint side p)
      (M.latticeReal (M.productTileAnchor side t l)) ≤ M.packedChartRadius A * t := by
  intro p hp
  obtain ⟨y,hy,hy'⟩ := (M.mem_meetingTiles side hs W i).mp hi
  obtain ⟨z,hz,hz'⟩ := hmeet
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hA' := mul_le_mul_of_nonneg_left hst' hA
  refine (M.gaugeDist_triangle _ (M.matrixPoint side y) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg t))
  rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ hG
  apply add_le_add
  · refine (M.gaugeDist_triangle _ g _).trans ?_
    rw [M.gaugeDist_symm g,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add ((hQ.chart p hp).trans hA') ((hQ.enlarged y hy).trans hA')) hG
  · refine (M.gaugeDist_triangle _ (M.matrixPoint side z) _).trans ?_
    rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((M.productTile_diameter side hs i hy' hz).trans
        (mul_le_mul_of_nonneg_left hst' M.productTileDiameter_nonneg))
      (M.productTile_point_bound side (hs.trans_le hst) l hz')) hG

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] {J : Type*}

omit [M.AxisLaws] in
private theorem sum_chart_cover (Q : J → Finset M.MatrixEntry) (T R : Finset J)
    (U : J → Finset J) (hc : ∀ j ∈ T, (Q j).Nonempty → ∃ l ∈ R, j ∈ U l) :
    (∑ j ∈ T, ((Q j).card:ℝ)) ≤ ∑ l ∈ R, ∑ j ∈ U l, ((Q j).card:ℝ) := by
  calc
    _ ≤ ∑ j ∈ T, ∑ l ∈ R, if j ∈ U l then ((Q j).card:ℝ) else 0 := by
      apply sum_le_sum
      intro j hj
      have hpos (l : J) (_ : l ∈ R) : 0 ≤ if j ∈ U l then ((Q j).card:ℝ) else 0 :=
        by split <;> positivity
      rcases (Q j).eq_empty_or_nonempty with hem|hne
      · simp [hem]
      · obtain ⟨l,hl,hjl⟩ := hc j hj hne
        simpa only [ite_eq_left hjl] using single_le_sum hpos hl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro l _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        fun _ _ _ => Nat.cast_nonneg _

private theorem chart_cover_bound (side : ProductTileSide) (s : J → ℕ)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ) (S : Finset J)
    {D : ℕ} {A B c : ℝ} (hA : 0 ≤ A) (hs : ∀ j, 0 < s j)
    (hpack : M.ChartPacking side s Q S B D)
    (hQ : ∀ j ∈ S, M.ChartEnlargement side (s j) A c (Q j) (W j) (g j))
    (T : Finset J) (hT : T ⊆ S) (i : J → M.ProductTileIndex)
    (hi : ∀ j ∈ T, i j ∈ M.meetingTiles side (hs j) (W j)) (R : Finset J)
    (hcov : ∀ j ∈ T, ∃ l ∈ R, s j ≤ s l ∧ ∃ p ∈ M.productTile side (s j) (i j),
      p ∈ M.productTile side (s l) (i l)) :
    (∑ j ∈ T, ((Q j).card:ℝ)) ≤ B*(M.packedChartRadius A)^M.homogeneousDimension *
      ∑ l ∈ R, (s l:ℝ)^M.homogeneousDimension := by
  let center := fun l => M.latticeReal (M.productTileAnchor side (s l) (i l))
  let radius := fun l => M.packedChartRadius A * s l
  let U := fun l => M.chartsMeetingBall side s Q S (center l) (radius l)
  have hr (l : J) : (s l:ℝ) ≤ radius l :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (M.one_le_packedChartRadius _)
  refine (M.sum_chart_cover Q T R U ?_).trans ?_
  · intro j hj hne
    obtain ⟨l,hl,hjl,hmeet⟩ := hcov j hj
    obtain ⟨p,hp⟩ := hne
    exact ⟨l,hl,mem_filter.mpr ⟨hT hj,(Nat.cast_le.mpr hjl).trans (hr l),p,hp,
      M.chart_near_selected side (hs j) hjl hA (hQ j (hT hj)) (hi j hj) hmeet p hp⟩⟩
  · rw [mul_sum]
    apply sum_le_sum
    intro l _
    have hsl : (1:ℝ) ≤ s l := by exact_mod_cast (show 1 ≤ s l from hs l)
    have hu := hpack.ball (center l) (radius l) (hsl.trans (hr l))
    unfold radius at hu
    rw [mul_pow,← mul_assoc] at hu
    exact hu

def packedTailConstant (A c : ℝ) : ℝ :=
  max 1 ((M.packedChartRadius A)^M.homogeneousDimension *
    (M.chartWitnessConstant A c * M.matrixBallConstant M.productTileRadius))

omit [M.ProductLaws] [M.AxisLaws] in
theorem one_le_packedTailConstant (A c : ℝ) : 1 ≤ M.packedTailConstant A c := le_max_left _ _

private theorem packed_tail_algebra {x y ν B V R C H : ℝ}
    (hν : 0 < ν) (hB : 0 ≤ B) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (htotal : x ≤ B*V) (hcover : x ≤ B*R*y) (hmass : ν*y ≤ C*(H*V)) :
    x ≤ max 1 (R*(C*H)) * B * V * min 1 ν⁻¹ := by
  have hmax : 1 ≤ max 1 (R*(C*H)) := le_max_left _ _
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one,← div_eq_mul_inv]
  apply le_min
  · rw [mul_assoc]
    exact htotal.trans (le_mul_of_one_le_left (mul_nonneg hB hV) hmax)
  · apply (le_div_iff₀ hν).mpr
    calc
      _ ≤ B*R*y*ν := mul_le_mul_of_nonneg_right hcover hν.le
      _ = B*R*(ν*y) := by ring
      _ ≤ B*R*(C*(H*V)) := mul_le_mul_of_nonneg_left hmass (mul_nonneg hB hR)
      _ = R*(C*H) * B * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hV

/-- The bound is uniform in the threshold, number of levels and choice of the
pre-update or post-update kernel on each chart. -/
theorem packedTileTail (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ : ℝ) (S : Finset J) (k : J → ℕ) (post : J → Bool)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ)
    {A B c ν : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hν : 0 < ν)
    (hk : ∀ j ∈ S, k j ≤ K)
    (hpack : M.ChartPacking side (fun j => scale L K (k j)) Q S B D)
    (hQ : ∀ j ∈ S, M.ChartEnlargement side (scale L K (k j)) A c (Q j) (W j) (g j)) :
    let P := M.truncateLevels side hL K F σ
    let p := fun j => M.entryMeanSquare (W j) (P (k j + (post j).toNat))
    (∑ j ∈ S.filter (fun j => ν < p j), ((Q j).card:ℝ)) ≤
      M.packedTailConstant A c * B * (D:ℝ)^M.homogeneousDimension * min 1 ν⁻¹ := by
  intro P p
  let T := S.filter (fun j => ν < p j)
  let s := fun j => scale L K (k j)
  have hs (j : J) : 0 < s j := truncationScale_pos hL K (k j)
  have hT : T ⊆ S := filter_subset _ _
  have hwit (j : J) (hj : j ∈ T) := M.chartWitness side hL K F σ (k j) (post j)
    hA hc hν (hQ j (hT hj)) (mem_filter.mp hj).2
  let : Nonempty M.ProductTileIndex := ⟨⟨0,0,1⟩⟩
  choose! i hi he using hwit
  let U := fun j => M.productTile side (s j) (i j)
  have hne (j : J) (hj : j ∈ T) : (U j).Nonempty := by
    obtain ⟨z,_,hz⟩ := (M.mem_meetingTiles side (hs j) (W j) _).mp (hi j hj)
    exact ⟨z,hz⟩
  obtain ⟨R,hR,hd,hcov⟩ := disjointTileSelection s U T hne
  have hcover := M.chart_cover_bound side s Q W g S hA hs hpack hQ T hT i hi R hcov
  have hmass :
      ν*(∑ l ∈ R, (s l:ℝ)^M.homogeneousDimension) ≤
        M.chartWitnessConstant A c * (M.matrixBallConstant M.productTileRadius *
          (D:ℝ)^M.homogeneousDimension) := by
    calc
      _ ≤ M.chartWitnessConstant A c * (∑ l ∈ R, M.entryEnergy (U l) (P (k l))) := by
        rw [mul_sum,mul_sum]
        exact sum_le_sum fun l hl => he l (hR hl)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (M.disjointTileEnergy_le side hL hD F hF hmax σ R k i (fun _ => false)
          (fun l hl => hk l (hT (hR hl))) hd) (M.chartWitnessConstant_nonneg hA hc)
  have htotal : (∑ j ∈ T, ((Q j).card:ℝ)) ≤ B * (D:ℝ)^M.homogeneousDimension :=
    (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.cast_nonneg _)).trans hpack.total
  exact packed_tail_algebra hν hB (by positivity)
    (pow_nonneg (zero_le_one.trans (M.one_le_packedChartRadius A)) _) htotal hcover hmass

/-- Packed families indexed by an arbitrary type, with packing tested on finite subfamilies. -/
theorem packedTileTail_tsum (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ : ℝ) (k : J → ℕ) (post : J → Bool)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ)
    {A B c ν : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hν : 0 < ν)
    (hk : ∀ j, k j ≤ K)
    (hpack : ∀ S, M.ChartPacking side (fun j => scale L K (k j)) Q S B D)
    (hQ : ∀ j, M.ChartEnlargement side (scale L K (k j)) A c (Q j) (W j) (g j)) :
    let P := M.truncateLevels side hL K F σ
    let p := fun j => M.entryMeanSquare (W j) (P (k j + (post j).toNat))
    let f := fun j => if ν < p j then ((Q j).card:ℝ) else 0
    Summable f ∧ (∑' j, f j) ≤
      M.packedTailConstant A c * B * (D:ℝ)^M.homogeneousDimension * min 1 ν⁻¹ := by
  intro P p f
  have hpos (j : J) : 0 ≤ f j := by unfold f; split <;> positivity
  have hb (S : Finset J) : (∑ j ∈ S, f j) ≤
      M.packedTailConstant A c * B * (D:ℝ)^M.homogeneousDimension * min 1 ν⁻¹ := by
    unfold f
    rw [← sum_filter]
    exact M.packedTileTail side hL hD F hF hmax σ S k post Q W g hA hB hc hν
      (fun j _ => hk j) (hpack S) (fun j _ => hQ j)
  exact ⟨summable_of_sum_le hpos hb,Real.tsum_le_of_sum_le hpos hb⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical

namespace NilpotentActions

variable {J : Type*}

private theorem dyadic_power_bound {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α)
    (N : ℕ) (hN : x ≤ 2^N) :
    1 + x^α ≤ 2 + ∑ k ∈ range N, if 2^k < x then ((2:ℝ)^α)^(k+1) else 0 := by
  induction N with
  | zero =>
    rw [pow_zero] at hN
    have h := Real.rpow_le_rpow hx hN hα.le
    rw [Real.one_rpow] at h
    rw [range_zero,sum_empty]
    linarith
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt x (2^n) with h|h
    · rw [ite_eq_right (not_lt.mpr h),add_zero]
      exact ih h
    · rw [ite_eq_left h]
      have he : x^α ≤ ((2:ℝ)^α)^(n+1) := by
        refine (Real.rpow_le_rpow hx hN hα.le).trans_eq ?_
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm ((n+1:ℕ):ℝ)]
      have hs : 0 ≤ ∑ k ∈ range n, if 2^k < x then ((2:ℝ)^α)^(k+1) else 0 :=
        sum_nonneg fun _ _ => by split <;> positivity
      linarith only [he,hs]

def dyadicMomentConstant (α C : ℝ) : ℝ :=
  2 + (2:ℝ)^α * C * (1 - (2:ℝ)^α/2)⁻¹

private theorem dyadic_ratio_lt_one {α : ℝ} (hα : α < 1) : (2:ℝ)^α/2 < 1 := by
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hα

theorem dyadicMomentConstant_pos {α C : ℝ} (hα : α < 1) (hC : 0 ≤ C) :
    0 < dyadicMomentConstant α C := by
  have h := sub_pos.mpr (dyadic_ratio_lt_one hα)
  unfold dyadicMomentConstant
  positivity

/-- A first-order tail estimate and a total mass bound give all moments below one.
The dyadic cutoff is chosen after fixing the finite family. -/
theorem dyadicMoment (w p : J → ℝ) (S : Finset J) {α C V : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hp : ∀ j ∈ S, 0 ≤ p j)
    (htotal : (∑ j ∈ S, w j) ≤ V)
    (htail : ∀ ν : ℝ, 0 < ν →
      (∑ j ∈ S.filter (fun j => ν < p j), w j) ≤ C*V*min 1 ν⁻¹) :
    (∑ j ∈ S, w j*(1 + (p j)^α)) ≤ dyadicMomentConstant α C * V := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (∑ j ∈ S, p j) (by norm_num : (1:ℝ) < 2)
  let a := (2:ℝ)^α
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hr : 0 ≤ a/2 := by positivity
  have hr' : a/2 < 1 := dyadic_ratio_lt_one hα'
  have hgeom : (∑ k ∈ range N, (a/2)^k) ≤ (1-a/2)⁻¹ :=
    ((summable_geometric_of_lt_one hr hr').sum_le_tsum _ (fun k _ => pow_nonneg hr k)).trans_eq
      (tsum_geometric_of_lt_one hr hr')
  calc
    _ ≤ ∑ j ∈ S, (2*w j + ∑ k ∈ range N,
          a^(k+1) * (if 2^k < p j then w j else 0)) := by
      apply sum_le_sum
      intro j hj
      have hjN := (single_le_sum hp hj).trans hN.le
      refine (mul_le_mul_of_nonneg_left (dyadic_power_bound (hp j hj) hα N hjN)
        (hw j hj)).trans_eq ?_
      rw [mul_add,mul_comm (w j) 2,mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by split <;> simp [a,mul_comm]
    _ = 2*(∑ j ∈ S, w j) + ∑ k ∈ range N, a^(k+1) *
          (∑ j ∈ S.filter (fun j => 2^k < p j), w j) := by
      rw [sum_add_distrib,← mul_sum,sum_comm]
      congr 1
      exact sum_congr rfl fun k _ => by rw [← mul_sum,← sum_filter]
    _ ≤ 2*V + ∑ k ∈ range N, a*C*V * (a/2)^k := by
      apply add_le_add (mul_le_mul_of_nonneg_left htotal (by norm_num))
      apply sum_le_sum
      intro k _
      have ht := (htail (2^k) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hC hV))
      refine (mul_le_mul_of_nonneg_left ht (pow_nonneg ha (k+1))).trans_eq ?_
      rw [pow_succ,div_pow,div_eq_mul_inv]
      ring
    _ ≤ 2*V + a*C*V*(1-a/2)⁻¹ := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = dyadicMomentConstant α C * V := by unfold dyadicMomentConstant a; ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

def packedMassConstant (A c α : ℝ) : ℝ :=
  dyadicMomentConstant α (M.packedTailConstant A c)

theorem packedMassConstant_pos (A c : ℝ) {α : ℝ} (hα : α < 1) :
    0 < M.packedMassConstant A c α :=
  dyadicMomentConstant_pos hα (zero_le_one.trans (M.one_le_packedTailConstant A c))

variable [M.ProductLaws] [M.AxisLaws]

/-- Lemma 6 of the manuscript. The constant depends only on the graded model,
the chart radius and enlargement volume constants, and the exponent. -/
theorem packedMass (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ : ℝ) (S : Finset J) (k : J → ℕ) (post : J → Bool)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ)
    {A B c α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α) (hα' : α < 1)
    (hk : ∀ j ∈ S, k j ≤ K)
    (hpack : M.ChartPacking side (fun j => scale L K (k j)) Q S B D)
    (hQ : ∀ j ∈ S, M.ChartEnlargement side (scale L K (k j)) A c (Q j) (W j) (g j)) :
    let P := M.truncateLevels side hL K F σ
    let p := fun j => M.entryMeanSquare (W j) (P (k j + (post j).toNat))
    (∑ j ∈ S, ((Q j).card:ℝ)*(1 + (p j)^α)) ≤
      M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension := by
  intro P p
  rw [mul_assoc]
  refine dyadicMoment (fun j => (Q j).card) p S hα hα'
    (zero_le_one.trans (M.one_le_packedTailConstant A c)) (by positivity)
    (fun j _ => Nat.cast_nonneg _) (fun j _ => M.entryMeanSquare_nonneg _ _) hpack.total ?_
  intro ν hν
  rw [← mul_assoc]
  exact M.packedTileTail side hL hD F hF hmax σ S k post Q W g hA hB hc hν hk hpack hQ

theorem packedMass_tsum (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ : ℝ) (k : J → ℕ) (post : J → Bool)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ)
    {A B c α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α) (hα' : α < 1)
    (hk : ∀ j, k j ≤ K)
    (hpack : ∀ S, M.ChartPacking side (fun j => scale L K (k j)) Q S B D)
    (hQ : ∀ j, M.ChartEnlargement side (scale L K (k j)) A c (Q j) (W j) (g j)) :
    let P := M.truncateLevels side hL K F σ
    let p := fun j => M.entryMeanSquare (W j) (P (k j + (post j).toNat))
    let f := fun j => ((Q j).card:ℝ)*(1 + (p j)^α)
    Summable f ∧ (∑' j, f j) ≤
      M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension := by
  intro P p f
  have hpos (j : J) : 0 ≤ f j :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one
      (Real.rpow_nonneg (M.entryMeanSquare_nonneg _ _) _))
  have hb (S : Finset J) : (∑ j ∈ S, f j) ≤
      M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension :=
    M.packedMass side hL hD F hF hmax σ S k post Q W g hA hB hc hα hα'
      (fun j _ => hk j) (hpack S) (fun j _ => hQ j)
  exact ⟨summable_of_sum_le hpos hb,Real.tsum_le_of_sum_le hpos hb⟩

/-- The two thresholds may use different pre-update and post-update choices. -/
theorem packedMass_two (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ τ : ℝ) (S : Finset J) (k : J → ℕ) (post₁ post₂ : J → Bool)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ)
    {A B c α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α) (hα' : α < 1)
    (hk : ∀ j ∈ S, k j ≤ K)
    (hpack : M.ChartPacking side (fun j => scale L K (k j)) Q S B D)
    (hQ : ∀ j ∈ S, M.ChartEnlargement side (scale L K (k j)) A c (Q j) (W j) (g j)) :
    let p := fun (t : ℝ) (post : J → Bool) j => M.entryMeanSquare (W j)
      (M.truncateLevels side hL K F t (k j + (post j).toNat))
    (∑ j ∈ S, ((Q j).card:ℝ)*(1 + (p σ post₁ j)^α + (p τ post₂ j)^α)) ≤
      2 * (M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension) := by
  intro p
  have hm (t : ℝ) (post : J → Bool) :
      (∑ j ∈ S, ((Q j).card:ℝ)*(1 + (p t post j)^α)) ≤
        M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension :=
    M.packedMass side hL hD F hF hmax t S k post Q W g hA hB hc hα hα' hk hpack hQ
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hm σ post₁) (hm τ post₂))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)

theorem packedMass_two_tsum (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) (σ τ : ℝ) (k : J → ℕ) (post₁ post₂ : J → Bool)
    (Q W : J → Finset M.MatrixEntry) (g : J → M.Point ℝ)
    {A B c α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α) (hα' : α < 1)
    (hk : ∀ j, k j ≤ K)
    (hpack : ∀ S, M.ChartPacking side (fun j => scale L K (k j)) Q S B D)
    (hQ : ∀ j, M.ChartEnlargement side (scale L K (k j)) A c (Q j) (W j) (g j)) :
    let p := fun (t : ℝ) (post : J → Bool) j => M.entryMeanSquare (W j)
      (M.truncateLevels side hL K F t (k j + (post j).toNat))
    let f := fun j => ((Q j).card:ℝ)*(1 + (p σ post₁ j)^α + (p τ post₂ j)^α)
    Summable f ∧ (∑' j, f j) ≤
      2 * (M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension) := by
  intro p f
  have hpos (j : J) : 0 ≤ f j := by
    have hp (t : ℝ) (post : J → Bool) : 0 ≤ (p t post j)^α :=
      Real.rpow_nonneg (M.entryMeanSquare_nonneg _ _) _
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (add_nonneg zero_le_one (hp σ post₁)) (hp τ post₂))
  have hb (S : Finset J) : (∑ j ∈ S, f j) ≤
      2 * (M.packedMassConstant A c α * B * (D:ℝ)^M.homogeneousDimension) :=
    M.packedMass_two side hL hD F hF hmax σ τ S k post₁ post₂ Q W g hA hB hc hα hα'
      (fun j _ => hk j) (hpack S) (fun j _ => hQ j)
  exact ⟨summable_of_sum_le hpos hb,Real.tsum_le_of_sum_le hpos hb⟩

end GradedModel
end NilpotentActions
end
