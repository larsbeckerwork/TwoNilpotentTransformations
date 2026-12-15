module

public import Nilpotent.Matrix.ExceptionalLines
public import Nilpotent.Maximal.FixedInput
public import Nilpotent.Quartic.NearbyRows

/-!
# Horizontal covariance
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)


/-- The weight is the absolute change of the test at the outer point. -/
def lineWeightedSum (K : ℕ) (W : ℕ → M.OriginChartIndex → M.IncidenceRow → ℕ → ℝ)
    (L : ℕ) :=
  ∑ j ∈ range K, ∑ b ∈ V (j+1),
    let k := j+1
    let t := scale L K k
    let a := γ.1+b.1.1*t
    ∑ r ∈ M.gridColumnRows γ L K k b, ∑ i ∈ range t, M.testDelta H k (a+i) r * W k b r i

include hL in
theorem lineWeightedSum_bound {J : ℝ}
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J)
    (W : ℕ → M.OriginChartIndex → M.IncidenceRow → ℕ → ℝ)
    (f : M.IncidenceRow → ℤ → ℝ) (hf : ∀ r x, 0 ≤ f r x)
    (hw : ∀ k b, (k,b) ∈ M.windowIndices K V →
      ∀ r ∈ M.gridColumnRows γ L K k b, ∀ i < scale L K k,
        let x := γ.1+b.1.1*scale L K k+i
        0 < M.testDelta H k x r → W k b r i ≤ f r x) :
    M.lineWeightedSum γ H V K W L ≤
      2*J*∑ r ∈ M.rawRows γ L K V, ∑ x ∈ (M.rawIntervals γ L K V).biUnion id, f r x := by
  refine le_trans ?_ (M.rawOuter_sum γ hL H V _ hf hv)
  refine sum_le_sum fun j hj => sum_le_sum fun b hb => ?_
  have hm := (M.mem_windowIndices K V (j+1,b)).mpr ⟨Nat.succ_pos _,mem_range.mp hj,hb⟩
  let t := scale L K (j+1)
  let a := γ.1+b.1.1*t
  have he : intGridInterval γ.1 t b.1.1 = Ico a (a+t) := by
    unfold intGridInterval a
    rw [add_mul,one_mul,add_assoc]
  rw [linePoints,sum_product,he]
  refine sum_le_sum fun r hr => ?_
  rw [sum_sample_interval]
  refine sum_le_sum fun i hi => ?_
  have hd : 0 ≤ M.testDelta H (j+1) (a+i) r := norm_nonneg _
  rcases hd.eq_or_lt with h|h
  · change M.testDelta H _ (a+i) r * _ ≤ M.testDelta H _ (a+i) r * _
    rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hw _ _ hm r hr i (mem_range.mp hi) h) hd

include hL in
theorem lineWeight_mass {J : ℝ} (hJ : 0 ≤ J) (Q : Finset M.MatrixEntry)
    (hs : ∀ k x r, 0 < M.testDelta H k x r → (r,x) ∈ Q)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) :
    M.lineWeightedSum γ H V K (fun _ _ _ _ => 1) L ≤ 2*J*Q.card := by
  let f : M.IncidenceRow → ℤ → ℝ := fun r x => if (r,x) ∈ Q then 1 else 0
  have hf : ∀ r x, 0 ≤ f r x := by intros; unfold f; split <;> norm_num
  refine (M.lineWeightedSum_bound γ hL H V hv _ f hf ?_).trans ?_
  · intro k b _ r _ i _ x hd
    simp [f, hs k x r hd]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_product']
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (fun p hp => (mem_filter.mp hp).2)

theorem lineWeight_energy {D J : ℝ} (hσ : 0 < σ) (hJ : 0 ≤ J)
    (h : ∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) :
    M.lineWeightedSum γ H V K (fun k b r i => ‖M.frozenLine γ hL B c₀ k b r i‖^2) L ≤
      2*J*((1+2*(⌈D⌉₊:ℝ))*((5/2)*M.variationConstant L*M.bandVolume N/σ)) := by
  refine (M.lineWeightedSum_bound γ hL H V hv _ (fun r x => (M.lineEnvelope hL B D r x:ℝ)^2)
    (fun r x => sq_nonneg _) ?_).trans (mul_le_mul_of_nonneg_left
      (M.lineEnvelope_sum hL B hσ D _ _) (by positivity))
  intro k b hi r hr i hi' _ _
  obtain ⟨hp,hk,_⟩ := (M.mem_windowIndices K V _).mp hi
  exact pow_le_pow_left₀ (norm_nonneg _) (M.frozenLine_le γ hL B c₀ hp hk (h _ hi) r hr i hi') _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

variable {J : Type*} [Fintype J]

open Matrix

def rowQuadratic (u : EuclideanSpace ℂ J) (D : Matrix J J ℂ) : ℝ :=
  (WithLp.ofLp u ⬝ᵥ D *ᵥ star (WithLp.ofLp u)).re

theorem rowQuadratic_covariance (u v : EuclideanSpace ℂ J) :
    rowQuadratic u (rowCovariance (WithLp.ofLp v)) = ‖inner ℂ u v‖^2 := by
  have he : rowCovariance (WithLp.ofLp v) *ᵥ star (WithLp.ofLp u) =
      inner ℂ u v • star (WithLp.ofLp v) := by
    rw [rowCovariance,vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct]
    ext j
    simp [mul_comm]
  rw [rowQuadratic,he,dotProduct_smul,smul_eq_mul,← EuclideanSpace.inner_eq_star_dotProduct,
    ← inner_conj_symm (𝕜 := ℂ) v u]
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem rowQuadratic_mean (u : EuclideanSpace ℂ J) (t : ℕ) (D : ℕ → Matrix J J ℂ) :
    rowQuadratic u ((t:ℝ)⁻¹ • ∑ j ∈ range t, D j) =
      (t:ℝ)⁻¹ * ∑ j ∈ range t, rowQuadratic u (D j) := by
  simp only [rowQuadratic,Matrix.smul_mulVec,Matrix.sum_mulVec,dotProduct_smul,
    dotProduct_sum,Complex.re_sum,Complex.smul_re,smul_eq_mul]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {J : Type*} [Fintype J]

def lineCovarianceMean (R : ℝ) (t : ℕ) (u : ℕ → EuclideanSpace ℂ J) :=
  (t:ℝ)⁻¹ • ∑ j ∈ range t, rowCovariance (WithLp.ofLp (clippedRow R (u j)))

theorem clippedInnerMean_le_quadratic {t : ℕ} (ht : 0 < t) (R : ℝ)
    (u : ℕ → EuclideanSpace ℂ J) (i : ℕ) :
    clippedInnerMean R t u i ≤ Real.sqrt (rowQuadratic (u i) (lineCovarianceMean R t u)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [clippedInnerMean,lineCovarianceMean,rowQuadratic_mean,mul_pow]
  simp only [rowQuadratic_covariance]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range t)
    (f := fun j => ‖inner ℂ (u i) (clippedRow R (u j))‖)
  rw [card_range] at hcs
  refine (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (t:ℝ)⁻¹^2)).trans_eq ?_
  field_simp

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)


def oldLineMean (R : ℝ) (k : ℕ) (b : M.OriginChartIndex) (r : M.IncidenceRow) :=
  let t := scale L K k
  let a := γ.1+b.1.1*t
  (t:ℝ)⁻¹ • ∑ j ∈ range t,
    M.covarianceField hL K B.data R k (M.referenceRow (a+j) r,c₀ k b)

theorem oldLineMean_eq (R : ℝ) (k : ℕ) (b : M.OriginChartIndex) (r : M.IncidenceRow) :
    M.oldLineMean γ hL B c₀ R k b r =
      lineCovarianceMean R (scale L K k) (M.frozenLine γ hL B c₀ k b r) := rfl

/-- The first vector is never clipped. The two bounds charge only
the physical point where the test changes. -/
theorem lineCovariance {D J : ℝ} (hσ : 0 < σ) (hJ : 0 ≤ J)
    (Q : Finset M.MatrixEntry) (hs : ∀ k x r, 0 < M.testDelta H k x r → (r,x) ∈ Q)
    (h : ∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J)
    (R : ℝ) :
    (∀ k b r i, clippedInnerMean R (scale L K k) (M.frozenLine γ hL B c₀ k b r) i ≤
      Real.sqrt (rowQuadratic (M.frozenLine γ hL B c₀ k b r i)
        (M.oldLineMean γ hL B c₀ R k b r))) ∧
    M.lineWeightedSum γ H V K (fun _ _ _ _ => 1) L ≤ 2*J*Q.card ∧
    M.lineWeightedSum γ H V K (fun k b r i => ‖M.frozenLine γ hL B c₀ k b r i‖^2) L ≤
      2*J*((1+2*(⌈D⌉₊:ℝ))*((5/2)*M.variationConstant L*M.bandVolume N/σ)) := by
  refine ⟨?_,M.lineWeight_mass γ hL H V hJ Q hs hv,M.lineWeight_energy γ hL B H V c₀ hσ hJ h hv⟩
  intro k b r i
  rw [oldLineMean_eq]
  exact clippedInnerMean_le_quadratic (truncationScale_pos hL K k) R _ i

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem sample_reference (x : ℤ) (r : M.IncidenceRow) :
    M.sampleMap (x,r) = M.yAxis r.1 * M.xAxis x * (M.referenceRow x r).2.val := by
  let p := (x,r.1)
  let u := (M.verticalShift p).symm r.2
  have h : M.rowYX (p,u) = M.rowXY (p,M.verticalShift p u) := by
    apply M.rowXY.symm.injective
    rw [M.rowXY.symm_apply_apply]
    apply Prod.ext
    · have hh : M.horizontalHom (M.yAxis p.2*M.xAxis p.1*u.val) = ofAdd p := by
        rw [map_mul,map_mul,M.horizontalHom_yAxis,M.horizontalHom_xAxis,u.property,mul_one,← ofAdd_add]
        simp [p]
      exact congrArg Multiplicative.toAdd hh
    · exact M.row_switch_eq_verticalShift p u
  unfold u at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem reference_horizontal (x x' z : ℤ) (r : M.IncidenceRow) :
    M.productTilePoint .P (M.referenceRow x' r,z) =
      M.horizontalPoint (x'-x) (-x'-r.1-z) * M.sampleMap (x,r) := by
  have h : M.xAxis (x'-x) * M.sampleMap (x,r) = M.sampleMap (x',r) := by
    change M.xAxis _ * (M.xAxis x * M.yAxis r.1 * r.2.val) =
      M.xAxis x' * M.yAxis r.1 * r.2.val
    rw [← mul_assoc,← mul_assoc,← M.xAxis_add,sub_add_cancel]
  rw [horizontalPoint,mul_assoc,h,sample_reference]
  change M.yAxis (-x'-z) * M.xAxis x' * (M.referenceRow x' r).2.val = _
  rw [← mul_assoc,← mul_assoc,← M.yAxis_add,show -x'-r.1-z+r.1 = -x'-z by ring]

variable {J : Type*} [Fintype J] {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (D : ℕ → M.FactorData J)

theorem covariance_on_column (R : ℝ) (k : ℕ) (r : M.IncidenceRow) (c z : ℤ)
    (hz : z ∈ tileInterval (scale L K (k-1)) (c/(scale L K (k-1):ℤ))) :
    M.covarianceField hL K D R k (r,z) = M.covarianceField hL K D R k (r,c) := by
  have ht := truncationScale_pos hL K (k-1)
  have he : M.productTileAddress .P ht r z = M.productTileAddress .P ht r c := by
    obtain ⟨hr,hc⟩ := mem_product.mp (M.address_mem .P ht r c)
    apply (M.mem_productTile_iff_address .P ht _ _ _).mp
    exact mem_product.mpr ⟨hr,tileInterval_nested (dvd_refl _)
      ((mem_tileInterval_iff ht c _).mpr rfl) hc hz⟩
  simp only [covarianceField,listAtU,levelAddress,he]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel

def columnShift (a x y : ℤ) (p : ℕ × ℤ) : ℤ × ℤ :=
  (a+p.1-x,-(a+p.1)-y-p.2)

theorem columnShift_injective (a x y : ℤ) : Function.Injective (columnShift a x y) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  simp only [columnShift,Prod.mk.injEq] at he ⊢
  omega

theorem columnShift_bound {L t s : ℕ} {D Λ : ℝ} (hs : 0 < s) (hs' : s ≤ L*t)
    (hd : 0 ≤ D) (hl : 1 ≤ Λ) (hΛ : (D+2)*L ≤ Λ) {a x y c : ℤ}
    (hx : x ∈ Ico a (a+t))
    (hc : ∀ w ∈ Ico a (a+t), |(c:ℝ)+w+y| ≤ D*s)
    (p : ℕ × ℤ) (hp : p ∈ range t ×ˢ tileInterval s (c/(s:ℤ))) :
    |((columnShift a x y p).1:ℝ)| ≤ Λ*t ∧ |((columnShift a x y p).2:ℝ)| ≤ Λ*t := by
  obtain ⟨hi,hz⟩ := mem_product.mp hp
  have hi' := mem_range.mp hi
  have hw : a+p.1 ∈ Ico a (a+t) := mem_Ico.mpr (by omega)
  have hdif : |((p.2:ℝ)-c)| ≤ s := by
    have hc' := (mem_tileInterval_iff hs c _).mpr (rfl : c/(s:ℤ) = _)
    rw [tileInterval,mem_Ico,add_mul,one_mul] at hz hc'
    have h : |p.2-c| ≤ (s:ℤ) := abs_le.mpr (by omega)
    exact_mod_cast h
  constructor
  · have h : |a+(p.1:ℤ)-x| ≤ t := by
      rw [mem_Ico] at hx hw
      exact abs_le.mpr (by omega)
    refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg t) hl)
    unfold columnShift
    exact_mod_cast h
  · have he : ((columnShift a x y p).2:ℝ) = -(((c:ℝ)+((a+p.1:ℤ):ℝ)+y)+(p.2-c)) := by
      simp only [columnShift]
      push_cast
      ring
    rw [he,abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add (hc _ hw) hdif).trans ?_)
    have hs'' : (s:ℝ) ≤ L*(t:ℝ) := by exact_mod_cast hs'
    calc
      _ ≤ (D+2)*s := by linarith [Nat.cast_nonneg (α := ℝ) s]
      _ ≤ (D+2)*(L*t) := mul_le_mul_of_nonneg_left hs'' (by positivity)
      _ ≤ Λ*t := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hΛ (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)


def oldCovarianceShift (R : ℝ) (k : ℕ) (g : M.Point ℤ) (p : ℤ × ℤ) :=
  M.covarianceField hL K B.data R k
    ((M.productTilePoint .P).symm (M.horizontalPoint p.1 p.2 * g))

set_option maxHeartbeats 800000 in
theorem spreadColumn (R : ℝ) (k : ℕ) (b : M.OriginChartIndex)
    (r : M.IncidenceRow) (x : ℤ) :
    let t := scale L K k
    let s := scale L K (k-1)
    let a := γ.1+b.1.1*t
    M.oldLineMean γ hL B c₀ R k b r =
      ((t:ℝ)*s)⁻¹ • ∑ p ∈ range t ×ˢ tileInterval s (c₀ k b/(s:ℤ)),
        M.oldCovarianceShift hL B R k (M.sampleMap (x,r)) (columnShift a x r.1 p) := by
  intro t s a
  let F := fun j : ℕ => M.covarianceField hL K B.data R k (M.referenceRow (a+j) r,c₀ k b)
  have hh (j : ℕ) :
      (∑ z ∈ tileInterval s (c₀ k b/(s:ℤ)),
        M.oldCovarianceShift hL B R k (M.sampleMap (x,r)) (columnShift a x r.1 (j,z))) =
      (s:ℝ) • F j := by
    refine (sum_congr rfl (g := fun _ => F j) (fun z hz => ?_)).trans ?_
    · simp only [columnShift,oldCovarianceShift,← M.reference_horizontal,Equiv.symm_apply_apply]
      exact M.covariance_on_column hL K B.data R k _ _ _ hz
    · rw [sum_const,tileInterval_card,Nat.cast_smul_eq_nsmul]
  rw [sum_product]
  simp_rw [hh]
  rw [← Finset.smul_sum,smul_smul]
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (truncationScale_pos hL _ _)
  rw [show ((t:ℝ)*s)⁻¹*s = (t:ℝ)⁻¹ by rw [mul_inv, mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel

theorem horizontalMass_upper (ψ : ℝ → ℝ) {A T U : ℝ} (ha : 1 ≤ A) (ht : 1 ≤ T)
    (hu : 0 ≤ U) (hψ : ∀ x, ψ x ≤ U) :
    sampledHorizontalMass ψ A T ≤ (2*A+1)*T*U := by
  have hf : (0:ℤ) ≤ ⌊A*T⌋ := Int.floor_nonneg.mpr (by have := ha; have := ht; positivity)
  refine (sum_le_sum (s := Icc (-⌊A*T⌋) ⌊A*T⌋) (fun i _ => hψ (i/T))).trans ?_
  rw [sum_const,nsmul_eq_mul,Int.card_Icc]
  refine mul_le_mul_of_nonneg_right ?_ hu
  rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (A*T)]

variable {J : Type*} [Fintype J]

theorem matrix_scale_le {a b : ℝ} {P Q : Matrix J J ℂ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hp : 0 ≤ P) (hpq : P ≤ Q) :
    a • P ≤ b • Q := by
  have hv := ((sub_nonneg.mpr hpq).posSemidef.smul ha).nonneg
  have hw := (((hp.trans hpq).posSemidef).smul (sub_nonneg.mpr hab)).nonneg
  rw [smul_sub,sub_nonneg] at hv
  rw [sub_smul,sub_nonneg] at hw
  exact hv.trans hw

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel

variable {J : Type*} [Fintype J] {α : Type*}

def horizontalSquare (A T : ℝ) :=
  Icc (-⌊A*T⌋) ⌊A*T⌋ ×ˢ Icc (-⌊A*T⌋) ⌊A*T⌋

def horizontalMatrixAverage (ψ : ℝ → ℝ) (A T : ℝ) (F : ℤ × ℤ → Matrix J J ℂ) :=
  ((sampledHorizontalMass ψ A T)^2)⁻¹ • ∑ p ∈ horizontalSquare A T,
    (ψ (p.1/T)*ψ (p.2/T)) • F p

theorem mem_horizontalSquare {A T : ℝ} (ha : 1 ≤ A) (ht : 0 < T)
    {p : ℤ × ℤ} (hp : |(p.1:ℝ)| ≤ T ∧ |(p.2:ℝ)| ≤ T) : p ∈ horizontalSquare A T := by
  have h (z : ℤ) (hz : |(z:ℝ)| ≤ T) : z ∈ Icc (-⌊A*T⌋) ⌊A*T⌋ := by
    rw [mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg]
    exact abs_le.mp (hz.trans (le_mul_of_one_le_left ht.le ha)) |>.imp
      (fun hl => neg_le.mp hl) id
  exact mem_product.mpr ⟨h _ hp.1,h _ hp.2⟩

set_option maxHeartbeats 800000 in
theorem horizontal_average_domination (ψ : ℝ → ℝ) {A Λ U t s : ℝ}
    (ha : 1 ≤ A) (hl : 1 ≤ Λ) (hu : 0 ≤ U) (ht : 1 ≤ t) (hs : t ≤ s)
    (hp : ∀ x, 0 ≤ ψ x) (hb : ∀ x, ψ x ≤ U) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (S : Finset α) (f : α → ℤ × ℤ) (hf : Set.InjOn f S)
    (hm : ∀ x ∈ S, |((f x).1:ℝ)| ≤ Λ*t ∧ |((f x).2:ℝ)| ≤ Λ*t)
    (F : ℤ × ℤ → Matrix J J ℂ) (hF : ∀ p, (F p).PosSemidef) :
    (t*s)⁻¹ • (∑ x ∈ S, F (f x)) ≤
      ((2*A+1)*Λ*U)^2 • horizontalMatrixAverage ψ A (Λ*t) F := by
  let T := Λ*t
  have ht' : 1 ≤ T := one_le_mul_of_one_le_of_one_le hl ht
  have hT : 0 < T := zero_lt_one.trans_le ht'
  let G := fun p : ℤ × ℤ => (ψ (p.1/T)*ψ (p.2/T)) • F p
  have hge : (∑ x ∈ S, F (f x)) ≤ ∑ p ∈ horizontalSquare A T, G p := by
    have hsub : S.image f ⊆ horizontalSquare A T := by
      intro p h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_horizontalSquare ha hT (hm x hx)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f := G) hsub
      (fun p _ _ => ((hF p).smul (mul_nonneg (hp _) (hp _))).nonneg))
    rw [sum_image hf]
    refine sum_congr rfl fun x hx => ?_
    have h (z : ℤ) (hz : |(z:ℝ)| ≤ T) : ψ (z/T) = 1 :=
      h1 _ (by rw [abs_div,abs_of_pos hT]; exact (div_le_one hT).mpr hz)
    unfold G
    rw [h _ (hm x hx).1,h _ (hm x hx).2,mul_one,one_smul]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs0 : 0 < s := ht0.trans_le hs
  have hmass := sampledHorizontalMass_pos ψ (zero_le_one.trans ha) hT.le hp (h1 _ (by simp))
  rw [horizontalMatrixAverage,smul_smul]
  refine matrix_scale_le (by positivity) ?_ (sum_nonneg fun x _ => (hF _).nonneg) hge
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),mul_comm _ (t*s),
    ← mul_div_assoc,one_le_div (by positivity)]
  have hupper := horizontalMass_upper ψ ha ht' hu hb
  refine (pow_le_pow_left₀ hmass.le hupper 2).trans ?_
  unfold T
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ht0.le)
    (sq_nonneg ((2*A+1)*Λ*U)) using 1 <;> ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)


/-- The enlargement can be any real number above the indicated
threshold. A dyadic enlargement is used for the maximal estimate. -/
theorem lineLeHorizontal (ψ : ℝ → ℝ) {A Λ U D : ℝ}
    (ha : 1 ≤ A) (hl : 1 ≤ Λ) (hu : 0 ≤ U) (hd : 0 ≤ D) (hΛ : (D+2)*L ≤ Λ)
    (hp : ∀ x, 0 ≤ ψ x) (hb : ∀ x, ψ x ≤ U) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (R : ℝ) {k : ℕ} (hk : k ≤ K) {b : M.OriginChartIndex}
    (hc : M.LineOffset γ c₀ L K D (k,b)) (r : M.IncidenceRow)
    (hr : r ∈ M.gridColumnRows γ L K k b) (x : ℤ)
    (hx : x ∈ Ico (γ.1+b.1.1*scale L K k) (γ.1+b.1.1*scale L K k+scale L K k)) :
    M.oldLineMean γ hL B c₀ R k b r ≤ ((2*A+1)*Λ*U)^2 •
      horizontalMatrixAverage ψ A (Λ*scale L K k)
        (M.oldCovarianceShift hL B R k (M.sampleMap (x,r))) := by
  let t := scale L K k
  let s := scale L K (k-1)
  let a := γ.1+b.1.1*t
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t from truncationScale_pos hL K k)
  have hts : (t:ℝ) ≤ s := by
    have h : t ∣ s := pow_dvd_pow L (by omega : K+1-k ≤ K+1-(k-1))
    exact_mod_cast Nat.le_of_dvd (truncationScale_pos hL K (k-1)) h
  rw [M.spreadColumn γ hL B c₀ R k b r x]
  refine horizontal_average_domination ψ ha hl hu ht hts hp hb h1 _
    (columnShift a x r.1) (columnShift_injective _ _ _).injOn ?_ _ ?_
  · exact columnShift_bound (truncationScale_pos hL K (k-1)) (scale_prev_le hL hk)
      hd hl hΛ hx (fun w hw => hc w hw r hr)
  · intro p
    exact M.covarianceField_pos hL K B.data R k _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {J : Type*} [Fintype J]

def matrixKernelAt (k : (M.Index → ℤ) → ℂ) (F : M.Point ℤ → Matrix J J ℂ) (g : M.Point ℤ) :=
  ∑' a : M.Point ℤ, k a.coord • F (a*g)

theorem matrixKernelAt_sum (k : (M.Index → ℤ) → ℂ) (F : M.Point ℤ → Matrix J J ℂ)
    (X : Finset (M.Point ℤ)) (hf : ∀ y ∉ X, F y = 0) (g : M.Point ℤ) :
    M.matrixKernelAt k F g = ∑ y ∈ X, k (y*g⁻¹).coord • F y := by
  rw [matrixKernelAt,← (Equiv.mulRight g⁻¹).tsum_eq]
  simp only [Equiv.coe_mulRight,inv_mul_cancel_right]
  exact tsum_eq_sum fun y hy => by rw [hf y hy,smul_zero]

theorem matrixKernelAt_sub (k l : (M.Index → ℤ) → ℂ) (F : M.Point ℤ → Matrix J J ℂ)
    (X : Finset (M.Point ℤ)) (hf : ∀ y ∉ X, F y = 0) (g : M.Point ℤ) :
    M.matrixKernelAt (fun a => k a-l a) F g = M.matrixKernelAt k F g - M.matrixKernelAt l F g := by
  simp only [M.matrixKernelAt_sum _ F X hf g,sub_smul,sum_sub_distrib]

variable [M.AxisLaws] [M.BracketLaws]

theorem horizontalMatrix_kernel (ψ : ℝ → ℝ) {A T : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hp : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (F : M.Point ℤ → Matrix J J ℂ)
    (X : Finset (M.Point ℤ)) (hf : ∀ y ∉ X, F y = 0) (g : M.Point ℤ) :
    horizontalMatrixAverage ψ A T (fun p => F (M.horizontalPoint p.1 p.2 * g)) =
      M.matrixKernelAt (M.horizontalStepKernel ψ A T) F g := by
  rw [M.matrixKernelAt_sum _ F X hf g]
  ext i j
  let f : M.LatticeL2 := ⟨fun y => F y i j,M.mem_lattice_of_summable
    (summable_of_ne_finset_zero (s := X) (fun y hy => by simp [hf y hy]))⟩
  have hf' : ∀ y ∉ X, f y = 0 := fun y hy => by change F y i j = 0; rw [hf y hy]; rfl
  have h := M.horizontalStepKernel_apply ψ ha ht hp h0 f g
  rw [M.countSample_apply_finset _ _ X f hf' g] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Eq.trans ?_ h.symm
  simp only [horizontalMatrixAverage,horizontalSquare,sum_product,Matrix.smul_apply,
    Matrix.sum_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_mul,sampledHorizontalAverage,div_eq_inv_mul]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]


variable {J : Type*} [Fintype J] [DecidableEq J]

theorem matrixKernelAt_entries (w : (M.Index → ℤ) → ℂ) (F : M.MatrixEntry → Matrix J J ℂ)
    (S : Finset M.MatrixEntry) (hf : ∀ y ∉ S, F y = 0) (g : M.Point ℤ) :
    M.matrixKernelAt w (fun z => F ((M.productTilePoint .P).symm z)) g =
      ∑ p ∈ S, w (M.productTilePoint .P p*g⁻¹).coord • F p := by
  let e := M.productTilePoint .P
  have hh (y) (hy : y ∉ S.map e.toEmbedding) : F (e.symm y) = 0 := by
    exact hf _ fun h => hy (mem_map.mpr ⟨_,h,e.apply_symm_apply y⟩)
  rw [M.matrixKernelAt_sum w _ _ hh g,sum_map]
  simp only [Equiv.toEmbedding_apply,e,Equiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
theorem matrixKernelAt_cover (w : (M.Index → ℤ) → ℂ) (F : M.MatrixEntry → Matrix J J ℂ)
    (S : Finset M.MatrixEntry) (hf : ∀ y ∉ S, F y = 0) (g : M.Point ℤ)
    {s : ℕ} (hs : 0 < s) {a U : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ U)
    (hw : ∀ z : M.Point ℤ, w z.coord ≠ 0 → M.latticeGauge z ≤ a*s)
    (hc : ∀ i, ‖∑ p ∈ M.productTile .P s i,
      w (M.productTilePoint .P p*g⁻¹).coord • F p‖ ≤ U) :
    ‖M.matrixKernelAt w (fun z => F ((M.productTilePoint .P).symm z)) g‖ ≤
      M.windowPackingConstant M.productTileDiameter a * U := by
  let f := fun p => w (M.productTilePoint .P p*g⁻¹).coord • F p
  let W := S.filter (fun p => w (M.productTilePoint .P p*g⁻¹).coord ≠ 0)
  let I := M.meetingTiles .P hs W
  have hz (p) (hp : p ∉ W) : f p = 0 := by
    unfold f
    by_cases he : p ∈ S
    · have h : w (M.productTilePoint .P p*g⁻¹).coord = 0 :=
        Classical.byContradiction (fun h => hp (mem_filter.mpr ⟨he,h⟩))
      rw [h,zero_smul]
    · rw [hf p he,smul_zero]
  have hw' : (I.card:ℝ) ≤ M.windowPackingConstant M.productTileDiameter a := by
    refine M.meetingTiles_card .P hs ha (M.latticeReal g) W fun p hp => ?_
    rw [matrixPoint,M.gaugeDist_latticeReal]
    exact hw _ (mem_filter.mp hp).2
  have hsub : W ⊆ I.biUnion (M.productTile .P s) := by
    rintro ⟨r,z⟩ hp
    refine mem_biUnion.mpr ⟨_,?_,(M.mem_productTile_iff_address .P hs _ r z).mpr rfl⟩
    exact mem_image.mpr ⟨_,hp,rfl⟩
  have hd : (I:Set M.ProductTileIndex).PairwiseDisjoint (M.productTile .P s) :=
    fun _ _ _ _ h => M.productTile_disjoint .P hs h
  rw [M.matrixKernelAt_entries w F S hf g,← sum_subset (show W ⊆ S from filter_subset _ _) (f := f)
    (fun p _ hp => hz p hp),sum_subset hsub (fun p _ hp => hz p hp),sum_biUnion hd]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hc i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hw' hu

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]

/-- A complex coefficient and a clipping factor on each row can both
be absorbed into the diagonal between Uᴴ and U. -/
theorem covariance_diagonal (U : Matrix X J ℂ) (w : X → ℂ) :
    (∑ x, w x • rowCovariance (U x)) = Uᴴ * Matrix.diagonal w * U := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,rowCovariance_apply,
    Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  refine sum_congr rfl fun x _ => ?_
  ring

theorem clipped_diagonal_bound (U : Matrix X J ℂ) (w : X → ℂ) (R : ℝ)
    {A : ℝ} (ha : 0 ≤ A) (hw : ∀ x, ‖w x‖ ≤ A) :
    ‖∑ x, w x • rowCovariance (clipCoeff R (U x))‖ ≤ A*tileCountingNorm U^2 := by
  choose a ha₀ ha₁ he using fun x => clipCoeff_factor R (U x)
  let b : X → ℂ := fun x => w x*(a x:ℂ)^2
  have hb : ‖Matrix.diagonal b‖ ≤ A := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg ha).mpr fun x => ?_
    unfold b
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (ha₀ x)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (ha₀ x) (ha₁ x))).trans (hw x)
  have hrow (x : X) : w x • rowCovariance (clipCoeff R (U x)) = b x • rowCovariance (U x) := by
    ext i j
    simp only [he,rowCovariance_apply,b,Matrix.smul_apply,Pi.smul_apply,Complex.real_smul,
      smul_eq_mul,star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  simp_rw [hrow]
  rw [covariance_diagonal]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  change ‖U‖*A*‖U‖ = A*‖U‖^2
  ring

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)


set_option maxHeartbeats 900000 in
theorem covarianceTile_bound (hσ : 0 ≤ σ) (R : ℝ) {k : ℕ} (hk : k ≤ K)
    (i : M.ProductTileIndex) (w : M.MatrixEntry → ℂ) {A : ℝ} (ha : 0 ≤ A)
    (hw : ∀ p, ‖w p‖ ≤ A) :
    let s := scale L K (k-1)
    ‖∑ p ∈ M.productTile .P s i, w p • M.covarianceField hL K B.data R k p‖ ≤
      A*(s:ℝ)^M.homogeneousDimension*(126*σ) := by
  intro s
  let X := M.productTileRows .P s i
  let U := M.tileListU .P L K (k-1) i (B.data k)
  have hU : tileCountingNorm U^2 ≤ (s:ℝ)^M.rowDimension*(126*σ) :=
    (M.run_countingNorm .P hL K _ B.data B.run hσ (show k ≤ K+1 by omega) i).1
  have hv : (s:ℝ)^M.homogeneousDimension = (s:ℝ)^M.rowDimension*s := by
    have h := M.productTile_card .P s i
    rw [productTile,card_product,M.productTileRows_card,tileInterval_card] at h
    exact_mod_cast h.symm
  rw [productTile,sum_product,sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ tileInterval s i.col, A*((s:ℝ)^M.rowDimension*(126*σ)) := by
      refine sum_le_sum fun z hz => ?_
      rw [← sum_attach,← univ_eq_attach]
      refine le_trans ?_ ((clipped_diagonal_bound U (fun r => w (r.val,z)) R ha
        (fun r => hw _)).trans (mul_le_mul_of_nonneg_left hU ha))
      apply le_of_eq
      refine congrArg norm (sum_congr rfl (fun r _ => ?_))
      have haddr : M.levelAddress .P hL K (k-1) (r.val,z) = i :=
        (M.mem_productTile_iff_address .P (truncationScale_pos hL K (k-1)) i _ _).mp
          (mem_product.mpr ⟨r.property,hz⟩)
      simp only [covarianceField,listAtU,haddr]
      rfl
    _ = _ := by rw [sum_const,tileInterval_card,nsmul_eq_mul,hv]; ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def covarianceOnGroup (R : ℝ) (k : ℕ) (g : M.Point ℤ) :=
  M.covarianceField hL K B.data R k ((M.productTilePoint .P).symm g)

theorem covarianceOnGroup_off (R : ℝ) (k : ℕ) :
    ∀ g ∉ (M.activePoints .P hL K (M.matrixBox N) k).map (M.productTilePoint .P).toEmbedding,
      M.covarianceOnGroup hL B R k g = 0 := by
  intro g hg
  exact M.covarianceField_off B.run R
    (fun he => hg (mem_map.mpr ⟨_,he,(M.productTilePoint .P).apply_symm_apply g⟩))

set_option maxHeartbeats 800000 in
theorem covarianceLow_bound (hσ : 0 ≤ σ) (R : ℝ) {k : ℕ} (hk : k ≤ K)
    (w : (M.Index → ℤ) → ℂ) {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (hsupp : ∀ z : M.Point ℤ, w z.coord ≠ 0 → M.latticeGauge z ≤ a*scale L K k)
    (hw : ∀ z, ‖w z‖ ≤ C/(scale L K k:ℝ)^M.homogeneousDimension) (g : M.Point ℤ) :
    ‖M.matrixKernelAt w (M.covarianceOnGroup hL B R k) g‖ ≤
      M.windowPackingConstant M.productTileDiameter a *
        (C*(L:ℝ)^M.homogeneousDimension*(126*σ)) := by
  let s := scale L K (k-1)
  let t := scale L K k
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr (truncationScale_pos hL K k)
  have hs := truncationScale_pos hL K (k-1)
  have hts : (t:ℝ) ≤ s := by
    have h : t ∣ s := pow_dvd_pow L (by omega : K+1-k ≤ K+1-(k-1))
    exact_mod_cast Nat.le_of_dvd hs h
  have hst : (s:ℝ) ≤ L*(t:ℝ) := by exact_mod_cast scale_prev_le hL hk
  refine M.matrixKernelAt_cover w (M.covarianceField hL K B.data R k) _
    (fun p hp => M.covarianceField_off B.run R hp) g hs ha (by positivity)
    (fun z hz => (hsupp z hz).trans (mul_le_mul_of_nonneg_left hts ha)) ?_
  intro i
  refine (M.covarianceTile_bound hL B hσ R hk i
    (fun p => w (M.productTilePoint .P p*g⁻¹).coord) (by positivity) (fun p => hw _)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hst _)
    (by positivity : 0 ≤ C/(t:ℝ)^M.homogeneousDimension)).trans_eq ?_
  rw [mul_pow]
  field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
section Geometry
variable {ℓ L K k : ℕ}

def markDepth (ℓ K k : ℕ) := ℓ * (K+1-k)

theorem markDepth_scale (hbase : L = 2^ℓ) (K k : ℕ) :
    2 ^ markDepth ℓ K k = scale L K k := by
  rw [scale,markDepth,pow_mul,hbase]

def markCell (ℓ K k : ℕ) (c : M.Point ℤ) : Finset M.MatrixEntry :=
  (M.latticeCellFinset (markDepth ℓ K k) c).map (M.productTilePoint .P).symm.toEmbedding

def markAddress (ℓ K k : ℕ) (p : M.MatrixEntry) : M.Point ℤ :=
  M.digitAddress (markDepth ℓ K k) (M.productTilePoint .P p)

theorem mem_markCell (ℓ K k : ℕ) (p : M.MatrixEntry) (c : M.Point ℤ) :
    p ∈ M.markCell ℓ K k c ↔ M.markAddress ℓ K k p = c := by
  rw [markCell,markAddress,M.digitAddress_eq_iff,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply,M.mem_latticeCellFinset] using hx
  · exact fun h => ⟨_,(M.mem_latticeCellFinset _ _ _).mpr h,
      (M.productTilePoint .P).symm_apply_apply _⟩

theorem markCell_card (hbase : L = 2^ℓ) (K k : ℕ) (c : M.Point ℤ) :
    (M.markCell ℓ K k c).card = (scale L K k)^M.homogeneousDimension := by
  rw [markCell,card_map,M.card_latticeCellFinset,markDepth_scale hbase]

theorem markAddress_ancestor {i : ℕ} (hi : i ≤ k) {p q : M.MatrixEntry}
    (hpq : M.markAddress ℓ K k p = M.markAddress ℓ K k q) :
    M.markAddress ℓ K i p = M.markAddress ℓ K i q := by
  have hd : markDepth ℓ K k ≤ markDepth ℓ K i :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hi _)
  have hp : M.productTilePoint .P p ∈ M.digitCell (markDepth ℓ K k) (M.markAddress ℓ K k q) :=
    (M.digitAddress_eq_iff _ _ _).mp hpq
  have hq : M.productTilePoint .P q ∈ M.digitCell (markDepth ℓ K k) (M.markAddress ℓ K k q) :=
    (M.digitAddress_eq_iff _ _ _).mp rfl
  have hq' : M.productTilePoint .P q ∈ M.digitCell (markDepth ℓ K i) (M.markAddress ℓ K i q) :=
    (M.digitAddress_eq_iff _ _ _).mp rfl
  rcases M.digitCell_le_or_disjoint hd (M.markAddress ℓ K k q) (M.markAddress ℓ K i q) with h|h
  · exact (M.digitAddress_eq_iff _ _ _).mpr (h hp)
  · exact (Set.disjoint_left.mp h hq hq').elim

end Geometry

variable (ℓ : ℕ) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)

def markMeeting (k : ℕ) (c : M.Point ℤ) : Finset M.ProductTileIndex :=
  (M.activeTiles .P hL K W k).filter
    (fun i => ∃ p ∈ M.markCell ℓ K k c, p ∈ M.productTile .P (scale L K k) i)

def markCharge (m : ℕ → M.ProductTileIndex → ℕ) (k : ℕ) (c : M.Point ℤ) : ℕ :=
  ∑ i ∈ M.markMeeting ℓ hL K W k c, m k i

def markCenters (k : ℕ) : Finset (M.Point ℤ) :=
  (M.activePoints .P hL K W (k+1)).image (M.markAddress ℓ K k)

theorem markCharge_off (m : ℕ → M.ProductTileIndex → ℕ) (k : ℕ) {c : M.Point ℤ}
    (hc : c ∉ M.markCenters ℓ hL K W k) :
    M.markCharge ℓ hL K W m k c = 0 := by
  have he : M.markMeeting ℓ hL K W k c = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    obtain ⟨h,p,hp,hq⟩ := mem_filter.mp hi
    exact hc (mem_image.mpr ⟨p,(M.activePoints_iff .P hL K W hq).mpr h,
      (M.mem_markCell _ _ _ _ _).mp hp⟩)
  rw [markCharge,he,sum_empty]

end NilpotentActions.GradedModel
end

noncomputable section
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

theorem enlarged_scale {ℓ L : ℕ} (hL : L = 2^ℓ) (K k e : ℕ) :
    (2:ℝ)^(e+markDepth ℓ K k) = 2^e*scale L K k := by
  rw [pow_add]
  exact_mod_cast congrArg (fun z : ℕ => 2^e*z) (markDepth_scale hL K k)

theorem highKernel_local {k l : (M.Index → ℤ) → ℂ} {r : ℝ}
    (hk : ∀ z : M.Point ℤ, k z.coord ≠ 0 → M.latticeGauge z ≤ r)
    (hl : ∀ z : M.Point ℤ, l z.coord ≠ 0 → M.latticeGauge z ≤ r) :
    ∀ z : M.Point ℤ, k z.coord - l z.coord ≠ 0 → M.latticeGauge z ≤ r := by
  intro z hz
  by_cases h : k z.coord = 0
  · exact hl z (fun he => hz (by rw [h,he,sub_zero]))
  exact hk z h

set_option maxHeartbeats 850000 in
theorem kernelRadii (ψ : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hp : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (ρ : (M.Index → ℝ) → ℝ)
    {R : ℝ} (hR : 1 ≤ R) {P N : ℝ≥0} (hreg : M.HorizontalRegular ψ ρ R P N)
    (D e : ℕ) :
    ∃ a ≥ (0:ℝ), ∃ C ≥ (1:ℝ), ∃ m : ℕ, 1 ≤ m ∧
      ∀ Q : ℕ, 2 ≤ Q → ∀ t : ℝ, 1 ≤ t →
        (∀ z : M.Point ℤ, M.horizontalStepKernel ψ A (2^e*t) z.coord ≠ 0 →
          M.latticeGauge z ≤ a*t) ∧
        (∀ z : M.Point ℤ, M.horizontalLow ψ A ρ D Q (2^e*t) z.coord ≠ 0 →
          M.latticeGauge z ≤ a*t) ∧
        (∀ z, ‖M.horizontalLow ψ A ρ D Q (2^e*t) z‖ ≤ C*(Q:ℝ)^m/t^M.homogeneousDimension) := by
  obtain ⟨S,hS,hg⟩ := M.horizontalStepKernel_support A ha
  obtain ⟨C,hC,m,hm,hk⟩ := M.lowKernel_of_regular ψ ha hp h0 ρ hR hreg D
  have hpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨max S C*2^e,by positivity,C,hC,m,hm,?_⟩
  intro Q hQ t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hle : t ≤ 2^e*t := le_mul_of_one_le_left ht'.le (one_le_pow₀ (by norm_num))
  have hlow := hk (B := Q) (by omega) (ht.trans hle)
  simp only [mul_assoc (max S C)]
  refine ⟨fun z hz => (hg ψ (ht'.trans_le hle) _ hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,?_⟩
  · exact fun z hz => ((hlow z.coord).1 hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact fun z => (hlow z).2.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht'.le hle _))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions

universe u v

/-- A matrix with the Hilbert–Schmidt norm is a vector indexed by a
pair of coefficient slots. -/
def matrixToHilbert {J : Type v} [Fintype J] :
    Matrix J J ℂ →ₗ[ℂ] EuclideanSpace ℂ (J × J) where
  toFun A := WithLp.toLp 2 (fun ij => A ij.1 ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixToHilbert_norm {J : Type v} [Fintype J] (A : Matrix J J ℂ) :
    ‖matrixToHilbert A‖^2 = matrixHSsq A := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]

/-- The maximal estimate acts on one fixed field. Locality only compares
inputs on the kernel ball at the chosen testing point and scale. -/
structure MovingKernel (J : Type v) [Fintype J] (L K : ℕ) (a H : ℝ) where
  op : ℕ → (M.MatrixEntry → Matrix J J ℂ) →ₗ[ℂ] (M.MatrixEntry → Matrix J J ℂ)
  localize : ∀ k ≤ K, ∀ (x : M.MatrixEntry) (f g : M.MatrixEntry → Matrix J J ℂ),
    (∀ y, M.gaugeDist (M.matrixPoint .P y) (M.matrixPoint .P x) ≤ a*scale L K k → f y = g y) →
      op k f x = op k g x
  majorant : ∀ f : M.MatrixEntry → Matrix J J ℂ, (Function.support f).Finite →
    ∃ V : M.MatrixEntry → ℝ, (∀ x, 0 ≤ V x) ∧ Summable V ∧
      (∑' x, V x) ≤ H^2 * ∑' x, matrixHSsq (f x) ∧
      ∀ k ≤ K, ∀ x, matrixHSsq (op k f x) ≤ V x

theorem kernelSupport_finite {r : ℝ} {f : M.Point ℤ → ℂ}
    (h : ∀ z, f z ≠ 0 → M.latticeGauge z ≤ r) : (Function.support f).Finite := by
  letI := M.finiteIndex
  let T := {z : M.Point ℤ | M.latticeGauge (z*(1:M.Point ℤ)⁻¹) ≤ max 0 r}
  letI : Fintype T := Fintype.ofEquiv _ (M.latticeBallEquiv (le_max_left 0 r) 1).symm
  refine (Set.toFinite T).subset ?_
  intro z hz
  change M.latticeGauge (z*(1:M.Point ℤ)⁻¹) ≤ max 0 r
  rw [inv_one,mul_one]
  exact (h z hz).trans (le_max_right _ _)

variable {J : Type v} [Fintype J]

def shiftKernelMap (S : Finset (M.Point ℤ)) (f : M.Point ℤ → ℂ) :
    (M.MatrixEntry → Matrix J J ℂ) →ₗ[ℂ] (M.MatrixEntry → Matrix J J ℂ) where
  toFun F p := ∑ z ∈ S, f z • F ((M.productTilePoint .P).symm (z*M.productTilePoint .P p))
  map_add' F G := by
    funext x
    simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c F := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem kernelMap_localize {r : ℝ} (S : Finset (M.Point ℤ)) (f : M.Point ℤ → ℂ)
    (h : ∀ z, f z ≠ 0 → M.latticeGauge z ≤ r) (x : M.MatrixEntry)
    (F G : M.MatrixEntry → Matrix J J ℂ)
    (he : ∀ y, M.gaugeDist (M.matrixPoint .P y) (M.matrixPoint .P x) ≤ r → F y = G y) :
    M.shiftKernelMap S f F x = M.shiftKernelMap S f G x := by
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : f z = 0
  · rw [hz,zero_smul,zero_smul]
  rw [he]
  rw [matrixPoint,matrixPoint,Equiv.apply_symm_apply,M.gaugeDist_latticeReal,mul_inv_cancel_right]
  exact h z hz

theorem kernelMap_tsum {f : M.Point ℤ → ℂ} (hs : (Function.support f).Finite)
    (F : M.MatrixEntry → Matrix J J ℂ) (x : M.MatrixEntry) :
    M.shiftKernelMap hs.toFinset f F x =
      ∑' z, f z • F ((M.productTilePoint .P).symm (z*M.productTilePoint .P x)) := by
  symm
  refine tsum_eq_sum fun z hz => ?_
  have he : f z = 0 := by_contra fun h => hz (hs.mem_toFinset.mpr h)
  rw [he,zero_smul]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions.GradedModel

universe u v

variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]
    {J : Type v} [Fintype J]

def hilbertField (F : M.MatrixEntry → Matrix J J ℂ) (g : M.Point ℤ) :=
  matrixToHilbert (F ((M.productTilePoint .P).symm g))

theorem hilbertField_energy (F : M.MatrixEntry → Matrix J J ℂ)
    (hf : (Function.support F).Finite) :
    Summable (fun g => ‖M.hilbertField F g‖^2) ∧
      (∑' g, ‖M.hilbertField F g‖^2) = ∑' p, matrixHSsq (F p) := by
  have hs : Summable (fun p => matrixHSsq (F p)) := by
    refine summable_of_ne_finset_zero (s := hf.toFinset) fun p hp => ?_
    have hz : F p = 0 := by_contra fun h => hp (hf.mem_toFinset.mpr h)
    simp [hz,matrixHSsq]
  simp only [hilbertField,matrixToHilbert_norm]
  exact ⟨(M.productTilePoint .P).symm.summable_iff.mpr hs,
    (M.productTilePoint .P).symm.tsum_eq (fun p => matrixHSsq (F p))⟩

theorem kernelMap_toHilbert {f : M.Point ℤ → ℂ} (hs : (Function.support f).Finite)
    (F : M.MatrixEntry → Matrix J J ℂ) (p : M.MatrixEntry) :
    matrixToHilbert (M.shiftKernelMap hs.toFinset f F p) =
      ∑' z, f z • M.hilbertField F (z*M.productTilePoint .P p) := by
  have he (z) (hz : z ∉ hs.toFinset) :
      f z • M.hilbertField F (z*M.productTilePoint .P p) = 0 := by
    have hz' : f z = 0 := by_contra fun h => hz (hs.mem_toFinset.mpr h)
    rw [hz',zero_smul]
  rw [tsum_eq_sum he]
  change matrixToHilbert (∑ z ∈ hs.toFinset,
    f z • F ((M.productTilePoint .P).symm (z*M.productTilePoint .P p))) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

/-- High frequencies. Reindexing through the physical product chart preserves
both counting measure and Hilbert–Schmidt energy. The high kernel bound
therefore applies with the same constant at every selected dyadic length. -/
theorem highMovingKernel (J : Type v) [Fintype J]
    {ψ : ℝ → ℝ} {B : ℝ} {ρ : (M.Index → ℝ) → ℝ} {D Q : ℕ} {c H a : ℝ}
    (hmax : HighMaxEstimate.{u,v} M ψ B ρ D c H) (hQ : 2 ≤ Q)
    (L K : ℕ) (j : ℕ → ℕ)
    (hsupp : ∀ k ≤ K, ∀ z : M.Point ℤ, M.horizontalHigh ψ B ρ D Q ((2:ℝ)^(j k)) z.coord ≠ 0 →
      M.latticeGauge z ≤ a*scale L K k) :
    ∃ A : M.MovingKernel J L K a (H*(Q:ℝ)^(-c)), ∀ k ≤ K, ∀ F p,
      A.op k F p = ∑' z : M.Point ℤ, M.horizontalHigh ψ B ρ D Q ((2:ℝ)^(j k)) z.coord •
        F ((M.productTilePoint .P).symm (z*M.productTilePoint .P p)) := by
  let f := fun k (z : M.Point ℤ) => M.horizontalHigh ψ B ρ D Q ((2:ℝ)^(j k)) z.coord
  have hs (k) (hk : k ≤ K) : (Function.support (f k)).Finite :=
    M.kernelSupport_finite (hsupp k hk)
  let S := fun k => if hk : k ≤ K then (hs k hk).toFinset else ∅
  have he (k) (hk : k ≤ K) : S k = (hs k hk).toFinset := dif_pos hk
  let T := fun k => M.shiftKernelMap (J := J) (S k) (f k)
  refine ⟨⟨T,fun k hk => M.kernelMap_localize (S k) (f k) (hsupp k hk),?_⟩,?_⟩
  · intro F hf
    obtain ⟨hsum,hE⟩ := M.hilbertField_energy F hf
    obtain ⟨_,hb,hv,hc,_⟩ := hmax Q hQ (M.hilbertField F) hsum
    let U := fun g => ⨆ i : ℕ, ‖M.highAverage ψ B ρ D Q i (M.hilbertField F) g‖
    let e := M.productTilePoint .P
    refine ⟨fun p => (U (e p))^2,fun _ => sq_nonneg _,e.summable_iff.mpr hv,?_,?_⟩
    · rw [e.tsum_eq (fun g => (U g)^2)]
      rw [hE] at hc
      exact hc
    · intro k hk p
      have ht : matrixToHilbert (T k F p) =
          M.highAverage ψ B ρ D Q (j k) (M.hilbertField F) (e p) := by
        unfold T
        rw [he k hk]
        exact M.kernelMap_toHilbert (hs k hk) F p
      rw [← matrixToHilbert_norm,ht]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_ciSup (hb (e p)) (j k)) _
  · intro k hk F p
    change T k F p = _
    unfold T
    rw [he k hk]
    exact M.kernelMap_tsum (hs k hk) F p

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
 [M.BracketLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

theorem splitHorizontal (ψ : ℝ → ℝ) {A T : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ T)
    (hp : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (ρ : (M.Index → ℝ) → ℝ) (D Q : ℕ) (R : ℝ) (k : ℕ) (g : M.Point ℤ) :
    let V := M.covarianceOnGroup hL B R k
    horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) =
      M.matrixKernelAt (M.horizontalLow ψ A ρ D Q T) V g +
      M.matrixKernelAt (M.horizontalHigh ψ A ρ D Q T) V g := by
  intro V
  have hf := M.covarianceOnGroup_off hL B R k
  rw [M.horizontalMatrix_kernel ψ ha ht hp h0 V _ hf g]
  have h := M.matrixKernelAt_sub (M.horizontalStepKernel ψ A T)
    (M.horizontalLow ψ A ρ D Q T) V _ hf g
  rw [← sub_eq_iff_eq_add',← h]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator NNReal
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

set_option maxHeartbeats 1500000 in
/-- The same radius works for every cutoff Q and every level.
H is the constant for a fixed input in the high maximal estimate. -/
theorem covarianceKernelSplit_uniform (ψ : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hp : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (ρ : (M.Index → ℝ) → ℝ)
    {r : ℝ} (hr : 1 ≤ r) {P W : ℝ≥0} (hreg : M.HorizontalRegular ψ ρ r P W)
    {D : ℕ} {c H : ℝ} (hmax : HighMaxEstimate.{u,u} M ψ A ρ D c H)
    (e : ℕ) :
    ∃ a ≥ (0:ℝ), ∃ C ≥ (1:ℝ), ∃ m : ℕ, 1 ≤ m ∧ ∀ Q : ℕ, 2 ≤ Q →
    ∀ {L K N : ℕ} (hL : 2 ≤ L) {ℓ : ℕ}, L = 2^ℓ →
    ∀ {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ), 0 ≤ σ →
    ∃ Y : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a (H*(Q:ℝ)^(-c)),
    ∀ k ≤ K, let t := scale L K k
             let T := (2:ℝ)^e*t
             let low := M.horizontalLow ψ A ρ D Q T
             (∀ z : M.Point ℤ, M.horizontalStepKernel ψ A T z.coord ≠ 0 →
                M.latticeGauge z ≤ a*t) ∧
             (∀ z : M.Point ℤ, low z.coord ≠ 0 → M.latticeGauge z ≤ a*t) ∧
             ∀ R : ℝ, ∀ g : M.Point ℤ,
               let V := M.covarianceOnGroup hL B R k
               ‖M.matrixKernelAt low V g‖ ≤ M.windowPackingConstant M.productTileDiameter a *
                 (C*(Q:ℝ)^m*(L:ℝ)^M.homogeneousDimension*(126*σ)) ∧
               horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) =
                 M.matrixKernelAt low V g +
                 Y.op k (M.covarianceField hL K B.data R k) ((M.productTilePoint .P).symm g) := by
  obtain ⟨a,ha',C,hC,m,hm,hs⟩ := M.kernelRadii ψ ha hp h0 ρ hr hreg D e
  refine ⟨a,ha',C,hC,m,hm,?_⟩
  intro Q hQ L K N hL ℓ hbase F σ B hσ
  have hrad (k : ℕ) := hs Q hQ (scale L K k)
    (by exact_mod_cast (show 1 ≤ scale L K k from truncationScale_pos hL K k))
  let j := fun k => e+markDepth ℓ K k
  have he (k : ℕ) : (2:ℝ)^j k = 2^e*scale L K k := enlarged_scale hbase K k e
  have hh : ∀ k ≤ K, ∀ z : M.Point ℤ,
      M.horizontalHigh ψ A ρ D Q ((2:ℝ)^j k) z.coord ≠ 0 →
        M.latticeGauge z ≤ a*scale L K k := by
    intro k _
    rw [he]
    exact M.highKernel_local (hrad k).1 (hrad k).2.1
  obtain ⟨Y,hy⟩ := M.highMovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) hmax hQ L K j hh
  refine ⟨Y,?_⟩
  intro k hk t T low
  refine ⟨(hrad k).1,(hrad k).2.1,?_⟩
  intro R g V
  refine ⟨M.covarianceLow_bound hL B hσ R hk low ha'
    (mul_nonneg (zero_le_one.trans hC) (by positivity)) (hrad k).2.1 (hrad k).2.2 g,?_⟩
  have ht : 0 ≤ T := by unfold T; positivity
  rw [M.splitHorizontal hL B ψ ha ht hp h0 ρ D Q R k g,hy k hk,he,Equiv.apply_symm_apply]
  rfl

theorem covarianceKernelSplit {ℓ : ℕ} (hbase : L = 2^ℓ) (hσ : 0 ≤ σ)
    (ψ : ℝ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hp : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (ρ : (M.Index → ℝ) → ℝ)
    {r : ℝ} (hr : 1 ≤ r) {P W : ℝ≥0} (hreg : M.HorizontalRegular ψ ρ r P W)
    {D : ℕ} {c H : ℝ} (hmax : HighMaxEstimate.{u,u} M ψ A ρ D c H)
    (e : ℕ) :
    ∃ a ≥ (0:ℝ), ∃ C ≥ (1:ℝ), ∃ m : ℕ, 1 ≤ m ∧ ∀ Q : ℕ, 2 ≤ Q →
    ∃ Y : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a (H*(Q:ℝ)^(-c)),
    ∀ k ≤ K, let t := scale L K k
             let T := (2:ℝ)^e*t
             let low := M.horizontalLow ψ A ρ D Q T
             (∀ z : M.Point ℤ, M.horizontalStepKernel ψ A T z.coord ≠ 0 →
                M.latticeGauge z ≤ a*t) ∧
             (∀ z : M.Point ℤ, low z.coord ≠ 0 → M.latticeGauge z ≤ a*t) ∧
             ∀ R : ℝ, ∀ g : M.Point ℤ,
               let V := M.covarianceOnGroup hL B R k
               ‖M.matrixKernelAt low V g‖ ≤ M.windowPackingConstant M.productTileDiameter a *
                 (C*(Q:ℝ)^m*(L:ℝ)^M.homogeneousDimension*(126*σ)) ∧
               horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) =
                 M.matrixKernelAt low V g +
                 Y.op k (M.covarianceField hL K B.data R k) ((M.productTilePoint .P).symm g) := by
  obtain ⟨a,ha',C,hC,m,hm,h⟩ := M.covarianceKernelSplit_uniform ψ ha hp h0 ρ hr hreg hmax e
  exact ⟨a,ha',C,hC,m,hm,fun Q hQ => h Q hQ hL hbase B hσ⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Each current tile meets boundedly many incidence cells. The same
constant works for every dyadic ratio L and every truncation depth. -/
theorem markLevelPacking :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ (hL : 2 ≤ L) (K : ℕ)
      (W : Finset M.MatrixEntry) (m : ℕ → M.ProductTileIndex → ℕ) (k : ℕ)
      (T : Finset (M.Point ℤ)),
      (∑ c ∈ T, ((M.markCell ℓ K k c).card:ℝ) * M.markCharge ℓ hL K W m k c) ≤
        C * M.patchLevelCost .P hL K W m k := by
  obtain ⟨C,hC,hmeet⟩ := M.digitCells_meeting M.productTileRadius_nonneg
  refine ⟨C,hC,?_⟩
  intro ℓ L hbase hL K W m k T
  let s := scale L K k
  let A := M.activeTiles .P hL K W k
  let H := fun c i => ∃ p ∈ M.markCell ℓ K k c, p ∈ M.productTile .P s i
  have hcard (i) : ((T.filter fun c => H c i).card:ℝ) ≤ C := by
    obtain ⟨B,hB,hmem⟩ := hmeet (markDepth ℓ K k) (M.latticeReal (M.productTileAnchor .P s i))
    apply le_trans _ hB
    apply Nat.cast_le.mpr
    refine card_le_card fun c hc => (hmem c).mpr ?_
    obtain ⟨_,p,hp,hq⟩ := mem_filter.mp hc
    refine ⟨M.productTilePoint .P p,(M.digitAddress_eq_iff _ _ _).mp
      ((M.mem_markCell _ _ _ _ _).mp hp),?_⟩
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_pow,markDepth_scale hbase]
    exact M.productTile_point_bound .P (truncationScale_pos hL K k) i hq
  simp only [M.markCell_card hbase,Nat.cast_pow,markCharge,markMeeting,Nat.cast_sum,
    patchLevelCost]
  rw [← Finset.mul_sum,mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (∑ c ∈ T, ∑ i ∈ A.filter (H c), (m k i:ℝ)) ≤ C * ∑ i ∈ A, (m k i:ℝ)
  simp_rw [sum_filter]
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hcard i) (Nat.cast_nonneg _)

theorem markPacking :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ (hL : 2 ≤ L) (K : ℕ)
      (W : Finset M.MatrixEntry) (m : ℕ → M.ProductTileIndex → ℕ),
      (∑ k ∈ range (K+1), ∑ c ∈ M.markCenters ℓ hL K W k,
        ((M.markCell ℓ K k c).card:ℝ) * M.markCharge ℓ hL K W m k c) ≤
          C * M.totalCharges .P hL K W m := by
  obtain ⟨C,hC,h⟩ := M.markLevelPacking
  refine ⟨C,hC,?_⟩
  intro ℓ L hbase hL K W m
  rw [totalCharges,Finset.mul_sum]
  exact sum_le_sum fun k _ => h hbase hL K W m k _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Module Matrix
open scoped Classical InnerProductSpace ComplexOrder
namespace NilpotentActions

variable {J : Type*} [Fintype J]

def rowStar (u : J → ℂ) : EuclideanSpace ℂ J := WithLp.toLp 2 (star u)

omit [Fintype J] in
theorem rowStar_injective : Function.Injective (rowStar (J := J)) := by
  intro u v h
  have he : star u = star v := congrArg WithLp.ofLp h
  simpa using congrArg star he

omit [Fintype J] in
theorem rowStar_sub (u v : J → ℂ) : rowStar (u-v) = rowStar u - rowStar v := by
  rw [rowStar,star_sub,WithLp.toLp_sub]
  rfl

theorem rowStar_sq (u : J → ℂ) : ‖rowStar u‖^2 = coeffEnergy u := by
  simp [EuclideanSpace.norm_sq_eq,rowStar,coeffEnergy]

omit [Fintype J] in
theorem rowStar_single {T : Type*} [Fintype T] [DecidableEq T]
    (A : Matrix T J ℂ) (i : T) :
    Aᴴ.toEuclideanLin (EuclideanSpace.single i 1) = rowStar (A i) := by
  ext j
  simp [Matrix.toLpLin_apply,PiLp.ofLp_single,Matrix.mulVec_single,rowStar]

theorem rowStar_in_range {T : Type*} [Fintype T] [DecidableEq T]
    (A B : Matrix T J ℂ) (i : T) :
    rowStar (A i)-rowStar (B i) ∈ (A-B)ᴴ.toEuclideanLin.range := by
  refine ⟨EuclideanSpace.single i 1,?_⟩
  rw [rowStar_single,← rowStar_sub]
  rfl

theorem rowSpan_rank {T : Type*} [Fintype T] [DecidableEq T] [DecidableEq J]
    (A : Matrix T J ℂ) :
    finrank ℂ Aᴴ.toEuclideanLin.range = A.rank := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,← Matrix.rank_eq_finrank_range_toLin,
    Matrix.rank_conjTranspose]

theorem spanSum_rank {ι : Type*} (S : Finset ι)
    (f : ι → Submodule ℂ (EuclideanSpace ℂ J)) :
    finrank ℂ (S.sup f : Submodule ℂ (EuclideanSpace ℂ J)) ≤ ∑ i ∈ S, finrank ℂ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert,sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add le_rfl ih)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    [DecidableEq J] (ℓ : ℕ) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (D : ℕ → M.FactorData J)
    {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ}

def markSpan (k : ℕ) (c : M.Point ℤ) : Submodule ℂ (EuclideanSpace ℂ J) :=
  (M.markMeeting ℓ hL K W k c).sup fun i =>
    (M.tileListU .P L K k i (D (k+1))-M.oldListU .P hL K k i (D k))ᴴ.toEuclideanLin.range

theorem markSpan_rank (h : M.FactorRun .P hL K W height P σ D)
    {k : ℕ} (hk : k ≤ K) (c : M.Point ℤ) :
    finrank ℂ (M.markSpan ℓ hL K W D k c) ≤
      3*M.markCharge ℓ hL K W (M.factorCharges .P hL K D P) k c := by
  rw [markSpan,markCharge,Finset.mul_sum]
  refine (spanSum_rank _ _).trans (sum_le_sum fun i hi => ?_)
  rw [rowSpan_rank]
  exact ((h.step k hk).active i (mem_filter.mp hi).1).rankU

theorem markSpan_mem (h : M.FactorRun .P hL K W height P σ D)
    {k : ℕ} {c : M.Point ℤ} {p : M.MatrixEntry} (hp : p ∈ M.markCell ℓ K k c) :
    rowStar (M.listAtU hL K D (k+1) p.2 p.1) - rowStar (M.listAtU hL K D k p.2 p.1)
      ∈ M.markSpan ℓ hL K W D k c := by
  by_cases ha : p ∈ M.activePoints .P hL K W (k+1)
  · let i := M.levelAddress .P hL K k p
    have hq : p ∈ M.productTile .P (scale L K k) i :=
      (M.mem_productTile_iff_address .P (truncationScale_pos hL K k) i p.1 p.2).mpr rfl
    have hi : i ∈ M.markMeeting ℓ hL K W k c :=
      mem_filter.mpr ⟨(M.activePoints_iff .P hL K W hq).mp ha,p,hp,hq⟩
    let x : M.productTileRows .P (scale L K k) i := ⟨p.1,(mem_product.mp hq).1⟩
    let z : tileInterval (scale L K k) i.col := ⟨p.2,(mem_product.mp hq).2⟩
    have he : M.listAtU hL K D k p.2 p.1 = M.oldListU .P hL K k i (D k) x := by
      change (D k).U (M.levelAddress .P hL K (k-1) (x.val,z.val)) x.val = _
      rw [M.oldAddress_eq]
      rfl
    rw [he,markSpan]
    exact (Finset.le_sup (f := fun j =>
      (M.tileListU .P L K k j (D (k+1))-M.oldListU .P hL K k j (D k))ᴴ.toEuclideanLin.range) hi)
        (rowStar_in_range (M.tileListU .P L K k i (D (k+1))) (M.oldListU .P hL K k i (D k)) x)
  · have ha' : p ∉ M.activePoints .P hL K W k :=
      fun he => ha (M.activePoints_mono .P hL K W (Nat.le_succ _) he)
    have hu : M.listAtU hL K D (k+1) p.2 p.1 = 0 := (M.factorRun_zero_at .P hL K W D h ha).1
    have hv : M.listAtU hL K D k p.2 p.1 = 0 := (M.factorRun_zero_at .P hL K W D h ha').1
    rw [hu,hv,sub_self]
    exact Submodule.zero_mem _

theorem markSpan_unmarked (h : M.FactorRun .P hL K W height P σ D)
    {k : ℕ} (hk : k ≤ K) {c : M.Point ℤ} {p : M.MatrixEntry} (hp : p ∈ M.markCell ℓ K k c)
    (hz : M.markCharge ℓ hL K W (M.factorCharges .P hL K D P) k c = 0) :
    M.listAtU hL K D (k+1) p.2 p.1 = M.listAtU hL K D k p.2 p.1 := by
  have hr := M.markSpan_rank ℓ hL K W D h hk c
  rw [hz,mul_zero,Nat.le_zero] at hr
  have hm := M.markSpan_mem ℓ hL K W D h hp
  rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot,sub_eq_zero] at hm
  exact rowStar_injective hm

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

def bandCharge (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ) :=
  M.markCharge ℓ hL K (M.matrixBox N)
    (M.factorCharges .P hL K A.data (M.tileBand .P hL K F σ))

theorem bandCharge_off (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    {k : ℕ} {c : M.Point ℤ} (hc : c ∉ M.markCenters ℓ hL K (M.matrixBox N) k) :
    M.bandCharge ℓ A k c = 0 := M.markCharge_off ℓ hL K (M.matrixBox N) _ k hc

theorem bandCharge_unmarked (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    {k : ℕ} (hk : k ≤ K) {p : M.MatrixEntry} (hz : M.bandCharge ℓ A k (M.markAddress ℓ K k p) = 0) :
    M.listAtU hL K A.data (k+1) p.2 p.1 = M.listAtU hL K A.data k p.2 p.1 :=
  M.markSpan_unmarked ℓ hL K _ A.data A.run hk ((M.mem_markCell _ _ _ _ _).mpr rfl) hz

/-- At all dyadic ratios the sum of the cell volumes times their
charges is bounded by C V₀/σ². On each cell one subspace of dimension
at most three times the charge contains every adjoint row change. -/
theorem markCellSpan :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      let U := fun n (p : M.MatrixEntry) => M.listAtU hL K A.data n p.2 p.1
      let S := M.markSpan ℓ hL K (M.matrixBox N) A.data
      (∑ k ∈ range (K+1), ∑ c ∈ M.markCenters ℓ hL K (M.matrixBox N) k,
        ((M.markCell ℓ K k c).card:ℝ) * M.bandCharge ℓ A k c) ≤ C*M.bandVolume N/σ^2 ∧
      (∀ k ≤ K, ∀ c, finrank ℂ (S k c) ≤ 3*M.bandCharge ℓ A k c ∧
        ∀ p ∈ M.markCell ℓ K k c,
          (∀ v ∈ (S k c)ᗮ, ⟪rowStar (U (k+1) p),v⟫_ℂ = ⟪rowStar (U k p),v⟫_ℂ) ∧
          (M.bandCharge ℓ A k c = 0 → U (k+1) p = U k p)) ∧
      (∑ k ∈ range (K+1), ∑' p, M.rowVariation .P hL K A.data k p) ≤
        (5/2)*M.variationConstant L*M.bandVolume N/σ := by
  obtain ⟨C,hC,h⟩ := M.markPacking
  refine ⟨C*(5/2),by positivity,?_⟩
  intro ℓ L hbase hL K N F σ A hσ U S
  refine ⟨?_,?_,M.rowNormVariation .P hL K A hσ⟩
  · refine ((h hbase hL K (M.matrixBox N) (M.factorCharges .P hL K A.data
      (M.tileBand .P hL K F σ))).trans (mul_le_mul_of_nonneg_left A.rankBudget hC)).trans_eq ?_
    ring
  · intro k hk c
    refine ⟨M.markSpan_rank ℓ hL K _ A.data A.run hk c,?_⟩
    intro p hp
    refine ⟨?_,M.markSpan_unmarked ℓ hL K _ A.data A.run hk hp⟩
    intro v hv
    rw [← sub_eq_zero,← inner_sub_left]
    exact ((S k c).mem_orthogonal v).mp hv _ (M.markSpan_mem ℓ hL K _ A.data A.run hp)

end NilpotentActions.GradedModel
end
