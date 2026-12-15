module

public import Nilpotent.Matrix.MarkEnergy

/-!
# Band estimates
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions

theorem matrixHSsq_add_le_two {J : Type*} [Fintype J] (A B : Matrix J J ℂ) :
    matrixHSsq (A+B) ≤ 2*(matrixHSsq A + matrixHSsq B) := by
  simpa only [sub_neg_eq_add,matrixHSsq_norm_sq,norm_neg] using matrixHSsq_sub_le_two A (-B)

theorem movingLag_cost {L D₁ D₂ H R V σ : ℝ} {r l : ℕ}
    (_hL : 0 ≤ L) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hR : 0 ≤ R)
    (hV : 0 ≤ V) (hσ : σ = (1/2:ℝ)^l) (hr : (r:ℝ) ≤ L*((l:ℝ)+1)) :
    2*(D₁*H^2*(r:ℝ)^2*R*V/σ + D₂*H^2*(((4*l:ℕ):ℝ)+1)^2*R*V/σ) ≤
      (2*(D₁*L^2+16*D₂)/(Real.log 2)^2)*H^2*(Real.log (2/σ))^2*R*V/σ := by
  have hσ' : 0 < σ := hσ.symm ▸ (by positivity : 0 < (1/2:ℝ)^l)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.log (2/σ) = Real.log 2*((l:ℝ)+1) := by
    rw [hσ,Real.log_div (by norm_num) (by positivity),Real.log_pow,one_div,Real.log_inv]
    ring
  have hw : (((4*l:ℕ):ℝ)+1)^2 ≤ (4*((l:ℝ)+1))^2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast
    linarith
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  rw [he]
  calc
    _ ≤ 2*(D₁*H^2*(L*((l:ℝ)+1))^2*R*V/σ +
        D₂*H^2*(4*((l:ℝ)+1))^2*R*V/σ) := by gcongr
    _ = _ := by field_simp; ring

namespace GradedModel

universe u

variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}
    (A : M.BandFactorization .P hL K N F σ) (R : ℝ)

def movingPeakSq (E : Finset M.MatrixEntry)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H) (x : M.MatrixEntry) :=
  if x ∈ E then 0 else (variationPeak (range (K+1))
    (fun k => T.op k (M.covarianceField hL K A.data R k) x))^2

omit [M.AxisLaws] in
theorem movingPeakSq_le (r : ℕ) (E : Finset M.MatrixEntry)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H) (x : M.MatrixEntry) :
    M.movingPeakSq A R E T x ≤ 2*((variationPeak (range (K+1))
      (fun k => T.op k (M.recentField A R r k) x))^2 + M.earlyPeakSq A R r E T x) := by
  rw [movingPeakSq,earlyPeakSq]
  split
  next => positivity
  next =>
    refine hsPeak_sq_le _ _ (by positivity) fun k hk => ?_
    let U := M.covarianceField hL K A.data R
    have he : U k = M.recentField A R r k + U (k+1-r) := (sub_add_cancel _ _).symm
    change matrixHSsq (T.op k (U k) x) ≤ _
    rw [he,map_add,Pi.add_apply]
    refine (matrixHSsq_add_le_two _ _).trans ?_
    rw [matrixHSsq_norm_sq,matrixHSsq_norm_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_variationPeak hk (fun k => T.op k (M.recentField A R r k) x)) _)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_variationPeak hk (fun k => T.op k (U (k+1-r)) x)) _)) (by norm_num)

/-- One exceptional set of size O(σ² V₀) works for every kernel
with this support radius. The fixed-input bound H costs only one
logarithm in the moving-input norm. -/
theorem movingCovarianceMax (L : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L}
      {K N l : ℕ} {F : M.EntryKernel} (A : M.BandFactorization .P hL K N F ((1/2:ℝ)^l)),
      ∃ E : Finset M.MatrixEntry, (E.card:ℝ) ≤ C*((1/2:ℝ)^l)^2*M.bandVolume N ∧
        ∀ {R : ℝ}, 0 ≤ R → ∀ {H : ℝ}
          (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H),
          Summable (M.movingPeakSq A R E T) ∧
            (∑' x, M.movingPeakSq A R E T x) ≤
              D*H^2*(Real.log (2/((1/2:ℝ)^l)))^2*R*M.bandVolume N/((1/2:ℝ)^l) := by
  obtain ⟨C,hC,D,hD,hbad⟩ := M.markBadSet (by positivity : 0 < a+1)
  obtain ⟨D₁,hD₁,hrecent⟩ := M.recentMaxCost L
  obtain ⟨D₂,hD₂,hearly⟩ := M.earlyMaxCost L
  refine ⟨C,hC,2*(D₁*D^2+16*D₂)/(Real.log 2)^2,by positivity,?_⟩
  intro ℓ hbase hL K N l F A
  obtain ⟨r,hr,hr',_,E,hE,hgood⟩ := hbad hbase A
  refine ⟨E,hE,?_⟩
  intro R hR H T
  have hσ : 0 < (1/2:ℝ)^l := by positivity
  have he : M.earlyCounts ℓ A a r (4*l) E := by
    intro x hx k hk
    obtain ⟨hx',h⟩ := hgood x hx
    exact ⟨(markCount_mono _ (by omega : k+1-r ≤ K+1)).trans hx',fun y hy =>
      (h k hk y (hy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Nat.cast_nonneg _)))).2⟩
  obtain ⟨h₁,hb₁⟩ := hrecent hbase A hσ hR (show 1 ≤ r by omega) T
  obtain ⟨h₂,hb₂⟩ := hearly hbase A hσ hR he T
  have hs := (h₁.add h₂).mul_left (2:ℝ)
  have hn (x) : 0 ≤ M.movingPeakSq A R E T x := by rw [movingPeakSq]; split <;> positivity
  have ht := M.movingPeakSq_le A R r E T
  have hv := hs.of_nonneg_of_le hn ht
  refine ⟨hv,(hv.tsum_le_tsum ht hs).trans ?_⟩
  rw [tsum_mul_left,h₁.tsum_add h₂]
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (by norm_num : (0:ℝ) ≤ 2)).trans
    (movingLag_cost hD hD₁ hD₂ hR hV rfl hr')

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}
    (A : M.BandFactorization .P hL K N F σ) (R : ℝ)

omit [M.AxisLaws] in
theorem movingPeakSq_nonneg (E : Finset M.MatrixEntry)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H)
    (x : M.MatrixEntry) : 0 ≤ M.movingPeakSq A R E T x := by
  rw [movingPeakSq]
  split <;> positivity

omit [M.AxisLaws] in
theorem movingPeakSq_dominates (E : Finset M.MatrixEntry)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H)
    {k : ℕ} (hk : k ≤ K) {x : M.MatrixEntry} (hx : x ∉ E) :
    matrixHSsq (T.op k (M.covarianceField hL K A.data R k) x) ≤ M.movingPeakSq A R E T x := by
  rw [movingPeakSq,ite_eq_right hx,matrixHSsq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_variationPeak
    (mem_range.mpr (Nat.lt_succ_of_le hk))
    (fun i => T.op i (M.covarianceField hL K A.data R i) x)) _

theorem movingCovarianceBand (L : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L}
      {K N n : ℕ} {F : M.EntryKernel} (A : M.BandFactorization .P hL K N F (maskBand n)),
      ∃ E : Finset M.MatrixEntry, (E.card:ℝ) ≤ C*(maskBand n)^2*M.bandVolume N ∧
        ∀ {R : ℝ}, 0 ≤ R → ∀ {Q : ℕ} {c H : ℝ}
          (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a (H*(Q:ℝ)^(-c))),
          Summable (M.movingPeakSq A R E T) ∧
            (∑' x, M.movingPeakSq A R E T x) ≤
              D*H^2*(Q:ℝ)^(-2*c)*(Real.log (2/maskBand n))^2*R*M.bandVolume N/maskBand n := by
  obtain ⟨C,hC,D,hD,h⟩ := M.movingCovarianceMax L ha
  refine ⟨C,hC,D,hD,?_⟩
  intro ℓ hbase hL K N n F
  rw [show maskBand n = (1/2:ℝ)^(n+1) by rw [maskBand,one_div,inv_pow]]
  intro A
  obtain ⟨E,hE,hb⟩ := h hbase A
  refine ⟨E,hE,?_⟩
  intro R hR Q c H T
  obtain ⟨hs,hu⟩ := hb hR T
  have hpow : ((Q:ℝ)^(-c))^2 = (Q:ℝ)^(-2*c) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    congr 1
    ring
  refine ⟨hs,hu.trans_eq ?_⟩
  rw [mul_pow,hpow]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

def movingHighValue (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (D Q : ℕ) (j : ℕ → ℕ) (A : M.BandFactorization .P hL K N F σ)
    (R : ℝ) (k : ℕ) (p : M.MatrixEntry) :=
  ∑' z : M.Point ℤ, M.horizontalHigh ψ B ρ D Q ((2:ℝ)^j k) z.coord •
    M.covarianceField hL K A.data R k ((M.productTilePoint .P).symm (z*M.productTilePoint .P p))

/-- The support radius a is uniform in the integral cutoff Q. The
exceptional set is chosen before Q and even before the clip radius R. -/
theorem movingHighMax (L : ℕ) {a : ℝ} (ha : 0 ≤ a)
    {ψ : ℝ → ℝ} {B : ℝ} {ρ : (M.Index → ℝ) → ℝ} {D : ℕ} {c H : ℝ}
    (hmax : HighMaxEstimate.{u,u} M ψ B ρ D c H) :
    ∃ C ≥ (0:ℝ), ∃ G ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L}
      {K N l : ℕ} {F : M.EntryKernel} (A : M.BandFactorization .P hL K N F ((1/2:ℝ)^l)),
      ∃ E : Finset M.MatrixEntry, (E.card:ℝ) ≤ C*((1/2:ℝ)^l)^2*M.bandVolume N ∧
        ∀ {R : ℝ}, 0 ≤ R → ∀ {Q : ℕ}, 2 ≤ Q → ∀ j : ℕ → ℕ,
        (∀ k ≤ K, ∀ z : M.Point ℤ, M.horizontalHigh ψ B ρ D Q ((2:ℝ)^j k) z.coord ≠ 0 →
          M.latticeGauge z ≤ a*scale L K k) →
        let V := fun x => if x ∈ E then 0 else (variationPeak (range (K+1))
          (fun k => M.movingHighValue ψ B ρ D Q j A R k x))^2
        Summable V ∧ (∑' x, V x) ≤
          G*(Q:ℝ)^(-2*c)*(Real.log (2/((1/2:ℝ)^l)))^2*R*M.bandVolume N/((1/2:ℝ)^l) := by
  obtain ⟨C,hC,G,hG,h⟩ := M.movingCovarianceMax L ha
  refine ⟨C,hC,G*H^2,by positivity,?_⟩
  intro ℓ hbase hL K N l F A
  obtain ⟨E,hE,hb⟩ := h hbase A
  refine ⟨E,hE,?_⟩
  intro R hR Q hQ j hsupp V
  obtain ⟨T,hT⟩ := M.highMovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) hmax hQ L K j hsupp
  have he : V = M.movingPeakSq A R E T := by
    funext x
    have hf (k) (hk : k ∈ range (K+1)) :
        M.movingHighValue ψ B ρ D Q j A R k x = T.op k (M.covarianceField hL K A.data R k) x :=
      (hT k (Nat.le_of_lt_succ (mem_range.mp hk)) _ _).symm
    have hp : variationPeak (range (K+1)) (fun k => M.movingHighValue ψ B ρ D Q j A R k x) =
        variationPeak (range (K+1)) (fun k => T.op k (M.covarianceField hL K A.data R k) x) := by
      apply le_antisymm
      · refine variationPeak_le (variationPeak_nonneg _ _) fun k hk => ?_
        rw [hf k hk]
        exact norm_le_variationPeak hk (fun k => T.op k (M.covarianceField hL K A.data R k) x)
      · refine variationPeak_le (variationPeak_nonneg _ _) fun k hk => ?_
        rw [← hf k hk]
        exact norm_le_variationPeak hk (fun k => M.movingHighValue ψ B ρ D Q j A R k x)
    simp only [V,movingPeakSq,hp]
  have hpow : ((Q:ℝ)^(-c))^2 = (Q:ℝ)^(-2*c) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    congr 1
    ring
  rw [he]
  obtain ⟨hs,hu⟩ := hb hR T
  refine ⟨hs,hu.trans_eq ?_⟩
  rw [mul_pow,hpow]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem covariance_operator_le_hs (A : Matrix J J ℂ) : ‖A‖ ≤ Real.sqrt (matrixHSsq A) := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (matrixHSsq_nonneg _),
    EuclideanSpace.norm_sq_eq,matrixHSsq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have he : T x i = ⟪rowStar (A i),x⟫_ℂ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,rowStar,T,Matrix.toLpLin_apply,Matrix.mulVec]
    exact dotProduct_comm _ _
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans_eq ?_
  rw [mul_pow,rowStar_sq]
  rfl

theorem rowQuadratic_le_operator (u : EuclideanSpace ℂ J) (A : Matrix J J ℂ) :
    rowQuadratic u A ≤ ‖A‖ * ‖u‖^2 := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  let v := rowStar (WithLp.ofLp u)
  have hv : ‖v‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),rowStar_sq,EuclideanSpace.norm_sq_eq]
    rfl
  have he : rowQuadratic u A = (⟪v,T v⟫_ℂ).re := by
    simp [rowQuadratic,v,T,EuclideanSpace.inner_eq_star_dotProduct,rowStar,Matrix.toLpLin_apply]
    rw [dotProduct_comm]
  rw [he]
  refine ((Complex.re_le_norm _).trans (norm_inner_le_norm v (T v))).trans ?_
  refine (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)).trans_eq ?_
  rw [hv]
  change ‖u‖ * (‖A‖ * ‖u‖) = _
  ring

theorem covariance_operator_compare {A B E : Matrix J J ℂ} {C : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ A) (h : A ≤ C • (B + E)) :
    ‖A‖ ≤ C*(‖B‖ + Real.sqrt (matrixHSsq E)) := by
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h ha).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left ((norm_add_le B E).trans
    (add_le_add le_rfl (covariance_operator_le_hs E))) hC

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
    {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
    (c₀ : ℕ → M.OriginChartIndex → ℤ)

theorem oldLineMean_nonneg (R : ℝ) (k : ℕ) (b : M.OriginChartIndex) (r : M.IncidenceRow) :
    0 ≤ M.oldLineMean γ hL B c₀ R k b r := by
  unfold oldLineMean
  dsimp only
  apply smul_nonneg (by positivity)
  exact sum_nonneg fun _ _ => (M.covarianceField_pos hL K B.data R k _).nonneg

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}

/-- Convert the outer test coordinates to the matrix entry of the
same group element in the product chart. -/
def lineSite : M.MatrixEntry ≃ M.MatrixEntry :=
  (Equiv.prodComm _ _).trans (M.sampleMap.trans (M.productTilePoint .P).symm)

def lineHighError (B : M.BandFactorization .P hL K N F σ)
    (Y : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H)
    (R : ℝ) (k : ℕ) (p : M.MatrixEntry) :=
  Real.sqrt (matrixHSsq (Y.op k (M.covarianceField hL K B.data R k) (M.lineSite p)))

/-- The horizontal split is uniform in the factorization, the number of
levels, the chart shift and the location of the old column. -/
def LineKernelBound (L : ℕ) (D a H c C : ℝ) (m : ℕ) : Prop :=
  ∀ {Q : ℕ}, 2 ≤ Q → ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
    {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ), 0 ≤ σ →
    ∃ Y : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a (H*(Q:ℝ)^(-c)),
    ∀ (γ : ℤ × ℤ) (c₀ : ℕ → M.OriginChartIndex → ℤ) (R : ℝ) {k : ℕ},
    k ≤ K → ∀ {b : M.OriginChartIndex}, M.LineOffset γ c₀ L K D (k,b) →
    ∀ r ∈ M.gridColumnRows γ L K k b, ∀ x ∈ Ico (γ.1+b.1.1*scale L K k)
      (γ.1+b.1.1*scale L K k+scale L K k),
      ‖M.oldLineMean γ hL B c₀ R k b r‖ ≤
        C*((Q:ℝ)^m*σ + M.lineHighError B Y R k (r,x))

private theorem lineKernel_arithmetic {P C U q L σ z : ℝ}
    (hp : 0 ≤ P) (hc : 0 ≤ C) (hu : 0 ≤ U) (hq : 0 ≤ q)
    (hl : 0 ≤ L) (hs : 0 ≤ σ) (hz : 0 ≤ z) :
    U*(P*(C*q*L*(126*σ)) + z) ≤ U*(P*C*L*126+1)*(q*σ + z) := by
  rw [mul_assoc U (P*C*L*126+1)]
  refine mul_le_mul_of_nonneg_left ?_ hu
  have he : 0 ≤ P*C*L*126*z+q*σ := by positivity
  linarith

variable [M.BracketLaws]

set_option maxHeartbeats 1400000 in
theorem lineKernelBound (L : ℕ) {D : ℝ} (hd : 0 ≤ D)
    (ψ : ℝ → ℝ) {A U : ℝ} (ha : 1 ≤ A) (hu : 0 ≤ U)
    (hp : ∀ x, 0 ≤ ψ x) (hb : ∀ x, ψ x ≤ U) (h1 : ∀ x, |x| ≤ 1 → ψ x = 1)
    (ρ : (M.Index → ℝ) → ℝ) {r : ℝ} (hr : 1 ≤ r) {P W : ℝ≥0}
    (hreg : M.HorizontalRegular ψ ρ r P W)
    {d₀ : ℕ} {c H : ℝ} (hmax : HighMaxEstimate.{u,u} M ψ A ρ d₀ c H)
    (e : ℕ) (he : (D+2)*L ≤ (2:ℝ)^e) :
    ∃ a ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∃ m : ℕ, 1 ≤ m ∧ M.LineKernelBound L D a H c C m := by
  obtain ⟨a,hA,C,hC,m,hm,h⟩ := M.covarianceKernelSplit_uniform ψ (zero_le_one.trans ha)
    hp (h1 0 (by norm_num)) ρ hr hreg hmax e
  let P₀ := M.windowPackingConstant M.productTileDiameter a
  let U₀ := ((2*A+1)*(2:ℝ)^e*U)^2
  have hp₀ : 0 ≤ P₀ := M.windowPackingConstant_nonneg M.productTileDiameter_nonneg hA
  have hU₀ : 0 ≤ U₀ := sq_nonneg _
  have hC₀ := zero_le_one.trans hC
  refine ⟨a,hA,U₀*(P₀*C*(L:ℝ)^M.homogeneousDimension*126+1),by positivity,m,hm,?_⟩
  intro Q hQ ℓ hbase hL K N F σ B hσ
  obtain ⟨Y,hY⟩ := h Q hQ hL hbase B hσ
  refine ⟨Y,?_⟩
  intro γ c₀ R k hk b ho v hv x hx
  let g := M.sampleMap (x,v)
  let T := (2:ℝ)^e*scale L K k
  let V := M.covarianceOnGroup hL B R k
  let low := M.matrixKernelAt (M.horizontalLow ψ A ρ d₀ Q T) V g
  let high := Y.op k (M.covarianceField hL K B.data R k) (M.lineSite (v,x))
  have hdom := M.lineLeHorizontal γ hL B c₀ ψ ha (one_le_pow₀ (by norm_num)) hu hd he
    hp hb h1 R hk ho v hv x hx
  obtain ⟨hl,hsplit⟩ := (hY k hk).2.2 R g
  change M.oldLineMean γ hL B c₀ R k b v ≤ U₀ •
    horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) at hdom
  change horizontalMatrixAverage ψ A T (fun p => V (M.horizontalPoint p.1 p.2 * g)) =
    low + high at hsplit
  rw [hsplit] at hdom
  refine (covariance_operator_compare hU₀ (M.oldLineMean_nonneg γ hL B c₀ R k b v)
    hdom).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hU₀).trans ?_
  exact lineKernel_arithmetic hp₀ hC₀ hU₀ (by positivity) (by positivity) hσ
    (Real.sqrt_nonneg _)

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions

/-- The dyadic exponent is the ceiling of (n+1)/m. -/
def covarianceFrequency (m n : ℕ) : ℕ := 2^((n+m)/m)

theorem covarianceFrequency_bounds {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {β c : ℝ} (hβ : 0 ≤ β) (hc : β*m ≤ c) :
    2 ≤ covarianceFrequency m n ∧
    ((covarianceFrequency m n:ℝ)^m)*maskBand n ≤ (2:ℝ)^m ∧
    (covarianceFrequency m n:ℝ)^(-2*c) ≤ (maskBand n)^(2*β) := by
  let q := (n+m)/m
  have hu : q*m ≤ n+m := Nat.div_mul_le_self _ _
  have hl : n+1 ≤ q*m := by
    have he := Nat.mod_add_div (n+m) m
    have hr := Nat.mod_lt (n+m) hm
    rw [Nat.mul_comm m] at he
    unfold q
    omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by rw [one_mul]; omega)
  have he : (covarianceFrequency m n:ℝ) = 2^q := by
    rw [covarianceFrequency,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨?_,?_,?_⟩
  · exact (pow_one (2:ℕ)).symm.le.trans (pow_le_pow_right₀ (by decide) hq)
  · rw [he,maskBand,← pow_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [he,maskBand,Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),
      ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),← Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
    have h₁ : (((n+1:ℕ):ℝ))*β ≤ q*c := by
      have hh : ((n+1:ℕ):ℝ) ≤ (q:ℝ)*m := by exact_mod_cast hl
      exact (mul_le_mul_of_nonneg_right hh hβ).trans (by
        rw [mul_assoc,mul_comm (m:ℝ)]
        exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N n : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}

def lineOuterSite (γ : ℤ × ℤ) (L K k : ℕ) (b : M.OriginChartIndex)
    (r : M.IncidenceRow) (i : ℕ) : M.MatrixEntry :=
  (r,γ.1+b.1.1*scale L K k+i)

theorem lineWeighted_peak (γ : ℤ × ℤ) (hL : 2 ≤ L)
    (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    {J : ℝ} (hJ : 0 ≤ J)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta G (j+1) x r) ≤ 2*J)
    (Z : ℕ → M.MatrixEntry → ℝ) (P : M.MatrixEntry → ℝ)
    (hn : ∀ p, 0 ≤ P p) (hs : Summable P) (hz : ∀ k ≤ K, ∀ p, (Z k p)^2 ≤ P (M.lineSite p)) :
    M.lineWeightedSum γ G V K (fun k b r i => (Z k (M.lineOuterSite γ L K k b r i))^2) L ≤
      2*J*∑' p, P p := by
  refine (M.lineWeightedSum_bound γ hL G V hv _ (fun r x => P (M.lineSite (r,x)))
    (fun r x => hn _) ?_).trans ?_
  · intro k b hi r _ i _ _ _
    exact hz k ((M.mem_windowIndices K V _).mp hi).2.1 _
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_product _ _ (fun p => P (M.lineSite p)),← sum_image M.lineSite.injective.injOn]
    exact hs.sum_le_tsum _ fun _ _ => hn _

def WeightedLineError (L : ℕ) (D β C₀ C₁ C₂ : ℝ) : Prop :=
  ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N n : ℕ} {F : M.EntryKernel}
    (B : M.BandFactorization .P hL K N F (maskBand n)),
    ∃ E : Finset M.MatrixEntry, (E.card:ℝ) ≤ C₀*(maskBand n)^2*M.bandVolume N ∧
    ∀ {R : ℝ}, 0 ≤ R → ∃ Z : ℕ → M.MatrixEntry → ℝ, (∀ k p, 0 ≤ Z k p) ∧
      (∀ (γ : ℤ × ℤ) (c₀ : ℕ → M.OriginChartIndex → ℤ) {k : ℕ},
        k ≤ K → ∀ {b : M.OriginChartIndex}, M.LineOffset γ c₀ L K D (k,b) →
        ∀ r ∈ M.gridColumnRows γ L K k b, ∀ x ∈ Ico (γ.1+b.1.1*scale L K k)
          (γ.1+b.1.1*scale L K k+scale L K k), (r,x) ∉ E →
          ‖M.oldLineMean γ hL B c₀ R k b r‖ ≤ C₁*(1+Z k (r,x))) ∧
      ∀ (γ : ℤ × ℤ) (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
        {J : ℝ}, 0 ≤ J → (∀ x r, (∑ j ∈ range K, M.testDelta G (j+1) x r) ≤ 2*J) →
        M.lineWeightedSum γ G V K (fun k b r i => (Z k (M.lineOuterSite γ L K k b r i))^2) L ≤
          C₂*J*(Real.log (2/maskBand n))^2*(maskBand n)^(2*β)*R*M.bandVolume N/maskBand n

set_option maxHeartbeats 1000000 in
/-- The cutoff is chosen after the polynomial exponent is fixed.
The exceptional set is independent of the test and the clipping radius. -/
theorem weightedCovarianceError {D c C β : ℝ} {m : ℕ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hm : 1 ≤ m) (hβ : 0 ≤ β) (hc : β*m ≤ c) (h : M.LineKernelBound L D a H c C m) :
    ∃ C₀ ≥ (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∃ C₂ ≥ (0:ℝ), M.WeightedLineError L D β C₀ C₁ C₂ := by
  obtain ⟨C₀,h₀,C₂,h₂,hband⟩ := M.movingCovarianceBand L ha
  refine ⟨C₀,h₀,C*(2:ℝ)^m,by positivity,2*C₂*H^2,by positivity,?_⟩
  intro ℓ hbase hL K N n F B
  let Q := covarianceFrequency m n
  have hσ := maskBand_pos n
  obtain ⟨hQ,hq,hq'⟩ := covarianceFrequency_bounds hm n hβ hc
  obtain ⟨Y,hY⟩ := h hQ hbase B hσ.le
  obtain ⟨E,hE,hu⟩ := hband hbase B
  let T := E.map M.lineSite.symm.toEmbedding
  have he (p : M.MatrixEntry) : p ∈ T ↔ M.lineSite p ∈ E := by
    rw [show T = E.map M.lineSite.symm.toEmbedding from rfl,mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · exact fun hx => ⟨_,hx,M.lineSite.symm_apply_apply _⟩
  refine ⟨T,by simpa [T] using hE,?_⟩
  intro R hR
  let Z := fun k p => if p ∈ T then 0 else M.lineHighError B Y R k p
  have hn (k p) : 0 ≤ Z k p := by
    unfold Z lineHighError
    split <;> positivity
  refine ⟨Z,hn,?_,?_⟩
  · intro γ c₀ k hk b ho r hr x hx hx'
    have hz : Z k (r,x) = M.lineHighError B Y R k (r,x) := ite_eq_right hx'
    refine (hY γ c₀ R hk ho r hr x hx).trans ?_
    rw [mul_assoc C,← hz,mul_add ((2:ℝ)^m),mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add hq
      (le_mul_of_one_le_left (hn _ _) (one_le_pow₀ (by norm_num)))) hC
  · intro γ G V J hJ hv
    obtain ⟨hs,hb⟩ := hu hR Y
    have hz (k) (hk : k ≤ K) (p) : Z k p ^ 2 ≤ M.movingPeakSq B R E Y (M.lineSite p) := by
      unfold Z
      split
      next => rw [zero_pow (by decide : 2 ≠ 0)]; exact M.movingPeakSq_nonneg B R E Y _
      next hp =>
        rw [lineHighError,Real.sq_sqrt (matrixHSsq_nonneg _)]
        exact M.movingPeakSq_dominates B R E Y hk (mt (he p).mpr hp)
    refine (M.lineWeighted_peak γ hL G V hJ hv Z _ (M.movingPeakSq_nonneg B R E Y) hs hz).trans ?_
    have hv₀ : 0 ≤ M.bandVolume N :=
      mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2*J)).trans ?_
    calc
      _ ≤ 2*J*(C₂*H^2*(maskBand n)^(2*β)*(Real.log (2/maskBand n))^2*R*M.bandVolume N/maskBand n) :=
        by gcongr
      _ = _ := by ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

/-- On a set of size A the half moment of a maximal function of mass
A/s is at most a constant times A/√s. -/
theorem lineWeak_sqrt {Y : Type*} (γ : ℤ) (L K : ℕ) (W : Finset ℤ) (cells : Finset (Finset ℤ))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hGrid : ∀ I ∈ cells, ∃ k i, I = intGridInterval γ (scale L K k) i)
    (R : Finset Y) (E : Finset (Y × ℤ)) (f : Y → ℤ → ℝ≥0) {A s : ℝ}
    (hs : 0 < s) (he : (E.card:ℝ) ≤ A)
    (hf : (∑ r ∈ R, ∑ x ∈ W, (f r x:ℝ)) ≤ A/s) :
    (∑ p ∈ (R ×ˢ W) ∩ E, Real.sqrt (intervalGridMax cells (f p.1) p.2:ℝ)) ≤
      dyadicMomentConstant (1/2) 1*A/Real.sqrt s := by
  let U := (R ×ˢ W) ∩ E
  let v := fun p : Y × ℤ => (intervalGridMax cells (f p.1) p.2:ℝ)
  have hA := (Nat.cast_nonneg E.card).trans he
  have hb (ν : ℝ) (hν : 0 < ν) :
      (∑ _p ∈ U.filter (fun p => ν < v p), (1:ℝ)) ≤ A*min 1 (s*ν)⁻¹ := by
    rw [mul_min_of_nonneg _ _ hA,mul_one]
    refine le_min ?_ ?_
    · rw [sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans inter_subset_right))).trans he
    · rw [show A*(s*ν)⁻¹ = A/s/ν by ring,le_div_iff₀ hν,sum_mul]
      simp only [one_mul]
      refine le_trans ?_ hf
      refine le_trans ?_ (sum_le_sum (s := R) fun r _ => lineWeak_one γ L K W cells hW hGrid (f r) hν)
      rw [← sum_product' R W (fun r x => if ν < (intervalGridMax cells (f r) x:ℝ) then ν else 0),
        ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hν.le)
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_inter.mp hp).1,hp'⟩
  have h := scaledWeakMoment U (fun _ => 1) v (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) hA hs (fun _ _ => zero_le_one) (fun _ _ => by unfold v; positivity) hb
  simpa only [one_mul,U,v,Real.sqrt_eq_rpow] using h

theorem lineInnerMean_le_sqrt {J : Type*} [Fintype J] {t : ℕ} (ht : 0 < t)
    (u : ℕ → EuclideanSpace ℂ J) {W : ℝ}
    (hu : (t:ℝ)⁻¹ * (∑ j ∈ range t, ‖u j‖^2) ≤ W) (i : ℕ) :
    lineInnerMean t u i ≤ ‖u i‖*Real.sqrt W := by
  have ha : (t:ℝ)⁻¹ * (∑ j ∈ range t, ‖u j‖) ≤ Real.sqrt W := by
    have h := sq_sum_le_card_mul_sum_sq (s := range t) (f := fun j => ‖u j‖)
    rw [card_range] at h
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hu)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)⁻¹^2)).trans_eq ?_
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  rw [lineInnerMean,mul_left_comm,Finset.mul_sum _ _ ‖u i‖]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => norm_inner_le_norm _ _) (by positivity)

theorem badLine_scalars {J σ : ℝ} (hJ : 0 < J) (hσ : 0 < σ) (β : ℝ) :
    J * Real.sqrt (firstCut J β σ) * σ^2 / Real.sqrt (σ^3) =
      J^((3:ℝ)/2) * σ^(-β/8) := by
  rw [firstCut,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.mul_rpow hJ.le (by positivity),
    ← Real.rpow_mul hσ.le,← Real.rpow_natCast_mul hσ.le,← mul_assoc]
  rw [show J * J^((1:ℝ)/2) = J^((3:ℝ)/2) by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hJ,Real.rpow_one]]
  rw [mul_assoc,← Real.rpow_natCast σ 2,← Real.rpow_add hσ,mul_div_assoc,← Real.rpow_sub hσ]
  push_cast
  congr 2
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
    {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
    (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    (c₀ : ℕ → M.OriginChartIndex → ℤ)

def badLineTerm (E : Finset M.MatrixEntry) (k : ℕ) (b : M.OriginChartIndex)
    (r : M.IncidenceRow) (i : ℕ) : ℝ :=
  if (r,γ.1+b.1.1*scale L K k+i) ∈ E then
    lineInnerMean (scale L K k) (M.frozenLine γ hL B c₀ k b r) i else 0

def badLineMajorant (D : ℝ) (E : Finset M.MatrixEntry) (r : M.IncidenceRow) (x : ℤ) : ℝ :=
  if (r,x) ∈ E then Real.sqrt (M.lineSquareMax γ hL B V D r x) else 0

theorem badLineMajorant_sum {A : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (D : ℝ)
    (E : Finset M.MatrixEntry) (he : (E.card:ℝ) ≤ A*σ^2*M.bandVolume N) :
    (∑ r ∈ M.rawRows γ L K V, ∑ x ∈ (M.rawIntervals γ L K V).biUnion id,
      M.badLineMajorant γ hL B V D E r x) ≤
    dyadicMomentConstant (1/2) 1*((M.maskCost L D+A)*σ^2*M.bandVolume N)/Real.sqrt (σ^3) := by
  let U := M.rawIntervals γ L K V
  let W := U.biUnion id
  let S := M.rawRows γ L K V
  have hw : ∀ I ∈ U, I ⊆ W := fun I hi x hx => mem_biUnion.mpr ⟨I,hi,hx⟩
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have he' := he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (M.maskCost_nonneg L D)) (sq_nonneg _)) hV)
  have hp : (∑ r ∈ S, ∑ x ∈ W, ((M.lineEnvelope hL B D r x ^ 2 : ℝ≥0):ℝ)) ≤
      (M.maskCost L D+A)*σ^2*M.bandVolume N/σ^3 := by
    simp only [NNReal.coe_pow]
    refine (M.lineEnvelope_sum hL B hσ D S W).trans ?_
    calc
      _ = M.maskCost L D*σ^2*M.bandVolume N/σ^3 := by unfold maskCost; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (sq_nonneg _)) hV) (by positivity)
  have hm := lineWeak_sqrt γ.1 L K W U hw (M.rawIntervals_grid γ L K V) S E
    (fun r x => M.lineEnvelope hL B D r x^2) (by positivity : 0 < σ^3) he' hp
  refine le_trans (le_of_eq ?_) hm
  rw [← sum_product' S W (M.badLineMajorant γ hL B V D E)]
  unfold badLineMajorant
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp

set_option maxHeartbeats 850000 in
/-- At exceptional outer points the original inner average is
retained. Its cost uses the weak estimate at the mass scale σ³. -/
theorem badLineCost {A D β J : ℝ} (hσ : 0 < σ) (hJ : 0 < J) (hA : 0 ≤ A)
    (E : Finset M.MatrixEntry) (he : (E.card:ℝ) ≤ A*σ^2*M.bandVolume N)
    {Q : Finset M.MatrixEntry} (ha : M.ActiveRowBound hL B G D (firstCut J β σ) Q)
    (h : ∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta G (j+1) x r) ≤ 2*J) :
    M.lineWeightedSum γ G V K (M.badLineTerm γ hL B c₀ E) L ≤
      2*dyadicMomentConstant (1/2) 1*(M.maskCost L D+A)*J^((3:ℝ)/2)*M.bandVolume N*σ^(-β/8) := by
  let R := Real.sqrt (firstCut J β σ)
  let f := M.badLineMajorant γ hL B V D E
  have hn (r x) : 0 ≤ R*f r x := by
    unfold R f badLineMajorant
    split <;> positivity
  refine (M.lineWeightedSum_bound γ hL G V hv _ _ hn ?_).trans ?_
  · intro k b hi r hr i hi' x hd
    have hp := (M.mem_windowIndices K V _).mp hi
    have hf := M.frozenLine_le γ hL B c₀ hp.1 hp.2.1 (h _ hi) r hr
    let t := scale L K k
    let a := γ.1+b.1.1*t
    have he' : intGridInterval γ.1 t b.1.1 = Ico a (a+t) := by
      unfold intGridInterval a
      rw [add_mul,one_mul,add_assoc]
    have hm : Ico a (a+t) ∈ M.rawIntervals γ L K V := mem_image.mpr ⟨_,hi,he'⟩
    have hs := lineGrid_square (t := t) a (M.frozenLine γ hL B c₀ k b r)
      (M.lineEnvelope hL B D r) hf hm x (mem_Ico.mpr (by unfold x a t; omega))
    by_cases hx : (r,x) ∈ E
    · change (if (r,x) ∈ E then _ else _) ≤ R*(if (r,x) ∈ E then _ else _)
      rw [ite_eq_left hx,ite_eq_left hx]
      exact (lineInnerMean_le_sqrt (truncationScale_pos hL K k) _ hs i).trans
        (mul_le_mul_of_nonneg_right ((hf i hi').trans (ha k x r hd).2) (Real.sqrt_nonneg _))
    · rw [badLineTerm,ite_eq_right hx]
      exact hn r x
  · simp only [← Finset.mul_sum]
    have hh := M.badLineMajorant_sum γ hL B V hA hσ D E he
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
      (by positivity : 0 ≤ 2*J)).trans_eq ?_
    have ht := badLine_scalars hJ hσ β
    calc
      _ = 2*dyadicMomentConstant (1/2) 1*(M.maskCost L D+A)*M.bandVolume N*
          (J*Real.sqrt (firstCut J β σ)*σ^2/Real.sqrt (σ^3)) := by ring
      _ = _ := by rw [ht]; ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    (γ : ℤ × ℤ) (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    (L K : ℕ)

abbrev LineDatum := Σ _ : ℕ, Σ _ : M.OriginChartIndex, M.IncidenceRow × ℕ

abbrev LineTerm := ℕ → M.OriginChartIndex → M.IncidenceRow → ℕ → ℝ

def lineData : Finset M.LineDatum :=
  (range K).sigma fun j => (V (j+1)).sigma fun b =>
    M.gridColumnRows γ L K (j+1) b ×ˢ range (scale L K (j+1))

def lineEvaluation (f : M.LineTerm) (p : M.LineDatum) := f (p.1+1) p.2.1 p.2.2.1 p.2.2.2

def lineWeight (p : M.LineDatum) :=
  M.testDelta G (p.1+1) (γ.1+p.2.1.1.1*scale L K (p.1+1)+p.2.2.2) p.2.2.1

theorem lineWeightedSum_eq (f : M.LineTerm) :
    M.lineWeightedSum γ G V K f L =
      ∑ p ∈ M.lineData γ V L K, M.lineWeight γ G L K p * M.lineEvaluation f p := by
  simp only [lineData,sum_sigma,sum_product,lineWeight,lineEvaluation,lineWeightedSum]

theorem lineWeighted_nonneg (f : M.LineTerm) (hf : ∀ k b r i, 0 ≤ f k b r i) :
    0 ≤ M.lineWeightedSum γ G V K f L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (hf _ _ _ _)

theorem lineWeighted_one_add (C : ℝ) (f : M.LineTerm) :
    M.lineWeightedSum γ G V K (fun k b r i => C*(1+f k b r i)) L =
    C*(M.lineWeightedSum γ G V K (fun _ _ _ _ => 1) L + M.lineWeightedSum γ G V K f L) := by
  rw [M.lineWeightedSum_eq,M.lineWeightedSum_eq,M.lineWeightedSum_eq,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold lineEvaluation
  ring

theorem lineWeighted_cauchy [M.AxisLaws] (f g h : M.LineTerm)
    (hg : ∀ k b r i, 0 ≤ g k b r i) (hh : ∀ k b r i, 0 ≤ h k b r i)
    (hf : ∀ k b, (k,b) ∈ M.windowIndices K V → ∀ r ∈ M.gridColumnRows γ L K k b,
      ∀ i < scale L K k, (f k b r i)^2 ≤ g k b r i * h k b r i) :
    (M.lineWeightedSum γ G V K f L)^2 ≤
      M.lineWeightedSum γ G V K g L * M.lineWeightedSum γ G V K h L := by
  rw [M.lineWeightedSum_eq,M.lineWeightedSum_eq,M.lineWeightedSum_eq]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => mul_nonneg (norm_nonneg _) (hg _ _ _ _))
    (fun p _ => mul_nonneg (norm_nonneg _) (hh _ _ _ _)) ?_
  rintro ⟨j,b,r,i⟩ hp
  obtain ⟨hj,hp⟩ := mem_sigma.mp hp
  obtain ⟨hb,hp⟩ := mem_sigma.mp hp
  obtain ⟨hr,hi⟩ := mem_product.mp hp
  have hm := (M.mem_windowIndices K V (j+1,b)).mpr ⟨Nat.succ_pos _,mem_range.mp hj,hb⟩
  rw [mul_pow,mul_mul_mul_comm _ (M.lineEvaluation g _) _ _,← sq]
  exact mul_le_mul_of_nonneg_left (hf _ _ hm r hr i (mem_range.mp hi)) (sq_nonneg _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

def bandLogCost (β : ℝ) := Real.log 2*(1-maskRatio β)⁻¹

theorem maskBand_le_one (n : ℕ) : maskBand n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem maskBand_log {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Real.log (2/maskBand n)*(maskBand n)^(β/4) ≤ bandLogCost β := by
  have h := maskRatio_lt_one hβ
  have hp := (maskRatio_pos β).le
  have he : Real.log (2/maskBand n) = Real.log 2*((n:ℝ)+2) := by
    rw [maskBand,Real.log_div (by norm_num) (by positivity),Real.log_inv,Real.log_pow]
    push_cast
    ring
  rw [he,maskBand_rpow,mul_assoc,bandLogCost]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
  have hsum := summable_geometric_of_lt_one hp h
  calc
    _ = ∑ _i ∈ range (n+2), (maskRatio β)^(n+1) := by
      rw [sum_const,nsmul_eq_mul,card_range]
      push_cast
      rfl
    _ ≤ ∑ i ∈ range (n+2), (maskRatio β)^i := sum_le_sum fun i hi =>
      pow_le_pow_of_le_one hp h.le (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ _ := (hsum.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (tsum_geometric_of_lt_one hp h)

theorem maskBand_error_scale {β : ℝ} (hβ : 0 < β) (n : ℕ) (J : ℝ) :
    let σ := maskBand n
    (Real.log (2/σ))^2*σ^(2*β)*secondCut J β σ/σ ≤
      (bandLogCost β)^2*J^2*σ^(-2+β/2) := by
  intro σ
  have hσ : 0 < σ := maskBand_pos n
  have hl : 0 ≤ Real.log (2/σ) :=
    Real.log_nonneg ((one_le_div hσ).mpr ((maskBand_le_one n).trans (by norm_num)))
  have hu := pow_le_pow_left₀ (mul_nonneg hl (Real.rpow_nonneg hσ.le (β/4))) (maskBand_log hβ n) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (sq_nonneg J)) (by positivity : 0 ≤ σ^(-2+β/2)))
  refine le_of_eq ?_
  change _ = (Real.log (2/σ)*σ^(β/4))^2*J^2*σ^(-2+β/2)
  rw [secondCut,mul_pow,← Real.rpow_mul_natCast hσ.le]
  have he : σ^(2*β)*σ^(-1-β)/σ = σ^(β/4*((2:ℕ):ℝ))*σ^(-2+β/2) := by
    rw [← Real.rpow_add hσ,← Real.rpow_add hσ,← Real.rpow_sub_one hσ.ne']
    push_cast
    congr 1
    ring
  calc
    _ = (Real.log (2/σ))^2*J^2*(σ^(2*β)*σ^(-1-β)/σ) := by ring
    _ = _ := by rw [he]; ring

theorem lineMoment_cost {σ β J V C B M E Z X Y : ℝ}
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hβ : β ≤ 1/2) (hJ : 1 ≤ J)
    (hV : 0 ≤ V) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hZ : 0 ≤ Z) (hX : 0 ≤ X)
    (hm : M ≤ C*J*V) (he : E ≤ C*J*V/σ)
    (hz : Z ≤ C*J^3*V*σ^(-2+β/2))
    (hx : X^2 ≤ M*Z) (hy : Y^2 ≤ E*(B*(M+X))) :
    Y ≤ Real.sqrt (2*B)*C*J^((3:ℝ)/2)*V*σ^(-1+β/8) := by
  have hj := zero_lt_one.trans_le hJ
  let W := C*J^2*V*σ^(-1+β/4)
  have hx' : X ≤ W := by
    rw [← sq_le_sq₀ hX (by unfold W; positivity)]
    refine (hx.trans (mul_le_mul hm hz hZ (by positivity))).trans_eq ?_
    unfold W
    rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hσ.le]
    push_cast
    rw [show (-1+β/4)*2 = -2+β/2 by ring]
    ring
  have hm' : M ≤ W := by
    have hp : 1 ≤ σ^(-1+β/4) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ hσ' (by linarith)
    refine hm.trans ?_
    unfold W
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hp)
    gcongr
    nlinarith
  have hmx : M+X ≤ 2*W := by linarith
  refine (le_abs_self Y).trans ?_
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  refine (hy.trans (mul_le_mul he (mul_le_mul_of_nonneg_left hmx hB)
    (by positivity) (by positivity))).trans_eq ?_
  unfold W
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hj.le,← Real.rpow_mul_natCast hσ.le]
  push_cast
  rw [show (3:ℝ)/2*2 = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (-1+β/8)*2 = (-1+β/4)-1 by ring,Real.rpow_sub_one hσ.ne']
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem clippedInnerMean_sq_le {I : Type*} [Fintype I] [DecidableEq I]
    {t i : ℕ} {R C : ℝ} {u : ℕ → EuclideanSpace ℂ I} {A : Matrix I I ℂ}
    (h : clippedInnerMean R t u i ≤ Real.sqrt (rowQuadratic (u i) A)) (ha : ‖A‖ ≤ C) :
    clippedInnerMean R t u i ^ 2 ≤ ‖u i‖^2 * C := by
  have hc := (norm_nonneg _).trans ha
  have hn : 0 ≤ clippedInnerMean R t u i :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  have hh := (rowQuadratic_le_operator (u i) A).trans
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  refine (pow_le_pow_left₀ hn (h.trans (Real.sqrt_le_sqrt hh)) 2).trans_eq ?_
  rw [Real.sq_sqrt (by positivity),mul_comm]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N n : ℕ}
    {F : M.EntryKernel} (B : M.BandFactorization .P hL K N F (maskBand n))
    (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    (c₀ : ℕ → M.OriginChartIndex → ℤ)

def goodClippedTerm (R : ℝ) (E : Finset M.MatrixEntry) (k : ℕ) (b : M.OriginChartIndex)
    (r : M.IncidenceRow) (i : ℕ) : ℝ :=
  if M.lineOuterSite γ L K k b r i ∈ E then 0
  else clippedInnerMean R (scale L K k) (M.frozenLine γ hL B c₀ k b r) i

def goodLineConstant (L : ℕ) (D A β C₂ : ℝ) :=
  2*A + 2*M.maskCost L D + C₂*(bandLogCost β)^2

theorem goodLineConstant_nonneg (L : ℕ) (D β : ℝ) {A C₂ : ℝ} (hA : 0 ≤ A) (h₂ : 0 ≤ C₂) :
    0 ≤ M.goodLineConstant L D A β C₂ := by
  have hm := M.maskCost_nonneg L D
  unfold goodLineConstant
  positivity

set_option maxHeartbeats 1800000 in
/-- Two uses of weighted Cauchy–Schwarz suffice. The first integrates
the covariance error and the second pairs it with the unclipped row energy. -/
theorem goodLineCost {D A β J C₀ C₁ C₂ : ℝ} {ℓ : ℕ} (hbase : L = 2^ℓ)
    (hJ : 1 ≤ J) (hβ : 0 < β) (hβ' : β ≤ 1/2) (hA : 0 ≤ A)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hw : M.WeightedLineError L D β C₀ C₁ C₂)
    (Q : Finset M.MatrixEntry) (hq : (Q.card:ℝ) ≤ A*M.bandVolume N)
    (hs : ∀ k x r, 0 < M.testDelta G k x r → (r,x) ∈ Q)
    (h : ∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta G (j+1) x r) ≤ 2*J) :
    ∃ E : Finset M.MatrixEntry, (E.card:ℝ) ≤ C₀*(maskBand n)^2*M.bandVolume N ∧
    M.lineWeightedSum γ G V K (M.goodClippedTerm γ hL B c₀ (secondCut J β (maskBand n)) E) L ≤
      Real.sqrt (2*C₁)*M.goodLineConstant L D A β C₂*J^((3:ℝ)/2)*M.bandVolume N*
        (maskBand n)^(-1+β/8) := by
  let σ := maskBand n
  let R := secondCut J β σ
  let C := M.goodLineConstant L D A β C₂
  have hσ : 0 < σ := maskBand_pos n
  have hj := zero_lt_one.trans_le hJ
  have hc : 0 ≤ C := M.goodLineConstant_nonneg L D β hA h₂
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  obtain ⟨E,hE,hR⟩ := hw hbase B
  obtain ⟨Z,hZ,hline,hweight⟩ := hR (show 0 ≤ R by unfold R secondCut; positivity)
  refine ⟨E,hE,?_⟩
  obtain ⟨hclip,hm,he⟩ := M.lineCovariance γ hL B G V c₀ hσ hj.le Q hs h hv R
  let X : M.LineTerm := fun k b r i => Z k (M.lineOuterSite γ L K k b r i)
  let U : M.LineTerm := fun k b r i => ‖M.frozenLine γ hL B c₀ k b r i‖^2
  have hx := M.lineWeighted_cauchy γ G V L K X (fun _ _ _ _ => 1)
    (fun k b r i => X k b r i ^ 2) (fun _ _ _ _ => zero_le_one) (fun _ _ _ _ => sq_nonneg _)
    (by intros; rw [one_mul])
  have hx' (k b r i) : 0 ≤ C₁*(1+X k b r i) := mul_nonneg h₁ (add_nonneg zero_le_one (hZ _ _))
  have hy := M.lineWeighted_cauchy γ G V L K (M.goodClippedTerm γ hL B c₀ R E) U
    (fun k b r i => C₁*(1+X k b r i)) (fun _ _ _ _ => sq_nonneg _) hx' (by
      intro k b hi r hr i hi'
      unfold goodClippedTerm
      split
      next =>
        rw [zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (sq_nonneg _) (hx' k b r i)
      next hout =>
        have hk := ((M.mem_windowIndices K V _).mp hi).2.1
        exact clippedInnerMean_sq_le (hclip k b r i)
          (hline γ c₀ (k := k) hk (b := b) (h _ hi) r hr
            (γ.1+b.1.1*scale L K k+i) (mem_Ico.mpr (by omega)) hout))
  rw [M.lineWeighted_one_add] at hy
  have hd := M.maskCost_nonneg L D
  have hb := mul_nonneg h₂ (sq_nonneg (bandLogCost β))
  refine lineMoment_cost hσ (maskBand_le_one n) hβ' hJ hV hc h₁
    (M.lineWeighted_nonneg γ G V L K _ fun _ _ _ _ => zero_le_one)
    (M.lineWeighted_nonneg γ G V L K _ fun _ _ _ _ => sq_nonneg _)
    (M.lineWeighted_nonneg γ G V L K X fun _ _ _ _ => hZ _ _) ?_ ?_ ?_ hx hy
  · have ha : 2*A ≤ C := by unfold C goodLineConstant; linarith
    refine (hm.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans ?_
    rw [show 2*J*(A*M.bandVolume N) = 2*A*J*M.bandVolume N by ring]
    gcongr
  · have ha : 2*M.maskCost L D ≤ C := by unfold C goodLineConstant; linarith
    refine he.trans ?_
    calc
      _ = 2*M.maskCost L D*J*M.bandVolume N/σ := by unfold maskCost; ring
      _ ≤ _ := by gcongr
  · have ha : C₂*(bandLogCost β)^2 ≤ C := by unfold C goodLineConstant; linarith
    refine (hweight γ G V hj.le hv).trans ?_
    calc
      _ = C₂*J*M.bandVolume N*((Real.log (2/σ))^2*σ^(2*β)*secondCut J β σ/σ) := by
        unfold R σ
        ring
      _ ≤ C₂*J*M.bandVolume N*((bandLogCost β)^2*J^2*σ^(-2+β/2)) :=
        mul_le_mul_of_nonneg_left (maskBand_error_scale hβ n J) (by positivity)
      _ = C₂*(bandLogCost β)^2*J^3*M.bandVolume N*σ^(-2+β/2) := by ring
      _ ≤ _ := by gcongr

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def RawTestVariation (L : ℕ) (D A β C : ℝ) : Prop :=
  ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N n : ℕ} {F : M.EntryKernel}
    (B : M.BandFactorization .P hL K N F (maskBand n)) (γ : ℤ × ℤ)
    (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    (c₀ : ℕ → M.OriginChartIndex → ℤ) {J : ℝ}, 1 ≤ J →
    ∀ Q : Finset M.MatrixEntry, (Q.card:ℝ) ≤ A*M.bandVolume N →
      M.ActiveRowBound hL B G D (firstCut J β (maskBand n)) Q →
      (∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.testDelta G (j+1) x r) ≤ 2*J) →
      M.rawLineTotal γ hL B G V c₀ ≤ C*J^((3:ℝ)/2)*M.bandVolume N*(maskBand n)^(-1+β/8)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L : ℕ} {D A β C₀ C₁ C₂ : ℝ}

omit [M.AxisLaws] in
set_option maxHeartbeats 800000 in
theorem rawLineTotal_split (γ : ℤ × ℤ) (hL : 2 ≤ L) {K N n : ℕ}
    {F : M.EntryKernel} (B : M.BandFactorization .P hL K N F (maskBand n))
    (G : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    (c₀ : ℕ → M.OriginChartIndex → ℤ) (E : Finset M.MatrixEntry) (R : ℝ) :
    M.rawLineTotal γ hL B G V c₀ ≤
      M.lineWeightedSum γ G V K (M.badLineTerm γ hL B c₀ E) L +
      M.lineWeightedSum γ G V K (M.goodClippedTerm γ hL B c₀ R E) L +
      M.clipLoss γ hL B G V c₀ R (fun _ x r => (r,x) ∉ E) := by
  simp only [rawLineTotal,rawLineWindow,linePairCost,lineWeightedSum,clipLoss,clipWindowLoss,
    goodClippedTerm,badLineTerm,lineOuterSite,← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => sum_le_sum fun r _ =>
    sum_le_sum fun i _ => ?_
  by_cases hp : (r,γ.1+b.1.1*scale L K (j+1)+i) ∈ E
  · simp [hp]
  · simp only [hp,ite_false,not_false_eq_true,ite_true,mul_zero,zero_add]
    rw [← mul_add,add_comm (clippedInnerMean _ _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact sub_le_iff_le_add.mp (le_abs_self _)

set_option maxHeartbeats 1500000 in
/-- The same constant bounds every dyadic band and every origin.
The hypotheses on the test refer only to the support and size of its changes. -/
theorem rawTestVariation (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hA : 0 ≤ A) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hw : M.WeightedLineError L D β C₀ C₁ C₂) :
    ∃ C ≥ (0:ℝ), M.RawTestVariation L D A β C := by
  let B₀ := 2*dyadicMomentConstant (1/2) 1*(M.maskCost L D+C₀)
  let B₁ := Real.sqrt (2*C₁)*M.goodLineConstant L D A β C₂
  let B₂ := 2*dyadicMomentConstant (3/4) 1*(M.maskCost L D+A)
  have hm := M.maskCost_nonneg L D
  have hb₀ : 0 ≤ B₀ := by
    have ht := dyadicMomentConstant_pos (by norm_num : (1:ℝ)/2 < 1) zero_le_one
    unfold B₀
    positivity
  have hb₁ : 0 ≤ B₁ :=
    mul_nonneg (Real.sqrt_nonneg _) (M.goodLineConstant_nonneg L D β hA h₂)
  have hb₂ : 0 ≤ B₂ := by
    have ht := dyadicMomentConstant_pos (by norm_num : (3:ℝ)/4 < 1) zero_le_one
    unfold B₂
    positivity
  refine ⟨B₀+B₁+B₂,by positivity,?_⟩
  intro ℓ hbase hL K N n F B γ G V c₀ J hJ Q hq ha h hv
  have hj := zero_lt_one.trans_le hJ
  have hσ := maskBand_pos n
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  obtain ⟨E,he,hg⟩ := M.goodLineCost γ hL B G V c₀ hbase hJ hβ hβ' hA h₁ h₂ hw Q hq
    (fun k x r ht => (ha k x r ht).1) h hv
  have hbad := M.badLineCost γ hL B G V c₀ hσ hj h₀ E he ha h hv
  have hclip := M.clipTail γ hL B G V c₀ hσ hj hA Q hq ha h hv (fun _ x r => (r,x) ∉ E)
  have hb : (maskBand n)^(-β/8) ≤ (maskBand n)^(-1+β/8) :=
    Real.rpow_le_rpow_of_exponent_ge hσ (maskBand_le_one n) (by linarith)
  have hj' : J ≤ J^((3:ℝ)/2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (1:ℝ) ≤ 3/2)
  refine (M.rawLineTotal_split γ hL B G V c₀ E (secondCut J β (maskBand n))).trans ?_
  refine ((add_le_add (add_le_add hbad hg) hclip).trans ?_)
  calc
    _ ≤ B₀*J^((3:ℝ)/2)*M.bandVolume N*(maskBand n)^(-1+β/8) +
        B₁*J^((3:ℝ)/2)*M.bandVolume N*(maskBand n)^(-1+β/8) +
        B₂*J^((3:ℝ)/2)*M.bandVolume N*(maskBand n)^(-1+β/8) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity :
        0 ≤ B₀*J^((3:ℝ)/2)*M.bandVolume N)) le_rfl)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hj' hb₂) hV) (by positivity))
    _ = _ := by ring

theorem rawTestVariation_of_kernel {a H c C : ℝ} {m : ℕ} (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hm : 1 ≤ m) (hA : 0 ≤ A) (hβ : 0 < β) (hβ' : β ≤ 1/2) (hc : β*m ≤ c)
    (h : M.LineKernelBound L D a H c C m) :
    ∃ C ≥ (0:ℝ), M.RawTestVariation L D A β C := by
  obtain ⟨C₀,h₀,C₁,h₁,C₂,h₂,hw⟩ := M.weightedCovarianceError ha hC hm hβ.le hc h
  exact M.rawTestVariation hβ hβ' hA h₀ h₁ h₂ hw

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

def swapAxes : GradedModel d :=
  { M with
    xIndex := M.yIndex
    yIndex := M.xIndex
    distinct := M.distinct.symm
    xWeight := M.yWeight
    yWeight := M.xWeight
    horizontal := fun i hi => (M.horizontal i hi).symm }

theorem swapAxes_twice : M.swapAxes.swapAxes = M := by cases M; rfl

instance swappedProduct [M.ProductLaws] : M.swapAxes.ProductLaws where
  assoc := by
    apply Point.ext
    funext i
    exact congrArg (fun g => g.coord i) (ProductLaws.assoc (M := M))
  leftId := by
    apply Point.ext
    funext i
    exact congrArg (fun g => g.coord i) (ProductLaws.leftId (M := M))
  leftInv := by
    apply Point.ext
    funext i
    exact congrArg (fun g => g.coord i) (ProductLaws.leftInv (M := M))

instance swappedAxes [M.AxisLaws] : M.swapAxes.AxisLaws where
  add i hi := by
    apply Point.ext
    funext j
    exact congrArg (fun g => g.coord j) (AxisLaws.add (M := M) i hi.symm)

variable [M.ProductLaws]

def exchangePoint {R : Type*} [CommRing R] : M.Point R ≃* M.swapAxes.Point R where
  toFun g := ⟨g.coord⟩
  invFun g := ⟨g.coord⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def exchangeVertical {R : Type*} [CommRing R] :
    M.Vertical (R := R) ≃ M.swapAxes.Vertical (R := R) where
  toFun u := ⟨M.exchangePoint u.val,by
    apply Multiplicative.toAdd.injective
    exact congrArg Prod.swap (congrArg Multiplicative.toAdd u.property)⟩
  invFun u := ⟨M.exchangePoint.symm u.val,by
    apply Multiplicative.toAdd.injective
    exact congrArg Prod.swap (congrArg Multiplicative.toAdd u.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

namespace BracketTree

def exchange : BracketTree → BracketTree
  | .x => .y
  | .y => .x
  | .bracket a b => .bracket a.exchange b.exchange

theorem exchange_leaves (t : BracketTree) : t.exchange.leaves = t.leaves := by
  induction t <;> simp_all [exchange,leaves]

end BracketTree

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem exchange_bracket {R : Type*} [CommRing R] (t : BracketTree)
    (a : Fin t.leaves → R) (b : Fin t.exchange.leaves → R)
    (h : ∀ i j, i.val = j.val → a i = b j) :
    M.exchangePoint (M.bracketValue t a) = M.swapAxes.bracketValue t.exchange b := by
  induction t with
  | x | y =>
    simp only [bracketValue,BracketTree.exchange,BracketTree.evaluate]
    rw [h ⟨0,by decide⟩ ⟨0,by decide⟩ rfl]
    rfl
  | bracket l r ihl ihr =>
    have hl := ihl (a ∘ Fin.castAdd r.leaves) (b ∘ Fin.castAdd r.exchange.leaves)
      (fun i j he => h _ _ he)
    have hr := ihr (a ∘ Fin.natAdd l.leaves) (b ∘ Fin.natAdd l.exchange.leaves)
      (fun i j he => h _ _ (by simp [Fin.val_natAdd,he,BracketTree.exchange_leaves]))
    unfold bracketValue at hl hr ⊢
    simp only [BracketTree.exchange,BracketTree.evaluate,map_mul,map_inv,hl,hr]

instance swappedBracket [M.BracketLaws] : M.swapAxes.BracketLaws where
  witness i := by
    obtain ⟨t,m,ht,hm,hw⟩ := BracketLaws.witness (M := M) i
    refine ⟨t.exchange,m,t.exchange_leaves.trans ht,hm,?_⟩
    intro j hj
    let e := finCongr t.exchange_leaves.symm
    let φ : MvPolynomial (Fin t.leaves) ℤ →+* MvPolynomial (Fin t.exchange.leaves) ℤ :=
      (MvPolynomial.rename e).toRingHom
    let f : Fin t.leaves → MvPolynomial (Fin t.exchange.leaves) ℤ := MvPolynomial.X ∘ e
    have he := congrArg (fun g => g.coord j)
      (M.map_bracketValue φ t (MvPolynomial.X : Fin t.leaves → MvPolynomial (Fin t.leaves) ℤ))
    have he' : φ ∘ (MvPolynomial.X : Fin t.leaves → MvPolynomial (Fin t.leaves) ℤ) = f := by
      ext1 i
      simp [φ,f]
    rw [he'] at he
    change φ ((M.bracketValue t (MvPolynomial.X : Fin t.leaves → MvPolynomial (Fin t.leaves) ℤ)).coord j) =
      (M.bracketValue t f).coord j at he
    have h := M.exchange_bracket t f MvPolynomial.X (fun a b hab =>
      congrArg MvPolynomial.X (show e a = b from Fin.ext hab))
    rw [← h]
    change (M.bracketValue t f).coord j = _
    rw [← he,hw j hj]
    have hp : (∏ a, f a) = ∏ b : Fin t.exchange.leaves, (MvPolynomial.X b :
        MvPolynomial (Fin t.exchange.leaves) ℤ) :=
      Fintype.prod_equiv e _ _ (fun a => rfl)
    split_ifs <;> try contradiction
    · rw [map_mul,map_prod]
      simpa [φ,f] using congrArg (fun p => MvPolynomial.C m * p) hp
    · exact map_zero φ

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 1400000 in
/-- Use a fixed smooth cutoff equal to one on the unit interval and the
normalized density from the walk comparison. The maximal estimate
then applies to every band with the same decay exponent. -/
theorem lineKernelBound_exists (L : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ a ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∃ c > (0:ℝ), ∃ H : ℝ, ∃ m : ℕ, 1 ≤ m ∧
      M.LineKernelBound L D a H c C m := by
  let _ := M.finiteIndex
  let ψ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hd : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hp (x : ℝ) : 0 ≤ ψ x := ψ.nonneg
  have h1 (x : ℝ) (hx : |x| ≤ 1) : ψ x = 1 := by
    apply ψ.one_of_mem_closedBall
    rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  have h0 := h1 0 (by norm_num)
  have hs (x : ℝ) (hx : 2 < |x|) : ψ x = 0 := by
    apply ψ.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hx.le
  obtain ⟨hρ,hc,hm,hpρ,_⟩ := M.walkDensity_properties
  obtain ⟨P,hP⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hρ (by simp)
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous hρ.continuous
  let W := b.toNNReal
  have hW (x) : ‖M.walkDensity x‖ ≤ (W:ℝ) := (hb x).trans (Real.le_coe_toNNReal _)
  have hρ' : ContDiff ℝ 1 M.walkDensity := hρ.of_le (by simp)
  obtain ⟨r,hr,K,hreg⟩ := M.horizontalRegular ψ hd hp h0 (by norm_num : (0:ℝ) ≤ 2) hs
    M.walkDensity P W hρ' hP hpρ hW hm (by norm_num : (1:ℝ) ≤ 2) M.walkDensity_zero
  obtain ⟨d₀,_,c,hc,H,_,_,_,_,_,hmax,_⟩ := fixedInputMax.{u,u} M ψ hd hp h0
    (by norm_num : (0:ℝ) ≤ 2) hs M.walkDensity P W hρ' hP hpρ hW hm
    (by norm_num : (1:ℝ) ≤ 2) M.walkDensity_zero
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt ((D+2)*L) (one_lt_two (α := ℝ))
  obtain ⟨a,ha,C,hC,m,hm,h⟩ := M.lineKernelBound L hD ψ
    (by norm_num : (1:ℝ) ≤ 2) zero_le_one hp (fun _ => ψ.le_one) h1
    M.walkDensity hr hreg hmax e he.le
  exact ⟨a,ha,C,hC,c,hc,H,m,hm,h⟩

/-- The forward and reverse estimates use one exponent. Each line sum
is expressed in the coordinates of its own order. -/
theorem rawTestVariation_both (L : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∀ A ≥ (0:ℝ),
      (∃ C ≥ (0:ℝ), M.RawTestVariation L D A β C) ∧
      (∃ C ≥ (0:ℝ), M.swapAxes.RawTestVariation L D A β C) := by
  obtain ⟨a,ha,C,hC,c,hc,H,m,hm,h⟩ := M.lineKernelBound_exists L hD
  obtain ⟨b,hb,U,hU,u,hu,F,n,hn,g⟩ := M.swapAxes.lineKernelBound_exists L hD
  obtain ⟨q,hq,hq₁,hq₂,z,hz,hz₁,hz₂,hβ,hβ'⟩ := commonMask_exponents hc hu m n
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hmul (j : ℕ) (hj : j ≤ q) : z/q*j ≤ z := by
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hβ.le).trans_eq
      (div_mul_cancel₀ _ hq'.ne')
  refine ⟨z/q,hβ,hβ',?_⟩
  intro A hA
  exact ⟨M.rawTestVariation_of_kernel ha hC hm hA hβ hβ' ((hmul m hq₁).trans hz₁) h,
    M.swapAxes.rawTestVariation_of_kernel hb hU hn hA hβ hβ' ((hmul n hq₂).trans hz₂) g⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {J : Type*} [Fintype J]

theorem inner_sampleFactor (U V : J → ℂ) (f g : ℂ) :
    ⟪star f • WithLp.toLp 2 U,g • WithLp.toLp 2 V⟫_ℂ =
      star (sampleFactorEntry U V) * (f*g) := by
  rw [inner_smul_left,inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [sampleFactorEntry,star_sum,star_mul,star_star,WithLp.ofLp_toLp,
    dotProduct,Pi.star_apply,Complex.star_def,starRingEnd_self_apply]
  ring

theorem sampleFactor_row {t : ℕ} (ht : 0 < t) (e : ℕ)
    (U V : ℕ → J → ℂ) (f g : ℕ → ℂ) :
    (t:ℂ)⁻¹ * (∑ i ∈ range t, ∑ l ∈ range t, sign e t i * sign 1 t l *
      (star (sampleFactorEntry (U i) (V l)) * (f i * g l))) =
      (t:ℂ) * ⟪sampleMean t (sign e t) (fun i => star (f i) • WithLp.toLp 2 (U i)),
        sampleMean t (sign 1 t) (fun l => g l • WithLp.toLp 2 (V l))⟫_ℂ := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp_rw [← inner_sampleFactor]
  simp only [sampleMean,inner_smul_left,inner_smul_right,map_inv₀,map_natCast,sum_inner,
    inner_sum,horizontalSign_conj,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  field_simp

variable {I R : Type*}

def signedRowPair {J : Type*} [Fintype J] (t e : ℕ)
    (W : I → Finset R) (χ : I → R → ℂ)
    (u v : I → R → ℕ → EuclideanSpace ℂ J) (b : I) :=
  ∑ r ∈ W b, χ b r * ((t:ℂ) * ⟪sampleMean t (sign e t) (u b r),
    sampleMean t (sign 1 t) (v b r)⟫_ℂ)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def rowSign (t e : ℕ) (a : ℤ) (r : M.IncidenceRow) : ℂ := sign e t (r.1-a).toNat

def signedOperators (t e e' : ℕ) (a b c : ℤ) (F : M.TestEntry) (S : M.EntryKernel) :
    M.SampleOperators where
  T := M.testMatrix t F
  S := M.columnScale t • S
  u := M.rowSign t e a
  v := M.rowSign t e' b
  w z := sign 1 t (z-c).toNat
  left _ := (horizontalSign_norm _ _ _).le
  middle _ := (horizontalSign_norm _ _ _).le
  right _ := (horizontalSign_norm _ _ _).le

theorem signedRow_sum {t : ℕ} (ht : 0 < t) (e : ℕ) (a b : ℤ)
    {m : M.Vertical (R := ℤ)} (r : M.IncidenceRow) (hr : r ∈ M.sampleWindow t a b m)
    (F : M.TestEntry) (f : M.IncidenceRow → ℂ) :
    (∑ x ∈ M.sampleRectangle t a b m,
      M.rowSign t e a x * M.testMatrix t F (x,r) * f x) =
      ∑ i ∈ range t, sign e t i * ((t:ℂ)⁻¹ * F (a+i) r) * f (M.referenceRow (a+i) r) := by
  have hx (u) (hu : u ∈ M.sampleRectangle t a b m) : u.1 ∈ Ico a (a+t) := by
    have hm := mem_Ico.mp ((M.mem_sampleRectangle t a b m u).mp hu).1
    rw [mem_Ico]
    omega
  have h := congrArg star (M.testMatrix_sum r F (fun x => star (M.rowSign t e a x*f x))
    (fun x h => M.sampleWindow_left ht h hr) hx)
  simp only [star_sum,star_mul,star_star] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [show M.rowSign t e a (M.referenceRow (a+i) r) = sign e t i by
      simp [rowSign,referenceRow]]
    ring

theorem columnScale_cancel {t : ℕ} (ht : 0 < t) :
    (t:ℂ)^M.homogeneousDimension * M.columnScale t /
      ((Real.sqrt ((t:ℝ)^M.rowDimension) * Real.sqrt (t:ℝ) : ℝ):ℂ) = 1 := by
  have h := M.columnScale_norm ht
  rw [columnScale,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h
  rw [columnScale,div_eq_mul_inv,← Complex.ofReal_inv,mul_inv,
    ← Real.sqrt_inv,← Real.sqrt_inv,mul_assoc,← sq]
  exact_mod_cast h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {t : ℕ} (e e' : ℕ) (a b c : ℤ) (m : M.Vertical (R := ℤ))
variable (F : M.TestEntry) (S : M.EntryKernel) (E : ℤ → M.IncidenceRow → M.IncidenceRow → ℂ)

def matrixTerm (t : ℕ) (r : M.IncidenceRow) (l i : ℕ) :=
  sign e t i * sign 1 t l *
    (star (E (c+l) (M.referenceRow (a+i) r) r) * (F (a+i) r*S (r,c+l)))

def matrixChartForm (t : ℕ) :=
  ∑ r ∈ M.sampleWindow t a b m, M.rowSign t e' b r *
    ((t:ℂ)⁻¹ * ∑ i ∈ range t, ∑ l ∈ range t, M.matrixTerm e a c F S E t r l i)

theorem replacement_row (ht : 0 < t) (l : ℕ)
    (r : M.IncidenceRow) (hr : r ∈ M.sampleWindow t a b m) :
    let G := M.signedOperators t e e' a b c F S
    (∑ x ∈ M.sampleRectangle t a b m,
      star (E (c+l) x r) * (G.u x * G.T (x,r) * G.v r * G.S (r,c+l) * G.w (c+l))) =
      M.columnScale t * (M.rowSign t e' b r *
        ((t:ℂ)⁻¹ * ∑ i ∈ range t, M.matrixTerm e a c F S E t r l i)) := by
  intro G
  let f := fun x => star (E (c+l) x r) * G.v r * G.S (r,c+l) * G.w (c+l)
  refine Eq.trans ?_ ((M.signedRow_sum ht e a b r hr F f).trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    unfold f G
    simp only [signedOperators]
    ring
  · simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [f,G,signedOperators,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
      Int.toNat_natCast,matrixTerm]
    ring

set_option maxHeartbeats 900000 in
theorem replacement_identity (ht : 0 < t) :
    let G := M.signedOperators t e e' a b c F S
    (t:ℂ)^M.homogeneousDimension *
      replacementSum (M.sampleRectangle t a b m) (M.sampleWindow t a b m) (Ico c (c+t))
        E G.T G.S G.u G.v G.w ((t:ℝ)^M.rowDimension) t =
      M.matrixChartForm e e' a b c m F S E t := by
  intro G
  let f := fun (l : ℕ) (r : M.IncidenceRow) => M.rowSign t e' b r *
    ((t:ℂ)⁻¹ * ∑ i ∈ range t, M.matrixTerm e a c F S E t r l i)
  have he :
      (∑ z ∈ Ico c (c+t), ∑ x ∈ M.sampleRectangle t a b m, ∑ r ∈ M.sampleWindow t a b m,
        star (E z x r) * (G.u x * G.T (x,r) * G.v r * G.S (r,z) * G.w z)) =
      M.columnScale t * M.matrixChartForm e e' a b c m F S E t := by
    rw [sum_sample_interval]
    refine Eq.trans (b := M.columnScale t * ∑ l ∈ range t, ∑ r ∈ M.sampleWindow t a b m, f l r) ?_ ?_
    · rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun r hr => M.replacement_row e e' a b c m F S E ht l r hr
    · congr 1
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      unfold f
      rw [← mul_sum,← mul_sum,sum_comm]
  rw [replacementSum,he,← mul_div_assoc,← mul_assoc,mul_div_right_comm,M.columnScale_cancel ht,
    one_mul]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {I R J : Type*} [Fintype J]

theorem columnSquareSum_nonneg (V : Finset I) (W : I → Finset R) (t : ℕ) (χ : ℕ → ℂ)
    (u : I → R → ℕ → EuclideanSpace ℂ J) :
    0 ≤ columnSquareSum V W t χ u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem signedRowPair_le (t e : ℕ) (V : Finset I)
    (W : I → Finset R) (χ : I → R → ℂ) (hχ : ∀ b r, ‖χ b r‖ = 1)
    (u v : I → R → ℕ → EuclideanSpace ℂ J) :
    (∑ b ∈ V, ‖signedRowPair t e W χ u v b‖) ≤
      Real.sqrt (columnSquareSum V W t (sign e t) u) *
        Real.sqrt (columnSquareSum V W t (sign 1 t) v) := by
  let f := fun b r => (t:ℝ)*‖sampleMean t (sign e t) (u b r)‖^2
  let g := fun b r => (t:ℝ)*‖sampleMean t (sign 1 t) (v b r)‖^2
  have hf (b r) : 0 ≤ f b r := by unfold f; positivity
  have hg (b r) : 0 ≤ g b r := by unfold g; positivity
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le V
    (fun b => sum_nonneg (s := W b) (fun r _ => hf b r))
    (fun b => sum_nonneg (s := W b) (fun r _ => hg b r)))
  refine sum_le_sum fun b _ => (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le (W b) (hf b) (hg b))
  refine sum_le_sum fun r _ => ?_
  rw [norm_mul,hχ,one_mul,norm_mul,Complex.norm_natCast]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),
    mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem matrixChartForm_sub (e e' : ℕ) (a b c : ℤ) (m : M.Vertical (R := ℤ))
    (F : M.TestEntry) (S : M.EntryKernel) (E E' : ℤ → M.IncidenceRow → M.IncidenceRow → ℂ)
    (t : ℕ) :
    M.matrixChartForm e e' a b c m F S (fun z x y => E z x y - E' z x y) t =
      M.matrixChartForm e e' a b c m F S E t - M.matrixChartForm e e' a b c m F S E' t := by
  simp only [matrixChartForm,matrixTerm,star_sub,sub_mul,mul_sub,sum_sub_distrib]

variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

variable (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ)

def bandChart (P : ℕ → M.EntryKernel) (e e' L K : ℕ) (k : ℕ) (b : M.OriginChartIndex)
    (S : ℕ → M.EntryKernel) :=
  let t := scale L K k
  M.matrixChartForm e e' (γ.1+b.1.1*t) (γ.2+b.1.2*t) (c k b) b.2
    (H (k+1)-C (k+1)) (S (k+1)) (fun z x _ => P (k+1) (x,z)) t

def bandOperators (e e' k : ℕ) (b : M.OriginChartIndex) :=
  let t := scale L K k
  M.signedOperators t e e' (γ.1+b.1.1*t) (γ.2+b.1.2*t) (c k b)
    (H (k+1)-C (k+1)) (M.truncateLevels .S hL K G τ (k+1))

def bandPair (e e' k : ℕ) :=
  let t := scale L K k
  signedRowPair t e (M.gridColumnRows γ L K k)
    (fun b => M.rowSign t e' (γ.2+b.1.2*t))
    (M.leftInput γ hL B H C c c₀ false k) (M.columnInput γ hL B G τ c a₀ false k)

set_option maxHeartbeats 950000 in
theorem bandPair_eq (e e' k : ℕ) (b : M.OriginChartIndex) :
    let t := scale L K k
    let a := γ.1+b.1.1*t
    let y := γ.2+b.1.2*t
    M.matrixChartForm e e' a y (c k b) b.2 (H (k+1)-C (k+1))
      (M.truncateLevels .S hL K G τ (k+1))
      (fun z x r => sampleFactorEntry (M.listAtU hL K B.data (k+1) (c k b) x)
        (M.listAtV hL K B.data (k+1) (M.referenceRow a r) z)) t =
      M.bandPair γ hL B H C c c₀ G τ a₀ e e' k b := by
  intro t a y
  refine sum_congr rfl fun r _ => congrArg (_ * ·) ?_
  exact sampleFactor_row (truncationScale_pos hL K k) e
    (fun i => M.listAtU hL K B.data (k+1) (c k b) (M.referenceRow (a+i) r))
    (fun l => M.listAtV hL K B.data (k+1) (M.referenceRow a r) (c k b+l))
    (fun i => (H (k+1)-C (k+1)) (a+i) r)
    (fun l => M.truncateLevels .S hL K G τ (k+1) (r,c k b+l))

set_option maxHeartbeats 1200000 in
theorem bandChart_difference (e e' k : ℕ) (b : M.OriginChartIndex) :
    let t := scale L K k
    let P := M.tileBand .P hL K F σ
    let S := M.truncateLevels .S hL K G τ
    M.bandChart γ H C c P e e' L K k b S - M.bandPair γ hL B H C c c₀ G τ a₀ e e' k b =
      (t:ℂ)^M.homogeneousDimension * M.replacementError hL K B.data P k
        (γ.1+b.1.1*t) (γ.2+b.1.2*t) (c k b) b.2
        (M.bandOperators γ hL (K := K) H C c G τ e e' k b) := by
  intro t P S
  rw [← M.bandPair_eq γ hL B H C c c₀ G τ a₀,bandChart,← matrixChartForm_sub]
  exact (M.replacement_identity e e' _ _ _ _ _ _ _ (truncationScale_pos hL K k)).symm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

variable (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ)

/-- The replacement term at the initial level only sees the new column.
The original input has no small singular-value bound before truncation. -/
def CurrentColumnBound (K k : ℕ) (b : M.OriginChartIndex) (z : ℤ) (a : ℝ) : Prop :=
  let t := scale L K k
  tileCountingNorm (entryMatrix
    (M.sampleWindow t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2)
    (Ico z (z+t)) (M.columnKernel hL K G τ k false)) ≤ a

structure BandCharts (K N P : ℕ) (A σ θ : ℝ) : Prop where
  size : scale L K 0 ≤ N
  support : M.entrySupported (M.matrixBox N) G
  bounded : ∀ p, ‖G p‖ ≤ 1
  scale_le : σ ≤ τ
  left : ∀ k ≤ K, ∀ b ∈ V k, M.LeftWindowBound γ H C c c₀ L K P k b θ
  terminalLeft : M.FinalLeftCharts γ H C V c c₀ K P θ
  leftPlacement : ∀ k ≤ K, Nonempty (M.LeftPlacement γ V c c₀ L K k)
  column : M.ColumnCharts γ hL K G τ A σ P V c a₀
  initial : ∀ b ∈ V 0, M.CurrentColumnBound γ hL G τ K 0 b (c 0 b) (A*σ)
  terminalColumn : M.FinalColumnCharts γ hL G τ V c a₀ K A σ P
  columnPlacement : ∀ k ≤ K, Nonempty (M.ColumnPlacement γ V c a₀ L K k)

def matrixBandCost (K : ℕ) (F : M.EntryKernel) (σ : ℝ) (e e' : ℕ) :=
  ∑ k ∈ range (K+1), ∑ b ∈ V k,
    ‖M.bandChart γ H C c (M.tileBand .P hL K F σ) e e' L K k b
      (M.truncateLevels .S hL K G τ)‖

set_option maxHeartbeats 1200000 in
theorem bandPair_sum (e e' : ℕ) :
    (∑ k ∈ range (K+1), ∑ b ∈ V k, ‖M.bandPair γ hL B H C c c₀ G τ a₀ e e' k b‖) ≤
      Real.sqrt (∑ k ∈ range (K+1), M.signedLeftEnergy γ hL B H C V c c₀ e k) *
      Real.sqrt (∑ k ∈ range (K+1), M.signedColumnEnergy γ hL B G τ V c a₀ k) := by
  have hx (k) : 0 ≤ M.signedLeftEnergy γ hL B H C V c c₀ e k :=
    columnSquareSum_nonneg (V k) (M.gridColumnRows γ L K k) (scale L K k)
      (sign e (scale L K k)) (M.leftInput γ hL B H C c c₀ false k)
  have hz (k) : 0 ≤ M.signedColumnEnergy γ hL B G τ V c a₀ k :=
    columnSquareSum_nonneg (V k) (M.gridColumnRows γ L K k) (scale L K k)
      (sign 1 (scale L K k)) (M.columnInput γ hL B G τ c a₀ false k)
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _ hx hz)
  exact sum_le_sum fun k _ => signedRowPair_le (scale L K k) e (V k) (M.gridColumnRows γ L K k)
    (fun b => M.rowSign (scale L K k) e' (γ.2+b.1.2*scale L K k))
    (fun _ _ => horizontalSign_norm _ _ _) (M.leftInput γ hL B H C c c₀ false k)
    (M.columnInput γ hL B G τ c a₀ false k)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

variable (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ)

set_option maxHeartbeats 1100000 in
theorem bandChart_sum_le (e e' : ℕ) :
    M.matrixBandCost γ hL H C V c G τ K F σ e e' ≤
      (∑ k ∈ range (K+1), ∑ b ∈ V k,
        let t := scale L K k
        (t:ℝ)^M.homogeneousDimension *
          ‖M.replacementError hL K B.data (M.tileBand .P hL K F σ) k
            (γ.1+b.1.1*t) (γ.2+b.1.2*t) (c k b) b.2
            (M.bandOperators γ hL (K := K) H C c G τ e e' k b)‖) +
      Real.sqrt (∑ k ∈ range (K+1), M.signedLeftEnergy γ hL B H C V c c₀ e k) *
      Real.sqrt (∑ k ∈ range (K+1), M.signedColumnEnergy γ hL B G τ V c a₀ k) := by
  refine le_trans ?_ (add_le_add le_rfl (M.bandPair_sum γ hL B H C V c c₀ G τ a₀ e e'))
  rw [matrixBandCost,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hd := M.bandChart_difference γ hL B H C c c₀ G τ a₀ e e' k b
  dsimp only at hd
  rw [sub_eq_iff_eq_add.mp hd]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_pow,Complex.norm_natCast])

theorem bandOperators_le {A θ : ℝ} {P : ℕ}
    (h : M.BandCharts γ hL H C V c c₀ G τ a₀ K N P A σ θ)
    (e e' : ℕ) (k : ℕ) (hk : k ≤ K) (b : M.OriginChartIndex) (hb : b ∈ V k) :
    let t := scale L K k
    let x := γ.1+b.1.1*t
    let y := γ.2+b.1.2*t
    |x+y+c k b| ≤ (P:ℤ)*t ∧ (M.bandOperators γ hL (K := K) H C c G τ e e' k b).Bounded
      t x y (c k b) b.2 θ (A*σ) := by
  have hc : M.CurrentColumnBound γ hL G τ K k b (c k b) (A*σ) := by
    by_cases hz : k = 0
    · subst k
      exact h.initial b hb
    exact (h.column k hk hz b hb).2.2 false
  exact ⟨(h.left k hk b hb).1,(h.left k hk b hb).2.2,hc⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {L : ℕ} (hL : 2 ≤ L)

set_option maxHeartbeats 1100000 in
theorem matrixBandEstimate {e P : ℕ} (he : 0 < e) (h : 2^e ∣ L)
    (hP : 1 ≤ P) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R D W : ℝ, 0 ≤ R ∧ 0 ≤ D ∧ 0 ≤ W ∧
    ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ θ : ℝ}
      (B : M.BandFactorization .P hL K N F σ) (H C : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ)
      (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ),
      0 < σ → 0 ≤ θ → M.BandCharts γ hL H C V c c₀ G τ a₀ K N P A σ θ →
      ∀ e' : ℕ, M.matrixBandCost γ hL H C V c G τ K F σ e e' ≤
        R*θ*M.bandVolume N + Real.sqrt
          (D*θ^2*M.bandVolume N/σ + M.rawLeftChange γ hL B H C V c c₀ +
            M.approxLeftChange γ hL B H C V c₀) * Real.sqrt (W*σ*M.bandVolume N) := by
  have h2 : 2 ∣ L := (dvd_pow_self _ he.ne').trans h
  obtain ⟨R,hR,hr⟩ := M.replaceSampleCost hL hP hA
  obtain ⟨D,hD,hd⟩ := M.leftVarianceSplit hL he h hP
  obtain ⟨W,hW,hw⟩ := M.columnVariance hL h2 hP A
  refine ⟨R,D,W,hR,hD,hW,?_⟩
  intro γ K N F σ θ B H C V c c₀ G τ a₀ hσ hθ hc e'
  have hu := hr γ hσ hθ B V c (M.bandOperators γ hL (K := K) H C c G τ e e')
    (M.bandOperators_le γ hL H C V c c₀ G τ a₀ hc e e')
  have hx := hd γ B H C V c c₀ hσ (fun k hk _ => hc.left k hk)
    hc.terminalLeft hc.leftPlacement
  have hz := hw γ hc.size B hc.support hc.bounded hσ hc.scale_le V c a₀
    hc.column hc.terminalColumn hc.columnPlacement
  refine (M.bandChart_sum_le γ hL B H C V c c₀ G τ a₀ e e').trans ?_
  exact add_le_add hu (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hz)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem matrixGeometricMean {X U W σ V : ℝ} (hu : 0 ≤ U) (hw : 0 ≤ W) (hv : 0 ≤ V)
    (hσ : 0 < σ) (hx : X ≤ U*V/σ) :
    Real.sqrt X * Real.sqrt (W*σ*V) ≤ Real.sqrt (U*W)*V := by
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity),show U*V/σ*(W*σ*V) = U*W*V^2 by field_simp,
    Real.sqrt_mul (by positivity),Real.sqrt_sq hv]

theorem matrixRaw_bound {R D W Z J V σ X : ℝ}
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hj : 1 ≤ J) (hv : 0 ≤ V) (hσ : 0 < σ) (hx : X ≤ 2*(Z*J*V/σ)) :
    R*1*V + Real.sqrt (D*1^2*V/σ + X + 0) * Real.sqrt (W*σ*V) ≤
      (R+Real.sqrt ((D+2*Z)*W))*Real.sqrt J*V := by
  have hJ : 0 < J := zero_lt_one.trans_le hj
  have h : D*1^2*V/σ + X + 0 ≤ (D+2*Z)*J*V/σ := by
    have h₁ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd hj) hv
    refine (add_le_add (add_le_add le_rfl hx) le_rfl).trans ?_
    convert add_le_add_left (div_le_div_of_nonneg_right h₁ hσ.le) (2*(Z*J*V/σ)) using 1 <;> ring
  rw [add_mul,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hj) hr) hv) ?_
  refine (matrixGeometricMean (by positivity) hw hv hσ h).trans_eq ?_
  rw [mul_right_comm (D+2*Z),Real.sqrt_mul (by positivity)]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {L : ℕ} (hL : 2 ≤ L)

def rawLineConstant (L : ℕ) (D : ℝ) :=
  10*(1+2*(⌈D⌉₊:ℝ))*M.variationConstant L

set_option maxHeartbeats 1100000 in
/-- The estimate for one family of charts, with no approximating test
list and no mask. Both horizontal sign orders are allowed. -/
theorem matrixBandRaw_norm {E : ℝ} (hE : 0 ≤ E) {e P : ℕ} (he : 0 < e) (h : 2^e ∣ L)
    (hP : 1 ≤ P) {A : ℝ} (hA : 0 ≤ A) (D : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ J : ℝ}
      (B : M.BandFactorization .P hL K N F σ) (H : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ)
      (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ),
      0 < σ → 1 ≤ J → M.BandCharts γ hL H 0 V c c₀ G τ a₀ K N P A σ E →
      (∀ k x r, ‖H k x r‖ ≤ 1) →
      (∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      ∀ e' : ℕ, M.matrixBandCost γ hL H 0 V c G τ K F σ e e' ≤
        U*Real.sqrt J*M.bandVolume N := by
  obtain ⟨R,X,W,hr,hx,hw,hb⟩ := M.matrixBandEstimate hL he h hP hA
  have hz : 0 ≤ M.rawLineConstant L D := by
    unfold rawLineConstant
    exact mul_nonneg (by positivity) (M.variationConstant_nonneg L)
  refine ⟨R*E+Real.sqrt ((X*E^2+2*M.rawLineConstant L D)*W),by positivity,?_⟩
  intro γ K N F σ J B H V c c₀ G τ a₀ hσ hj hc hh ho hv e'
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hzero : ∀ k, (0 : ℕ → M.TestEntry) k = 0 := fun _ => rfl
  have hl := M.lineRawCoarse γ hL B H V c₀ hσ (zero_le_one.trans hj) ho hv
  have hu := (M.rawChangeLine_empty γ hL B H 0 V c c₀ hzero hh).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hg := hb γ B H 0 V c c₀ G τ a₀ hσ hE hc e'
  rw [M.approxLeftChange_empty γ hL B H 0 V c₀ hzero] at hg
  have hp := matrixRaw_bound (mul_nonneg hr hE) (mul_nonneg hx (sq_nonneg E)) hw hz hj hV hσ hu
  simp only [one_pow,mul_one] at hp
  exact hg.trans hp

theorem matrixBandRaw {e P : ℕ} (he : 0 < e) (h : 2^e ∣ L)
    (hP : 1 ≤ P) {A : ℝ} (hA : 0 ≤ A) (D : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ J : ℝ}
      (B : M.BandFactorization .P hL K N F σ) (H : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ)
      (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ),
      0 < σ → 1 ≤ J → M.BandCharts γ hL H 0 V c c₀ G τ a₀ K N P A σ 1 →
      (∀ k x r, ‖H k x r‖ ≤ 1) →
      (∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      ∀ e' : ℕ, M.matrixBandCost γ hL H 0 V c G τ K F σ e e' ≤
        U*Real.sqrt J*M.bandVolume N :=
  M.matrixBandRaw_norm hL zero_le_one he h hP hA D

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem exchange_shift (x y : ℤ) (u : M.Vertical (R := ℤ)) :
    M.swapAxes.verticalShift (y,x) (M.exchangeVertical (M.verticalShift (x,y) u)) =
      M.exchangeVertical u := by
  apply Subtype.ext
  change (M.swapAxes.rowSwitchFactor (y,x)).val *
    M.exchangePoint ((M.rowSwitchFactor (x,y)).val*u.val) = M.exchangePoint u.val
  rw [M.swapAxes.rowSwitchFactor_val,M.rowSwitchFactor_val,map_mul,map_mul,map_inv,map_mul,map_mul]
  change (M.swapAxes.xAxis y * M.swapAxes.yAxis x)⁻¹ *
    (M.swapAxes.yAxis x * M.swapAxes.xAxis y) *
    ((M.swapAxes.yAxis x * M.swapAxes.xAxis y)⁻¹ *
    (M.swapAxes.xAxis y * M.swapAxes.yAxis x) * M.exchangePoint u.val) = _
  group

def exchangeRow : M.IncidenceRow ≃ M.swapAxes.IncidenceRow :=
  Equiv.prodCongr (Equiv.refl ℤ) M.exchangeVertical

theorem exchange_reference (x : ℤ) (r : M.IncidenceRow) :
    M.swapAxes.referenceRow r.1 (M.exchangeRow (M.referenceRow x r)) = M.exchangeRow r := by
  apply Prod.ext
  · rfl
  change (M.swapAxes.verticalShift (r.1,x)).symm
    (M.exchangeVertical ((M.verticalShift (x,r.1)).symm r.2)) = M.exchangeVertical r.2
  apply (M.swapAxes.verticalShift (r.1,x)).symm_apply_eq.mpr
  have h := M.exchange_shift x r.1 ((M.verticalShift (x,r.1)).symm r.2)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def exchangeTest (H : M.TestEntry) : M.swapAxes.TestEntry :=
  fun y s => star (H s.1 (M.exchangeRow.symm (M.swapAxes.referenceRow y s)))

def exchangeKernel (P : M.EntryKernel) : M.swapAxes.EntryKernel :=
  fun p => P (M.exchangeRow.symm p.1,p.2)

theorem exchangeTest_apply (H : M.TestEntry) (x : ℤ) (r : M.IncidenceRow) :
    M.exchangeTest H r.1 (M.exchangeRow (M.referenceRow x r)) = star (H x r) := by
  rw [exchangeTest,exchange_reference,Equiv.symm_apply_apply]
  rfl

theorem exchange_summand (P S : M.EntryKernel) (H : M.TestEntry) (x z : ℤ)
    (r : M.IncidenceRow) :
    let s := M.exchangeRow (M.referenceRow x r)
    star (M.exchangeKernel S (M.swapAxes.referenceRow r.1 s,z)) *
        M.exchangeTest H r.1 s * M.exchangeKernel P (s,z) =
      star (star (P (M.referenceRow x r,z)) * H x r * S (r,z)) := by
  intro s
  unfold s
  rw [exchangeTest_apply,exchange_reference]
  simp only [exchangeKernel,Equiv.symm_apply_apply,star_mul,star_star]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem exchange_edge (u r : M.IncidenceRow) :
    M.exchangeRow r = M.swapAxes.referenceRow r.1 (M.exchangeRow u) ↔
      u = M.referenceRow u.1 r := by
  constructor
  · intro h
    have hs := M.exchange_reference u.1 r
    rw [h] at hs
    have he := congrArg Prod.snd hs
    change (M.swapAxes.verticalShift (r.1,u.1)).symm _ =
      (M.swapAxes.verticalShift (r.1,u.1)).symm _ at he
    apply M.exchangeRow.injective
    exact Prod.ext rfl ((M.swapAxes.verticalShift (r.1,u.1)).symm.injective he).symm
  · intro h
    exact (M.exchange_reference u.1 r).symm.trans
      (congrArg (fun z => M.swapAxes.referenceRow r.1 (M.exchangeRow z)) h.symm)

theorem exchange_testMatrix (H : M.TestEntry) (t : ℕ) (u r : M.IncidenceRow) :
    M.swapAxes.testMatrix t (M.exchangeTest H) (M.exchangeRow r,M.exchangeRow u) =
      star (M.testMatrix t H (u,r)) := by
  have hf : (M.exchangeRow r).1 = r.1 := rfl
  simp only [testMatrix,hf,M.exchange_edge]
  by_cases h : u = M.referenceRow u.1 r
  · rw [if_pos h,if_pos h]
    change (t:ℂ)⁻¹ * M.exchangeTest H r.1 (M.exchangeRow u) = _
    have he : M.exchangeTest H r.1 (M.exchangeRow u) = star (H u.1 r) :=
      (congrArg (fun z => M.exchangeTest H r.1 (M.exchangeRow z)) h).trans
        (M.exchangeTest_apply H u.1 r)
    rw [he,star_mul,star_inv₀,star_natCast,mul_comm]
  · rw [if_neg h,if_neg h,star_zero]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem adjointTest_variation (H : ℕ → M.TestEntry) (k : ℕ) (y : ℤ)
    (s : M.swapAxes.IncidenceRow) :
    M.swapAxes.testDelta (M.exchangeTest ∘ H) k y s =
      M.testDelta H k s.1 (M.exchangeRow.symm (M.swapAxes.referenceRow y s)) := by
  simp only [testDelta,Function.comp_apply,exchangeTest,← star_sub,norm_star]

variable {L : ℕ} (hL : 2 ≤ L)

set_option maxHeartbeats 1200000 in
/-- The matrix estimate in the reverse order. The first sign now has degree one and
the middle sign has degree d. The test in the charts is the adjoint. -/
theorem matrixBandRaw_reverse {P : ℕ} (h : 2 ∣ L)
    (hP : 1 ≤ P) {A : ℝ} (hA : 0 ≤ A) (D : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ J : ℝ}
      (B : M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel F) σ) (H : ℕ → M.TestEntry)
      (V : ℕ → Finset M.swapAxes.OriginChartIndex) (c c₀ : ℕ → M.swapAxes.OriginChartIndex → ℤ)
      (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.swapAxes.OriginChartIndex → ℤ),
      0 < σ → 1 ≤ J → M.swapAxes.BandCharts γ hL (M.exchangeTest ∘ H) 0 V c c₀
        (M.exchangeKernel G) τ a₀ K N P A σ 1 →
      (∀ k x r, ‖H k x r‖ ≤ 1) →
      (∀ i ∈ M.swapAxes.windowIndices K V, M.swapAxes.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      M.swapAxes.matrixBandCost γ hL (M.exchangeTest ∘ H) 0 V c (M.exchangeKernel G) τ K
        (M.exchangeKernel F) σ 1 d ≤ U*Real.sqrt J*M.swapAxes.bandVolume N := by
  obtain ⟨U,hu,hb⟩ := M.swapAxes.matrixBandRaw hL (e := 1) zero_lt_one
    (by simpa using h) hP hA D
  refine ⟨U,hu,?_⟩
  intro γ K N F σ J B H V c c₀ G τ a₀ hσ hj hc hh ho hv
  refine hb γ B _ V c c₀ _ τ a₀ hσ hj hc ?_ ho ?_ d
  · intro k y s
    simp only [Function.comp_apply,exchangeTest,norm_star]
    exact hh _ _ _
  · intro y s
    simp only [M.adjointTest_variation]
    exact hv _ _

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions

theorem matrixChange_scalar {σ ω a X V : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (ha : ω ≤ a) :
    X*V*σ^(-1+2*a) ≤ X*(σ^ω)^2*V/σ := by
  have hp : 0 ≤ σ^a := by positivity
  have hu := Real.rpow_le_rpow_of_exponent_ge hs hs' ha
  rw [Real.rpow_add hs,Real.rpow_neg_one,mul_comm (2:ℝ) a,Real.rpow_mul hs.le,
    Real.rpow_two]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) hx) hv) hs.le)
  ring

theorem sqrt_three_costs {D R A W θ t : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ R)
    (ha : 0 ≤ A) (hw : 0 ≤ W) (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    Real.sqrt ((D*θ^2+R*t^2+A*t^2)*W) ≤
      Real.sqrt (D*W)*θ + Real.sqrt ((R+A)*W)*t := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hp : 0 ≤ 2*(Real.sqrt (D*W)*θ)*(Real.sqrt ((R+A)*W)*t) := by positivity
  linarith only [hp]

theorem matrixBand_scalar {σ ω a b R D W X Y V θ Z T : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1)
    (hd : 0 ≤ D) (hw : 0 ≤ W) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hv : 0 ≤ V) (hθ : 0 ≤ θ)
    (ha : ω ≤ a) (hb : ω ≤ b) (hz : Z ≤ X*V*σ^(-1+2*a)) (ht : T ≤ Y*V*σ^(-1+2*b)) :
    R*θ*V + Real.sqrt (D*θ^2*V/σ+Z+T) * Real.sqrt (W*σ*V) ≤
      ((R+Real.sqrt (D*W))*θ + Real.sqrt ((X+Y)*W)*σ^ω)*V := by
  have h : D*θ^2*V/σ+Z+T ≤ (D*θ^2+X*(σ^ω)^2+Y*(σ^ω)^2)*V/σ := by
    refine (add_le_add (add_le_add le_rfl (hz.trans (matrixChange_scalar hs hs' hx hv ha)))
      (ht.trans (matrixChange_scalar hs hs' hy hv hb))).trans_eq ?_
    ring
  refine (add_le_add le_rfl (matrixGeometricMean (by positivity) hw hv hs h)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sqrt_three_costs hd hx hy hw (by positivity) hθ) hv)).trans_eq ?_
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

variable {L : ℕ} (hL : 2 ≤ L)

/-- Only changes on the given cells are charged. -/
def BandChanges (γ : ℤ × ℤ) (K N : ℕ) (H C : ℕ → M.TestEntry)
    (V : ℕ → Finset M.OriginChartIndex) (R Z : ℝ) : Prop :=
  ∃ T : Finset M.CellLabel, M.ChangePacking T Z ∧
    (∑ q ∈ T, M.cellVolume q) ≤ Z*M.bandVolume N ∧
    (∀ i ∈ M.windowIndices K V, ¬ M.affected γ L K T i →
      M.chartHolds γ L K i (fun x r => C i.1 x r = C (i.1+1) x r)) ∧
    (∀ i ∈ M.windowIndices K V, M.affected γ L K T i →
      M.chartHolds γ L K i (fun x r => ‖M.middleTest H C i.1 x r‖ ≤ R ∧
        ‖M.currentTest H C i.1 x r‖ ≤ R))

set_option maxHeartbeats 1800000 in
/-- The coefficient of θ is independent of the test variation J,
the pointwise bound R and the cell packing budget Z. -/
theorem matrixBand {e P ℓ : ℕ} (he : 0 < e) (h : 2^e ∣ L)
    (hl : L = 2^ℓ) (hP : 1 ≤ P) {A D A₀ β C₀ : ℝ} (hA : 0 ≤ A)
    (hβ : 0 < β) (hc₀ : 0 ≤ C₀) (hw : M.RawTestVariation L D A₀ β C₀) :
    ∃ p : ℕ, 4 ≤ p ∧ ∃ U W Y : ℝ, 0 ≤ U ∧ 0 ≤ W ∧ 0 ≤ Y ∧
    ∀ (γ : ℤ × ℤ) {K N n : ℕ} {F : M.EntryKernel} {θ J R Z : ℝ}
      (B : M.BandFactorization .P hL K N F (maskBand n)) (H C : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ)
      (G : M.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.OriginChartIndex → ℤ),
      1 ≤ J → 0 ≤ θ → 0 ≤ R → 0 ≤ Z →
      M.BandCharts γ hL H C V c c₀ G τ a₀ K N P A (maskBand n) θ →
      M.BandChanges (L := L) γ K N H C V R Z →
      (∀ i ∈ M.windowIndices K V, M.RawWindowBound γ H C L K i R) →
      ∀ Q : Finset M.MatrixEntry, (Q.card:ℝ) ≤ A₀*M.bandVolume N →
      M.ActiveRowBound hL B H D (firstCut J β (maskBand n)) Q →
      (∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
      ∀ e' : ℕ, M.matrixBandCost γ hL H C V c G τ K F (maskBand n) e e' ≤
        (U*θ + Real.sqrt ((2*R*(C₀*J^((3:ℝ)/2)) + Y*Z*R^2)*W) *
          (maskBand n)^(min (β/16) (p:ℝ)⁻¹))*M.bandVolume N := by
  obtain ⟨R₀,X,W,hr,hx,hw',hb⟩ := M.matrixBandEstimate hL he h hP hA
  obtain ⟨p,hp,Y,hy,ht⟩ := M.affectedPowerCost hL hP
  refine ⟨p,hp,R₀+Real.sqrt (X*W),W,Y,by positivity,hw',hy,?_⟩
  intro γ K N n F θ J R Z B H C V c c₀ G τ a₀ hj hθ hR hZ hc hh hu Q hq ha ho hv e'
  have hJ : 0 < J := zero_lt_one.trans_le hj
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hσ := maskBand_pos n
  obtain ⟨T,ht₁,ht₂,ht₃,ht₄⟩ := hh
  have hof (i) (hi : i ∈ M.windowIndices K V) : M.WindowOffsets γ L K P c c₀ i := by
    obtain ⟨hi₁,hi₂,hi₃⟩ := (M.mem_windowIndices K V i).mp hi
    have hj' := hc.left i.1 hi₂ i.2 hi₃
    exact ⟨hj'.1,hj'.2.1⟩
  have h₁ := ht γ B hσ T hZ hR ht₁ ht₂ H C V c c₀ hof ht₃ ht₄
  have h₂ := (M.rawChangeLine γ hL B H C V c c₀ hu).trans
    (mul_le_mul_of_nonneg_left (hw hl B γ H V c₀ hj Q hq ha ho hv) (by positivity))
  have h₂' : M.rawLeftChange γ hL B H C V c c₀ ≤
      2*R*(C₀*J^((3:ℝ)/2))*M.bandVolume N*(maskBand n)^(-1+2*(β/16)) := by
    refine h₂.trans_eq ?_
    rw [show (2:ℝ)*(β/16) = β/8 by ring]
    ring
  refine (hb γ B H C V c c₀ G τ a₀ hσ hθ hc e').trans ?_
  exact matrixBand_scalar hσ (maskBand_le_one n) hx hw' (by positivity) (by positivity)
    hV hθ (min_le_left _ _) (min_le_right _ _) h₂' h₁

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- All edges between the chart rows belong to the sample chart. -/
theorem chartEdge_mem (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ))
    {e : M.Point ℤ} (hx : M.incidenceRowX e ∈ M.sampleRectangle t a b m)
    (hy : M.incidenceRowY e ∈ M.sampleWindow t a b m) :
    e ∈ M.sampleChart t a b m := by
  obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective e
  rw [(M.sampleMap_rows x r).1] at hx
  rw [(M.sampleMap_rows x r).2] at hy
  have he := mem_Ico.mp ((M.mem_sampleRectangle t a b m _).mp hx).1
  change 0 ≤ x-a ∧ x-a < _ at he
  exact mem_map.mpr ⟨(x,r),mem_product.mpr ⟨mem_Ico.mpr (by omega),hy⟩,rfl⟩

set_option maxHeartbeats 1000000 in
/-- The residual bound on the sample rectangle. The constant is chosen before the
finite index sets and the scale. -/
theorem sampleChartResidual :
    ∃ C ≥ (0:ℝ), ∀ (n t : ℕ), 0 < t → 2^n = t →
      ∀ (a b : ℤ) (m : M.Vertical (R := ℤ)) (F : M.TestEntry) {θ : ℝ}, 0 ≤ θ →
      (∀ p, (∃ e ∈ M.digitCell n p, M.gaugeDist (M.latticeReal e)
        (M.latticeReal (M.sampleAnchor t a b m)) ≤ M.productTileRadius*t) →
      tileCountingNorm (M.incidenceWindow (M.latticeCellFinset n p) (M.chartTest F) t
        (fun x : M.sampleRectangle t a b m => x.val)
        (fun y : M.sampleWindow t a b m => y.val)) ≤ θ) →
      tileCountingNorm (entryMatrix (M.sampleRectangle t a b m)
        (M.sampleWindow t a b m) (M.testMatrix t F)) ≤ C*θ := by
  obtain ⟨C,hc,hcov⟩ := M.digitCells_meeting M.productTileRadius_nonneg
  refine ⟨C,hc,?_⟩
  intro n t ht he a b m F θ hθ hloc
  have he' : (2:ℝ)^n = t := by exact_mod_cast he
  let g := M.latticeReal (M.sampleAnchor t a b m)
  obtain ⟨T,hT,hmem⟩ := hcov n g
  let U := fun p => M.incidenceWindow (M.latticeCellFinset n p) (M.chartTest F) t
    (fun x : M.sampleRectangle t a b m => x.val) (fun y : M.sampleWindow t a b m => y.val)
  have hid : entryMatrix (M.sampleRectangle t a b m) (M.sampleWindow t a b m)
      (M.testMatrix t F) = ∑ p ∈ T, U p := by
    rw [M.testMatrix_incidence]
    ext i j
    rw [Matrix.sum_apply]
    have h := M.incidenceEntry_cellSum n T (M.sampleChart t a b m) (M.chartTest F)
      t i.val j.val (by
        intro e hx hy
        have h' := M.chartEdge_mem t a b m (e := e) (hx.symm ▸ i.property) (hy.symm ▸ j.property)
        exact ⟨h',(hmem _).mpr ⟨e,(M.digitAddress_eq_iff n e _).mp rfl,
          by rw [he']; exact M.sampleChart_radius ht h'⟩⟩)
    rw [he',div_self (by positivity),Complex.ofReal_one,one_mul] at h
    exact h
  rw [hid]
  refine (tileCountingNorm_sum_le T U).trans ?_
  refine (sum_le_sum (fun p hp => hloc p (by
    have h := (hmem p).mp hp
    rw [he'] at h
    exact h))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hθ

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem bandChanges_empty (L K N : ℕ) (γ : ℤ × ℤ) (H : ℕ → M.TestEntry)
    (V : ℕ → Finset M.OriginChartIndex) (R : ℝ) :
    M.BandChanges (L := L) γ K N H 0 V R 0 := by
  refine ⟨∅,?_,by simp,?_,?_⟩
  · intro m p
    simp [marksUnder]
  · intro i _ _ x _ r _
    rfl
  · intro i _ hi
    simp [affected] at hi

theorem activeRowBound_fixed {L K N : ℕ} (hL : 2 ≤ L) {F : M.EntryKernel} {σ : ℝ}
    (B : M.BandFactorization .P hL K N F σ) (H : M.TestEntry)
    (D R : ℝ) (Q : Finset M.MatrixEntry) :
    M.ActiveRowBound hL B (fun _ => H) D R Q := by
  intro k x r hd
  simp [testDelta] at hd

theorem matrixBand_gain {p : ℕ} (hp : 4 ≤ p) {β : ℝ} (hβ : 0 < β) :
    0 < min (β/16) (p:ℝ)⁻¹ := by
  have : 0 < p := by omega
  positivity

variable [M.BracketLaws] {L : ℕ} (hL : 2 ≤ L)

set_option maxHeartbeats 1200000 in
theorem matrixBand_reverse {P ℓ : ℕ} (h : 2 ∣ L)
    (hl : L = 2^ℓ) (hP : 1 ≤ P) {A D A₀ β C₀ : ℝ} (hA : 0 ≤ A)
    (hβ : 0 < β) (hc₀ : 0 ≤ C₀) (hw : M.swapAxes.RawTestVariation L D A₀ β C₀) :
    ∃ p : ℕ, 4 ≤ p ∧ ∃ U W Y : ℝ, 0 ≤ U ∧ 0 ≤ W ∧ 0 ≤ Y ∧
    ∀ (γ : ℤ × ℤ) {K N n : ℕ} {F : M.swapAxes.EntryKernel} {θ J R Z : ℝ}
      (B : M.swapAxes.BandFactorization .P hL K N F (maskBand n)) (H C : ℕ → M.swapAxes.TestEntry)
      (V : ℕ → Finset M.swapAxes.OriginChartIndex) (c c₀ : ℕ → M.swapAxes.OriginChartIndex → ℤ)
      (G : M.swapAxes.EntryKernel) (τ : ℝ) (a₀ : ℕ → M.swapAxes.OriginChartIndex → ℤ),
      1 ≤ J → 0 ≤ θ → 0 ≤ R → 0 ≤ Z →
      M.swapAxes.BandCharts γ hL H C V c c₀ G τ a₀ K N P A (maskBand n) θ →
      M.swapAxes.BandChanges (L := L) γ K N H C V R Z →
      (∀ i ∈ M.swapAxes.windowIndices K V, M.swapAxes.RawWindowBound γ H C L K i R) →
      ∀ Q : Finset M.swapAxes.MatrixEntry, (Q.card:ℝ) ≤ A₀*M.swapAxes.bandVolume N →
      M.swapAxes.ActiveRowBound hL B H D (firstCut J β (maskBand n)) Q →
      (∀ i ∈ M.swapAxes.windowIndices K V, M.swapAxes.LineOffset γ c₀ L K D i) →
      (∀ x r, (∑ j ∈ range K, M.swapAxes.testDelta H (j+1) x r) ≤ 2*J) →
      M.swapAxes.matrixBandCost γ hL H C V c G τ K F (maskBand n) 1 d ≤
        (U*θ + Real.sqrt ((2*R*(C₀*J^((3:ℝ)/2)) + Y*Z*R^2)*W) *
          (maskBand n)^(min (β/16) (p:ℝ)⁻¹))*M.swapAxes.bandVolume N := by
  obtain ⟨p,hp,U,W,Y,hu,hw',hy,hb⟩ := M.swapAxes.matrixBand hL (e := 1) zero_lt_one
    (by simpa using h) hl hP hA hβ hc₀ hw
  refine ⟨p,hp,U,W,Y,hu,hw',hy,?_⟩
  intro γ K N n F θ J R Z B H C V c c₀ G τ a₀ hj hθ hR hZ hc hh hu' Q hq ha ho hv
  exact hb γ B H C V c c₀ G τ a₀ hj hθ hR hZ hc hh hu' Q hq ha ho hv d

end NilpotentActions.GradedModel
end
