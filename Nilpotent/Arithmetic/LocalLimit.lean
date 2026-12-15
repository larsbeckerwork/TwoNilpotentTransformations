module

public import Nilpotent.Arithmetic.FourierTails
public import Nilpotent.Geometry.Gauge

/-!
# Local limit
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped FourierTransform ContDiff
namespace NilpotentActions

def coordinatePairing (ι : Type*) [Fintype ι] :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

theorem coordinatePairing_apply {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    coordinatePairing ι x y = ∑ i, x i*y i := by
  simp [coordinatePairing,ContinuousLinearMap.sum_apply]

theorem fourierIntegral_coordinatePairing {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ)
    (x : ι → ℝ) :
    VectorFourier.fourierIntegral 𝐞 volume (coordinatePairing ι).toLinearMap₁₂ F x =
      ∫ ξ, F ξ*phase (-(∑ i, ξ i*x i)) := by
  unfold VectorFourier.fourierIntegral
  apply integral_congr_ae
  filter_upwards with ξ
  have hpair : (coordinatePairing ι).toLinearMap₁₂ ξ x = ∑ i, ξ i*x i :=
    coordinatePairing_apply ξ x
  rw [hpair]
  have he : (𝐞 (-(∑ i, ξ i*x i)) : ℂ) = phase (-(∑ i, ξ i*x i)) := by
    rw [Real.fourierChar_apply,phase]
    congr 1
    push_cast
    ring
  rw [Circle.smul_def,he,smul_eq_mul,mul_comm]

theorem integrable_fourierMoment {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℂ} (hF : AEStronglyMeasurable F) (k : ℕ) {A C : ℝ}
    (hA : (Fintype.card ι : ℝ)+k < A) (hC : 0 ≤ C)
    (hdecay : ∀ ξ, ‖F ξ‖ ≤ C*(1+‖ξ‖)^(-A)) :
    Integrable (fun ξ => ‖ξ‖^k*‖F ξ‖) := by
  have hdim : (Module.finrank ℝ (ι → ℝ) : ℝ) < A-k := by
    rw [Module.finrank_fintype_fun_eq_card]
    linarith
  have hmajor : Integrable (fun ξ : ι → ℝ => C*(1+‖ξ‖)^(-(A-k))) :=
    (integrable_one_add_norm hdim).const_mul C
  apply hmajor.mono' ((continuous_norm.pow k).aestronglyMeasurable.mul hF.norm)
  filter_upwards with ξ
  have hz : 0 < 1+‖ξ‖ := by positivity
  change ‖‖ξ‖^k*‖F ξ‖‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) _) (norm_nonneg (F ξ)))]
  calc
    _ ≤ ‖ξ‖^k*(C*(1+‖ξ‖)^(-A)) := mul_le_mul_of_nonneg_left (hdecay ξ) (by positivity)
    _ ≤ (1+‖ξ‖)^k*(C*(1+‖ξ‖)^(-A)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
        (mul_nonneg hC (Real.rpow_nonneg hz.le _))
    _ = C*((1+‖ξ‖)^k*(1+‖ξ‖)^(-A)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hz]
      congr 2
      ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem stronglyMeasurable_realWordIntegral {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : Continuous w) :
    letI := M.finiteIndex
    StronglyMeasurable (M.realWordIntegral letters w) := by
  letI := M.finiteIndex
  have hc : Continuous (fun p : (M.Index → ℝ) × (Fin n → ℝ) =>
      w p.2*M.realWordPhase letters p.1 p.2) := by
    unfold realWordPhase
    apply (hw.comp continuous_snd).mul
    apply contDiff_phase.continuous.comp
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
      ((M.contDiff_wordCoordinate letters i).continuous.comp continuous_snd)
  exact hc.stronglyMeasurable.integral_prod_right'

def wordDensity {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) (x : M.Index → ℝ) : ℂ :=
  letI := M.finiteIndex
  VectorFourier.fourierIntegral 𝐞 volume (coordinatePairing M.Index).toLinearMap₁₂
    (M.realWordIntegral letters w) x

theorem wordDensity_apply {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) (x : M.Index → ℝ) :
    letI := M.finiteIndex
    M.wordDensity letters w x = ∫ ξ, M.realWordIntegral letters w ξ*phase (-(∑ i, ξ i*x i)) :=
  letI := M.finiteIndex
  fourierIntegral_coordinatePairing (M.realWordIntegral letters w) x

theorem wordDensity_contDiff {n k : ℕ} (letters : List (SignedLetter n)) {w : (Fin n → ℝ) → ℂ}
    (hw : Continuous w) {A C : ℝ} (hC : 0 ≤ C) :
    letI := M.finiteIndex
    ∀ (hA : (Fintype.card M.Index : ℝ)+k < A),
      (∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ C*(1+‖ξ‖)^(-A)) →
      ContDiff ℝ k (M.wordDensity letters w) := by
  letI := M.finiteIndex
  intro hA hdecay
  let F := M.realWordIntegral letters w
  have hMom (j : ℕ) (hj : (j : ℕ∞) ≤ k) : Integrable (fun ξ => ‖ξ‖^j*‖F ξ‖) := by
    have hj' : j ≤ k := by exact_mod_cast hj
    have hjR : (j : ℝ) ≤ k := by exact_mod_cast hj'
    have hAj : (Fintype.card M.Index : ℝ)+j < A := by linarith
    exact integrable_fourierMoment (M.stronglyMeasurable_realWordIntegral letters hw).aestronglyMeasurable
      j hAj hC hdecay
  change ContDiff ℝ (k : ℕ∞)
    (VectorFourier.fourierIntegral 𝐞 volume (coordinatePairing M.Index).toLinearMap₁₂ F)
  exact VectorFourier.contDiff_fourierIntegral (coordinatePairing M.Index) (N := (k : ℕ∞))
    (f := F) hMom

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory WithLp
open scoped FourierTransform SchwartzMap
namespace NilpotentActions

theorem fourier_euclidean_coordinates {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℂ) (x : ι → ℝ) :
    𝓕 F (toLp 2 x) = ∫ ξ : ι → ℝ, F (toLp 2 ξ)*phase (-(∑ i, ξ i*x i)) := by
  rw [Real.fourier_eq']
  have he := PiLp.volume_preserving_toLp (ι := ι)
  rw [← he.integral_comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding _]
  apply integral_congr_ae
  filter_upwards with y
  have hinner : inner ℝ (toLp 2 y) (toLp 2 x) = ∑ i, y i*x i := by
    simp [PiLp.inner_apply,mul_comm]
  rw [hinner,smul_eq_mul,phase]
  rw [mul_comm (Complex.exp _) (F (toLp 2 y))]
  apply congrArg (F (toLp 2 y) * ·)
  congr 1
  push_cast
  ring

theorem fourierInv_euclidean_coordinates {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℂ) (x : ι → ℝ) :
    𝓕⁻ F (toLp 2 x) = ∫ ξ : ι → ℝ, F (toLp 2 ξ)*phase (∑ i, ξ i*x i) := by
  rw [Real.fourierInv_eq']
  have he := PiLp.volume_preserving_toLp (ι := ι)
  rw [← he.integral_comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding _]
  apply integral_congr_ae
  filter_upwards with y
  have hinner : inner ℝ (toLp 2 y) (toLp 2 x) = ∑ i, y i*x i := by
    simp [PiLp.inner_apply,mul_comm]
  rw [hinner,smul_eq_mul,phase]
  rw [mul_comm (Complex.exp _) (F (toLp 2 y))]
  apply congrArg (F (toLp 2 y) * ·)
  congr 1
  push_cast
  ring

theorem coordinateFourier_pair {ι : Type*} [Fintype ι] {F g : (ι → ℝ) → ℂ}
    (hF : Integrable F) (hg : Integrable g) :
    (∫ x, (∫ ξ, F ξ*phase (-(∑ i, ξ i*x i)))*g x) =
      ∫ ξ, F ξ*(∫ x, g x*phase (-(∑ i, x i*ξ i))) := by
  let L := coordinatePairing ι
  have hL : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => L.toLinearMap₁₂ p.1 p.2) := by
    have he (p : (ι → ℝ) × (ι → ℝ)) : L.toLinearMap₁₂ p.1 p.2 = ∑ i, p.1 i*p.2 i :=
      coordinatePairing_apply _ _
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hflip : L.toLinearMap₁₂.flip = L.toLinearMap₁₂ := by
    ext x y
    change coordinatePairing ι y x = coordinatePairing ι x y
    simp only [coordinatePairing_apply,mul_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL hF hg
  rw [hflip] at h
  dsimp only [L] at h
  simp_rw [fourierIntegral_coordinatePairing,smul_eq_mul] at h
  exact h

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem wordDensity_schwartz_pairing {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : Continuous w) (hwI : Integrable w) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters w) → ∀ φ : 𝓢(EuclideanSpace ℝ M.Index, ℂ),
      (∫ x, M.wordDensity letters w x*φ (toLp 2 x)) =
        ∫ u, w u*φ (toLp 2 (M.wordPoint letters u).coord) := by
  letI := M.finiteIndex
  intro hI φ
  let g (x : M.Index → ℝ) := φ (toLp 2 x)
  let H (x : M.Index → ℝ) := (𝓕 (φ : EuclideanSpace ℝ M.Index → ℂ)) (toLp 2 x)
  let P (u : Fin n → ℝ) := (M.wordPoint letters u).coord
  let E (ξ : M.Index → ℝ) (u : Fin n → ℝ) := phase (∑ i, ξ i*P u i)
  have hg : Integrable g :=
    MeasurePreserving.integrable_comp_of_integrable (PiLp.volume_preserving_toLp M.Index) φ.integrable
  have hH : Integrable H := by
    change Integrable (fun x : M.Index → ℝ => (𝓕 φ) (toLp 2 x))
    exact MeasurePreserving.integrable_comp_of_integrable (PiLp.volume_preserving_toLp M.Index) (𝓕 φ).integrable
  have hFourier (ξ : M.Index → ℝ) : H ξ = ∫ x, g x*phase (-(∑ i, x i*ξ i)) :=
    fourier_euclidean_coordinates φ ξ
  have hFourierInv (u : Fin n → ℝ) : ∫ ξ, H ξ*E ξ u = φ (toLp 2 (P u)) := by
    have he := fourierInv_euclidean_coordinates (𝓕 (φ : EuclideanSpace ℝ M.Index → ℂ)) (P u)
    rw [φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable] at he
    exact he.symm
  have hE : Continuous (fun p : (M.Index → ℝ) × (Fin n → ℝ) => E p.1 p.2) := by
    apply contDiff_phase.continuous.comp
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_fst).mul
      ((M.contDiff_wordCoordinate letters i).continuous.comp continuous_snd))
  have hProduct : Integrable (Function.uncurry (fun ξ u => (w u*E ξ u)*H ξ))
      ((volume : Measure (M.Index → ℝ)).prod (volume : Measure (Fin n → ℝ))) := by
    apply (hH.norm.mul_prod hwI.norm).mono
    · exact ((hw.comp continuous_snd).aestronglyMeasurable.mul hE.aestronglyMeasurable).mul hH.1.comp_fst
    · filter_upwards with p
      change ‖(w p.2*E p.1 p.2)*H p.1‖ ≤ ‖‖H p.1‖*‖w p.2‖‖
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [norm_mul,E,norm_phase,mul_one]
      rw [mul_comm]
  calc
    _ = ∫ ξ, M.realWordIntegral letters w ξ*H ξ := by
      change (∫ x, M.wordDensity letters w x*g x) = _
      simp_rw [M.wordDensity_apply]
      rw [coordinateFourier_pair hI hg]
      simp_rw [← hFourier]
    _ = ∫ ξ, ∫ u, (w u*E ξ u)*H ξ := by
      apply integral_congr_ae
      filter_upwards with ξ
      change (∫ u, w u*E ξ u)*H ξ = ∫ u, (w u*E ξ u)*H ξ
      rw [integral_mul_const]
    _ = ∫ u, ∫ ξ, (w u*E ξ u)*H ξ := integral_integral_swap hProduct
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      simp_rw [mul_assoc,mul_comm (E _ u)]
      rw [integral_const_mul,hFourierInv]

end GradedModel
end NilpotentActions
end

noncomputable section
open MeasureTheory WithLp
open scoped ContDiff SchwartzMap Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem wordDensity_test {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : Continuous w) (hwI : Integrable w) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters w) →
      ∀ {g : (M.Index → ℝ) → ℂ}, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∫ x, M.wordDensity letters w x*g x) =
          ∫ u, w u*g (M.wordPoint letters u).coord := by
  letI := M.finiteIndex
  intro hI g hg hgc
  let e : EuclideanSpace ℝ M.Index ≃L[ℝ] (M.Index → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : M.Index => ℝ)
  let F : EuclideanSpace ℝ M.Index → ℂ := g ∘ e
  have hF : ContDiff ℝ ∞ F := hg.comp e.contDiff
  have hFc : HasCompactSupport F := hgc.comp_homeomorph e.toHomeomorph
  let φ := hFc.toSchwartzMap hF
  have h := M.wordDensity_schwartz_pairing letters hw hwI hI φ
  exact h

theorem wordDensity_support {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters w) → Continuous (M.wordDensity letters w) →
      tsupport (M.wordDensity letters w) ⊆
        (fun u : Fin n → ℝ => (M.wordPoint letters u).coord) '' tsupport w := by
  letI := M.finiteIndex
  intro hI hCont
  let F := M.wordDensity letters w
  let P (u : Fin n → ℝ) := (M.wordPoint letters u).coord
  let K := P '' tsupport w
  have hP : Continuous P := continuous_pi (fun i => (M.contDiff_wordCoordinate letters i).continuous)
  have hKc : IsCompact K := hws.image hP
  apply closure_minimal _ hKc.isClosed
  intro x hx
  by_contra hNo
  have hx₀ : F x ≠ 0 := hx
  let r (y : M.Index → ℝ) : ℝ := (F y*star (F x)).re
  have hr : Continuous r := Complex.continuous_re.comp (hCont.mul continuous_const)
  have hrx : 0 < r x := by
    change 0 < (F x * (starRingEnd ℂ) (F x)).re
    rw [Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hx₀
  have hNear : Kᶜ ∩ {y | 0 < r y} ∈ 𝓝 x :=
    (hKc.isClosed.isOpen_compl.inter (isOpen_lt continuous_const hr)).mem_nhds ⟨hNo,hrx⟩
  obtain ⟨δ,hδ,hδSub⟩ := Metric.mem_nhds_iff.mp hNear
  let φ : ContDiffBump x := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let g (y : M.Index → ℝ) : ℂ := (φ y : ℂ)*star (F x)
  have hφ : ContDiff ℝ ∞ (fun y => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hg : ContDiff ℝ ∞ g := hφ.mul contDiff_const
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.mul_right (f' := fun _ => star (F x))
    exact φ.hasCompactSupport.comp_left (show ((0 : ℝ) : ℂ) = 0 by simp)
  have hZero : (∫ y, F y*g y) = 0 := by
    rw [M.wordDensity_test letters hw (hw.integrable_of_hasCompactSupport hws) hI hg hgc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards with u
    change w u*g (P u) = 0
    by_cases hu : w u = 0
    · rw [hu,zero_mul]
    · have hPK : P u ∈ K := ⟨u,subset_tsupport _ hu,rfl⟩
      have hφ₀ : φ (P u) = 0 := by
        by_contra hφu
        have he : P u ∈ Metric.ball x φ.rOut := φ.support_eq ▸ hφu
        have he' : P u ∈ Metric.ball x δ := Metric.ball_subset_ball (by dsimp [φ]; linarith) he
        exact (hδSub he').1 hPK
      change w u*((φ (P u) : ℂ)*star (F x)) = 0
      rw [hφ₀,Complex.ofReal_zero,zero_mul,mul_zero]
  let q (y : M.Index → ℝ) := (F y*g y).re
  have hq : Continuous q := Complex.continuous_re.comp (hCont.mul hg.continuous)
  have hqCpt : HasCompactSupport q :=
    (hgc.mul_left (f := F)).comp_left Complex.zero_re
  have he (y : M.Index → ℝ) : q y = φ y*r y := by
    unfold q g r
    rw [← mul_assoc,mul_comm (F y) (φ y : ℂ),mul_assoc,Complex.mul_re]
    simp
  have hn (y : M.Index → ℝ) : 0 ≤ q y := by
    rw [he]
    by_cases hfy : φ y = 0
    · rw [hfy,zero_mul]
    · have hy : y ∈ Metric.ball x φ.rOut := φ.support_eq ▸ hfy
      have hy' := hδSub (Metric.ball_subset_ball (by dsimp [φ]; linarith) hy)
      exact mul_nonneg φ.nonneg hy'.2.le
  have hqx : q x ≠ 0 := by
    rw [he,φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le),one_mul]
    exact hrx.ne'
  have hpos := hq.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hqCpt hn hqx
  have hComp : HasCompactSupport (fun y => F y*g y) := hgc.mul_left
  have hInt : Integrable (fun y => F y*g y) := (hCont.mul hg.continuous).integrable_of_hasCompactSupport hComp
  have hqZero : ∫ y, q y = 0 := by
    change (∫ y, RCLike.re (F y*g y)) = 0
    rw [integral_re hInt,hZero,map_zero]
  rw [hqZero] at hpos
  exact (lt_irrefl _ hpos)

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff
namespace NilpotentActions

/-- The pushforward of the absolute weight controls the weighted integral of a test. -/
private theorem weightedTest_control {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {P : X → Y} (hP : Measurable P) {w : X → ℂ} (hw : Measurable w)
    {f : Y → ℂ} (hf : Measurable f) :
    (∫⁻ x, ‖w x*f (P x)‖ₑ ∂μ) = ∫⁻ y, ‖f y‖ₑ ∂Measure.map P (μ.withDensity fun x => ‖w x‖ₑ) := by
  rw [lintegral_map hf.enorm hP]
  rw [lintegral_withDensity_eq_lintegral_mul _ hw.enorm
    (show Measurable (fun x => ‖f (P x)‖ₑ) from (hf.comp hP).enorm)]
  simp only [enorm_mul,Pi.mul_apply]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem wordDensity_measurableTest {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters w) → Continuous (M.wordDensity letters w) →
      ∀ (f : (M.Index → ℝ) → ℂ), Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
        (∫ x, M.wordDensity letters w x*f x) = ∫ u, w u*f (M.wordPoint letters u).coord := by
  letI := M.finiteIndex
  intro hI hF f hf hfB
  let F := M.wordDensity letters w
  let P (u : Fin n → ℝ) := (M.wordPoint letters u).coord
  have hP : Measurable P := (continuous_pi fun i => (M.contDiff_wordCoordinate letters i).continuous).measurable
  have hK := hws.image (continuous_pi fun i => (M.contDiff_wordCoordinate letters i).continuous)
  have hFc : HasCompactSupport F := hK.of_isClosed_subset (isClosed_tsupport F)
    (M.wordDensity_support letters hw hws hI hF)
  have hFI : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have hwI : Integrable w := hw.integrable_of_hasCompactSupport hws
  let μF : Measure (M.Index → ℝ) := volume.withDensity (fun x => ‖F x‖ₑ)
  let μw : Measure (Fin n → ℝ) := volume.withDensity (fun u => ‖w u‖ₑ)
  let μ := μF + Measure.map P μw
  letI : IsFiniteMeasure μF := isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hFI.2).ne
  letI : IsFiniteMeasure μw := isFiniteMeasure_withDensity (hasFiniteIntegral_iff_enorm.mp hwI.2).ne
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hFcontrol {v : (M.Index → ℝ) → ℂ} (hv : Measurable v) :
      (∫⁻ x, ‖F x*v x‖ₑ) ≤ ∫⁻ x, ‖v x‖ₑ ∂μ := by
    have he := weightedTest_control (μ := volume) measurable_id hF.measurable hv
    rw [Measure.map_id] at he
    refine (show (∫⁻ x, ‖F x*v x‖ₑ) = ∫⁻ x, ‖v x‖ₑ ∂μF from he).le.trans ?_
    exact lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
  have hwcontrol {v : (M.Index → ℝ) → ℂ} (hv : Measurable v) :
      (∫⁻ x, ‖w x*v (P x)‖ₑ) ≤ ∫⁻ x, ‖v x‖ₑ ∂μ := by
    rw [weightedTest_control hP hw.measurable hv]
    exact lintegral_mono' (Measure.le_add_left le_rfl) le_rfl
  have hPair {v : (M.Index → ℝ) → ℂ} (hv : Measurable v) (hvI : Integrable v μ) :
      Integrable (fun x => F x*v x) ∧ Integrable (fun u => w u*v (P u)) := by
    have hh := hasFiniteIntegral_iff_enorm.mp hvI.2
    exact ⟨⟨(hF.measurable.mul hv).aestronglyMeasurable,
        hasFiniteIntegral_iff_enorm.mpr ((hFcontrol hv).trans_lt hh)⟩,
      ⟨(hw.measurable.mul (hv.comp hP)).aestronglyMeasurable,
        hasFiniteIntegral_iff_enorm.mpr ((hwcontrol hv).trans_lt hh)⟩⟩
  obtain ⟨C,hC⟩ := hfB
  have hfI : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  obtain ⟨hfF,hfw⟩ := hPair hf hfI
  apply eq_of_sub_eq_zero
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra! h
  let ε := ‖(∫ x, F x*f x) - ∫ u, w u*f (P u)‖/3
  have hε : 0 < ε := div_pos h (by norm_num)
  obtain ⟨g,hgc,hg,hgErr⟩ := (memLp_one_iff_integrable.mpr hfI).exist_eLpNorm_sub_le
    (by simp : (1 : ℝ≥0∞) ≠ ⊤) le_rfl hε
  let v := f-g
  have hv : Measurable v := hf.sub hg.continuous.measurable
  have hE : (∫⁻ x, ‖v x‖ₑ ∂μ) ≤ ENNReal.ofReal ε := by
    rw [← eLpNorm_one_eq_lintegral_enorm hv.aestronglyMeasurable]
    exact hgErr
  obtain ⟨hgF,hgw⟩ := hPair hg.continuous.measurable (hg.continuous.integrable_of_hasCompactSupport hgc)
  have h₁ : ‖∫ x, F x*v x‖ ≤ ε := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm : AEStronglyMeasurable (fun x => F x*v x) volume := (hF.measurable.mul hv).aestronglyMeasurable
    rw [integral_norm_eq_lintegral_enorm hm]
    exact ENNReal.toReal_le_of_le_ofReal hε.le ((hFcontrol hv).trans hE)
  have h₂ : ‖∫ u, w u*v (P u)‖ ≤ ε := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm : AEStronglyMeasurable (fun u => w u*v (P u)) volume :=
      (hw.measurable.mul (hv.comp hP)).aestronglyMeasurable
    rw [integral_norm_eq_lintegral_enorm hm]
    exact ENNReal.toReal_le_of_le_ofReal hε.le ((hwcontrol hv).trans hE)
  have he := M.wordDensity_test letters hw hwI hI hg hgc
  have hSub : (∫ x, F x*f x) - (∫ u, w u*f (P u)) =
      (∫ x, F x*v x) - (∫ u, w u*v (P u)) := by
    simp only [v,Pi.sub_apply,mul_sub]
    rw [integral_sub hfF hgF,integral_sub hfw hgw]
    change (∫ x, F x*g x) = (∫ u, w u*g (P u)) at he
    rw [he]
    abel
  have hh := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [← hSub] at hh
  dsimp only [ε] at hh
  linarith

theorem wordPushforward {n k : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) {A C : ℝ} (hC : 0 ≤ C) :
    letI := M.finiteIndex
    ∀ (_ : (Fintype.card M.Index : ℝ)+k < A),
      (∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ C*(1+‖ξ‖)^(-A)) →
      ContDiff ℝ k (M.wordDensity letters w) ∧
      (∀ j ≤ k, ∃ Cj ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j (M.wordDensity letters w) x‖ ≤ Cj) ∧
      tsupport (M.wordDensity letters w) ⊆
        (fun u : Fin n → ℝ => (M.wordPoint letters u).coord) '' tsupport w ∧
      (volume.withDensityᵥ w).map (fun u => (M.wordPoint letters u).coord) =
        volume.withDensityᵥ (M.wordDensity letters w) := by
  letI := M.finiteIndex
  intro hA hDecay
  let F := M.wordDensity letters w
  let P (u : Fin n → ℝ) := (M.wordPoint letters u).coord
  have hP : Continuous P := continuous_pi fun i => (M.contDiff_wordCoordinate letters i).continuous
  have hI : Integrable (M.realWordIntegral letters w) := by
    have h := integrable_fourierMoment (M.stronglyMeasurable_realWordIntegral letters hw).aestronglyMeasurable
      0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hC hDecay
    exact (integrable_norm_iff (M.stronglyMeasurable_realWordIntegral letters hw).aestronglyMeasurable).mp
      (by simpa using h)
  have hF := M.wordDensity_contDiff letters hw hC hA hDecay
  have hS := M.wordDensity_support letters hw hws hI hF.continuous
  have hK := hws.image hP
  refine ⟨hF,?_,hS,?_⟩
  · intro j hj
    have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hF.continuous_iteratedFDeriv hj').continuousOn
    refine ⟨max 0 A,le_max_left _ _,fun x => ?_⟩
    by_cases hx : x ∈ P '' tsupport w
    · exact (hA x hx).trans (le_max_right _ _)
    · have hz : iteratedFDeriv ℝ j F x = 0 := by
        by_contra hn
        exact hx (hS (tsupport_iteratedFDeriv_subset j (subset_tsupport _ hn)))
      rw [hz,norm_zero]
      exact le_max_left _ _
  · apply VectorMeasure.ext
    intro S hSmeas
    have hFc : HasCompactSupport F := hK.of_isClosed_subset (isClosed_tsupport F) hS
    rw [VectorMeasure.map_apply _ hP.measurable hSmeas,
      withDensityᵥ_apply (hw.integrable_of_hasCompactSupport hws) (hP.measurable hSmeas),
      withDensityᵥ_apply (hF.continuous.integrable_of_hasCompactSupport hFc) hSmeas]
    classical
    let f : (M.Index → ℝ) → ℂ := S.indicator 1
    have hf : Measurable f := measurable_const.indicator hSmeas
    have hfB : ∀ x, ‖f x‖ ≤ 1 := by
      intro x
      by_cases hx : x ∈ S <;> simp [f,Set.indicator, hx]
    have he := M.wordDensity_measurableTest letters hw hws hI hF.continuous f hf ⟨1,hfB⟩
    rw [← integral_indicator hSmeas,← integral_indicator (hP.measurable hSmeas)]
    calc
      _ = (∫ u, w u*f (P u)) := by
        apply integral_congr_ae
        filter_upwards with u
        by_cases hu : P u ∈ S <;> simp [f,Set.indicator,Set.mem_preimage,hu,P] at hu ⊢
      _ = (∫ x, F x*f x) := he.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ S <;> simp [f,F,Set.indicator,hx]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

theorem unitCircle_norm_lower_of_annihilated {u : UnitAddCircle} {q : ℕ}
    (hq : 0 < q) (hqu : q • u = 0) (hu : u ≠ 0) : 1 ≤ (q : ℝ)*‖u‖ := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqu
  have hh := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hdvd hq)) hu
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hq hdvd) (norm_nonneg _))

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

def majorCenters (Q : ℕ) : Set (M.Index → UnitAddCircle) :=
  {α | ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ q • α = 0}

def majorBox (t : ℝ) (Q : ℕ) (α : M.Index → UnitAddCircle) : Set (M.Index → UnitAddCircle) :=
  {θ | ∀ i, ‖θ i-α i‖ ≤ (Q : ℝ)/t^M.weight i}

theorem majorBoxes_cover {t : ℝ} (ht : 0 < t) (Q : ℕ) :
    {θ | M.torusWordHeight t θ ≤ Q} ⊆ ⋃ α ∈ M.majorCenters Q, M.majorBox t Q α := by
  letI := M.finiteIndex
  intro θ hθ
  obtain ⟨q,hq,hH⟩ := M.torusWordHeight_attained t θ
  have hq₀ : 0 < q := (mem_Icc.mp hq).1
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq₀
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
  have hθ' : M.torusHeightCandidate t θ q ≤ (Q : ℝ) := hH ▸ hθ
  have hqQ : q ≤ Q := by
    have hh : (q : ℝ) ≤ (Q : ℝ) := (le_max_left _ _).trans hθ'
    exact_mod_cast hh
  have hlift (i : M.Index) : ∃ x : ℝ, (x : UnitAddCircle) = θ i := QuotientAddGroup.mk_surjective _
  choose x hx using hlift
  let a (i : M.Index) : ℤ := round ((q : ℝ)*x i)
  let α (i : M.Index) : UnitAddCircle := ((a i : ℝ)/(q : ℝ) : ℝ)
  have hα : q • α = 0 := by
    funext i
    change q • (↑((a i : ℝ)/(q : ℝ)) : UnitAddCircle) = 0
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_comm (q : ℝ),div_mul_cancel₀ _ hqR.ne']
    rw [← mul_one (a i : ℝ),← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  refine Set.mem_iUnion₂.mpr ⟨α,⟨q,hq₀,hqQ,hα⟩,?_⟩
  intro i
  rw [← hx i,show α i = _ from rfl,← AddCircle.coe_sub,UnitAddCircle.norm_eq]
  have hdist : |x i-(a i : ℝ)/(q : ℝ)| ≤ (Q : ℝ)/t^M.weight i := by
    have h1 : ‖q • θ i‖ ≤ (Q : ℝ)/t^M.weight i :=
      (le_div_iff₀ (pow_pos ht _)).mpr (by
        rw [mul_comm]
        exact (le_sup' (f := fun j => t^M.weight j*‖q • θ j‖) (mem_univ i)).trans
          ((le_max_right _ _).trans hθ'))
    have hdistEq : ‖q • θ i‖ = |(q : ℝ)*x i-(a i : ℝ)| := by
      rw [← hx i,← AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq]
    rw [show x i-(a i : ℝ)/(q : ℝ) = ((q : ℝ)*x i-(a i : ℝ))/(q : ℝ) by field_simp]
    rw [abs_div,abs_of_pos hqR,← hdistEq]
    exact (div_le_self (norm_nonneg _) hq₁).trans h1
  exact ((round_le _ (0 : ℤ)).trans_eq (by simp)).trans hdist

theorem majorBoxes_disjoint {t : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (ht : (Q : ℝ)^4 ≤ t) :
    Set.PairwiseDisjoint (M.majorCenters Q) (M.majorBox t Q) := by
  intro α hα β hβ hne
  obtain ⟨q,hq,hqQ,hqα⟩ := hα
  obtain ⟨r,hr,hrQ,hrβ⟩ := hβ
  obtain ⟨i,hi⟩ : ∃ i, α i ≠ β i := by
    by_contra! hh
    exact hne (funext hh)
  let u := α i-β i
  have hu : u ≠ 0 := sub_ne_zero.mpr hi
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ht₁ : 1 ≤ t := (one_le_pow₀ (by linarith)).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hqi : q • α i = 0 := congrFun hqα i
  have hri : r • β i = 0 := congrFun hrβ i
  have hden : ∃ a : ℕ, 0 < a ∧ a ≤ Q*(Q-1) ∧ a • u = 0 := by
    by_cases hh : q = r
    · refine ⟨q,hq,hqQ.trans ?_,?_⟩
      · simpa using Nat.mul_le_mul_left Q (show 1 ≤ Q-1 by omega)
      · rw [nsmul_sub,hqi,hh,hri,sub_self]
    · refine ⟨q*r,Nat.mul_pos hq hr,?_,?_⟩
      · rcases lt_or_gt_of_ne hh with hqr | hrq
        · rw [mul_comm q]
          exact Nat.mul_le_mul hrQ (by omega)
        · exact Nat.mul_le_mul hqQ (by omega)
      · rw [nsmul_sub,mul_nsmul,mul_nsmul,smul_comm r q (β i),hqi,hri,smul_zero,smul_zero,sub_self]
  obtain ⟨a,ha,haQ,haU⟩ := hden
  refine Set.disjoint_left.mpr fun θ hθα hθβ => ?_
  have hLower := unitCircle_norm_lower_of_annihilated ha haU hu
  have hUpper : ‖u‖ ≤ 2*(Q : ℝ)/t^M.weight i := by
    have he : u = (α i-θ i)+(θ i-β i) := by unfold u; abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (α i),two_mul,add_div]
    exact add_le_add (hθα i) (hθβ i)
  have hw : t ≤ t^M.weight i := by simpa using pow_le_pow_right₀ ht₁ (M.positive i)
  have hα' : (a : ℝ) ≤ (Q : ℝ)*((Q : ℝ)-1) := by
    rw [← Nat.cast_one,← Nat.cast_sub (by omega : 1 ≤ Q),← Nat.cast_mul]
    exact_mod_cast haQ
  have hContra : (a : ℝ)*‖u‖ < 1 := by
    calc
      _ ≤ (a : ℝ)*(2*(Q : ℝ)/t^M.weight i) :=
        mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg _)
      _ < _ := by
        rw [← mul_div_assoc,div_lt_one (pow_pos ht₀ _)]
        have hb := mul_le_mul_of_nonneg_right hα' (by positivity : 0 ≤ 2*(Q : ℝ))
        have hsep : 2*(Q : ℝ)^2*((Q : ℝ)-1) < (Q : ℝ)^4 := by
          have hd : 2*((Q : ℝ)-1) < (Q : ℝ)^2 := by nlinarith [sq_nonneg ((Q : ℝ)-1)]
          nlinarith [mul_lt_mul_of_pos_left hd (by positivity : 0 < (Q : ℝ)^2)]
        have hhsep : ((Q : ℝ)*((Q : ℝ)-1))*(2*(Q : ℝ)) < (Q : ℝ)^4 := by
          convert hsep using 1 <;> ring
        exact hb.trans_lt (hhsep.trans_le (ht.trans hw))
  exact hLower.not_gt hContra

theorem majorBox_volume {t : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (ht : (Q : ℝ)^4 ≤ t)
    (α : M.Index → UnitAddCircle) :
    letI := M.finiteIndex
    volume (M.majorBox t Q α) =
      ENNReal.ofReal (((2 : ℝ)*Q)^Fintype.card M.Index/t^(∑ i : M.Index, M.weight i)) := by
  letI := M.finiteIndex
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₁ : (1 : ℝ) ≤ Q := by linarith
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have he : M.majorBox t Q α =
      Set.pi Set.univ (fun i => Metric.closedBall (α i) ((Q : ℝ)/t^M.weight i)) := by
    ext θ
    simp [majorBox,Metric.mem_closedBall,dist_eq_norm]
  rw [he,volume_pi_pi]
  have h (i : M.Index) : (volume : Measure UnitAddCircle) (Metric.closedBall (α i) ((Q : ℝ)/t^M.weight i)) =
      ENNReal.ofReal (2*((Q : ℝ)/t^M.weight i)) := by
    rw [AddCircle.volume_closedBall,min_eq_right]
    rw [← mul_div_assoc,div_le_one (pow_pos ht₀ _)]
    have hqw : (Q : ℝ)^4 ≤ t^M.weight i :=
      ht.trans (by simpa using pow_le_pow_right₀ ht₁ (M.positive i))
    have hQsq : 2*(Q : ℝ) ≤ (Q : ℝ)^2 := by nlinarith
    exact hQsq.trans ((pow_le_pow_right₀ hQ₁ (by decide : 2 ≤ 4)).trans hqw)
  simp_rw [h,← mul_div_assoc]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),prod_div_distrib,prod_const,
    card_univ,prod_pow_eq_pow_sum]

noncomputable def qMajorCenters (q : ℕ) : Finset (M.Index → UnitAddCircle) := by
  classical
  letI := M.finiteIndex
  letI : DecidableEq (M.Index → UnitAddCircle) := Classical.decEq _
  exact if hq : 0 < q then
    letI : NeZero q := ⟨hq.ne'⟩
    univ.image (fun a : M.Index → ZMod q => fun j => ZMod.toAddCircle (a j))
  else
    ∅

theorem mem_qMajorCenters {q : ℕ} (hq : 0 < q) (α : M.Index → UnitAddCircle) :
    α ∈ M.qMajorCenters q ↔ q • α = 0 := by
  classical
  letI := M.finiteIndex
  letI : NeZero q := ⟨hq.ne'⟩
  simp only [qMajorCenters,hq,dite_eq_left,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨a,rfl⟩
    funext i
    change q • ZMod.toAddCircle (a i) = 0
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  · intro h
    have hi (i : M.Index) : ∃ a : ZMod q, ZMod.toAddCircle a = α i :=
      exists_frequency_of_annihilated (α i) (congrFun h i)
    choose a ha using hi
    exact ⟨a,funext ha⟩

noncomputable def majorCentersFinset (Q : ℕ) : Finset (M.Index → UnitAddCircle) := by
  classical
  exact (Icc 1 Q).biUnion M.qMajorCenters

theorem mem_majorCentersFinset (Q : ℕ) (α : M.Index → UnitAddCircle) :
    α ∈ M.majorCentersFinset Q ↔ α ∈ M.majorCenters Q := by
  classical
  rw [majorCentersFinset,mem_biUnion,majorCenters,Set.mem_setOf_eq]
  exact ⟨fun ⟨q,hq,hα⟩ => ⟨q,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,
    (M.mem_qMajorCenters (mem_Icc.mp hq).1 α).mp hα⟩,
    fun ⟨q,hq,hqQ,hα⟩ => ⟨q,mem_Icc.mpr ⟨hq,hqQ⟩,(M.mem_qMajorCenters hq α).mpr hα⟩⟩

theorem card_majorCentersFinset (Q : ℕ) :
    letI := M.finiteIndex
    (M.majorCentersFinset Q).card ≤ Q^(Fintype.card M.Index+1) := by
  classical
  letI := M.finiteIndex
  letI : DecidableEq (M.Index → UnitAddCircle) := Classical.decEq _
  rw [majorCentersFinset]
  refine (card_biUnion_le).trans ?_
  have hq (q : ℕ) (hq : q ∈ Icc 1 Q) : (M.qMajorCenters q).card ≤ Q^Fintype.card M.Index := by
    have hq₀ : 0 < q := (mem_Icc.mp hq).1
    letI : NeZero q := ⟨hq₀.ne'⟩
    simp only [qMajorCenters,hq₀,dite_eq_left]
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,ZMod.card]
    exact Nat.pow_le_pow_left (mem_Icc.mp hq).2 _
  exact (sum_le_sum hq).trans (by simp [Nat.card_Icc,pow_succ,mul_comm])

end GradedModel
end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NilpotentActions

theorem unitCircle_chart_measurePreserving (a : UnitAddCircle) {r : ℝ} (hr : r < 1/2) :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)+a)
      (volume.restrict (Icc (-r) r)) (volume.restrict (Metric.closedBall a r)) := by
  let f := fun x : ℝ => (x : UnitAddCircle)+a
  let I := Ioc (-(1/2) : ℝ) (1/2)
  let S := Metric.closedBall a r
  have hf : MeasurePreserving f (volume.restrict I) := by
    have h := (measurePreserving_add_right volume a).comp (UnitAddCircle.measurePreserving_mk (-(1/2)))
    rw [show -(1/2 : ℝ)+1 = 1/2 by norm_num] at h
    exact h
  have hpre : f ⁻¹' S ∩ I = Icc (-r) r := by
    ext x
    constructor
    · rintro ⟨hx,hI⟩
      have habs : |x| ≤ 1/2 := abs_le.mpr ⟨hI.1.le,hI.2⟩
      have he : ‖(x : UnitAddCircle)‖ = |x| :=
        (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using habs)
      change dist ((x : UnitAddCircle)+a) a ≤ r at hx
      rw [dist_eq_norm,add_sub_cancel_right,he] at hx
      exact abs_le.mp hx
    · intro hx
      have habs : |x| ≤ r := abs_le.mpr hx
      have he : ‖(x : UnitAddCircle)‖ = |x| :=
        (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
          (by simpa using habs.trans hr.le)
      refine ⟨?_,⟨by linarith [hx.1],hx.2.trans hr.le⟩⟩
      change dist ((x : UnitAddCircle)+a) a ≤ r
      rw [dist_eq_norm,add_sub_cancel_right,he]
      exact habs
  refine ⟨hf.measurable,?_⟩
  rw [← hf.map_eq,Measure.restrict_map hf.measurable measurableSet_closedBall,
    Measure.restrict_restrict (hf.measurable measurableSet_closedBall),hpre]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

def centeredMajorBox (t : ℝ) (Q : ℕ) : Set (M.Index → ℝ) :=
  Set.pi Set.univ (fun i => Icc (-((Q : ℝ)/t^M.weight i)) ((Q : ℝ)/t^M.weight i))

def realFrequencyCube (Q : ℕ) : Set (M.Index → ℝ) :=
  Set.pi Set.univ (fun _ => Icc (-(Q : ℝ)) (Q : ℝ))

theorem majorBox_chart_measurePreserving {t : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (ht : (Q : ℝ)^4 ≤ t)
    (α : M.Index → UnitAddCircle) :
    letI := M.finiteIndex
    MeasurePreserving (fun x : M.Index → ℝ => fun i => (x i : UnitAddCircle)+α i)
      (volume.restrict (M.centeredMajorBox t Q)) (volume.restrict (M.majorBox t Q α)) := by
  letI := M.finiteIndex
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₁ : (1 : ℝ) ≤ Q := by linarith
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hsmall (i : M.Index) : (Q : ℝ)/t^M.weight i < 1/2 := by
    rw [div_lt_iff₀ (pow_pos ht₀ _)]
    have htw : t ≤ t^M.weight i := by simpa using (pow_le_pow_right₀ ht₁ (M.positive i))
    have hQ3 : (Q : ℝ)^2 < (Q : ℝ)^4 := pow_lt_pow_right₀ (by linarith) (by decide)
    have hQ2 : 2*(Q : ℝ) ≤ (Q : ℝ)^2 := by nlinarith
    have hStrict := hQ2.trans_lt (hQ3.trans_le (ht.trans htw))
    linarith
  have hm : M.majorBox t Q α =
      Set.pi Set.univ (fun i => Metric.closedBall (α i) ((Q : ℝ)/t^M.weight i)) := by
    ext θ
    simp [majorBox,Metric.mem_closedBall,dist_eq_norm]
  rw [hm,centeredMajorBox]
  change MeasurePreserving _ ((Measure.pi fun _ => volume).restrict _) ((Measure.pi fun _ => volume).restrict _)
  rw [Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun i => by
    simpa only [neg_div] using unitCircle_chart_measurePreserving (α i) (hsmall i))

variable [M.ProductLaws]

theorem majorBox_rescaled_map {t : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (ht : (Q : ℝ)^4 ≤ t)
    (α : M.Index → UnitAddCircle) :
    letI := M.finiteIndex
    ENNReal.ofReal ((t⁻¹)^M.homogeneousDimension) •
      Measure.map (fun x : M.Index → ℝ => fun i =>
        ((M.weightedDilation t⁻¹ x i : ℝ) : UnitAddCircle)+α i)
          (volume.restrict (M.realFrequencyCube Q)) =
      volume.restrict (M.majorBox t Q α) := by
  letI := M.finiteIndex
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ht₀ : 0 < t := (pow_pos (by linarith : (0 : ℝ) < Q) 4).trans_le ht
  let f (x : M.Index → ℝ) (i : M.Index) : UnitAddCircle := (x i : UnitAddCircle)+α i
  let g := M.weightedDilation t⁻¹
  let B := M.centeredMajorBox t Q
  have hf := M.majorBox_chart_measurePreserving hQ ht α
  have hg : Measurable g := (M.weightedDilationMeasurableEquiv (inv_ne_zero ht₀.ne')).measurable
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hpre : g ⁻¹' B = M.realFrequencyCube Q := by
    ext x
    simp only [g,B,centeredMajorBox,realFrequencyCube,mem_preimage,mem_pi,mem_univ,true_implies,
      weightedDilation,inv_pow,inv_mul_eq_div,mem_Icc,← neg_div]
    exact forall_congr' fun i => by
      rw [div_le_div_iff_of_pos_right (pow_pos ht₀ _),div_le_div_iff_of_pos_right (pow_pos ht₀ _)]
  have he := congrArg (fun μ => μ.restrict B) (M.map_volume_weightedDilation (inv_pos.mpr ht₀))
  have hscaled : ENNReal.ofReal ((t⁻¹)^M.homogeneousDimension) • Measure.map g
      (volume.restrict (M.realFrequencyCube Q)) = volume.restrict B := by
    simpa only [Measure.restrict_smul,Measure.restrict_map hg hB,hpre,g] using he
  change ENNReal.ofReal ((t⁻¹)^M.homogeneousDimension) •
    Measure.map (f ∘ g) (volume.restrict (M.realFrequencyCube Q)) = _
  rw [← Measure.map_map hf.measurable hg,← Measure.map_smul _ hf.measurable.aemeasurable,hscaled]
  exact hf.map_eq

theorem majorBox_integral {t : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (ht : (Q : ℝ)^4 ≤ t)
    (α : M.Index → UnitAddCircle) (F : (M.Index → UnitAddCircle) → ℂ) (hF : Measurable F) :
    letI := M.finiteIndex
    (∫ θ in M.majorBox t Q α, F θ) =
      (t⁻¹)^M.homogeneousDimension • ∫ x in M.realFrequencyCube Q,
        F (fun i => ((M.weightedDilation t⁻¹ x i : ℝ) : UnitAddCircle)+α i) := by
  letI := M.finiteIndex
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have ht₀ : 0 < t := (pow_pos (by linarith : (0 : ℝ) < Q) 4).trans_le ht
  let f (x : M.Index → ℝ) (i : M.Index) : UnitAddCircle := (x i : UnitAddCircle)+α i
  let g := M.weightedDilation t⁻¹
  have hf : Measurable f := (M.majorBox_chart_measurePreserving hQ ht α).measurable
  have hg : Measurable g := (M.weightedDilationMeasurableEquiv (inv_ne_zero ht₀.ne')).measurable
  rw [← M.majorBox_rescaled_map hQ ht α,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  change _ • (∫ y, F y ∂Measure.map (f ∘ g) (volume.restrict (M.realFrequencyCube Q))) = _
  rw [integral_map (hf.comp hg).aemeasurable hF.aestronglyMeasurable]
  rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Set
open scoped Interval ContDiff
namespace NilpotentActions

theorem one_interval_mesh_error {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a ≤ b) :
    ‖((b-a : ℝ) : ℂ)*f a-(∫ x in a..b, f x)‖ ≤
      (b-a)*(∫ x in a..b, ‖deriv f x‖) := by
  have hc := hf.continuous_deriv (by norm_num)
  have hd := hf.differentiable (by norm_num)
  have hPoint (x : ℝ) (hx : x ∈ Ι a b) :
      ‖f a-f x‖ ≤ ∫ y in a..b, ‖deriv f y‖ := by
    rw [uIoc_of_le hab] at hx
    have hax : a ≤ x := hx.1.le
    have he := intervalIntegral.integral_deriv_eq_sub (f := f) (a := a) (b := x)
      (fun y _ => hd y) (hc.intervalIntegrable a x)
    rw [norm_sub_rev,← he]
    refine (intervalIntegral.norm_integral_le_integral_norm hax).trans ?_
    rw [intervalIntegral.integral_of_le hax,intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hc.norm.integrableOn_Ioc (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (Filter.Eventually.of_forall fun y hy => ⟨hy.1,hy.2.trans hx.2⟩)
  have hConst : (∫ _ : ℝ in a..b, f a) = ((b-a : ℝ) : ℂ)*f a := by
    rw [intervalIntegral.integral_const,Complex.real_smul]
  rw [← hConst,← intervalIntegral.integral_sub intervalIntegrable_const (hf.continuous.intervalIntegrable a b)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hPoint).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm])

theorem finiteFirstOrderMesh {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (N : ℕ)
    (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ‖(h : ℂ)*(∑ j ∈ range N, f (a+h*j))-(∫ x in a..(a+h*N), f x)‖ ≤
      h*(∫ x in a..(a+h*N), ‖deriv f x‖) := by
  let p (j : ℕ) := a+h*j
  have hc := hf.continuous_deriv (by norm_num)
  have h₀ (j : ℕ) : p j ≤ p (j+1) := by
    have he : p (j+1) = p j+h := by unfold p; push_cast; ring
    linarith
  have hp (j : ℕ) : p (j+1)-p j = h := by unfold p; push_cast; ring
  have hInt (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ x in a..(a+h*N), g x) = ∑ j ∈ range N, ∫ x in (p j)..(p (j+1)), g x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p) (n := N)
      (f := g) (fun j _ => hg.intervalIntegrable (p j) (p (j+1)))
    simpa only [p,Nat.cast_zero,mul_zero,add_zero] using h.symm
  have hInt' :
      (∫ x in a..(a+h*N), f x) = ∑ j ∈ range N, ∫ x in (p j)..(p (j+1)), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p) (n := N)
      (f := f) (fun j _ => hf.continuous.intervalIntegrable (p j) (p (j+1)))
    simpa only [p,Nat.cast_zero,mul_zero,add_zero] using h.symm
  rw [hInt',mul_sum,← sum_sub_distrib,hInt _ hc.norm,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
    have he := one_interval_mesh_error hf (h₀ j)
    rw [hp j] at he
    exact he)

theorem meshFirstOrder {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖(h : ℂ)*(∑' n : ℤ, f (a+h*n))-(∫ x, f x)‖ ≤ h*∫ x, ‖deriv f x‖ := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R := max 1 B+1
  have hR : 0 < R := by unfold R; linarith [le_max_left (1 : ℝ) B]
  have hRB : B < R := by unfold R; linarith [le_max_right (1 : ℝ) B]
  let L : ℤ := ⌊(-R-a)/h⌋
  let U : ℤ := ⌈(R-a)/h⌉
  let a₀ := a+h*(L : ℝ)
  let b₀ := a+h*(U : ℝ)
  have hL : a₀ ≤ -R := by
    have hl := (le_div_iff₀ hh).mp (Int.floor_le ((-R-a)/h))
    unfold a₀ L
    linarith
  have hU : R ≤ b₀ := by
    have hu := (div_le_iff₀ hh).mp (Int.le_ceil ((R-a)/h))
    unfold b₀ U
    linarith
  have hab : a₀ ≤ b₀ := by linarith
  have hLU : L ≤ U := by
    have h' : (L : ℝ) ≤ U := by
      apply (mul_le_mul_iff_right₀ hh).mp
      unfold a₀ b₀ at hab
      linarith
    exact_mod_cast h'
  let N := (U-L).toNat
  have hN : ((N : ℕ) : ℝ) = (U : ℝ)-(L : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hLU)
  have hEnd : a₀+h*N = b₀ := by rw [hN]; unfold a₀ b₀; ring
  have hSupport : Function.support f ⊆ Ioc a₀ b₀ := by
    intro y hy
    have hyB : |y| ≤ B := hB y (subset_tsupport f hy)
    have hyR : |y| < R := hyB.trans_lt hRB
    have hyy := abs_lt.mp hyR
    exact ⟨hL.trans_lt hyy.1,hyy.2.le.trans hU⟩
  have hInt : (∫ x in a₀..b₀, f x) = ∫ x, f x := by
    rw [intervalIntegral.integral_of_le hab,
      show (∫ x, f x) = ∫ x in (Set.univ : Set ℝ), f x from setIntegral_univ.symm]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
    intro y hy
    exact not_not.mp (fun hs => hy.2 (hSupport hs))
  have hSum : (∑' z : ℤ, f (a+h*z)) = ∑ j ∈ range N, f (a₀+h*j) := by
    rw [tsum_eq_sum (s := Finset.Ico L U),Int.Ico_eq_finset_map,sum_map]
    · apply sum_congr rfl
      intro j _
      apply congrArg f
      change a+h*((L+(j : ℤ) : ℤ) : ℝ) = a₀+h*j
      push_cast
      unfold a₀
      ring
    · intro z hz
      by_contra hn
      have hBz : |a+h*(z : ℝ)| ≤ B := by
        simpa only [id_eq,Real.norm_eq_abs] using hB (a+h*z) (subset_tsupport f hn)
      rw [Finset.mem_Ico,not_and_or,not_le,not_lt] at hz
      rcases hz with hz | hz
      · have hzz : (z : ℝ) ≤ L := by exact_mod_cast hz.le
        have hzz' : a+h*z ≤ a₀ := by unfold a₀; gcongr
        linarith [(abs_le.mp hBz).1]
      · have hzz : (U : ℝ) ≤ z := by exact_mod_cast hz
        have hzz' : b₀ ≤ a+h*z := by unfold b₀; gcongr
        linarith [(abs_le.mp hBz).2]
  rw [hSum,← hInt]
  have he := finiteFirstOrderMesh hf N a₀ hh.le
  rw [hEnd] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_le_integral
  · exact ((hf.continuous_deriv (by norm_num)).norm.integrable_of_hasCompactSupport hs.deriv.norm)
  · exact Filter.Eventually.of_forall fun x => norm_nonneg _

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Asymptotics
open scoped FourierTransform ContDiff SchwartzMap
namespace NilpotentActions

private theorem iteratedDeriv_integrable_of_compact {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (m : ℕ) :
    Integrable (iteratedDeriv m f) := by
  apply (hf.continuous_iteratedDeriv m (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
  induction m with
  | zero => simpa using hs
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem fourier_iteratedDeriv_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖𝓕 f x‖ ≤ (((2*Real.pi : ℝ)^m)⁻¹*∫ y, ‖iteratedDeriv m f y‖)*|x|^(-(m : ℝ)) := by
  have hEq := congrFun (Real.fourier_iteratedDeriv hf
    (fun n _ => iteratedDeriv_integrable_of_compact hf hs n) (n := m) (by exact_mod_cast le_top)) x
  have hNorm := Real.norm_fourier_le_integral_norm (iteratedDeriv m f) x
  rw [hEq,norm_smul,norm_pow] at hNorm
  have hCoeff : ‖(2 : ℂ)*(Real.pi : ℂ)*Complex.I*(x : ℂ)‖ = (2*Real.pi)*|x| := by
    simp [norm_mul,Complex.norm_real,abs_of_nonneg Real.pi_nonneg]
  rw [hCoeff,mul_pow] at hNorm
  have hπ := pow_pos (mul_pos (show 0 < (2 : ℝ) by norm_num) Real.pi_pos) m
  have hX := pow_pos (abs_pos.mpr hx) m
  have hDiv : ‖𝓕 f x‖ ≤ (∫ y, ‖iteratedDeriv m f y‖)/((2*Real.pi)^m*|x|^m) :=
    (le_div_iff₀ (mul_pos hπ hX)).mpr (by rwa [mul_comm])
  refine hDiv.trans_eq ?_
  rw [Real.rpow_neg (abs_nonneg x),Real.rpow_natCast,div_eq_mul_inv,mul_inv_rev]
  ring

theorem meshHighOrderUnit {m : ℕ} (hm : 2 ≤ m) :
    ∃ C ≥ 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ a : ℝ,
      ‖(∑' n : ℤ, f (a+n))-(∫ y, f y)‖ ≤ C*∫ y, ‖iteratedDeriv m f y‖ := by
  let K (n : ℤ) := |(n : ℝ)|^(-(m : ℝ))
  have hK : Summable K := by
    apply Real.summable_abs_int_rpow
    have hh : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let P := ((2*Real.pi : ℝ)^m)⁻¹
  refine ⟨P*(∑' n : ℤ, K n),mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity),?_⟩
  intro f hf hs a
  let G := hs.toSchwartzMap hf
  let U (n : ℤ) := 𝓕 f n * fourier n (a : UnitAddCircle)
  let V (n : ℤ) := if n = 0 then 0 else U n
  let I := ∫ y, ‖iteratedDeriv m f y‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hV (n : ℤ) : ‖V n‖ ≤ (P*I)*K n := by
    by_cases hh : n = 0
    · simp only [V,hh,if_pos rfl,norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hI) (by unfold K; positivity)
    · simp only [V,U,if_neg hh,norm_mul,fourier_apply,Circle.norm_coe,mul_one]
      exact fourier_iteratedDeriv_bound hf hs m (x := (n : ℝ)) (by exact_mod_cast hh)
  have hVS : Summable V := (hK.mul_left (P*I)).of_norm_bounded hV
  have hVn : Summable (fun n => ‖V n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hV (hK.mul_left (P*I))
  have hU : Summable U := by
    have he : U = fun n => Pi.single (M := fun _ : ℤ => ℂ) 0 (U 0) n+V n := by
      funext n
      by_cases hn : n = 0
      · subst n; simp [V]
      · simp [V,Pi.single_eq_of_ne hn,hn]
    rw [he]
    have hsingle : Summable (Pi.single (M := fun _ : ℤ => ℂ) 0 (U 0)) := by
      apply summable_of_ne_finset_zero (s := ({0} : Finset ℤ))
      intro n hn
      exact Pi.single_eq_of_ne (by simpa using hn) _
    exact hsingle.add hVS
  have hFourier : (∑' n : ℤ, f (a+n)) = ∑' n, U n := G.tsum_eq_tsum_fourier a
  have h0 : U 0 = ∫ y, f y := by simp [U,Real.fourier_real_eq_integral_exp_smul]
  rw [hFourier,hU.tsum_eq_add_tsum_ite 0,h0,add_sub_cancel_left]
  calc
    _ ≤ ∑' n, ‖V n‖ := norm_tsum_le_tsum_norm hVn
    _ ≤ ∑' n, (P*I)*K n := hVn.tsum_le_tsum hV (hK.mul_left _)
    _ = _ := by rw [tsum_mul_left]; unfold I; ring

theorem meshHighOrderOne_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ C ≥ 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (a : ℝ) {h : ℝ}, 0 < h →
        ‖(h : ℂ)*(∑' n : ℤ, f (a+h*n))-(∫ y, f y)‖ ≤
          C*h^m*∫ y, ‖iteratedDeriv m f y‖ := by
  obtain ⟨C,hC,hUnit⟩ := meshHighOrderUnit hm
  refine ⟨C,hC,?_⟩
  intro f hf hs a h hh
  let F (x : ℝ) := (h : ℂ)*f (h*x)
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))
  have hFs : HasCompactSupport F := by
    have hcomp := hs.comp_homeomorph (Homeomorph.mulLeft₀ h hh.ne')
    exact hcomp.mul_left (f := fun _ => (h : ℂ))
  have hIntegral : (∫ x, F x) = ∫ x, f x := by
    unfold F
    rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hh)]
    simp [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,hh.ne']
  have hDerivative : (∫ x, ‖iteratedDeriv m F x‖) = h^m*∫ x, ‖iteratedDeriv m f x‖ := by
    have hEq (x : ℝ) : iteratedDeriv m F x = h • (h^m • iteratedDeriv m f (h*x)) := by
      have hm' : ContDiff ℝ m f := hf.of_le (by exact_mod_cast le_top)
      have hscale := iteratedDeriv_comp_const_smul hm' h
      change iteratedDeriv m (h • (fun y => f (h*y))) x = _
      rw [iteratedDeriv_const_smul_field,congrFun hscale x]
    simp_rw [hEq,norm_smul,Real.norm_of_nonneg hh.le,Real.norm_of_nonneg (pow_nonneg hh.le _)]
    simp_rw [← mul_assoc]
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => ‖iteratedDeriv m f x‖) h,
      abs_of_pos (inv_pos.mpr hh),smul_eq_mul]
    field_simp
  have hSample (n : ℤ) : F (a/h+n) = (h : ℂ)*f (a+h*n) := by
    unfold F
    rw [mul_add,mul_comm h (a/h),div_mul_cancel₀ _ hh.ne']
  have h := hUnit hF hFs (a/h)
  simp_rw [hSample,tsum_mul_left,hIntegral,hDerivative] at h
  simpa only [mul_assoc] using h

end NilpotentActions
end

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NilpotentActions

theorem meshHighOrderOne {m : ℕ} (hm : 1 ≤ m) :
    ∃ C ≥ 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (a : ℝ) {h : ℝ}, 0 < h →
        ‖(h : ℂ)*(∑' n : ℤ, f (a+h*n))-(∫ y, f y)‖ ≤
          C*h^m*∫ y, ‖iteratedDeriv m f y‖ := by
  by_cases hOne : m = 1
  · subst m
    refine ⟨1,zero_le_one,?_⟩
    intro f hf hs a h hh
    simpa only [one_mul,pow_one,iteratedDeriv_one] using
      meshFirstOrder (hf.of_le (by exact_mod_cast le_top)) hs a hh
  · exact meshHighOrderOne_of_two_le (by omega)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

theorem productIntegral_oneCoordinate {n : ℕ} (μ ν : Fin (n+1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (i : Fin (n+1)) (hTail : ∀ j : Fin n, ν (i.succAbove j) = μ (i.succAbove j))
    (F : (Fin (n+1) → ℝ) → ℂ) (hF : Measurable F) {B C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hB : ∀ x, ‖F x‖ ≤ B) (hM : ∀ j, (μ j).real Set.univ ≤ C)
    (hLocal : ∀ y : Fin n → ℝ,
      ‖(∫ x, F (i.insertNth x y) ∂μ i)-(∫ x, F (i.insertNth x y) ∂ν i)‖ ≤ E) :
    ‖(∫ x, F x ∂Measure.pi μ)-(∫ x, F x ∂Measure.pi ν)‖ ≤ E*C^n := by
  let τ := Measure.pi (fun j : Fin n => μ (i.succAbove j))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have he (x : ℝ) (y : Fin n → ℝ) : e (x,y) = i.insertNth x y := rfl
  have hμ : MeasurePreserving e ((μ i).prod τ) (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ i).symm _
  have hν : MeasurePreserving e ((ν i).prod τ) (Measure.pi ν) := by
    have h := (measurePreserving_piFinSuccAbove ν i).symm _
    rw [show (fun j : Fin n => ν (i.succAbove j)) = (fun j : Fin n => μ (i.succAbove j)) from funext hTail] at h
    exact h
  have hInt (m : Measure ℝ) [IsFiniteMeasure m] :
      Integrable (fun p : ℝ × (Fin n → ℝ) => F (e p)) (m.prod τ) :=
    Integrable.of_bound (hF.comp e.measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => hB (e p))
  have hMt (m : Measure ℝ) [IsFiniteMeasure m] :
      (∫ p : ℝ × (Fin n → ℝ), F (e p) ∂m.prod τ) =
        ∫ y, ∫ x, F (i.insertNth x y) ∂m ∂τ := by
    rw [integral_prod_symm _ (hInt m)]
    simp only [he]
  rw [← hμ.integral_comp' F,← hν.integral_comp' F,hMt,hMt]
  have hInt' (m : Measure ℝ) [IsFiniteMeasure m] :
      Integrable (fun y => ∫ x, F (i.insertNth x y) ∂m) τ := by
    simpa only [he] using (hInt m).integral_prod_right
  rw [← integral_sub (hInt' (μ i)) (hInt' (ν i))]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hLocal)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hE
  have hReal : τ.real Set.univ = ∏ j : Fin n, (μ (i.succAbove j)).real Set.univ := by
    unfold τ
    rw [Measure.real,Measure.pi_univ,ENNReal.toReal_prod]
    rfl
  have hProd : (∏ _ : Fin n, C) = C^n := by simp
  rw [hReal,← hProd]
  exact prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => hM (i.succAbove j))

theorem productIntegral_hybrid {n : ℕ} (μ ν : Fin (n+1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (F : (Fin (n+1) → ℝ) → ℂ) (hF : Measurable F) {B C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hB : ∀ x, ‖F x‖ ≤ B) (hμ : ∀ i, (μ i).real Set.univ ≤ C)
    (hν : ∀ i, (ν i).real Set.univ ≤ C)
    (hLocal : ∀ (i : Fin (n+1)) (y : Fin n → ℝ),
      ‖(∫ x, F (i.insertNth x y) ∂μ i)-(∫ x, F (i.insertNth x y) ∂ν i)‖ ≤ E) :
    ‖(∫ x, F x ∂Measure.pi μ)-(∫ x, F x ∂Measure.pi ν)‖ ≤ (n+1)*E*C^n := by
  let m (k : ℕ) (i : Fin (n+1)) := if i.val < k then μ i else ν i
  haveI (k : ℕ) (i : Fin (n+1)) : IsFiniteMeasure (m k i) := by
    dsimp only [m]
    split <;> infer_instance
  let I (k : ℕ) := ∫ x, F x ∂Measure.pi (m k)
  let δ := E*C^n
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hstep (k : ℕ) (hk : k < n+1) : ‖I (k+1)-I k‖ ≤ δ := by
    let i : Fin (n+1) := ⟨k,hk⟩
    refine productIntegral_oneCoordinate (m (k+1)) (m k) i ?_ F hF hC hE hB ?_ ?_
    · intro j
      have hne : (i.succAbove j).val ≠ k := fun h => Fin.succAbove_ne i j (Fin.ext h)
      have he : ((i.succAbove j).val < k) = ((i.succAbove j).val < k+1) :=
        propext ⟨fun h => by omega,fun h => by omega⟩
      simp only [m,← he]
    · intro j
      dsimp only [m]
      split
      · exact hμ j
      · exact hν j
    · intro y
      have hm₁ : m (k+1) i = μ i := if_pos (Nat.lt_succ_self k)
      have hm₀ : m k i = ν i := if_neg (Nat.lt_irrefl k)
      rw [hm₁,hm₀]
      exact hLocal i y
  have hs (k : ℕ) (hk : k ≤ n+1) : ‖I k-I 0‖ ≤ (k : ℝ)*δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : I (k+1)-I 0 = (I (k+1)-I k)+(I k-I 0) := by ring
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add (hstep k (by omega)) (ih (by omega))).trans_eq
        (by push_cast; ring))
  have hμ' : m (n+1) = μ := funext fun i => if_pos i.isLt
  have hν' : m 0 = ν := funext fun i => if_neg (Nat.not_lt_zero _)
  rw [show (∫ x, F x ∂Measure.pi μ) = I (n+1) by unfold I; rw [hμ'],
    show (∫ x, F x ∂Measure.pi ν) = I 0 by unfold I; rw [hν']]
  exact (hs (n+1) le_rfl).trans_eq (by unfold δ; push_cast; ring)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

def atomicMeshMeasure (h a : ℝ) (S : Finset ℤ) : Measure ℝ :=
  ∑ j ∈ S, ENNReal.ofReal h • Measure.dirac (a+h*j)

instance atomicMeshMeasure_finite (h a : ℝ) (S : Finset ℤ) : IsFiniteMeasure (atomicMeshMeasure h a S) := by
  constructor
  rw [atomicMeshMeasure,Measure.finsetSum_apply _ _ Set.univ]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  simp [Measure.smul_apply,Measure.dirac_apply]

theorem atomicMeshMeasure_integral {f : ℝ → ℂ} (hf : Measurable f)
    {h : ℝ} (hh : 0 ≤ h) (a : ℝ) (S : Finset ℤ) :
    (∫ x, f x ∂atomicMeshMeasure h a S) = (h : ℂ)*∑ j ∈ S, f (a+h*j) := by
  rw [atomicMeshMeasure,integral_finsetSum_measure
    (fun j _ => (integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal hh,integral_dirac,
    Complex.real_smul,mul_sum]

theorem atomicMeshMeasure_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (h a : ι → ℝ)
    (S : ι → Finset ℤ) :
    Measure.pi (fun i => atomicMeshMeasure (h i) (a i) (S i)) =
      ∑ j ∈ Fintype.piFinset S, (∏ i, ENNReal.ofReal (h i)) • Measure.dirac (meshNode h a j) := by
  classical
  apply Measure.pi_eq
  intro U hU
  have hP : MeasurableSet (Set.pi Set.univ U) := MeasurableSet.univ_pi hU
  simp only [atomicMeshMeasure,Measure.finsetSum_apply _ _ (Set.pi Set.univ U),Measure.smul_apply,
    Measure.dirac_apply' _ hP,smul_eq_mul]
  simp_rw [Measure.finsetSum_apply _ _ (U _),Measure.smul_apply,Measure.dirac_apply' _ (hU _),
    smul_eq_mul]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro j _
  simp only [prod_mul_distrib,Set.indicator_apply,Pi.one_apply,meshNode,Set.mem_pi,Set.mem_univ,true_implies]
  by_cases hj : ∀ i, a i+h i*(j i : ℝ) ∈ U i
  · simp [hj]
  · push Not at hj
    obtain ⟨i,hi⟩ := hj
    rw [show (∏ z : ι, if a z+h z*(j z : ℝ) ∈ U z then (1 : ℝ≥0∞) else 0) = 0 from
      prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
    rw [if_neg (fun hj => hi (hj i)),mul_zero]

theorem atomicMeshMeasure_integral_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℂ} (hF : Measurable F) (h a : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (S : ι → Finset ℤ) :
    (∫ x, F x ∂Measure.pi (fun i => atomicMeshMeasure (h i) (a i) (S i))) =
      (∏ i, (h i : ℂ))*∑ j ∈ Fintype.piFinset S, F (meshNode h a j) := by
  rw [atomicMeshMeasure_pi,integral_finsetSum_measure
    (fun j _ => (integrable_dirac (f := F) (by simp)).smul_measure
      (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)))]
  simp only [integral_smul_measure,integral_dirac,
    ENNReal.toReal_prod,ENNReal.toReal_ofReal (hh _),Complex.real_smul,Complex.ofReal_prod,mul_sum]

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal ContDiff
namespace NilpotentActions

def axisMeshIndices (h a B : ℝ) : Finset ℤ := Icc ⌈(-(B+1)-a)/h⌉ ⌊(B-a)/h⌋

theorem mem_axisMeshIndices {h a B : ℝ} (hh : 0 < h) {m : ℤ} :
    m ∈ axisMeshIndices h a B ↔ -(B+1) ≤ a+h*m ∧ a+h*m ≤ B := by
  rw [axisMeshIndices,mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hh,le_div_iff₀ hh]
  constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith

theorem axisMeshMeasure_mass {h a B : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hB : 0 ≤ B) :
    (atomicMeshMeasure h a (axisMeshIndices h a B)).real Set.univ ≤ 2*(B+1) := by
  rw [atomicMeshMeasure,Measure.real,Measure.finsetSum_apply _ _ Set.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem,Set.mem_univ,smul_eq_mul,mul_one,
    sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hh.le]
  let l : ℤ := ⌈(-(B+1)-a)/h⌉
  let u : ℤ := ⌊(B-a)/h⌋
  have hL : (-(B+1)-a)/h ≤ l := Int.le_ceil _
  have hU : (u : ℝ) ≤ (B-a)/h := Int.floor_le _
  rw [axisMeshIndices,Int.card_Icc]
  change ((u+1-l).toNat : ℝ)*h ≤ _
  by_cases hn : 0 ≤ u+1-l
  · have hc : ((u+1-l).toNat : ℝ) = (u : ℝ)+1-(l : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    rw [hc]
    have h₀ := (div_le_iff₀ hh).mp hL
    have h₁ := (le_div_iff₀ hh).mp hU
    nlinarith
  · rw [Int.toNat_of_nonpos (le_of_not_ge hn),Nat.cast_zero,zero_mul]
    positivity

theorem tsupport_iteratedDeriv_subset {f : ℝ → ℂ} (m : ℕ) :
    tsupport (iteratedDeriv m f) ⊆ tsupport f := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

theorem meshMeasure_one_error {m : ℕ} (hm : 1 ≤ m) :
    ∃ C ≥ 0, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {B D : ℝ}, 0 ≤ B → 0 ≤ D →
      (∀ x, B < |x| → f x = 0) → (∀ x, ‖iteratedDeriv m f x‖ ≤ D) →
      ∀ a : ℝ, ∀ {h : ℝ}, 0 < h →
      ‖(∫ x, f x ∂atomicMeshMeasure h a (axisMeshIndices h a B))-
        (∫ x in Set.Icc (-B-1) (B+1), f x)‖ ≤ C*h^m*(2*(B+1))*D := by
  obtain ⟨C,hC,hOne⟩ := meshHighOrderOne hm
  refine ⟨C,hC,?_⟩
  intro f hf B D hB hD hs hDer a h hh
  let U := Set.Icc (-B-1) (B+1)
  have hSup : Function.support f ⊆ U := by
    intro x hx
    change -B-1 ≤ x ∧ x ≤ B+1
    have h := abs_le.mp (le_of_not_gt (fun h => hx (hs x h)))
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hSupp := closure_minimal hSup isClosed_Icc
  have hCpt : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hSupp
  have hInt : (∫ x in U, f x) = ∫ x, f x := by
    rw [show (∫ x, f x) = ∫ x in (Set.univ : Set ℝ), f x from setIntegral_univ.symm]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ U)
      (fun x hx => not_not.mp fun hn => hx.2 (hSup hn))).symm
  have hSum : (∑' j : ℤ, f (a+h*j)) = ∑ j ∈ axisMeshIndices h a B, f (a+h*j) := by
    apply tsum_eq_sum
    intro j hj
    apply hs
    by_contra! hu
    apply hj
    obtain ⟨h₀,h₁⟩ := abs_le.mp hu
    exact (mem_axisMeshIndices hh).mpr ⟨by linarith,h₁⟩
  rw [atomicMeshMeasure_integral hf.continuous.measurable hh.le,hInt,← hSum]
  refine (hOne hf hCpt a hh).trans ?_
  have hDint : (∫ x, ‖iteratedDeriv m f x‖) ≤ 2*(B+1)*D := by
    have hUD : Function.support (fun x => ‖iteratedDeriv m f x‖) ⊆ U := by
      intro x hx
      apply hSupp
      exact tsupport_iteratedDeriv_subset m (subset_tsupport _ (fun hz => hx (by simp [hz])))
    have hRestr : (∫ x, ‖iteratedDeriv m f x‖) = ∫ x in U, ‖iteratedDeriv m f x‖ := by
      rw [show (∫ x, ‖iteratedDeriv m f x‖) =
          ∫ x in (Set.univ : Set ℝ), ‖iteratedDeriv m f x‖ from setIntegral_univ.symm]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ U)
        (fun x hx => not_not.mp fun hn => hx.2 (hUD hn))
    rw [hRestr]
    have hVol : volume U = ENNReal.ofReal (2*(B+1)) := by
      unfold U
      rw [Real.volume_Icc,show B+1-(-B-1) = 2*(B+1) by ring]
    have hBound := norm_setIntegral_le_of_norm_le_const (hVol.trans_lt ENNReal.ofReal_lt_top)
      (f := fun x => ‖iteratedDeriv m f x‖) (fun x _ => by simpa using hDer x)
    have hnonneg : 0 ≤ ∫ x in U, ‖iteratedDeriv m f x‖ := integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_of_nonneg hnonneg,Measure.real,hVol,ENNReal.toReal_ofReal (by positivity),mul_comm] at hBound
    exact hBound
  exact (mul_le_mul_of_nonneg_left hDint (by positivity : 0 ≤ C*h^m)).trans_eq (by ring)

theorem meshHighOrderProduct {m : ℕ} (hm : 1 ≤ m) :
    ∃ C ≥ 0, ∀ {n : ℕ} {F : (Fin (n+1) → ℝ) → ℂ}, ContDiff ℝ ∞ F →
      ∀ {B D : ℝ}, 0 ≤ B → 0 ≤ D →
      (∀ x, (∃ i, B < |x i|) → F x = 0) →
      (∀ (i : Fin (n+1)) (y : Fin n → ℝ) (x : ℝ),
        ‖iteratedDeriv m (fun x => F (i.insertNth x y)) x‖ ≤ D) →
      ∀ a : Fin (n+1) → ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ‖(h : ℂ)^(n+1)*(∑ j ∈ meshIndices (fun _ => h) a B,
        F (meshNode (fun _ => h) a j))-(∫ x, F x)‖ ≤
        C*(n+1)*(2*(B+1))^(n+1)*h^m*D := by
  obtain ⟨C,hC,hOne⟩ := meshMeasure_one_error hm
  refine ⟨C,hC,?_⟩
  intro n F hF B D hB hD hs hDer a h hh hh₁
  let J := Set.Icc (-B-1) (B+1)
  let A := Set.pi (Set.univ : Set (Fin (n+1))) fun _ => J
  let V := 2*(B+1)
  let μ (i : Fin (n+1)) := atomicMeshMeasure h (a i) (axisMeshIndices h (a i) B)
  let ν (_ : Fin (n+1)) : Measure ℝ := volume.restrict J
  have hV : 0 < V := by unfold V; positivity
  have hνVol : volume J = ENNReal.ofReal V := by
    unfold J V
    rw [Real.volume_Icc,show B+1-(-B-1) = 2*(B+1) by ring]
  haveI : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,hνVol]; exact ENNReal.ofReal_lt_top⟩
  have hν (i : Fin (n+1)) : (ν i).real Set.univ ≤ V := by
    change (volume.restrict J).real Set.univ ≤ V
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,hνVol,
      ENNReal.toReal_ofReal hV.le]
  have hSlice (i : Fin (n+1)) (y : Fin n → ℝ) : ContDiff ℝ ∞ (fun t => F (i.insertNth t y)) := by
    apply hF.comp
    apply contDiff_pi.mpr
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp only [Fin.insertNth_apply_same]
      exact contDiff_id
    · simpa only [Fin.insertNth_apply_succAbove] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => y k))
  have hSupp : Function.support F ⊆ A := by
    intro x hx i _
    have hsmall : |x i| ≤ B := le_of_not_gt fun hi => hx (hs x ⟨i,hi⟩)
    exact ⟨by linarith [(abs_le.mp hsmall).1],by linarith [(abs_le.mp hsmall).2]⟩
  have hCompact : HasCompactSupport F :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset isClosed_closure
      (closure_minimal hSupp (isClosed_set_pi fun _ _ => isClosed_Icc))
  obtain ⟨U,hU⟩ := hCompact.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hBound (x : Fin (n+1) → ℝ) : ‖F x‖ ≤ max 0 U := by
    by_cases hx : x ∈ tsupport F
    · exact (hU x hx).trans (le_max_right _ _)
    · have hz : F x = 0 := not_not.mp (fun hne => hx (subset_tsupport _ hne))
      rw [hz,norm_zero]
      exact le_max_left _ _
  have hLocal (i : Fin (n+1)) (y : Fin n → ℝ) :
      ‖(∫ x, F (i.insertNth x y) ∂μ i)-(∫ x, F (i.insertNth x y) ∂ν i)‖ ≤ C*h^m*V*D :=
    hOne (hSlice i y) hB hD (fun x hx => hs _ ⟨i,by simpa using hx⟩) (hDer i y) (a i) hh
  have hProd := productIntegral_hybrid μ ν F hF.continuous.measurable hV.le
    (by positivity : 0 ≤ C*h^m*V*D) hBound (fun _ => axisMeshMeasure_mass hh hh₁ hB) hν hLocal
  have hPi : Measure.pi ν = volume.restrict A :=
    (Measure.restrict_pi_pi (fun _ : Fin (n+1) => volume) (fun _ => J)).symm
  have hLeb : (∫ x, F x ∂Measure.pi ν) = ∫ x, F x := by
    rw [hPi,show (∫ x, F x) = ∫ x in (Set.univ : Set (Fin (n+1) → ℝ)), F x from setIntegral_univ.symm]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ A)
      (fun x hx => not_not.mp fun hn => hx.2 (hSupp hn))).symm
  have hAtom : (∫ x, F x ∂Measure.pi μ) =
      (h : ℂ)^(n+1)*∑ j ∈ meshIndices (fun _ => h) a B, F (meshNode (fun _ => h) a j) := by
    unfold μ
    rw [atomicMeshMeasure_integral_pi hF.continuous.measurable _ _ (fun _ => hh.le)]
    simp [meshIndices,axisMeshIndices]
    left
    apply sum_congr
    · ext z
      simp [Fintype.mem_piFinset]
    · intro z _
      rfl
  rw [hAtom,hLeb] at hProd
  exact hProd.trans_eq (by unfold V; push_cast; rw [pow_succ]; ring)

end NilpotentActions
end

noncomputable section
open Finset ContinuousMultilinearMap
open scoped ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem wordMesh_derivatives_uniform {n : ℕ} (m : ℕ) (letters : List (SignedLetter n))
    (B : ℝ) {W : ℝ} (hW : 1 ≤ W) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound m w W →
      (∀ x, (∃ i, B < |x i|) → w x = 0) →
      ∀ {R : ℝ}, 1 ≤ R → ∀ ξ : M.Index → ℝ, ‖ξ‖ ≤ R →
        WordDerivativeBound m (fun x => w x*M.realWordPhase letters ξ x) (C*R^m) := by
  classical
  letI := M.finiteIndex
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKc : IsClosed K := isClosed_set_pi fun _ _ => isClosed_Icc
  let f (i : M.Index) (x : Fin n → ℝ) := (M.wordPoint letters x).coord i
  have hf (i) : ContDiff ℝ ∞ (f i) := M.contDiff_wordCoordinate letters i
  have hTop (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top j).le
  have hc (i : M.Index) (k : ℕ) : ∃ C, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
    exact hK.exists_bound_of_continuousOn ((hf i).continuous_iteratedFDeriv (hTop k)).continuousOn
  choose A hA using hc
  let H (i : M.Index) := ∑ k ∈ range (m+1), |A i k|
  let G := 1+∑ i, H i
  have hH₀ (i) : 0 ≤ H i := sum_nonneg fun _ _ => abs_nonneg _
  have hG : 1 ≤ G := le_add_of_nonneg_right (sum_nonneg fun i _ => hH₀ i)
  have hH (i) (k) (hk : k ≤ m) (x) (hx : x ∈ K) : ‖iteratedFDeriv ℝ k (f i) x‖ ≤ H i :=
    (hA i k x hx).trans ((le_abs_self _).trans
      (single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hk))))
  let P := (max 1 ‖iteratedFDeriv ℝ 1 phase (0 : ℝ)‖)^m
  have hP : 1 ≤ P := one_le_pow₀ (le_max_left _ _)
  have hPhase (k : ℕ) (hk : k ≤ m) (a : ℝ) : ‖iteratedFDeriv ℝ k phase a‖ ≤ P := by
    unfold P
    rw [norm_iteratedFDeriv_phase,show ‖iteratedFDeriv ℝ 1 phase (0 : ℝ)‖ = _ by
      simpa only [pow_one] using norm_iteratedFDeriv_phase 1 0]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  let C := W*(m.factorial : ℝ)*P*G^m*(2 : ℝ)^m
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro w hWB hs R hR ξ hξ
  have hw := hWB.1
  let p (x : Fin n → ℝ) := ∑ i, ξ i*f i x
  let F (x : Fin n → ℝ) := w x*phase (p x)
  have hp : ContDiff ℝ ∞ p := ContDiff.sum fun i _ => contDiff_const.mul (hf i)
  have hF : ContDiff ℝ ∞ F := hw.mul (contDiff_phase.comp hp)
  have hSK : tsupport F ⊆ K := by
    apply closure_minimal _ hKc
    intro x hx
    by_contra he
    have hxB : ∃ i, B < |x i| := by
      by_contra! hh
      exact he fun i _ => abs_le.mp (hh i)
    exact hx (by simp [F,hs x hxB])
  refine ⟨hF,fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k F x‖ ≤ C*R^m
  by_cases hx : x ∈ K
  · have hpd (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j p x‖ ≤ R*G := by
      unfold p
      rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
        ((contDiff_const.mul (hf i)).of_le (hTop j)).contDiffAt)]
      refine (norm_sum_le _ _).trans ?_
      have hh (i) : ‖iteratedFDeriv ℝ j (fun y => ξ i*f i y) x‖ ≤ R*H i := by
        change ‖iteratedFDeriv ℝ j (fun y => ξ i • f i y) x‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply' ((hf i).of_le (hTop j)).contDiffAt,norm_smul]
        exact mul_le_mul ((norm_le_pi_norm ξ i).trans hξ) (hH i j hj x hx)
          (norm_nonneg _) (zero_le_one.trans hR)
      refine (sum_le_sum fun i _ => hh i).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hR)
    have hRG : 1 ≤ R*G := one_le_mul_of_one_le_of_one_le hR hG
    have hphase (j : ℕ) (hj : j ≤ m) :
        ‖iteratedFDeriv ℝ j (phase ∘ p) x‖ ≤ (m.factorial : ℝ)*P*(R*G)^m := by
      refine (norm_iteratedFDeriv_comp_le contDiff_phase hp (hTop j) x
        (fun k hk => hPhase k (hk.trans hj) (p x))
        (fun k hk₁ hk => (hpd k (hk.trans hj)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hRG hk₁))).trans ?_
      gcongr
    have hSlot (j : ℕ) (hj : j ∈ range (k+1)) :
        (k.choose j : ℝ)*‖iteratedFDeriv ℝ j w x‖*‖iteratedFDeriv ℝ (k-j) (phase ∘ p) x‖ ≤
          (k.choose j : ℝ)*(W*((m.factorial : ℝ)*P*(R*G)^m)) := by
      rw [mul_assoc]
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hWB.2 j (hjk.trans hk) x)
        (hphase (k-j) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _)
        (zero_le_one.trans hW)) (Nat.cast_nonneg _)
    refine (norm_iteratedFDeriv_mul_le hw (contDiff_phase.comp hp) x (hTop k)).trans ?_
    refine (sum_le_sum hSlot).trans ?_
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (2 : ℝ)^m*(W*((m.factorial : ℝ)*P*(R*G)^m)) := by gcongr <;> norm_num
      _ = _ := by unfold C; rw [mul_pow]; ring
  · have hxSupp : x ∉ tsupport (iteratedFDeriv ℝ k F) :=
      fun h => hx (hSK (tsupport_iteratedFDeriv_subset k h))
    have hz : iteratedFDeriv ℝ k F x = 0 := not_not.mp fun hn => hxSupp (subset_tsupport _ hn)
    rw [hz,norm_zero]
    positivity

theorem wordMesh_derivatives {n : ℕ} (m : ℕ) (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : ContDiff ℝ ∞ w) {B : ℝ}
    (hs : ∀ x, (∃ i, B < |x i|) → w x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {R : ℝ}, 1 ≤ R → ∀ ξ : M.Index → ℝ, ‖ξ‖ ≤ R →
      WordDerivativeBound m (fun x => w x*M.realWordPhase letters ξ x) (C*R^m) := by
  obtain ⟨W,hW,hWB⟩ := exists_wordDerivativeBound m hw hs
  obtain ⟨C,hC,h⟩ := M.wordMesh_derivatives_uniform m letters B hW
  exact ⟨C,hC,h hWB hs⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset ContinuousMultilinearMap
open scoped ContDiff
namespace NilpotentActions

def axisSliceLinear {n : ℕ} (i : Fin (n+1)) : ℝ →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (fun j => if j = i then ContinuousLinearMap.id ℝ ℝ else 0)

private theorem axisSliceLinear_apply {n : ℕ} (i : Fin (n+1)) (x : ℝ) :
    axisSliceLinear i x = i.insertNth x 0 := by
  funext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp [axisSliceLinear]
  · simp [axisSliceLinear]

theorem norm_derivative_axisSlice_le {n m : ℕ} {F : (Fin (n+1) → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (i : Fin (n+1)) (y : Fin n → ℝ) (x : ℝ) :
    ‖iteratedDeriv m (fun t => F (i.insertNth t y)) x‖ ≤
      ‖iteratedFDeriv ℝ m F (i.insertNth x y)‖ := by
  let L := axisSliceLinear i
  let v : Fin (n+1) → ℝ := @Fin.insertNth n (fun _ => ℝ) i 0 y
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro t
    change ‖axisSliceLinear i t‖ ≤ _
    rw [one_mul,axisSliceLinear_apply]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j <;> simp
  have hEq (t : ℝ) : L t+v = i.insertNth t y := by
    funext j
    change (axisSliceLinear i t+v) j = _
    rw [axisSliceLinear_apply]
    refine i.succAboveCases ?_ (fun k => ?_) j <;> simp [v]
  let g (z : Fin (n+1) → ℝ) := F (z+v)
  have hg : ContDiff ℝ ∞ g := hF.comp (contDiff_id.add contDiff_const)
  have hTop : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top m).le
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (fun t => F (i.insertNth t y)) = g ∘ L from funext fun t => congrArg F (hEq t).symm,
    L.iteratedFDeriv_comp_right hg x hTop]
  simp only [g,iteratedFDeriv_comp_add_right,hEq]
  apply (norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL))

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem majorBoxError_uniform {n m : ℕ} (hm : 1 ≤ m) (letters : List (SignedLetter (n+1)))
    {B W : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {w : (Fin (n+1) → ℝ) → ℂ}, WordDerivativeBound m w W →
      (∀ x, (∃ i, B < |x i|) → w x = 0) →
      ∀ {q : ℕ}, 0 < q → ∀ {t R : ℝ}, (q : ℝ) ≤ t → 1 ≤ R →
        ∀ (a : M.Index → ℤ) (ξ : M.Index → ℝ), ‖ξ‖ ≤ R →
        ‖M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i)-
            M.completeWordSum letters q a*M.realWordIntegral letters w ξ‖ ≤ C*(R*q/t)^m := by
  letI := M.finiteIndex
  obtain ⟨C₁,hC₁,hProduct⟩ := meshHighOrderProduct hm
  obtain ⟨C₂,hC₂,hDerivative⟩ := M.wordMesh_derivatives_uniform m letters B hW
  let C := C₁*(n+1)*(2*(B+1))^(n+1)*C₂
  refine ⟨C,by unfold C; positivity,?_⟩
  intro w hw hs q hq t R ht hR a ξ hξ
  let F (x : Fin (n+1) → ℝ) := w x*M.realWordPhase letters ξ x
  have hF := hDerivative hw hs hR ξ hξ
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht₀ : 0 < t := hq₀.trans_le ht
  have hSupport (x : Fin (n+1) → ℝ) (hx : ∃ i, B < |x i|) : F x = 0 := by unfold F; rw [hs x hx,zero_mul]
  apply M.wordMeshError_of_residueError hq letters a ξ w ht hs
  intro z
  have h := hProduct hF.1 hB (show 0 ≤ C₂*R^m by positivity) hSupport
    (fun i y x => (norm_derivative_axisSlice_le hF.1 i y x).trans (hF.2 m le_rfl _))
    (residueOffset t z) (div_pos hq₀ ht₀) ((div_le_one ht₀).mpr ht)
  simp only [Complex.ofReal_div,Complex.ofReal_natCast] at h
  change _ ≤ _ at h
  refine h.trans_eq ?_
  unfold C
  rw [mul_div_assoc,mul_pow]
  ring

theorem majorBoxError {n m : ℕ} (hm : 1 ≤ m) (letters : List (SignedLetter (n+1)))
    {w : (Fin (n+1) → ℝ) → ℂ} (hw : ContDiff ℝ ∞ w) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, (∃ i, B < |x i|) → w x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ {t R : ℝ}, (q : ℝ) ≤ t → 1 ≤ R →
      ∀ (a : M.Index → ℤ) (ξ : M.Index → ℝ), ‖ξ‖ ≤ R →
      ‖M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i)-
          M.completeWordSum letters q a*M.realWordIntegral letters w ξ‖ ≤ C*(R*q/t)^m := by
  obtain ⟨W,hW,hWeight⟩ := exists_wordDerivativeBound m hw hs
  obtain ⟨C,hC,h⟩ := M.majorBoxError_uniform hm letters hB hW
  exact ⟨C,hC,h hWeight hs⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset AddChar MeasureTheory
open scoped Classical
namespace NilpotentActions

/-- Raising each coordinate of a residue frequency to the unit circle preserves its order. -/
theorem addOrderOf_circleCoordinates {ι : Type*} {q : ℕ} [NeZero q] (a : ι → ZMod q) :
    addOrderOf (fun i => ZMod.toAddCircle (a i)) = addOrderOf a := by
  let f : (ι → ZMod q) →+ (ι → UnitAddCircle) :=
    AddMonoidHom.pi fun i => (ZMod.toAddCircle (N := q)).comp (Pi.evalAddMonoidHom _ i)
  exact addOrderOf_injective f (fun x y h => funext fun i =>
    ZMod.toAddCircle_injective q (congrFun h i)) a

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def residueFrequency {q : ℕ} (a : M.Index → ZMod q) : M.Index → ℤ :=
  fun i => (a i).val

theorem rationalWordFrequency_residue {q : ℕ} [NeZero q] (a : M.Index → ZMod q) :
    (fun i => (M.rationalWordFrequency q (M.residueFrequency a) i : UnitAddCircle)) =
      fun i => ZMod.toAddCircle (a i) := by
  funext i
  rw [ZMod.toAddCircle_apply]
  simp [rationalWordFrequency,residueFrequency]

theorem torusWordPhase_add (α β : M.Index → UnitAddCircle) (g : M.Point ℤ) :
    M.torusWordPhase (α+β) g = M.torusWordPhase α g*M.torusWordPhase β g := by
  letI := M.finiteIndex
  simp only [torusWordPhase,Pi.add_apply,zsmul_add,Finset.sum_add_distrib,circleCharacter_add]

private theorem torusWordPhase_residue_sub {q : ℕ} [NeZero q]
    (a : M.Index → ZMod q) (u v : M.Point ℤ) :
    M.torusWordPhase (fun i => ZMod.toAddCircle (a i)) u *
      M.torusWordPhase (fun i => -ZMod.toAddCircle (a i)) v =
      (letI := M.finiteIndex
       finiteCoordinateCharacter a (fun i => (u.coord i : ZMod q)-(v.coord i : ZMod q))) := by
  letI := M.finiteIndex
  simp only [torusWordPhase,finiteCoordinateCharacter,← circleCharacter_add,
    ← Finset.sum_add_distrib]
  rw [circleCharacter_sum]
  apply prod_congr rfl
  intro i _
  change circleCharacter (u.coord i • ZMod.toAddCircle (a i) +
    v.coord i • -ZMod.toAddCircle (a i)) = circleCharacter (ZMod.toAddCircle (a i * _))
  congr 1
  rw [zsmul_neg,← sub_eq_add_neg,← map_zsmul,← map_zsmul,← map_sub]
  congr 1
  simp only [zsmul_eq_mul]
  ring

theorem completeWordCharacter_eq {n q : ℕ} [NeZero q] (letters : List (SignedLetter n))
    (a : M.Index → ZMod q) (g : M.Point ℤ) :
    letI := M.finiteIndex
    completeWordCharacter (fun z : Fin n → ZMod q => (M.wordPoint letters z).coord)
        a (fun i => (g.coord i : ZMod q)) =
      M.completeWordSum letters q (M.residueFrequency a) *
        M.torusWordPhase (fun i => -ZMod.toAddCircle (a i)) g := by
  letI := M.finiteIndex
  letI : DecidableEq (Fin n) := Classical.decEq _
  let e : (Fin n → Fin q) ≃ (Fin n → ZMod q) := Equiv.piCongrRight fun _ => (ZMod.finEquiv q).toEquiv
  have he (z : Fin n → Fin q) (i : Fin n) : e z i = ((z i).val : ZMod q) := by
    change ZMod.finEquiv q (z i) = ((z i).val : ZMod q)
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact (Fin.natCast_eq_mk (z i).isLt).symm
  unfold completeWordCharacter completeWordSum
  rw [Fintype.card_fin,mul_assoc,sum_mul]
  let H (z : Fin n → ZMod q) := finiteCoordinateCharacter a
    ((M.wordPoint letters z).coord - fun i => (g.coord i : ZMod q))
  change _ * (∑ z, H z) = _
  rw [← e.sum_comp H]
  congr 1
  apply sum_congr (by ext z; simp)
  intro z _
  rw [← M.torusWordPhase_coe, M.rationalWordFrequency_residue, M.torusWordPhase_residue_sub]
  have hz : e z = fun j => (((z j).val : ℤ) : ZMod q) := by
    funext j
    rw [he,Int.cast_natCast]
  unfold H
  rw [hz]
  apply congrArg (finiteCoordinateCharacter a)
  funext i
  simp only [Pi.sub_apply,M.wordPoint_cast_int]

theorem canonicalWordOrderTerm_decay {n : ℕ} (letters : List (SignedLetter n)) {D : ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ {q : ℕ}, 0 < q → ∀ a : M.Index → ℤ,
      addOrderOf (fun i => (M.rationalWordFrequency q a i : UnitAddCircle)) = q →
        ‖M.completeWordSum letters q a‖ ≤ C*(q : ℝ)^(-D)) :
    letI := M.finiteIndex
    ∀ {q : ℕ}, 0 < q → ∀ g : M.Point ℤ,
      ‖M.canonicalWordOrderTerm letters q g‖ ≤ C*(q : ℝ)^(Fintype.card M.Index-D) := by
  letI := M.finiteIndex
  intro q hq g
  letI : NeZero q := ⟨hq.ne'⟩
  let S := univ.filter (fun a : M.Index → ZMod q => addOrderOf a = q)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hS : S.card ≤ q^Fintype.card M.Index := by
    simpa [Fintype.card_fun,ZMod.card] using card_filter_le (s := (univ : Finset (M.Index → ZMod q)))
      (p := fun a => addOrderOf a = q)
  unfold canonicalWordOrderTerm finiteWordOrderTerm
  rw [dif_neg hq.ne']
  calc
    _ ≤ ∑ a ∈ S, ‖completeWordCharacter (fun z : Fin n → ZMod q => (M.wordPoint letters z).coord)
      a (fun i => (g.coord i : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ S, C*(q : ℝ)^(-D) := by
      apply sum_le_sum
      intro a ha
      have ha' : addOrderOf a = q := (mem_filter.mp ha).2
      rw [M.completeWordCharacter_eq,norm_mul,torusWordPhase,norm_circleCharacter,mul_one]
      apply hBound hq
      rw [M.rationalWordFrequency_residue,addOrderOf_circleCoordinates,ha']
    _ ≤ (q : ℝ)^Fintype.card M.Index*(C*(q : ℝ)^(-D)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
    _ = _ := by
      rw [show (Fintype.card M.Index : ℝ)-D = Fintype.card M.Index+(-D) by ring,
        Real.rpow_add hq₀,Real.rpow_natCast]
      ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem mem_majorCenters_order (Q : ℕ) (α : M.Index → UnitAddCircle) :
    α ∈ M.majorCenters Q ↔ 0 < addOrderOf α ∧ addOrderOf α ≤ Q := by
  rw [majorCenters,Set.mem_setOf_eq]
  constructor
  · rintro ⟨q,hq,hqQ,hα⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero hα
    exact ⟨Nat.pos_of_dvd_of_pos hd hq,(Nat.le_of_dvd hq hd).trans hqQ⟩
  · intro h
    exact ⟨addOrderOf α,h.1,h.2,addOrderOf_nsmul_eq_zero _⟩

theorem majorCenter_residue (α : M.Index → UnitAddCircle) (hα : 0 < addOrderOf α) :
    letI : NeZero (addOrderOf α) := ⟨hα.ne'⟩
    ∃ a : M.Index → ZMod (addOrderOf α), (fun i => ZMod.toAddCircle (a i)) = α := by
  letI : NeZero (addOrderOf α) := ⟨hα.ne'⟩
  have h (i : M.Index) : (addOrderOf α) • α i = 0 := congrFun (addOrderOf_nsmul_eq_zero α) i
  choose a ha using fun i => exists_frequency_of_annihilated (α i) (h i)
  exact ⟨a,funext ha⟩

def torusCompleteCharacter {n : ℕ} (letters : List (SignedLetter n))
    (α : M.Index → UnitAddCircle) (g : M.Point ℤ) : ℂ :=
  let q := addOrderOf α
  ((q : ℂ)^n)⁻¹*(∑ z : Fin n → Fin q,
    M.torusWordPhase α (M.wordPoint letters (fun i => (z i).val)))*M.torusWordPhase (-α) g

theorem torusCompleteCharacter_eq {n q : ℕ} (letters : List (SignedLetter n))
    (a : M.Index → ℤ) (g : M.Point ℤ)
    (hq : addOrderOf (fun i => (M.rationalWordFrequency q a i : UnitAddCircle)) = q) :
    let α (i : M.Index) : UnitAddCircle := M.rationalWordFrequency q a i
    M.torusCompleteCharacter letters α g =
      M.completeWordSum letters q a*M.torusWordPhase (-α) g := by
  dsimp only
  unfold torusCompleteCharacter completeWordSum
  let α (i : M.Index) : UnitAddCircle := M.rationalWordFrequency q a i
  let H (r : ℕ) := ((r : ℂ)^n)⁻¹*(∑ z : Fin n → Fin r,
    M.torusWordPhase α (M.wordPoint letters (fun i => (z i).val)))*M.torusWordPhase (-α) g
  change H (addOrderOf α) = _
  have h : addOrderOf α = q := hq
  rw [h]
  unfold H α
  simp only [M.torusWordPhase_coe]

theorem sum_torusCompleteCharacter (Q : ℕ) {n : ℕ} (letters : List (SignedLetter n)) (g : M.Point ℤ) :
    ∑ α ∈ M.majorCentersFinset Q, M.torusCompleteCharacter letters α g =
      ∑ q ∈ Icc 1 Q, M.canonicalWordOrderTerm letters q g := by
  classical
  letI := M.finiteIndex
  have hMap (α) (hα : α ∈ M.majorCentersFinset Q) : addOrderOf α ∈ Icc 1 Q :=
    mem_Icc.mpr ((M.mem_majorCenters_order Q α).mp ((M.mem_majorCentersFinset Q α).mp hα))
  rw [← sum_fiberwise_of_maps_to hMap (M.torusCompleteCharacter letters · g)]
  apply sum_congr rfl
  intro q hq
  have hq₀ : 0 < q := (mem_Icc.mp hq).1
  letI : NeZero q := ⟨hq₀.ne'⟩
  unfold canonicalWordOrderTerm finiteWordOrderTerm
  rw [dite_eq_right hq₀.ne']
  symm
  refine sum_bij (fun a _ i => ZMod.toAddCircle (a i)) ?_ ?_ ?_ ?_
  · intro a ha
    have ho := (mem_filter.mp ha).2
    rw [mem_filter,addOrderOf_circleCoordinates,ho]
    exact ⟨(M.mem_majorCentersFinset Q _).mpr ((M.mem_majorCenters_order Q _).mpr
      ⟨by rw [addOrderOf_circleCoordinates,ho]; exact hq₀,
        by rw [addOrderOf_circleCoordinates,ho]; exact (mem_Icc.mp hq).2⟩),rfl⟩
  · intro a _ b _ hab
    exact funext fun i => ZMod.toAddCircle_injective q (congrFun hab i)
  · intro α hα
    have ho := (mem_filter.mp hα).2
    have hz : q • α = 0 := ho ▸ addOrderOf_nsmul_eq_zero α
    choose a ha using fun i => exists_frequency_of_annihilated (α i) (congrFun hz i)
    use a
    have he : (fun i => ZMod.toAddCircle (a i)) = α := funext ha
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    rw [← addOrderOf_circleCoordinates,he,ho]
  · intro a ha
    have ho := (mem_filter.mp ha).2
    have he := M.rationalWordFrequency_residue a
    rw [← he,M.torusCompleteCharacter_eq letters _ g (by rw [he,addOrderOf_circleCoordinates,ho])]
    have h := M.completeWordCharacter_eq letters a g
    simpa only [he,Pi.neg_def] using h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal ContDiff Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem measurableSet_realFrequencyCube (Q : ℕ) :
    letI := M.finiteIndex
    MeasurableSet (M.realFrequencyCube Q) := by
  letI := M.finiteIndex
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem measure_realFrequencyCube (Q : ℕ) :
    letI := M.finiteIndex
    volume (M.realFrequencyCube Q) = ENNReal.ofReal ((2*(Q : ℝ))^Fintype.card M.Index) := by
  letI := M.finiteIndex
  rw [realFrequencyCube,volume_pi_pi]
  simp [Real.volume_Icc,sub_neg_eq_add,← two_mul,ENNReal.ofReal_pow]

theorem norm_le_of_mem_realFrequencyCube {Q : ℕ} {ξ : M.Index → ℝ}
    (hξ : ξ ∈ M.realFrequencyCube Q) :
    letI := M.finiteIndex
    ‖ξ‖ ≤ (Q : ℝ) := by
  letI := M.finiteIndex
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  exact abs_le.mpr (hξ i (Set.mem_univ _))

def scaledEndpoint (t : ℝ) (g : M.Point ℤ) : M.Index → ℝ :=
  fun i => (g.coord i : ℝ)/t^M.weight i

theorem torusWordPhase_scaledEndpoint (t : ℝ) (g : M.Point ℤ) (ξ : M.Index → ℝ) :
    letI := M.finiteIndex
    M.torusWordPhase (fun i => -(↑(M.weightedDilation t⁻¹ ξ i) : UnitAddCircle)) g =
      phase (-(∑ i, ξ i*M.scaledEndpoint t g i)) := by
  letI := M.finiteIndex
  simp_rw [← AddCircle.coe_neg]
  rw [M.torusWordPhase_coe]
  unfold wordPhase
  rw [← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [weightedDilation,scaledEndpoint,inv_pow,neg_mul,div_eq_mul_inv]
  ring

theorem majorBox_integral_error_uniform {n m : ℕ} (hm : 1 ≤ m) (letters : List (SignedLetter (n+1)))
    {B W : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {w : (Fin (n+1) → ℝ) → ℂ}, WordDerivativeBound m w W →
      (∀ x, (∃ i, B < |x i|) → w x = 0) → Integrable (M.realWordIntegral letters w) →
      ∀ {Q q : ℕ}, 2 ≤ Q → 0 < q → q ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t →
      ∀ (a : M.Index → ℤ) (g : M.Point ℤ),
        let α (i : M.Index) : UnitAddCircle := (M.rationalWordFrequency q a i : UnitAddCircle)
        ‖(t : ℂ)^M.homogeneousDimension * (∫ θ in M.majorBox t Q α,
            M.torusWordSum letters w t B θ*M.torusWordPhase (-θ) g) -
          (M.completeWordSum letters q a*M.torusWordPhase (-α) g) *
            (∫ ξ in M.realFrequencyCube Q,
              M.realWordIntegral letters w ξ*phase (-(∑ i, ξ i*M.scaledEndpoint t g i)))‖ ≤
          C*(2*(Q : ℝ))^Fintype.card M.Index*((Q : ℝ)^2/t)^m := by
  letI := M.finiteIndex
  obtain ⟨C,hC,hErr⟩ := M.majorBoxError_uniform hm letters hB hW
  refine ⟨C,hC,?_⟩
  intro w hw hs hI Q q hQ hq hqQ t ht a g α
  let S := M.realFrequencyCube Q
  let T : ℝ := t^M.homogeneousDimension
  let D := M.completeWordSum letters q a*M.torusWordPhase (-α) g
  let G (ξ : M.Index → ℝ) := M.realWordIntegral letters w ξ*phase (-(∑ i, ξ i*M.scaledEndpoint t g i))
  let H (θ : M.Index → UnitAddCircle) := M.torusWordSum letters w t B θ*M.torusWordPhase (-θ) g
  let E (ξ : M.Index → ℝ) (i : M.Index) : UnitAddCircle :=
    ↑(M.weightedDilation t⁻¹ ξ i)+α i
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have ht₀ : 0 < t := (pow_pos (by linarith : (0 : ℝ) < Q) 4).trans_le ht
  have hQQ : (Q : ℝ) ≤ (Q : ℝ)^4 := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Q) (by decide : 1 ≤ 4)
  have hqt : (q : ℝ) ≤ t := hqQ'.trans (hQQ.trans ht)
  have hH : Continuous H := (M.continuous_torusWordSum letters w t B).mul
    ((M.continuous_torusWordPhase g).comp continuous_neg)
  have hchart := M.majorBox_integral hQ ht α H hH.measurable
  change (∫ θ in M.majorBox t Q α, H θ) = (t⁻¹)^M.homogeneousDimension •
    ∫ ξ in S, H (E ξ) at hchart
  have hScaled : (t : ℂ)^M.homogeneousDimension * (∫ θ in M.majorBox t Q α, H θ) =
      ∫ ξ in S, H (E ξ) := by
    rw [hchart,Complex.real_smul,← mul_assoc,Complex.ofReal_pow,
      Complex.ofReal_inv,← mul_pow,mul_inv_cancel₀ (by exact_mod_cast ht₀.ne'),one_pow,one_mul]
  change ‖(t : ℂ)^M.homogeneousDimension *(∫ θ in M.majorBox t Q α, H θ)-D*(∫ ξ in S,G ξ)‖ ≤ _
  rw [hScaled,← integral_const_mul]
  have hSVol : volume S < ⊤ := by change volume (M.realFrequencyCube Q) < ⊤; rw [M.measure_realFrequencyCube]; exact ENNReal.ofReal_lt_top
  have hE : Continuous E := by
    apply continuous_pi
    intro i
    exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul (continuous_apply i))).add continuous_const
  have hHI : IntegrableOn (fun ξ => H (E ξ)) S :=
    (hH.comp hE).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hGI : Integrable G := by
    refine hI.mono ((M.stronglyMeasurable_realWordIntegral letters hw.1.continuous).aestronglyMeasurable.mul ?_) ?_
    · exact (contDiff_phase.continuous.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul continuous_const).neg).aestronglyMeasurable
    · filter_upwards with ξ
      simp [G,norm_mul,norm_phase]
  rw [← integral_sub hHI (hGI.const_mul D).integrableOn]
  have hp (ξ : M.Index → ℝ) : M.torusWordPhase (-E ξ) g = M.torusWordPhase (-α) g*
      phase (-(∑ i, ξ i*M.scaledEndpoint t g i)) := by
    have e : -E ξ = -α+fun i => -(↑(M.weightedDilation t⁻¹ ξ i) : UnitAddCircle) := by
      funext i
      simp [E,add_comm]
    rw [e,M.torusWordPhase_add,M.torusWordPhase_scaledEndpoint]
  have hwSum (ξ : M.Index → ℝ) : M.torusWordSum letters w t B (E ξ) =
      M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i) := by
    have e : E ξ = fun i => ((M.rationalWordFrequency q a i+ξ i/t^M.weight i : ℝ) : UnitAddCircle) := by
      funext i
      simp [E,α,AddCircle.coe_add,weightedDilation,inv_pow,div_eq_mul_inv,add_comm,mul_comm]
    rw [e,M.torusWordSum_coe]
    rfl
  calc
    _ ≤ C*((Q : ℝ)^2/t)^m*(volume S).toReal := by
      apply norm_setIntegral_le_of_norm_le_const hSVol
      intro ξ hξ
      have h := hErr hw hs hq hqt (by linarith : (1 : ℝ) ≤ Q) a ξ (M.norm_le_of_mem_realFrequencyCube hξ)
      unfold H D G
      rw [hp,hwSum,show ∀ a b c d e : ℂ, a*(b*c)-(d*b)*(e*c) =
        (a-d*e)*(b*c) from fun a b c d e => by ring,
        norm_mul,norm_mul,M.norm_torusWordPhase,norm_phase,mul_one,mul_one]
      refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC)
      rw [pow_two]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqQ' (by positivity)) ht₀.le
    _ = _ := by
      change C*((Q : ℝ)^2/t)^m*(volume (M.realFrequencyCube Q)).toReal = _
      rw [M.measure_realFrequencyCube,ENNReal.toReal_ofReal (by positivity)]
      ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def majorRegion (t : ℝ) (Q : ℕ) : Set (M.Index → UnitAddCircle) :=
  ⋃ α ∈ M.majorCentersFinset Q, M.majorBox t Q α

theorem measurableSet_majorBox (t : ℝ) (Q : ℕ) (α : M.Index → UnitAddCircle) :
    letI := M.finiteIndex
    MeasurableSet (M.majorBox t Q α) := by
  letI := M.finiteIndex
  have he : M.majorBox t Q α = ⋂ i : M.Index, {θ | ‖θ i-α i‖ ≤ (Q : ℝ)/t^M.weight i} := by
    ext θ
    simp [majorBox]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (((continuous_apply i).sub continuous_const).norm.measurable) measurable_const

theorem measurableSet_majorRegion (t : ℝ) (Q : ℕ) :
    letI := M.finiteIndex
    MeasurableSet (M.majorRegion t Q) := by
  letI := M.finiteIndex
  exact MeasurableSet.biUnion (M.majorCentersFinset Q).finite_toSet.countable
    fun α _ => M.measurableSet_majorBox t Q α

theorem majorRegion_integral_eq_sum {t : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (ht : (Q : ℝ)^4 ≤ t) :
    letI := M.finiteIndex
    ∀ {F : (M.Index → UnitAddCircle) → ℂ}, Integrable F →
      (∫ θ in M.majorRegion t Q, F θ) = ∑ α ∈ M.majorCentersFinset Q, ∫ θ in M.majorBox t Q α, F θ := by
  letI := M.finiteIndex
  intro F hF
  apply integral_biUnion_finset
  · exact fun α _ => M.measurableSet_majorBox t Q α
  · intro α hα β hβ hne
    exact (M.majorBoxes_disjoint hQ ht) ((M.mem_majorCentersFinset Q α).mp hα)
      ((M.mem_majorCentersFinset Q β).mp hβ) hne
  · exact fun _ _ => hF.integrableOn

theorem majorRegion_compl_height {t : ℝ} (ht : 0 < t) (Q : ℕ) :
    (M.majorRegion t Q)ᶜ ⊆ {θ | (Q : ℝ) < M.torusWordHeight t θ} := by
  intro θ hθ
  change (Q : ℝ) < M.torusWordHeight t θ
  apply lt_of_not_ge
  intro htθ
  apply hθ
  obtain ⟨α,hα,hθ⟩ := Set.mem_iUnion₂.mp (M.majorBoxes_cover ht Q htθ)
  exact Set.mem_iUnion₂.mpr ⟨α,(M.mem_majorCentersFinset Q α).mpr hα,hθ⟩

theorem minorRegion_integral {A C : ℝ} (hC : 0 ≤ C) :
    letI := M.finiteIndex
    ∀ (hA : (Fintype.card M.Index : ℝ)+1 < A), ∃ K ≥ 0,
      ∀ {t : ℝ}, 0 < t → ∀ {Q : ℕ}, 1 ≤ Q →
      ∀ (F : (M.Index → UnitAddCircle) → ℂ),
        (∀ θ, ‖F θ‖ ≤ C*(M.torusWordHeight t θ)^(-A)) →
        ‖(t : ℂ)^M.homogeneousDimension*(∫ θ in (M.majorRegion t Q)ᶜ,F θ)‖ ≤
          K*(Q : ℝ)^((Fintype.card M.Index : ℝ)+1-A) := by
  letI := M.finiteIndex
  intro hA
  let N := Fintype.card M.Index
  let δ := (N : ℝ)+1-A
  let B := 1-(2 : ℝ)^δ
  have hB : 0 < B := by
    unfold B
    apply sub_pos.mpr
    apply (Real.rpow_lt_one_iff_of_pos (by norm_num)).mpr
    exact Or.inl ⟨by norm_num,by unfold δ N; linarith⟩
  let K := C*((2 : ℝ)^N*(2 : ℝ)^(N+1))/B
  refine ⟨K,by unfold K; positivity,?_⟩
  intro t ht Q hQ F hF
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  let T := t^M.homogeneousDimension
  have hT : 0 < T := by unfold T; positivity
  have h := M.heightTail t Q A C ht hQ' hC hA F hF
  change (∫⁻ θ in {θ | (Q : ℝ) < M.torusWordHeight t θ}, ENNReal.ofReal ‖F θ‖) ≤
    ENNReal.ofReal (C*((2 : ℝ)^N*(2 : ℝ)^(N+1))*(Q : ℝ)^δ/(T*B)) at h
  have hTail : (∫⁻ θ in (M.majorRegion t Q)ᶜ, ‖F θ‖ₑ) ≤ ENNReal.ofReal (K*(Q : ℝ)^δ/T) := by
    simp_rw [← ofReal_norm]
    refine (lintegral_mono_set (M.majorRegion_compl_height ht Q)).trans (h.trans_eq ?_)
    congr 1
    unfold K
    field_simp
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
  change T*‖∫ θ in (M.majorRegion t Q)ᶜ,F θ‖ ≤ _
  calc
    _ ≤ T*(K*(Q : ℝ)^δ/T) := by
      apply mul_le_mul_of_nonneg_left _ hT.le
      simpa using ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ K*(Q : ℝ)^δ/T)
        ((enorm_integral_le_lintegral_enorm _).trans hTail)
    _ = _ := by change T*(K*(Q : ℝ)^δ/T) = K*(Q : ℝ)^δ; field_simp

theorem realFrequencyCube_error_of_majorant {n k : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) (J : (M.Index → ℝ) → ℝ) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters w) →
    Integrable J → (∀ ξ, ‖ξ‖^k*‖M.realWordIntegral letters w ξ‖ ≤ J ξ) →
    ∀ {Q : ℕ}, 1 ≤ Q → ∀ x : M.Index → ℝ,
      ‖(∫ ξ in M.realFrequencyCube Q,
          M.realWordIntegral letters w ξ*phase (-(∑ i, ξ i*x i))) - M.wordDensity letters w x‖ ≤
        (∫ ξ, J ξ)/(Q : ℝ)^k := by
  letI := M.finiteIndex
  intro hI hM hMJ Q hQ x
  have hJ (ξ : M.Index → ℝ) : 0 ≤ J ξ := le_trans (by positivity) (hMJ ξ)
  let U := M.realFrequencyCube Q
  let F (ξ : M.Index → ℝ) := M.realWordIntegral letters w ξ*phase (-(∑ i, ξ i*x i))
  have hF : Integrable F := by
    refine hI.mono (hI.1.mul ?_) ?_
    · exact (contDiff_phase.continuous.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul continuous_const).neg).aestronglyMeasurable
    · filter_upwards with ξ
      simp [F,norm_mul,norm_phase]
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqk : 0 < (Q : ℝ)^k := by positivity
  have hBound (ξ : M.Index → ℝ) (hξ : ξ ∈ Uᶜ) : ‖F ξ‖ ≤ J ξ/(Q : ℝ)^k := by
    have hξ' : (Q : ℝ) < ‖ξ‖ := by
      by_contra! h
      apply hξ
      intro i _
      exact abs_le.mp ((norm_le_pi_norm ξ i).trans h)
    unfold F
    rw [norm_mul,norm_phase,mul_one,le_div_iff₀ hqk,mul_comm (‖M.realWordIntegral letters w ξ‖)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ₀.le hξ'.le _) (norm_nonneg _)).trans (hMJ ξ)
  rw [M.wordDensity_apply]
  change ‖(∫ ξ in U,F ξ)-(∫ ξ,F ξ)‖ ≤ _
  rw [← integral_add_compl (M.measurableSet_realFrequencyCube Q) hF,
    sub_add_cancel_left,norm_neg]
  calc
    _ ≤ ∫ ξ in Uᶜ, J ξ/(Q : ℝ)^k := by
      apply norm_integral_le_of_norm_le (hM.div_const _).integrableOn
      filter_upwards [ae_restrict_mem (M.measurableSet_realFrequencyCube Q).compl] with ξ hξ
      exact hBound ξ hξ
    _ ≤ ∫ ξ, J ξ/(Q : ℝ)^k :=
      setIntegral_le_integral (hM.div_const _) (.of_forall fun ξ => div_nonneg (hJ ξ) hqk.le)
    _ = _ := by rw [integral_div]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem hasDerivAt_realWordIntegral {n : ℕ} (letters : List (SignedLetter n))
    (w w' : ℝ → (Fin n → ℝ) → ℂ) {a : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 a)
    (hw : ∀ b, Continuous (w b)) (hw' : ∀ b, Continuous (w' b)) (hwI : Integrable (w a))
    {G : (Fin n → ℝ) → ℝ} (hG : Integrable G) (hBound : ∀ b ∈ s, ∀ u, ‖w' b u‖ ≤ G u)
    (hd : ∀ b ∈ s, ∀ u, HasDerivAt (fun c => w c u) (w' b u) b) (ξ : M.Index → ℝ) :
    letI := M.finiteIndex
    HasDerivAt (fun b => M.realWordIntegral letters (w b) ξ) (M.realWordIntegral letters (w' a) ξ) a := by
  letI := M.finiteIndex
  let E := M.realWordPhase letters ξ
  have hE : Continuous E := contDiff_phase.continuous.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (M.contDiff_wordCoordinate letters i).continuous)
  have hE₁ (u) : ‖E u‖ = 1 := norm_phase _
  let F (b : ℝ) (u : Fin n → ℝ) := w b u * E u
  let F' (b : ℝ) (u : Fin n → ℝ) := w' b u * E u
  have hF (b) : Continuous (F b) := (hw b).mul hE
  have hF' (b) : Continuous (F' b) := (hw' b).mul hE
  have hFI : Integrable (F a) := by
    refine hwI.mono (hF a).aestronglyMeasurable ?_
    filter_upwards with u
    simp [F,norm_mul,hE₁]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (.of_forall fun b => (hF b).aestronglyMeasurable) hFI (hF' a).aestronglyMeasurable
    (.of_forall fun u b hb => by simpa [F',norm_mul,hE₁] using hBound b hb u) hG
    (.of_forall fun u b hb => (hd b hb u).mul_const (E u))).2

theorem hasDerivAt_wordDensity {n : ℕ} (letters : List (SignedLetter n))
    (w w' : ℝ → (Fin n → ℝ) → ℂ) {a : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 a) (hso : IsOpen s)
    (hw : ∀ b, Continuous (w b)) (hw' : ∀ b, Continuous (w' b)) (hwI : ∀ b, Integrable (w b))
    {G : (Fin n → ℝ) → ℝ} (hG : Integrable G) (hBound : ∀ b ∈ s, ∀ u, ‖w' b u‖ ≤ G u)
    (hd : ∀ b ∈ s, ∀ u, HasDerivAt (fun c => w c u) (w' b u) b) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters (w a)) →
    ∀ {K : (M.Index → ℝ) → ℝ}, Integrable K →
      (∀ b ∈ s, ∀ ξ, ‖M.realWordIntegral letters (w' b) ξ‖ ≤ K ξ) →
    ∀ x : M.Index → ℝ,
      HasDerivAt (fun b => M.wordDensity letters (w b) x) (M.wordDensity letters (w' a) x) a := by
  letI := M.finiteIndex
  intro hI K hK hKBound x
  let E (ξ : M.Index → ℝ) := phase (-(∑ i, ξ i*x i))
  have hE : Continuous E := contDiff_phase.continuous.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).neg
  have hE₁ (ξ) : ‖E ξ‖ = 1 := norm_phase _
  let F (b : ℝ) (ξ : M.Index → ℝ) := M.realWordIntegral letters (w b) ξ * E ξ
  let F' (b : ℝ) (ξ : M.Index → ℝ) := M.realWordIntegral letters (w' b) ξ * E ξ
  have hF (b) : AEStronglyMeasurable (F b) :=
    (M.stronglyMeasurable_realWordIntegral letters (hw b)).aestronglyMeasurable.mul hE.aestronglyMeasurable
  have hF' (b) : AEStronglyMeasurable (F' b) :=
    (M.stronglyMeasurable_realWordIntegral letters (hw' b)).aestronglyMeasurable.mul hE.aestronglyMeasurable
  have hFI : Integrable (F a) := by
    refine hI.mono (hF a) ?_
    filter_upwards with ξ
    simp [F,norm_mul,hE₁]
  have hd' (ξ : M.Index → ℝ) (b : ℝ) (hb : b ∈ s) :
      HasDerivAt (fun c => F c ξ) (F' b ξ) b :=
    (M.hasDerivAt_realWordIntegral letters w w' (hso.mem_nhds hb) hw hw' (hwI b) hG hBound hd ξ).mul_const (E ξ)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (.of_forall hF) hFI (hF' a)
    (.of_forall fun ξ b hb => by simpa [F',norm_mul,hE₁] using hKBound b hb ξ) hK
    (.of_forall hd')).2
  simp_rw [M.wordDensity_apply]
  exact h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ContDiff ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def weightedWordFiber {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) (t B : ℝ) (g : M.Point ℤ) : ℂ :=
  ((t : ℂ)^n)⁻¹*∑ z ∈ (wordBox n t B).filter (fun z => M.wordPoint letters z = g),
    w (fun i => (z i : ℝ)/t)

theorem scaledEndpoint_wordPoint {n : ℕ} (letters : List (SignedLetter n)) {t : ℝ} (ht : 0 < t)
    (z : Fin n → ℤ) :
    M.scaledEndpoint t (M.wordPoint letters z) = (M.wordPoint letters (fun i => (z i : ℝ)/t)).coord := by
  funext i
  unfold scaledEndpoint
  rw [M.wordPoint_cast_int]
  have h := M.wordPoint_scale letters (fun j => (z j : ℝ)/t) t
  rw [show (fun j => t*((z j : ℝ)/t)) = fun j => (z j : ℝ) by funext j; field_simp] at h
  rw [h]
  simp only [dilate]
  field_simp

theorem weightedWordFiber_eq_zero_of_scaledEndpoint {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) {t : ℝ} (ht : 0 < t) (B : ℝ) (g : M.Point ℤ)
    (hg : M.scaledEndpoint t g ∉ (fun u => (M.wordPoint letters u).coord) '' tsupport w) :
    M.weightedWordFiber letters w t B g = 0 := by
  unfold weightedWordFiber
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro z hz
  have he := (mem_filter.mp hz).2
  by_contra hw
  apply hg
  exact ⟨_,subset_tsupport _ hw,(M.scaledEndpoint_wordPoint letters ht z).symm.trans
    (congrArg (M.scaledEndpoint t) he)⟩

theorem hasDerivAt_weightedWordFiber {n : ℕ} (letters : List (SignedLetter n))
    (w : ℝ → (Fin n → ℝ) → ℂ) (w' : (Fin n → ℝ) → ℂ) (t B : ℝ) (g : M.Point ℤ) (a : ℝ)
    (h : ∀ u, HasDerivAt (fun b => w b u) (w' u) a) :
    HasDerivAt (fun b => M.weightedWordFiber letters (w b) t B g) (M.weightedWordFiber letters w' t B g) a := by
  unfold weightedWordFiber
  exact (HasDerivAt.fun_sum fun z _ => h (fun i => (z i : ℝ)/t)).const_mul _

def wordLocalLimitError {n : ℕ} (letters : List (SignedLetter n)) (w : (Fin n → ℝ) → ℂ)
    (t B : ℝ) (Q : ℕ) (g : M.Point ℤ) : ℂ :=
  (t : ℂ)^M.homogeneousDimension*M.weightedWordFiber letters w t B g -
    M.wordDensity letters w (M.scaledEndpoint t g)*∑ q ∈ Icc 1 Q, M.canonicalWordOrderTerm letters q g

open scoped Topology in
theorem hasDerivAt_wordLocalLimitError {n : ℕ} (letters : List (SignedLetter n))
    (w w' : ℝ → (Fin n → ℝ) → ℂ) (t B : ℝ) (Q : ℕ) (g : M.Point ℤ)
    {a : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 a) (hso : IsOpen s)
    (hw : ∀ b, Continuous (w b)) (hw' : ∀ b, Continuous (w' b)) (hwI : ∀ b, Integrable (w b))
    {G : (Fin n → ℝ) → ℝ} (hG : Integrable G) (hBound : ∀ b ∈ s, ∀ u, ‖w' b u‖ ≤ G u)
    (hd : ∀ b ∈ s, ∀ u, HasDerivAt (fun c => w c u) (w' b u) b) :
    letI := M.finiteIndex
    Integrable (M.realWordIntegral letters (w a)) →
    ∀ {K : (M.Index → ℝ) → ℝ}, Integrable K →
      (∀ b ∈ s, ∀ ξ, ‖M.realWordIntegral letters (w' b) ξ‖ ≤ K ξ) →
      HasDerivAt (fun b => M.wordLocalLimitError letters (w b) t B Q g)
        (M.wordLocalLimitError letters (w' a) t B Q g) a := by
  letI := M.finiteIndex
  intro hI K hK hKBound
  unfold wordLocalLimitError
  apply HasDerivAt.sub
  · exact (M.hasDerivAt_weightedWordFiber letters w (w' a) t B g a (hd a (mem_of_mem_nhds hs))).const_mul _
  · exact (M.hasDerivAt_wordDensity letters w w' hs hso hw hw' hwI hG hBound hd hI hK hKBound _).mul_const _

theorem iteratedDeriv_wordLocalLimitError {n : ℕ} (letters : List (SignedLetter n))
    (w : ℕ → ℝ → (Fin n → ℝ) → ℂ) (t B : ℝ) (Q : ℕ) (g : M.Point ℤ) (k : ℕ)
    (hNext : ∀ j < k, ∀ a : ℝ,
      HasDerivAt (fun b => M.wordLocalLimitError letters (w j b) t B Q g)
        (M.wordLocalLimitError letters (w (j+1) a) t B Q g) a) :
    iteratedDeriv k (fun a => M.wordLocalLimitError letters (w 0 a) t B Q g) =
      fun a => M.wordLocalLimitError letters (w k a) t B Q g := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (fun j hj => hNext j (hj.trans_le (Nat.le_succ k))) ]
    exact funext fun a => (hNext k (Nat.lt_succ_self k) a).deriv

theorem localLimit_of_decay_uniform {A n : ℕ} (letters : List (SignedLetter (n+1)))
    {B D C W : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    letI := M.finiteIndex
    let N := Fintype.card M.Index
    ∀ (_ : (N : ℝ)+A+1 < D),
      (∀ {q : ℕ}, 0 < q → ∀ a : M.Index → ℤ,
        addOrderOf (fun i => (M.rationalWordFrequency q a i : UnitAddCircle)) = q →
        ‖M.completeWordSum letters q a‖ ≤ C*(q : ℝ)^(-D)) →
      ∃ L ≥ 0, ∀ {w : (Fin (n+1) → ℝ) → ℂ}, WordDerivativeBound (A+2*N+1) w W →
        (∀ x, (∃ i, B < |x i|) → w x = 0) →
        (∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ C*(1+‖ξ‖)^(-D)) →
        (∀ {t : ℝ}, 1 ≤ t → ∀ θ : M.Index → UnitAddCircle,
          ‖M.torusWordSum letters w t B θ‖ ≤ C*(M.torusWordHeight t θ)^(-D)) →
        ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t → ∀ g : M.Point ℤ,
          ‖M.wordLocalLimitError letters w t B Q g‖ ≤ L/(Q : ℝ)^A := by
  letI := M.finiteIndex
  dsimp only
  intro hD hComplete
  let N := Fintype.card M.Index
  let k := A+1
  let m := A+2*N+1
  have hm : 1 ≤ m := by unfold m; omega
  have hD₀ : (N : ℝ)+1 < D := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hD₁ : (N : ℝ)+k < D := by simpa [k,N,Nat.cast_add,add_assoc] using hD
  let J₀ (ξ : M.Index → ℝ) := C*(1+‖ξ‖)^(-(D-k))
  have hJ₀ : Integrable J₀ := by
    have hdim : (Module.finrank ℝ (M.Index → ℝ) : ℝ) < D-k := by
      rw [Module.finrank_fintype_fun_eq_card]
      unfold N at hD₁
      linarith
    exact (integrable_one_add_norm hdim).const_mul C
  let J := ∫ ξ, J₀ ξ
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold J₀; positivity
  obtain ⟨E,hE,hBox⟩ := M.majorBox_integral_error_uniform hm letters hB hW
  obtain ⟨K,hK,hMinor⟩ := M.minorRegion_integral hC hD₀
  refine ⟨K+E*(2 : ℝ)^N+C*J,by positivity,?_⟩
  intro w hw hs hReal hTorus Q hQ t ht g
  unfold wordLocalLimitError
  have hMeas : AEStronglyMeasurable (M.realWordIntegral letters w) volume :=
    (M.stronglyMeasurable_realWordIntegral letters hw.1.continuous).aestronglyMeasurable
  have hI : Integrable (M.realWordIntegral letters w) := (integrable_norm_iff hMeas).mp (by
    simpa only [pow_zero,one_mul] using integrable_fourierMoment hMeas 0
      (by simpa using (lt_trans (lt_add_one (N : ℝ)) hD₀)) hC hReal)
  have hMJ (ξ : M.Index → ℝ) : ‖ξ‖^k*‖M.realWordIntegral letters w ξ‖ ≤ J₀ ξ := by
    calc
      _ ≤ ‖ξ‖^k*(C*(1+‖ξ‖)^(-D)) := mul_le_mul_of_nonneg_left (hReal ξ) (by positivity)
      _ ≤ (1+‖ξ‖)^k*(C*(1+‖ξ‖)^(-D)) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
          (by positivity)
      _ = C*((1+‖ξ‖)^k*(1+‖ξ‖)^(-D)) := by ring
      _ = _ := by
        unfold J₀
        rw [← Real.rpow_natCast,← Real.rpow_add (by positivity)]
        congr 2
        ring
  have hRealTail := M.realFrequencyCube_error_of_majorant letters w J₀ hI hJ₀ hMJ
    (Q := Q) (by omega)
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : (0 : ℝ) < Q := by linarith
  have hQ₁ : (1 : ℝ) ≤ Q := by linarith
  have ht₀ : 0 < t := (pow_pos hQ₀ 4).trans_le ht
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  let U := M.majorRegion t Q
  let S := M.majorCentersFinset Q
  let Dg := ∑ q ∈ Icc 1 Q, M.canonicalWordOrderTerm letters q g
  let F (θ : M.Index → UnitAddCircle) := M.torusWordSum letters w t B θ*M.torusWordPhase (-θ) g
  let P (α : M.Index → UnitAddCircle) := M.torusCompleteCharacter letters α g
  let V := (t : ℂ)^M.homogeneousDimension
  let I := M.wordDensity letters w (M.scaledEndpoint t g)
  let R := ∫ ξ in M.realFrequencyCube Q,
    M.realWordIntegral letters w ξ*phase (-(∑ i, ξ i*M.scaledEndpoint t g i))
  have hF : Integrable F := ((M.continuous_torusWordSum letters w t B).mul
    ((M.continuous_torusWordPhase g).comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFp (θ) : ‖F θ‖ ≤ C*(M.torusWordHeight t θ)^(-D) := by
    unfold F
    rw [norm_mul,M.norm_torusWordPhase,mul_one]
    exact hTorus ht₁ θ
  have hMin : ‖V*(∫ θ in Uᶜ,F θ)‖ ≤ K/(Q : ℝ)^A := by
    refine (hMinor ht₀ (by omega) F hFp).trans ?_
    have hh : (N : ℝ)+1-D ≤ -(A : ℝ) := by unfold N; linarith
    rw [div_eq_mul_inv,← Real.rpow_natCast,← Real.rpow_neg hQ₀.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ₁ hh) hK
  have hCell (α) (hα : α ∈ S) : ‖V*(∫ θ in M.majorBox t Q α,F θ)-P α*R‖ ≤
      E*(2*(Q : ℝ))^N*((Q : ℝ)^2/t)^m := by
    obtain ⟨hq,hqQ⟩ := (M.mem_majorCenters_order Q α).mp ((M.mem_majorCentersFinset Q α).mp hα)
    letI : NeZero (addOrderOf α) := ⟨hq.ne'⟩
    obtain ⟨a,ha⟩ := M.majorCenter_residue α hq
    have he := (M.rationalWordFrequency_residue a).trans ha
    have hp := M.torusCompleteCharacter_eq letters (M.residueFrequency a) g (congrArg addOrderOf he)
    have h := hBox hw hs hI hQ hq hqQ ht (M.residueFrequency a) g
    dsimp only at hp h
    rw [← hp,he] at h
    exact h
  have hMaj : ‖V*(∫ θ in U,F θ)-Dg*R‖ ≤ E*(2 : ℝ)^N/(Q : ℝ)^A := by
    have hP : ∑ α ∈ S,P α = Dg := M.sum_torusCompleteCharacter Q letters g
    have hRewrite : V*(∫ θ in U,F θ)-Dg*R =
        ∑ α ∈ S, (V*(∫ θ in M.majorBox t Q α,F θ)-P α*R) := by
      rw [M.majorRegion_integral_eq_sum hQ ht hF,← hP,mul_sum,sum_mul,sum_sub_distrib]
    rw [hRewrite]
    refine (norm_sum_le _ _).trans ((sum_le_sum hCell).trans ?_)
    have hcard : (S.card : ℝ) ≤ (Q : ℝ)^(N+1) := by exact_mod_cast M.card_majorCentersFinset Q
    have hRatio : (Q : ℝ)^2/t ≤ ((Q : ℝ)^2)⁻¹ := by
      rw [inv_eq_one_div,div_le_div_iff₀ ht₀ (pow_pos hQ₀ _),one_mul,← pow_add]
      exact ht
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (Q : ℝ)^(N+1)*(E*(2*(Q : ℝ))^N*((Q : ℝ)^2/t)^m) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (Q : ℝ)^(N+1)*(E*(2*(Q : ℝ))^N*(((Q : ℝ)^2)⁻¹)^m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hRatio _) (by positivity)) (by positivity)
      _ = E*(2 : ℝ)^N*((Q : ℝ)^(2*N+1)/((Q : ℝ)^(2*m))) := by
        rw [mul_pow,inv_pow,← pow_mul,div_eq_mul_inv,
          show 2*N+1 = (N+1)+N by omega,pow_add]
        ring
      _ ≤ _ := by
        have hmQ : (Q : ℝ)^(A+(2*N+1)) ≤ (Q : ℝ)^(2*m) :=
          pow_le_pow_right₀ hQ₁ (by unfold m; omega)
        rw [pow_add] at hmQ
        calc
          _ ≤ E*(2 : ℝ)^N*(1/(Q : ℝ)^A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_div_iff₀ (pow_pos hQ₀ _) (pow_pos hQ₀ _),one_mul,mul_comm]
            exact hmQ
          _ = _ := by ring
  have hDg : ‖Dg‖ ≤ C*(Q : ℝ) := by
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, ‖M.canonicalWordOrderTerm letters q g‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Icc 1 Q, C := by
        apply sum_le_sum
        intro q hq
        have hq₀ : 1 ≤ q := (mem_Icc.mp hq).1
        have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
        refine (M.canonicalWordOrderTerm_decay letters hC hComplete hq₀ g).trans ?_
        simpa only [Real.rpow_zero,mul_one] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq₁ (by unfold N at hD₀; linarith : (Fintype.card M.Index : ℝ)-D ≤ 0)) hC
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm]
  have hR : ‖Dg*(R-I)‖ ≤ C*J/(Q : ℝ)^A := by
    rw [norm_mul]
    refine (mul_le_mul hDg (hRealTail (M.scaledEndpoint t g)) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold k
    rw [pow_succ]
    field_simp <;> rfl
  unfold weightedWordFiber
  rw [← M.weightedWordFiberFourier]
  change ‖V*(∫ θ,F θ)-I*Dg‖ ≤ _
  rw [← integral_add_compl (M.measurableSet_majorRegion t Q) hF]
  have hSplit : V*((∫ θ in U,F θ)+(∫ θ in Uᶜ,F θ))-I*Dg =
      V*(∫ θ in Uᶜ,F θ)+(V*(∫ θ in U,F θ)-Dg*R)+Dg*(R-I) := by ring
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hMin hMaj)) hR |>.trans_eq ?_)
  ring

theorem weightedWordFiber_bound_of_decay {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) (B : ℝ) {D C : ℝ} (hC : 0 ≤ C) :
    letI := M.finiteIndex
    ∀ (_ : (Fintype.card M.Index : ℝ)+1 < D),
    (∀ {t : ℝ}, 1 ≤ t → ∀ θ : M.Index → UnitAddCircle,
      ‖M.torusWordSum letters w t B θ‖ ≤ C*(M.torusWordHeight t θ)^(-D)) →
    ∃ K ≥ 0, ∀ {t : ℝ}, 1 ≤ t → ∀ g : M.Point ℤ,
      ‖M.weightedWordFiber letters w t B g‖ ≤ K/t^M.homogeneousDimension := by
  letI := M.finiteIndex
  intro hD hDecay
  let N := Fintype.card M.Index
  let K := C*((2 : ℝ)^N+(2 : ℝ)^N*(2 : ℝ)^(N+1)/(1-(2 : ℝ)^((N : ℝ)+1-D)))
  have hDenom : 0 < 1-(2 : ℝ)^((N : ℝ)+1-D) := by
    apply sub_pos.mpr
    apply (Real.rpow_lt_one_iff_of_pos (by norm_num)).mpr
    exact Or.inl ⟨by norm_num,by unfold N; linarith⟩
  refine ⟨K,by unfold K; positivity,?_⟩
  intro t ht g
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  unfold weightedWordFiber
  rw [← M.weightedWordFiberFourier]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [← ofReal_norm,norm_mul,M.norm_torusWordPhase,mul_one]
  exact M.heightTail_total t D C ht₀ hC hD _ (hDecay ht)

variable [M.AxisLaws] [M.BracketLaws]

theorem wordLocalLimitError_uniform (A : ℕ) :
    letI := M.finiteIndex
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ m : ℕ,
      ∀ {n : ℕ} (letters : List (SignedLetter (n+1))) (alts : List Bool),
        (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
        alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
        ∀ {B W : ℝ}, 0 ≤ B → 1 ≤ W →
        ∃ L ≥ 0, ∀ {w : (Fin (n+1) → ℝ) → ℂ}, WordDerivativeBound m w W →
          (∀ x, (∃ i, B < |x i|) → w x = 0) →
          ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t → ∀ g : M.Point ℤ,
            ‖M.wordLocalLimitError letters w t B Q g‖ ≤ L/(Q : ℝ)^A := by
  letI := M.finiteIndex
  let N := Fintype.card M.Index
  let D : ℝ := N+A+2
  have hD : 0 < D := by unfold D; positivity
  have hDA : (N : ℝ)+A+1 < D := by unfold D; linarith
  obtain ⟨s₁,hs₁,hLim⟩ := M.wordLimits hD
  obtain ⟨s₂,_,m,hDecay⟩ := M.torusWordDecay hD
  refine ⟨max s₁ s₂,hs₁.trans_le (le_max_left _ _),max m (A+2*N+1),?_⟩
  intro n letters alts hn hl hc hlen B W hB hW
  obtain ⟨⟨C₁,hC₁,hComplete⟩,_⟩ := hLim letters alts hn hl hc ((le_max_left _ _).trans hlen)
  obtain ⟨C₂,hC₂,hT⟩ := hDecay letters alts hn hl hc ((le_max_right _ _).trans hlen) hW hB
  have hC₂' := zero_le_one.trans hC₂
  let C := C₁+C₂+C₂*(2 : ℝ)^D
  have hC : 0 ≤ C := by unfold C; positivity
  have hh {q : ℕ} (hq : 0 < q) (a : M.Index → ℤ) (ha :
      addOrderOf (fun i => (M.rationalWordFrequency q a i : UnitAddCircle)) = q) :
      ‖M.completeWordSum letters q a‖ ≤ C*(q : ℝ)^(-D) :=
    (hComplete hq a ha).trans (mul_le_mul_of_nonneg_right (by
      unfold C
      linarith [show 0 ≤ C₂*(2 : ℝ)^D by positivity]) (by positivity))
  obtain ⟨L,hL,h⟩ := M.localLimit_of_decay_uniform (A := A) letters hB hC hW hDA hh
  refine ⟨L,hL,?_⟩
  intro w hw hs Q hQ t ht g
  have hwₘ := hw.mono_order (le_max_left m (A+2*N+1))
  have hwₙ := hw.mono_order (le_max_right m (A+2*N+1))
  have hr := M.realWordIntegral_decay_of_wordSum letters hw.1 hD hC₂' hB hs (by
    intro t ht θ
    rw [← M.torusWordSum_coe,← M.torusWordHeight_coe]
    exact hT hwₘ hs ht _)
  refine h hwₙ hs (fun ξ => (hr ξ).trans ?_) ?_ hQ ht g
  · exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  · intro t ht θ
    exact (hT hwₘ hs ht θ).trans (mul_le_mul_of_nonneg_right (by
      unfold C
      linarith [show 0 ≤ C₂*(2 : ℝ)^D by positivity])
      (Real.rpow_nonneg (zero_le_one.trans (M.one_le_torusWordHeight t θ)) _))

theorem wordLocalLimitError_parameter (A : ℕ) :
    letI := M.finiteIndex
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ m : ℕ,
      ∀ {n : ℕ} (letters : List (SignedLetter (n+1))) (alts : List Bool),
        (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
        alts.IsChain (· ≠ ·) → s₀ ≤ alts.length → ∀ {B W : ℝ}, 0 ≤ B → 1 ≤ W →
        ∃ L ≥ 0, ∀ (w : ℕ → ℝ → (Fin (n+1) → ℝ) → ℂ) (k : ℕ),
          (∀ a, WordDerivativeBound m (w k a) W) →
          (∀ a x, (∃ i, B < |x i|) → w k a x = 0) →
          ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t → ∀ g : M.Point ℤ,
            (∀ j < k, ∀ a : ℝ,
              HasDerivAt (fun b => M.wordLocalLimitError letters (w j b) t B Q g)
                (M.wordLocalLimitError letters (w (j+1) a) t B Q g) a) →
            ∀ a, ‖iteratedDeriv k (fun b => M.wordLocalLimitError letters (w 0 b) t B Q g) a‖ ≤
              L/(Q : ℝ)^A := by
  letI := M.finiteIndex
  obtain ⟨s₀,hs₀,m,h⟩ := M.wordLocalLimitError_uniform A
  refine ⟨s₀,hs₀,m,?_⟩
  intro n letters alts hn hl hc hlen B W hB hW
  obtain ⟨L,hL,hLimit⟩ := h letters alts hn hl hc hlen hB hW
  refine ⟨L,hL,?_⟩
  intro w k hw hs Q hQ t ht g hNext a
  rw [M.iteratedDeriv_wordLocalLimitError letters w t B Q g k hNext]
  exact hLimit (hw a) (hs a) hQ ht g

theorem wordLocalLimit (A k : ℕ) :
    letI := M.finiteIndex
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {n : ℕ} (letters : List (SignedLetter (n+1))) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      ∀ {w : (Fin (n+1) → ℝ) → ℂ}, ContDiff ℝ ∞ w → ∀ {B : ℝ}, 0 ≤ B →
      (∀ y, (∃ i, B < |y i|) → w y = 0) →
      ContDiff ℝ k (M.wordDensity letters w) ∧
      (∀ j ≤ k, ∃ K ≥ 0, ∀ x, ‖iteratedFDeriv ℝ j (M.wordDensity letters w) x‖ ≤ K) ∧
      tsupport (M.wordDensity letters w) ⊆ (fun u => (M.wordPoint letters u).coord) '' tsupport w ∧
      (volume.withDensityᵥ w).map (fun u => (M.wordPoint letters u).coord) =
        volume.withDensityᵥ (M.wordDensity letters w) ∧
      (∃ K ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ g : M.Point ℤ,
        ‖M.canonicalWordOrderTerm letters q g‖ ≤ K/(q : ℝ)^A) ∧
      (∃ K ≥ 0, ∀ {t : ℝ}, 1 ≤ t → ∀ g : M.Point ℤ,
        ‖M.weightedWordFiber letters w t B g‖ ≤ K/t^M.homogeneousDimension) ∧
      (∃ K ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t → ∀ g : M.Point ℤ,
        ‖(t : ℂ)^M.homogeneousDimension*M.weightedWordFiber letters w t B g -
          M.wordDensity letters w (M.scaledEndpoint t g)*∑ q ∈ Icc 1 Q, M.canonicalWordOrderTerm letters q g‖ ≤
        K/(Q : ℝ)^A) := by
  letI := M.finiteIndex
  let N := Fintype.card M.Index
  let D : ℝ := N+A+k+2
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨s₁,hs₁,hLim⟩ := M.wordLimits hD
  obtain ⟨s₂,_,m,hDecay⟩ := M.torusWordDecay hD
  refine ⟨max s₁ s₂,hs₁.trans_le (le_max_left _ _),?_⟩
  intro n letters alts hn hl hc hlen w hw B hB hs
  obtain ⟨⟨C₁,hC₁,hComplete⟩,hReal⟩ := hLim letters alts hn hl hc ((le_max_left _ _).trans hlen)
  obtain ⟨C₂,hC₂,hR⟩ := hReal hw hB hs
  obtain ⟨W,hW,hwD⟩ := exists_wordDerivativeBound m hw hs
  obtain ⟨C₃,hC₃,hT⟩ := hDecay letters alts hn hl hc ((le_max_right _ _).trans hlen) hW hB
  have hC₃' : 0 ≤ C₃ := zero_le_one.trans hC₃
  have hws : HasCompactSupport w := by
    let K : Set (Fin (n+1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    apply hK.of_isClosed_subset (isClosed_tsupport w)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra he
    have hxb : ∃ i, B < |x i| := by
      by_contra! h
      exact he fun i _ => abs_le.mp (h i)
    exact hx (hs x hxb)
  have hDk : (N : ℝ)+k < D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hDA : (N : ℝ)+A+1 < D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hSmooth,hDeriv,hSupport,hPush⟩ := M.wordPushforward letters hw.continuous hws hC₂ hDk hR
  refine ⟨hSmooth,hDeriv,hSupport,hPush,?_,?_,?_⟩
  · refine ⟨C₁,hC₁,?_⟩
    intro q hq g
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    refine (M.canonicalWordOrderTerm_decay letters hC₁ hComplete hq g).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_natCast,← Real.rpow_neg hq₀.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq₁ (by unfold N at hDA; linarith)) hC₁
  · exact M.weightedWordFiber_bound_of_decay letters w B hC₃' (by linarith [Nat.cast_nonneg (α := ℝ) A])
      (hT hwD hs)
  · let C := C₁+C₂+C₃
    have hC : 0 ≤ C := by unfold C; positivity
    obtain ⟨W',hW',hwD'⟩ := exists_wordDerivativeBound (A+2*N+1) hw hs
    have hcq {q : ℕ} (hq : 0 < q) (a : M.Index → ℤ) (ha :
        addOrderOf (fun i => (M.rationalWordFrequency q a i : UnitAddCircle)) = q) :
        ‖M.completeWordSum letters q a‖ ≤ C*(q : ℝ)^(-D) := by
      exact (hComplete hq a ha).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
    obtain ⟨L,hL,hLim'⟩ := M.localLimit_of_decay_uniform (A := A) letters hB hC hW' hDA hcq
    refine ⟨L,hL,hLim' hwD' hs ?_ ?_⟩
    · intro ξ
      exact (hR ξ).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
    · intro t ht θ
      exact (hT hwD hs ht θ).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith)
        (Real.rpow_nonneg (zero_le_one.trans (M.one_le_torusWordHeight t θ)) _))

end NilpotentActions.GradedModel
end
