module

public import Nilpotent.Incidence.WindowBounds
public import Nilpotent.Maximal.HorizontalStep

/-!
# Uniform bounds for word averages

The statements here allow a real cutoff in the horizontal approximation and
include parameter derivatives in the local limit estimate. In the weighted
incidence inequalities, the common even exponent is chosen before the window
bounds and the lattice can be right translated by a real point.
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal ContDiff InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Fixed support, Lipschitz and size bounds allow the mollifier to vary
after choosing the cutoff. We use these bounds with ρ dilated by Q/⌊Q⌋. -/
structure MollifierBounds (R : ℝ) (L N : ℝ≥0) (ρ : (M.Index → ℝ) → ℝ) : Prop where
  smooth : letI := M.finiteIndex; ContDiff ℝ 1 ρ
  lip : letI := M.finiteIndex; LipschitzWith L ρ
  pos : ∀ x, 0 ≤ ρ x
  size : ∀ x, ‖ρ x‖ ≤ N
  mass : letI := M.finiteIndex; (∫ x, ρ x) = 1
  support : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0

set_option maxHeartbeats 3600000

private theorem pairEstimate_uniform {B : ℝ} (hB : 1 ≤ B) (L N₀ : ℝ≥0) :
    letI := M.finiteIndex
    ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ ρ, M.MollifierBounds B L N₀ ρ →
      ∀ {r Q : ℕ} [NeZero r], 2 ≤ Q →
      (∀ q ∈ Icc 1 Q, q ∣ r) → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      ∀ (X Y : Finset (M.Point ℤ)) (f g : M.Point ℤ → ℂ),
        (∀ x ∉ X, f x = 0) → (∀ y ∉ Y, g y = 0) →
        let k := fun a : M.Point ℤ => M.sampledProfile t (fun x => (M.dilatedProfile Q ρ x : ℂ)) (fun _ => 1) a.coord
        let N := ‖WithLp.toLp 2 (fun x : X => f x.val)‖*‖WithLp.toLp 2 (fun y : Y => g y.val)‖
        ‖kernelPair X Y k f g‖ ≤ 2*N ∧
        ‖kernelPair X Y (fun a => k a*(∑ q ∈ Icc 1 Q, M.orderDelta q (M.reduceMod r a))) f g‖ ≤
          (3+8*(Fintype.card M.Index : ℝ))*N := by
  letI := M.finiteIndex
  obtain ⟨C₁,hC₁,hTranslation⟩ := M.sampledKernel_translation hB
  let n := Fintype.card M.Index
  let l := M.homogeneousDimension+d
  let A := (2*(B+1))^n
  let C : ℝ := 1+A*L+2*C₁*L
  let p := l+(n+6)+(n+1)
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hAL : 0 ≤ A*(L : ℝ) := mul_nonneg hA₀ L.property
  have hCL : 0 ≤ 2*C₁*(L : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hC₁) L.property
  have hC : 1 ≤ C := (le_add_of_nonneg_right hAL).trans (le_add_of_nonneg_right hCL)
  refine ⟨C,hC,p,?_⟩
  intro ρ hρ r Q _ hQ hDiv t ht X Y f g hf hg k N
  obtain ⟨_,hL,hP,_,hInt,hS⟩ := hρ
  let q : ℝ≥0 := Q
  have hqR : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ (q : ℝ)
    exact hqR
  let H := Q^(n+6)
  let U := M.latticeBox H
  let b := fun _ : M.Point ℤ => M.latticeBoxWeight H
  have hH : 0 < H := pow_pos (by omega) _
  have hHt : (H : ℝ) ≤ t := by
    have hle : (H : ℝ) ≤ (Q : ℝ)^p := by
      dsimp only [H]
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hqR (by dsimp only [p]; omega)
    exact hle.trans ((le_mul_of_one_le_left (by positivity) hC).trans ht)
  have ht₁ : 1 ≤ t := (by exact_mod_cast hH : (1 : ℝ) ≤ H).trans hHt
  have ht₀ := zero_lt_one.trans_le ht₁
  let Lq : ℝ≥0 := q^M.homogeneousDimension*(L*q^d)
  let F := M.dilatedProfile (Q : ℝ) ρ
  let Fc (x : M.Index → ℝ) : ℂ := F x
  have hLq : (Lq : ℝ) = (L : ℝ)*(Q : ℝ)^l := by
    simp only [Lq,q,l,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
    ring
  have hLip : LipschitzWith Lq F := M.dilatedProfile_lipschitz q hq ρ hL
  have hF : ∀ x, B < ‖x‖ → F x = 0 := M.dilatedProfile_zero_outside hqR (by linarith) ρ hS
  have hIntF : (∫ x, F x) = 1 :=
    (M.integral_dilatedProfile (zero_lt_one.trans_le hqR) ρ hL.continuous.measurable).trans hInt
  have hFc : LipschitzWith Lq Fc := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,show Fc x-Fc y = ((F x-F y : ℝ) : ℂ) by exact (Complex.ofReal_sub _ _).symm,Complex.norm_real]
    exact hLip.norm_sub_le x y
  have hA_le : A*L ≤ C := by dsimp only [C]; linarith only [hCL]
  have hM : (Lq : ℝ)/t*A ≤ 1 := by
    have hh : A*(Lq : ℝ) ≤ t := by
      rw [hLq,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hA_le (by positivity)).trans ?_
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hqR (by dsimp only [p]; omega)) (by linarith)).trans ht
    rwa [show (Lq : ℝ)/t*A = (A*Lq)/t by ring,div_le_one ht₀]
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  have hK : Summable (fun a => ‖k a‖) ∧ (∑' a, ‖k a‖) ≤ 2 := by
    have h := M.sampledPositiveProfile_l1 (by linarith : 0 ≤ B) F hLip hF
      (fun x => mul_nonneg (pow_nonneg (by linarith) _) (hP _)) hIntF ht₁
    refine ⟨e.summable_iff.mp h.1,?_⟩
    rw [← e.tsum_eq (fun a => ‖k a‖)]
    exact h.2.trans (by dsimp only [A] at hM; linarith)
  let ε : ℝ := (H : ℝ)/t
  have hε₀ : 0 ≤ ε := by positivity
  have hε₁ : ε ≤ 1 := (div_le_one ht₀).mpr hHt
  have hTranslate (a : M.Point ℤ) (ha : a ∈ U) (side : Bool) :
      Summable (fun x => ‖k (if side then a*x else x*a)-k x‖) ∧
      (∑' x, ‖k (if side then a*x else x*a)-k x‖) ≤ C₁*Lq*ε := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    exact hTranslation Fc hFc (fun x hx => by simp [Fc,hF x hx]) ht₁ hε₀ hε₁ _ side
      (M.scaledRealPoint_latticeBoxPoint_bound ht₁ z hz)
  have hErr := smoothedBoxKernel_error U b k (fun _ _ => by dsimp [b,latticeBoxWeight]; positivity)
    (M.latticeBoxWeight_sum hH) (fun a ha => leftInverseTranslation_l1 a k (hTranslate a ha true))
      (fun a ha => hTranslate a ha false)
  have hE : (Q : ℝ)^(n+1)*(C₁*(Lq : ℝ)*ε+C₁*Lq*ε) ≤ 1 := by
    have hTop : 2*C₁*(L : ℝ) ≤ C := by dsimp only [C]; linarith only [hAL]
    have he : (Q : ℝ)^(n+1)*(C₁*(Lq : ℝ)*ε+C₁*Lq*ε) = (2*C₁*L*(Q : ℝ)^p)/t := by
      rw [hLq]
      have hCast : (H : ℝ) = (Q : ℝ)^(n+6) := by dsimp only [H]; rw [Nat.cast_pow]
      dsimp only [ε]
      rw [hCast]
      simp only [p,pow_add]
      ring
    rw [he,div_le_one ht₀]
    exact (mul_le_mul_of_nonneg_right hTop (by positivity)).trans ht
  constructor
  · have h := kernelPair_bound_tsum X Y k f g hK.1
    exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK.2 (norm_nonneg _)) (norm_nonneg _))).trans_eq (by dsimp [N]; ring)
  · have h := M.auxBound_box hQ hDiv k hK X Y f g hf hg hErr
    have hC' := add_le_add (le_refl ((1+4*(n : ℝ))*2)) hE
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_)
    dsimp [N,n]
    ring

theorem cutoffNorm_uniform {R : ℝ} (hR : 1 ≤ R) (L N : ℝ≥0) :
    letI := M.finiteIndex
    ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ ρ, M.MollifierBounds R L N ρ →
      ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile Q ρ x : ℂ)
      ∀ {A A₀ : ℝ} (hk : M.latticeL1 (M.sampledProjectedCutoff t l Q) A)
        (hk₀ : M.latticeL1 (M.sampledProjectedCutoff t l 1) A₀),
      ‖M.countSampleOperator _ hk‖ ≤ 3+8*(Fintype.card M.Index : ℝ) ∧
        ‖M.countSampleOperator _ hk₀‖ ≤ 2 := by
  letI := M.finiteIndex
  obtain ⟨C,hC,p,h⟩ := M.pairEstimate_uniform hR L N
  refine ⟨C,hC,p,?_⟩
  intro ρ hρ Q hQ t ht l A A₀ hk hk₀
  let r := Q.factorial
  letI : NeZero r := ⟨(Nat.factorial_pos Q).ne'⟩
  have hd (s) (hs : s ∈ Finset.Icc 1 Q) : s ∣ r := Nat.dvd_factorial (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  have he (z : M.Point ℤ) : M.sampledProjectedCutoff t l Q z.coord =
      M.sampledProfile t l (fun _ => 1) z.coord*(∑ q ∈ Finset.Icc 1 Q, M.orderDelta q (M.reduceMod r z)) := by
    unfold sampledProjectedCutoff sampledProfile
    rw [mul_one]
    apply congrArg _
    refine Finset.sum_congr rfl fun q hq => ?_
    have hQ₀ := (Finset.mem_Icc.mp hq).1
    have hh := M.latticeOrderDelta_common hQ₀ (hd q hq) z.coord
    exact hh
  constructor
  · refine M.countSampleOperator_norm_fromWindows _ hk (by positivity) fun X Y f g hf hg => ?_
    have hp := (h ρ hρ hQ hd ht X Y f g hf hg).2
    simp_rw [he]
    exact hp.trans_eq (mul_assoc _ _ _).symm
  · refine M.countSampleOperator_norm_fromWindows _ hk₀ (by norm_num) fun X Y f g hf hg => ?_
    have hp := (h ρ hρ hQ hd ht X Y f g hf hg).1
    simp_rw [M.sampledProjectedCutoff_one]
    exact hp.trans_eq (mul_assoc _ _ _).symm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal ContDiff InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 3600000

private theorem smoothDifference_uniform {B R : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) (L₀ N₀ : ℝ≥0) :
    letI := M.finiteIndex
    ∃ D ≥ B, ∃ K : ℝ≥0, ∀ ρ, M.MollifierBounds R L₀ N₀ ρ →
      ∀ {Q : ℝ}, 1 ≤ Q → R ≤ Q →
      ∀ (f : (M.Index → ℝ) → ℂ) (L N : ℝ≥0), LipschitzWith L f →
      (∀ x, ‖f x‖ ≤ N) → (∀ x, B < ‖x‖ → f x = 0) →
        ∀ x, let E := (∫ y, M.profileConvolutionIntegrand f (fun a => (M.dilatedProfile Q ρ a : ℂ)) ⟨x⟩ y)-f x
        ‖E‖ ≤ K*L*(R/Q) ∧ (D < ‖x‖ → E = 0) := by
  letI := M.finiteIndex
  obtain ⟨D,hD,K,hK⟩ := M.localSmoothDifference_bounds hB
  refine ⟨D,hD,K,?_⟩
  intro ρ h Q hQ hRQ f L N hf hN hS x E
  obtain ⟨hρ,_,hρ₀,_,hρM,hρS⟩ := h
  let p := M.dilatedProfile Q ρ
  let μ := volume.withDensity fun a => ENNReal.ofReal (p a)
  obtain ⟨hProb,hSupp⟩ := M.dilatedProfile_probability hQ hR ρ hρ hρ₀ hρS hρM
  letI : IsProbabilityMeasure μ := hProb
  have hNeg : Measurable (Neg.neg : (M.Index → ℝ) → (M.Index → ℝ)) := measurable_neg
  let ν := μ.map Neg.neg
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map Neg.neg))
  have hν : ∀ᵐ a ∂ν, ‖a‖ ≤ R/Q := (ae_map_iff hNeg.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    (hSupp.mono fun a ha => by simpa only [norm_neg] using ha)
  have hK' := hK ν (div_nonneg hR (by linarith)) ((div_le_one (by linarith : 0 < Q)).mpr hRQ) hν f L hf hS true x
  have hfp : Measurable (fun a : M.Index → ℝ => f (M.realRightTranslation ⟨x⟩ a)) :=
    hf.continuous.measurable.comp (M.realRightTranslation_preserves ⟨x⟩).measurable
  have hInt : Integrable (fun a : M.Index → ℝ => f (M.realRightTranslation ⟨x⟩ a)) ν :=
    (integrable_const (N : ℝ)).mono' hfp.aestronglyMeasurable (Eventually.of_forall fun a => hN _)
  have hEq : E = M.localSmoothDifference ν f true x := by
    change (∫ y, M.profileConvolutionIntegrand f (fun a => (p a : ℂ)) ⟨x⟩ y)-f x =
      ∫ a, f (M.realRightTranslation ⟨x⟩ a)-f x ∂ν
    rw [integral_sub hInt (integrable_const _),integral_const,probReal_univ,one_smul,
      M.profileConvolve_density_eq f p hf.continuous.measurable (M.dilatedProfile_contDiff Q ρ hρ).continuous.measurable
        (fun y => mul_nonneg (pow_nonneg (by linarith) _) (hρ₀ _))]
    rw [integral_map hNeg.aemeasurable hfp.aestronglyMeasurable]
  rw [hEq]
  exact hK'

private theorem profileSmoothing_uniform {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (w : List (SignedLetter n))
    (f : (M.Index → ℝ) → ℂ) (Lf Lρ Nf Nρ : ℝ≥0)
    (hf : letI := M.finiteIndex; LipschitzWith Lf f)
    (hNf : letI := M.finiteIndex; ∀ x, ‖f x‖ ≤ Nf)
    (hfS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → f x = 0)
    (P : ℕ → ℝ≥0) {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hWord : ∀ r : ℕ, 0 < r → ∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm w r z‖ ≤ P r)
    (hSum : ∀ Q : ℕ, (∑ r ∈ Icc 1 Q, (P r : ℝ)) ≤ P₀) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∃ p : ℕ, ∀ ρ, M.MollifierBounds R Lρ Nρ ρ →
      ∀ {Q S U : ℕ}, 2 ≤ Q → S ≤ Q → Q ≤ U → U ≤ 2*Q → R ≤ (Q : ℝ) →
      ∀ {t : ℝ}, (Q : ℝ)^p ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile U ρ x : ℂ)
      M.latticeL1 (fun z => M.indexedSampleConvolution (fun a => ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r a)
        (M.sampledProjectedCutoff t l S) ⟨z⟩-(∑ s ∈ Icc 1 S, M.liftedWordOrderSample w f t s z)) (C/(Q : ℝ)) := by
  letI := M.finiteIndex
  obtain ⟨_,_,K,C,hC,hDef⟩ := M.indexedSampleConvolution_defect hR
  obtain ⟨D,hD,J,hReal⟩ := M.smoothDifference_uniform hR (zero_le_one.trans hR) Lρ Nρ
  let m := Fintype.card M.Index
  let e := M.homogeneousDimension+d
  let E : ℝ := (Nρ : ℝ)*Lf+(Nf : ℝ)*Lρ*K
  let H : ℝ := (2*D+1)^m*((J : ℝ)*Lf*R)*P₀
  let G : ℝ := C*P₀*E*(2 : ℝ)^e
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hD₀ : 0 ≤ D := hR₀.trans hD
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let p := e+m+4
  refine ⟨G+H,add_nonneg hG hH,p,?_⟩
  intro ρ hρ Q S U hQ hSQ hQU hU hRQ t ht l
  have hρL := hρ.lip
  have hNρ := hρ.size
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQU' : (Q : ℝ) ≤ U := by exact_mod_cast hQU
  have hU₁ := hQ₁.trans hQU'
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  have htQ : (Q : ℝ)^2 ≤ t := (pow_le_pow_right₀ hQ₁ (by dsimp [p]; omega)).trans ht
  have hU' : (U : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hU
  let u : ℝ≥0 := U
  have hu : 1 ≤ u := hU₁
  let Ll : ℝ≥0 := u^M.homogeneousDimension*(Lρ*u^d)
  let Nl : ℝ≥0 := u^M.homogeneousDimension*Nρ
  have hL : LipschitzWith Ll l := by
    have h := M.dilatedProfile_lipschitz u hu ρ hρL
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,show l x-l y = ((M.dilatedProfile U ρ x-M.dilatedProfile U ρ y : ℝ) : ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real]
    exact h.norm_sub_le x y
  have hN (x) : ‖l x‖ ≤ Nl := by
    change ‖(M.dilatedProfile U ρ x : ℂ)‖ ≤ _
    rw [Complex.norm_real,dilatedProfile,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hNρ _) (by positivity)
  have hS (x) (hx : R < ‖x‖) : f x = 0 ∧ l x = 0 := by
    refine ⟨hfS x hx,?_⟩
    change (M.dilatedProfile U ρ x : ℂ) = 0
    rw [M.dilatedProfile_zero_outside hU₁ (by linarith) ρ (fun y hy => hρ.support y hy) x hx,Complex.ofReal_zero]
  let A : ℝ := (J : ℝ)*Lf*(R/(U : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hReal' := hReal ρ hρ hU₁ (hRQ.trans hQU') f Lf Nf hf hNf (fun x hx => hfS x hx)
  have h := hDef w f l Lf Ll Nf Nl P hf hL hNf hN hS hWord hSQ ht₁ htQ hD₀ hA hReal'
  refine M.latticeL1_mono h ?_
  have hQN : 0 < (Q : ℝ) := zero_lt_one.trans_le hQ₁
  have hLscale : ((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ) ≤ E*(2*(Q : ℝ))^e := by
    calc
      _ ≤ E*(U : ℝ)^e := by
        simp only [Nl,Ll,E,e,u,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
        have hpow : (U : ℝ)^M.homogeneousDimension ≤ (U : ℝ)^M.homogeneousDimension*(U : ℝ)^d :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU₁)
        nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Nρ : ℝ)*Lf by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU' _) hE
  have hSmall : (C*(∑ r ∈ Icc 1 Q, (P r : ℝ)))*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(Q : ℝ)^(m+3)/t ≤ G/Q := by
    calc
      _ ≤ (C*P₀)*(E*(2*(Q : ℝ))^e)*(Q : ℝ)^(m+3)/t := by gcongr; exact hSum Q
      _ = G*(Q : ℝ)^(e+(m+3))/t := by simp only [G,mul_pow,pow_add]; ring
      _ ≤ G*(Q : ℝ)^(e+(m+3))/(Q : ℝ)^p := div_le_div_of_nonneg_left (by positivity) (by positivity) ht
      _ = _ := by
        have hExp : p = e+(m+3)+1 := by dsimp [p]; omega
        rw [hExp,pow_succ]
        field_simp
  have hRealSmall : (2*D+1)^m*A*(∑ s ∈ Icc 1 S, (P s : ℝ)) ≤ H/Q := by
    have hRatio : R/(U : ℝ) ≤ R/(Q : ℝ) := div_le_div_of_nonneg_left (by linarith) hQN hQU'
    calc
      _ ≤ (2*D+1)^m*((J : ℝ)*Lf*(R/(Q : ℝ)))*P₀ := by dsimp only [A]; gcongr; exact hSum S
      _ = _ := by dsimp only [H]; ring
  exact (add_le_add hSmall hRealSmall).trans_eq (add_div _ _ _).symm

private theorem cutoffMass_uniform {R : ℝ} (hR : 1 ≤ R) (L N : ℝ≥0) :
    letI := M.finiteIndex
    ∃ C ≥ (1 : ℝ), ∀ ρ, M.MollifierBounds R L N ρ →
      ∀ {U S : ℕ}, 1 ≤ U → ∀ {t : ℝ}, C*(U : ℝ)^(M.homogeneousDimension+d) ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile U ρ x : ℂ)
      M.latticeL1 (M.sampledProjectedCutoff t l S) ((S : ℝ)^(Fintype.card M.Index+1)*2) := by
  letI := M.finiteIndex
  let A := (2*(R+1))^Fintype.card M.Index
  let C : ℝ := 1+A*L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hA L.property)
  refine ⟨C,hC,?_⟩
  intro ρ h U S hU t ht l
  obtain ⟨_,hL,hρ,_,hM,hS⟩ := h
  let u : ℝ≥0 := U
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hu : 1 ≤ u := hU'
  have ht₁ : 1 ≤ t := (one_le_pow₀ hU').trans ((le_mul_of_one_le_left (by positivity) hC).trans ht)
  let f := M.dilatedProfile (U : ℝ) ρ
  let Lq : ℝ≥0 := u^M.homogeneousDimension*(L*u^d)
  have hLip : LipschitzWith Lq f := M.dilatedProfile_lipschitz u hu ρ hL
  have hZero : ∀ x, R < ‖x‖ → f x = 0 := M.dilatedProfile_zero_outside hU' (by linarith) ρ hS
  have hInt : (∫ x, f x) = 1 :=
    (M.integral_dilatedProfile (zero_lt_one.trans_le hU') ρ hL.continuous.measurable).trans hM
  obtain ⟨hSummable,hBound⟩ := M.sampledPositiveProfile_l1 (by linarith : 0 ≤ R) f hLip hZero
    (fun x => mul_nonneg (pow_nonneg (by positivity) _) (hρ _)) hInt ht₁
  have hLq : (Lq : ℝ) = (L : ℝ)*(U : ℝ)^(M.homogeneousDimension+d) := by
    simp only [Lq,u,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]; ring
  have hTop : A*(Lq : ℝ) ≤ t := by
    rw [hLq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show A*(L : ℝ) ≤ C by dsimp [C]; linarith) (by positivity)).trans ht
  have hSmall : (Lq : ℝ)/t*A ≤ 1 := by
    rw [show (Lq : ℝ)/t*A = (A*Lq)/t by ring,div_le_one (zero_lt_one.trans_le ht₁)]
    exact hTop
  apply M.sampledProjectedCutoff_l1
  exact ⟨hSummable,hBound.trans (by change 1+(Lq : ℝ)/t*A ≤ 2; linarith)⟩

theorem poweredDefect_uniform [M.AxisLaws] [M.BracketLaws]
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (Lρ Nρ : ℝ≥0) (Rρ : ℝ) :
    letI := M.finiteIndex
    ∃ (m n : ℕ) (he : 4*m = n+1), (∃ j : ℕ, m = 2^j) ∧
      ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ ρ, M.MollifierBounds Rρ Lρ Nρ ρ →
      ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
      let k := fun z : M.Index → ℤ => M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩
      let s (u j : ℕ) := M.sampledProjectedCutoff t (fun x => (M.dilatedProfile u ρ x : ℂ)) j
      M.latticeL1 k 1 ∧ M.latticeL1 (s Q Q) ((Q : ℝ)^(Fintype.card M.Index+1)*2) ∧
      M.latticeL1 (s Q 1) 2 ∧ M.latticeL1 (s (2*Q) 1) 2 ∧
      M.latticeL1 (fun z => k z-M.indexedSampleConvolution k (s Q Q) ⟨z⟩) (C/(Q : ℝ)) ∧
      M.latticeL1 (fun z => M.indexedSampleConvolution k (s (2*Q) 1) ⟨z⟩-
        M.indexedSampleConvolution k (s Q 1) ⟨z⟩) (C/(Q : ℝ)) := by
  letI := M.finiteIndex
  let h := Fintype.card M.Index
  let a := h+2
  obtain ⟨m,n,he,hm,hSmooth,hCompact,⟨A,hA,hDecay⟩,E,hE,hApprox⟩ :=
    M.poweredApproximation_kernel_exponent a ψ hψd hψ h0 hB hψS
  let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
  let f := M.wordDensity w (horizontalWeight ψ (n+1))
  have hfC : HasCompactSupport f := hCompact
  have hfD : ContDiff ℝ 1 f := hSmooth
  obtain ⟨R₀,hR₀⟩ := hfC.isCompact.isBounded.exists_norm_le
  let R := max 1 (max Rρ R₀)
  have hR : 1 ≤ R := le_max_left _ _
  have hS (x : M.Index → ℝ) (hx : R < ‖x‖) : f x = 0 := by
    by_contra hn
    exact hx.not_ge ((hR₀ x (subset_tsupport _ hn)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Lf,hfL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfC hfD one_ne_zero
  obtain ⟨N,hN⟩ := hfC.exists_bound_of_continuous hfD.continuous
  let Nf : ℝ≥0 := ⟨max N 0,le_max_right _ _⟩
  have hfN (x) : ‖f x‖ ≤ Nf := (hN x).trans (le_max_left _ _)
  let P (r : ℕ) : ℝ≥0 := ⟨A/(r : ℝ)^a,by positivity⟩
  have hPsum : Summable fun r : ℕ => (P r : ℝ) := by
    have hS' := (Real.summable_nat_pow_inv (p := a)).mpr (by dsimp [a]; omega)
    change Summable fun r : ℕ => A/(r : ℝ)^a
    simpa only [div_eq_mul_inv] using hS'.mul_left A
  let P₀ := ∑' r : ℕ, (P r : ℝ)
  have hP₀ : 0 ≤ P₀ := tsum_nonneg fun r => (P r).property
  obtain ⟨C₁,hC₁,p₁,hSmoothCutoff⟩ := M.profileSmoothing_uniform hR w f Lf Lρ Nf Nρ hfL hfN hS P hP₀ (fun _ hr z => hDecay hr z)
    (fun Q => hPsum.sum_le_tsum (Icc 1 Q) fun r _ => (P r).property)
  obtain ⟨C₂,hC₂,hMass⟩ := M.cutoffMass_uniform hR Lρ Nρ
  let b := M.homogeneousDimension+d
  let p := max (max 4 a) (max p₁ b)
  let C := max (max (1 : ℝ) (C₂*2^b)) (max (max (3*E+C₁) (4*E+2*C₁)) (R*(1+2*R^(h+1)+4)))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨m,n,he,hm,C,hC,p,?_⟩
  intro ρ hρ Q hQ t ht _ k s
  have hρ' : M.MollifierBounds R Lρ Nρ ρ := { hρ with
    support := fun x hx => hρ.support x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx) }
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have ht_p : (Q : ℝ)^p ≤ t := ((le_mul_of_one_le_left (by positivity) hC)).trans ht
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht_p
  have hSample := sampledHorizontalMass_pos ψ hB (zero_le_one.trans ht₁) hψ h0
  have hk : M.latticeL1 k 1 := by
    obtain ⟨hs,heq⟩ := M.normalizedHorizontalWordFiber_norm_sum w ψ hψ hSample
    exact ⟨hs,heq.le⟩
  have hMassScale (u : ℕ) (hu : u ≤ 2*Q) : C₂*(u : ℝ)^b ≤ t := by
    have hu' : (u : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hu
    calc
      _ ≤ C₂*(2*(Q : ℝ))^b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' _) (by linarith)
      _ = C₂*2^b*(Q : ℝ)^b := by rw [mul_pow,mul_assoc]
      _ ≤ C*(Q : ℝ)^p := mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (pow_le_pow_right₀ hQ₁ ((le_max_right _ _).trans (le_max_right _ _))) (by positivity) (by linarith)
      _ ≤ _ := ht
  have hσ : M.latticeL1 (s Q Q) ((Q : ℝ)^(h+1)*2) :=
    hMass ρ hρ' (by omega) (hMassScale Q (by omega))
  have hσ₁ : M.latticeL1 (s Q 1) 2 := by
    simpa only [Nat.cast_one,one_pow,one_mul] using hMass ρ hρ' (S := 1) (by omega : 1 ≤ Q) (hMassScale Q (by omega))
  have hσ₂ : M.latticeL1 (s (2*Q) 1) 2 := by
    simpa only [Nat.cast_one,one_pow,one_mul] using hMass ρ hρ' (S := 1) (by omega : 1 ≤ 2*Q) (hMassScale (2*Q) le_rfl)
  refine ⟨hk,hσ,hσ₁,hσ₂,?_⟩
  by_cases hRQ : R ≤ (Q : ℝ)
  · let v (z : M.Index → ℤ) := ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r z
    let W (z : M.Index → ℤ) := ∑ r ∈ Icc 1 1, M.liftedWordOrderSample w f t r z
    let error := E/(Q : ℝ)^a
    have hErr : M.latticeL1 (fun z => k z-v z) error := by
      have h' := hApprox hQ ((pow_le_pow_right₀ hQ₁ (le_max_left _ _)).trans ht_p)
      simpa only [latticeL1,M.liftedWordDensity_eq_sum,w,f,k,v,error] using h'
    have hv : M.latticeL1 v (1+error) := by
      simpa only [sub_sub_cancel] using M.latticeL1_sub hk hErr
    have hError₀ : 0 ≤ error := by dsimp [error]; positivity
    have hk' := M.latticeL1_mono hk (le_add_of_nonneg_right hError₀)
    have ht_smooth : (Q : ℝ)^p₁ ≤ t := (pow_le_pow_right₀ hQ₁
      ((le_max_left _ _).trans (le_max_right _ _))).trans ht_p
    obtain ⟨h₁,h₂⟩ := M.scaledKernelDefects (by omega : 1 ≤ Q) hE k v W (s Q Q) (s Q 1) (s (2*Q) 1)
      hk' hv hσ hσ₁ hσ₂ hErr (hSmoothCutoff ρ hρ' hQ le_rfl le_rfl (by omega) hRQ ht_smooth)
      (hSmoothCutoff ρ hρ' hQ (by omega) le_rfl (by omega) hRQ ht_smooth)
      (hSmoothCutoff ρ hρ' hQ (by omega) (by omega) le_rfl hRQ ht_smooth)
    exact ⟨M.latticeL1_mono h₁ (div_le_div_of_nonneg_right ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity)),
      M.latticeL1_mono h₂ (div_le_div_of_nonneg_right ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))⟩
  · have hQR : (Q : ℝ) ≤ R := le_of_not_ge hRQ
    have hTop : R*(1+2*R^(h+1)+4) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hLimit : 1+2*R^(h+1)+4 ≤ C/(Q : ℝ) := by
      rw [le_div_iff₀ (zero_lt_one.trans_le hQ₁)]
      exact (mul_le_mul_of_nonneg_left hQR (by positivity)).trans (by rwa [mul_comm])
    have hS₀ := (M.indexedSampleConvolution_l1 k (s Q Q) hk hσ).1
    have hS₁ := (M.indexedSampleConvolution_l1 k (s Q 1) hk hσ₁).1
    have hS₂ := (M.indexedSampleConvolution_l1 k (s (2*Q) 1) hk hσ₂).1
    refine ⟨M.latticeL1_mono (M.latticeL1_sub hk hS₀) ?_, M.latticeL1_mono (M.latticeL1_sub hS₂ hS₁) ?_⟩
    · refine le_trans ?_ hLimit
      simp only [one_mul,mul_comm (2 : ℝ) ((Q : ℝ)^(h+1))]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQR (h+1)) (by norm_num : (0 : ℝ) ≤ 2)]
    · exact le_trans (by simp only [one_mul]; linarith [pow_nonneg (zero_le_one.trans hR) (h+1)]) hLimit

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal ContDiff InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 3600000

variable [M.AxisLaws] [M.BracketLaws]

private theorem liftError_uniform {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hψS : ∀ x, B < |x| → ψ x = 0)
    (L N : ℝ≥0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∃ p : ℕ, ∀ ρ, M.MollifierBounds R L N ρ →
      ∀ {Q S U : ℕ}, 2 ≤ Q → S ≤ Q → Q ≤ U → U ≤ 2*Q →
      ∀ {t : ℝ}, (Q : ℝ)^p ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile U ρ x : ℂ)
      M.latticeL1 (fun z => M.indexedSampleConvolution (M.horizontalStepKernel ψ B t)
        (M.sampledProjectedCutoff t l S) ⟨z⟩-M.horizontalLiftSum ψ l t S z) (C/(Q : ℝ)) := by
  let := M.finiteIndex
  obtain ⟨C,hC,hApprox⟩ := M.horizontalProjectionApprox_kernel hB hR ψ hd hψ h0 hψS
  let n := Fintype.card M.Index
  let e := M.homogeneousDimension+d
  let p := e+n+3
  let A := C*((N+L : ℝ≥0) : ℝ)*(2 : ℝ)^e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,p,?_⟩
  intro ρ H Q S U hQ hSQ hQU hU t ht l
  obtain ⟨_,hL,_,hN,_,hρS⟩ := H
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hU₁ : (1 : ℝ) ≤ U := hQ₁.trans (by exact_mod_cast hQU)
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  have htQ : (Q : ℝ) ≤ t := by
    have hp : 1 ≤ p := by dsimp [p]; omega
    exact (by simpa using pow_le_pow_right₀ hQ₁ hp : (Q : ℝ) ≤ (Q : ℝ)^p).trans ht
  let u : ℝ≥0 := U
  have hu : 1 ≤ u := hU₁
  let Lu : ℝ≥0 := u^M.homogeneousDimension*(L*u^d)
  let Nu : ℝ≥0 := u^M.homogeneousDimension*N
  have hLip : LipschitzWith Lu l := by
    have h := M.dilatedProfile_lipschitz u hu ρ hL
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,show l x-l y = ((M.dilatedProfile U ρ x-M.dilatedProfile U ρ y : ℝ) : ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real]
    exact h.norm_sub_le x y
  have hNu (x) : ‖l x‖ ≤ Nu := by
    change ‖(M.dilatedProfile U ρ x : ℂ)‖ ≤ _
    rw [Complex.norm_real,dilatedProfile,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hN _) (by positivity)
  have hSupp (x) (hx : R < ‖x‖) : l x = 0 := by
    change (M.dilatedProfile U ρ x : ℂ) = 0
    rw [M.dilatedProfile_zero_outside hU₁ (by linarith) ρ hρS x hx,Complex.ofReal_zero]
  have h := hApprox l Lu Nu hLip hNu hSupp ht₁ ((by exact_mod_cast hSQ : (S : ℝ) ≤ Q).trans htQ)
  refine M.latticeL1_mono h ?_
  have hU' : (U : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hU
  have hScale : ((Nu+Lu : ℝ≥0) : ℝ) ≤ ((N+L : ℝ≥0) : ℝ)*(2*(Q : ℝ))^e := by
    calc
      _ ≤ ((N+L : ℝ≥0) : ℝ)*(U : ℝ)^e := by
        simp only [Nu,Lu,u,e,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
        have hPow : (U : ℝ)^M.homogeneousDimension ≤ (U : ℝ)^M.homogeneousDimension*(U : ℝ)^d :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU₁)
        calc
          _ ≤ ((U : ℝ)^M.homogeneousDimension*(U : ℝ)^d)*(N : ℝ)+
              (U : ℝ)^M.homogeneousDimension*((L : ℝ)*(U : ℝ)^d) :=
            add_le_add (mul_le_mul_of_nonneg_right hPow N.property) le_rfl
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU' _) (by positivity)
  calc
    _ ≤ C*(((N+L : ℝ≥0) : ℝ)*(2*(Q : ℝ))^e)*(Q : ℝ)^(n+2)/t := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hScale hC) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hSQ) _)
        (by positivity) (by positivity)) (by positivity)
    _ = A*(Q : ℝ)^(e+(n+2))/t := by simp only [A,mul_pow,pow_add]; ring
    _ ≤ A*(Q : ℝ)^(e+(n+2))/(Q : ℝ)^p :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht
    _ = _ := by
      rw [show p = e+(n+2)+1 by dsimp [p]; omega,pow_succ]
      field_simp

theorem horizontalApproximation_uniform
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (L N : ℝ≥0) {R : ℝ} (hR : 1 ≤ R) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ∃ m : ℕ, 0 < m ∧ ∃ C ≥ (1 : ℝ), ∃ p : ℕ,
    ∀ ρ, M.MollifierBounds R L N ρ → ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let l (u : ℕ) (x : M.Index → ℝ) := (M.dilatedProfile u ρ x : ℂ)
      ∃ T A Φ₁ Φ₂ : M.LatticeL2 →L[ℂ] M.LatticeL2,
        (∀ f x, T f x = M.sampledHorizontalAverage ψ B t f x) ∧
        (∀ f x, A f x = leftSample Measure.count (fun a : M.Point ℤ => M.horizontalLiftSum ψ (l Q) t Q a.coord) f x) ∧
        (∀ f x, Φ₁ f x = leftSample Measure.count
          (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l Q)) (fun _ => 1) a.coord) f x) ∧
        (∀ f x, Φ₂ f x = leftSample Measure.count
          (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l (2*Q))) (fun _ => 1) a.coord) f x) ∧
        ‖T-A‖+‖Φ₂-Φ₁‖ ≤ C*(Q : ℝ)^(-(1/((2*m : ℕ) : ℝ))) := by
  let := M.finiteIndex
  let : MeasurableSpace (M.Point ℤ) := ⊤
  obtain ⟨m,n,he,⟨j,hj⟩,C₀,hC₀,p₀,hPower⟩ :=
    M.poweredDefect_uniform ψ hψd hψ h0 hB hψS L N R
  obtain ⟨C₁,hC₁,p₁,hAux⟩ := M.cutoffNorm_uniform hR L N
  obtain ⟨C₂,hC₂,p₂,hLift⟩ := M.liftError_uniform hB hR ψ hψd hψ h0 hψS L N
  let D : ℝ := 3+8*(Fintype.card M.Index : ℝ)
  let a : ℝ := 1/((2*m : ℕ) : ℝ)
  let V : ℝ := 2*(C₀*(1+2*D)^(2*m-1))^a+3*C₂
  let C : ℝ := max (max C₀ C₁) (max 1 V)
  let p := max p₀ (max p₁ p₂)
  have hm : 0 < m := by rw [hj]; positivity
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁C : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hVC : V ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m,hm,C,hC,p,?_⟩
  intro ρ hρ Q hQ t ht l
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hCpow {C' : ℝ} {r : ℕ} (hC' : C' ≤ C) (hr : r ≤ p) : C'*(Q : ℝ)^r ≤ t :=
    (mul_le_mul hC' (pow_le_pow_right₀ hQ₁ hr) (by positivity) (by linarith)).trans ht
  have ht₀ : 0 ≤ t := (mul_nonneg (by linarith : 0 ≤ C) (by positivity : 0 ≤ (Q : ℝ)^p)).trans ht
  obtain ⟨hWord,hσ,hσ₁,hσ₂,hE₁,hE₂⟩ := hPower ρ hρ hQ (hCpow hC₀C (le_max_left _ _))
  let k := M.horizontalStepKernel ψ B t
  let σ := M.sampledProjectedCutoff t (l Q) Q
  let σ₁ := M.sampledProjectedCutoff t (l Q) 1
  let σ₂ := M.sampledProjectedCutoff t (l (2*Q)) 1
  have hk := M.horizontalStepKernel_l1 ψ hB ht₀ hψ h0
  let T := M.countSampleOperator k hk
  let S := M.countSampleOperator σ hσ
  let U₁ := M.countSampleOperator σ₁ hσ₁
  let U₂ := M.countSampleOperator σ₂ hσ₂
  let A₀ := M.horizontalLiftSum ψ (l Q) t Q
  let F₁ := M.horizontalLiftSum ψ (l Q) t 1
  let F₂ := M.horizontalLiftSum ψ (l (2*Q)) t 1
  have ht₂ : (Q : ℝ)^p₂ ≤ t := by
    simpa only [one_mul] using hCpow hC ((le_max_right _ _).trans (le_max_right _ _))
  have hA := hLift ρ hρ (S := Q) (U := Q) hQ le_rfl le_rfl (by omega) ht₂
  have hF₁ := hLift ρ hρ (S := 1) (U := Q) hQ (by omega) le_rfl (by omega) ht₂
  have hF₂ := hLift ρ hρ (S := 1) (U := 2*Q) hQ (by omega) (by omega) le_rfl ht₂
  change M.latticeL1 (fun z => M.indexedSampleConvolution k σ ⟨z⟩-A₀ z) (C₂/(Q : ℝ)) at hA
  change M.latticeL1 (fun z => M.indexedSampleConvolution k σ₁ ⟨z⟩-F₁ z) (C₂/(Q : ℝ)) at hF₁
  change M.latticeL1 (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-F₂ z) (C₂/(Q : ℝ)) at hF₂
  have hA₀ : M.latticeL1 A₀ (1*((Q : ℝ)^(Fintype.card M.Index+1)*2)+C₂/(Q : ℝ)) := by
    simpa only [sub_sub_cancel] using (M.latticeL1_sub (M.indexedSampleConvolution_l1 k σ hk hσ).1 hA)
  have hF₁' : M.latticeL1 F₁ (1*2+C₂/(Q : ℝ)) := by
    simpa only [sub_sub_cancel] using (M.latticeL1_sub (M.indexedSampleConvolution_l1 k σ₁ hk hσ₁).1 hF₁)
  have hF₂' : M.latticeL1 F₂ (1*2+C₂/(Q : ℝ)) := by
    simpa only [sub_sub_cancel] using (M.latticeL1_sub (M.indexedSampleConvolution_l1 k σ₂ hk hσ₂).1 hF₂)
  let A := M.countSampleOperator A₀ hA₀
  let Φ₁ := M.countSampleOperator F₁ hF₁'
  let Φ₂ := M.countSampleOperator F₂ hF₂'
  refine ⟨T,A,Φ₁,Φ₂,M.horizontalStepKernel_apply ψ hB ht₀ hψ h0,?_⟩
  refine ⟨M.countSampleOperator_apply A₀ hA₀,?_,?_,?_⟩
  · intro f x
    rw [show Φ₁ = M.countSampleOperator F₁ hF₁' from rfl,M.countSampleOperator_apply]
    simp only [F₁,M.horizontalLiftSum_one]
  · intro f x
    rw [show Φ₂ = M.countSampleOperator F₂ hF₂' from rfl,M.countSampleOperator_apply]
    simp only [F₂,M.horizontalLiftSum_one]
  · obtain ⟨hS,hU₁⟩ := hAux ρ hρ hQ (hCpow hC₁C ((le_max_left _ _).trans (le_max_right _ _))) hσ hσ₁
    have hD₂ : 2 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card M.Index)]
    have hU₂ : ‖U₂‖ ≤ D := (M.countSampleOperator_norm σ₂ hσ₂).trans hD₂
    have hU₁' : ‖U₁‖ ≤ D := hU₁.trans hD₂
    obtain ⟨hp₁,hp₂⟩ := M.horizontalPowerDefects_norm he ψ hB ht₀ hψ h0 σ σ₁ σ₂ hσ hσ₁ hσ₂ hWord hE₁ hE₂
    have hTSA : ‖T ∘L S-A‖ ≤ C₂/(Q : ℝ) := by
      dsimp only [T,S,A]
      rw [M.countSampleOperator_comp k σ hk hσ,M.countSampleOperator_sub _ _
        (M.indexedSampleConvolution_l1 k σ hk hσ).1 hA₀ hA]
      exact M.countSampleOperator_norm _ hA
    have hTU₁ : ‖T ∘L U₁-Φ₁‖ ≤ C₂/(Q : ℝ) := by
      dsimp only [T,U₁,Φ₁]
      rw [M.countSampleOperator_comp k σ₁ hk hσ₁,M.countSampleOperator_sub _ _
        (M.indexedSampleConvolution_l1 k σ₁ hk hσ₁).1 hF₁' hF₁]
      exact M.countSampleOperator_norm _ hF₁
    have hTU₂ : ‖T ∘L U₂-Φ₂‖ ≤ C₂/(Q : ℝ) := by
      dsimp only [T,U₂,Φ₂]
      rw [M.countSampleOperator_comp k σ₂ hk hσ₂,M.countSampleOperator_sub _ _
        (M.indexedSampleConvolution_l1 k σ₂ hk hσ₂).1 hF₂' hF₂]
      exact M.countSampleOperator_norm _ hF₂
    rw [hj] at hp₁ hp₂
    have hRaw := horizontalApproximation_of_operators T S U₁ U₂ A Φ₁ Φ₂ j hS hU₁' hU₂ hp₁ hp₂ hTSA hTU₁ hTU₂
    rw [← hj] at hRaw
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have ha₀ : 0 ≤ a := by dsimp [a]; positivity
    have ha₁ : a ≤ 1 := by
      dsimp only [a]
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (show 1 ≤ 2*m by omega)
    have hFactor : ((C₀/(Q : ℝ))*(1+2*D)^(2*m-1))^a = (C₀*(1+2*D)^(2*m-1))^a*(Q : ℝ)^(-a) := by
      rw [show C₀/(Q : ℝ)*(1+2*D)^(2*m-1) = (C₀*(1+2*D)^(2*m-1))/(Q : ℝ) by ring,
        Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ (Q : ℝ)),div_eq_mul_inv]
    change ‖T-A‖+‖Φ₂-Φ₁‖ ≤ 2*((C₀/(Q : ℝ))*(1+2*D)^(2*m-1))^a+3*(C₂/(Q : ℝ)) at hRaw
    rw [hFactor] at hRaw
    have hTail : (Q : ℝ)⁻¹ ≤ (Q : ℝ)^(-a) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hQ₁ (neg_le_neg ha₁)
    refine hRaw.trans ?_
    calc
      _ ≤ 2*((C₀*(1+2*D)^(2*m-1))^a*(Q : ℝ)^(-a))+3*(C₂*(Q : ℝ)^(-a)) := by
        rw [div_eq_mul_inv]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTail hC₂) (by norm_num))
      _ = V*(Q : ℝ)^(-a) := by dsimp only [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hVC (Real.rpow_nonneg hQ₀.le _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal ContDiff InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 3600000

theorem dilatedProfile_compose (s u : ℝ) (ρ : (M.Index → ℝ) → ℝ) :
    M.dilatedProfile s (M.dilatedProfile u ρ) = M.dilatedProfile (s*u) ρ := by
  have h (x : M.Index → ℝ) :
      M.weightedDilation u (M.weightedDilation s x) = M.weightedDilation (s*u) x := by
    funext i
    simp only [weightedDilation,mul_pow]
    ring
  funext x
  rw [dilatedProfile,dilatedProfile,h,dilatedProfile,mul_pow,mul_assoc]

theorem mollifier_rescale {R : ℝ} (hR : 1 ≤ R) {L N : ℝ≥0} {ρ : (M.Index → ℝ) → ℝ}
    (h : M.MollifierBounds R L N ρ) {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
    M.MollifierBounds R (2^M.homogeneousDimension*(L*2^d)) (2^M.homogeneousDimension*N)
      (M.dilatedProfile u ρ) := by
  let := M.finiteIndex
  have h₀ := zero_lt_one.trans_le hu
  refine ⟨M.dilatedProfile_contDiff _ _ h.smooth,?_,
    fun x => mul_nonneg (pow_nonneg h₀.le _) (h.pos _),?_,
    (M.integral_dilatedProfile h₀ ρ h.lip.continuous.measurable).trans h.mass,
    M.dilatedProfile_zero_outside hu (zero_le_one.trans hR) ρ h.support⟩
  · let v : ℝ≥0 := ⟨u,h₀.le⟩
    have hv : 1 ≤ v := hu
    have hv' : v ≤ 2 := by exact_mod_cast (show (v:ℝ) ≤ 2 from hu')
    refine (M.dilatedProfile_lipschitz v hv ρ h.lip).weaken ?_
    gcongr
  · intro x
    rw [dilatedProfile,norm_mul,Real.norm_of_nonneg (by positivity),NNReal.coe_mul,
      NNReal.coe_pow,NNReal.coe_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ h₀.le hu' _) (h.size _) (norm_nonneg _) (by positivity)

variable [M.AxisLaws] [M.BracketLaws]

def horizontalRealProfile (ψ : ℝ → ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q : ℝ) :=
  M.convolvedProfile (M.horizontalProfileMeasure ψ) (M.dilatedProfile Q ρ)

def HorizontalRealRegular (ψ : ℝ → ℝ) (ρ : (M.Index → ℝ) → ℝ) (D : ℝ) (K N : ℝ≥0) : Prop :=
  letI := M.finiteIndex
  ∀ Q : ℝ, 1 ≤ Q →
    let f := M.horizontalRealProfile ψ ρ Q
    (∀ x, M.horizontalProfile ψ (fun y => (M.dilatedProfile Q ρ y : ℂ)) x = (f x : ℂ)) ∧
    ContDiff ℝ 1 f ∧ LipschitzWith (K*Q.toNNReal^(M.homogeneousDimension+d)) f ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x, ‖f x‖ ≤ Q^M.homogeneousDimension*N) ∧
    (∀ x, D < ‖x‖ → f x = 0) ∧ (∫ x, f x) = 1

def HorizontalRealEstimate (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (c C : ℝ) : Prop :=
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  ∀ {Q : ℝ}, 2 ≤ Q → ∀ {t : ℝ}, C*Q^C ≤ t →
    let l (u : ℝ) (x : M.Index → ℝ) := (M.dilatedProfile u ρ x : ℂ)
    ∃ T A Φ₁ Φ₂ : M.LatticeL2 →L[ℂ] M.LatticeL2,
      (∀ f x, T f x = M.sampledHorizontalAverage ψ B t f x) ∧
      (∀ f x, A f x = leftSample Measure.count (fun a : M.Point ℤ => M.horizontalLiftSum ψ (l Q) t ⌊Q⌋₊ a.coord) f x) ∧
      (∀ f x, Φ₁ f x = leftSample Measure.count
        (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l Q)) (fun _ => 1) a.coord) f x) ∧
      (∀ f x, Φ₂ f x = leftSample Measure.count
        (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l (2*Q))) (fun _ => 1) a.coord) f x) ∧
      ‖T-A‖+‖Φ₂-Φ₁‖ ≤ C*Q^(-c)

set_option maxHeartbeats 1400000 in
theorem horizontalRealRegular
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    {R : ℝ} (hR : 1 ≤ R) {L N : ℝ≥0} {ρ : (M.Index → ℝ) → ℝ}
    (h : M.MollifierBounds R L N ρ) :
    ∃ D ≥ (1 : ℝ), ∃ K : ℝ≥0, M.HorizontalRealRegular ψ ρ D K N := by
  let := M.finiteIndex
  obtain ⟨hρd,hρL,hρ,hρN,hρM,hρS⟩ := h
  obtain ⟨hμ,S,hS,hSupport⟩ := M.horizontalProfileMeasure_bounds ψ hψd.continuous hψ h0 hB hψS
  let : IsProbabilityMeasure (M.horizontalProfileMeasure ψ) := hμ
  obtain ⟨D,hD,K,hK⟩ := M.profileBounds hR hS (M.horizontalProfileMeasure ψ) hSupport
    ρ L N ⟨hρd,hρL,hρ,hρN,hρS,hρM⟩
  refine ⟨D,hD,K,?_⟩
  intro Q hQ f
  refine ⟨M.horizontalProfile_eq_convolved ψ hψd.continuous hψ _
    (M.dilatedProfile_contDiff Q ρ hρd),?_⟩
  have hQ₀ := zero_le_one.trans hQ
  have hQ' : 1 ≤ Q.toNNReal := by
    change (1:ℝ) ≤ (Q.toNNReal:ℝ)
    rwa [Real.coe_toNNReal _ hQ₀]
  have hk := hK Q.toNNReal hQ' f (Or.inr (by rw [Real.coe_toNNReal _ hQ₀]; rfl))
  simpa only [Real.coe_toNNReal _ hQ₀] using hk


/-- The horizontal estimate for real cutoffs. Only the set of retained orders uses the floor.
The mollifier in the two sampled profiles has scales Q and 2Q. -/
theorem horizontalSingle_real
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∃ K : ℝ≥0,
      M.HorizontalRealRegular ψ ρ D K N ∧ M.HorizontalRealEstimate ψ B ρ c C ∧
      ∀ {q r : ℕ} [NeZero r], q ∣ r → M.horizontalQuotientNorm q r ≤ C*(q : ℝ)^(-c) := by
  let : MeasurableSpace (M.Point ℤ) := ⊤
  have h : M.MollifierBounds R L N ρ := ⟨hρd,hρL,hρ,hρN,hρM,hρS⟩
  obtain ⟨m,hm,A,hA,p,hScale⟩ := M.horizontalApproximation_uniform ψ hψd hψ h0 hB hψS
    (2^M.homogeneousDimension*(L*2^d)) (2^M.homogeneousDimension*N) hR
  obtain ⟨b,hb,F,hF,hFin⟩ := M.horizontalFinite ψ hψd hψ h0 hB hψS
  obtain ⟨D,hD,K,hK⟩ := M.horizontalRealRegular ψ hψd hψ h0 hB hψS hR h
  let a : ℝ := 1/((2*m : ℕ) : ℝ)
  let c := min a b
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := lt_min ha hb
  let C : ℝ := max (max A F) (max p (A*2^c))
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hFC : F ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hpC : (p : ℝ) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC := hA.trans hAC
  refine ⟨c,hc,C,hC,D,hD,K,hK,?_,?_⟩
  · intro Q hQ t ht l
    let q := ⌊Q⌋₊
    have hq : 2 ≤ q := (Nat.le_floor_iff' (by decide : (2:ℕ) ≠ 0)).mpr (by simpa using hQ)
    have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hq₀ := zero_lt_one.trans_le hq₁
    have hqQ : (q:ℝ) ≤ Q := Nat.floor_le (by linarith)
    have hQq : Q ≤ 2*q := by
      have h' : Q < q+1 := Nat.lt_floor_add_one Q
      linarith
    let u := Q/q
    have hu : 1 ≤ u := (one_le_div hq₀).mpr hqQ
    have hu' : u ≤ 2 := (div_le_iff₀ hq₀).mpr hQq
    have hPow : (q:ℝ)^p ≤ Q^C := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow hq₀.le hqQ (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hpC)
    have hl : (q:ℝ)*u = Q := by dsimp only [u]; field_simp
    have hl' : ((2*q:ℕ):ℝ)*u = 2*Q := by push_cast; rw [mul_assoc,hl]
    obtain ⟨T,U,V,W,hT,hU,hV,hW,hErr⟩ := hScale _ (M.mollifier_rescale hR h hu hu') hq
      ((mul_le_mul hAC hPow (by positivity) (by linarith)).trans ht)
    simp only [M.dilatedProfile_compose,hl,hl'] at hU hV hW
    refine ⟨T,U,V,W,hT,hU,hV,hW,hErr.trans ?_⟩
    have hr : (q:ℝ)^(-c) ≤ 2^c*Q^(-c) := by
      rw [Real.rpow_neg hq₀.le,Real.rpow_neg (by linarith : 0 ≤ Q),← div_eq_mul_inv]
      rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
      rw [mul_comm,← Real.mul_rpow (by norm_num) hq₀.le]
      exact Real.rpow_le_rpow (by linarith) hQq hc.le
    have htop : A*2^c ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hq₁ (neg_le_neg (min_le_left a b))).trans hr)
      (zero_le_one.trans hA)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right htop (by positivity)
  · intro q r hr hqr
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.pos_of_dvd_of_pos hqr (NeZero.pos _))
    exact (hFin hqr).trans (mul_le_mul hFC
      (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg (min_le_right a b))) (by positivity) (by linarith))


end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ContDiff FourierTransform
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 1300000 in
/-- The common integrable Fourier majorant controls all spatial derivatives through
order k, independently of the weight. -/
theorem wordDensity_uniform_bound {n k : ℕ} (letters : List (SignedLetter n))
    {D C : ℝ} (hC : 0 ≤ C) :
    letI := M.finiteIndex
    (Fintype.card M.Index : ℝ)+k < D →
    ∃ K ≥ (0 : ℝ), ∀ {w : (Fin n → ℝ) → ℂ}, Continuous w →
      (∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ C*(1+‖ξ‖)^(-D)) →
      ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (M.wordDensity letters w) x‖ ≤ K := by
  let := M.finiteIndex
  intro hD
  let L := coordinatePairing M.Index
  let c (j : ℕ) : ℝ := (2 * Real.pi * ‖L‖)^j
  let g (j : ℕ) (ξ : M.Index → ℝ) : ℝ := c j * (C * (1+‖ξ‖)^(-(D-j)))
  let K (j : ℕ) := ∫ ξ, g j ξ
  have hK (j) : 0 ≤ K j := integral_nonneg (fun ξ => by unfold g c; positivity)
  refine ⟨∑ j ∈ range (k+1), K j,sum_nonneg (fun j _ => hK j),?_⟩
  intro w hw hdecay j hj x
  refine le_trans (b := K j) ?_ (single_le_sum (f := K) (fun i _ => hK i)
    (mem_range.mpr (Nat.lt_succ_of_le hj)))
  let F := M.realWordIntegral letters w
  have hF : AEStronglyMeasurable F volume :=
    (M.stronglyMeasurable_realWordIntegral letters hw).aestronglyMeasurable
  have hMom (i : ℕ) (hi : (i : ℕ∞) ≤ k) : Integrable (fun ξ => ‖ξ‖^i*‖F ξ‖) := by
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by exact_mod_cast hi)
    exact integrable_fourierMoment hF i (by linarith) hC hdecay
  have hdim : (Module.finrank ℝ (M.Index → ℝ) : ℝ) < D-j := by
    rw [Module.finrank_fintype_fun_eq_card]
    linarith [show (j : ℝ) ≤ k by exact_mod_cast hj]
  have hg : Integrable (g j) := ((integrable_one_add_norm hdim).const_mul C).const_mul (c j)
  change ‖iteratedFDeriv ℝ j (VectorFourier.fourierIntegral 𝐞 volume L.toLinearMap₁₂ F) x‖ ≤ _
  rw [VectorFourier.iteratedFDeriv_fourierIntegral L hMom hF (by exact_mod_cast hj : (j : ℕ∞) ≤ k)]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hg
  filter_upwards with ξ
  refine (VectorFourier.norm_fourierPowSMulRight_le L F ξ j).trans ?_
  have hz : 0 < 1+‖ξ‖ := by positivity
  change c j * ‖ξ‖^j * ‖M.realWordIntegral letters w ξ‖ ≤ c j * (C * (1+‖ξ‖)^(-(D-j)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  calc
    _ ≤ (1+‖ξ‖)^j*(C*(1+‖ξ‖)^(-D)) := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (hdecay ξ) (norm_nonneg _) (by positivity)
    _ = C*((1+‖ξ‖)^j*(1+‖ξ‖)^(-D)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_add hz]
      congr 2
      ring

/-- The constant in the endpoint mass bound depends only on the common
torus decay bound, its exponent and the coordinate count. -/
theorem weightedWordFiber_uniform_bound {n : ℕ} (letters : List (SignedLetter n))
    (B : ℝ) {D C : ℝ} (hC : 0 ≤ C) :
    letI := M.finiteIndex
    (Fintype.card M.Index : ℝ)+1 < D →
    ∃ K ≥ (0 : ℝ), ∀ {w : (Fin n → ℝ) → ℂ},
      (∀ {t : ℝ}, 1 ≤ t → ∀ θ : M.Index → UnitAddCircle,
        ‖M.torusWordSum letters w t B θ‖ ≤ C*(M.torusWordHeight t θ)^(-D)) →
      ∀ {t : ℝ}, 1 ≤ t → ∀ g : M.Point ℤ,
        ‖M.weightedWordFiber letters w t B g‖ ≤ K/t^M.homogeneousDimension := by
  let := M.finiteIndex
  intro hD
  let N := Fintype.card M.Index
  let K := C*((2 : ℝ)^N+(2 : ℝ)^N*(2 : ℝ)^(N+1)/(1-(2 : ℝ)^((N : ℝ)+1-D)))
  have hDenom : 0 < 1-(2 : ℝ)^((N : ℝ)+1-D) := by
    apply sub_pos.mpr
    apply (Real.rpow_lt_one_iff_of_pos (by norm_num)).mpr
    exact Or.inl ⟨by norm_num,by unfold N; linarith⟩
  refine ⟨K,by unfold K; positivity,?_⟩
  intro w hDecay t ht g
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  unfold weightedWordFiber
  rw [← M.weightedWordFiberFourier]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [← ofReal_norm,norm_mul,M.norm_torusWordPhase,mul_one]
  exact M.heightTail_total t D C ht₀ hC hD _ (hDecay ht)

/-- A common spatial support and finitely many bounded seminorms. -/
structure LocalWordWeight {n : ℕ} (m : ℕ) (B W : ℝ) (w : (Fin n → ℝ) → ℂ) : Prop where
  smooth : WordDerivativeBound m w W
  support : ∀ u, (∃ i, B < |u i|) → w u = 0

namespace LocalWordWeight

variable {n m : ℕ} {B W : ℝ} {w : (Fin n → ℝ) → ℂ}

theorem cube (h : LocalWordWeight m B W w) :
    tsupport w ⊆ Set.pi Set.univ (fun _ => Set.Icc (-B) B) := by
  apply closure_minimal _ (isClosed_set_pi fun _ _ => isClosed_Icc)
  intro u hu i _
  exact abs_le.mp (le_of_not_gt fun hi => hu (h.support u ⟨i,hi⟩))

theorem compact (h : LocalWordWeight m B W w) : HasCompactSupport w :=
  (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset (isClosed_tsupport w) h.cube

theorem integral (h : LocalWordWeight m B W w) : Integrable w :=
  h.smooth.1.continuous.integrable_of_hasCompactSupport h.compact

end LocalWordWeight

/-- Rounding down the denominator cutoff loses at most a factor 2^A. -/
theorem localLimit_round {A Q : ℝ} (hA : 0 ≤ A) (hQ : 2 ≤ Q) :
    Q^A ≤ (2 : ℝ)^A * (⌊Q⌋₊ : ℝ)^⌈A⌉₊ := by
  have hfloor : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_num; exact hQ)
  have h1 : (1:ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast (show 1 ≤ ⌊Q⌋₊ by omega)
  calc
    _ ≤ (2*(⌊Q⌋₊ : ℝ))^A :=
      Real.rpow_le_rpow (by linarith) (by linarith [Nat.lt_floor_add_one Q]) hA
    _ = (2:ℝ)^A * (⌊Q⌋₊ : ℝ)^A := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil A)).trans_eq (Real.rpow_natCast _ _))
      (by positivity)

theorem localLimit_real_error {A Q t L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hQ : 2 ≤ Q) (ht : Q^4 ≤ t) (f : ℕ → ℂ)
    (h : ∀ q : ℕ, 2 ≤ q → (q:ℝ)^4 ≤ t → ‖f q‖ ≤ L / (q:ℝ)^⌈A⌉₊) :
    ‖f ⌊Q⌋₊‖ ≤ L*2^A / Q^A := by
  have hfloor : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_num; exact hQ)
  have hpos : (0:ℝ) < Q := by linarith
  have hfpos : (0:ℝ) < ⌊Q⌋₊ := by exact_mod_cast (show 0 < ⌊Q⌋₊ by omega)
  refine (h _ hfloor ((pow_le_pow_left₀ hfpos.le (Nat.floor_le hpos.le) 4).trans ht)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (localLimit_round hA hQ) hL

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- The local limit estimates for the entire class of weights.
The Fourier majorant is retained to justify differentiation in parameters. -/
structure LocalWordEstimates {n : ℕ} (letters : List (SignedLetter n))
    (m k : ℕ) (A B W C : ℝ) : Prop where
  order : ∀ {q : ℕ}, 0 < q → ∀ g : M.Point ℤ,
    ‖M.canonicalWordOrderTerm letters q g‖ ≤ C/(q : ℝ)^A
  fourier : letI := M.finiteIndex
    ∃ G : (M.Index → ℝ) → ℝ, Integrable G ∧
      ∀ {w}, LocalWordWeight m B W w → ∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ G ξ
  density : letI := M.finiteIndex
    ∀ {w}, LocalWordWeight m B W w →
      ContDiff ℝ k (M.wordDensity letters w) ∧
      (∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (M.wordDensity letters w) x‖ ≤ C) ∧
      (volume.withDensityᵥ w).map (fun u => (M.wordPoint letters u).coord) =
        volume.withDensityᵥ (M.wordDensity letters w)
  support : ∃ S : Set (M.Index → ℝ), IsCompact S ∧ ∀ {w}, LocalWordWeight m B W w →
    tsupport (M.wordDensity letters w) ⊆ S ∧ ∀ {t : ℝ}, 0 < t → ∀ g : M.Point ℤ,
      M.scaledEndpoint t g ∉ S → M.weightedWordFiber letters w t B g = 0
  mass : ∀ {w}, LocalWordWeight m B W w → ∀ {t : ℝ}, 1 ≤ t → ∀ g : M.Point ℤ,
    ‖M.weightedWordFiber letters w t B g‖ ≤ C/t^M.homogeneousDimension
  error : ∀ {w}, LocalWordWeight m B W w → ∀ {Q t : ℝ}, 2 ≤ Q → Q^4 ≤ t →
    ∀ g : M.Point ℤ, ‖M.wordLocalLimitError letters w t B ⌊Q⌋₊ g‖ ≤ C/Q^A

variable [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 2200000 in
/-- The local limit. Both the length threshold and the required number of spatial
derivatives precede the word. The constant precedes the weight, the endpoint,
the real cutoff and the real scale. -/
theorem wordLocalLimit_uniform {A : ℝ} (hA : 2 ≤ A) (k : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ m : ℕ, ∀ {n : ℕ}
      (letters : List (SignedLetter (n+1))) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      ∀ {B W : ℝ}, 0 ≤ B → 1 ≤ W →
      ∃ C ≥ (0 : ℝ), M.LocalWordEstimates letters m k A B W C := by
  let := M.finiteIndex
  let N := Fintype.card M.Index
  let D : ℝ := N + A + k + 2
  have hD : 0 < D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) k]
  have hDk : (N : ℝ)+k < D := by unfold D; linarith
  have hD₁ : (N : ℝ)+1 < D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨s₁,hs₁,hLim⟩ := M.wordLimits hD
  obtain ⟨s₂,_,m₁,hDecay⟩ := M.torusWordDecay hD
  obtain ⟨s₃,_,m₂,hErr⟩ := M.wordLocalLimitError_uniform ⌈A⌉₊
  refine ⟨max s₁ (max s₂ s₃),hs₁.trans_le (le_max_left _ _),max m₁ m₂,?_⟩
  intro n letters alts hn hl hc hlen B W hB hW
  obtain ⟨hs,hsc⟩ := max_le_iff.mp hlen
  obtain ⟨hts,hes⟩ := max_le_iff.mp hsc
  obtain ⟨⟨P,hP,hComplete⟩,_⟩ := hLim letters alts hn hl hc hs
  obtain ⟨T,hT,hTor⟩ := hDecay letters alts hn hl hc hts hW hB
  obtain ⟨L,hL,hLocal⟩ := hErr letters alts hn hl hc hes hB hW
  have hT' := zero_le_one.trans hT
  let R : ℝ := T*2^D
  have hR : 0 ≤ R := by unfold R; positivity
  have hreal {w : (Fin (n+1) → ℝ) → ℂ} (hw : LocalWordWeight (max m₁ m₂) B W w) :
      ∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ R*(1+‖ξ‖)^(-D) := by
    apply M.realWordIntegral_decay_of_wordSum letters hw.smooth.1 hD hT' hB hw.support
    intro t ht θ
    rw [← M.torusWordSum_coe,← M.torusWordHeight_coe]
    exact hTor (hw.smooth.mono_order (le_max_left _ _)) hw.support ht _
  obtain ⟨U,hU,hDeriv⟩ := M.wordDensity_uniform_bound (k := k) letters hR hDk
  obtain ⟨V,hV,hMass⟩ := M.weightedWordFiber_uniform_bound letters B hT' hD₁
  let C := P + U + V + L*2^A
  have hLA : 0 ≤ L*2^A := by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hreg {w : (Fin (n+1) → ℝ) → ℂ} (hw : LocalWordWeight (max m₁ m₂) B W w) :=
    M.wordPushforward letters hw.smooth.1.continuous hw.compact hR hDk (hreal hw)
  refine ⟨C,hC,?_,?_,?_,?_,?_,?_⟩
  · intro q hq g
    have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
    refine (M.canonicalWordOrderTerm_decay letters hP hComplete hq g).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_neg (by positivity)]
    refine mul_le_mul (by unfold C; linarith)
      (Real.rpow_le_rpow_of_exponent_le hq₁ ?_) (by positivity) hC
    change (N:ℝ) - D ≤ -A
    unfold D
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hdim : (Module.finrank ℝ (M.Index → ℝ) : ℝ) < D := by
      rw [Module.finrank_fintype_fun_eq_card]
      change (N:ℝ) < D
      linarith
    exact ⟨_,(integrable_one_add_norm hdim).const_mul R,fun hw => hreal hw⟩
  · intro w hw
    obtain ⟨hSmooth,_,_,hPush⟩ := hreg hw
    exact ⟨hSmooth,fun j hj x => (hDeriv hw.smooth.1.continuous (hreal hw) j hj x).trans
      (by unfold C; linarith),hPush⟩
  · let E : Set (Fin (n+1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
    let f (u : Fin (n+1) → ℝ) := (M.wordPoint letters u).coord
    have hf : Continuous f := continuous_pi fun i => (M.contDiff_wordCoordinate letters i).continuous
    have hE : IsCompact E := isCompact_univ_pi (fun _ => isCompact_Icc)
    refine ⟨f '' E,hE.image hf,?_⟩
    intro w hw
    have hs' : f '' tsupport w ⊆ f '' E := Set.image_mono hw.cube
    refine ⟨(hreg hw).2.2.1.trans hs',?_⟩
    intro t ht g hg
    exact M.weightedWordFiber_eq_zero_of_scaledEndpoint letters w ht B g (fun hx => hg (hs' hx))
  · intro w hw t ht g
    refine (hMass (hTor (hw.smooth.mono_order (le_max_left _ _)) hw.support) ht g).trans ?_
    exact div_le_div_of_nonneg_right (by unfold C; linarith) (by positivity)
  · intro w hw Q t hQ ht g
    refine (localLimit_real_error (by linarith : 0 ≤ A) hL hQ ht
      (fun q => M.wordLocalLimitError letters w t B q g) (fun _ hq htt =>
        hLocal (hw.smooth.mono_order (le_max_right _ _)) hw.support hq htt g)).trans ?_
    exact div_le_div_of_nonneg_right (by unfold C; linarith)
      (Real.rpow_nonneg (by linarith) _)

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory
open scoped ContDiff Topology
namespace NilpotentActions.GradedModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Successive derivatives in the directions v 0 through v (j-1).
Taking coordinate vectors gives mixed partial derivatives. -/
def mixedParamDeriv (v : ℕ → E) : ℕ → (E → ℂ) → E → ℂ
  | 0, f => f
  | j+1, f => fun a => lineDeriv ℝ (mixedParamDeriv v j f) a (v j)

theorem mixedParamDeriv_scalar (f : ℝ → ℂ) (j : ℕ) :
    mixedParamDeriv (fun _ => (1:ℝ)) j f = iteratedDeriv j f := by
  induction j with
  | zero => rw [mixedParamDeriv,iteratedDeriv_zero]
  | succ j ih =>
    rw [mixedParamDeriv,ih,iteratedDeriv_succ]
    funext a
    simp only [lineDeriv,smul_eq_mul,mul_one,deriv_comp_const_add,add_zero]

theorem mixedParamDeriv_smooth (v : ℕ → E) (j : ℕ) {f : E → ℂ}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mixedParamDeriv v j f) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [mixedParamDeriv]
    have he (a) := (ih.differentiable (by simp) a).lineDeriv_eq_fderiv (v := v j)
    simp_rw [he]
    exact (ih.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

variable {n : ℕ}

/-- Only the auxiliary parameter is differentiated. -/
def paramWeight (v : ℕ → E) (w : E → (Fin n → ℝ) → ℂ) (j : ℕ)
    (a : E) (x : Fin n → ℝ) : ℂ :=
  mixedParamDeriv v j (fun b => w b x) a

theorem paramWeight_uncurry (v : ℕ → E) (w : E → (Fin n → ℝ) → ℂ) (j : ℕ) :
    Function.uncurry (paramWeight v w j) =
      mixedParamDeriv (fun i => (v i,(0 : Fin n → ℝ))) j (Function.uncurry w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [mixedParamDeriv,← ih]
    funext p
    rcases p with ⟨a,x⟩
    simp only [Function.uncurry,paramWeight,mixedParamDeriv,lineDeriv,Prod.smul_mk,
      Prod.mk_add_mk,smul_zero,add_zero]

theorem paramWeight_smooth (v : ℕ → E) {w : E → (Fin n → ℝ) → ℂ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (j : ℕ) (a : E) :
    ContDiff ℝ ∞ (paramWeight v w j a) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (paramWeight v w j)) := by
    rw [paramWeight_uncurry]
    exact mixedParamDeriv_smooth _ _ hw
  exact h.comp (contDiff_const.prodMk contDiff_id)

theorem paramWeight_support (v : ℕ → E) {w : E → (Fin n → ℝ) → ℂ} {B : ℝ}
    (hs : ∀ a u, (∃ i, B < |u i|) → w a u = 0) (j : ℕ) (a : E) (x : Fin n → ℝ)
    (hx : ∃ i, B < |x i|) : paramWeight v w j a x = 0 := by
  induction j generalizing a with
  | zero => exact hs a x hx
  | succ j ih =>
    change deriv (fun t : ℝ => paramWeight v w j (a+t • v j) x) 0 = 0
    simp only [ih,deriv_const]

theorem paramWeight_hasDerivAt (v : ℕ → E) {w : E → (Fin n → ℝ) → ℂ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (j : ℕ) (a : E) (s : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => paramWeight v w j (a+t • v j) x)
      (paramWeight v w (j+1) (a+s • v j) x) s := by
  have h : ContDiff ℝ ∞ (fun b => w b x) :=
    hw.comp (contDiff_id.prodMk contDiff_const)
  have hd := (mixedParamDeriv_smooth v j h).differentiable (by simp) (a+s • v j)
  have hv : HasDerivAt (fun t : ℝ => a+t • v j) (v j) s := by
    simpa using ((hasDerivAt_id' s).smul_const (v j)).const_add a
  unfold paramWeight
  simp only [mixedParamDeriv,hd.lineDeriv_eq_fderiv]
  exact hd.hasFDerivAt.comp_hasDerivAt s hv

/-- A common pointwise majorant on the original parameter cube. -/
theorem localWordWeight_majorant {n m : ℕ} (B W : ℝ) :
    ∃ G : (Fin n → ℝ) → ℝ, Integrable G ∧ ∀ {w}, LocalWordWeight m B W w →
      ∀ x, ‖w x‖ ≤ G x := by
  let S : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨S.indicator (fun _ => W),integrable_indicator_iff hS.measurableSet |>.mpr
    (integrableOn_const hS.measure_lt_top.ne),?_⟩
  intro w hw x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact hw.smooth.norm_le _
  · have hz : w x = 0 := by_contra fun hn => hx (hw.cube (subset_tsupport _ hn))
    rw [Set.indicator_of_notMem hx,hz,norm_zero]

/-- The seminorm bounds are needed only on the open set of parameter values
under consideration. The weights have a common spatial support. -/
structure ParamWordFamily (s : Set E) (v : ℕ → E) (w : E → (Fin n → ℝ) → ℂ)
    (r m : ℕ) (B W : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  support : ∀ a u, (∃ i, B < |u i|) → w a u = 0
  seminorm : ∀ j ≤ r, ∀ a ∈ s, ∀ i ≤ m, ∀ u,
    ‖iteratedFDeriv ℝ i (paramWeight v w j a) u‖ ≤ W

variable {r m : ℕ} {B W : ℝ} {s : Set E} {v : ℕ → E} {w : E → (Fin n → ℝ) → ℂ}

theorem ParamWordFamily.admissible (h : ParamWordFamily s v w r m B W)
    {j : ℕ} (hj : j ≤ r) {a : E} (ha : a ∈ s) : LocalWordWeight m B W (paramWeight v w j a) :=
  ⟨⟨paramWeight_smooth _ h.smooth _ _,h.seminorm _ hj a ha⟩,paramWeight_support _ h.support _ _⟩

theorem ParamWordFamily.integrable (h : ParamWordFamily s v w r m B W)
    (j : ℕ) (a : E) : Integrable (paramWeight v w j a) := by
  obtain ⟨W',_,hw⟩ := exists_wordDerivativeBound 0 (paramWeight_smooth v h.smooth j a)
    (paramWeight_support v h.support j a)
  exact LocalWordWeight.integral (m := 0) (B := B) (W := W') ⟨hw,paramWeight_support v h.support j a⟩

/-- Differentiation under a functional for spatial weights on a parameter line. -/
def DifferentiatesWord (m : ℕ) (B W : ℝ) (T : ((Fin n → ℝ) → ℂ) → ℂ) : Prop :=
  ∀ (f f' : ℝ → (Fin n → ℝ) → ℂ) (U : Set ℝ), IsOpen U → 0 ∈ U →
    (∀ t, Continuous (f t)) → (∀ t, Continuous (f' t)) → (∀ t, Integrable (f t)) →
    LocalWordWeight m B W (f 0) →
    (∀ t ∈ U, LocalWordWeight m B W (f' t)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun z => f z x) (f' t x) t) →
    HasDerivAt (fun z => T (f z)) (T (f' 0)) 0

theorem DifferentiatesWord.step {T : ((Fin n → ℝ) → ℂ) → ℂ}
    (hT : DifferentiatesWord m B W T) (hs : IsOpen s) (h : ParamWordFamily s v w r m B W)
    (j : ℕ) (hj : j < r) (a : E) (ha : a ∈ s) :
    HasLineDerivAt ℝ (fun b => T (paramWeight v w j b))
      (T (paramWeight v w (j+1) a)) a (v j) := by
  let g (t : ℝ) := a + t • v j
  have hcont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hg : g 0 = a := by simp [g]
  have h0 : (0:ℝ) ∈ g ⁻¹' s := by simpa only [Set.mem_preimage,hg] using ha
  have ht := hT (fun t => paramWeight v w j (g t)) (fun t => paramWeight v w (j+1) (g t))
    (g ⁻¹' s) (hs.preimage hcont) h0
    (fun t => (paramWeight_smooth v h.smooth j (g t)).continuous)
    (fun t => (paramWeight_smooth v h.smooth (j+1) (g t)).continuous)
    (fun t => h.integrable _ _) (h.admissible hj.le (show g 0 ∈ s from h0))
    (fun _ ht => h.admissible hj ht) (fun t _ => paramWeight_hasDerivAt v h.smooth j a t)
  rw [hg] at ht
  exact ht

theorem DifferentiatesWord.mixed {T : ((Fin n → ℝ) → ℂ) → ℂ}
    (hT : DifferentiatesWord m B W T) (hs : IsOpen s) (h : ParamWordFamily s v w r m B W)
    (j : ℕ) (hj : j ≤ r) (a : E) (ha : a ∈ s) :
    mixedParamDeriv v j (fun b => T (w b)) a = T (paramWeight v w j a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    have he : mixedParamDeriv v j (fun b => T (w b)) =ᶠ[𝓝 a]
        (fun b => T (paramWeight v w j b)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s,hs.mem_nhds ha,fun b hb => ih (by omega) b hb⟩
    simp only [mixedParamDeriv,he.lineDeriv_eq (𝕜 := ℝ)]
    exact (hT.step hs h j hj a ha).lineDeriv

theorem DifferentiatesWord.hasLineDerivAt_mixed {T : ((Fin n → ℝ) → ℂ) → ℂ}
    (hT : DifferentiatesWord m B W T) (hs : IsOpen s) (h : ParamWordFamily s v w r m B W)
    (j : ℕ) (hj : j < r) (a : E) (ha : a ∈ s) :
    HasLineDerivAt ℝ (mixedParamDeriv v j (fun b => T (w b)))
      (T (paramWeight v w (j+1) a)) a (v j) := by
  have he : mixedParamDeriv v j (fun b => T (w b)) =ᶠ[𝓝 a]
      (fun b => T (paramWeight v w j b)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s,hs.mem_nhds ha,hT.mixed hs h j hj.le⟩
  exact he.hasLineDerivAt_iff.mpr (hT.step hs h j hj a ha)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ContDiff Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws]
  {n m k : ℕ} {letters : List (SignedLetter n)} {A B W C : ℝ}

theorem LocalWordEstimates.density_differentiates
    (h : M.LocalWordEstimates letters m k A B W C) (x : M.Index → ℝ) :
    DifferentiatesWord m B W (fun w => M.wordDensity letters w x) := by
  let := M.finiteIndex
  intro f f' U hU h0 hf hf' hi hb hb' hd
  obtain ⟨G,hG,hg⟩ := h.fourier
  obtain ⟨J,hJ,hj⟩ := localWordWeight_majorant (n := n) (m := m) B W
  have hI : Integrable (M.realWordIntegral letters (f 0)) :=
    hG.mono' (M.stronglyMeasurable_realWordIntegral letters (hf _)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hg hb))
  exact M.hasDerivAt_wordDensity letters f f' (hU.mem_nhds h0) hU hf hf' hi hJ
    (fun _ ht => hj (hb' _ ht)) hd hI hG (fun _ ht => hg (hb' _ ht)) x

theorem weightedWordFiber_differentiates (M : GradedModel d) [M.ProductLaws]
    (letters : List (SignedLetter n)) (t B W : ℝ) (m : ℕ) (g : M.Point ℤ) :
    DifferentiatesWord m B W (fun w => M.weightedWordFiber letters w t B g) := by
  intro f f' U _ h0 _ _ _ _ _ hd
  exact M.hasDerivAt_weightedWordFiber letters f (f' 0) t B g 0 (hd 0 h0)

theorem LocalWordEstimates.error_differentiates
    (h : M.LocalWordEstimates letters m k A B W C) (t : ℝ) (Q : ℕ) (g : M.Point ℤ) :
    DifferentiatesWord m B W (fun w => M.wordLocalLimitError letters w t B Q g) := by
  intro f f' U ho h0 hf hf' hi hb hb' hd
  have hm := weightedWordFiber_differentiates M letters t B W m g f f' U ho h0 hf hf' hi hb hb' hd
  have hr := h.density_differentiates (M.scaledEndpoint t g) f f' U ho h0 hf hf' hi hb hb' hd
  unfold wordLocalLimitError
  exact (hm.const_mul _).sub (hr.mul_const _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {s : Set E} {v : ℕ → E} {w : E → (Fin n → ℝ) → ℂ}

/-- Each next directional derivative exists on the open parameter set.
Its value is obtained by differentiating the input weight. -/
theorem LocalWordEstimates.hasLineDerivAt_mixed
    (h : M.LocalWordEstimates letters m k A B W C) (hs : IsOpen s)
    (hw : ParamWordFamily s v w r m B W) {j : ℕ} (hj : j < r) {a : E} (ha : a ∈ s) :
    (∀ x, HasLineDerivAt ℝ (mixedParamDeriv v j (fun b => M.wordDensity letters (w b) x))
      (M.wordDensity letters (paramWeight v w (j+1) a) x) a (v j)) ∧
    (∀ t g, HasLineDerivAt ℝ (mixedParamDeriv v j (fun b => M.weightedWordFiber letters (w b) t B g))
      (M.weightedWordFiber letters (paramWeight v w (j+1) a) t B g) a (v j)) ∧
    (∀ t Q g, HasLineDerivAt ℝ
      (mixedParamDeriv v j (fun b => M.wordLocalLimitError letters (w b) t B Q g))
      (M.wordLocalLimitError letters (paramWeight v w (j+1) a) t B Q g) a (v j)) :=
  ⟨fun x => (h.density_differentiates x).hasLineDerivAt_mixed hs hw j hj a ha,
    fun t g => (weightedWordFiber_differentiates M letters t B W m g).hasLineDerivAt_mixed
      hs hw j hj a ha,
    fun t Q g => (h.error_differentiates t Q g).hasLineDerivAt_mixed hs hw j hj a ha⟩

/-- Parameter derivatives commute with the lattice mass, pushforward density,
and the difference appearing in the local limit formula. -/
theorem LocalWordEstimates.mixed_derivative
    (h : M.LocalWordEstimates letters m k A B W C) (hs : IsOpen s)
    (hw : ParamWordFamily s v w r m B W) {j : ℕ} (hj : j ≤ r) {a : E} (ha : a ∈ s) :
    (∀ x, mixedParamDeriv v j (fun b => M.wordDensity letters (w b) x) a =
      M.wordDensity letters (paramWeight v w j a) x) ∧
    (∀ t g, mixedParamDeriv v j (fun b => M.weightedWordFiber letters (w b) t B g) a =
      M.weightedWordFiber letters (paramWeight v w j a) t B g) ∧
    (∀ t Q g, mixedParamDeriv v j (fun b => M.wordLocalLimitError letters (w b) t B Q g) a =
      M.wordLocalLimitError letters (paramWeight v w j a) t B Q g) :=
  ⟨fun x => (h.density_differentiates x).mixed hs hw j hj a ha,
    fun t g => (weightedWordFiber_differentiates M letters t B W m g).mixed hs hw j hj a ha,
    fun t Q g => (h.error_differentiates t Q g).mixed hs hw j hj a ha⟩

/-- On a single real parameter this is the ordinary iterated derivative. -/
theorem LocalWordEstimates.iteratedDeriv_error
    (h : M.LocalWordEstimates letters m k A B W C) {U : Set ℝ} (ho : IsOpen U)
    {f : ℝ → (Fin n → ℝ) → ℂ} (hf : ParamWordFamily U (fun _ => 1) f r m B W)
    {j : ℕ} (hj : j ≤ r) {a : ℝ} (ha : a ∈ U) {Q t : ℝ} (hQ : 2 ≤ Q) (ht : Q^4 ≤ t)
    (g : M.Point ℤ) :
    ‖iteratedDeriv j (fun b => M.wordLocalLimitError letters (f b) t B ⌊Q⌋₊ g) a‖ ≤ C/Q^A := by
  rw [← mixedParamDeriv_scalar,(h.mixed_derivative ho hf hj ha).2.2]
  exact h.error (hf.admissible hj ha) hQ ht g

/-- Bounds for any mixed derivative using the same constants and common compact
set. The order factor depends only on the word. -/
def MixedWordEstimates (M : GradedModel d) [M.ProductLaws]
    (letters : List (SignedLetter n)) (m k : ℕ) (A B W C : ℝ) : Prop :=
  letI := M.finiteIndex
  ∃ S : Set (M.Index → ℝ), IsCompact S ∧
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X}, IsOpen U →
    ∀ (v : ℕ → X) (w : X → (Fin n → ℝ) → ℂ) (r : ℕ),
    ParamWordFamily U v w r m B W → ∀ j ≤ r, ∀ a ∈ U,
    let f := fun x => mixedParamDeriv v j (fun b => M.wordDensity letters (w b) x) a
    let ν := fun t g => mixedParamDeriv v j (fun b => M.weightedWordFiber letters (w b) t B g) a
    (volume.withDensityᵥ (paramWeight v w j a)).map (fun u => (M.wordPoint letters u).coord) =
      volume.withDensityᵥ f ∧
    ContDiff ℝ k f ∧ (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C) ∧
    tsupport f ⊆ S ∧
    (∀ {t : ℝ}, 0 < t → ∀ g, M.scaledEndpoint t g ∉ S → ν t g = 0) ∧
    (∀ {t : ℝ}, 1 ≤ t → ∀ g, ‖ν t g‖ ≤ C/t^M.homogeneousDimension) ∧
    ∀ {Q t : ℝ}, 2 ≤ Q → Q^4 ≤ t → ∀ g,
      mixedParamDeriv v j (fun b => M.wordLocalLimitError letters (w b) t B ⌊Q⌋₊ g) a =
        (t:ℂ)^M.homogeneousDimension*ν t g -
          f (M.scaledEndpoint t g)*∑ q ∈ Icc 1 ⌊Q⌋₊, M.canonicalWordOrderTerm letters q g ∧
      ‖mixedParamDeriv v j (fun b => M.wordLocalLimitError letters (w b) t B ⌊Q⌋₊ g) a‖ ≤ C/Q^A

set_option maxHeartbeats 1500000 in
theorem LocalWordEstimates.mixed (h : M.LocalWordEstimates letters m k A B W C) :
    M.MixedWordEstimates letters m k A B W C := by
  let := M.finiteIndex
  obtain ⟨S,hS,hSupport⟩ := h.support
  refine ⟨S,hS,?_⟩
  intro X _ _ U hU v w r hw j hj a ha f ν
  obtain ⟨hf,hν,he⟩ := h.mixed_derivative hU hw hj ha
  have hz := hw.admissible hj ha
  obtain ⟨hd,hk,hp⟩ := h.density hz
  obtain ⟨hs,hm⟩ := hSupport hz
  have hfe : f = M.wordDensity letters (paramWeight v w j a) := funext hf
  have hνe : ν = fun t => M.weightedWordFiber letters (paramWeight v w j a) t B :=
    funext (fun t => funext (hν t))
  rw [hfe,hνe]
  refine ⟨hp,hd,hk,hs,hm,h.mass hz,?_⟩
  intro Q t hQ ht g
  rw [he]
  exact ⟨rfl,h.error hz hQ ht g⟩

/-- The local limit, including uniform parameter differentiation. There are no
differentiability hypotheses on the mass, the density or the error. -/
theorem wordLocalLimit_full (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
    {A : ℝ} (hA : 2 ≤ A) (k : ℕ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ m : ℕ, ∀ {n : ℕ}
      (letters : List (SignedLetter (n+1))) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      ∀ {B W : ℝ}, 0 ≤ B → 1 ≤ W →
      ∃ C ≥ (0 : ℝ), M.LocalWordEstimates letters m k A B W C ∧
        M.MixedWordEstimates letters m k A B W C := by
  obtain ⟨s₀,hs,m,h⟩ := M.wordLocalLimit_uniform hA k
  refine ⟨s₀,hs,m,?_⟩
  intro n letters alts hn hl hc hlen B W hB hW
  obtain ⟨C,hC,hr⟩ := h letters alts hn hl hc hlen hB hW
  exact ⟨C,hC,hr,hr.mixed⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- Index the translated lattice by its original integer points. -/
def weightedEdge (z : M.Point ℝ) : M.Point ℤ ↪ M.Point ℝ where
  toFun e := M.latticeReal e * z
  inj' := by
    intro e f h
    have he : M.latticeReal e = M.latticeReal f := mul_right_cancel h
    ext i
    exact Int.cast_injective (α := ℝ) (congrArg (fun p : M.Point ℝ => p.coord i) he)

def realRowEmbedding : M.IncidenceRow ↪ (ℝ × M.Vertical (R := ℝ)) where
  toFun r := ((r.1 : ℝ),M.verticalCoefficientHom (Int.castRingHom ℝ) r.2)
  inj' := by
    intro r s h
    apply Prod.ext
    · exact Int.cast_injective (α := ℝ) (congrArg Prod.fst h)
    · apply Subtype.ext
      ext i
      exact Int.cast_injective (α := ℝ)
        (congrArg (fun p : ℝ × M.Vertical (R := ℝ) => p.2.val.coord i) h)

def realProjectionX (g : M.Point ℝ) : ℝ × M.Vertical (R := ℝ) :=
  ((M.rowYX.symm g).1.1,(M.rowYX.symm g).2)

def shiftedRowX (z : M.Point ℝ) : M.IncidenceRow ↪ (ℝ × M.Vertical (R := ℝ)) :=
  M.realRowEmbedding.trans (M.recenterRowsX z⁻¹).toEmbedding

set_option maxHeartbeats 600000 in
theorem shiftedRowX_projection (z : M.Point ℝ) (e : M.Point ℤ) :
    M.realProjectionX (M.weightedEdge z e) = M.shiftedRowX z (M.incidenceRowX e) := by
  obtain ⟨⟨⟨x,y⟩,u⟩,rfl⟩ := M.rowYX.surjective e
  have hr : M.incidenceRowX (M.rowYX ((x,y),u)) = (x,u) := by
    change ((M.rowYX.symm (M.rowYX ((x,y),u))).1.1,(M.rowYX.symm (M.rowYX ((x,y),u))).2) = _
    rw [Equiv.symm_apply_apply]
  let v := M.verticalCoefficientHom (Int.castRingHom ℝ) u
  have he : M.latticeReal (M.rowYX ((x,y),u)) = M.rowYX (((x:ℝ),(y:ℝ)),v) := by
    change M.coefficientHom (Int.castRingHom ℝ) (M.yAxis y * M.xAxis x * u.val) =
      M.yAxis (y : ℝ) * M.xAxis (x : ℝ) * v.val
    rw [map_mul,map_mul,M.coefficientHom_yAxis,M.coefficientHom_xAxis]
    rfl
  have hh := M.rowYX_recenter z⁻¹ (x:ℝ) (y:ℝ) v
  rw [inv_inv] at hh
  rw [hr]
  change M.realProjectionX (M.latticeReal (M.rowYX ((x,y),u)) * z) = _
  rw [he,← hh,realProjectionX,Equiv.symm_apply_apply]
  rfl

def realProjectionY (g : M.Point ℝ) : ℝ × M.Vertical (R := ℝ) :=
  ((M.rowXY.symm g).1.2,(M.rowXY.symm g).2)

def shiftedRowY (z : M.Point ℝ) : M.IncidenceRow ↪ (ℝ × M.Vertical (R := ℝ)) :=
  M.realRowEmbedding.trans (M.recenterRowsY z⁻¹).toEmbedding

set_option maxHeartbeats 600000 in
theorem shiftedRowY_projection (z : M.Point ℝ) (e : M.Point ℤ) :
    M.realProjectionY (M.weightedEdge z e) = M.shiftedRowY z (M.incidenceRowY e) := by
  obtain ⟨⟨⟨x,y⟩,u⟩,rfl⟩ := M.rowXY.surjective e
  have hr : M.incidenceRowY (M.rowXY ((x,y),u)) = (y,u) := by
    change ((M.rowXY.symm (M.rowXY ((x,y),u))).1.2,(M.rowXY.symm (M.rowXY ((x,y),u))).2) = _
    rw [Equiv.symm_apply_apply]
  let v := M.verticalCoefficientHom (Int.castRingHom ℝ) u
  have he : M.latticeReal (M.rowXY ((x,y),u)) = M.rowXY (((x:ℝ),(y:ℝ)),v) := by
    change M.coefficientHom (Int.castRingHom ℝ) (M.xAxis x * M.yAxis y * u.val) =
      M.xAxis (x : ℝ) * M.yAxis (y : ℝ) * v.val
    rw [map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis]
    rfl
  have hh := M.rowXY_recenter z⁻¹ (x:ℝ) (y:ℝ) v
  rw [inv_inv] at hh
  rw [hr]
  change M.realProjectionY (M.latticeReal (M.rowXY ((x,y),u)) * z) = _
  rw [he,← hh,realProjectionY,Equiv.symm_apply_apply]
  rfl

variable {X Y : Type u}

/-- The matrix in orthonormal point bases for the translated lattice.
Rows are indexed by the original integer row labels via the two embeddings. -/
def translatedIncidenceWindow (z : M.Point ℝ) (S : Finset (M.Point ℤ)) (J : M.Point ℝ → ℂ)
    (t : ℝ) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) : Matrix X Y ℂ :=
  fun i j => ∑ e ∈ S, if M.realProjectionX (M.weightedEdge z e) = M.shiftedRowX z (x i) ∧
      M.realProjectionY (M.weightedEdge z e) = M.shiftedRowY z (y j)
    then J (M.weightedEdge z e) / (t:ℂ) else 0

theorem translatedIncidenceWindow_eq (z : M.Point ℝ) (S : Finset (M.Point ℤ))
    (J : M.Point ℝ → ℂ) (t : ℝ) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) :
    M.translatedIncidenceWindow z S J t x y = M.incidenceWindow S (J ∘ M.weightedEdge z) t x y := by
  ext i j
  simp only [translatedIncidenceWindow,M.shiftedRowX_projection,M.shiftedRowY_projection,
    EmbeddingLike.apply_eq_iff_eq,incidenceWindow,incidenceEntry,Function.comp_apply]

/-- The two horizontal ranges may lie in intervals with arbitrary origins. -/
def WeightedDiameter (z : M.Point ℝ) (S : Finset (M.Point ℤ)) (R : ℝ) : Prop :=
  ∀ g ∈ S, ∀ h ∈ S, ∀ i : M.Index, M.weight i = 1 →
    |(M.weightedEdge z g).coord i - (M.weightedEdge z h).coord i| ≤ R

omit [M.AxisLaws] in
theorem weighted_center {R : ℝ} {z : M.Point ℝ} {S : Finset (M.Point ℤ)}
    (h : M.WeightedDiameter z S R) :
    ∃ a : M.Point ℤ, ∀ g ∈ S, ∀ b, |(M.cycleCoord b (g*a⁻¹) : ℝ)| ≤ R := by
  rcases S.eq_empty_or_nonempty with hS | ⟨a,ha⟩
  · exact ⟨1,by simp [hS]⟩
  refine ⟨a,?_⟩
  intro g hg b
  let i := if b then M.yIndex else M.xIndex
  have hi : M.weight i = 1 := by cases b <;> simp [i,M.xWeight,M.yWeight]
  have hc (p : M.Point ℤ) : (M.weightedEdge z p).coord i = (p.coord i : ℝ)+z.coord i := by
    change (M.product (M.latticeReal p) z).coord i = _
    simp [product,M.correction_eq_zero_at_weight_one i hi,latticeReal,coeffMap]
  have hr := h g hg a ha i hi
  rw [hc,hc,add_sub_add_right_eq_sub] at hr
  change |((g*a⁻¹).coord i : ℝ)| ≤ R
  rw [M.mul_coord_weight_one _ _ hi]
  change |((g.coord i + -a.coord i : ℤ) : ℝ)| ≤ R
  simpa only [Int.cast_add,Int.cast_neg,sub_eq_add_neg] using hr

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- Both trace bounds at a prescribed half-length m. -/
def WeightedSchatten (m : ℕ) (B W C : ℝ) : Prop :=
  ∀ {X Y : Type u} [Fintype X] [Fintype Y], ∀ {t : ℝ}, 0 < t →
    ∀ (S : Finset (M.Point ℤ)) (J : M.Point ℤ → ℂ),
    (∀ g ∈ S, ∀ a, |(M.cycleCoord a g : ℝ)| ≤ B*t) →
    (t^M.homogeneousDimension)⁻¹*S.card ≤ W →
    ∀ (rowX : X → M.IncidenceRow) (rowY : Y → M.IncidenceRow),
    Function.Injective rowX → Function.Injective rowY →
    let H : Matrix X Y ℂ := fun x y => M.incidenceEntry S J t (rowX x) (rowY y)
    let A := H.toEuclideanLin
    (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*m)) ≤
      C*((t^M.homogeneousDimension)⁻¹*(∑ g ∈ S, ‖J g‖^(2*m))) ∧
    (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*(2*m))) ≤
      C^2*W*((t^M.homogeneousDimension)⁻¹*(∑ g ∈ S, ‖J g‖^(2*(2*m)))) ∧
    ‖A.toContinuousLinearMap‖^(2*(2*m)) ≤
      C^2*W*((t^M.homogeneousDimension)⁻¹*(∑ g ∈ S, ‖J g‖^(2*(2*m))))

omit [M.ProductLaws] [M.AxisLaws] in
private theorem weighted_scale {t W : ℝ} {S : Finset (M.Point ℤ)} {g : M.Point ℤ}
    (ht : 0 < t) (hW : 0 ≤ W)
    (hMass : (t^M.homogeneousDimension)⁻¹*S.card ≤ W) (hg : g ∈ S) :
    max 1 t ≤ (1+W)*t := by
  have ht' : t ≤ (1+W)*t := le_mul_of_one_le_left ht.le (le_add_of_nonneg_right hW)
  refine max_le ?_ ht'
  rcases le_total 1 t with h | h
  · exact h.trans ht'
  have hq : 1 ≤ M.homogeneousDimension := by
    let := M.finiteIndex
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  have hp : t^M.homogeneousDimension ≤ t := by
    simpa using pow_le_pow_of_le_one ht.le h hq
  have hs : 1 ≤ (S.card : ℝ) := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr ⟨g,hg⟩)
  have hw : 1 ≤ t^M.homogeneousDimension * W :=
    hs.trans ((inv_mul_le_iff₀ (by positivity)).mp hMass)
  exact hw.trans ((mul_le_mul_of_nonneg_right hp hW).trans (by nlinarith))

set_option maxHeartbeats 900000 in
/-- The alternating length is chosen before the diameter and mass bounds. -/
theorem uniform_weighted_schatten [M.BracketLaws] :
    ∃ m : ℕ, m ≥ 4 ∧ ∀ {B W : ℝ}, 0 ≤ B → 0 ≤ W →
      ∃ C ≥ (0:ℝ), M.WeightedSchatten m B W C := by
  obtain ⟨r₀,_,hCount⟩ := M.cyclicIncidences_count
  let m := max 4 r₀
  have hm : 0 < m := (by decide : 0 < 4).trans_le (le_max_left _ _)
  let : NeZero (2*m) := ⟨by omega⟩
  refine ⟨m,le_max_left _ _,?_⟩
  intro B W hB hW
  obtain ⟨A₀,hA₀,hCount⟩ := hCount (r := 2*m) (dvd_mul_right 2 m)
    ((le_max_right _ _).trans (show m ≤ 2*m by omega)) hB
  let C := A₀*(1+W)^(2*m)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro X Y fX fY t ht S J hBounds hMass rowX rowY hX hY H A
  let μ := (t^M.homogeneousDimension)⁻¹
  let P := M.supportedPaths S rowX rowY m
  let weight (g : M.Point ℤ) := ‖J g/(t : ℂ)‖^(2*m)
  have hf (i : Fin (2*m)) (g : M.Point ℤ) (hg : g ∈ S) :
      (((univ : Finset P).filter fun p => M.supportedPathEdge p i = g).card : ℝ) ≤
        C*t^(2*m)/t^M.homogeneousDimension := by
    let s := max 1 t
    have hts : t ≤ s := le_max_right _ _
    have hs : 0 < s := ht.trans_le hts
    have hb : ∀ e ∈ S, ∀ a, |(M.cycleCoord a e : ℝ)| ≤ B*s :=
      fun e he a => (hBounds e he a).trans (mul_le_mul_of_nonneg_left hts hB)
    let T := (univ : Finset P).filter fun p => M.supportedPathEdge p i = g
    let Q := {e : M.CyclicIncidences (r := 2*m) B s // e.val i = g}
    let f (p : T) : Q := ⟨M.supportedPathCycle hb p.val,(mem_filter.mp p.property).2⟩
    have hf : Function.Injective f := fun x y he => Subtype.ext
      (M.supportedPathCycle_injective hb hX hY (congrArg Subtype.val he))
    obtain ⟨hFinite,hCard⟩ := hCount (show 1 ≤ s from le_max_left _ _) i g
    let := hFinite
    have h₀ := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h₀
    have hst : s ≤ (1+W)*t := M.weighted_scale ht hW hMass hg
    refine (Nat.cast_le.mpr h₀ : (T.card : ℝ) ≤ Nat.card Q).trans (hCard.trans ?_)
    change A₀*s^(2*m)/s^M.homogeneousDimension ≤ C*t^(2*m)/t^M.homogeneousDimension
    have hnum : A₀*s^(2*m) ≤ C*t^(2*m) := by
      unfold C
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst _) hA₀
    exact div_le_div₀ (by positivity) hnum (by positivity)
      (pow_le_pow_left₀ ht.le hts _)
  have hA : (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*m)) ≤
      C*(μ*(∑ g ∈ S, ‖J g‖^(2*m))) := by
    rw [← norm_gram_trace_singular_sum H hm]
    refine (M.supportedTrace_le hm S rowX rowY J t).trans ?_
    refine (cycle_avg_bound (by omega) (univ : Finset P) S M.supportedPathEdge
      (fun p _ i => (M.supportedPathEdge_spec p i).1) weight
      (fun g _ => by dsimp [weight]; positivity) hf).trans_eq ?_
    simp only [weight,norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le,div_pow,← sum_div,μ]
    field_simp
  have hDouble := double_incidence_power (r := 2*m) (μ := μ) S
    (fun i : SingularIndex (EuclideanSpace ℂ Y) => A.singularValues i) (fun g => ‖J g‖)
    (fun i => A.singularValues_nonneg i) hC (by dsimp [μ]; positivity) hA
  have hFinal : (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(2*(2*m))) ≤
      C^2*W*(μ*(∑ g ∈ S, ‖J g‖^(2*(2*m)))) := by
    refine hDouble.trans ?_
    gcongr
  exact ⟨hA,hFinal,(opNorm_pow_le_singularSum A (by omega)).trans hFinal⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- Any edge set projecting into the indicated two vertex sets satisfies
the rectangle bound. The vertex sets may contain additional rows. -/
def WeightedRectangles (m : ℕ) (B W U D : ℝ) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ T : Finset (M.Point ℤ),
    (∀ g ∈ T, ∀ a, |(M.cycleCoord a g : ℝ)| ≤ B*t) →
    (t^M.homogeneousDimension)⁻¹*T.card ≤ W →
    ∀ E F : Finset M.IncidenceRow,
    (∀ g ∈ T, M.incidenceRowX g ∈ E) → (∀ g ∈ T, M.incidenceRowY g ∈ F) →
    let ν := (t^M.rowDimension)⁻¹
    (ν*E.card)*(ν*F.card) ≤ U →
    (t^M.homogeneousDimension)⁻¹*T.card ≤
      D*((ν*E.card)*(ν*F.card))^(1/2+1/(4*(m : ℝ)))

set_option maxHeartbeats 800000 in
theorem rectangles_of_weighted {m : ℕ} (hm : 4 ≤ m) {B W U C : ℝ} (hC : 0 ≤ C)
    (hSchatten : M.WeightedSchatten m B W C) :
    ∃ D ≥ (0:ℝ), M.WeightedRectangles m B W U D := by
  let r : ℝ := (2*m : ℕ)
  have hr : 1 < r := by
    have hn : 1 < 2*m := by omega
    change (1 : ℝ) < ((2*m : ℕ) : ℝ)
    exact_mod_cast hn
  let α : ℝ := 1-1/r
  let a : ℝ := (2*α)⁻¹
  let b : ℝ := 1/2+1/(2*r)
  let D := (C^(1/r))^α⁻¹*(max 1 U)^(a-b)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro t ht T hBounds hMass E F hE hF ν hZBound
  let μ := (t^M.homogeneousDimension)⁻¹
  let p := μ*T.card
  let Z := (ν*E.card)*(ν*F.card)
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hp : 0 ≤ p := by dsimp [p,μ]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  rcases T.eq_empty_or_nonempty with he | ⟨e,he⟩
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    change 0 ≤ D * Z^(1/2+1/(4*(m : ℝ)))
    have hD : 0 ≤ D := by unfold D; positivity
    exact mul_nonneg hD (Real.rpow_nonneg hZ _)
  let x (g : M.Point ℤ) : E := if h : M.incidenceRowX g ∈ E then ⟨_,h⟩ else ⟨_,hE e he⟩
  let y (g : M.Point ℤ) : F := if h : M.incidenceRowY g ∈ F then ⟨_,h⟩ else ⟨_,hF e he⟩
  let H : Matrix E F ℂ := fun i j => M.incidenceEntry T (fun _ => 1) t i.val j.val
  let A := H.toEuclideanLin
  have hPair := M.incidence_rectangle_pair T (fun i : E => i.val) (fun j : F => j.val)
    Subtype.val_injective Subtype.val_injective x y
    (fun g hg => by simp only [x,dite_eq_left (hE g hg)])
    (fun g hg => by simp only [y,dite_eq_left (hF g hg)])
    univ univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ht
  change inner ℂ (rowIndicator (univ : Finset E) ν)
    (A (rowIndicator (univ : Finset F) ν)) = (p : ℂ) at hPair
  have hTest : p ≤ ‖A.toContinuousLinearMap‖*Real.sqrt Z := by
    have hInner := norm_inner_le_norm (𝕜 := ℂ) (rowIndicator (univ : Finset E) ν)
      (A (rowIndicator (univ : Finset F) ν))
    rw [hPair,Complex.norm_real,Real.norm_of_nonneg hp] at hInner
    refine hInner.trans ?_
    refine (mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm (rowIndicator (univ : Finset F) ν))
      (norm_nonneg _)).trans_eq ?_
    rw [rowIndicator_norm _ hν,rowIndicator_norm _ hν,card_univ,card_univ,
      Fintype.card_coe,Fintype.card_coe,mul_left_comm,
      ← Real.sqrt_mul (mul_nonneg hν (by positivity))]
  have hS := (hSchatten ht T (fun _ => 1) hBounds hMass (fun i : E => i.val)
    (fun j : F => j.val) Subtype.val_injective Subtype.val_injective).1
  change (∑ i : SingularIndex (EuclideanSpace ℂ F), A.singularValues i^(2*m)) ≤ _ at hS
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hS
  have hPow := (opNorm_pow_le_singularSum A (show 0 < 2*m by omega)).trans hS
  have hOp : ‖A.toContinuousLinearMap‖ ≤ C^(1/r)*p^(1/r) := by
    rw [← Real.mul_rpow hC hp,one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (mul_nonneg hC hp) (by linarith : 0 < r)).mpr
    simpa only [r,Real.rpow_natCast] using hPow
  have hRes := rectangle_power_bound hr hp hZ (Real.rpow_nonneg hC _) hZBound
    (hTest.trans (mul_le_mul_of_nonneg_right hOp (Real.sqrt_nonneg Z)))
  change p ≤ D*Z^(1/2+1/(4*(m : ℝ)))
  convert hRes using 3
  dsimp [r]
  push_cast
  ring

/-- The stronger moment at 2m and the target moment at 4m are taken
at the length that yields the exponent 1/2 + 1/(4m) in the rectangle bound. -/
theorem weightedIncidence_uniform [M.BracketLaws] :
    ∃ m : ℕ, m ≥ 4 ∧ ∀ {B W U : ℝ}, 0 ≤ B → 0 ≤ W →
      ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ),
        M.WeightedSchatten m B W C ∧ M.WeightedRectangles m B W U D := by
  obtain ⟨m,hm,h⟩ := M.uniform_weighted_schatten
  refine ⟨m,hm,?_⟩
  intro B W U hB hW
  obtain ⟨C,hC,hS⟩ := h hB hW
  obtain ⟨D,hD,hT⟩ := M.rectangles_of_weighted (U := U) hm hC hS
  exact ⟨C,hC,D,hD,hS,hT⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- An edge is counted when both projections of the translated point
belong to the indicated physical vertex sets. -/
def weightedRectangle (z : M.Point ℝ) (S : Finset (M.Point ℤ))
    (E F : Finset (ℝ × M.Vertical (R := ℝ))) : Finset (M.Point ℤ) :=
  S.filter fun g => M.realProjectionX (M.weightedEdge z g) ∈ E ∧
    M.realProjectionY (M.weightedEdge z g) ∈ F

theorem weightedRectangle_rows (a : M.Point ℤ) (z : M.Point ℝ) (S : Finset (M.Point ℤ))
    (E F : Finset (ℝ × M.Vertical (R := ℝ))) :
    let T := (M.weightedRectangle z S E F).map (Equiv.mulRight a⁻¹).toEmbedding
    (T.image M.incidenceRowX).card ≤ E.card ∧ (T.image M.incidenceRowY).card ≤ F.card := by
  intro T
  constructor
  · have hf := (M.shiftedRowX z).injective.comp (M.incidenceRowX_translate a).injective
    refine card_le_card_of_injOn _ ?_ hf.injOn
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨g,hg,rfl⟩ := mem_map.mp he
    change M.shiftedRowX z (M.incidenceRowX_translate a (M.incidenceRowX (g*a⁻¹))) ∈ E
    rw [M.incidenceRowX_translate_apply,inv_mul_cancel_right,← M.shiftedRowX_projection]
    exact (mem_filter.mp hg).2.1
  · have hf := (M.shiftedRowY z).injective.comp (M.incidenceRowY_translate a).injective
    refine card_le_card_of_injOn _ ?_ hf.injOn
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨g,hg,rfl⟩ := mem_map.mp he
    change M.shiftedRowY z (M.incidenceRowY_translate a (M.incidenceRowY (g*a⁻¹))) ∈ F
    rw [M.incidenceRowY_translate_apply,inv_mul_cancel_right,← M.shiftedRowY_projection]
    exact (mem_filter.mp hg).2.2

/-- Both Schatten moments and the rectangle exponent on the same
translated window. Each original edge label g represents the real point
g z. The horizontal intervals may have arbitrary origins. -/
def WeightedEstimates (p₀ : ℕ) (B W U C D : ℝ) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ (z : M.Point ℝ) (S : Finset (M.Point ℤ)),
    M.WeightedDiameter z S (B*t) → (t^M.homogeneousDimension)⁻¹*S.card ≤ W →
    (∀ {X Y : Type u} [Fintype X] [Fintype Y] (x : X → M.IncidenceRow)
      (y : Y → M.IncidenceRow), Function.Injective x → Function.Injective y →
      ∀ J : M.Point ℝ → ℂ,
      let A := (M.translatedIncidenceWindow z S J t x y).toEuclideanLin
      (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^(p₀/2)) ≤
        C*((t^M.homogeneousDimension)⁻¹ * ∑ g ∈ S, ‖J (M.weightedEdge z g)‖^(p₀/2)) ∧
      (∑ i : SingularIndex (EuclideanSpace ℂ Y), A.singularValues i^p₀) ≤
        C^2*W*((t^M.homogeneousDimension)⁻¹ * ∑ g ∈ S, ‖J (M.weightedEdge z g)‖^p₀)) ∧
    (∀ E F : Finset (ℝ × M.Vertical (R := ℝ)),
      let ν := (t^M.rowDimension)⁻¹
      (ν*E.card)*(ν*F.card) ≤ U →
      (t^M.homogeneousDimension)⁻¹*(M.weightedRectangle z S E F).card ≤
        D*((ν*E.card)*(ν*F.card))^(1/2+1/(p₀:ℝ)))

set_option maxHeartbeats 1400000 in
theorem weightedEstimates_of_lattice {m : ℕ} {B W U C D : ℝ}
    (hD : 0 ≤ D) (hS : M.WeightedSchatten m B W C)
    (hR : M.WeightedRectangles m B W U D) :
    M.WeightedEstimates (2*(2*m)) B W U C D := by
  intro t ht z S hd hmass
  obtain ⟨a,ha⟩ := M.weighted_center hd
  let S₀ := S.map (Equiv.mulRight a⁻¹).toEmbedding
  have hb (g) (hg : g ∈ S₀) : ∀ b, |(M.cycleCoord b g : ℝ)| ≤ B*t := by
    obtain ⟨e,he,rfl⟩ := mem_map.mp hg
    exact ha e he
  have hw : (t^M.homogeneousDimension)⁻¹*S₀.card ≤ W := by
    rwa [show S₀.card = S.card from card_map _]
  constructor
  · intro X Y fX fY x y hx hy J
    let J₀ (g) := J (M.weightedEdge z (g*a))
    have he (p : ℕ) : (∑ g ∈ S₀, ‖J₀ g‖^p) = ∑ g ∈ S, ‖J (M.weightedEdge z g)‖^p := by
      rw [sum_map]
      refine sum_congr rfl fun g _ => ?_
      change ‖J (M.weightedEdge z (g*a⁻¹*a))‖^p = _
      rw [inv_mul_cancel_right]
    have hh := hS ht S₀ J₀ hb hw _ _ ((M.incidenceRowX_translate a⁻¹).injective.comp hx)
      ((M.incidenceRowY_translate a⁻¹).injective.comp hy)
    rw [M.translatedIncidenceWindow_eq,M.band_translate _ _ _ _ _ a,
      show 2*(2*m)/2 = 2*m by omega,← he,← he]
    exact ⟨hh.1,hh.2.1⟩
  · intro E F ν hU
    let T := (M.weightedRectangle z S E F).map (Equiv.mulRight a⁻¹).toEmbedding
    let E' := T.image M.incidenceRowX
    let F' := T.image M.incidenceRowY
    have hν : 0 ≤ ν := by dsimp [ν]; positivity
    have hsub : T ⊆ S₀ := by
      intro e he
      obtain ⟨g,hg,rfl⟩ := mem_map.mp he
      exact mem_map.mpr ⟨g,(mem_filter.mp hg).1,rfl⟩
    have hm : (t^M.homogeneousDimension)⁻¹*T.card ≤ W :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)).trans hw
    obtain ⟨he,hf⟩ := M.weightedRectangle_rows a z S E F
    have hZ : (ν*E'.card)*(ν*F'.card) ≤ (ν*E.card)*(ν*F.card) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hν)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) hν) (by positivity) (by positivity)
    have hr := hR ht T (fun g hg => hb g (hsub hg)) hm E' F'
      (fun _ hg => mem_image_of_mem _ hg) (fun _ hg => mem_image_of_mem _ hg) (hZ.trans hU)
    rw [show T.card = (M.weightedRectangle z S E F).card from card_map _] at hr
    rw [show ((2*(2*m) : ℕ) : ℝ) = 4 * (m:ℝ) by push_cast; ring]
    exact hr.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hZ (by positivity)) hD)

/-- The weighted incidence estimate. A single even exponent works for all horizontal diameters,
edge and vertex mass bounds, positive scales, real right translates and
complex edge weights. The vertex bound U controls the product of the two
normalized cardinalities. -/
theorem weightedIncidence_translated [M.BracketLaws] :
    ∃ p₀ : ℕ, 8 ≤ p₀ ∧ Even p₀ ∧ ∀ {B W U : ℝ}, 0 ≤ B → 0 ≤ W →
      ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), M.WeightedEstimates p₀ B W U C D := by
  obtain ⟨m,hm,h⟩ := M.weightedIncidence_uniform
  refine ⟨2*(2*m),by omega,⟨2*m,by omega⟩,?_⟩
  intro B W U hB hW
  obtain ⟨C,hC,D,hD,hS,hR⟩ := h (U := U) hB hW
  exact ⟨C,hC,D,hD,M.weightedEstimates_of_lattice hD hS hR⟩

end NilpotentActions.GradedModel
end
