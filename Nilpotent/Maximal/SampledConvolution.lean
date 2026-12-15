module

public import Nilpotent.Arithmetic.FourierTails
public import Nilpotent.Maximal.Projection

/-!
# Sampled convolution
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

def profileSpacing (t : ℝ) (i : M.Index) : ℝ := (t^M.weight i)⁻¹

def sampledProfile (t : ℝ) (f : (M.Index → ℝ) → ℂ) (p : (M.Index → ℤ) → ℂ)
    (z : M.Index → ℤ) : ℂ :=
  ((t : ℂ)^M.homogeneousDimension)⁻¹ * f (meshNode (M.profileSpacing t) 0 z) * p z

theorem profileSpacing_prod {t : ℝ} :
    letI := M.finiteIndex
    (∏ i : M.Index, (M.profileSpacing t i : ℂ)) = ((t : ℂ)^M.homogeneousDimension)⁻¹ := by
  letI := M.finiteIndex
  simp only [profileSpacing,Complex.ofReal_inv,Complex.ofReal_pow,prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum,homogeneousDimension]

theorem profileSpacing_le {t : ℝ} (ht : 1 ≤ t) (i : M.Index) :
    M.profileSpacing t i ≤ t⁻¹ := by
  have h : t ≤ t^M.weight i := by
    conv_lhs => rw [← pow_one t]
    exact pow_le_pow_right₀ ht (M.positive i)
  exact inv_anti₀ (zero_lt_one.trans_le ht) h

theorem sampledProfile_mass {f : (M.Index → ℝ) → ℂ} {L : NNReal}
    (hf : letI := M.finiteIndex; LipschitzWith L f) {B : ℝ}
    (hB : 0 ≤ B) (hSupp : ∀ x, (∃ i, B < |x i|) → f x = 0) {t : ℝ} (ht : 1 ≤ t) :
    letI := M.finiteIndex
    ‖(∫ x, f x) - ∑ z ∈ meshIndices (M.profileSpacing t) 0 B, M.sampledProfile t f (fun _ => 1) z‖ ≤
      (L : ℝ)*t⁻¹*(2*(B+1))^Fintype.card M.Index := by
  letI := M.finiteIndex
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hs (i : M.Index) : 0 < M.profileSpacing t i := inv_pos.mpr (pow_pos ht₀ _)
  have hInv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h := meshError hf hB hSupp (M.profileSpacing t) 0 hs (inv_nonneg.mpr ht₀.le) hInv
    (M.profileSpacing_le ht)
  simpa only [M.profileSpacing_prod,sampledProfile,mul_one,mul_sum] using h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def windowProduct (side : Bool) (u x : M.Point ℝ) : M.Point ℝ :=
  if side then u*x else x*u

theorem windowProduct_delta (R : ℝ) (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (side : Bool) (u x : M.Point ℝ),
      ‖x.coord‖ ≤ R → ‖u.coord‖ ≤ 1 →
      ‖(M.windowProduct side u x).coord-x.coord‖ ≤ (K : ℝ)*‖u.coord‖ := by
  letI := M.finiteIndex
  let E := (M.Index → ℝ) × (M.Index → ℝ)
  let P (p : E) := ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  have hP : ContDiff ℝ ∞ P := contDiff_pi.mpr (M.contDiff_productCoord)
  obtain ⟨K,hK⟩ := hP.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  refine ⟨K,fun side u x hx hu => ?_⟩
  let x' := x.coord
  let u' := u.coord
  have hprod {a b : M.Index → ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
      (a,b) ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ha hb
  have h0 : ‖(0 : M.Index → ℝ)‖ ≤ R := by simp; linarith
  cases side
  · have h := hK.dist_le_mul (x',u') (hprod hx (hu.trans hR)) (x',0) (hprod hx h0)
    have hOne : P (x',0) = x' := by change (x*(1 : M.Point ℝ)).coord = _; simp [x']
    rw [hOne,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _),dist_eq_norm] at h
    exact h
  · have h := hK.dist_le_mul (u',x') (hprod (hu.trans hR) hx) (0,x') (hprod h0 hx)
    have hOne : P (0,x') = x' := by change ((1 : M.Point ℝ)*x).coord = _; simp [x']
    rw [hOne,Prod.dist_eq,dist_self,dist_zero_right,max_eq_left (norm_nonneg _),dist_eq_norm] at h
    exact h

theorem gauge_le_of_coord_norm {R : ℝ} (hR : 1 ≤ R) (x : M.Point ℝ) :
    letI := M.finiteIndex
    ‖x.coord‖ ≤ R → M.gauge x ≤ R := by
  letI := M.finiteIndex
  intro hx
  apply (M.gauge_le_iff x (by linarith)).mpr
  intro i
  have hi : |x.coord i| ≤ R := (norm_le_pi_norm x.coord i).trans hx
  exact hi.trans (by simpa using pow_le_pow_right₀ hR (M.positive i))

theorem coordNorm_le_of_gauge {R : ℝ} (hR : 1 ≤ R) (x : M.Point ℝ) :
    letI := M.finiteIndex
    M.gauge x ≤ R → ‖x.coord‖ ≤ R^d := by
  letI := M.finiteIndex
  intro hx
  have hR₀ : 0 ≤ R := by linarith
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg hR₀ _)).mpr
  exact fun i => ((M.gauge_le_iff x hR₀).mp hx i).trans (pow_le_pow_right₀ hR (M.bound i))

theorem profileTranslation_window (B : ℝ) (hB : 1 ≤ B) :
    letI := M.finiteIndex
    ∃ D ≥ B, ∀ (f : (M.Index → ℝ) → ℂ),
      (∀ x, B < ‖x‖ → f x = 0) →
      ∀ (side : Bool) (u x : M.Point ℝ), ‖u.coord‖ ≤ 1 → D < ‖x.coord‖ →
        f (M.windowProduct side u x).coord-f x.coord = 0 := by
  letI := M.finiteIndex
  let R := M.gaugeConstant*(B+1)
  have hR : B ≤ R := by
    have h := M.one_le_gaugeConstant
    nlinarith only [hB,h,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B+1 by linarith)]
  let D := max B (R^d)
  refine ⟨D,le_max_left _ _,fun f hf side u x hu hx => ?_⟩
  have hGu : M.gauge u⁻¹ ≤ 1 := (M.gauge_inv u).trans_le
    (M.gauge_le_of_coord_norm le_rfl u hu)
  have h₀ : f x.coord = 0 := hf _ ((le_max_left B _).trans_lt hx)
  have h₁ : f (M.windowProduct side u x).coord = 0 := by
    apply hf
    by_contra! h
    have hy := M.gauge_le_of_coord_norm hB (M.windowProduct side u x) h
    have hR' : M.gauge x ≤ R := by
      unfold windowProduct at hy
      cases side
      · have hmul := M.gauge_mul (x*u) u⁻¹
        rw [mul_inv_cancel_right] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_left (add_le_add hy hGu) (by linarith [M.one_le_gaugeConstant]))
      · have hmul := M.gauge_mul u⁻¹ (u*x)
        rw [inv_mul_cancel_left] at hmul
        have hy' : M.gauge (u*x) ≤ B := hy
        exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith only [hGu,hy'])
          (by linarith [M.one_le_gaugeConstant]))
    exact not_le_of_gt hx ((M.coordNorm_le_of_gauge (hB.trans hR) x hR').trans (le_max_right _ _))
  rw [h₀,h₁,sub_self]

def profileGrid (B t : ℝ) : Finset (M.Index → ℤ) :=
  letI := M.finiteIndex
  Fintype.piFinset fun i => Icc (-⌊B*t^M.weight i⌋) ⌊B*t^M.weight i⌋

theorem mem_profileGrid {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) (z : M.Index → ℤ) :
    letI := M.finiteIndex
    z ∈ M.profileGrid B t ↔ ‖meshNode (M.profileSpacing t) 0 z‖ ≤ B := by
  letI := M.finiteIndex
  rw [pi_norm_le_iff_of_nonneg hB]
  simp only [profileGrid,Fintype.mem_piFinset,mem_Icc,← abs_le,meshNode,profileSpacing,zero_add,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
  refine forall_congr' fun i => ?_
  have hPow := pow_pos ht (M.weight i)
  rw [Pi.zero_apply,zero_add]
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hPow.le),mul_comm ((t^M.weight i)⁻¹),
    ← div_eq_mul_inv,div_le_iff₀ hPow]
  have h : ((|(z i)| : ℤ) : ℝ) = |((z i : ℤ) : ℝ)| := Int.cast_abs
  rw [← h,Int.le_floor]

theorem card_profileGrid_le {B t : ℝ} (hB : 0 ≤ B) (ht : 1 ≤ t) :
    letI := M.finiteIndex
    ((M.profileGrid B t).card : ℝ) ≤ (2*B+1)^Fintype.card M.Index*t^M.homogeneousDimension := by
  letI := M.finiteIndex
  have hP : (∏ _ : M.Index, (2*B+1)) = (2*B+1)^Fintype.card M.Index := by simp
  rw [profileGrid,Fintype.card_piFinset,Nat.cast_prod,← hP,homogeneousDimension,
    ← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  rw [Int.card_Icc]
  have hT : 1 ≤ t^M.weight i := one_le_pow₀ ht
  have hFloor : 0 ≤ ⌊B*t^M.weight i⌋ := Int.floor_nonneg.mpr (by positivity)
  have hIn : 0 ≤ ⌊B*t^M.weight i⌋+1- -⌊B*t^M.weight i⌋ := by omega
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hIn]
  push_cast
  nlinarith only [Int.floor_le (B*t^M.weight i),hT]

theorem sampledProfile_translation {B : ℝ} (hB : 1 ≤ B) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {L : ℝ≥0} (f : (M.Index → ℝ) → ℂ), LipschitzWith L f →
      (∀ x, B < ‖x‖ → f x = 0) → ∀ {t ε : ℝ}, 1 ≤ t → 0 ≤ ε → ε ≤ 1 →
      ∀ (u : M.Point ℝ) (side : Bool), ‖u.coord‖ ≤ ε →
      (∑' z : M.Index → ℤ,
        ‖((t : ℂ)^M.homogeneousDimension)⁻¹ *
          (f (M.windowProduct side u ⟨meshNode (M.profileSpacing t) 0 z⟩).coord -
            f (meshNode (M.profileSpacing t) 0 z))‖) ≤ C*L*ε := by
  letI := M.finiteIndex
  obtain ⟨D,hD,hSupport⟩ := M.profileTranslation_window B hB
  have hD₁ : 1 ≤ D := hB.trans hD
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  obtain ⟨K,hMoves⟩ := M.windowProduct_delta D hD₁
  refine ⟨(2*D+1)^Fintype.card M.Index*K,by positivity,?_⟩
  intro L f hf hSupp t ε ht hε hε₁ u side hu
  let T := M.profileGrid D t
  let normPoint (z : M.Index → ℤ) : M.Point ℝ := ⟨meshNode (M.profileSpacing t) 0 z⟩
  let v (z : M.Index → ℤ) : ℝ :=
    ‖((t : ℂ)^M.homogeneousDimension)⁻¹ *
      (f (M.windowProduct side u (normPoint z)).coord-f (normPoint z).coord)‖
  have ht₀ := zero_lt_one.trans_le ht
  change ∑' z, v z ≤ _
  rw [tsum_eq_sum (s := T)]
  · have hMove (z : M.Index → ℤ) (hz : z ∈ T) : v z ≤
        (t^M.homogeneousDimension)⁻¹*((L : ℝ)*K*ε) := by
      have hNorm : ‖(normPoint z).coord‖ ≤ D := (M.mem_profileGrid hD₀ ht₀ z).mp hz
      have hδ := hMoves side u (normPoint z) hNorm (hu.trans hε₁)
      have h := hf.norm_sub_le (M.windowProduct side u (normPoint z)).coord (normPoint z).coord
      unfold v
      rw [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀.le]
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      calc
        _ ≤ (L : ℝ)*((K : ℝ)*‖u.coord‖) := mul_le_mul_of_nonneg_left hδ (by positivity)
        _ ≤ _ := by rw [mul_assoc]; gcongr
    refine (sum_le_sum hMove).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (M.card_profileGrid_le hD₀ ht) (by positivity)).trans_eq ?_
    field_simp
    <;> ring
  · intro z hz
    have hNorm : D < ‖(normPoint z).coord‖ := lt_of_not_ge
      (fun hc => hz ((M.mem_profileGrid hD₀ ht₀ z).mpr hc))
    simp [v,hSupport f hSupp side u (normPoint z) (hu.trans hε₁) hNorm]

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory
open scoped Classical NNReal ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def dilatedProfile (Q : ℝ) (ρ : (M.Index → ℝ) → ℝ) (x : M.Index → ℝ) : ℝ :=
  Q^M.homogeneousDimension*ρ (M.weightedDilation Q x)

theorem integral_dilatedProfile {Q : ℝ} (hQ : 0 < Q) (ρ : (M.Index → ℝ) → ℝ)
    (hρ : Measurable ρ) :
    letI := M.finiteIndex
    (∫ x, M.dilatedProfile Q ρ x) = ∫ x, ρ x := by
  letI := M.finiteIndex
  have he := congrArg (fun μ : Measure (M.Index → ℝ) => ∫ x, ρ x ∂μ)
    (M.map_volume_weightedDilation hQ)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity)] at he
  have hMeas : Measurable (M.weightedDilation Q) :=
    (M.weightedDilationMeasurableEquiv hQ.ne').measurable
  rw [integral_map hMeas.aemeasurable hρ.aestronglyMeasurable] at he
  simp only [dilatedProfile,integral_const_mul]
  exact he

theorem dilatedProfile_supported {Q B : ℝ} (hQ : 1 ≤ Q) (ρ : (M.Index → ℝ) → ℝ)
    (hρ : ∀ x, (∃ i, B < |x i|) → ρ x = 0) (x : M.Index → ℝ)
    (hx : ∃ i, B < |x i|) : M.dilatedProfile Q ρ x = 0 := by
  obtain ⟨i,hi⟩ := hx
  have h : B < |M.weightedDilation Q x i| := by
    change B < |Q^M.weight i*x i|
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact hi.trans_le (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hQ))
  rw [dilatedProfile,hρ _ ⟨i,h⟩,mul_zero]

theorem weightedDilation_lipschitz (Q : ℝ≥0) (hQ : 1 ≤ Q) :
    letI := M.finiteIndex
    LipschitzWith (Q^d) (M.weightedDilation Q) := by
  letI := M.finiteIndex
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(Q : ℝ)^M.weight i*x i-(Q : ℝ)^M.weight i*y i‖ ≤ (Q : ℝ)^d*‖x-y‖
  rw [← mul_sub,norm_mul]
  have he : ‖(Q : ℝ)^M.weight i‖ = (Q : ℝ)^M.weight i := by
    exact Real.norm_of_nonneg (pow_nonneg Q.property _)
  rw [he]
  exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hQ) (M.bound i)) (norm_le_pi_norm (x-y) i)
    (norm_nonneg _) (pow_nonneg Q.property _)

theorem dilatedProfile_lipschitz (Q : ℝ≥0) (hQ : 1 ≤ Q) (ρ : (M.Index → ℝ) → ℝ) {L : ℝ≥0}
    (hρ : letI := M.finiteIndex; LipschitzWith L ρ) :
    letI := M.finiteIndex
    LipschitzWith (Q^M.homogeneousDimension*(L*Q^d)) (M.dilatedProfile Q ρ) := by
  letI := M.finiteIndex
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (hρ.comp (M.weightedDilation_lipschitz Q hQ)).dist_le_mul x y
  rw [Real.dist_eq] at h ⊢
  simp only [dilatedProfile,← mul_sub,abs_mul,NNReal.coe_mul,
    NNReal.coe_pow]
  have hScale : 0 ≤ (Q : ℝ)^M.homogeneousDimension := pow_nonneg Q.property _
  rw [abs_of_nonneg hScale,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hScale

def convolvedProfile (μ : Measure (M.Index → ℝ)) (ρ : (M.Index → ℝ) → ℝ) (x : M.Index → ℝ) : ℝ :=
  ∫ a, ρ (M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹ x) ∂μ

theorem convolvedProfile_nonneg (μ : Measure (M.Index → ℝ)) (ρ : (M.Index → ℝ) → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (x : M.Index → ℝ) : 0 ≤ M.convolvedProfile μ ρ x :=
  integral_nonneg fun _ => hρ _

theorem integral_convolvedProfile (μ : Measure (M.Index → ℝ)) [IsProbabilityMeasure μ]
    (ρ : (M.Index → ℝ) → ℝ) (hρ : letI := M.finiteIndex; Integrable ρ volume)
    (hMeas : letI := M.finiteIndex; Measurable (fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
      ρ (M.realRightTranslation (⟨p.2⟩ : M.Point ℝ)⁻¹ p.1))) :
    letI := M.finiteIndex
    (∫ x, M.convolvedProfile μ ρ x) = ∫ x, ρ x := by
  letI := M.finiteIndex
  let F (x a : M.Index → ℝ) := ρ (M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹ x)
  have hTranslate (a : M.Index → ℝ) (u : (M.Index → ℝ) → ℝ) (hu : Integrable u volume) :
      (∫ x, u (M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹ x)) = ∫ x, u x := by
    let v := M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹
    have hv : MeasurePreserving v volume volume := M.realRightTranslation_preserves _
    have hm : AEStronglyMeasurable u (Measure.map v volume) := by
      rw [hv.map_eq]
      exact hu.aestronglyMeasurable
    rw [← integral_map hv.measurable.aemeasurable hm,hv.map_eq]
  have hF₁ (a : M.Index → ℝ) : Integrable (fun x => F x a) volume :=
    (M.realRightTranslation_preserves (⟨a⟩ : M.Point ℝ)⁻¹).integrable_comp_of_integrable hρ
  have hEq (a : M.Index → ℝ) : (∫ x, F x a) = ∫ x, ρ x := by
    exact hTranslate a ρ hρ
  have hNormEq (a : M.Index → ℝ) : (∫ x, ‖F x a‖) = ∫ x, ‖ρ x‖ := by
    exact hTranslate a (fun x => ‖ρ x‖) hρ.norm
  have hInt : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff' hMeas.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hF₁,?_⟩
    have hFun : (fun a => ∫ x, ‖F x a‖) = fun _ => ∫ x, ‖ρ x‖ := funext hNormEq
    rw [hFun]
    exact integrable_const _
  change (∫ x, ∫ a, F x a ∂μ) = _
  rw [integral_integral_swap hInt]
  simp_rw [hEq]
  simp

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace NilpotentActions

theorem contDiff_integral_of_compact_parameters
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] (S : Set P) (hS : IsCompact S) (hμ : ∀ᵐ a ∂μ, a ∈ S)
    (F : E × P → ℝ) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun x => ∫ a, F (x,a) ∂μ) := by
  let D (p : E × P) : E →L[ℝ] ℝ :=
    (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E P)
  have hD : Continuous D :=
    (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hFM (x : E) : AEStronglyMeasurable (fun a => F (x,a)) μ :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDM (x : E) : AEStronglyMeasurable (fun a => D (x,a)) μ :=
    (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hInt (x : E) : Integrable (fun a => F (x,a)) μ := by
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
      (hF.continuous.comp (continuous_const.prodMk continuous_id) :
        Continuous (fun a : P => F (x,a))).continuousOn
    exact Integrable.of_bound (hFM x) C (hμ.mono fun a ha => hC a ha)
  have hLocal (x : E) : ∃ C, ∀ᵐ a ∂μ, ∀ y ∈ Metric.ball x 1, ‖D (y,a)‖ ≤ C := by
    obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hS).exists_bound_of_continuousOn hD.continuousOn
    exact ⟨C,hμ.mono fun a ha y hy => hC (y,a) ⟨Metric.ball_subset_closedBall hy,ha⟩⟩
  have hDeriv (x : E) (a : P) : HasFDerivAt (fun y => F (y,a)) (D (x,a)) x := by
    have hin : HasFDerivAt (fun y : E => (y,a)) (ContinuousLinearMap.inl ℝ E P) x := by
      have he :
          (⇑(ContinuousLinearMap.inl ℝ E P) + (fun _ => (0,a))) = (fun y : E => (y,a)) := by
        funext y
        change (y+0,(0 : P)+a) = (y,a)
        simp
      simpa only [he,add_zero] using
        (ContinuousLinearMap.inl ℝ E P).hasFDerivAt.add (hasFDerivAt_const (0,a) x)
    exact (hF.differentiable_one (x,a)).hasFDerivAt.comp x hin
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun x => ∫ a, D (x,a) ∂μ,continuous_iff_continuousAt.mpr fun x => ?_,fun x => ?_⟩
  · obtain ⟨C,hC⟩ := hLocal x
    apply continuousAt_of_dominated (bound := fun _ : P => C) (Eventually.of_forall hDM) ?_
      (integrable_const _) (Eventually.of_forall fun a => ?_)
    · filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
      exact hC.mono fun a ha => ha y hy
    · exact (hD.comp (continuous_id.prodMk continuous_const)).continuousAt
  · obtain ⟨C,hC⟩ := hLocal x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)) (Eventually.of_forall hFM) (hInt x) (hDM x)
      hC (integrable_const _) (Eventually.of_forall fun a y _ => hDeriv y a)

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ContDiff NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem convolvedProfile_supported (μ : Measure (M.Index → ℝ)) (ρ : (M.Index → ℝ) → ℝ)
    {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hμ : letI := M.finiteIndex; ∀ᵐ a ∂μ, ‖a‖ ≤ R)
    (hρ : letI := M.finiteIndex; ∀ x, B < ‖x‖ → ρ x = 0) :
    letI := M.finiteIndex
    ∀ x, (M.gaugeConstant*(B+R))^d < ‖x‖ → M.convolvedProfile μ ρ x = 0 := by
  letI := M.finiteIndex
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with a ha
  let y : M.Point ℝ := ⟨x⟩
  let u : M.Point ℝ := ⟨a⟩
  let v := y*u⁻¹
  change ρ v.coord = 0
  apply hρ
  by_contra! hv
  have hv' := M.gauge_le_of_coord_norm hB v hv
  have hu' := M.gauge_le_of_coord_norm hR u ha
  have ho := M.gauge_mul v u
  change M.gauge ((y*u⁻¹)*u) ≤ _ at ho
  rw [inv_mul_cancel_right] at ho
  have hC₀ : 0 ≤ M.gaugeConstant := zero_le_one.trans M.one_le_gaugeConstant
  have hC₁ : 1 ≤ M.gaugeConstant*(B+R) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr M.one_le_gaugeConstant) (show 0 ≤ B+R by linarith)]
  have hy := ho.trans (mul_le_mul_of_nonneg_left (add_le_add hv' hu') hC₀)
  exact not_le_of_gt hx (M.coordNorm_le_of_gauge hC₁ y hy)

set_option maxHeartbeats 2300000 in
theorem convolvedProfile_integrand_contDiff (ρ : (M.Index → ℝ) → ℝ)
    (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ) :
    letI := M.finiteIndex
    ContDiff ℝ 1 (fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
      ρ (M.realRightTranslation (⟨p.2⟩ : M.Point ℝ)⁻¹ p.1)) := by
  letI := M.finiteIndex
  let P (p : (M.Index → ℝ) × (M.Index → ℝ)) :=
    ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  let N (p : (M.Index → ℝ) × (M.Index → ℝ)) := (p.1,-p.2)
  have hP : ContDiff ℝ ∞ P := contDiff_pi.mpr M.contDiff_productCoord
  have hN : ContDiff ℝ 1 N := by unfold N; fun_prop
  have hP₁ : ContDiff ℝ 1 P := hP.of_le (by simp)
  change ContDiff ℝ 1 (ρ ∘ P ∘ N)
  exact hρ.comp (hP₁.comp hN)

theorem convolvedProfile_contDiff (μ : Measure (M.Index → ℝ)) [IsFiniteMeasure μ]
    (ρ : (M.Index → ℝ) → ℝ) (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    {R : ℝ} (hμ : letI := M.finiteIndex; ∀ᵐ a ∂μ, ‖a‖ ≤ R) :
    letI := M.finiteIndex
    ContDiff ℝ 1 (M.convolvedProfile μ ρ) := by
  letI := M.finiteIndex
  exact contDiff_integral_of_compact_parameters μ (Metric.closedBall 0 R)
    (isCompact_closedBall _ _) (hμ.mono fun a ha => mem_closedBall_zero_iff.mpr ha) _
    (M.convolvedProfile_integrand_contDiff ρ hρ)

set_option maxHeartbeats 1100000 in
theorem convolvedProfile_localLipschitz (T : ℝ) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (μ : Measure (M.Index → ℝ)) [IsProbabilityMeasure μ],
      (∀ᵐ a ∂μ, ‖a‖ ≤ T) →
      ∀ (ρ : (M.Index → ℝ) → ℝ) (L : ℝ≥0) (B : ℝ), LipschitzWith L ρ →
      (∀ x, ‖ρ x‖ ≤ B) →
      LipschitzOnWith (L*K) (M.convolvedProfile μ ρ) (Metric.closedBall 0 T) := by
  letI := M.finiteIndex
  obtain ⟨K,hK⟩ := M.realRightTranslation_lipschitz T
  refine ⟨K,?_⟩
  intro μ hProb hμ ρ L B hρ hB
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let F (x a : M.Index → ℝ) := ρ (M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹ x)
  have hProd : Continuous (fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
      ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord) :=
    (contDiff_pi.mpr M.contDiff_productCoord).continuous
  have hInt (z : M.Index → ℝ) : Integrable (F z) μ := by
    have hPair : Continuous (fun a : M.Index → ℝ => (z,-a)) := by fun_prop
    have hc : Continuous (F z) := hρ.continuous.comp (hProd.comp hPair)
    exact Integrable.of_bound hc.aestronglyMeasurable B (Eventually.of_forall fun a => hB _)
  change dist (∫ a, F x a ∂μ) (∫ a, F y a ∂μ) ≤ _
  rw [dist_eq_norm,← integral_sub (hInt x) (hInt y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hPoint : ∀ᵐ a ∂μ, ‖F x a-F y a‖ ≤ ((L*K : ℝ≥0) : ℝ)*dist x y := by
    filter_upwards [hμ] with a ha
    let u : M.Point ℝ := ⟨a⟩
    have hu : ‖u⁻¹.coord‖ ≤ T := by
      change ‖-a‖ ≤ T
      rwa [norm_neg]
    have h₁ := hρ.dist_le_mul (M.realRightTranslation u⁻¹ x) (M.realRightTranslation u⁻¹ y)
    have h₂ := (hK u⁻¹ hu).dist_le_mul x hx y hy
    rw [dist_eq_norm] at h₁
    push_cast
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ L.property)
  exact (integral_mono_ae ((hInt x).sub (hInt y)).norm (integrable_const _) hPoint).trans_eq
    (by simp)

set_option maxHeartbeats 1100000 in
/-- The local translation bound extends over the whole coordinate space because
the convolved density vanishes on a neighborhood of each point outside its support bound. -/
theorem convolvedProfile_globalLipschitz {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (μ : Measure (M.Index → ℝ)) [IsProbabilityMeasure μ],
      (∀ᵐ a ∂μ, ‖a‖ ≤ R) →
      ∀ (ρ : (M.Index → ℝ) → ℝ) (L : ℝ≥0) (N : ℝ),
      ContDiff ℝ 1 ρ → LipschitzWith L ρ → (∀ x, ‖ρ x‖ ≤ N) →
      (∀ x, B < ‖x‖ → ρ x = 0) →
      LipschitzWith (L*K) (M.convolvedProfile μ ρ) := by
  letI := M.finiteIndex
  let D := (M.gaugeConstant*(B+R))^d
  let T := max R (D+1)
  obtain ⟨K,hK⟩ := M.convolvedProfile_localLipschitz T
  refine ⟨K,?_⟩
  intro μ hProb hμ ρ L N hd hl hn hs
  have hc := M.convolvedProfile_contDiff μ ρ hd hμ
  have hd' := hc.differentiable (by norm_num)
  have hLoc := hK μ (hμ.mono fun a ha => ha.trans (le_max_left _ _)) ρ L N hl hn
  have hD := M.convolvedProfile_supported μ ρ hB hR hμ hs
  apply lipschitzWith_of_nnNorm_fderiv_le hd'
  intro x
  change ‖fderiv ℝ (M.convolvedProfile μ ρ) x‖ ≤ ((L*K : ℝ≥0) : ℝ)
  by_cases hx : ‖x‖ < T
  · apply norm_fderiv_le_of_lipschitzOn ℝ _ hLoc
    exact Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hx)
  · have hDx : D < ‖x‖ :=
      (lt_add_one D).trans_le ((le_max_right R (D+1)).trans (le_of_not_gt hx))
    have hOpen : IsOpen {y : M.Index → ℝ | D < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hNhds : {y : M.Index → ℝ | D < ‖y‖} ∈ 𝓝 x := hOpen.mem_nhds hDx
    have hEv : M.convolvedProfile μ ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono hNhds hD
    rw [hEv.fderiv_eq]
    simp <;> positivity

theorem dilatedProfile_contDiff (Q : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ) :
    letI := M.finiteIndex
    ContDiff ℝ 1 (M.dilatedProfile Q ρ) := by
  letI := M.finiteIndex
  have hD : ContDiff ℝ 1 (M.weightedDilation Q) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 1 (fun x : M.Index → ℝ => Q^M.weight i*x i)
    exact contDiff_const.mul (contDiff_apply ℝ (fun _ : M.Index => ℝ) i)
  exact contDiff_const.mul (hρ.comp hD)

theorem dilatedProfile_zero_outside {Q : ℝ} (hQ : 1 ≤ Q) {B : ℝ} (hB : 0 ≤ B)
    (ρ : (M.Index → ℝ) → ℝ) (hs : letI := M.finiteIndex; ∀ x, B < ‖x‖ → ρ x = 0) :
    letI := M.finiteIndex
    ∀ x, B < ‖x‖ → M.dilatedProfile Q ρ x = 0 := by
  letI := M.finiteIndex
  intro x hx
  have hSupp (y : M.Index → ℝ) (hy : ∃ i, B < |y i|) : ρ y = 0 := by
    obtain ⟨i,hi⟩ := hy
    exact hs y (hi.trans_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i))
  have hNode : ∃ i, B < |x i| := by
    by_contra! hn
    exact hx.not_ge ((pi_norm_le_iff_of_nonneg hB).mpr fun i => by
      simpa only [Real.norm_eq_abs] using hn i)
  exact M.dilatedProfile_supported hQ ρ hSupp x hNode

set_option maxHeartbeats 1100000 in
/-- The constants and support radius precede the dilation parameter and are uniform for both profiles. -/
theorem profileBounds {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (μ : Measure (M.Index → ℝ)) [IsProbabilityMeasure μ]
    (hμ : letI := M.finiteIndex; ∀ᵐ a ∂μ, ‖a‖ ≤ R)
    (ρ : (M.Index → ℝ) → ℝ) (L : ℝ≥0) (N : ℝ)
    (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ ∧ LipschitzWith L ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x, ‖ρ x‖ ≤ N) ∧ (∀ x, B < ‖x‖ → ρ x = 0) ∧ (∫ x, ρ x) = 1) :
    letI := M.finiteIndex
    ∃ D ≥ 1, ∃ K : ℝ≥0, ∀ (Q : ℝ≥0), 1 ≤ Q →
      ∀ (f : (M.Index → ℝ) → ℝ),
      (f = M.dilatedProfile Q ρ ∨ f = M.convolvedProfile μ (M.dilatedProfile Q ρ)) →
      ContDiff ℝ 1 f ∧ LipschitzWith (K*Q^(M.homogeneousDimension+d)) f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, ‖f x‖ ≤ (Q : ℝ)^M.homogeneousDimension*N) ∧
      (∀ x, D < ‖x‖ → f x = 0) ∧ (∫ x, f x) = 1 := by
  letI := M.finiteIndex
  obtain ⟨hd,hl,hn,hN,hs,hm⟩ := hρ
  obtain ⟨K,hK⟩ := M.convolvedProfile_globalLipschitz hB hR
  let D := max B ((M.gaugeConstant*(B+R))^d)
  refine ⟨D,hB.trans (le_max_left _ _),L*max 1 K,?_⟩
  intro Q hQ f hf
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  let ρQ := M.dilatedProfile Q ρ
  have hdQ : ContDiff ℝ 1 ρQ := M.dilatedProfile_contDiff Q ρ hd
  have hsQ : ∀ x, B < ‖x‖ → ρQ x = 0 := M.dilatedProfile_zero_outside hQr (by linarith) ρ hs
  have hIntQ : Integrable ρQ volume := hdQ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 B) fun x hx =>
      hsQ x (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)))
  have hMassQ : (∫ x, ρQ x) = 1 :=
    (M.integral_dilatedProfile (by linarith : 0 < (Q : ℝ)) ρ hd.continuous.measurable).trans hm
  have hnQ (x) : 0 ≤ ρQ x := mul_nonneg (pow_nonneg Q.property _) (hn _)
  have hNQ (x) : ‖ρQ x‖ ≤ (Q : ℝ)^M.homogeneousDimension*N := by
    have hNorm : ‖(Q : ℝ)^M.homogeneousDimension‖ = (Q : ℝ)^M.homogeneousDimension :=
      Real.norm_of_nonneg (pow_nonneg Q.property _)
    rw [show ρQ x = (Q : ℝ)^M.homogeneousDimension*ρ (M.weightedDilation Q x) from rfl,
      norm_mul,hNorm]
    exact mul_le_mul_of_nonneg_left (hN _) (pow_nonneg Q.property _)
  have hlQ : LipschitzWith (L*Q^(M.homogeneousDimension+d)) ρQ := by
    simpa only [pow_add,mul_left_comm] using M.dilatedProfile_lipschitz Q hQ ρ hl
  have hLC (x : ℝ≥0) (hx : x ≤ max 1 K) :
      (L*Q^(M.homogeneousDimension+d))*x ≤ L*max 1 K*Q^(M.homogeneousDimension+d) := by
    rw [mul_right_comm L]
    gcongr
  rcases hf with rfl | rfl
  · refine ⟨hdQ,hlQ.weaken ?_,hnQ,hNQ,fun x hx => hsQ x ((le_max_left _ _).trans_lt hx),hMassQ⟩
    simpa only [mul_one] using hLC 1 (le_max_left _ _)
  · refine ⟨M.convolvedProfile_contDiff μ ρQ hdQ hμ,
      (hK μ hμ ρQ _ _ hdQ hlQ hNQ hsQ).weaken (hLC K (le_max_right _ _)),
      M.convolvedProfile_nonneg μ ρQ hnQ,?_,?_,?_⟩
    · intro x
      unfold convolvedProfile
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun a => ρQ (M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹ x))
        (Eventually.of_forall fun _ => hNQ _)
      simpa using h
    · exact fun x hx => M.convolvedProfile_supported μ ρQ hB hR hμ hsQ x
        ((le_max_right _ _).trans_lt hx)
    · exact (M.integral_convolvedProfile μ ρQ hIntQ
        (M.convolvedProfile_integrand_contDiff ρQ hdQ).continuous.measurable).trans hMassQ

theorem sampledProbabilityProfile_bounds {B : ℝ} (hB : 1 ≤ B) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ (f : (M.Index → ℝ) → ℝ) (L : ℝ≥0), LipschitzWith L f →
      (∀ x, B < ‖x‖ → f x = 0) → (∫ x, f x) = 1 →
      ∀ {t : ℝ}, 1 ≤ t →
      ‖(1 : ℂ) - ∑ z ∈ meshIndices (M.profileSpacing t) 0 B,
        M.sampledProfile t (fun x => (f x : ℂ)) (fun _ => 1) z‖ ≤ C*L/t ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ (u : M.Point ℝ) (side : Bool), ‖u.coord‖ ≤ ε →
        (∑' z : M.Index → ℤ,
          ‖((t : ℂ)^M.homogeneousDimension)⁻¹ *
            ((f (M.windowProduct side u ⟨meshNode (M.profileSpacing t) 0 z⟩).coord : ℂ) -
              (f (meshNode (M.profileSpacing t) 0 z) : ℂ))‖) ≤ C*L*ε := by
  letI := M.finiteIndex
  let A : ℝ := (2*(B+1))^Fintype.card M.Index
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨C,hC,hTrans⟩ := M.sampledProfile_translation hB
  refine ⟨max A C,hA.trans (le_max_left _ _),?_⟩
  intro f L hl hs hm t ht
  let g (x : M.Index → ℝ) : ℂ := f x
  have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,show g x-g y = ((f x-f y : ℝ) : ℂ) by simp [g],Complex.norm_real]
    exact hl.norm_sub_le x y
  have hg₀ (x) (hx : B < ‖x‖) : g x = 0 := by simp [g,hs x hx]
  have hgi : (∫ x, g x) = 1 := by
    rw [show (∫ x, g x) = ↑(∫ x, f x) from integral_complex_ofReal,hm,Complex.ofReal_one]
  refine ⟨?_,?_⟩
  · have h := M.sampledProfile_mass hg (zero_le_one.trans hB) (fun x hx => by
      obtain ⟨i,hi⟩ := hx
      exact hg₀ x (hi.trans_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i))) ht
    rw [hgi] at h
    refine h.trans ?_
    calc
      _ = A*L/t := by dsimp [A]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) L.property) (by linarith)
  · intro ε hε hε₁ u side hu
    exact (hTrans g hg hg₀ ht hε hε₁ u side hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) L.property) hε)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal
namespace NilpotentActions

def coordinateResidueGrid (ι : Type*) (q : ℕ) (hq : 0 < q) :
    ((ι → Fin q) × (ι → ℤ)) ≃ (ι → ℤ) where
  toFun p i := residueGridEquiv q hq (p.1 i,p.2 i)
  invFun z := (fun i => ((residueGridEquiv q hq).symm (z i)).1,
    fun i => ((residueGridEquiv q hq).symm (z i)).2)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv z := by funext i; simp

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def profileResidueOffset {q : ℕ} (t : ℝ) (a : M.Index → Fin q) : M.Index → ℝ :=
  fun i => (a i).val*M.profileSpacing t i

theorem meshNode_profileResidueGrid {q : ℕ} (hq : 0 < q) (t : ℝ)
    (a : M.Index → Fin q) (m : M.Index → ℤ) :
    meshNode (fun i => q*M.profileSpacing t i) (M.profileResidueOffset t a) m =
      meshNode (M.profileSpacing t) 0 (coordinateResidueGrid M.Index q hq (a,m)) := by
  funext i
  simp only [meshNode,profileResidueOffset,coordinateResidueGrid,residueGridEquiv,Equiv.coe_fn_mk,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Pi.zero_apply,zero_add]
  ring

set_option maxHeartbeats 850000 in
theorem profileGrid_sum_by_residues {q : ℕ} (hq : 0 < q) {t B : ℝ}
    (ht : 0 < t) (hB : 0 ≤ B) (F : (M.Index → ℝ) → ℂ)
    (hs : letI := M.finiteIndex; ∀ x, B < ‖x‖ → F x = 0)
    (χ : (M.Index → Fin q) → ℂ) :
    letI := M.finiteIndex
    let h (i : M.Index) := q*M.profileSpacing t i
    (∑ z ∈ M.profileGrid B t, χ (fun i => residueDigit q hq (z i))*F (meshNode (M.profileSpacing t) 0 z)) =
      ∑ a : M.Index → Fin q, χ a*∑ m ∈ meshIndices h (M.profileResidueOffset t a) B,
        F (meshNode h (M.profileResidueOffset t a) m) := by
  letI := M.finiteIndex
  intro h
  let e := coordinateResidueGrid M.Index q hq
  let I (a : M.Index → Fin q) := meshIndices h (M.profileResidueOffset t a) B
  let J (a : M.Index → Fin q) := (I a).filter (fun m => e (a,m) ∈ M.profileGrid B t)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hPos (i : M.Index) : 0 < h i := mul_pos hq₀ (inv_pos.mpr (pow_pos ht _))
  have hNode (a : M.Index → Fin q) (m : M.Index → ℤ) :
      meshNode h (M.profileResidueOffset t a) m = meshNode (M.profileSpacing t) 0 (e (a,m)) :=
    M.meshNode_profileResidueGrid hq t a m
  have hj (a : M.Index → Fin q) (m : M.Index → ℤ) : m ∈ J a ↔ e (a,m) ∈ M.profileGrid B t := by
    refine ⟨fun hm => (mem_filter.mp hm).2,fun hm => mem_filter.mpr ⟨?_,hm⟩⟩
    apply (mem_meshIndices hPos).mpr
    rw [hNode]
    have hNorm := (M.mem_profileGrid hB ht _).mp hm
    intro i
    have hCoord := (pi_norm_le_iff_of_nonneg hB).mp hNorm i
    rw [Real.norm_eq_abs,abs_le] at hCoord
    exact ⟨by linarith [hCoord.1],hCoord.2⟩
  have hF (a : M.Index → Fin q) :
      (∑ m ∈ J a, F (meshNode h (M.profileResidueOffset t a) m)) =
        ∑ m ∈ I a, F (meshNode h (M.profileResidueOffset t a) m) := by
    refine sum_subset (filter_subset _ _) fun m _ hm => ?_
    apply hs
    rw [hNode]
    exact lt_of_not_ge fun hBound => hm ((hj a m).mpr ((M.mem_profileGrid hB ht _).mpr hBound))
  change _ = ∑ a : M.Index → Fin q, χ a*∑ m ∈ I a, F (meshNode h (M.profileResidueOffset t a) m)
  simp_rw [← hF,mul_sum]
  rw [sum_sigma' univ J (fun a m => χ a*F (meshNode h (M.profileResidueOffset t a) m))]
  symm
  apply sum_equiv (Equiv.sigmaEquivProd _ _ |>.trans e)
  · rintro ⟨a,m⟩
    simp only [mem_sigma,mem_univ,true_and]
    exact hj a m
  · rintro ⟨a,m⟩ _
    have he : (fun i => residueDigit q hq (e (a,m) i)) = a :=
      congrArg Prod.fst (e.symm_apply_apply (a,m))
    rw [hNode,show (Equiv.sigmaEquivProd _ _ |>.trans e) ⟨a,m⟩ = e (a,m) from rfl,he]

theorem profileResidueMesh_error {q : ℕ} (hq : 0 < q) {t B : ℝ}
    (ht : 1 ≤ t) (hqt : (q : ℝ) ≤ t) (hB : 0 ≤ B)
    {F : (M.Index → ℝ) → ℂ} {L : ℝ≥0} (hF : letI := M.finiteIndex; LipschitzWith L F)
    (hs : ∀ x, (∃ i, B < |x i|) → F x = 0) (a : M.Index → Fin q) :
    letI := M.finiteIndex
    let h (i : M.Index) := q*M.profileSpacing t i
    ‖(∫ x, F x)-((q : ℂ)^Fintype.card M.Index)*((t : ℂ)^M.homogeneousDimension)⁻¹ *
      ∑ m ∈ meshIndices h (M.profileResidueOffset t a) B, F (meshNode h (M.profileResidueOffset t a) m)‖ ≤
        (L : ℝ)*((q : ℝ)/t)*(2*(B+1))^Fintype.card M.Index := by
  letI := M.finiteIndex
  intro h
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have ht₀ := zero_lt_one.trans_le ht
  have hPos (i : M.Index) : 0 < h i := mul_pos hq₀ (inv_pos.mpr (pow_pos ht₀ _))
  have hSq (i : M.Index) : h i ≤ (q : ℝ)/t := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (M.profileSpacing_le ht i) hq₀.le
  have hProd : (∏ i : M.Index, (h i : ℂ)) =
      ((q : ℂ)^Fintype.card M.Index)*((t : ℂ)^M.homogeneousDimension)⁻¹ := by
    simp only [h,Complex.ofReal_mul,Complex.ofReal_natCast,prod_mul_distrib,prod_const,
      card_univ,M.profileSpacing_prod]
  have he := meshError hF hB hs h (M.profileResidueOffset t a) hPos (by positivity : 0 ≤ (q : ℝ)/t)
    ((div_le_one ht₀).mpr hqt) hSq
  rwa [hProd] at he

set_option maxHeartbeats 1000000 in
/-- Replacing the sum on every residue class by its integral leaves the uniform
average of the periodic weight. The error uses only that weight's sup norm. -/
theorem profileResidueSum_error {q : ℕ} (hq : 0 < q) {t B : ℝ}
    (ht : 1 ≤ t) (hqt : (q : ℝ) ≤ t) (hB : 0 ≤ B)
    {F : (M.Index → ℝ) → ℂ} {L : ℝ≥0} (hF : letI := M.finiteIndex; LipschitzWith L F)
    (hs : letI := M.finiteIndex; ∀ x, B < ‖x‖ → F x = 0)
    (χ : (M.Index → Fin q) → ℂ) {N : ℝ} (hN : ∀ a, ‖χ a‖ ≤ N) :
    letI := M.finiteIndex
    ‖((t : ℂ)^M.homogeneousDimension)⁻¹ * (∑ z ∈ M.profileGrid B t,
      χ (fun i => residueDigit q hq (z i))*F (meshNode (M.profileSpacing t) 0 z)) -
        (∫ x, F x)*(((q : ℂ)^Fintype.card M.Index)⁻¹ * ∑ a : M.Index → Fin q, χ a)‖ ≤
      N*(L : ℝ)*((q : ℝ)/t)*(2*(B+1))^Fintype.card M.Index := by
  letI := M.finiteIndex
  let h (i : M.Index) := q*M.profileSpacing t i
  let Z (a : M.Index → Fin q) := ∑ m ∈ meshIndices h (M.profileResidueOffset t a) B,
    F (meshNode h (M.profileResidueOffset t a) m)
  let Nq := Fintype.card M.Index
  let dt := ((t : ℂ)^M.homogeneousDimension)⁻¹
  let dq := (q : ℂ)^Nq
  let I := ∫ x, F x
  let W := (L : ℝ)*((q : ℝ)/t)*(2*(B+1))^Nq
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hs' (x) (hx : ∃ i, B < |x i|) : F x = 0 := by
    obtain ⟨i,hi⟩ := hx
    exact hs x (hi.trans_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i))
  have hdq : dq ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have hEq : dt*(∑ a : M.Index → Fin q, χ a*Z a)-I*(dq⁻¹*∑ a : M.Index → Fin q, χ a) =
      dq⁻¹*∑ a : M.Index → Fin q, χ a*(dq*dt*Z a-I) := by
    rw [← mul_assoc I,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    field_simp [hdq] <;> ring
  rw [M.profileGrid_sum_by_residues hq (zero_lt_one.trans_le ht) hB F hs χ]
  change ‖dt*(∑ a : M.Index → Fin q, χ a*Z a)-I*(dq⁻¹*∑ a : M.Index → Fin q, χ a)‖ ≤ _
  rw [hEq,norm_mul]
  have hRow (a : M.Index → Fin q) : ‖χ a*(dq*dt*Z a-I)‖ ≤ N*W := by
    rw [norm_mul,norm_sub_rev]
    have he := M.profileResidueMesh_error hq ht hqt hB hF hs' a
    exact mul_le_mul (hN a) he (norm_nonneg _) ((norm_nonneg _).trans (hN a))
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => hRow a))
    (norm_nonneg _)).trans_eq ?_
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,dq,
    norm_inv,norm_pow,Complex.norm_natCast,Nat.cast_pow]
  dsimp only [Nq,W]
  field_simp
  <;> ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def profileConvolutionIntegrand (f l : (M.Index → ℝ) → ℂ) (u : M.Point ℝ)
    (v : M.Index → ℝ) : ℂ := f v*l (u*(⟨v⟩ : M.Point ℝ)⁻¹).coord

theorem profileConvolutionIntegrand_lipschitz (R : ℝ) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (f l : (M.Index → ℝ) → ℂ) (Lf Ll Nf Nl : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith Ll l → (∀ v, ‖f v‖ ≤ Nf) → (∀ v, ‖l v‖ ≤ Nl) →
      (∀ v, R < ‖v‖ → f v = 0) →
      ∀ (u : M.Point ℝ), ‖u.coord‖ ≤ R →
      LipschitzWith (Nl*Lf+Nf*Ll*K) (M.profileConvolutionIntegrand f l u) := by
  letI := M.finiteIndex
  let V := (M.Index → ℝ) × (M.Index → ℝ)
  let P (p : V) := ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  have hP : ContDiff ℝ ∞ P := contDiff_pi.mpr M.contDiff_productCoord
  obtain ⟨K,hK⟩ := hP.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall (0 : V) R)
    (isCompact_closedBall (0 : V) R)
  refine ⟨K,?_⟩
  intro f l Lf Ll Nf Nl hLf hLl hNf hNl hs u hu
  let Q (x : M.Index → ℝ) := (u*(⟨x⟩ : M.Point ℝ)⁻¹).coord
  have hQ (x y : M.Index → ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖Q x-Q y‖ ≤ (K : ℝ)*‖x-y‖ := by
    have hIn (z : M.Index → ℝ) (hz : ‖z‖ ≤ R) : (u.coord,-z) ∈ Metric.closedBall (0 : V) R := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,norm_neg]
      exact max_le hu hz
    have he := hK.dist_le_mul (u.coord,-x) (hIn x hx) (u.coord,-y) (hIn y hy)
    rw [Prod.dist_eq,dist_self,dist_neg_neg,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at he
    exact he
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖f x*l (Q x)-f y*l (Q y)‖ ≤ ((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*‖x-y‖
  push_cast
  have hSmall (z v : M.Index → ℝ) (hz : R < ‖z‖) :
      ‖f v*l (Q v)-f z*l (Q z)‖ ≤ (Nl : ℝ)*Lf*‖v-z‖ := by
    rw [hs z hz,zero_mul,sub_zero,norm_mul,← sub_zero (f v),← hs z hz]
    exact (mul_le_mul (hLf.norm_sub_le v z) (hNl _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  by_cases hx : ‖x‖ ≤ R
  · by_cases hy : ‖y‖ ≤ R
    · rw [show f x*l (Q x)-f y*l (Q y) =
          (f x-f y)*l (Q x)+f y*(l (Q x)-l (Q y)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have hf := mul_le_mul (hLf.norm_sub_le x y) (hNl (Q x)) (norm_nonneg _) (by positivity)
      have hl := (hLl.norm_sub_le (Q x) (Q y)).trans (mul_le_mul_of_nonneg_left (hQ x y hx hy) Ll.property)
      have hl' := mul_le_mul (hNf y) hl (norm_nonneg _) Nf.property
      exact (add_le_add hf hl').trans_eq (by ring)
    · exact (hSmall y x (lt_of_not_ge hy)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · rw [norm_sub_rev,norm_sub_rev x y]
    exact (hSmall x y (lt_of_not_ge hx)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))

theorem profileConvolutionIntegrand_zero_outside {R : ℝ} (hR : 1 ≤ R)
    (f l : (M.Index → ℝ) → ℂ)
    (h : letI := M.finiteIndex; ∀ x, R < ‖x‖ → f x = 0 ∧ l x = 0) :
    letI := M.finiteIndex
    ∀ (u : M.Point ℝ), (M.gaugeConstant*(R+R))^d < ‖u.coord‖ →
      ∀ v, M.profileConvolutionIntegrand f l u v = 0 := by
  letI := M.finiteIndex
  intro u hu v
  let a : M.Point ℝ := ⟨v⟩
  by_cases ha : R < ‖v‖
  · exact mul_eq_zero_of_left (h v ha).1 _
  · have hb : R < ‖(u*a⁻¹).coord‖ := by
      by_contra! hb
      have h₁ := M.gauge_le_of_coord_norm hR a (le_of_not_gt ha)
      have h₂ := M.gauge_le_of_coord_norm hR (u*a⁻¹) hb
      have h₃ := M.gauge_mul (u*a⁻¹) a
      rw [inv_mul_cancel_right] at h₃
      have hG : 1 ≤ M.gaugeConstant*(R+R) :=
        one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant (by linarith)
      exact hu.not_ge (M.coordNorm_le_of_gauge hG u
        (h₃.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁)
          (zero_le_one.trans M.one_le_gaugeConstant))))
    exact mul_eq_zero_of_right _ (h _ hb).2

def reduceIntegerPoint (q : ℕ) : M.Point ℤ →* M.Point (ZMod q) :=
  M.coefficientHom (Int.castRingHom (ZMod q))

def residuePoint {q : ℕ} (a : M.Index → Fin q) : M.Point (ZMod q) :=
  ⟨fun i => (a i).val⟩

theorem residuePoint_of_integer {q : ℕ} (hq : 0 < q) (z : M.Index → ℤ) :
    M.residuePoint (fun i => residueDigit q hq (z i)) = M.reduceIntegerPoint q ⟨z⟩ := by
  ext i
  change ((residueDigit q hq (z i)).val : ZMod q) = (z i : ZMod q)
  rw [← Int.cast_natCast,residueDigit_cast,ZMod.intCast_mod]

def commonPeriodDensity {r s : ℕ} (f : M.Point (ZMod r) → ℂ) (g : M.Point (ZMod s) → ℂ)
    (h a : M.Point (ZMod (r*s))) : ℂ :=
  f (M.reducePeriod (dvd_mul_right r s) a)*g (M.reducePeriod (dvd_mul_left s r) (h*a⁻¹))

def normalizedPeriodProduct {q : ℕ} (χ : (M.Index → Fin q) → ℂ) : ℂ :=
  letI := M.finiteIndex
  ((q : ℂ)^Fintype.card M.Index)⁻¹*∑ a, χ a

def scaledRealPoint (t : ℝ) : M.Point ℤ →* M.Point ℝ :=
  (M.dilationHom t⁻¹).comp (M.coefficientHom (Int.castRingHom ℝ))

theorem scaledRealPoint_coord (t : ℝ) (z : M.Point ℤ) :
    (M.scaledRealPoint t z).coord = meshNode (M.profileSpacing t) 0 z.coord := by
  funext i
  change (t⁻¹)^M.weight i*(z.coord i : ℝ) = (0 : ℝ)+M.profileSpacing t i*(z.coord i : ℝ)
  rw [zero_add,profileSpacing,inv_pow]

theorem reducePeriod_integer {q r : ℕ} (h : q ∣ r) (z : M.Point ℤ) :
    M.reducePeriod h (M.reduceIntegerPoint r z) = M.reduceIntegerPoint q z := by
  ext i
  change (ZMod.castHom h (ZMod q)) (z.coord i : ZMod r) = (z.coord i : ZMod q)
  exact map_intCast _ _

def sampledPairConvolution {r s : ℕ} (T t : ℝ)
    (f l : (M.Index → ℝ) → ℂ) (p : M.Point (ZMod r) → ℂ) (v : M.Point (ZMod s) → ℂ)
    (g : M.Point ℤ) : ℂ :=
  ∑ z ∈ M.profileGrid T t,
    M.sampledProfile t f (fun a => p (M.reduceIntegerPoint r ⟨a⟩)) z *
    M.sampledProfile t l (fun a => v (M.reduceIntegerPoint s ⟨a⟩)) (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord

def sampledPairLift {r s : ℕ} (t : ℝ) (f l : (M.Index → ℝ) → ℂ)
    (p : M.Point (ZMod r) → ℂ) (v : M.Point (ZMod s) → ℂ) (g : M.Point ℤ) : ℂ :=
  letI := M.finiteIndex
  let u := M.scaledRealPoint t g
  let A := M.reduceIntegerPoint (r*s) g
  let χ (a : M.Index → Fin (r*s)) := M.commonPeriodDensity p v A (M.residuePoint a)
  ((t : ℂ)^M.homogeneousDimension)⁻¹ *
    ((∫ x, M.profileConvolutionIntegrand f l u x)*M.normalizedPeriodProduct χ)

theorem sampledPairConvolution_eq {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (T t : ℝ)
    (f l : (M.Index → ℝ) → ℂ) (p : M.Point (ZMod r) → ℂ) (v : M.Point (ZMod s) → ℂ)
    (g : M.Point ℤ) :
    let q := r*s
    let χ (a : M.Index → Fin q) :=
      M.commonPeriodDensity p v (M.reduceIntegerPoint q g) (M.residuePoint a)
    let F := M.profileConvolutionIntegrand f l (M.scaledRealPoint t g)
    let w := ((t : ℂ)^M.homogeneousDimension)⁻¹
    M.sampledPairConvolution T t f l p v g =
      w*(w*(∑ z ∈ M.profileGrid T t, χ (fun i => residueDigit q (Nat.mul_pos hr hs) (z i))*
        F (meshNode (M.profileSpacing t) 0 z))) := by
  intro q χ F w
  rw [sampledPairConvolution,mul_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  let a : M.Point ℤ := ⟨z⟩
  have hs₁ : (M.scaledRealPoint t a).coord = meshNode (M.profileSpacing t) 0 z :=
    M.scaledRealPoint_coord t a
  have hS₂ : (M.scaledRealPoint t (g*a⁻¹)).coord =
      (M.scaledRealPoint t g*(M.scaledRealPoint t a)⁻¹).coord := by rw [map_mul,map_inv]
  have hP : χ (fun i => residueDigit q (Nat.mul_pos hr hs) (z i)) =
      p (M.reduceIntegerPoint r a)*v (M.reduceIntegerPoint s (g*a⁻¹)) := by
    dsimp only [χ,commonPeriodDensity]
    rw [M.residuePoint_of_integer,← map_inv,← map_mul,M.reducePeriod_integer,M.reducePeriod_integer]
  have hF : F (meshNode (M.profileSpacing t) 0 z) =
      f (meshNode (M.profileSpacing t) 0 z)*l (meshNode (M.profileSpacing t) 0 (g*a⁻¹).coord) := by
    rw [← M.scaledRealPoint_coord t (g*a⁻¹),hS₂]
    unfold F profileConvolutionIntegrand
    rw [← hs₁]
  rw [hP,hF]
  simp only [sampledProfile,w]
  ring

theorem profileConvolutionIntegrand_residue_error {q : ℕ} (hq : 0 < q) {R T : ℝ}
    (hR : 1 ≤ R) (hRT : R ≤ T) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (f l : (M.Index → ℝ) → ℂ) (Lf Ll Nf Nl : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith Ll l → (∀ v, ‖f v‖ ≤ Nf) → (∀ v, ‖l v‖ ≤ Nl) →
      (∀ v, R < ‖v‖ → f v = 0) → ∀ (u : M.Point ℝ), ‖u.coord‖ ≤ T →
      ∀ (χ : (M.Index → Fin q) → ℂ) {N : ℝ}, (∀ a, ‖χ a‖ ≤ N) →
      ∀ {t : ℝ}, 1 ≤ t → (q : ℝ) ≤ t →
      let F := M.profileConvolutionIntegrand f l u
      ‖((t : ℂ)^M.homogeneousDimension)⁻¹*(∑ z ∈ M.profileGrid T t,
        χ (fun i => residueDigit q hq (z i))*F (meshNode (M.profileSpacing t) 0 z)) -
        (∫ x, F x)*M.normalizedPeriodProduct χ‖ ≤
        N*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*((q : ℝ)/t)*(2*(T+1))^Fintype.card M.Index := by
  letI := M.finiteIndex
  obtain ⟨K,hK⟩ := M.profileConvolutionIntegrand_lipschitz T
  refine ⟨K,?_⟩
  intro f l Lf Ll Nf Nl hf hl hNf hNl hS u hu χ N hN t ht hqt F
  have hSupp (v : M.Index → ℝ) (hv : T < ‖v‖) : f v = 0 := hS v (hRT.trans_lt hv)
  exact M.profileResidueSum_error hq ht hqt (zero_le_one.trans (hR.trans hRT))
    (hK f l Lf Ll Nf Nl hf hl hNf hNl hSupp u hu)
    (fun v hv => mul_eq_zero_of_left (hSupp v hv) _) χ hN

set_option maxHeartbeats 1500000 in
/-- The sampled convolution for one pair has an `ℓ¹` error proportional to the
product of its periods. The radius and the geometric constants are uniform in the periods. -/
theorem sampledProduct_pair {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ T ≥ R, ∃ K : ℝ≥0, ∃ C ≥ 0,
      ∀ (f l : (M.Index → ℝ) → ℂ) (Lf Ll Nf Nl : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith Ll l → (∀ z, ‖f z‖ ≤ Nf) → (∀ z, ‖l z‖ ≤ Nl) →
      (∀ z, R < ‖z‖ → f z = 0 ∧ l z = 0) →
      ∀ {r s : ℕ}, 0 < r → 0 < s →
      ∀ (p : M.Point (ZMod r) → ℂ) (v : M.Point (ZMod s) → ℂ) (Np Nv : ℝ≥0),
      (∀ a, ‖p a‖ ≤ Np) → (∀ a, ‖v a‖ ≤ Nv) →
      ∀ {t : ℝ}, 1 ≤ t → (r*s : ℝ) ≤ t →
      let E (z : M.Index → ℤ) :=
        ‖M.sampledPairConvolution T t f l p v ⟨z⟩ - M.sampledPairLift t f l p v ⟨z⟩‖
      Summable E ∧ (∑' z, E z) ≤ C*Np*Nv*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(r*s : ℝ)/t := by
  letI := M.finiteIndex
  let T := max R ((M.gaugeConstant*(R+R))^d)
  have hRT : R ≤ T := le_max_left _ _
  have hT : 0 ≤ T := zero_le_one.trans (hR.trans hRT)
  let A := (2*T+1)^Fintype.card M.Index
  let H := (2*(T+1))^Fintype.card M.Index
  obtain ⟨K,hK⟩ := M.profileConvolutionIntegrand_lipschitz T
  refine ⟨T,hRT,K,A*H,by positivity,?_⟩
  intro f l Lf Ll Nf Nl hf hl hNf hNl hS r s hr hs p v Np Nv hp hv t ht hrs E
  let q := r*s
  have hq : 0 < q := Nat.mul_pos hr hs
  have hqt : (q : ℝ) ≤ t := by simpa only [q,Nat.cast_mul] using hrs
  have ht₀ := zero_lt_one.trans_le ht
  let W := (Np : ℝ)*Nv*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(q : ℝ)/t*H
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL (u : M.Point ℝ) (hu : ‖u.coord‖ ≤ T) :
      LipschitzWith (Nl*Lf+Nf*Ll*K) (M.profileConvolutionIntegrand f l u) :=
    hK f l Lf Ll Nf Nl hf hl hNf hNl (fun z hz => (hS z (hRT.trans_lt hz)).1) u hu
  have hErr (z : M.Index → ℤ) (hz : z ∈ M.profileGrid T t) :
      E z ≤ (t^M.homogeneousDimension)⁻¹*W := by
    let u := M.scaledRealPoint t ⟨z⟩
    let F := M.profileConvolutionIntegrand f l u
    let χ (a : M.Index → Fin q) := M.commonPeriodDensity p v (M.reduceIntegerPoint q ⟨z⟩) (M.residuePoint a)
    have hU : ‖u.coord‖ ≤ T := (M.scaledRealPoint_coord t ⟨z⟩).symm ▸ (M.mem_profileGrid hT ht₀ z).mp hz
    have hSupp (x : M.Index → ℝ) (hx : T < ‖x‖) : F x = 0 :=
      mul_eq_zero_of_left (hS x (hRT.trans_lt hx)).1 _
    have hχ (a) : ‖χ a‖ ≤ (Np : ℝ)*Nv := by
      dsimp only [χ,commonPeriodDensity]
      rw [norm_mul]
      exact mul_le_mul (hp _) (hv _) (norm_nonneg _) Np.property
    have hM := M.profileResidueSum_error hq ht hqt hT (hL u hU) hSupp χ hχ
    dsimp only [E,sampledPairLift]
    rw [M.sampledPairConvolution_eq hr hs,← mul_sub,norm_mul,norm_inv,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg ht₀.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hM.trans_eq (by dsimp only [W,H]; ring)
  have hOut (z : M.Index → ℤ) (hz : z ∉ M.profileGrid T t) : E z = 0 := by
    let u := M.scaledRealPoint t ⟨z⟩
    have hU : T < ‖u.coord‖ := by
      rw [M.scaledRealPoint_coord]
      exact lt_of_not_ge fun h => hz ((M.mem_profileGrid hT ht₀ z).mpr h)
    have hZero := M.profileConvolutionIntegrand_zero_outside hR f l hS u ((le_max_right _ _).trans_lt hU)
    dsimp only [u] at hZero
    dsimp only [E,sampledPairLift]
    rw [M.sampledPairConvolution_eq hr hs]
    simp only [hZero,mul_zero,zero_mul,sum_const_zero,integral_zero,sub_zero,norm_zero]
  refine ⟨summable_of_ne_finset_zero hOut,?_⟩
  rw [tsum_eq_sum hOut]
  refine (sum_le_sum hErr).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (A*t^M.homogeneousDimension)*((t^M.homogeneousDimension)⁻¹*W) :=
      mul_le_mul_of_nonneg_right (M.card_profileGrid_le hT ht) (by positivity)
    _ = _ := by dsimp only [W,q]; push_cast; field_simp <;> ring

set_option maxHeartbeats 1650000 in
/-- Sum the pairwise sampled convolution estimates. The error is polynomial in
the number, sup norms, and periods of the densities used in both factors. -/
theorem sampledProduct {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ T ≥ R, ∃ K : ℝ≥0, ∃ C ≥ 0,
      ∀ (f l : (M.Index → ℝ) → ℂ) (Lf Ll Nf Nl : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith Ll l → (∀ z, ‖f z‖ ≤ Nf) → (∀ z, ‖l z‖ ≤ Nl) →
      (∀ z, R < ‖z‖ → f z = 0 ∧ l z = 0) →
      ∀ {I J : Type} [Fintype I] [Fintype J] {P : ℕ} (r : I → ℕ) (s : J → ℕ),
      (∀ i, 0 < r i ∧ r i ≤ P) → (∀ j, 0 < s j ∧ s j ≤ P) →
      ∀ (p : ∀ i, M.Point (ZMod (r i)) → ℂ) (v : ∀ j, M.Point (ZMod (s j)) → ℂ) (Np Nv : ℝ≥0),
      (∀ i a, ‖p i a‖ ≤ Np) → (∀ j a, ‖v j a‖ ≤ Nv) →
      ∀ {t : ℝ}, 1 ≤ t → (P : ℝ)^2 ≤ t →
      let F (z : M.Index → ℤ) :=
        ∑ i, M.sampledProfile t f (fun a => p i (M.reduceIntegerPoint (r i) ⟨a⟩)) z
      let L (z : M.Index → ℤ) :=
        ∑ j, M.sampledProfile t l (fun a => v j (M.reduceIntegerPoint (s j) ⟨a⟩)) z
      let E (z : M.Index → ℤ) := ‖(∑ a ∈ M.profileGrid T t,
        F a*L ((⟨z⟩ : M.Point ℤ)*(⟨a⟩ : M.Point ℤ)⁻¹).coord) -
          ∑ i, ∑ j, M.sampledPairLift t f l (p i) (v j) ⟨z⟩‖
      Summable E ∧ (∑' z, E z) ≤
        (Fintype.card I : ℝ)*Fintype.card J*C*Np*Nv*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(P : ℝ)^2/t := by
  letI := M.finiteIndex
  obtain ⟨T,hT,K,C,hC,hPair⟩ := M.sampledProduct_pair hR
  refine ⟨T,hT,K,C,hC,?_⟩
  intro f l Lf Ll Nf Nl hf hl hNf hNl hS I J hI hJ P r s hr hs p v Np Nv hp hv t ht hPt F L E
  let A (i : I) (j : J) (z : M.Index → ℤ) :=
    M.sampledPairConvolution T t f l (p i) (v j) ⟨z⟩ - M.sampledPairLift t f l (p i) (v j) ⟨z⟩
  let U := C*Np*Nv*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hRₛ (i : I) (j : J) : (r i : ℝ)*(s j : ℝ) ≤ (P : ℝ)^2 := by
    exact_mod_cast (mul_le_mul' (hr i).2 (hs j).2).trans_eq (pow_two P).symm
  have hA (i : I) (j : J) : Summable (fun z => ‖A i j z‖) ∧
      (∑' z, ‖A i j z‖) ≤ U*(P : ℝ)^2/t := by
    obtain ⟨hSum,hBound⟩ := hPair f l Lf Ll Nf Nl hf hl hNf hNl hS
      (hr i).1 (hs j).1 (p i) (v j) Np Nv (hp i) (hv j) ht ((hRₛ i j).trans hPt)
    exact ⟨hSum,hBound.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hRₛ i j) hU) (by positivity))⟩
  have hExpand (z : M.Index → ℤ) : E z = ‖∑ i, ∑ j, A i j z‖ := by
    let B (a : M.Index → ℤ) (i : I) (j : J) :=
      M.sampledProfile t f (fun a => p i (M.reduceIntegerPoint (r i) ⟨a⟩)) a *
      M.sampledProfile t l (fun a => v j (M.reduceIntegerPoint (s j) ⟨a⟩))
        ((⟨z⟩ : M.Point ℤ)*(⟨a⟩ : M.Point ℤ)⁻¹).coord
    have hSwap : (∑ a ∈ M.profileGrid T t, ∑ i, ∑ j, B a i j) =
        ∑ i, ∑ j, ∑ a ∈ M.profileGrid T t, B a i j := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      exact sum_comm
    dsimp only [E,F,L,A,sampledPairConvolution]
    simp only [sum_mul_sum,sum_sub_distrib]
    rw [hSwap]
  let H (z : M.Index → ℤ) := ∑ i, ∑ j, ‖A i j z‖
  have hS₁ (i : I) : Summable (fun z => ∑ j, ‖A i j z‖) := summable_sum fun j _ => (hA i j).1
  have hSum : Summable H := summable_sum fun i _ => hS₁ i
  have hDom (z) : E z ≤ H z := by
    rw [hExpand]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
  have hE : Summable E := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom hSum
  refine ⟨hE,(hE.tsum_le_tsum hDom hSum).trans ?_⟩
  dsimp only [H]
  rw [Summable.tsum_finsetSum (fun i _ => hS₁ i)]
  simp_rw [Summable.tsum_finsetSum (fun j _ => (hA _ j).1)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => (hA i j).2).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  dsimp [U]
  ring

end NilpotentActions.GradedModel
end
