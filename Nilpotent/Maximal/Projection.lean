module

public import Nilpotent.Arithmetic.PolynomialDifferences
public import Nilpotent.Geometry.Gauge
public import Nilpotent.Operators.SingularValues

/-!
# Projection
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {G : Type*} [Group G] [Fintype G]

/-- The parameter is the mass of each point, equal to `1` for counting measure. -/
def finiteLeftSample (c : ℝ) (k f : G → ℂ) (g : G) : ℂ :=
  (c : ℂ)*∑ a : G, k a*f (a*g)

def finiteSampleConvolution (c : ℝ) (k l : G → ℂ) (h : G) : ℂ :=
  (c : ℂ)*∑ a : G, k a*l (h*a⁻¹)

def sampleAdjoint (k : G → ℂ) (a : G) : ℂ := star (k a⁻¹)

theorem finiteLeftSample_comp (c : ℝ) (k l f : G → ℂ) (g : G) :
    finiteLeftSample c k (finiteLeftSample c l f) g =
      finiteLeftSample c (finiteSampleConvolution c k l) f g := by
  unfold finiteLeftSample finiteSampleConvolution
  congr 1
  simp_rw [mul_sum,sum_mul,mul_left_comm (k _) (c : ℂ)]
  rw [sum_comm (f := fun h a => (c : ℂ)*(k a*l (h*a⁻¹))*f (h*g))]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Equiv.mulRight a) (fun h => (c : ℂ)*(k a*l (h*a⁻¹))*f (h*g))]
  apply sum_congr rfl
  intro b _
  change (c : ℂ)*(k a*(l b*f (b*(a*g)))) = (c : ℂ)*(k a*l ((b*a)*a⁻¹))*f ((b*a)*g)
  rw [mul_inv_cancel_right,mul_assoc b a g]
  ring

def leftSampleTranslation (a : G) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (f ∘ (a*·))
  map_add' f g := by ext h; rfl
  map_smul' c f := by ext h; rfl

theorem leftSampleTranslation_norm (a : G) (f : EuclideanSpace ℂ G) :
    ‖leftSampleTranslation a f‖ = ‖f‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft a) (fun g => ‖f g‖^2)

def finiteLeftSampleOperator (c : ℝ) (k : G → ℂ) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G :=
  ∑ a : G, ((c : ℂ)*k a) • leftSampleTranslation a

theorem finiteLeftSampleOperator_apply (c : ℝ) (k : G → ℂ) (f : EuclideanSpace ℂ G) (g : G) :
    finiteLeftSampleOperator c k f g = finiteLeftSample c k f g := by
  unfold finiteLeftSampleOperator finiteLeftSample
  rw [LinearMap.sum_apply,mul_sum]
  change (∑ a : G, ((c : ℂ)*k a) • leftSampleTranslation a f).ofLp g = _
  simp only [WithLp.ofLp_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro a _
  change (c : ℂ)*k a*f (a*g) = _
  ring

theorem finiteLeftSampleOperator_norm (c : ℝ) (hc : 0 ≤ c) (k : G → ℂ) :
    ‖(finiteLeftSampleOperator c k).toContinuousLinearMap‖ ≤ c*∑ a, ‖k a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖finiteLeftSampleOperator c k f‖ ≤ _
  unfold finiteLeftSampleOperator
  rw [LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [LinearMap.smul_apply,norm_smul,leftSampleTranslation_norm,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hc]
  rw [mul_sum,sum_mul]

theorem leftSampleTranslation_adjoint (a : G) :
    (leftSampleTranslation a).adjoint = leftSampleTranslation a⁻¹ := by
  apply LinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro h
  rw [LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  change (∑ g, star (f g)*h (a*g)) = ∑ g, star (f (a⁻¹*g))*h g
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun g => star (f (a⁻¹*g))*h g)]
  apply sum_congr rfl
  intro g _
  change star (f g)*h (a*g) = star (f (a⁻¹*(a*g)))*h (a*g)
  rw [inv_mul_cancel_left]

theorem finiteLeftSampleOperator_adjoint (c : ℝ) (k : G → ℂ) :
    (finiteLeftSampleOperator c k).adjoint = finiteLeftSampleOperator c (sampleAdjoint k) := by
  unfold finiteLeftSampleOperator
  rw [map_sum,← Equiv.sum_comp (Equiv.inv G) (fun a => ((c : ℂ)*sampleAdjoint k a) • leftSampleTranslation a)]
  apply sum_congr rfl
  intro a _
  rw [map_smulₛₗ,leftSampleTranslation_adjoint]
  change (starRingEnd ℂ) ((c : ℂ)*k a) • leftSampleTranslation a⁻¹ =
    ((c : ℂ)*star (k (a⁻¹)⁻¹)) • leftSampleTranslation a⁻¹
  rw [inv_inv,map_mul,Complex.conj_ofReal]
  rfl

theorem uniformSampleConvolution_pullback {H : Type*} [Group H] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (k l : H → ℂ) (h : G) :
    finiteSampleConvolution ((Fintype.card G : ℝ)⁻¹) (k ∘ π) (l ∘ π) h =
      finiteSampleConvolution ((Fintype.card H : ℝ)⁻¹) k l (π h) := by
  let F (x : H) := k x*l (π h*x⁻¹)
  have he := normalized_sum_comp_surjective (G := Additive G) (H := Additive H) π.toAdditive hπ
    (fun a => F a.toMul)
  let eG : G ≃ Additive G := ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
  let eH : H ≃ Additive H := ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_congr eG,← Fintype.card_congr eH,
    ← eG.sum_comp (fun a : Additive G => F ((π.toAdditive a).toMul)),
    ← eH.sum_comp (fun a : Additive H => F a.toMul)] at he
  unfold finiteSampleConvolution
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast,Function.comp_apply,map_mul,map_inv]
  exact he

theorem finitePointMass_sample (a : G) (f : G → ℂ) (g : G) :
    finiteLeftSample 1 (fun h => if h = a then 1 else 0) f g = f (a*g) := by
  unfold finiteLeftSample
  simp [ite_mul]

theorem finitePointMass_sample_comp (a b : G) (f : G → ℂ) (g : G) :
    finiteLeftSample 1 (fun h => if h = a then 1 else 0)
      (finiteLeftSample 1 (fun h => if h = b then 1 else 0) f) g = f ((b*a)*g) := by
  rw [finitePointMass_sample,finitePointMass_sample,mul_assoc]

end NilpotentActions
end

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace NilpotentActions

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

def leftSample (μ : Measure G) (k f : G → ℂ) (g : G) : ℂ := ∫ h, k h*f (h*g) ∂μ

def sampleConvolution (μ : Measure G) (k l : G → ℂ) (h : G) : ℂ := ∫ a, k a*l (h*a⁻¹) ∂μ

private def sampleSkewEquiv : G × G ≃ᵐ G × G where
  toFun p := (p.1,p.2*p.1)
  invFun p := (p.1,p.2*p.1⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.mul measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.mul measurable_fst.inv)

theorem leftSample_comp (μ : Measure G) [SFinite μ] [IsMulRightInvariant μ]
    {k l f : G → ℂ} (hk : Integrable k μ) (hl : Integrable l μ)
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ x, ‖f x‖ ≤ C) (g : G) :
    leftSample μ k (leftSample μ l f) g = leftSample μ (sampleConvolution μ k l) f g := by
  let F (p : G × G) := k p.1*(l p.2*f (p.2*(p.1*g)))
  let H (p : G × G) := (k p.1*l (p.2*p.1⁻¹))*f (p.2*g)
  have hF : Integrable F (μ.prod μ) := by
    apply ((hk.norm.mul_prod hl.norm).mul_const C).mono
    · exact hk.1.comp_fst.mul (hl.1.comp_snd.mul
        (hf.comp (measurable_snd.mul (measurable_fst.mul measurable_const))).aestronglyMeasurable)
    · filter_upwards with p
      change ‖k p.1 * (l p.2 * f (p.2*(p.1*g)))‖ ≤ ‖‖k p.1‖*‖l p.2‖*C‖
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfC _) (by positivity)
  let e : G × G ≃ᵐ G × G := sampleSkewEquiv
  have he : MeasurePreserving e (μ.prod μ) (μ.prod μ) := by
    change MeasurePreserving (fun p : G × G => (p.1,p.2*p.1)) (μ.prod μ) (μ.prod μ)
    exact measurePreserving_prod_mul_right μ μ
  have hEq (p : G × G) : H (e p) = F p := by
    change (k p.1*l ((p.2*p.1)*p.1⁻¹))*f ((p.2*p.1)*g) = _
    rw [mul_inv_cancel_right,mul_assoc p.2 p.1 g]
    unfold F
    ring
  have hH : Integrable H (μ.prod μ) := (he.integrable_comp_emb e.measurableEmbedding).mp (by simpa [Function.comp_def,hEq] using hF)
  unfold leftSample sampleConvolution
  calc
    _ = ∫ a, ∫ b, F (a,b) ∂μ ∂μ := by simp_rw [F,integral_const_mul]
    _ = ∫ p, F p ∂μ.prod μ := (integral_prod F hF).symm
    _ = ∫ p, H p ∂μ.prod μ := by
      rw [← he.integral_comp e.measurableEmbedding H]
      simp_rw [hEq]
    _ = ∫ b, ∫ a, H (a,b) ∂μ ∂μ := by rw [integral_prod H hH,integral_integral_swap hH]
    _ = _ := by simp_rw [H,integral_mul_const]

theorem norm_leftSample_le (μ : Measure G) (k f : G → ℂ) {C : ℝ}
    (hk : Integrable k μ) (hf : ∀ x, ‖f x‖ ≤ C) (g : G) :
    ‖leftSample μ k f g‖ ≤ (∫ h, ‖k h‖ ∂μ)*C := by
  unfold leftSample
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hk.norm.mul_const C)
  filter_upwards with h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

theorem leftSample_adjoint_pair (μ : Measure G) [SFinite μ] [IsMulLeftInvariant μ] [IsInvInvariant μ]
    {k f h : G → ℂ} (hk : Integrable k μ) (hf : Integrable f μ)
    (hh : Measurable h) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖h x‖ ≤ C) :
    (∫ g, star (f g)*leftSample μ k h g ∂μ) =
      ∫ g, star (leftSample μ (sampleAdjoint k) f g)*h g ∂μ := by
  let F (p : G × G) := (star (f p.2)*k p.1)*h (p.1*p.2)
  let H (p : G × G) := (star (f (p.1⁻¹*p.2))*k p.1)*h p.2
  have hF : Integrable F (μ.prod μ) := by
    apply ((hk.norm.mul_prod hf.norm).mul_const C).mono
    · exact (hf.1.comp_snd.star.mul hk.1.comp_fst).mul (hh.comp (measurable_fst.mul measurable_snd)).aestronglyMeasurable
    · filter_upwards with p
      change ‖(star (f p.2)*k p.1)*h (p.1*p.2)‖ ≤ ‖‖k p.1‖*‖f p.2‖*C‖
      rw [norm_mul,norm_mul,norm_star,Real.norm_of_nonneg (by positivity),mul_comm ‖f p.2‖]
      exact mul_le_mul_of_nonneg_left (hBound _) (by positivity)
  let e : G × G ≃ᵐ G × G :=
    { toFun := fun p => (p.1,p.1*p.2)
      invFun := fun p => (p.1,p.1⁻¹*p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.mul measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.inv.mul measurable_snd) }
  have he : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun a g => a*g) (measurable_fst.mul measurable_snd)
      (.of_forall fun a => (measurePreserving_mul_left μ a).map_eq)
  have hEq (p : G × G) : H (e p) = F p := by
    change (star (f (p.1⁻¹*(p.1*p.2)))*k p.1)*h (p.1*p.2) = _
    rw [inv_mul_cancel_left]
  have hH : Integrable H (μ.prod μ) := (he.integrable_comp_emb e.measurableEmbedding).mp
    (by simpa [Function.comp_def,hEq] using hF)
  calc
    _ = ∫ g, ∫ a, F (a,g) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      unfold leftSample
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with a
      unfold F
      ring
    _ = ∫ p, F p ∂μ.prod μ := by
      rw [integral_prod F hF]
      exact (integral_integral_swap hF).symm
    _ = ∫ p, H p ∂μ.prod μ := by rw [← he.integral_comp e.measurableEmbedding H]; simp_rw [hEq]
    _ = ∫ g, ∫ a, H (a,g) ∂μ ∂μ := by rw [integral_prod H hH,integral_integral_swap hH]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with g
      rw [← integral_inv_eq_self (fun a => H (a,g)) μ]
      unfold H leftSample sampleAdjoint
      simp only [inv_inv,integral_mul_const,Complex.star_def,← integral_conj,map_mul,Complex.conj_conj,mul_comm]
      rw [integral_const_mul]

end NilpotentActions
end

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace NilpotentActions

private theorem weighted_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w u : α → ℝ} (hw : Integrable w μ) (hw₀ : ∀ x, 0 ≤ w x)
    (h₁ : Integrable (fun x => w x*u x) μ) (h₂ : Integrable (fun x => w x*(u x)^2) μ) :
    (∫ x, w x*u x ∂μ)^2 ≤ (∫ x, w x ∂μ)*(∫ x, w x*(u x)^2 ∂μ) := by
  let K := ∫ x, w x ∂μ
  let A := ∫ x, w x*u x ∂μ
  let B := ∫ x, w x*(u x)^2 ∂μ
  have hK : 0 ≤ K := integral_nonneg hw₀
  change A^2 ≤ K*B
  obtain hK | hK := hK.eq_or_lt
  · have hz : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (fun x => hw₀ x) hw).mp hK.symm
    have hAz : A = 0 := integral_eq_zero_of_ae (by filter_upwards [hz] with x hx; simp [hx])
    rw [← hK,hAz,zero_pow (by norm_num),zero_mul]
  · let v (x : α) := w x*(K*u x-A)^2
    have hv : 0 ≤ ∫ x, v x ∂μ := integral_nonneg fun x => mul_nonneg (hw₀ x) (sq_nonneg _)
    have hm : (∫ x, v x ∂μ) = K*(K*B-A^2) := by
      let P (x : α) := K^2*(w x*(u x)^2)
      let Q (x : α) := (2*K*A)*(w x*u x)
      let T (x : α) := A^2*w x
      have hP : Integrable P μ := h₂.const_mul _
      have hQ : Integrable Q μ := h₁.const_mul _
      have hT : Integrable T μ := hw.const_mul _
      have hPQ : Integrable (fun x => P x-Q x) μ := hP.sub hQ
      have he (x : α) : v x = P x-Q x+T x := by unfold v P Q T; ring
      simp_rw [he]
      rw [integral_add hPQ hT,integral_sub hP hQ]
      unfold P Q T
      simp_rw [integral_const_mul]
      change K^2*B-2*K*A*A+A^2*K = _
      ring
    rw [hm] at hv
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hv hK)

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem leftSample_l2_sq (μ : Measure G) [SFinite μ] [IsMulLeftInvariant μ] {k f : G → ℂ}
    (hk : Integrable k μ) (hkm : Measurable k) (hfm : Measurable f)
    (hf : Integrable (fun g => ‖f g‖^2) μ) :
    Integrable (fun g => ‖leftSample μ k f g‖^2) μ ∧
    (∫ g, ‖leftSample μ k f g‖^2 ∂μ) ≤ ((∫ a, ‖k a‖ ∂μ)^2)*(∫ g, ‖f g‖^2 ∂μ) := by
  let K := ∫ a, ‖k a‖ ∂μ
  let F (p : G × G) := ‖k p.1‖*‖f (p.1*p.2)‖^2
  let H (p : G × G) := ‖k p.1‖*‖f p.2‖^2
  let e : G × G ≃ᵐ G × G :=
    { toFun := fun p => (p.1,p.1*p.2)
      invFun := fun p => (p.1,p.1⁻¹*p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.mul measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.inv.mul measurable_snd) }
  have he : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun a g => a*g) (measurable_fst.mul measurable_snd)
      (.of_forall fun a => (measurePreserving_mul_left μ a).map_eq)
  have hH : Integrable H (μ.prod μ) := hk.norm.mul_prod hf
  have hF : Integrable F (μ.prod μ) := he.integrable_comp_of_integrable hH
  let J (g : G) := ∫ a, F (a,g) ∂μ
  have hJ : Integrable J μ := hF.integral_prod_right
  have hJ₀ (g : G) : 0 ≤ J g := integral_nonneg fun _ => by unfold F; positivity
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  have hRJ : ∀ᵐ g ∂μ, ‖leftSample μ k f g‖^2 ≤ K*J g := by
    filter_upwards [hF.prod_left_ae] with g hg
    let v (a : G) := ‖k a‖*‖f (a*g)‖
    have hv : Integrable v μ := by
      apply (hk.norm.add hg).mono'
      · exact (hkm.norm.mul (hfm.comp (measurable_id.mul measurable_const)).norm).aestronglyMeasurable
      · filter_upwards with a
        change ‖v a‖ ≤ ‖k a‖+‖k a‖*‖f (a*g)‖^2
        rw [Real.norm_of_nonneg (by unfold v; positivity)]
        unfold v
        calc
          _ ≤ ‖k a‖*(1+‖f (a*g)‖^2) := mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (‖f (a*g)‖-1)]) (norm_nonneg _)
          _ = _ := by ring
    have hh : ‖leftSample μ k f g‖ ≤ ∫ a, v a ∂μ := by
      unfold leftSample
      apply norm_integral_le_of_norm_le hv
      filter_upwards with a
      simp [v,norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      (weighted_integral_sq_le hk.norm (fun _ => norm_nonneg _) hv hg)
  have hR : StronglyMeasurable (leftSample μ k f) := by
    have hSm : StronglyMeasurable (fun p : G × G => k p.1*f (p.1*p.2)) :=
      ((hkm.comp measurable_fst).mul (hfm.comp (measurable_fst.mul measurable_snd))).stronglyMeasurable
    exact hSm.integral_prod_left'
  have hRi : Integrable (fun g => ‖leftSample μ k f g‖^2) μ := by
    apply (hJ.const_mul K).mono' ((hR.norm.pow 2).aestronglyMeasurable)
    filter_upwards [hRJ] with g hg
    change ‖‖leftSample μ k f g‖^2‖ ≤ K*J g
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hRi,?_⟩
  have hIntegral : (∫ g, J g ∂μ) = K*(∫ g, ‖f g‖^2 ∂μ) := by
    calc
      _ = ∫ p, F p ∂μ.prod μ := by
        rw [integral_prod F hF]
        exact (integral_integral_swap hF).symm
      _ = ∫ p, H p ∂μ.prod μ := (he.integral_comp e.measurableEmbedding H)
      _ = _ := by
        rw [integral_prod H hH]
        simp_rw [H,integral_const_mul,integral_mul_const]
        rfl
  calc
    _ ≤ ∫ g, K*J g ∂μ := integral_mono_ae hRi (hJ.const_mul K) hRJ
    _ = _ := by rw [integral_const_mul,hIntegral,pow_two,mul_assoc]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

section CoordinateKernels

variable {ι : Type*} [Fintype ι] {r : ℕ} [NeZero r]

def orderKernel (q : ℕ) (x : ι → ZMod r) : ℂ :=
  ∑ a ∈ univ.filter (fun a : ι → ZMod r => addOrderOf a = q), finiteCoordinateCharacter a x

def divisorKernel (q : ℕ) (x : ι → ZMod r) : ℂ :=
  ∑ a ∈ univ.filter (fun a : ι → ZMod r => addOrderOf a ∣ q), finiteCoordinateCharacter a x

theorem frequency_of_order_dvd {q : ℕ} [NeZero q] (h : q ∣ r) (a : ι → ZMod r)
    (ha : addOrderOf a ∣ q) : ∃ b : ι → ZMod q, liftFrequency r ∘ b = a := by
  have hn : q • a = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).mp ha
  have htz (i : ι) : q • ZMod.toAddCircle (a i) = 0 := by
    rw [← map_nsmul]
    have hi := congrFun hn i
    change q • a i = 0 at hi
    rw [hi,map_zero]
  choose b hb using fun i => exists_frequency_of_annihilated (ZMod.toAddCircle (a i)) (htz i)
  exact ⟨b,funext fun i =>
    ZMod.toAddCircle_injective r ((addCircle_liftFrequency h (b i)).trans (hb i))⟩

theorem divisorKernel_reduce {q : ℕ} [NeZero q] (h : q ∣ r) (x : ι → ZMod r) :
    divisorKernel q x =
      if reduceCoordinates h ι x = 0 then (q : ℂ)^Fintype.card ι else 0 := by
  rw [← finiteCoordinateCharacter_sum]
  symm
  unfold divisorKernel
  refine sum_bij (fun a _ => liftFrequency r ∘ a) ?_ ?_ ?_ ?_
  · intro a _
    simp only [mem_filter,mem_univ,true_and,coordinateLift_order h]
    exact coordinate_addOrderOf_dvd a
  · intro a _ b _ hab
    exact funext fun i => liftFrequency_injective h (congrFun hab i)
  · intro a ha
    have ha' := (mem_filter.mp ha).2
    obtain ⟨b,hb⟩ := frequency_of_order_dvd h a ha'
    exact ⟨b,mem_univ _,hb⟩
  · intro a _
    exact (finiteCoordinateCharacter_lift h a x).symm

theorem divisorKernel_sum_orders (q : ℕ) (hq : q ≠ 0) (x : ι → ZMod r) :
    divisorKernel q x = ∑ s ∈ q.divisors, orderKernel s x := by
  classical
  let U := (univ : Finset (ι → ZMod r)).filter (fun a => addOrderOf a ∣ q)
  unfold divisorKernel orderKernel
  change (∑ a ∈ U, finiteCoordinateCharacter a x) = _
  rw [← sum_fiberwise_of_maps_to (g := addOrderOf) (t := q.divisors)
    (fun a ha => Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2,hq⟩)]
  apply sum_congr rfl
  intro s hs
  congr 1
  ext a
  simp only [U,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
  intro he
  rw [he]
  exact Nat.dvd_of_mem_divisors hs

end CoordinateKernels

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def reducePeriod {r q : ℕ} (h : q ∣ r) : M.Point (ZMod r) →* M.Point (ZMod q) :=
  M.coefficientHom (ZMod.castHom h (ZMod q))

theorem reducePeriod_surjective {r q : ℕ} (h : q ∣ r) :
    Function.Surjective (M.reducePeriod h) := by
  intro p
  choose a ha using fun i => ZMod.castHom_surjective h (p.coord i)
  refine ⟨⟨a⟩,?_⟩
  ext i
  exact ha i

variable {r : ℕ} [NeZero r]

def orderPairKernel (q : ℕ) (x y : M.Point (ZMod r)) : ℂ :=
  letI := M.finiteIndex
  orderKernel q (x.coord-y.coord)

private theorem divisorKernel_invariant (q : ℕ) (hq : q ∣ r) (x y x' y' : M.Point (ZMod r))
    (h : (M.reducePeriod hq x' = M.reducePeriod hq y') ↔
      (M.reducePeriod hq x = M.reducePeriod hq y)) :
    letI := M.finiteIndex
    divisorKernel q (x'.coord-y'.coord) = divisorKernel q (x.coord-y.coord) := by
  letI := M.finiteIndex
  letI : NeZero q := ⟨fun he => NeZero.ne r (by simpa [he] using hq)⟩
  simp only [divisorKernel_reduce hq,map_sub,sub_eq_zero]
  have eqReduction (u v : M.Point (ZMod r)) :
      reduceCoordinates hq M.Index u.coord = reduceCoordinates hq M.Index v.coord ↔
      M.reducePeriod hq u = M.reducePeriod hq v := by
    constructor
    · intro he
      ext i
      exact congrFun he i
    · exact congrArg Point.coord
  simp only [eqReduction,h]

theorem orderPairKernel_invariant (q : ℕ) (hq : q ∣ r) (x y x' y' : M.Point (ZMod r))
    (h : ∀ s, ∀ hs : s ∣ q, (M.reducePeriod (hs.trans hq) x' = M.reducePeriod (hs.trans hq) y') ↔
      (M.reducePeriod (hs.trans hq) x = M.reducePeriod (hs.trans hq) y)) :
    M.orderPairKernel q x' y' = M.orderPairKernel q x y := by
  letI := M.finiteIndex
  induction q using Nat.strong_induction_on
  rename_i q ih
  ·
    have hqne : q ≠ 0 := fun he => NeZero.ne r (by simpa [he] using hq)
    have hsum := M.divisorKernel_invariant q hq x y x' y' (h q dvd_rfl)
    rw [divisorKernel_sum_orders q hqne,divisorKernel_sum_orders q hqne] at hsum
    have hmem := Nat.mem_divisors_self q hqne
    rw [← add_sum_erase _ _ hmem,← add_sum_erase _ _ hmem] at hsum
    have herase : (∑ s ∈ q.divisors.erase q, M.orderPairKernel s x' y') =
        ∑ s ∈ q.divisors.erase q, M.orderPairKernel s x y := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hsq,hsd⟩ := mem_erase.mp hs
      have hd := Nat.dvd_of_mem_divisors hsd
      exact ih s (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hqne) hd) hsq)
        (hd.trans hq) (fun j hj => h j (hj.trans hd))
    change M.orderPairKernel q x' y' + (∑ s ∈ q.divisors.erase q, M.orderPairKernel s x' y') =
      M.orderPairKernel q x y + (∑ s ∈ q.divisors.erase q, M.orderPairKernel s x y) at hsum
    rw [herase] at hsum
    exact add_right_cancel hsum

theorem orderPairKernel_left (q : ℕ) (hq : q ∣ r) (a x y : M.Point (ZMod r)) :
    M.orderPairKernel q (a*x) (a*y) = M.orderPairKernel q x y := by
  apply M.orderPairKernel_invariant q hq
  intro s hs
  simp only [map_mul,mul_left_cancel_iff]

theorem orderPairKernel_right (q : ℕ) (hq : q ∣ r) (a x y : M.Point (ZMod r)) :
    M.orderPairKernel q (x*a) (y*a) = M.orderPairKernel q x y := by
  apply M.orderPairKernel_invariant q hq
  intro s hs
  simp only [map_mul,mul_right_cancel_iff]

def periodFintype : Fintype (M.Point (ZMod r)) := by
  letI := M.finiteIndex
  exact Fintype.ofEquiv (M.Index → ZMod r)
    ⟨fun f => ⟨f⟩, Point.coord, fun _ => rfl, fun _ => rfl⟩

def orderProjection (q : ℕ) (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) : ℂ :=
  letI := M.periodFintype (r := r)
  (Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹ *
    ∑ y, M.orderPairKernel q x y * f y

set_option maxHeartbeats 600000 in
theorem orderSpaceInvariant (q : ℕ) (hq : q ∣ r) (a : M.Point (ZMod r))
    (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) :
    M.orderProjection q (fun y => f (a*y)) x = M.orderProjection q f (a*x) ∧
    M.orderProjection q (fun y => f (y*a)) x = M.orderProjection q f (x*a) := by
  letI := M.periodFintype (r := r)
  let c : ℂ := (Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹
  constructor
  · change c*(∑ y, M.orderPairKernel q x y*f (a*y)) = c*(∑ y, M.orderPairKernel q (a*x) y*f y)
    apply congrArg (c*·)
    calc
      _ = ∑ y, M.orderPairKernel q (a*x) (a*y)*f (a*y) := by
        exact sum_congr rfl fun y _ => by rw [M.orderPairKernel_left q hq]
      _ = _ := Equiv.sum_comp (Equiv.mulLeft a) (fun y => M.orderPairKernel q (a*x) y*f y)
  · change c*(∑ y, M.orderPairKernel q x y*f (y*a)) = c*(∑ y, M.orderPairKernel q (x*a) y*f y)
    apply congrArg (c*·)
    calc
      _ = ∑ y, M.orderPairKernel q (x*a) (y*a)*f (y*a) := by
        exact sum_congr rfl fun y _ => by rw [M.orderPairKernel_right q hq]
      _ = _ := Equiv.sum_comp (Equiv.mulRight a) (fun y => M.orderPairKernel q (x*a) y*f y)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {ι : Type*} [Fintype ι] {r : ℕ} [NeZero r]

private theorem coordinateCharacter_symm (a b : ι → ZMod r) :
    finiteCoordinateCharacter a b = finiteCoordinateCharacter b a := by
  exact prod_congr rfl fun i _ => congrArg ZMod.stdAddChar (mul_comm (a i) (b i))

theorem coordinateCharacter_neg (a b : ι → ZMod r) :
    finiteCoordinateCharacter a (-b) = star (finiteCoordinateCharacter a b) := by
  unfold finiteCoordinateCharacter
  rw [star_prod]
  refine prod_congr rfl fun i _ => ?_
  simpa only [Pi.neg_apply,mul_neg,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv,
    starRingEnd_apply] using
    Circle.coe_inv_eq_conj (ZMod.toCircle (a i*b i))

theorem coordinateCharacter_orthogonal (a b : ι → ZMod r) :
    (∑ x, star (finiteCoordinateCharacter a x)*finiteCoordinateCharacter b x) =
      if a = b then (Fintype.card (ι → ZMod r) : ℂ) else 0 := by
  have h (x : ι → ZMod r) :
      star (finiteCoordinateCharacter a x)*finiteCoordinateCharacter b x =
        finiteCoordinateCharacter x (b-a) := by
    calc
      _ = finiteCoordinateCharacter x (-a)*finiteCoordinateCharacter x b := by
        rw [coordinateCharacter_neg x a,coordinateCharacter_symm x a,coordinateCharacter_symm x b]
      _ = _ := by rw [← finiteCoordinateCharacter_add,sub_eq_neg_add]
  simp only [h,finiteCoordinateCharacter_sum,Fintype.card_fun,ZMod.card,Nat.cast_pow,sub_eq_zero,eq_comm]

def coordinateModeVector (a : ι → ZMod r) : EuclideanSpace ℂ (ι → ZMod r) :=
  (WithLp.equiv 2 _).symm (finiteCoordinateCharacter a)

theorem coordinateModeVector_inner (u v : ι → ZMod r) :
    inner ℂ (coordinateModeVector u) (coordinateModeVector v) =
      if u = v then (Fintype.card (ι → ZMod r) : ℂ) else 0 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',coordinateModeVector,WithLp.equiv_symm_apply]
  exact coordinateCharacter_orthogonal u v

def coordinateOrderSpace (q : ℕ) : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod r)) :=
  Submodule.span ℂ { v | ∃ a : ι → ZMod r, addOrderOf a = q ∧ v = coordinateModeVector a }

def coordinateOrderCoeff (a : ι → ZMod r) (f : EuclideanSpace ℂ (ι → ZMod r)) : ℂ :=
  (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * inner ℂ (coordinateModeVector a) f

def coordinateOrderProjection (q : ℕ) (f : EuclideanSpace ℂ (ι → ZMod r)) :
    EuclideanSpace ℂ (ι → ZMod r) :=
  ∑ a ∈ univ.filter (fun a : ι → ZMod r => addOrderOf a = q),
    coordinateOrderCoeff a f • coordinateModeVector a

set_option maxHeartbeats 1400000 in
theorem coordinateOrderProjection_isProjection (q : ℕ) (f : EuclideanSpace ℂ (ι → ZMod r)) :
    coordinateOrderProjection q f = (coordinateOrderSpace q).starProjection f := by
  let K : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod r)) := coordinateOrderSpace q
  have hmem : coordinateOrderProjection q f ∈ K := by
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨a,(mem_filter.mp ha).2,rfl⟩
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
  intro b hb
  have hzero (a : ι → ZMod r) (ha : addOrderOf a = q) :
      inner ℂ (coordinateModeVector a) (f-coordinateOrderProjection q f) = 0 := by
    have hN' : 0 < Fintype.card (ι → ZMod r) := Fintype.card_pos_iff.mpr ⟨0⟩
    have hN : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
    rw [inner_sub_right,sub_eq_zero]
    unfold coordinateOrderProjection
    simp only [inner_sum,inner_smul_right]
    rw [sum_eq_single a]
    · simp only [coordinateModeVector_inner,ite_true,coordinateOrderCoeff]
      rw [mul_right_comm,inv_mul_cancel₀ hN,one_mul]
    · intro k _ hk
      simp [coordinateModeVector_inner,Ne.symm hk]
    · simp [ha]
  let l := (innerSL ℂ (f-coordinateOrderProjection q f)).toLinearMap
  have hK : K ≤ l.ker := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨a,ha,rfl⟩ := hu
    exact inner_eq_zero_symm.mp (hzero a ha)
  exact hK hb

theorem coordinateOrderProjection_kernel (q : ℕ) (f : EuclideanSpace ℂ (ι → ZMod r))
    (x : ι → ZMod r) :
    (coordinateOrderProjection q f) x =
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ y, orderKernel q (x-y)*f y := by
  let ev : EuclideanSpace ℂ (ι → ZMod r) →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : ι → ZMod r => ℂ) x
  change ev (coordinateOrderProjection q f) = _
  unfold coordinateOrderProjection coordinateOrderCoeff orderKernel
  simp only [map_sum,map_smul,smul_eq_mul,PiLp.inner_apply,RCLike.inner_apply']
  change (∑ a ∈ univ.filter (fun a : ι → ZMod r => addOrderOf a = q),
    ((Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
      ∑ y, star (finiteCoordinateCharacter a y)*f y)*finiteCoordinateCharacter a x) = _
  rw [mul_sum]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [sub_eq_add_neg,finiteCoordinateCharacter_add,coordinateCharacter_neg]
  ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem orderProjection_coordinates {r : ℕ} [NeZero r] (q : ℕ)
    (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) :
    letI := M.finiteIndex
    M.orderProjection q f x =
      coordinateOrderProjection q (WithLp.toLp 2 fun z : M.Index → ZMod r => f ⟨z⟩) x.coord := by
  letI := M.finiteIndex
  letI := M.periodFintype (r := r)
  let e : M.Point (ZMod r) ≃ (M.Index → ZMod r) :=
    ⟨Point.coord,fun z => ⟨z⟩,fun _ => rfl,fun _ => rfl⟩
  rw [coordinateOrderProjection_kernel]
  unfold orderProjection orderPairKernel
  rw [Fintype.card_congr e]
  apply congrArg (fun z => (Fintype.card (M.Index → ZMod r) : ℂ)⁻¹*z)
  exact Equiv.sum_comp e (fun z => orderKernel q (x.coord-z)*f ⟨z⟩)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem coordinateOrderProjection_mode {ι : Type*} [Fintype ι] {r : ℕ} [NeZero r]
    (q : ℕ) (a : ι → ZMod r) :
    coordinateOrderProjection q (coordinateModeVector a) =
      if addOrderOf a = q then coordinateModeVector a else 0 := by
  have hN' : 0 < Fintype.card (ι → ZMod r) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hN : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  unfold coordinateOrderProjection coordinateOrderCoeff
  by_cases ha : addOrderOf a = q
  · rw [if_pos ha,sum_eq_single a]
    · rw [coordinateModeVector_inner,if_pos rfl,inv_mul_cancel₀ hN,one_smul]
    · intro b _ hb
      rw [coordinateModeVector_inner,if_neg hb,mul_zero,zero_smul]
    · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ _,ha⟩))
  · rw [if_neg ha]
    apply sum_eq_zero
    intro b hb
    have hne : b ≠ a := fun he => ha (he ▸ (mem_filter.mp hb).2)
    rw [coordinateModeVector_inner,if_neg hne,mul_zero,zero_smul]

end NilpotentActions

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {r : ℕ} [NeZero r]

def orderDelta (q : ℕ) (x : M.Point (ZMod r)) : ℂ :=
  letI := M.finiteIndex
  orderKernel q x.coord

theorem orderDelta_reducePeriod {q : ℕ} [NeZero q] (h : q ∣ r) (x : M.Point (ZMod r)) :
    M.orderDelta q x = M.orderDelta q (M.reducePeriod h x) := by
  letI := M.finiteIndex
  unfold orderDelta orderKernel
  symm
  refine sum_bij (fun a _ => liftFrequency r ∘ a) ?_ ?_ ?_ ?_
  · intro a ha
    simpa only [mem_filter,mem_univ,true_and,coordinateLift_order h] using ha
  · intro a _ b _ hab
    exact funext fun i => liftFrequency_injective h (congrFun hab i)
  · intro a ha
    obtain ⟨b,hb,he⟩ := order_eq_liftFrequency h a (mem_filter.mp ha).2
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩,he⟩
  · intro a _
    exact (finiteCoordinateCharacter_lift h a x.coord).symm

theorem orderPairKernel_symm (q : ℕ) (hq : q ∣ r) (x y : M.Point (ZMod r)) :
    M.orderPairKernel q x y = M.orderPairKernel q y x := by
  apply M.orderPairKernel_invariant q hq
  intro s hs
  exact eq_comm

theorem orderPairKernel_eq_delta (q : ℕ) (hq : q ∣ r) (x y : M.Point (ZMod r)) :
    M.orderPairKernel q x y = M.orderDelta q (x*y⁻¹) := by
  rw [← M.orderPairKernel_right q hq y⁻¹,mul_inv_cancel]
  have h₁ : (1 : M.Point (ZMod r)).coord = 0 := rfl
  simp [orderPairKernel,orderDelta,h₁]

theorem orderProjection_sample (q : ℕ) (hq : q ∣ r) (f : M.Point (ZMod r) → ℂ)
    (x : M.Point (ZMod r)) :
    letI := M.periodFintype (r := r)
    finiteLeftSample ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) (M.orderDelta q) f x =
      M.orderProjection q f x := by
  letI := M.periodFintype (r := r)
  unfold finiteLeftSample orderProjection
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  apply congrArg (fun z => (Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹*z)
  calc
    _ = (∑ y, M.orderPairKernel q (y*x) x*f (y*x)) := by
      refine sum_congr rfl fun y _ => ?_
      rw [M.orderPairKernel_eq_delta q hq,mul_inv_cancel_right]
    _ = (∑ y, M.orderPairKernel q y x*f y) :=
      Equiv.sum_comp (Equiv.mulRight x) (fun y => M.orderPairKernel q y x*f y)
    _ = _ := sum_congr rfl fun y _ => by rw [M.orderPairKernel_symm q hq]

theorem orderProjection_density (q : ℕ) (hq : q ∣ r) (k : M.Point (ZMod r) → ℂ)
    (x : M.Point (ZMod r)) :
    letI := M.periodFintype (r := r)
    finiteSampleConvolution ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) k (M.orderDelta q) x =
      M.orderProjection q k x := by
  letI := M.periodFintype (r := r)
  unfold finiteSampleConvolution orderProjection
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  congr 1
  exact sum_congr rfl fun y _ => by rw [M.orderPairKernel_eq_delta q hq,mul_comm]

theorem orderProjection_delta (q l : ℕ) (x : M.Point (ZMod r)) :
    M.orderProjection q (M.orderDelta l) x = if q = l then M.orderDelta l x else 0 := by
  letI := M.finiteIndex
  let T := univ.filter (fun a : M.Index → ZMod r => addOrderOf a = l)
  have hSum : (WithLp.toLp 2 (fun z : M.Index → ZMod r => M.orderDelta l ⟨z⟩) :
      EuclideanSpace ℂ (M.Index → ZMod r)) = ∑ a ∈ T, coordinateModeVector a := by
    ext z
    let ev : EuclideanSpace ℂ (M.Index → ZMod r) →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : M.Index → ZMod r => ℂ) z
    change M.orderDelta l ⟨z⟩ = ev (∑ a ∈ T, coordinateModeVector a)
    rw [map_sum]
    rfl
  rw [M.orderProjection_coordinates,hSum,coordinateOrderProjection_isProjection,map_sum]
  simp_rw [← coordinateOrderProjection_isProjection,coordinateOrderProjection_mode]
  have h (a : M.Index → ZMod r) (ha : a ∈ T) :
      (if addOrderOf a = q then coordinateModeVector a else 0) =
        if q = l then coordinateModeVector a else 0 := by
    have he : addOrderOf a = l := (mem_filter.mp ha).2
    simp [he,eq_comm]
  rw [sum_congr rfl h]
  split <;> simp [hSum.symm]

theorem orderDelta_convolution (q l : ℕ) (hl : l ∣ r) (x : M.Point (ZMod r)) :
    letI := M.periodFintype (r := r)
    finiteSampleConvolution ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) (M.orderDelta q) (M.orderDelta l) x =
      if q = l then M.orderDelta l x else 0 := by
  letI := M.periodFintype (r := r)
  rw [M.orderProjection_density l hl,M.orderProjection_delta]
  by_cases h : q = l
  · subst l
    rfl
  · simp [h,Ne.symm h]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def horizontalPoint {R : Type*} [CommRing R] (a b : R) : M.Point R :=
  M.yAxis b*M.xAxis a

theorem horizontalPoint_reduce [M.AxisLaws] {r q : ℕ} (h : q ∣ r) (a b : ZMod r) :
    M.reducePeriod h (M.horizontalPoint a b) =
      M.horizontalPoint (ZMod.castHom h (ZMod q) a) (ZMod.castHom h (ZMod q) b) := by
  simp only [reducePeriod,horizontalPoint,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis]

def sampledHorizontalMass (ψ : ℝ → ℝ) (A t : ℝ) : ℝ :=
  ∑ a ∈ Icc (-⌊A*t⌋) ⌊A*t⌋, ψ ((a : ℝ)/t)

def sampledHorizontalAverage (ψ : ℝ → ℝ) (A t : ℝ) (f : M.Point ℤ → ℂ) (x : M.Point ℤ) : ℂ :=
  let S := Icc (-⌊A*t⌋) ⌊A*t⌋
  (∑ a ∈ S, ∑ b ∈ S, (ψ ((a : ℝ)/t) : ℂ)*ψ ((b : ℝ)/t)*f (M.horizontalPoint a b*x)) /
    (sampledHorizontalMass ψ A t : ℂ)^2

theorem sampledHorizontalMass_pos (ψ : ℝ → ℝ) {A t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hψ : ∀ s, 0 ≤ ψ s) (h0 : ψ 0 = 1) : 0 < sampledHorizontalMass ψ A t := by
  unfold sampledHorizontalMass
  have hFloor : (0 : ℤ) ≤ ⌊A*t⌋ := Int.floor_nonneg.mpr (mul_nonneg hA ht)
  have h0mem : (0 : ℤ) ∈ Icc (-⌊A*t⌋) ⌊A*t⌋ := mem_Icc.mpr ⟨by omega,hFloor⟩
  have hbound := single_le_sum (s := Icc (-⌊A*t⌋) ⌊A*t⌋) (f := fun a : ℤ => ψ ((a : ℝ)/t))
    (fun a _ => hψ ((a : ℝ)/t)) h0mem
  simpa [h0] using (zero_lt_one.trans_le (show 1 ≤ ∑ a ∈ Icc (-⌊A*t⌋) ⌊A*t⌋, ψ ((a : ℝ)/t) by
    simpa [h0] using hbound))

def realHorizontalParameter (ψ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (ψ x / ∫ y, ψ y))

theorem realHorizontalMass_pos (ψ : ℝ → ℝ) (hCont : Continuous ψ)
    (hSupp : HasCompactSupport ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) :
    0 < ∫ x, ψ x := by
  exact hCont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hSupp hψ (x := 0) (by simp [h0])

theorem realHorizontalParameter_probability (ψ : ℝ → ℝ) (hCont : Continuous ψ)
    (hSupp : HasCompactSupport ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) :
    IsProbabilityMeasure (realHorizontalParameter ψ) := by
  have hPos := realHorizontalMass_pos ψ hCont hSupp hψ h0
  refine ⟨?_⟩
  rw [realHorizontalParameter,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((hCont.integrable_of_hasCompactSupport hSupp).div_const _)
      (Filter.Eventually.of_forall fun x => div_nonneg (hψ x) hPos.le),
    integral_div,div_self hPos.ne',ENNReal.ofReal_one]

def realHorizontalLaw (ψ : ℝ → ℝ) [MeasurableSpace (M.Point ℝ)] : Measure (M.Point ℝ) :=
  Measure.map (fun ab : ℝ × ℝ => M.horizontalPoint ab.1 ab.2)
    ((realHorizontalParameter ψ).prod (realHorizontalParameter ψ))

theorem realHorizontalLaw_probability (ψ : ℝ → ℝ) (hCont : Continuous ψ)
    (hSupp : HasCompactSupport ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    [MeasurableSpace (M.Point ℝ)]
    (hMeas : Measurable (fun ab : ℝ × ℝ => M.horizontalPoint ab.1 ab.2)) :
    IsProbabilityMeasure (M.realHorizontalLaw ψ) := by
  letI := realHorizontalParameter_probability ψ hCont hSupp hψ h0
  exact (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance

variable {r : ℕ} [NeZero r]

def finiteHorizontalDensity (x : M.Point (ZMod r)) : ℂ :=
  letI := M.periodFintype (r := r)
  (Fintype.card (M.Point (ZMod r)) : ℂ)*(r : ℂ)^(-2 : ℤ) *
    ∑ ab : ZMod r × ZMod r, if M.horizontalPoint ab.1 ab.2 = x then 1 else 0

set_option maxHeartbeats 1000000 in
theorem uniformHorizontalDensity_test (f : M.Point (ZMod r) → ℂ) :
    letI := M.periodFintype (r := r)
    (Fintype.card (M.Point (ZMod r)) : ℂ)⁻¹*∑ x, M.finiteHorizontalDensity x*f x =
      (r : ℂ)^(-2 : ℤ)*∑ ab : ZMod r × ZMod r, f (M.horizontalPoint ab.1 ab.2) := by
  letI := M.periodFintype (r := r)
  have hN : (Fintype.card (M.Point (ZMod r)) : ℂ) ≠ 0 := by
    have : Nonempty (M.Point (ZMod r)) := ⟨1⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr this).ne'
  let c : ℂ := Fintype.card (M.Point (ZMod r))
  let w : ℂ := (r : ℂ)^(-2 : ℤ)
  let I (x : M.Point (ZMod r)) (ab : ZMod r × ZMod r) : ℂ :=
    if M.horizontalPoint ab.1 ab.2 = x then 1 else 0
  change c⁻¹*(∑ x, (c*w*(∑ ab, I x ab))*f x) =
    w*(∑ ab : ZMod r × ZMod r, f (M.horizontalPoint ab.1 ab.2))
  have hSum : (∑ x, (c*w*(∑ ab, I x ab))*f x) =
      (c*w)*(∑ x, ∑ ab, I x ab*f x) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc,sum_mul]
  rw [hSum,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hN,one_mul,sum_comm]
  apply congrArg (w*·)
  exact sum_congr rfl fun ab _ => by simp [I,ite_mul]

theorem finiteHorizontalSample (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) :
    letI := M.periodFintype (r := r)
    finiteLeftSample ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) M.finiteHorizontalDensity f x =
      (r : ℂ)^(-2 : ℤ)*∑ ab : ZMod r × ZMod r, f (M.horizontalPoint ab.1 ab.2*x) := by
  letI := M.periodFintype (r := r)
  unfold finiteLeftSample
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  exact M.uniformHorizontalDensity_test (fun y => f (y*x))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {r : ℕ} [NeZero r]

def horizontalOrderDensity (q : ℕ) (x : M.Point (ZMod r)) : ℂ :=
  letI := M.periodFintype (r := r)
  finiteSampleConvolution ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
    M.finiteHorizontalDensity (M.orderDelta q) x

theorem horizontalOrderDensity_avg (q : ℕ) (x : M.Point (ZMod r)) :
    M.horizontalOrderDensity q x =
      (r : ℂ)^(-2 : ℤ)*∑ ab : ZMod r × ZMod r, M.orderDelta q (x*(M.horizontalPoint ab.1 ab.2)⁻¹) := by
  letI := M.periodFintype (r := r)
  unfold horizontalOrderDensity finiteSampleConvolution
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  exact M.uniformHorizontalDensity_test (fun y => M.orderDelta q (x*y⁻¹))

theorem horizontalOrderDensity_reduce [M.AxisLaws] {q : ℕ} [NeZero q] (hq : q ∣ r) (x : M.Point (ZMod r)) :
    M.horizontalOrderDensity q x = M.horizontalOrderDensity q (M.reducePeriod hq x) := by
  rw [horizontalOrderDensity_avg,horizontalOrderDensity_avg]
  let φ := (ZMod.castHom hq (ZMod q)).toAddMonoidHom
  let f : (ZMod r × ZMod r) →+ (ZMod q × ZMod q) := φ.prodMap φ
  have hf : Function.Surjective f :=
    (ZMod.castHom_surjective hq).prodMap (ZMod.castHom_surjective hq)
  let W (ab : ZMod q × ZMod q) := M.orderDelta q
    (M.reducePeriod hq x*(M.horizontalPoint ab.1 ab.2)⁻¹)
  have he (ab : ZMod r × ZMod r) :
      M.orderDelta q (x*(M.horizontalPoint ab.1 ab.2)⁻¹) = W (f ab) := by
    rw [M.orderDelta_reducePeriod hq,map_mul,map_inv,M.horizontalPoint_reduce]
    rfl
  simp only [he]
  have hs := normalized_sum_comp_surjective f hf W
  simpa only [Fintype.card_prod,ZMod.card,← pow_two,Nat.cast_pow,zpow_neg,zpow_ofNat,W] using hs

theorem norm_orderDelta_le (q : ℕ) (x : M.Point (ZMod r)) :
    letI := M.finiteIndex
    ‖M.orderDelta q x‖ ≤ (r : ℝ)^Fintype.card M.Index := by
  letI := M.finiteIndex
  unfold orderDelta orderKernel
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : M.Index → ZMod r, ‖finiteCoordinateCharacter a x.coord‖ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _
    _ = _ := by
      simp only [finiteCoordinateCharacter,norm_prod,ZMod.stdAddChar_apply,Circle.norm_coe,
        prod_const_one,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fun,ZMod.card,Nat.cast_pow]

theorem norm_horizontalOrderDensity_le (q : ℕ) (x : M.Point (ZMod r)) :
    letI := M.finiteIndex
    ‖M.horizontalOrderDensity q x‖ ≤ (r : ℝ)^Fintype.card M.Index := by
  letI := M.finiteIndex
  rw [horizontalOrderDensity_avg,norm_mul]
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  have hSum : ‖∑ ab : ZMod r × ZMod r, M.orderDelta q (x*(M.horizontalPoint ab.1 ab.2)⁻¹)‖ ≤
      (r : ℝ)^2 * (r : ℝ)^Fintype.card M.Index := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun ab _ => M.norm_orderDelta_le q _).trans_eq ?_)
    simp [sum_const,nsmul_eq_mul,Fintype.card_prod,ZMod.card,pow_two,Nat.cast_mul]
  calc
    _ ≤ ‖(r : ℂ)^(-2 : ℤ)‖*((r : ℝ)^2*(r : ℝ)^Fintype.card M.Index) :=
      mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    _ = _ := by
      rw [norm_zpow,Complex.norm_natCast,zpow_neg,zpow_ofNat,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem horizontalOrderDensity_one (x : M.Point (ZMod 1)) : M.horizontalOrderDensity 1 x = 1 := by
  letI := M.finiteIndex
  rw [horizontalOrderDensity_avg]
  have h (g : M.Point (ZMod 1)) : M.orderDelta 1 g = 1 := by
    have hg : g.coord = 0 := Subsingleton.elim _ _
    simp only [orderDelta,orderKernel,hg]
    rw [sum_eq_single 0]
    · simp [finiteCoordinateCharacter]
    · intro a _ ha
      exact (ha (Subsingleton.elim _ _)).elim
    · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_univ _,addOrderOf_zero⟩))
  simp [h,Fintype.card_prod,ZMod.card]

end NilpotentActions.GradedModel
end
