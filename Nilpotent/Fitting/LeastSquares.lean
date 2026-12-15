module

public import Nilpotent.Incidence.WindowBounds

/-!
# Least squares
-/

@[expose] public section

noncomputable section
open scoped BigOperators InnerProductSpace
namespace NilpotentActions

private theorem re_inner_comm_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E) :
    RCLike.re ⟪a,b⟫_ℂ = (⟪b,a⟫_ℂ).re := by
  change (⟪a,b⟫_ℂ).re = _
  rw [← inner_conj_symm (𝕜 := ℂ) a b]
  rfl

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ V]

def regularizedFitValue (L : V →L[ℂ] W) (u : W) (s : ℝ) (w : V) : ℝ :=
  2*(⟪u,L w⟫_ℂ).re-‖L w‖^2-s*‖w‖^2

def regularizedFitGraph (L : V →L[ℂ] W) (s : ℝ) : V →ₗ[ℂ] WithLp 2 (W × V) where
  toFun w := WithLp.toLp 2 (L w,(Real.sqrt s : ℂ) • w)
  map_add' x y := by simp only [map_add,smul_add,← WithLp.toLp_add,Prod.mk_add_mk]
  map_smul' c x := by simp only [RingHom.id_apply,map_smul,smul_comm (Real.sqrt s : ℂ) c,← WithLp.toLp_smul,Prod.smul_mk]

set_option maxHeartbeats 800000 in
/-- The normal equations characterize an achieved maximum, also for a singular design. -/
theorem fit_normal [CompleteSpace W] (L : V →L[ℂ] W) (u : W) {s : ℝ} (hs : 0 ≤ s) :
    ∃ w : V, L.adjoint (L w)+(s : ℂ) • w = L.adjoint u ∧
      regularizedFitValue L u s w = (⟪u,L w⟫_ℂ).re ∧
      ∀ v, regularizedFitValue L u s w - regularizedFitValue L u s v =
        ‖L (v-w)‖^2+s*‖v-w‖^2 := by
  let T := regularizedFitGraph L s
  let R := LinearMap.range T
  let U := WithLp.toLp 2 (u,(0 : V))
  letI : FiniteDimensional ℂ R := LinearMap.finiteDimensional_range T
  obtain ⟨w,hw⟩ := R.starProjection_apply_mem U
  have hOrth (v : V) : ⟪U-T w,T v⟫_ℂ = 0 := by
    rw [hw]
    exact R.starProjection_inner_eq_zero U (T v) ⟨v,rfl⟩
  have hCoord (v : V) : ⟪u-L w,L v⟫_ℂ = (s : ℂ)*⟪w,v⟫_ℂ := by
    have h := hOrth v
    rw [WithLp.prod_inner_apply] at h
    change ⟪u-L w,L v⟫_ℂ+⟪0-(Real.sqrt s : ℂ) • w,(Real.sqrt s : ℂ) • v⟫_ℂ = 0 at h
    rw [zero_sub,inner_neg_left,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ← mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt hs,← sub_eq_add_neg,sub_eq_zero] at h
    exact h
  have hGram : L.adjoint (L w)+(s : ℂ) • w = L.adjoint u := by
    apply ext_inner_right ℂ
    intro v
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    have h := hCoord v
    rw [inner_sub_left] at h
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm
  have hDiag : (⟪u,L w⟫_ℂ).re = ‖L w‖^2+s*‖w‖^2 := by
    have h := congrArg Complex.re (hCoord w)
    rw [inner_sub_left,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    change (⟪u,L w⟫_ℂ - (‖L w‖ : ℂ)^2).re = ((s : ℂ)*(‖w‖ : ℂ)^2).re at h
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul] at h
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    linarith
  refine ⟨w,hGram,?_⟩
  constructor
  · unfold regularizedFitValue
    linarith
  · intro v
    have hCross := congrArg Complex.re (hCoord v)
    simp only [inner_sub_left,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] at hCross
    rw [map_sub,@norm_sub_sq ℂ W,@norm_sub_sq ℂ V]
    rw [re_inner_comm_complex (L v) (L w),re_inner_comm_complex v w]
    unfold regularizedFitValue
    linarith

def regularizedGram [CompleteSpace W] (L : V →L[ℂ] W) (s : ℝ) : V →ₗ[ℂ] V :=
  (L.adjoint ∘L L).toLinearMap+(s : ℂ) • LinearMap.id

theorem regularizedGram_injective [CompleteSpace W] (L : V →L[ℂ] W)
    {s : ℝ} (hs : 0 < s) : Function.Injective (regularizedGram L s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  change L.adjoint (L w)+(s : ℂ) • w = 0 at hw
  have he := congrArg (fun z => ⟪z,w⟫_ℂ) hw
  rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
    inner_zero_left,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  change (‖L w‖ : ℂ)^2+(s : ℂ)*(‖w‖ : ℂ)^2 = 0 at he
  have hReal : ‖L w‖^2+s*‖w‖^2 = 0 := by exact_mod_cast he
  have hzero : ‖w‖ = 0 := by
    by_contra h
    have hp : 0 < s*‖w‖^2 := mul_pos hs (sq_pos_of_ne_zero h)
    linarith [sq_nonneg ‖L w‖]
  exact norm_eq_zero.mp hzero

def regularizedGramEquiv [CompleteSpace W] (L : V →L[ℂ] W) {s : ℝ} (hs : 0 < s) : V ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (regularizedGram L s) ⟨regularizedGram_injective L hs,
    LinearMap.surjective_of_injective (regularizedGram_injective L hs)⟩

theorem fit_normal_inverse [CompleteSpace W] (L : V →L[ℂ] W) (u : W) {s : ℝ} (hs : 0 < s) :
    let w := (regularizedGramEquiv L hs).symm (L.adjoint u)
    regularizedFitValue L u s w = (⟪u,L w⟫_ℂ).re ∧
      ∀ v, regularizedFitValue L u s v ≤ regularizedFitValue L u s w := by
  intro w
  obtain ⟨v,hv,he,hOpt⟩ := fit_normal L u hs.le
  have hvw : v = w := by
    apply regularizedGram_injective L hs
    change L.adjoint (L v)+(s : ℂ) • v = regularizedGramEquiv L hs w
    rw [hv]
    exact ((regularizedGramEquiv L hs).apply_symm_apply _).symm
  subst v
  exact ⟨he,fun v => sub_nonneg.mp (by rw [hOpt]; positivity)⟩

def weightedFitCoordinates {R : Type*} [Fintype R] (α : R → ℝ) :
    EuclideanSpace ℂ R →ₗ[ℂ] EuclideanSpace ℂ R where
  toFun f := WithLp.toLp 2 fun r => weightRoot α r*f r
  map_add' f g := by ext r; exact mul_add _ _ _
  map_smul' c f := by
    ext r
    change weightRoot α r*(c*f r) = c*(weightRoot α r*f r)
    ring

theorem weightedFitCoordinates_inner {R : Type*} [Fintype R] (α : R → ℝ) (hα : ∀ r, 0 ≤ α r)
    (a b : EuclideanSpace ℂ R) :
    ⟪weightedFitCoordinates α a,weightedFitCoordinates α b⟫_ℂ = ∑ r, (α r : ℂ)*(star (a r)*b r) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [RCLike.inner_apply']
  change star (weightRoot α r*a r)*(weightRoot α r*b r) = _
  rw [star_mul,show star (weightRoot α r) = weightRoot α r from Complex.conj_ofReal _,← weightRoot_mul_self hα]
  ring

theorem weightedFitCoordinates_norm_sq {R : Type*} [Fintype R] (α : R → ℝ) (hα : ∀ r, 0 ≤ α r)
    (b : EuclideanSpace ℂ R) : ‖weightedFitCoordinates α b‖^2 = ∑ r, α r*‖b r‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  change ‖(Real.sqrt (α r) : ℂ)*b r‖^2 = _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hα _)]

theorem weightedFitValue_eq {R : Type*} [Fintype R] (α : R → ℝ) (hα : ∀ r, 0 ≤ α r)
    (F : V →L[ℂ] EuclideanSpace ℂ R) (a : EuclideanSpace ℂ R) (η : ℝ) (w : V) :
    let L := (weightedFitCoordinates α).toContinuousLinearMap ∘L F
    let u := weightedFitCoordinates α a
    regularizedFitValue L u ((∑ r, α r)*η) w =
      ∑ r, α r*(2*(star (a r)*F w r).re-‖F w r‖^2-η*‖w‖^2) := by
  intro L u
  change 2*(⟪weightedFitCoordinates α a,weightedFitCoordinates α (F w)⟫_ℂ).re-
    ‖weightedFitCoordinates α (F w)‖^2-(∑ r, α r)*η*‖w‖^2 = _
  rw [weightedFitCoordinates_inner α hα,weightedFitCoordinates_norm_sq α hα]
  change 2*Complex.reAddGroupHom _-(∑ r, α r*‖F w r‖^2)-(∑ r, α r)*η*‖w‖^2 = _
  simp only [map_sum,Complex.reAddGroupHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem weighted_fit_normal {R : Type*} [Fintype R] (α : R → ℝ) (hα : ∀ r, 0 ≤ α r)
    (F : V →L[ℂ] EuclideanSpace ℂ R) (a : EuclideanSpace ℂ R) {η : ℝ} (hη : 0 ≤ η) :
    let L := (weightedFitCoordinates α).toContinuousLinearMap ∘L F
    let u := weightedFitCoordinates α a
    let s := (∑ r, α r)*η
    let E := fun w : V => ∑ r, α r*(2*(star (a r)*F w r).re-‖F w r‖^2-η*‖w‖^2)
    ∃ w, regularizedGram L s w = L.adjoint u ∧ E w = (⟪u,L w⟫_ℂ).re ∧ ∀ v, E v ≤ E w := by
  intro L u s E
  have hs : 0 ≤ s := mul_nonneg (Finset.sum_nonneg fun r _ => hα r) hη
  obtain ⟨w,hn,hv,he⟩ := fit_normal L u hs
  have hEq (v : V) : regularizedFitValue L u s v = E v := weightedFitValue_eq α hα F a η v
  refine ⟨w,hn,(hEq w).symm.trans hv,fun v => ?_⟩
  rw [← hEq v,← hEq w]
  exact sub_nonneg.mp (by rw [he]; positivity)

end NilpotentActions
end

noncomputable section
open scoped InnerProductSpace
namespace NilpotentActions

variable {V R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fintype R]

def fitDataEmbedding (α : R → ℝ) : EuclideanSpace ℂ R →L[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) :=
  (show EuclideanSpace ℂ R →ₗ[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) from {
    toFun := fun a => WithLp.toLp 2 (weightedFitCoordinates α a,0)
    map_add' := fun a b => by simp only [map_add,← WithLp.toLp_add,Prod.mk_add_mk,add_zero]
    map_smul' := fun c a => by simp only [map_smul,smul_zero,← WithLp.toLp_smul,Prod.smul_mk,RingHom.id_apply]
  }).toContinuousLinearMap

def fitGraphRange (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ) :
    Submodule ℂ (WithLp 2 (EuclideanSpace ℂ R × V)) :=
  LinearMap.range (regularizedFitGraph ((weightedFitCoordinates α).toContinuousLinearMap ∘L F) ((∑ r, α r)*η))

instance (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ) :
    FiniteDimensional ℂ (fitGraphRange α F η) := LinearMap.finiteDimensional_range _

def fitEnergyOperator (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ) :
    EuclideanSpace ℂ R →L[ℂ] EuclideanSpace ℂ R :=
  let J : EuclideanSpace ℂ R →L[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) := fitDataEmbedding α
  J.adjoint ∘L (fitGraphRange α F η).starProjection ∘L J

def fitEnergy (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ) (a : EuclideanSpace ℂ R) : ℝ :=
  (⟪a,fitEnergyOperator α F η a⟫_ℂ).re

theorem fitEnergyOperator_selfAdjoint (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ) :
    IsSelfAdjoint (fitEnergyOperator α F η) := by
  let J : EuclideanSpace ℂ R →L[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) := fitDataEmbedding α
  let P := (fitGraphRange α F η).starProjection
  change (J.adjoint ∘L P ∘L J).adjoint = J.adjoint ∘L P ∘L J
  have hP : P.adjoint = P := isSelfAdjoint_starProjection (fitGraphRange α F η)
  ext x
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hP,ContinuousLinearMap.comp_apply]

theorem fitEnergy_support (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ)
    (a b : EuclideanSpace ℂ R)
    (h : weightedFitCoordinates α a = 0 ∨ weightedFitCoordinates α b = 0) :
    ⟪a,fitEnergyOperator α F η b⟫_ℂ = 0 := by
  change ⟪a,(fitDataEmbedding α).adjoint ((fitGraphRange α F η).starProjection (fitDataEmbedding α b))⟫_ℂ = 0
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hZero (c : EuclideanSpace ℂ R) (hc : weightedFitCoordinates α c = 0) :
      (fitDataEmbedding α c : WithLp 2 (EuclideanSpace ℂ R × V)) = 0 := by
    change WithLp.toLp 2 (weightedFitCoordinates α c,0) = 0
    rw [hc]
    rfl
  rcases h with h | h
  · rw [hZero a h,inner_zero_left]
  · rw [hZero b h,map_zero,inner_zero_right]

theorem fitEnergy_rank (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ) :
    Module.finrank ℂ (LinearMap.range (fitEnergyOperator α F η).toLinearMap) ≤ Module.finrank ℂ V := by
  let J : EuclideanSpace ℂ R →L[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) := fitDataEmbedding α
  let L := (weightedFitCoordinates α).toContinuousLinearMap ∘L F
  let T := regularizedFitGraph L ((∑ r, α r)*η)
  let M := J.adjoint.toLinearMap ∘ₗ T
  apply (Submodule.finrank_mono (t := LinearMap.range M) ?_).trans M.finrank_range_le
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (fitGraphRange α F η).starProjection_apply_mem (J x)
  exact ⟨y,congrArg J.adjoint hy⟩

theorem fitEnergy_bounds (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (F : V →L[ℂ] EuclideanSpace ℂ R)
    (η : ℝ) (a : EuclideanSpace ℂ R) :
    0 ≤ fitEnergy α F η a ∧ fitEnergy α F η a ≤ ∑ r, α r*‖a r‖^2 := by
  let J : EuclideanSpace ℂ R →L[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) := fitDataEmbedding α
  let H := fitGraphRange α F η
  change 0 ≤ (⟪a,J.adjoint (H.starProjection (J a))⟫_ℂ).re ∧
    (⟪a,J.adjoint (H.starProjection (J a))⟫_ℂ).re ≤ _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change 0 ≤ RCLike.re ⟪J a,H.starProjection (J a)⟫_ℂ ∧ RCLike.re ⟪J a,H.starProjection (J a)⟫_ℂ ≤ _
  have hRe : RCLike.re ⟪J a,H.starProjection (J a)⟫_ℂ = RCLike.re ⟪H.starProjection (J a),J a⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) (J a) (H.starProjection (J a))]
    rfl
  rw [hRe,H.re_inner_starProjection_eq_normSq]
  refine ⟨sq_nonneg _,?_⟩
  refine (pow_le_pow_left₀ (norm_nonneg _) (H.norm_orthogonalProjectionOnto_apply_le (J a)) 2).trans_eq ?_
  have hJ : ‖J a‖^2 = ‖weightedFitCoordinates α a‖^2 := by
    change ‖WithLp.toLp 2 (weightedFitCoordinates α a,(0 : V))‖^2 = _
    rw [WithLp.norm_toLp_fst]
  rw [hJ,weightedFitCoordinates_norm_sq α hα]

set_option maxHeartbeats 1000000 in
theorem fit_operator (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (F : V →L[ℂ] EuclideanSpace ℂ R)
    {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ R) :
    let E := fun w : V => ∑ r, α r*(2*(star (a r)*F w r).re-‖F w r‖^2-η*‖w‖^2)
    (∃ w, E w = fitEnergy α F η a) ∧ (∀ v, E v ≤ fitEnergy α F η a) := by
  intro E
  let L := (weightedFitCoordinates α).toContinuousLinearMap ∘L F
  let s := (∑ r, α r)*η
  let u := weightedFitCoordinates α a
  let T := regularizedFitGraph L s
  let J : EuclideanSpace ℂ R →L[ℂ] WithLp 2 (EuclideanSpace ℂ R × V) := fitDataEmbedding α
  let H := fitGraphRange α F η
  obtain ⟨w,hw⟩ := H.starProjection_apply_mem (J a)
  have hT : T w = H.starProjection (J a) := hw
  have hCross (v : V) : ⟪u-L w,L v⟫_ℂ = (s : ℂ)*⟪w,v⟫_ℂ := by
    have h := H.starProjection_inner_eq_zero (J a) (T v) (show T v ∈ H from ⟨v,rfl⟩)
    rw [← hT,WithLp.prod_inner_apply] at h
    change ⟪u-L w,L v⟫_ℂ+⟪0-(Real.sqrt s : ℂ) • w,(Real.sqrt s : ℂ) • v⟫_ℂ = 0 at h
    have hs : 0 ≤ s := mul_nonneg (Finset.sum_nonneg fun r _ => hα r) hη
    rw [zero_sub,inner_neg_left,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      ← mul_assoc,← Complex.ofReal_mul,Real.mul_self_sqrt hs,← sub_eq_add_neg,sub_eq_zero] at h
    exact h
  have hNorm : regularizedGram L s w = L.adjoint u := by
    apply ext_inner_right ℂ
    intro v
    change ⟪L.adjoint (L w)+(s : ℂ) • w,v⟫_ℂ = ⟪L.adjoint u,v⟫_ℂ
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
    have h := hCross v
    rw [inner_sub_left] at h
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm
  have hEnergy : fitEnergy α F η a = (⟪u,L w⟫_ℂ).re := by
    change (⟪a,J.adjoint (H.starProjection (J a))⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right,← hT,WithLp.prod_inner_apply]
    change (⟪u,L w⟫_ℂ+⟪(0 : V),_⟫_ℂ).re = _
    rw [inner_zero_left,add_zero]
  obtain ⟨v,hv,hEval,hOpt⟩ := weighted_fit_normal α hα F a hη
  have he : L w = L v := by
    have hEq : regularizedGram L s (w-v) = 0 := by rw [map_sub,hNorm,hv,sub_self]
    have hh := congrArg (fun z => ⟪z,w-v⟫_ℂ) hEq
    change ⟪L.adjoint (L (w-v))+(s : ℂ) • (w-v),w-v⟫_ℂ = _ at hh
    rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
      inner_zero_left,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
    change (‖L (w-v)‖ : ℂ)^2+(s : ℂ)*(‖w-v‖ : ℂ)^2 = 0 at hh
    have hReal : ‖L (w-v)‖^2+s*‖w-v‖^2 = 0 := by exact_mod_cast hh
    have hs : 0 ≤ s := mul_nonneg (Finset.sum_nonneg fun r _ => hα r) hη
    have hZero : ‖L (w-v)‖ = 0 := by nlinarith only [hReal,mul_nonneg hs (sq_nonneg ‖w-v‖),sq_nonneg ‖L (w-v)‖]
    exact sub_eq_zero.mp (by simpa only [map_sub] using norm_eq_zero.mp hZero)
  rw [hEnergy,he,← hEval]
  exact ⟨⟨v,rfl⟩,hOpt⟩

theorem fitEnergy_scale (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (F : V →L[ℂ] EuclideanSpace ℂ R)
    {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c) (a : EuclideanSpace ℂ R) :
    fitEnergy (fun r => c*α r) F η a = c*fitEnergy α F η a := by
  obtain ⟨⟨w,hw⟩,hW⟩ := fit_operator α hα F hη a
  obtain ⟨⟨v,hv⟩,hV⟩ := fit_operator (fun r => c*α r) (fun r => mul_nonneg hc (hα r)) F hη a
  dsimp only at hw hv hW hV
  have hScale (v : V) : (∑ r, (c*α r)*(2*(star (a r)*F v r).re-‖F v r‖^2-η*‖v‖^2)) =
      c*(∑ r, α r*(2*(star (a r)*F v r).re-‖F v r‖^2-η*‖v‖^2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  apply le_antisymm
  · rw [← hv,hScale]
    exact mul_le_mul_of_nonneg_left (hW v) hc
  · rw [← hw,← hScale]
    exact hV w

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {R C D K V : Type*} [Fintype R] [Fintype C] [Fintype D] [Fintype K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def fitCellWeights (α : R → ℝ) (c : R → C) (j : C) (r : R) : ℝ := if c r = j then α r else 0

def fitPartitionEnergy (α : R → ℝ) (c : R → C) (F : V →L[ℂ] EuclideanSpace ℂ R)
    (η : ℝ) (a : EuclideanSpace ℂ R) : ℝ :=
  ∑ j, fitEnergy (fitCellWeights α c j) F η a

theorem fitCellWeights_nonneg (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (c : R → C) (j : C) (r : R) :
    0 ≤ fitCellWeights α c j r := by unfold fitCellWeights; split; exact hα r; exact le_rfl

theorem fitPartitionEnergy_refine (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (c : R → C) (d : R → D)
    (π : D → C) (hπ : ∀ r, π (d r) = c r) (F : V →L[ℂ] EuclideanSpace ℂ R) {η : ℝ}
    (hη : 0 ≤ η) (a : EuclideanSpace ℂ R) : fitPartitionEnergy α c F η a ≤ fitPartitionEnergy α d F η a := by
  let B (j : C) := univ.filter (fun i : D => π i = j)
  let E (w : V) (r : R) := 2*(star (a r)*F w r).re-‖F w r‖^2-η*‖w‖^2
  have hEq (j : C) (r : R) : (∑ i ∈ B j, fitCellWeights α d i r) = fitCellWeights α c j r := by
    dsimp only [B]
    rw [sum_filter]
    unfold fitCellWeights
    rw [sum_eq_single (d r)]
    · rw [if_pos rfl,hπ r]
    · intro i _ hi
      simp only [if_neg (Ne.symm hi),ite_self]
    · exact fun he => False.elim (he (mem_univ _))
  have hBound (j : C) : fitEnergy (fitCellWeights α c j) F η a ≤ ∑ i ∈ B j, fitEnergy (fitCellWeights α d i) F η a := by
    obtain ⟨⟨w,hw⟩,_⟩ := fit_operator (fitCellWeights α c j) (fitCellWeights_nonneg α hα c j) F hη a
    calc
      _ = ∑ r, fitCellWeights α c j r*E w r := hw.symm
      _ = ∑ i ∈ B j, ∑ r, fitCellWeights α d i r*E w r := by
        rw [sum_comm]
        exact sum_congr rfl fun r _ => by rw [← sum_mul,hEq]
      _ ≤ _ := sum_le_sum fun i _ => (fit_operator (fitCellWeights α d i) (fitCellWeights_nonneg α hα d i) F hη a).2 w
  unfold fitPartitionEnergy
  exact (sum_le_sum fun j _ => hBound j).trans_eq (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _)

def fitWindowEnergy (α : R → ℝ) (c : R → C) (F : V →L[ℂ] EuclideanSpace ℂ R)
    (η : ℝ) (a : K → EuclideanSpace ℂ R) : ℝ :=
  ((Fintype.card R : ℝ)*(Fintype.card K : ℝ))⁻¹*∑ z, fitPartitionEnergy α c F η (a z)

def fitWindowGain (α : R → ℝ) (c : R → C) (F : V →L[ℂ] EuclideanSpace ℂ R)
    (η : ℝ) (a : K → EuclideanSpace ℂ R) : ℝ :=
  fitWindowEnergy α c F η a-fitWindowEnergy α (fun _ => ()) F η a

theorem fitWindowGain_refine (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (c : R → C) (d : R → D)
    (π : D → C) (hπ : ∀ r, π (d r) = c r) (F : V →L[ℂ] EuclideanSpace ℂ R) {η : ℝ}
    (hη : 0 ≤ η) (a : K → EuclideanSpace ℂ R) : fitWindowGain α c F η a ≤ fitWindowGain α d F η a := by
  unfold fitWindowGain fitWindowEnergy
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun z _ => fitPartitionEnergy_refine α hα c d π hπ F hη (a z)) (by positivity)) _

theorem fitWindowGain_nonneg (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (c : R → C)
    (F : V →L[ℂ] EuclideanSpace ℂ R) {η : ℝ} (hη : 0 ≤ η) (a : K → EuclideanSpace ℂ R) :
    0 ≤ fitWindowGain α c F η a := by
  have h := fitWindowGain_refine α hα (fun _ => ()) c (fun _ => ()) (fun _ => rfl) F hη a
  simpa only [fitWindowGain,sub_self] using h

theorem fitWindowGain_trivial (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (η : ℝ)
    (a : K → EuclideanSpace ℂ R) : fitWindowGain α (fun _ => ()) F η a = 0 := sub_self _

def weightedFitRange (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) : Submodule ℂ (EuclideanSpace ℂ R) :=
  LinearMap.range ((weightedFitCoordinates α).toContinuousLinearMap ∘L F).toLinearMap

def fitProjectionEnergy (α : R → ℝ) (F : V →L[ℂ] EuclideanSpace ℂ R) (a : EuclideanSpace ℂ R) : ℝ :=
  ‖(weightedFitRange α F).starProjection (weightedFitCoordinates α a)‖^2

theorem fitEnergy_zero_eq_projection (α : R → ℝ) (hα : ∀ r, 0 ≤ α r)
    (F : V →L[ℂ] EuclideanSpace ℂ R) (a : EuclideanSpace ℂ R) :
    fitEnergy α F 0 a = fitProjectionEnergy α F a := by
  let L := (weightedFitCoordinates α).toContinuousLinearMap ∘L F
  let u := weightedFitCoordinates α a
  let H := weightedFitRange α F
  have hObj (w : V) : regularizedFitValue L u 0 w =
      ∑ r, α r*(2*(star (a r)*F w r).re-‖F w r‖^2-0*‖w‖^2) := by
    simpa only [mul_zero] using weightedFitValue_eq α hα F a 0 w
  obtain ⟨w,hn,he,hd⟩ := fit_normal L u (le_refl (0 : ℝ))
  have hAdj : L.adjoint u = L.adjoint (L w) := by simpa using hn.symm
  have hProj : H.starProjection u = L w := by
    refine H.eq_starProjection_of_mem_of_inner_eq_zero (show L w ∈ H from ⟨w,rfl⟩) ?_
    rintro _ ⟨v,rfl⟩
    change ⟪u-L w,L v⟫_ℂ = 0
    rw [inner_sub_left,← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
      hAdj,sub_self]
  have hVal : (⟪u,L w⟫_ℂ).re = ‖L w‖^2 := by
    have hh := congrArg (fun x => (⟪x,w⟫_ℂ).re) hAdj
    simp only [ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K] at hh
    change (⟪u,L w⟫_ℂ).re = ((‖L w‖ : ℂ)^2).re at hh
    rwa [← Complex.ofReal_pow,Complex.ofReal_re] at hh
  obtain ⟨⟨v,hv⟩,hV⟩ := fit_operator α hα F (le_refl (0 : ℝ)) a
  dsimp only at hv hV
  have hEq : fitEnergy α F 0 a = regularizedFitValue L u 0 w := by
    apply le_antisymm
    · rw [← hv,← hObj]
      exact sub_nonneg.mp (by rw [hd]; positivity)
    · rw [hObj]
      exact hV w
  rw [hEq,he,hVal]
  change _ = ‖H.starProjection u‖^2
  rw [hProj]

theorem fitWindowGain_zero_eq_projection (c : R → C)
    (F : V →L[ℂ] EuclideanSpace ℂ R) (a : K → EuclideanSpace ℂ R) :
    fitWindowGain (fun _ => 1) c F 0 a =
      ((Fintype.card R : ℝ)*(Fintype.card K : ℝ))⁻¹ *
        ∑ z, ((∑ j, fitProjectionEnergy (fitCellWeights (fun _ => 1) c j) F (a z))-
          fitProjectionEnergy (fun _ => 1) F (a z)) := by
  unfold fitWindowGain fitWindowEnergy fitPartitionEnergy
  have hOne (j : Unit) : fitCellWeights (fun _ : R => 1) (fun _ => ()) j = fun _ => 1 := by
    cases j
    funext r
    simp [fitCellWeights]
  simp only [hOne,fitEnergy_zero_eq_projection _ (fun _ => zero_le_one) _ _,
    fitEnergy_zero_eq_projection _ (fitCellWeights_nonneg _ (fun _ => zero_le_one) _ _) _ _,Fintype.sum_unique]
  rw [← mul_sub,← sum_sub_distrib]

theorem fitEnergy_coefficient_isometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (F : V →L[ℂ] EuclideanSpace ℂ R)
    (U : W ≃ₗᵢ[ℂ] V) {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ R) :
    fitEnergy α (F ∘L U.toLinearIsometry.toContinuousLinearMap) η a = fitEnergy α F η a := by
  let G := F ∘L U.toLinearIsometry.toContinuousLinearMap
  obtain ⟨⟨v,hv⟩,hV⟩ := fit_operator α hα F hη a
  obtain ⟨⟨w,hw⟩,hW⟩ := fit_operator α hα G hη a
  dsimp only at hv hw hV hW
  have h (w : W) : (∑ r, α r*(2*(star (a r)*G w r).re-‖G w r‖^2-η*‖w‖^2)) =
      ∑ r, α r*(2*(star (a r)*F (U w) r).re-‖F (U w) r‖^2-η*‖U w‖^2) := by
    simp only [G,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,U.norm_map]
  change fitEnergy α G η a = _
  apply le_antisymm
  · rw [← hw,h]
    exact hV (U w)
  · rw [← hv,← U.apply_symm_apply v,← h]
    exact hW (U.symm v)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

/-- Close the bounded column interval under the partition of outer scale s. -/
def fitOuterColumns (s D : ℕ) : Finset ℤ :=
  (Icc (-(D : ℤ)) D).biUnion fun z => tileInterval s (z/s)

theorem mem_fitOuterColumns {s D : ℕ} (hs : 0 < s) {z : ℤ} (hz : |z| ≤ (D : ℤ)) :
    z ∈ fitOuterColumns s D :=
  mem_biUnion.mpr ⟨z,mem_Icc.mpr (abs_le.mp hz),(mem_tileInterval_iff hs _ _).mpr rfl⟩

theorem fitOuterColumns_full {s D : ℕ} (hs : 0 < s) {z i : ℤ} (hz : z ∈ fitOuterColumns s D)
    (hi : z ∈ tileInterval s i) : tileInterval s i ⊆ fitOuterColumns s D := by
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  have he := ((mem_tileInterval_iff hs _ _).mp hi).symm.trans ((mem_tileInterval_iff hs _ _).mp hz)
  subst i
  exact fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩

theorem fitOuterColumns_bound {s D : ℕ} (hs : 0 < s) {z : ℤ} (hz : z ∈ fitOuterColumns s D) :
    |z| ≤ (D : ℤ)+s := by
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  have hx' := (mem_tileInterval_iff hs x (x/s)).mpr rfl
  rw [mem_Icc] at hx
  rw [← tileInterval_offset,mem_Ico] at hx' hz
  rw [abs_le]
  omega

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def fitCandidateRows (D : ℕ) : Finset M.IncidenceRow :=
  Icc (-(D : ℤ)) D ×ˢ M.integerVerticalBox D

theorem fitBox_factors {s D : ℕ} (hs : 0 < s) {p : M.MatrixEntry}
    (hp : p ∈ M.matrixBox D) :
    p.1 ∈ M.fitCandidateRows D ∧ p.2 ∈ fitOuterColumns s D := by
  obtain ⟨hx,hz,hu⟩ := (M.mem_matrixBox D p).mp hp
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hx),hu⟩,mem_fitOuterColumns hs hz⟩

/-- A nonempty list on a good neighborhood comes from a retained root
meeting the support ball. The witness w is a point where the list is read. -/
def FitListSupported (D : ℕ) (A R : ℝ) (n : ℕ) (p : M.Point ℤ)
    (f : List (M.IncidenceRow → ℂ)) : Prop :=
  f ≠ [] → ∃ (w : M.Point ℤ) (m : ℕ) (q g : M.Point ℤ),
    w ∈ M.representativeNeighborhood A n p ∧ (2 : ℝ)^m ≤ R*D ∧
    w ∈ M.digitCell m q ∧ g ∈ M.digitCell m q ∧ M.latticeGauge g ≤ R*D

/-- The three data families in the gain estimate, on either side. -/
def FitData (P : M.EntryKernel) (f : List (M.IncidenceRow → ℂ)) (a : M.EntryKernel) : Prop :=
  a = P ∨ (∃ u ∈ f, a = fun p => star (u p.1) * P p) ∨
    ∃ u ∈ f, ∃ v ∈ f, a = fun p => star (u p.1) * v p.1

theorem FitData.active {P a : M.EntryKernel} {f : List (M.IncidenceRow → ℂ)}
    (h : M.FitData P f a) {p : M.MatrixEntry} (hp : a p ≠ 0) : P p ≠ 0 ∨ f ≠ [] := by
  rcases h with rfl | ⟨u,_,rfl⟩ | ⟨u,hu,v,_,rfl⟩
  · exact Or.inl hp
  · exact Or.inl fun he => hp (by simp [he])
  · exact Or.inr fun he => by simp [he] at hu

def fitTargetData (W : Finset M.IncidenceRow) (Z : Finset ℤ) (a : M.EntryKernel)
    (z : Z) : EuclideanSpace ℂ W := WithLp.toLp 2 fun r => a (r.val,z.val)

theorem fitTarget_active {C V : Type*} [Fintype C] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Finset M.IncidenceRow} {Z : Finset ℤ} {a : M.EntryKernel}
    {α : W → ℝ} {cell : W → C} {F : V →L[ℂ] EuclideanSpace ℂ W} {η : ℝ}
    (hg : fitWindowGain α cell F η (M.fitTargetData W Z a) ≠ 0) :
    ∃ r ∈ W, ∃ z ∈ Z, a (r,z) ≠ 0 := by
  by_contra! h
  have he (z : Z) : M.fitTargetData W Z a z = 0 := by
    ext r
    exact h _ r.property _ z.property
  exact hg (by simp [fitWindowGain,fitWindowEnergy,fitPartitionEnergy,he,fitEnergy])

def fitChartRadius (A R : ℝ) := (2*M.gaugeConstant^2*(A+1))*R

theorem fitChart_close {A R : ℝ} (hA : 0 ≤ A) {n D : ℕ} (hn : (2 : ℝ)^n ≤ R*D)
    {p x y : M.Point ℤ} (hx : x ∈ M.representativeNeighborhood A n p)
    (hy : y ∈ M.representativeNeighborhood A n p) :
    M.gaugeDist (M.latticeReal x) (M.latticeReal y) ≤ M.fitChartRadius A R*D := by
  rw [fitChartRadius,mul_assoc]
  exact (M.representativeNeighborhood_diameter n p hx hy).le.trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

theorem fitList_representative {R : ℝ} (hR : 0 ≤ R) :
    ∃ H ≥ (0 : ℝ), ∀ {D : ℕ} {A : ℝ} {n : ℕ} {p : M.Point ℤ}
      {f : List (M.IncidenceRow → ℂ)}, M.FitListSupported D A R n p f → f ≠ [] →
      ∃ w ∈ M.representativeNeighborhood A n p, M.latticeGauge w ≤ H*D := by
  obtain ⟨C,hC,hdiam⟩ := M.realIncidenceCell_diameter
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  refine ⟨M.gaugeConstant*(C*R+R),by positivity,?_⟩
  intro D A n p f hs hf
  obtain ⟨w,m,q,g,hw,hm,hwq,hgq,hg⟩ := hs hf
  have he := (hdiam m q _ _ ((M.latticeReal_mem_realIncidenceCell m q w).mpr hwq)
    ((M.latticeReal_mem_realIncidenceCell m q g).mpr hgq)).trans
      (mul_le_mul_of_nonneg_left hm hC)
  rw [M.gaugeDist_latticeReal] at he
  refine ⟨w,hw,?_⟩
  simpa only [mul_assoc,inv_mul_cancel,mul_one,add_mul] using
    (M.latticeGauge_mul (w*g⁻¹) g).trans (mul_le_mul_of_nonneg_left (add_le_add he hg) hG)

variable [M.AxisLaws]

set_option maxHeartbeats 1800000 in
/-- Choose the enlargement before the
outer scale, depth, side, threshold, input, and fit. One finite row set
and one union of full outer column intervals then work at every level.
The list hypothesis is needed only when the data are multiplier products. -/
theorem fit_finite_box {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {D L K : ℕ} (hL : 2 ≤ L), scale L K 0 ≤ D →
      let s := scale L K 0
      let rows := M.fitCandidateRows (B*D)
      let cols := fitOuterColumns s (B*D)
      (∀ z ∈ cols, |z| ≤ ((B+1 : ℕ) : ℤ)*D) ∧
      (∀ z ∈ cols, ∀ i, z ∈ tileInterval s i → tileInterval s i ⊆ cols) ∧
      ∀ (side : ProductTileSide) (P₀ : M.EntryKernel), M.entrySupported (M.matrixBox D) P₀ →
      ∀ (σ : ℝ) (k : ℕ), k ≤ K+1 →
      let P := M.truncateLevels side hL K P₀ σ k
      M.entrySupported (rows ×ˢ cols) P ∧
      ∀ (W : Finset M.IncidenceRow) (Z : Finset ℤ) (n : ℕ) (p : M.Point ℤ), (2 : ℝ)^n ≤ R*D →
      (∀ r ∈ W, ∀ z ∈ Z, M.productTilePoint side (r,z) ∈ M.representativeNeighborhood A n p) →
      ∀ (f : List (M.IncidenceRow → ℂ)), M.FitListSupported D A R n p f →
      ∀ (a : M.EntryKernel), M.FitData P f a →
      ∀ {C V : Type*} [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
        [FiniteDimensional ℂ V] (α : W → ℝ) (cell : W → C) (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ),
      fitWindowGain α cell F η (M.fitTargetData W Z a) ≠ 0 → W ⊆ rows ∧ Z ⊆ cols := by
  obtain ⟨B₀,_,hsupp⟩ := M.truncateLevels_support
  obtain ⟨H,hH,hlists⟩ := M.fitList_representative hR
  let T := max (M.productTileRadius*B₀) H
  let S := max T (M.gaugeConstant*(M.fitChartRadius A R + T))
  let κ := max 2 (M.gaugeConstant*(2*M.gaugeConstant+1))
  let B := max 1 ⌈κ*S⌉₊
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hS : 0 ≤ S := hH.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hB : κ*S ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈κ*S⌉₊))
  refine ⟨B,le_max_left _ _,?_⟩
  intro D L K hL hD s rows cols
  have hs : 0 < s := truncationScale_pos hL K 0
  refine ⟨?_,fun _ hz _ hi => fitOuterColumns_full hs hz hi,?_⟩
  · intro z hz
    refine (fitOuterColumns_bound hs hz).trans ?_
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add_right (by exact_mod_cast hD : (s : ℤ) ≤ D) _
  intro side P₀ hP₀ σ k hk P
  have hP (q : M.MatrixEntry) (hq : P q ≠ 0) : M.gauge (M.matrixPoint side q) ≤ T*D := by
    have he := M.matrixBox_point_bound side (hsupp side hL hD P₀ hP₀ σ k hk q hq)
    rw [Nat.cast_mul,← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hbox (q : M.MatrixEntry) (hq : M.gauge (M.matrixPoint side q) ≤ S*D) :
      q.1 ∈ rows ∧ q.2 ∈ cols := by
    apply M.fitBox_factors hs
    apply M.matrixPoint_mem_box side q (by positivity) hq
    rw [← mul_assoc,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  refine ⟨fun q hq => mem_product.mpr (hbox q ((hP q hq).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))),?_⟩
  intro W Z n p hn hW f hf a ha C V _ _ _ _ α cell F η hg
  obtain ⟨r,hr,z,hz,hentry⟩ := M.fitTarget_active hg
  have hHit : ∃ w ∈ M.representativeNeighborhood A n p, M.latticeGauge w ≤ T*D := by
    rcases FitData.active M ha hentry with hp | hne
    · exact ⟨_,hW r hr z hz,hP _ hp⟩
    obtain ⟨w,hw,hw'⟩ := hlists hf hne
    exact ⟨w,hw,hw'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  obtain ⟨w,hw,hw'⟩ := hHit
  have hall (u) (hu : u ∈ W) (v) (hv : v ∈ Z) : u ∈ rows ∧ v ∈ cols := by
    let q := M.productTilePoint side (u,v)
    have hd : M.latticeGauge (q*w⁻¹) ≤ M.fitChartRadius A R*D := by
      rw [← M.gaugeDist_latticeReal]
      exact M.fitChart_close hA hn (hW u hu v hv) hw
    have hq := (M.latticeGauge_mul (q*w⁻¹) w).trans
      (mul_le_mul_of_nonneg_left (add_le_add hd hw') hG)
    rw [inv_mul_cancel_right,← add_mul,← mul_assoc] at hq
    exact hbox (u,v) (hq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact ⟨fun u hu => (hall u hu z hz).1,fun v hv => (hall r hr v hv).2⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {R C K V : Type*} [Fintype R] [Fintype C] [Fintype K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def rowModulation (χ : R → ℂ) : EuclideanSpace ℂ R →L[ℂ] EuclideanSpace ℂ R :=
  (show EuclideanSpace ℂ R →ₗ[ℂ] EuclideanSpace ℂ R from {
    toFun f := WithLp.toLp 2 fun r => χ r*f r
    map_add' f g := by ext r; exact mul_add _ _ _
    map_smul' c f := by ext r; change χ r*(c*f r) = c*(χ r*f r); ring
  }).toContinuousLinearMap

theorem fitEnergy_modulated (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (χ : R → ℂ) (hχ : ∀ r, ‖χ r‖ = 1)
    (F : V →L[ℂ] EuclideanSpace ℂ R) {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ R) :
    fitEnergy α F η (rowModulation χ a) = fitEnergy α (rowModulation (fun r => star (χ r)) ∘L F) η a := by
  let G := rowModulation (fun r => star (χ r)) ∘L F
  let b := rowModulation χ a
  let E (u : V) := ∑ r, α r*(2*(star (b r)*F u r).re-‖F u r‖^2-η*‖u‖^2)
  let E' (u : V) := ∑ r, α r*(2*(star (a r)*G u r).re-‖G u r‖^2-η*‖u‖^2)
  have he (u : V) : E u = E' u := by
    refine sum_congr rfl fun r _ => ?_
    change α r*(2*(star (χ r*a r)*F u r).re-‖F u r‖^2-η*‖u‖^2) =
      α r*(2*(star (a r)*(star (χ r)*F u r)).re-‖star (χ r)*F u r‖^2-η*‖u‖^2)
    rw [norm_mul,norm_star,hχ,one_mul,star_mul,mul_assoc]
  obtain ⟨⟨u,hu⟩,hU⟩ := fit_operator α hα F hη b
  obtain ⟨⟨v,hv⟩,hV⟩ := fit_operator α hα G hη a
  change fitEnergy α F η b = fitEnergy α G η a
  exact le_antisymm (hu.symm.trans_le ((he u).le.trans (hV u)))
    (hv.symm.trans_le ((he v).ge.trans (hU v)))

theorem modulated_gain (α : R → ℝ) (hα : ∀ r, 0 ≤ α r) (c : R → C)
    (χ : R → ℂ) (hχ : ∀ r, ‖χ r‖ = 1) (F : V →L[ℂ] EuclideanSpace ℂ R) (a : K → EuclideanSpace ℂ R) :
    fitWindowGain α c F 0 (fun z => rowModulation χ (a z)) =
      fitWindowGain α c (rowModulation (fun r => star (χ r)) ∘L F) 0 a := by
  unfold fitWindowGain fitWindowEnergy fitPartitionEnergy
  simp only [fitEnergy_modulated _ (fitCellWeights_nonneg α hα _ _) χ hχ F le_rfl]

def translatedCharacterSet {Γ : Type*} [Group Γ] (χ : Γ) (Λ : Finset Γ) : Finset Γ :=
  Λ.map (Equiv.mulLeft χ⁻¹).toEmbedding

theorem translatedCharacterSet_card {Γ : Type*} [Group Γ] (χ : Γ) (Λ : Finset Γ) :
    (translatedCharacterSet χ Λ).card = Λ.card := Finset.card_map _

end NilpotentActions
end
