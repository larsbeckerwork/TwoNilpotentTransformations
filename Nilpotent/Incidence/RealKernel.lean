module

public import Nilpotent.Approximation.Changes

/-!
# Real kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
namespace NilpotentActions

/-- With n integrations still present, the order-zero member is the sign.
All differences use the same binary widths, including the last box width. -/
def signJet (d n : ℕ) : ℝ → ℝ :=
  iteratedDifference (dyadicWidths d ++ [dyadicWidth d]) (truncatedPower n)

theorem signJet_zero (d : ℕ) : signJet d 0 = realDyadicSign d := by
  have hb : finiteDifference (dyadicWidth d) (truncatedPower 0) = box (dyadicWidth d) :=
    funext (truncatedPower_zero_difference (dyadicWidth_positive d).le)
  rw [signJet,realDyadicSign_eq_iteratedDifference,← hb]
  simp only [iteratedDifference,List.foldr_append,List.foldr_cons,List.foldr_nil]

theorem signJet_top (d : ℕ) : signJet d d = boxChain (dyadicWidth d) (dyadicWidths d) := by
  have h := iteratedDifference_truncatedPower (dyadicWidth_positive d).le (dyadicWidths d)
    (fun c hc => (dyadicWidths_positive d c hc).le)
  rwa [dyadicWidths_length] at h

theorem signJet_continuous (d n : ℕ) : Continuous (signJet d (n+1)) := by
  unfold signJet
  induction dyadicWidths d ++ [dyadicWidth d] with
  | nil => exact continuous_truncatedPower_succ n
  | cons a w ih => exact ih.sub (ih.comp (continuous_id.sub continuous_const))

private theorem diffPower_integrable (w : List ℝ) (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (iteratedDifference w (truncatedPower n)) volume a b := by
  induction w generalizing a b with
  | nil => exact intervalIntegrable_truncatedPower n a b
  | cons c w ih =>
    refine (ih a b).sub ?_
    simpa only [sub_add_cancel,iteratedDifference] using (ih (a-c) (b-c)).comp_sub_right c

private theorem diffPower_integral (w : List ℝ) (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, iteratedDifference w (truncatedPower n) x) =
      iteratedDifference w (truncatedPower (n+1)) b - iteratedDifference w (truncatedPower (n+1)) a := by
  induction w generalizing a b with
  | nil =>
    rcases le_total a b with hab | hba
    · exact integral_truncatedPower n hab
    · rw [intervalIntegral.integral_symm]
      exact (congrArg Neg.neg (integral_truncatedPower n hba)).trans (neg_sub _ _)
  | cons c w ih =>
    let f := iteratedDifference w (truncatedPower n)
    let g := iteratedDifference w (truncatedPower (n+1))
    have h : IntervalIntegrable (fun x => f (x-c)) volume a b := by
      simpa only [sub_add_cancel] using (diffPower_integrable w n (a-c) (b-c)).comp_sub_right c
    change (∫ x in a..b, f x - f (x-c)) = (g b-g (b-c)) - (g a-g (a-c))
    rw [intervalIntegral.integral_sub (diffPower_integrable w n a b) h,
      intervalIntegral.integral_comp_sub_right,ih,ih]
    dsimp only [g]
    abel

theorem signJet_intervalIntegrable (d n : ℕ) (a b : ℝ) :
    IntervalIntegrable (signJet d n) volume a b := diffPower_integrable _ _ _ _

theorem signJet_integral (d n : ℕ) (a b : ℝ) :
    (∫ x in a..b, signJet d n x) = signJet d (n+1) b - signJet d (n+1) a :=
  diffPower_integral _ _ _ _

theorem signJet_hasDerivAt (d n : ℕ) (x : ℝ) :
    HasDerivAt (signJet d (n+2)) (signJet d (n+1) x) x := by
  have hc := signJet_continuous d n
  have h := intervalIntegral.integral_hasDerivAt_right (signJet_intervalIntegrable d (n+1) 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  simpa only [signJet_integral,sub_add_cancel] using h.add_const (signJet d (n+2) 0)

theorem signJet_contDiff (d n : ℕ) : ContDiff ℝ n (signJet d (n+1)) := by
  induction n with
  | zero => simpa using signJet_continuous d 0
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (signJet_hasDerivAt d n x).differentiableAt,by simp,?_⟩
    rwa [show deriv (signJet d (n+2)) = signJet d (n+1) from
      funext fun x => (signJet_hasDerivAt d n x).deriv]

theorem signJet_outside {d n : ℕ} (hn : n ≤ d) :
    EqOn (signJet d n) (fun _ => 0) (Icc (0:ℝ) 1)ᶜ := by
  induction hn using Nat.decreasingInduction with
  | self =>
    intro x hx
    rw [signJet_top]
    exact boxChain_eq_zero_outside (dyadicWidths d)
      (fun c hc => (dyadicWidths_positive d c hc).le) x (by rwa [dyadicWidths_sum])
  | of_succ n hn ih =>
    intro x hx
    cases n with
    | zero => simp [signJet_zero,realDyadicSign,show x ∉ Ico (0:ℝ) 1 from
        fun h => hx (Ico_subset_Icc_self h)]
    | succ n =>
      have he : signJet d (n+2) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun _ hy => ih hy
      exact (signJet_hasDerivAt d n x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he)

theorem signJet_endpoint {d n : ℕ} (hn : n+1 ≤ d) {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) :
    signJet d (n+1) x = 0 := by
  have h := (signJet_outside hn).closure (signJet_continuous d n) continuous_const
  rw [closure_compl,interior_Icc] at h
  exact h hx

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology
namespace NilpotentActions

def horizontalKnot (t i : ℕ) : ℝ := (i:ℝ)/t

theorem horizontalKnot_lt {t : ℕ} (ht : 0 < t) (i : ℕ) :
    horizontalKnot t i < horizontalKnot t (i+1) := by
  unfold horizontalKnot
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) (by positivity)

/-- Smooth extension of the jet from a single half-open cell. The top derivative
uses the sign at the left endpoint and remains constant on the extension. -/
def signPiece (d t i : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => realDyadicSign d (horizontalKnot t i)
  | n+1, x => (∫ y in horizontalKnot t i..x, signPiece d t i n y) +
      signJet d (n+1) (horizontalKnot t i)

private theorem signPiece_deriv_step (d t i n : ℕ) (hc : Continuous (signPiece d t i n)) (x : ℝ) :
    HasDerivAt (signPiece d t i (n+1)) (signPiece d t i n x) x :=
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (horizontalKnot t i) x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem signPiece_smooth (d t i n : ℕ) : ContDiff ℝ ∞ (signPiece d t i n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    have h := signPiece_deriv_step d t i n ih.continuous
    refine contDiff_infty_iff_deriv.mpr ⟨fun x => (h x).differentiableAt,?_⟩
    rwa [show deriv (signPiece d t i (n+1)) = signPiece d t i n from funext fun x => (h x).deriv]

theorem signPiece_hasDerivAt (d t i n : ℕ) (x : ℝ) :
    HasDerivAt (signPiece d t i (n+1)) (signPiece d t i n x) x :=
  signPiece_deriv_step _ _ _ _ (signPiece_smooth d t i n).continuous x

theorem signPiece_iteratedDeriv (d t i : ℕ) {n k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (signPiece d t i n) = signPiece d t i (n-k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ',show deriv (signPiece d t i (n+1)) = signPiece d t i n from
        funext fun x => (signPiece_hasDerivAt d t i n x).deriv,Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ hk)

theorem signPiece_eq {d t i : ℕ} (ht : 0 < t) (hi : i < t) (hd : 2^d ∣ t) (n : ℕ) :
    EqOn (signPiece d t i n) (signJet d n) (Ico (horizontalKnot t i) (horizontalKnot t (i+1))) := by
  induction n with
  | zero =>
    intro x hx
    rw [signPiece,signJet_zero]
    apply Complex.ofReal_injective
    exact (realDyadicSign_sample ht hi).trans
      (realDyadicSign_constant_on_cell ht hi hd (by simpa [horizontalKnot] using hx)).symm
  | succ n ih =>
    intro x hx
    rw [signPiece,intervalIntegral.integral_congr_Ioo_of_le hx.1 (g := signJet d n),
      signJet_integral,sub_add_cancel]
    intro y hy
    exact ih ⟨hy.1.le,hy.2.trans hx.2⟩

theorem signPiece_eq_closed {d t i : ℕ} (ht : 0 < t) (hi : i < t) (hd : 2^d ∣ t) (n : ℕ) :
    EqOn (signPiece d t i (n+1)) (signJet d (n+1))
      (Icc (horizontalKnot t i) (horizontalKnot t (i+1))) := by
  have h := (signPiece_eq ht hi hd (n+1)).closure (signPiece_smooth _ _ _ _).continuous
    (signJet_continuous d n)
  rwa [closure_Ico (horizontalKnot_lt ht i).ne] at h

theorem signJet_iteratedDeriv_of_mem {d t i n k : ℕ}
    (ht : 0 < t) (hi : i < t) (hd : 2^d ∣ t) (hk : k ≤ n)
    {x : ℝ} (hx : x ∈ Ioo (horizontalKnot t i) (horizontalKnot t (i+1))) :
    iteratedDeriv k (signJet d n) x = signJet d (n-k) x := by
  have h : signPiece d t i n =ᶠ[𝓝[univ] x] signJet d n := by
    rw [nhdsWithin_univ]
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy =>
      signPiece_eq ht hi hd n (Ioo_subset_Ico_self hy)
  rw [← iteratedDerivWithin_univ,← h.iteratedDerivWithin_eq
    (signPiece_eq ht hi hd n (Ioo_subset_Ico_self hx)),
    iteratedDerivWithin_univ,signPiece_iteratedDeriv d t i hk]
  exact signPiece_eq ht hi hd _ (Ioo_subset_Ico_self hx)

theorem signJet_iteratedDeriv_right {d t i n k : ℕ}
    (ht : 0 < t) (hi : i < t) (hd : 2^d ∣ t) (hk : k ≤ n)
    {x : ℝ} (hx : x ∈ Ico (horizontalKnot t i) (horizontalKnot t (i+1))) :
    iteratedDerivWithin k (signJet d n) (Ici x) x = signJet d (n-k) x := by
  have h : signPiece d t i n =ᶠ[𝓝[≥] x] signJet d n :=
    eventually_of_mem (Ico_mem_nhdsGE_of_mem hx) fun _ hy => signPiece_eq ht hi hd n hy
  rw [← h.iteratedDerivWithin_eq (signPiece_eq ht hi hd n hx),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici x)
      ((signPiece_smooth d t i n).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffAt self_mem_Ici,
    signPiece_iteratedDeriv d t i hk]
  exact signPiece_eq ht hi hd _ hx

/-- Apply with d for the X sign and 1 for the Y sign. Any common refinement
of the dyadic pieces gives the same derivatives on their right sides. -/
theorem signPrimitives {d : ℕ} (hd : 0 < d) :
    ContDiff ℝ (↑(d-1 : ℕ)) (signJet d d) ∧
    Function.support (signJet d d) ⊆ Ioo (0:ℝ) 1 ∧
    ∀ {t i : ℕ}, 0 < t → i < t → 2^d ∣ t →
      (∀ x ∈ Ioo (horizontalKnot t i) (horizontalKnot t (i+1)),
        iteratedDeriv d (signJet d d) x = realDyadicSign d x) ∧
      ∀ x ∈ Ico (horizontalKnot t i) (horizontalKnot t (i+1)),
        iteratedDerivWithin d (signJet d d) (Ici x) x = realDyadicSign d x := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact signJet_contDiff _ n
  · intro x hx
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact Classical.byContradiction fun h => hx (signJet_endpoint le_rfl h)
  · intro t i ht hi hd
    constructor
    · intro x hx
      rw [signJet_iteratedDeriv_of_mem ht hi hd le_rfl hx,Nat.sub_self,signJet_zero]
    · intro x hx
      rw [signJet_iteratedDeriv_right ht hi hd le_rfl hx,Nat.sub_self,signJet_zero]

example : iteratedDerivWithin 2 (signJet 2 2) (Ici (1/2)) (1/2) = -1 := by
  rw [(signPrimitives (d := 2) (by decide)).2.2 (t := 4) (i := 2) (by decide) (by decide)
    (by decide) |>.2 _ (by norm_num [horizontalKnot])]
  norm_num [realDyadicSign,Finset.prod_range_succ]

end NilpotentActions
end

noncomputable section
open Finset Module
open scoped ContDiff
namespace NilpotentActions

/-- Smooth functions form a vector space on which constant derivatives commute. -/
def smoothScalar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (0:ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro a f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x => a • f x)
    exact hf.const_smul a

namespace smoothScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth (f : smoothScalar E) : ContDiff ℝ ∞ f.val := by
  exact (show ContDiff ℝ ∞ f.val from f.property)

theorem diff (f : smoothScalar E) : Differentiable ℝ f.val :=
  (smooth f).differentiable (by simp)

def direction (v : E) : End ℝ (smoothScalar E) where
  toFun f := ⟨fun x => fderiv ℝ f.val x v,by
    change ContDiff ℝ ∞ (fun x => fderiv ℝ f.val x v)
    exact ((smooth f).fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.val + g.val) x v = fderiv ℝ f.val x v + fderiv ℝ g.val x v
    rw [fderiv_add (diff f x) (diff g x)]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (a • f.val) x v = a • fderiv ℝ f.val x v
    rw [fderiv_const_smul (diff f x)]
    rfl

theorem direction_apply (v : E) (f : smoothScalar E) (x : E) :
    (direction v f).val x = deriv (fun t : ℝ => f.val (x + t • v)) 0 :=
  (DifferentiableAt.lineDeriv_eq_fderiv (v := v) (diff f x)).symm

theorem direction_commute (u v : E) : Commute (direction u) (direction v) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y v) x u =
    fderiv ℝ (fun y => fderiv ℝ f.val y u) x v
  have hd := ((smooth f).fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const v),
      fderiv_clm_apply hd (differentiableAt_const u)]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
    ContinuousLinearMap.flip_apply]
  exact (smooth f).contDiffAt.isSymmSndFDerivAt (by simp) u v

theorem direction_iterate (f : smoothScalar E) (x v : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f.val (x+t • v)) =
      fun t : ℝ => ((direction v ^ n) f).val (x+t • v) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,pow_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,pow_succ']
    funext t
    let g := (direction v ^ n) f
    have hv : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact ((diff g (x+t • v)).hasFDerivAt.comp_hasDerivAt t hv).deriv

/-- Differentiate on the diagonal (t,-t) after a derivative in a third direction.
The order on the right places the third derivative between the two sets of partials. -/
theorem direction_binomial (f : smoothScalar E) (u v w : E) (d : ℕ) :
    iteratedDeriv d (fun t : ℝ => (direction w f).val (t • (u-v))) 0 =
      ∑ j ∈ range (d+1), (-1 : ℝ)^j * (d.choose j : ℝ) *
        ((direction v ^ j) (direction w ((direction u ^ (d-j)) f))).val 0 := by
  have he : direction (u-v) = (-1 : ℝ) • direction v + direction u := by
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext x
    change fderiv ℝ g.val x (u-v) = (-1:ℝ) • (fderiv ℝ g.val x v) + fderiv ℝ g.val x u
    rw [map_sub,neg_one_smul,sub_eq_neg_add]
  have hc : Commute ((-1 : ℝ) • direction v) (direction u) := by
    exact (direction_commute v u).smul_left _
  let L : End ℝ (smoothScalar E) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (0 : E)).comp ((smoothScalar E).subtype.comp (LinearMap.applyₗ (R := ℝ) (direction w f)))
  have h := congrFun (direction_iterate (direction w f) 0 (u-v) d) 0
  simp only [zero_add,zero_smul] at h
  rw [h]
  change L ((direction (u-v)) ^ d) = _
  rw [he,hc.add_pow',Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
    d.choose j • (((-1 : ℝ) • direction v) ^ j * direction u ^ k)), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_nsmul,smul_pow,smul_mul_assoc,map_smul,nsmul_eq_mul,smul_eq_mul,← mul_assoc,
    mul_comm (↑(d.choose j) : ℝ)]
  congr 1
  change ((direction v ^ j) (((direction u ^ (d-j)) * direction w) f)).val 0 = _
  rw [((direction_commute u w).pow_left (d-j)).eq]
  rfl

end smoothScalar

end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff Classical
namespace NilpotentActions

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def SmoothReal (f : M.Point ℝ → ℝ) : Prop :=
  letI := M.finiteIndex
  ContDiff ℝ ∞ (fun x : M.Index → ℝ => f ⟨x⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [M.ProductLaws] in
theorem smooth_axis_path (i : M.Index) {s : E → ℝ} (hs : ContDiff ℝ ∞ s) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun z => (M.coordinateAxis i (s z)).coord) := by
  let := M.finiteIndex
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · simpa only [coordinateAxis,hj,ite_true] using hs
  · simp only [coordinateAxis,ite_eq_right hj]
    exact contDiff_const

set_option maxHeartbeats 900000 in
theorem smooth_product_path (a b : E → M.Point ℝ) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun z => (a z).coord) → ContDiff ℝ ∞ (fun z => (b z).coord) →
      ContDiff ℝ ∞ (fun z => (a z*b z).coord) := by
  let := M.finiteIndex
  intro ha hb
  exact (contDiff_pi.mpr M.contDiff_productCoord).comp (ha.prodMk hb)

theorem axis_zero_real (i : M.Index) : M.coordinateAxis i (0:ℝ) = 1 := by
  ext j
  change (if j = i then (0:ℝ) else 0) = 0
  simp

theorem axis_neg_real (i : M.Index) (u : ℝ) :
    M.coordinateAxis i (-u) = (M.coordinateAxis i u)⁻¹ := by
  ext j
  change (if j = i then -u else 0) = -(if j = i then u else 0)
  split <;> simp

def conjugateCurve (u r : ℝ) : M.Point ℝ := M.xAxis u * M.yAxis r * M.xAxis (-u)

theorem conjugateCurve_zero (u : ℝ) : M.conjugateCurve u 0 = 1 := by
  rw [conjugateCurve,xAxis,xAxis,yAxis,M.axis_zero_real,M.axis_neg_real,mul_one,mul_inv_cancel]

theorem conjugateCurve_scale (u r : ℝ) :
    M.dilate u (M.conjugateCurve 1 r) = M.conjugateCurve u (u*r) := by
  change M.dilationHom u (M.xAxis 1 * M.yAxis r * M.xAxis (-1)) = _
  rw [map_mul,map_mul]
  change M.dilate u (M.xAxis 1) * M.dilate u (M.yAxis r) * M.dilate u (M.xAxis (-1)) = _
  rw [xAxis,yAxis,M.dilate_coordinateAxis _ _ _ M.xWeight,
    M.dilate_coordinateAxis _ _ _ M.yWeight,M.dilate_coordinateAxis _ _ _ M.xWeight,
    mul_one,mul_neg_one]
  rfl

def conjugateSpeed (i : M.Index) : ℝ := deriv (fun r => (M.conjugateCurve 1 r).coord i) 0

theorem conjugateCurve_smooth (u : ℝ) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun r => (M.conjugateCurve u r).coord) := by
  let := M.finiteIndex
  exact M.smooth_product_path (fun r => M.xAxis u * M.yAxis r) (fun _ => M.xAxis (-u))
    (M.smooth_product_path (fun _ => M.xAxis u) M.yAxis contDiff_const
      (M.smooth_axis_path M.yIndex contDiff_id)) contDiff_const

/-- Differentiating the dilation identity removes one power of the scale. -/
theorem conjugateCurve_velocity {u : ℝ} (hu : u ≠ 0) :
    letI := M.finiteIndex
    HasDerivAt (fun r => (M.conjugateCurve u r).coord)
      (fun i => u^(M.weight i-1)*M.conjugateSpeed i) 0 := by
  let := M.finiteIndex
  apply hasDerivAt_pi.mpr
  intro i
  have h₁ := ((contDiff_pi.mp (M.conjugateCurve_smooth 1) i).differentiable (by simp) 0).hasDerivAt
  have h₂ := ((contDiff_pi.mp (M.conjugateCurve_smooth u) i).differentiable (by simp) 0).hasDerivAt
  have ht : HasDerivAt (fun r : ℝ => u*r) u 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul u
  have h₃ := (show HasDerivAt (fun r => (M.conjugateCurve u r).coord i)
    (deriv (fun r => (M.conjugateCurve u r).coord i) 0) (u*0) from by simpa using h₂).comp 0 ht
  have he : (fun r => u^M.weight i * (M.conjugateCurve 1 r).coord i) =
      (fun r => (M.conjugateCurve u r).coord i) ∘ (fun r => u*r) :=
    funext fun r => congrArg (fun g => g.coord i) (M.conjugateCurve_scale u r)
  have h₄ := h₁.const_mul (u^M.weight i)
  rw [he] at h₄
  have h₅ := h₃.unique h₄
  suffices hv : deriv (fun r => (M.conjugateCurve u r).coord i) 0 =
      u^(M.weight i-1)*M.conjugateSpeed i by
    rw [← hv]
    exact h₂
  apply mul_right_cancel₀ hu
  rw [h₅,show u^M.weight i = u^(M.weight i-1)*u from by
    rw [← pow_succ,Nat.sub_add_cancel (M.positive i)]]
  unfold conjugateSpeed
  ring

/-- In the conjugated derivative the evaluation point is fixed. Its dependence
on u has degree at most d-1, by the weights of the individual velocities. -/
theorem conjugateCurve_vanish (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ)
    (hc : Continuous (fun u => deriv (fun r => f (M.conjugateCurve u r * g)) 0)) :
    iteratedDeriv d (fun u => deriv (fun r => f (M.conjugateCurve u r * g)) 0) 0 = 0 := by
  let := M.finiteIndex
  let F (z : M.Index → ℝ) := f ((⟨z⟩ : M.Point ℝ)*g)
  have hf' : ContDiff ℝ ∞ (fun z : M.Index → ℝ => f ⟨z⟩) := hf
  have hF' := hf'.comp
    (M.smooth_product_path (fun z : M.Index → ℝ => ⟨z⟩) (fun _ => g) contDiff_id contDiff_const)
  have hF : ContDiff ℝ ∞ F := hF'
  let L := fderiv ℝ F (1 : M.Point ℝ).coord
  let a (i : M.Index) := M.conjugateSpeed i * L (Pi.single i 1)
  let b (i : M.Index) (u : ℝ) := a i * u ^ (M.weight i-1)
  have he : (fun u => deriv (fun r => f (M.conjugateCurve u r * g)) 0) =
      (fun u => ∑ i, b i u) := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) hc
      (show Continuous (fun u => ∑ i, b i u) from by unfold b; fun_prop)
    intro u hu
    let v (i : M.Index) := u^(M.weight i-1)*M.conjugateSpeed i
    have h := ((hF.differentiable (by simp) (M.conjugateCurve u 0).coord).hasFDerivAt.comp_hasDerivAt
      0 (M.conjugateCurve_velocity (u := u) hu)).deriv
    rw [M.conjugateCurve_zero] at h
    refine h.trans ?_
    change L v = ∑ i, b i u
    have hv : v = ∑ i : M.Index, v i • (Pi.single i 1 : M.Index → ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hv,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    dsimp [v,b,a]
    ring
  rw [he,iteratedDeriv_fun_sum (f := b)]
  · refine sum_eq_zero fun i _ => ?_
    have hi : d ≠ M.weight i-1 := by
      have := M.positive i
      have := M.bound i
      omega
    dsimp only [b]
    rw [iteratedDeriv_const_mul_field _ (fun u : ℝ => u^(M.weight i-1)),
      iteratedDeriv_fun_pow_zero,ite_eq_right hi,Nat.cast_zero,mul_zero]
  · intro i _
    dsimp only [b]
    fun_prop

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset Module NilpotentActions.smoothScalar
open scoped ContDiff Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- The outer field differentiates by left multiplication by the Y subgroup. -/
def horizontalA (f : M.Point ℝ → ℝ) (g : M.Point ℝ) : ℝ :=
  deriv (fun r => f (M.yAxis r * g)) 0

/-- The inner field differentiates by left multiplication by the X subgroup. -/
def horizontalB (f : M.Point ℝ → ℝ) (g : M.Point ℝ) : ℝ :=
  deriv (fun u => f (M.xAxis u * g)) 0

abbrev Triples := ℝ × ℝ × ℝ
def du : Triples := (1,0,0)
def dv : Triples := (0,1,0)
def dr : Triples := (0,0,1)

def xyx (g : M.Point ℝ) (p : Triples) : M.Point ℝ :=
  M.xAxis p.1 * M.yAxis p.2.2 * M.xAxis p.2.1 * g

def xyxTest (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ) :
    smoothScalar Triples := by
  let := M.finiteIndex
  refine ⟨fun p => f (M.xyx g p),?_⟩
  change ContDiff ℝ ∞ (fun p => f (M.xyx g p))
  have h := M.smooth_product_path (fun p : Triples => M.xAxis p.1) (fun p => M.yAxis p.2.2)
    (M.smooth_axis_path M.xIndex contDiff_fst) (M.smooth_axis_path M.yIndex
      (contDiff_snd.comp contDiff_snd))
  have h' := M.smooth_product_path (fun p : Triples => M.xAxis p.1 * M.yAxis p.2.2)
    (fun p => M.xAxis p.2.1) h (M.smooth_axis_path M.xIndex (contDiff_fst.comp contDiff_snd))
  have h'' := M.smooth_product_path (fun p : Triples => M.xAxis p.1 * M.yAxis p.2.2 * M.xAxis p.2.1)
    (fun _ => g) h' contDiff_const
  have hf' : ContDiff ℝ ∞ (fun z : M.Index → ℝ => f ⟨z⟩) := hf
  have ht := hf'.comp h''
  exact ht

set_option maxHeartbeats 950000 in
private theorem xyxTest_diag (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ) (u : ℝ) :
    (direction dr (M.xyxTest f hf g)).val (u • (du-dv)) =
      deriv (fun r => f (M.conjugateCurve u r * g)) 0 := by
  rw [direction_apply]
  apply congrArg (fun F : ℝ → ℝ => deriv F 0)
  funext r
  change f (M.xyx g (u • (du-dv)+r • dr)) = _
  simp [xyx,conjugateCurve,du,dv,dr]

variable [M.AxisLaws]

private theorem xyxTest_left (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ)
    (k : ℕ) (p : Triples) :
    ((direction du ^ k) (M.xyxTest f hf g)).val p = (M.horizontalB^[k] f) (M.xyx g p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,direction_apply,Function.iterate_succ_apply',horizontalB]
    congr 1
    funext t
    rw [ih]
    simp [xyx,du,add_comm p.1 t,M.xAxis_add,mul_assoc]

private theorem xyxTest_right (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ)
    (k j : ℕ) (v : ℝ) :
    ((direction dv ^ j) (direction dr ((direction du ^ k) (M.xyxTest f hf g)))).val (0,v,0) =
      (M.horizontalB^[j] (M.horizontalA (M.horizontalB^[k] f))) (M.xAxis v*g) := by
  induction j generalizing v with
  | zero =>
    rw [pow_zero,one_apply_eq_self,direction_apply,Function.iterate_zero_apply,horizontalA]
    congr 1
    funext t
    rw [M.xyxTest_left]
    have hz : M.xAxis (0 : ℝ) = 1 := M.axis_zero_real _
    simp [xyx,dr,hz,mul_assoc]
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,direction_apply,Function.iterate_succ_apply',horizontalB]
    congr 1
    funext t
    have hp : (0,v,0) + t • dv = (0,t+v,0) := by ext <;> simp [dv,add_comm]
    rw [hp,ih,M.xAxis_add,mul_assoc]

private theorem xyxTest_vanish (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ) :
    (∑ j ∈ range (d+1), (-1 : ℝ)^j * (d.choose j : ℝ) *
      (M.horizontalB^[j] (M.horizontalA (M.horizontalB^[d-j] f))) g) = 0 := by
  have hc : Continuous (fun u => deriv (fun r => f (M.conjugateCurve u r * g)) 0) := by
    simp_rw [← M.xyxTest_diag f hf g]
    exact (smooth _).continuous.comp (continuous_id.smul continuous_const)
  have he := M.conjugateCurve_vanish f hf g hc
  simp_rw [← M.xyxTest_diag f hf g] at he
  rw [direction_binomial] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  have h := M.xyxTest_right f hf g (d-j) j 0
  rw [show M.xAxis (0:ℝ) = 1 from M.axis_zero_real _,one_mul] at h
  exact congrArg (fun z => (-1:ℝ)^j * (d.choose j : ℝ) * z) h.symm

/-- The index j counts X derivatives following the outer X derivative.
Thus the coefficient of B^(j+1) A B^(d-j-1) is (-1)^j choose(d,j+1). -/
theorem horizontal_commutator (f : M.Point ℝ → ℝ) (hf : M.SmoothReal f) (g : M.Point ℝ) :
    M.horizontalA (M.horizontalB^[d] f) g =
      ∑ j ∈ range d, (-1:ℝ)^j * (d.choose (j+1) : ℝ) *
        M.horizontalB (M.horizontalB^[j] (M.horizontalA (M.horizontalB^[d-(j+1)] f))) g := by
  have h := M.xyxTest_vanish f hf g
  rw [sum_range_succ'] at h
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Function.iterate_zero_apply,Nat.sub_zero] at h
  rw [eq_neg_of_add_eq_zero_right h,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ,Function.iterate_succ_apply']
  ring

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} {M : GradedModel d}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : M.Point ℝ → ℝ}

theorem SmoothReal.comp {z : E → M.Point ℝ} (hf : M.SmoothReal f) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p => (z p).coord) → ContDiff ℝ ∞ (fun p => f (z p)) := by
  let := M.finiteIndex
  intro hz
  have h : ContDiff ℝ ∞ (fun p : M.Index → ℝ => f ⟨p⟩) := hf
  have h' := h.comp hz
  exact h'

theorem SmoothReal.mul (hf : M.SmoothReal f) (hg : M.SmoothReal g) :
    M.SmoothReal (fun p => f p * g p) := by
  let := M.finiteIndex
  unfold SmoothReal at *
  exact ContDiff.mul hf hg

theorem SmoothReal.add (hf : M.SmoothReal f) (hg : M.SmoothReal g) :
    M.SmoothReal (fun p => f p + g p) := by
  let := M.finiteIndex
  unfold SmoothReal at *
  exact ContDiff.add hf hg

theorem SmoothReal.sum {ι : Type*} [Fintype ι] {a : ι → M.Point ℝ → ℝ}
    (ha : ∀ i, M.SmoothReal (a i)) : M.SmoothReal (fun p => ∑ i, a i p) := by
  let := M.finiteIndex
  unfold SmoothReal at *
  exact ContDiff.sum fun i _ => ha i

variable [M.ProductLaws]

theorem SmoothReal.on_axis (hf : M.SmoothReal f) (i : M.Index) (p : M.Point ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => f (M.coordinateAxis i t * p)) := by
  let := M.finiteIndex
  exact hf.comp (z := fun t => M.coordinateAxis i t * p)
    (M.smooth_product_path (M.coordinateAxis i) (fun _ => p)
      (M.smooth_axis_path i contDiff_id) contDiff_const)

omit [M.ProductLaws] in
theorem smooth_partial_zero (z : E → ℝ → ℝ) (hz : ContDiff ℝ ∞ (Function.uncurry z)) :
    ContDiff ℝ ∞ (fun p => deriv (z p) 0) := by
  have h := hz.fderiv (g := fun _ => (0:ℝ)) contDiff_const (by simp : ∞+1 ≤ (∞ : ℕ∞ω))
  simp only [← fderiv_apply_one_eq_deriv]
  exact h.clm_apply contDiff_const

theorem SmoothReal.axis_family (hf : M.SmoothReal f) (i : M.Index) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : (M.Index → ℝ) × ℝ =>
      f (M.coordinateAxis i p.2 * (⟨p.1⟩ : M.Point ℝ))) := by
  let := M.finiteIndex
  let U := (M.Index → ℝ) × ℝ
  let a (p : U) := M.coordinateAxis i p.2
  let b (p : U) : M.Point ℝ := ⟨p.1⟩
  have ha : ContDiff ℝ ∞ (fun p => (a p).coord) :=
    M.smooth_axis_path i (s := fun p : U => p.2) contDiff_snd
  have hb : ContDiff ℝ ∞ (fun p => (b p).coord) := contDiff_fst
  have hc := M.smooth_product_path a b ha hb
  exact hf.comp (z := fun p : U => a p * b p) hc

theorem SmoothReal.direction (hf : M.SmoothReal f) (i : M.Index) :
    M.SmoothReal (fun p => deriv (fun t : ℝ => f (M.coordinateAxis i t * p)) 0) := by
  let := M.finiteIndex
  let z (x : M.Index → ℝ) (t : ℝ) := f (M.coordinateAxis i t * (⟨x⟩ : M.Point ℝ))
  have hz : ContDiff ℝ ∞ (Function.uncurry z) := hf.axis_family i
  change ContDiff ℝ ∞ (fun x => deriv (z x) 0)
  exact smooth_partial_zero z hz

theorem SmoothReal.A (hf : M.SmoothReal f) : M.SmoothReal (M.horizontalA f) :=
  hf.direction _

theorem SmoothReal.B (hf : M.SmoothReal f) : M.SmoothReal (M.horizontalB f) :=
  hf.direction _

theorem SmoothReal.B_iterate (hf : M.SmoothReal f) (n : ℕ) : M.SmoothReal (M.horizontalB^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.B

variable [M.AxisLaws]

theorem SmoothReal.hasDeriv_A (hf : M.SmoothReal f) (p : M.Point ℝ) (y : ℝ) :
    HasDerivAt (fun t => f (M.yAxis t * p)) (M.horizontalA f (M.yAxis y * p)) y := by
  have h := ((hf.on_axis M.yIndex p).differentiable (by simp) y).hasDerivAt
  have he : M.horizontalA f (M.yAxis y * p) = deriv (fun t => f (M.yAxis t * p)) y := by
    simp only [horizontalA,← mul_assoc,← M.yAxis_add]
    simpa using deriv_comp_add_const (fun t => f (M.yAxis t * p)) y 0
  rw [he]
  exact h

theorem SmoothReal.hasDeriv_B (hf : M.SmoothReal f) (p : M.Point ℝ) (x : ℝ) :
    HasDerivAt (fun t => f (M.xAxis t * p)) (M.horizontalB f (M.xAxis x * p)) x := by
  have h := ((hf.on_axis M.xIndex p).differentiable (by simp) x).hasDerivAt
  have he : M.horizontalB f (M.xAxis x * p) = deriv (fun t => f (M.xAxis t * p)) x := by
    simp only [horizontalB,← mul_assoc,← M.xAxis_add]
    simpa using deriv_comp_add_const (fun t => f (M.xAxis t * p)) x 0
  rw [he]
  exact h

variable (M)
omit [M.AxisLaws]

theorem x_read_x (t : ℝ) (p : M.Point ℝ) :
    (M.xAxis t*p).coord M.xIndex = t + p.coord M.xIndex := by
  change (M.horizontalHom (M.xAxis t*p)).toAdd.1 = _
  rw [map_mul,M.horizontalHom_xAxis]
  rfl

theorem x_read_y (t : ℝ) (p : M.Point ℝ) :
    (M.xAxis t*p).coord M.yIndex = p.coord M.yIndex := by
  change (M.horizontalHom (M.xAxis t*p)).toAdd.2 = _
  rw [map_mul,M.horizontalHom_xAxis]
  exact zero_add _

theorem y_read_y (t : ℝ) (p : M.Point ℝ) :
    (M.yAxis t*p).coord M.yIndex = t + p.coord M.yIndex := by
  change (M.horizontalHom (M.yAxis t*p)).toAdd.2 = _
  rw [map_mul,M.horizontalHom_yAxis]
  rfl

theorem y_read_x (t : ℝ) (p : M.Point ℝ) :
    (M.yAxis t*p).coord M.xIndex = p.coord M.xIndex := by
  change (M.horizontalHom (M.yAxis t*p)).toAdd.1 = _
  rw [map_mul,M.horizontalHom_yAxis]
  exact zero_add _

theorem horizontalA_mul (hf : M.SmoothReal f) (hg : M.SmoothReal g) :
    M.horizontalA (fun p => f p * g p) = fun p => M.horizontalA f p * g p + f p * M.horizontalA g p := by
  funext p
  have hf' := (hf.on_axis M.yIndex p).differentiable (by simp) 0
  have hg' := (hg.on_axis M.yIndex p).differentiable (by simp) 0
  have h := (hf'.hasDerivAt.mul hg'.hasDerivAt).deriv
  rw [M.axis_zero_real,one_mul] at h
  exact h

theorem horizontalB_mul (hf : M.SmoothReal f) (hg : M.SmoothReal g) :
    M.horizontalB (fun p => f p * g p) = fun p => M.horizontalB f p * g p + f p * M.horizontalB g p := by
  funext p
  have hf' := (hf.on_axis M.xIndex p).differentiable (by simp) 0
  have hg' := (hg.on_axis M.xIndex p).differentiable (by simp) 0
  have h := (hf'.hasDerivAt.mul hg'.hasDerivAt).deriv
  rw [M.axis_zero_real,one_mul] at h
  exact h

theorem horizontalA_sum {ι : Type*} [Fintype ι] {a : ι → M.Point ℝ → ℝ}
    (ha : ∀ i, M.SmoothReal (a i)) :
    M.horizontalA (fun p => ∑ i, a i p) = fun p => ∑ i, M.horizontalA (a i) p := by
  funext p
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    ((ha i).on_axis M.yIndex p).differentiable (by simp) 0 |>.hasDerivAt)).deriv

theorem horizontalB_sum {ι : Type*} [Fintype ι] {a : ι → M.Point ℝ → ℝ}
    (ha : ∀ i, M.SmoothReal (a i)) :
    M.horizontalB (fun p => ∑ i, a i p) = fun p => ∑ i, M.horizontalB (a i) p := by
  funext p
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    ((ha i).on_axis M.xIndex p).differentiable (by simp) 0 |>.hasDerivAt)).deriv

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Exchange the distinguished coordinates, leaving the multiplication table unchanged. -/
def reversedAxes : GradedModel d :=
  { M with
    xIndex := M.yIndex
    yIndex := M.xIndex
    xWeight := M.yWeight
    yWeight := M.xWeight
    distinct := M.distinct.symm
    horizontal := fun i hi => (M.horizontal i hi).symm }

instance reversedAxesLaws : M.reversedAxes.ProductLaws where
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

def rowCurve (y s : ℝ) := M.yAxis y * M.xAxis s * M.yAxis (-y)

def rowSpeed (i : M.Index) (y : ℝ) :=
  y^(M.weight i-1) * M.reversedAxes.conjugateSpeed i

theorem rowCurve_zero (y : ℝ) : M.rowCurve y 0 = 1 := by
  simp only [rowCurve,xAxis,yAxis,M.axis_zero_real,M.axis_neg_real,mul_one,mul_inv_cancel]

theorem rowCurve_smooth :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (M.rowCurve p.1 p.2).coord) := by
  let := M.finiteIndex
  let a (p : ℝ × ℝ) := M.yAxis p.1
  let b (p : ℝ × ℝ) := M.xAxis p.2
  let c (p : ℝ × ℝ) := M.yAxis (-p.1)
  have ha : ContDiff ℝ ∞ (fun p => (a p).coord) :=
    M.smooth_axis_path M.yIndex (s := fun p : ℝ × ℝ => p.1) contDiff_fst
  have hb : ContDiff ℝ ∞ (fun p => (b p).coord) :=
    M.smooth_axis_path M.xIndex (s := fun p : ℝ × ℝ => p.2) contDiff_snd
  have hc : ContDiff ℝ ∞ (fun p => (c p).coord) :=
    M.smooth_axis_path M.yIndex (s := fun p : ℝ × ℝ => -p.1) contDiff_fst.neg
  exact M.smooth_product_path (fun p => a p * b p) c (M.smooth_product_path a b ha hb) hc

set_option maxHeartbeats 950000 in
theorem rowCurve_velocity (y : ℝ) :
    letI := M.finiteIndex
    HasDerivAt (fun s => (M.rowCurve y s).coord) (fun i => M.rowSpeed i y) 0 := by
  let := M.finiteIndex
  have hn (u : ℝ) (hu : u ≠ 0) :
      HasDerivAt (fun s => (M.rowCurve u s).coord) (fun i => M.rowSpeed i u) 0 :=
    M.reversedAxes.conjugateCurve_velocity hu
  let F (u s : ℝ) := (M.rowCurve u s).coord
  have hs : ContDiff ℝ ∞ (Function.uncurry F) := M.rowCurve_smooth
  have h := hs.fderiv (g := fun _ => (0:ℝ)) contDiff_const (by simp : ∞+1 ≤ (∞ : ℕ∞ω))
  have hc : Continuous (fun u => deriv (F u) 0) :=
    (h.clm_apply (contDiff_const (c := (1:ℝ)))).continuous
  have he : (fun u => deriv (F u) 0) = fun u i => M.rowSpeed i u := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) hc
    · exact continuous_pi fun i => by unfold rowSpeed; fun_prop
    · exact fun u hu => (hn u hu).deriv
  have hfy : ContDiff ℝ ∞ (F y) := M.reversedAxes.conjugateCurve_smooth y
  have hy := (hfy.differentiable (by simp) 0).hasDerivAt
  rw [← congrFun he y]
  exact hy

/-- Directional derivative at h along an exponential coordinate through the identity. -/
def rowPartial (a : M.Point ℝ → ℝ) (i : M.Index) (h : M.Point ℝ) :=
  deriv (fun s => a (M.coordinateAxis i s * h)) 0

set_option maxHeartbeats 1000000 in
theorem rowPartial_sum (a : M.Point ℝ → ℝ) (ha : M.SmoothReal a) (y : ℝ) (h : M.Point ℝ) :
    letI := M.finiteIndex
    deriv (fun s => a (M.rowCurve y s * h)) 0 = ∑ i, M.rowPartial a i h * M.rowSpeed i y := by
  let := M.finiteIndex
  let F (z : M.Index → ℝ) := a ((⟨z⟩ : M.Point ℝ) * h)
  have hF : ContDiff ℝ ∞ F :=
    ha.comp (z := fun z : M.Index → ℝ => (⟨z⟩ : M.Point ℝ) * h)
      (M.smooth_product_path _ _ contDiff_id contDiff_const)
  let L := fderiv ℝ F (1 : M.Point ℝ).coord
  have hL := (hF.differentiable (by simp) (1 : M.Point ℝ).coord).hasFDerivAt
  have hs : (M.rowCurve y 0).coord = (1 : M.Point ℝ).coord := congrArg Point.coord (M.rowCurve_zero y)
  have ht := ((hF.differentiable (by simp) (M.rowCurve y 0).coord).hasFDerivAt.comp_hasDerivAt 0
    (M.rowCurve_velocity y)).deriv
  rw [hs] at ht
  refine ht.trans ?_
  have hv : (fun i => M.rowSpeed i y) =
      ∑ i : M.Index, M.rowSpeed i y • (Pi.single i 1 : M.Index → ℝ) := by
    ext j
    simp [Pi.single_apply]
  change L (fun i => M.rowSpeed i y) = _
  rw [hv,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  apply congrArg (fun u => u * M.rowSpeed i y)
  have he : (fun s : ℝ => (M.coordinateAxis i s).coord) =
      fun s => (1 : M.Point ℝ).coord + s • (Pi.single i 1 : M.Index → ℝ) := by
    ext s j
    change (if j = i then s else 0) = 0 + s * ((Pi.single i 1 : M.Index → ℝ) j)
    by_cases hj : j = i <;> simp [hj]
  exact (hL.hasLineDerivAt (Pi.single i 1)).lineDeriv.symm.trans
    (show lineDeriv ℝ F (1 : M.Point ℝ).coord (Pi.single i 1) = M.rowPartial a i h by
      apply congrArg (fun b : ℝ → ℝ => deriv b 0)
      funext s
      exact congrArg F (congrFun he s).symm)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff Classical
namespace NilpotentActions
namespace GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]

/-- Removing the Y coordinate leaves X_x U in the first row chart. -/
def firstRow (p : M.Point ℝ) := M.yAxis (-p.coord M.yIndex) * p

def splitTerm (a : M.Point ℝ → ℝ) (b : ℝ → ℝ) (p : M.Point ℝ) :=
  a (M.firstRow p) * b (p.coord M.yIndex)

theorem smooth_firstRow :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun z : M.Index → ℝ => (M.firstRow ⟨z⟩).coord) := by
  let := M.finiteIndex
  exact M.smooth_product_path (fun z : M.Index → ℝ => M.yAxis (-z M.yIndex)) (fun z => ⟨z⟩)
    (M.smooth_axis_path M.yIndex (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.yIndex).neg) contDiff_id

theorem smooth_splitTerm {a : M.Point ℝ → ℝ} {b : ℝ → ℝ} (ha : M.SmoothReal a)
    (hb : ContDiff ℝ ∞ b) : M.SmoothReal (M.splitTerm a b) := by
  let := M.finiteIndex
  have h := ha.comp (z := fun z : M.Index → ℝ => M.firstRow ⟨z⟩) M.smooth_firstRow
  exact h.mul (hb.comp (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.yIndex))

theorem firstRow_x (p : M.Point ℝ) (t : ℝ) :
    M.firstRow (M.xAxis t*p) = M.rowCurve (-p.coord M.yIndex) t * M.firstRow p := by
  rw [firstRow,M.x_read_y,firstRow,rowCurve,neg_neg]
  have h : M.yAxis (-p.coord M.yIndex) = (M.yAxis (p.coord M.yIndex))⁻¹ := M.axis_neg_real _ _
  rw [h]
  group

theorem firstRow_y [M.AxisLaws] (p : M.Point ℝ) (t : ℝ) :
    M.firstRow (M.yAxis t*p) = M.firstRow p := by
  rw [firstRow,M.y_read_y,← mul_assoc,← M.yAxis_add,neg_add_rev,neg_add_cancel_right]
  rfl

theorem splitTerm_A [M.AxisLaws] (a : M.Point ℝ → ℝ) (b : ℝ → ℝ) :
    M.horizontalA (M.splitTerm a b) = M.splitTerm a (deriv b) := by
  funext p
  simp only [horizontalA,splitTerm,M.firstRow_y,M.y_read_y,deriv_const_mul_field,
    deriv_comp_add_const,zero_add]

theorem splitTerm_B {a : M.Point ℝ → ℝ} (ha : M.SmoothReal a) (b : ℝ → ℝ) :
    letI := M.finiteIndex
    M.horizontalB (M.splitTerm a b) = fun p =>
      ∑ i, M.splitTerm (M.rowPartial a i) (fun y => M.rowSpeed i (-y)*b y) p := by
  let := M.finiteIndex
  funext p
  simp only [horizontalB,splitTerm,M.firstRow_x,M.x_read_y,deriv_mul_const_field]
  rw [M.rowPartial_sum a ha,sum_mul]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

/-- A finite sum of smooth functions of the first row times smooth functions of Y. -/
def SmoothSplit (f : M.Point ℝ → ℝ) : Prop :=
  ∃ (I : Type u) (_ : Fintype I) (a : I → M.Point ℝ → ℝ) (b : I → ℝ → ℝ),
    (∀ i, M.SmoothReal (a i)) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧
      f = fun p => ∑ i, M.splitTerm (a i) (b i) p

variable {M} {f : M.Point ℝ → ℝ}

theorem SmoothSplit.term {a : M.Point ℝ → ℝ} {b : ℝ → ℝ} (ha : M.SmoothReal a)
    (hb : ContDiff ℝ ∞ b) : M.SmoothSplit (M.splitTerm a b) := by
  refine ⟨PUnit.{u+1},inferInstance,fun _ => a,fun _ => b,fun _ => ha,fun _ => hb,?_⟩
  funext p
  simp

theorem SmoothSplit.smooth (h : M.SmoothSplit f) : M.SmoothReal f := by
  obtain ⟨I,_,a,b,ha,hb,rfl⟩ := h
  exact SmoothReal.sum fun i => M.smooth_splitTerm (ha i) (hb i)

theorem SmoothSplit.A [M.AxisLaws] (h : M.SmoothSplit f) : M.SmoothSplit (M.horizontalA f) := by
  obtain ⟨I,fi,a,b,ha,hb,rfl⟩ := h
  refine ⟨I,fi,a,fun i => deriv (b i),ha,fun i => (contDiff_infty_iff_deriv.mp (hb i)).2,?_⟩
  rw [M.horizontalA_sum (a := fun i => M.splitTerm (a i) (b i))
    (fun i => M.smooth_splitTerm (ha i) (hb i))]
  simp only [M.splitTerm_A]

theorem SmoothSplit.B (h : M.SmoothSplit f) : M.SmoothSplit (M.horizontalB f) := by
  let := M.finiteIndex
  obtain ⟨I,fi,a,b,ha,hb,rfl⟩ := h
  refine ⟨I × M.Index,inferInstance,fun p => M.rowPartial (a p.1) p.2,
    fun p y => M.rowSpeed p.2 (-y)*b p.1 y,fun p => (ha p.1).direction p.2,?_,?_⟩
  · intro p
    exact ContDiff.mul (by unfold rowSpeed; fun_prop) (hb p.1)
  · rw [M.horizontalB_sum (a := fun i => M.splitTerm (a i) (b i))
      (fun i => M.smooth_splitTerm (ha i) (hb i))]
    funext p
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [M.splitTerm_B (ha i)]

theorem SmoothSplit.B_iterate (h : M.SmoothSplit f) (n : ℕ) : M.SmoothSplit (M.horizontalB^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.B

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory
open scoped ContDiff Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev CutoffVertical := M.verticalIndices → ℝ

def cutoffU (p : M.Point ℝ) : M.CutoffVertical :=
  M.verticalRealCoordinates.symm (M.rowYX.symm p).2

def cutoffV (p : M.Point ℝ) : M.CutoffVertical :=
  M.verticalRealCoordinates.symm (M.rowXY.symm p).2

def cutoffYX (x y : ℝ) (u : M.CutoffVertical) :=
  M.rowYX ((x,y),M.verticalRealCoordinates u)

def cutoffXY (x y : ℝ) (v : M.CutoffVertical) :=
  M.rowXY ((x,y),M.verticalRealCoordinates v)

theorem cutoffYX_eq (x y : ℝ) (u : M.CutoffVertical) :
    M.cutoffYX x y u = M.yAxis y * (M.xAxis x * (M.verticalRealCoordinates u).val) :=
  mul_assoc _ _ _

theorem cutoffXY_eq (x y : ℝ) (v : M.CutoffVertical) :
    M.cutoffXY x y v = M.xAxis x * (M.yAxis y * (M.verticalRealCoordinates v).val) :=
  mul_assoc _ _ _

theorem cutoffU_YX (x y : ℝ) (u : M.CutoffVertical) :
    M.cutoffU (M.cutoffYX x y u) = u := by simp [cutoffU,cutoffYX]

theorem cutoffV_XY (x y : ℝ) (v : M.CutoffVertical) :
    M.cutoffV (M.cutoffXY x y v) = v := by simp [cutoffV,cutoffXY]

theorem cutoffYX_x (x y : ℝ) (u : M.CutoffVertical) :
    (M.cutoffYX x y u).coord M.xIndex = x :=
  congrArg (fun p => p.1.1) (M.rowYX.symm_apply_apply ((x,y),M.verticalRealCoordinates u))

theorem cutoffYX_y (x y : ℝ) (u : M.CutoffVertical) :
    (M.cutoffYX x y u).coord M.yIndex = y :=
  congrArg (fun p => p.1.2) (M.rowYX.symm_apply_apply ((x,y),M.verticalRealCoordinates u))

theorem cutoffXY_x (x y : ℝ) (v : M.CutoffVertical) :
    (M.cutoffXY x y v).coord M.xIndex = x :=
  congrArg (fun p => p.1.1) (M.rowXY.symm_apply_apply ((x,y),M.verticalRealCoordinates v))

theorem cutoffXY_y (x y : ℝ) (v : M.CutoffVertical) :
    (M.cutoffXY x y v).coord M.yIndex = y :=
  congrArg (fun p => p.1.2) (M.rowXY.symm_apply_apply ((x,y),M.verticalRealCoordinates v))

theorem cutoffYX_U (p : M.Point ℝ) :
    M.cutoffYX (p.coord M.xIndex) (p.coord M.yIndex) (M.cutoffU p) = p := by
  rw [cutoffYX,cutoffU,Equiv.apply_symm_apply]
  exact M.rowYX.apply_symm_apply p

theorem cutoffXY_V (p : M.Point ℝ) :
    M.cutoffXY (p.coord M.xIndex) (p.coord M.yIndex) (M.cutoffV p) = p := by
  rw [cutoffXY,cutoffV,Equiv.apply_symm_apply]
  exact M.rowXY.apply_symm_apply p

theorem cutoffV_switch (x y : ℝ) (u : M.CutoffVertical) :
    M.verticalRealCoordinates (M.cutoffV (M.cutoffYX x y u)) =
      M.rowSwitchFactor (x,y) * M.verticalRealCoordinates u := by
  rw [cutoffV,Equiv.apply_symm_apply,cutoffYX,M.row_switch_eq_verticalShift]
  rfl

theorem cutoffU_switch (x y : ℝ) (v : M.CutoffVertical) :
    M.verticalRealCoordinates (M.cutoffU (M.cutoffXY x y v)) =
      (M.rowSwitchFactor (x,y))⁻¹ * M.verticalRealCoordinates v := by
  have h := M.cutoffV_switch x y (M.cutoffU (M.cutoffXY x y v))
  have he := M.cutoffYX_U (M.cutoffXY x y v)
  rw [M.cutoffXY_x,M.cutoffXY_y] at he
  rw [he,M.cutoffV_XY] at h
  rw [h,inv_mul_cancel_left]

theorem firstRow_YX (x y : ℝ) (u : M.CutoffVertical) :
    M.firstRow (M.cutoffYX x y u) = M.xAxis x * (M.verticalRealCoordinates u).val := by
  rw [firstRow,M.cutoffYX_y,M.cutoffYX_eq,
    show M.yAxis (-y) = (M.yAxis y)⁻¹ from M.axis_neg_real _ _,inv_mul_cancel_left]

theorem cutoffU_firstRow (p : M.Point ℝ) : M.cutoffU (M.firstRow p) = M.cutoffU p := by
  have h (x y : ℝ) (u : M.CutoffVertical) :
      M.cutoffU (M.firstRow (M.cutoffYX x y u)) = M.cutoffU (M.cutoffYX x y u) := by
    rw [M.firstRow_YX,M.cutoffU_YX]
    have h' := M.cutoffU_YX x 0 u
    rwa [M.cutoffYX_eq,show M.yAxis (0:ℝ) = 1 from M.axis_zero_real _,one_mul] at h'
  simpa only [M.cutoffYX_U] using h (p.coord M.xIndex) (p.coord M.yIndex) (M.cutoffU p)

theorem smooth_cutoffVertical :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun u : M.CutoffVertical => (M.verticalRealCoordinates u).val.coord) := by
  let := M.finiteIndex
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
  · simp only [verticalRealCoordinates,Equiv.coe_fn_mk,dite_eq_left hi]
    exact contDiff_apply ℝ (fun _ : M.verticalIndices => ℝ) ⟨i,hi⟩
  · simp only [verticalRealCoordinates,Equiv.coe_fn_mk,dite_eq_right hi]
    exact contDiff_const

theorem smooth_cutoffSection (i j : M.Index) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun z : M.Index → ℝ => fun k : M.verticalIndices =>
      (((M.coordinateAxis i (z i)*M.coordinateAxis j (z j))⁻¹ * (⟨z⟩ : M.Point ℝ)).coord k.val)) := by
  let := M.finiteIndex
  let a (z : M.Index → ℝ) := M.coordinateAxis i (z i)
  let b (z : M.Index → ℝ) := M.coordinateAxis j (z j)
  have ha : ContDiff ℝ ∞ (fun z => (a z).coord) :=
    M.smooth_axis_path i (contDiff_apply ℝ (fun _ : M.Index => ℝ) i)
  have hb : ContDiff ℝ ∞ (fun z => (b z).coord) :=
    M.smooth_axis_path j (contDiff_apply ℝ (fun _ : M.Index => ℝ) j)
  have hk : ContDiff ℝ ∞ (fun z => ((a z*b z)⁻¹).coord) :=
    (M.smooth_product_path a b ha hb).neg
  have h := M.smooth_product_path (fun z => (a z*b z)⁻¹) (fun z => ⟨z⟩) hk contDiff_id
  apply contDiff_pi.mpr
  exact fun k => contDiff_pi.mp h k.val

theorem smooth_cutoffU :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun z : M.Index → ℝ => M.cutoffU ⟨z⟩) :=
  M.smooth_cutoffSection M.yIndex M.xIndex

theorem smooth_cutoffV :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun z : M.Index → ℝ => M.cutoffV ⟨z⟩) :=
  M.smooth_cutoffSection M.xIndex M.yIndex

set_option maxHeartbeats 800000 in
theorem smooth_cutoffBase :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : ℝ × M.CutoffVertical =>
      (M.xAxis p.1 * (M.verticalRealCoordinates p.2).val).coord) := by
  let := M.finiteIndex
  let b (p : ℝ × M.CutoffVertical) := (M.verticalRealCoordinates p.2).val
  have hb : ContDiff ℝ ∞ (fun p => (b p).coord) := M.smooth_cutoffVertical.comp contDiff_snd
  let a (p : ℝ × M.CutoffVertical) := M.xAxis p.1
  have ha : ContDiff ℝ ∞ (fun p => (a p).coord) :=
    M.smooth_axis_path M.xIndex (s := fun p : ℝ × M.CutoffVertical => p.1) contDiff_fst
  have h := M.smooth_product_path a b ha hb
  exact h

set_option maxHeartbeats 800000 in
theorem smooth_cutoffYX :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × M.CutoffVertical => (M.cutoffYX p.2.1 p.1 p.2.2).coord) := by
  let := M.finiteIndex
  let b (p : ℝ × ℝ × M.CutoffVertical) := M.xAxis p.2.1 * (M.verticalRealCoordinates p.2.2).val
  have hb : ContDiff ℝ ∞ (fun p => (b p).coord) := M.smooth_cutoffBase.comp contDiff_snd
  simp only [M.cutoffYX_eq]
  let a (p : ℝ × ℝ × M.CutoffVertical) := M.yAxis p.1
  have ha : ContDiff ℝ ∞ (fun p => (a p).coord) :=
    M.smooth_axis_path M.yIndex (s := fun p : ℝ × ℝ × M.CutoffVertical => p.1) contDiff_fst
  have h := M.smooth_product_path a b ha hb
  exact h

def incidenceBump :
    letI := M.finiteIndex
    ContDiffBump (0 : M.CutoffVertical) := by
  letI := M.finiteIndex
  exact ⟨1,2,by norm_num,by norm_num⟩

def incidenceDensity : M.CutoffVertical → ℝ :=
  letI := M.finiteIndex
  M.incidenceBump.normed volume

omit [M.ProductLaws] in
theorem incidenceDensity_properties :
    letI := M.finiteIndex
    ContDiff ℝ ∞ M.incidenceDensity ∧ HasCompactSupport M.incidenceDensity ∧
    (∫ u, M.incidenceDensity u) = 1 ∧ (∀ u, 0 ≤ M.incidenceDensity u) ∧
    Function.support M.incidenceDensity = Metric.ball 0 2 := by
  let := M.finiteIndex
  exact ⟨M.incidenceBump.contDiff_normed,M.incidenceBump.hasCompactSupport_normed,
    M.incidenceBump.integral_normed,M.incidenceBump.nonneg_normed,M.incidenceBump.support_normed_eq⟩

def incidenceSeed (a b : ℝ → ℝ) (p : M.Point ℝ) :=
  (a (p.coord M.xIndex) * M.incidenceDensity (M.cutoffU p)) * b (p.coord M.yIndex)

theorem incidenceSeed_split {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    M.SmoothSplit (M.incidenceSeed a b) := by
  let := M.finiteIndex
  let c (p : M.Point ℝ) := a (p.coord M.xIndex) * M.incidenceDensity (M.cutoffU p)
  have hc : M.SmoothReal c := by
    have h₁ := ha.comp (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.xIndex)
    have h₂ := M.incidenceDensity_properties.1.comp M.smooth_cutoffU
    exact h₁.mul h₂
  have he : M.incidenceSeed a b = M.splitTerm c b := by
    funext p
    have h₁ : (M.firstRow p).coord M.xIndex = p.coord M.xIndex := M.y_read_x _ _
    simp only [incidenceSeed,splitTerm,c,h₁,M.cutoffU_firstRow]
  rw [he]
  exact SmoothSplit.term hc hb

end GradedModel

end NilpotentActions
end

noncomputable section
open Filter Set
open scoped Classical ContDiff Topology
namespace NilpotentActions

def signCell (t i : ℕ) : Set ℝ := Ico (horizontalKnot t i) (horizontalKnot t (i+1))

def signCellIndex (t : ℕ) (x : ℝ) := ⌊x*t⌋₊

theorem signCell_subset {t i : ℕ} (hi : i < t) :
    signCell t i ⊆ Ico (0:ℝ) 1 := by
  intro x hx
  have ht : 0 < (t:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  exact ⟨(show 0 ≤ horizontalKnot t i by unfold horizontalKnot; positivity).trans hx.1,
    hx.2.trans_le ((div_le_one ht).mpr (by exact_mod_cast hi))⟩

theorem signCellIndex_eq {t i : ℕ} (ht : 0 < t) {x : ℝ} (hx : x ∈ signCell t i) :
    signCellIndex t x = i := by
  have ht' : 0 < (t:ℝ) := by positivity
  have hl := (div_le_iff₀ ht').mp hx.1
  have hr := (lt_div_iff₀ ht').mp hx.2
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hl)).mpr ⟨hl,by simpa using hr⟩

theorem signCellIndex_mem {t : ℕ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    signCellIndex t x < t ∧ x ∈ signCell t (signCellIndex t x) := by
  have ht' : 0 < (t:ℝ) := by positivity
  have hx' : 0 ≤ x*t := mul_nonneg hx.1 ht'.le
  refine ⟨(Nat.floor_lt hx').mpr (mul_lt_of_lt_one_left ht' hx.2),
    (div_le_iff₀ ht').mpr (Nat.floor_le hx'),(lt_div_iff₀ ht').mpr ?_⟩
  simpa [signCellIndex] using Nat.lt_floor_add_one (x*t)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def VerticalSupport (f : M.Point ℝ → ℝ) : Prop :=
  letI := M.finiteIndex
  ∀ p, 2 < ‖M.cutoffU p‖ → f p = 0

theorem verticalSupport_seed (a b : ℝ → ℝ) : M.VerticalSupport (M.incidenceSeed a b) := by
  let := M.finiteIndex
  intro p hp
  have h : M.incidenceDensity (M.cutoffU p) = 0 := by
    by_contra hn
    have hmem : M.cutoffU p ∈ Function.support M.incidenceDensity := hn
    rw [M.incidenceDensity_properties.2.2.2.2,Metric.mem_ball,dist_zero_right] at hmem
    exact hp.not_gt hmem
  simp only [incidenceSeed,h,mul_zero,zero_mul]

variable {M} {f : M.Point ℝ → ℝ}

theorem VerticalSupport.direction (hf : M.VerticalSupport f) (i : M.Index) :
    M.VerticalSupport (fun p => deriv (fun t : ℝ => f (M.coordinateAxis i t * p)) 0) := by
  let := M.finiteIndex
  intro p hp
  have h := M.smooth_product_path (M.coordinateAxis i) (fun _ => p)
    (M.smooth_axis_path i contDiff_id) contDiff_const
  have hc : Continuous (fun t : ℝ => M.cutoffU (M.coordinateAxis i t * p)) :=
    (M.smooth_cutoffU.comp h).continuous
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 2 < ‖M.cutoffU (M.coordinateAxis i t * p)‖ :=
    hc.norm.continuousAt.eventually (Ioi_mem_nhds (by simpa only [M.axis_zero_real,one_mul] using hp))
  exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (hn.mono fun _ ht => hf _ ht)).deriv

theorem VerticalSupport.B_iterate (hf : M.VerticalSupport f) (n : ℕ) :
    M.VerticalSupport (M.horizontalB^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.direction M.xIndex

variable (M)

def cutoffSeed (t i j : ℕ) : M.Point ℝ → ℝ :=
  M.incidenceSeed (signPiece d t i d) (signPiece 1 t j 1)

def cutoffPiece (t i j : ℕ) : M.Point ℝ → ℝ :=
  M.horizontalA (M.horizontalB^[d] (M.cutoffSeed t i j))

theorem cutoffSeed_split (t i j : ℕ) : M.SmoothSplit (M.cutoffSeed t i j) :=
  M.incidenceSeed_split (signPiece_smooth _ _ _ _) (signPiece_smooth _ _ _ _)

theorem cutoffPiece_split [M.AxisLaws] (t i j : ℕ) : M.SmoothSplit (M.cutoffPiece t i j) :=
  ((M.cutoffSeed_split t i j).B_iterate d).A

theorem cutoffPiece_support (t i j : ℕ) : M.VerticalSupport (M.cutoffPiece t i j) :=
  ((M.verticalSupport_seed (signPiece d t i d) (signPiece 1 t j 1)).B_iterate d).direction M.yIndex

/-- Both signs are sampled from the cell to the right of a horizontal knot. -/
def incidenceCutoff (x y : ℝ) (u : M.CutoffVertical) : ℝ :=
  if x ∈ Ico (0:ℝ) 1 ∧ y ∈ Ico (0:ℝ) 1 then
    M.cutoffPiece (2^d) (signCellIndex (2^d) x) (signCellIndex (2^d) y) (M.cutoffYX x y u)
  else 0

theorem incidenceCutoff_cell {i j : ℕ} (hi : i < 2^d) (hj : j < 2^d) {x y : ℝ}
    (hx : x ∈ signCell (2^d) i) (hy : y ∈ signCell (2^d) j) (u : M.CutoffVertical) :
    M.incidenceCutoff x y u = M.cutoffPiece (2^d) i j (M.cutoffYX x y u) := by
  rw [incidenceCutoff,ite_eq_left ⟨signCell_subset hi hx,signCell_subset hj hy⟩,
    signCellIndex_eq (by positivity) hx,signCellIndex_eq (by positivity) hy]

theorem incidenceCutoff_support {x y : ℝ} {u : M.CutoffVertical}
    (hw : M.incidenceCutoff x y u ≠ 0) :
    letI := M.finiteIndex
    x ∈ Ico (0:ℝ) 1 ∧ y ∈ Ico (0:ℝ) 1 ∧ ‖u‖ ≤ 2 := by
  let := M.finiteIndex
  unfold incidenceCutoff at hw
  split at hw
  next h =>
    refine ⟨h.1,h.2,le_of_not_gt fun hu => hw (M.cutoffPiece_support _ _ _ _ ?_)⟩
    rwa [M.cutoffU_YX]
  next => contradiction

end GradedModel

end NilpotentActions
end

noncomputable section
open Set
open scoped ContDiff Classical NNReal
namespace NilpotentActions

section Factors

variable {E : Type*} [NormedAddCommGroup E]

/-- The same bound works on every half-open cell, with no restriction on the other coordinates. -/
def CutoffFactor (t : ℕ) (x : E → ℝ) (f : E → ℝ) : Prop :=
  (∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) ∧
    ∃ L : ℝ≥0, ∀ k : ℕ, LipschitzOnWith L f (x ⁻¹' signCell t k)

def cellMask (t i : ℕ) (x : E → ℝ) (f : E → ℝ) (z : E) : ℝ :=
  if x z ∈ signCell t i then f z else 0

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E]

def cellBump : ContDiffBump (0 : E) := ⟨2,3,by norm_num,by norm_num⟩

omit [FiniteDimensional ℝ E] in
theorem cellBump_one {z : E} (hz : ‖z‖ ≤ 2) : (cellBump (E := E)) z = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rwa [Metric.mem_closedBall,dist_zero_right]

theorem cellMask_factor {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E → ℝ) {t : ℕ}
    (ht : 0 < t) (i : ℕ) : CutoffFactor t x (cellMask t i x ((cellBump (E := E) : E → ℝ) * f)) := by
  let F : E → ℝ := (cellBump (E := E) : E → ℝ) * f
  have hc : HasCompactSupport F := (cellBump (E := E)).hasCompactSupport.mul_right
  have hs : ContDiff ℝ ∞ F := (cellBump (E := E)).contDiff.mul hf
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  refine ⟨⟨max 0 C,fun z => ?_⟩,L,fun k => ?_⟩
  · unfold cellMask
    split
    · exact (hC z).trans (le_max_right _ _)
    · rw [norm_zero]
      exact le_max_left _ _
  · intro u hu v hv
    change x u ∈ signCell t k at hu
    change x v ∈ signCell t k at hv
    by_cases hk : k = i
    · subst k
      rw [cellMask,cellMask,ite_eq_left hu,ite_eq_left hv]
      exact hL u v
    · have hu' : x u ∉ signCell t i :=
        fun h => hk ((signCellIndex_eq ht hu).symm.trans (signCellIndex_eq ht h))
      have hv' : x v ∉ signCell t i :=
        fun h => hk ((signCellIndex_eq ht hv).symm.trans (signCellIndex_eq ht h))
      simp [cellMask,hu',hv']

end Factors

theorem signCell_norm_le {t i : ℕ} (hi : i < t) {x : ℝ} (hx : x ∈ signCell t i) :
    ‖x‖ ≤ 2 := by
  obtain ⟨hx₀,hx₁⟩ := signCell_subset hi hx
  rw [Real.norm_of_nonneg hx₀]
  exact hx₁.le.trans (by norm_num)

theorem sum_signCell_mask {t : ℕ} (ht : 0 < t) {x y W : ℝ}
    (hw : W ≠ 0 → x ∈ Ico (0:ℝ) 1 ∧ y ∈ Ico (0:ℝ) 1) :
    W = ∑ k : Fin t × Fin t, if x ∈ signCell t k.1 ∧ y ∈ signCell t k.2 then W else 0 := by
  by_cases hW : W = 0
  · simp [hW]
  obtain ⟨hx,hy⟩ := hw hW
  obtain ⟨hi,hxi⟩ := signCellIndex_mem ht hx
  obtain ⟨hj,hyj⟩ := signCellIndex_mem ht hy
  let k : Fin t × Fin t := (⟨_,hi⟩,⟨_,hj⟩)
  rw [Finset.sum_eq_single k]
  · exact (ite_eq_left ⟨hxi,hyj⟩).symm
  · intro l _ hl
    apply ite_eq_right
    rintro ⟨hx',hy'⟩
    exact hl (Prod.ext (Fin.ext (signCellIndex_eq ht hx').symm)
      (Fin.ext (signCellIndex_eq ht hy').symm))
  · simp

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem cutoff_radius :
    letI := M.finiteIndex
    ∃ B : ℕ, 0 < B ∧ ∀ x y u, M.incidenceCutoff x y u ≠ 0 →
      ‖u‖ < B ∧ ‖M.cutoffV (M.cutoffYX x y u)‖ < B := by
  let := M.finiteIndex
  let F (p : ℝ × ℝ × M.CutoffVertical) := M.cutoffV (M.cutoffYX p.2.1 p.1 p.2.2)
  have hc : Continuous F := (M.smooth_cutoffV.comp M.smooth_cutoffYX).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × M.CutoffVertical) 2
    ).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB⟩ := exists_nat_gt (max 2 C)
  have h2 := (le_max_left _ _).trans_lt hB
  have h0 : (0:ℝ) < B := (by norm_num : (0:ℝ) < 2).trans h2
  refine ⟨B,by exact_mod_cast h0,?_⟩
  intro x y u hw
  obtain ⟨hx,hy,hu⟩ := M.incidenceCutoff_support hw
  refine ⟨hu.trans_lt h2,(hC (y,x,u) ?_).trans_lt ((le_max_right _ _).trans_lt hB)⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,
    Real.norm_of_nonneg hy.1,Real.norm_of_nonneg hx.1]
  exact max_le (hy.2.le.trans (by norm_num)) (max_le (hx.2.le.trans (by norm_num)) hu)

end GradedModel

end NilpotentActions
end

noncomputable section
open Set
open scoped ContDiff Classical NNReal
namespace NilpotentActions

theorem CutoffFactor.fst {t : ℕ} {f : ℝ → ℝ} (hf : CutoffFactor t id f)
    (E : Type*) [NormedAddCommGroup E] :
    CutoffFactor t Prod.fst (fun z : ℝ × E => f z.1) := by
  obtain ⟨⟨C,hC⟩,L,hL⟩ := hf
  refine ⟨⟨C,fun z => hC z.1⟩,L,?_⟩
  intro k x hx y hy
  have h := hL k (show x.1 ∈ id ⁻¹' signCell t k from hx)
    (show y.1 ∈ id ⁻¹' signCell t k from hy)
  rw [Prod.edist_eq]
  exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

namespace GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

theorem cutoffPiece_expansion {i j : ℕ} (hi : i < 2^d) (hj : j < 2^d) :
    letI := M.finiteIndex
    ∃ (I : Type u) (_ : Fintype I)
      (a : I → ℝ × M.CutoffVertical → ℝ) (b : I → ℝ → ℝ),
      (∀ h, CutoffFactor (2^d) Prod.fst (a h)) ∧
      (∀ h, CutoffFactor (2^d) id (b h)) ∧
      ∀ x y u, (if x ∈ signCell (2^d) i ∧ y ∈ signCell (2^d) j then
        M.incidenceCutoff x y u else 0) = ∑ h, a h (x,u) * b h y := by
  let := M.finiteIndex
  obtain ⟨I,hI,a,b,ha,hb,he⟩ := M.cutoffPiece_split (2^d) i j
  let z (p : ℝ × M.CutoffVertical) := M.xAxis p.1 * (M.verticalRealCoordinates p.2).val
  let A (h : I) (p : ℝ × M.CutoffVertical) := a h (z p)
  have hA (h : I) : ContDiff ℝ ∞ (A h) := (ha h).comp (z := z) M.smooth_cutoffBase
  refine ⟨I,hI,fun h => cellMask (2^d) i Prod.fst ((cellBump (E := ℝ × M.CutoffVertical) : _ → ℝ) * A h),
    fun h => cellMask (2^d) j id ((cellBump (E := ℝ) : ℝ → ℝ) * b h),
    fun h => cellMask_factor (hA h) Prod.fst (by positivity) i,
    fun h => cellMask_factor (hb h) id (by positivity) j,?_⟩
  intro x y u
  by_cases hx : x ∈ signCell (2^d) i
  · by_cases hy : y ∈ signCell (2^d) j
    · rw [ite_eq_left ⟨hx,hy⟩]
      have hw : M.incidenceCutoff x y u = ∑ h, A h (x,u) * b h y := by
        rw [M.incidenceCutoff_cell hi hj hx hy,he]
        simp only [splitTerm,M.firstRow_YX,M.cutoffYX_y,A,z]
      simp only [cellMask,hx,hy,id_eq,ite_true,Pi.mul_apply,
        cellBump_one (signCell_norm_le hj hy),one_mul,mul_assoc,← Finset.mul_sum,← hw]
      by_cases hW : M.incidenceCutoff x y u = 0
      · simp [hW]
      · have hu := (M.incidenceCutoff_support hW).2.2
        have hp : ‖(x,u)‖ ≤ 2 := by
          rw [Prod.norm_def]
          exact max_le (signCell_norm_le hi hx) hu
        rw [cellBump_one hp,one_mul]
    · simp [hy,cellMask]
  · simp [hx,cellMask]

/-- The second factors may be chosen independent of V, even off the incidence relation. -/
theorem cutoff_expansion_scalar :
    letI := M.finiteIndex
    ∃ (I : Type u) (_ : Fintype I)
      (a : I → ℝ × M.CutoffVertical → ℝ) (b : I → ℝ → ℝ),
      (∀ h, CutoffFactor (2^d) Prod.fst (a h)) ∧
      (∀ h, CutoffFactor (2^d) id (b h)) ∧
      ∀ x y u, M.incidenceCutoff x y u = ∑ h, a h (x,u) * b h y := by
  let := M.finiteIndex
  let T := Fin (2^d) × Fin (2^d)
  have hp (k : T) := M.cutoffPiece_expansion k.1.isLt k.2.isLt
  choose I fi a b ha hb he using hp
  let : ∀ k : T, Fintype (I k) := fi
  refine ⟨Σ k, I k,inferInstance,fun h => a h.1 h.2,fun h => b h.1 h.2,
    fun h => ha h.1 h.2,fun h => hb h.1 h.2,?_⟩
  intro x y u
  rw [Fintype.sum_sigma]
  refine (sum_signCell_mask (t := 2^d) (by positivity) (x := x) (y := y) ?_).trans ?_
  · intro hw
    obtain ⟨hx,hy,_⟩ := M.incidenceCutoff_support hw
    exact ⟨hx,hy⟩
  · exact Finset.sum_congr rfl fun k _ => he k x y u

theorem cutoff_expansion :
    letI := M.finiteIndex
    ∃ (I : Type u) (_ : Fintype I)
      (a b : I → ℝ × M.CutoffVertical → ℝ),
      (∀ h, CutoffFactor (2^d) Prod.fst (a h)) ∧
      (∀ h, CutoffFactor (2^d) Prod.fst (b h)) ∧
      ∀ x y u v, M.incidenceCutoff x y u = ∑ h, a h (x,u) * b h (y,v) := by
  let := M.finiteIndex
  obtain ⟨I,hI,a,b,ha,hb,he⟩ := M.cutoff_expansion_scalar
  exact ⟨I,hI,a,fun h p => b h p.1,ha,fun h => (hb h).fst M.CutoffVertical,
    fun x y u _ => he x y u⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace NilpotentActions

theorem signCell_integral_zero {t : ℕ} (ht : 0 < t) (f : ℝ → ℝ) (H H' : ℕ → ℝ → ℝ)
    (hd : ∀ i x, HasDerivAt (H i) (H' i x) x) (hc : ∀ i, Continuous (H' i))
    (hf : ∀ i, i < t → EqOn f (H' i) (signCell t i))
    (hleft : H 0 0 = 0) (hright : H (t-1) 1 = 0)
    (hglue : ∀ i, i+1 < t → H i (horizontalKnot t (i+1)) = H (i+1) (horizontalKnot t (i+1))) :
    IntervalIntegrable f volume 0 1 ∧ (∫ x in (0:ℝ)..1, f x) = 0 := by
  let k := horizontalKnot t
  have h0 : k 0 = 0 := by simp [k,horizontalKnot]
  have h1 : k (t-1+1) = 1 := by
    rw [Nat.sub_add_cancel ht]
    exact div_self (by positivity : (t:ℝ) ≠ 0)
  have step (i : ℕ) (hi : i < t) :
      IntervalIntegrable f volume (k i) (k (i+1)) ∧
      (∫ x in k i..k (i+1), f x) = H i (k (i+1)) - H i (k i) := by
    have hk : k i ≤ k (i+1) := (horizontalKnot_lt ht i).le
    have h := (hc i).intervalIntegrable (μ := volume) (k i) (k (i+1))
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hk] at h ⊢
      exact h.congr_fun (hf i hi).symm measurableSet_Ico
    · exact (intervalIntegral.integral_congr_Ioo_of_le hk
        ((hf i hi).mono Ioo_subset_Ico_self)).trans
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd i x) h)
  have acc (i : ℕ) (hi : i < t) :
      IntervalIntegrable f volume 0 (k i) ∧ (∫ x in (0:ℝ)..k i, f x) = H i (k i) := by
    induction i with
    | zero => simp [h0,hleft]
    | succ i ih =>
      have hlt := (Nat.lt_succ_self i).trans hi
      obtain ⟨hA,hB⟩ := ih hlt
      obtain ⟨hC,hD⟩ := step i hlt
      refine ⟨hA.trans hC,?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hA hC,hB,hD,add_comm,sub_add_cancel]
      exact hglue i hi
  have hlast : t-1 < t := by omega
  obtain ⟨hA,hB⟩ := acc (t-1) hlast
  obtain ⟨hC,hD⟩ := step (t-1) hlast
  rw [h1] at hC hD
  exact ⟨hA.trans hC,by
    rw [← intervalIntegral.integral_add_adjacent_intervals hA hC,hB,hD,add_comm,sub_add_cancel,hright]⟩

end NilpotentActions
end

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace NilpotentActions

theorem signPiece_jet_closed {d t i k : ℕ} (ht : 0 < t) (hd : 2^d ∣ t) (hi : i < t)
    (hk : k < d) {x : ℝ} (hx : x ∈ Icc (horizontalKnot t i) (horizontalKnot t (i+1))) :
    iteratedDeriv k (signPiece d t i d) x = signJet d (d-k) x := by
  rw [signPiece_iteratedDeriv _ _ _ hk.le]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d-k ≠ 0 by omega)
  rw [hm]
  exact signPiece_eq_closed ht hi hd m hx

theorem signPiece_jet_left {d t k : ℕ} (ht : 0 < t) (hd : 2^d ∣ t) (hk : k < d) :
    iteratedDeriv k (signPiece d t 0 d) 0 = 0 := by
  have h0 : horizontalKnot t 0 = 0 := by simp [horizontalKnot]
  have h1 := horizontalKnot_lt ht 0
  rw [h0] at h1
  rw [signPiece_jet_closed ht hd ht hk ⟨h0.le,h1.le⟩]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d-k ≠ 0 by omega)
  rw [hm]
  exact signJet_endpoint (by omega) (by simp)

theorem signPiece_jet_right {d t k : ℕ} (ht : 0 < t) (hd : 2^d ∣ t) (hk : k < d) :
    iteratedDeriv k (signPiece d t (t-1) d) 1 = 0 := by
  have h1 : horizontalKnot t (t-1+1) = 1 := by
    rw [Nat.sub_add_cancel ht]
    exact div_self (by positivity : (t:ℝ) ≠ 0)
  have h0 := horizontalKnot_lt ht (t-1)
  rw [h1] at h0
  rw [signPiece_jet_closed ht hd (show t-1 < t by omega) hk ⟨h0.le,h1.ge⟩]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show d-k ≠ 0 by omega)
  rw [hm]
  exact signJet_endpoint (by omega) (by simp)

theorem signPiece_jet_match {d t k i : ℕ} (ht : 0 < t) (hd : 2^d ∣ t) (hk : k < d)
    (hi : i+1 < t) :
    iteratedDeriv k (signPiece d t i d) (horizontalKnot t (i+1)) =
      iteratedDeriv k (signPiece d t (i+1) d) (horizontalKnot t (i+1)) := by
  rw [signPiece_jet_closed ht hd (show i < t by omega) hk ⟨(horizontalKnot_lt ht i).le,le_rfl⟩,
    signPiece_jet_closed ht hd hi hk ⟨le_rfl,(horizontalKnot_lt ht (i+1)).le⟩]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem horizontalB_mul_y (f : M.Point ℝ → ℝ) (b : ℝ → ℝ) (n : ℕ) :
    M.horizontalB^[n] (fun p => f p * b (p.coord M.yIndex)) =
      fun p => M.horizontalB^[n] f p * b (p.coord M.yIndex) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext p
    simp only [horizontalB,M.x_read_y,deriv_mul_const_field]

theorem cutoffSeed_y_trace (i j : ℕ) (x y : ℝ) (u : M.CutoffVertical) :
    M.horizontalB^[d] (M.cutoffSeed (2^d) i j) (M.cutoffYX x y u) =
      M.horizontalB^[d] (fun p => signPiece d (2^d) i d (p.coord M.xIndex) *
        M.incidenceDensity (M.cutoffU p)) (M.cutoffYX x y u) * signPiece 1 (2^d) j 1 y := by
  rw [cutoffSeed]
  unfold incidenceSeed
  simp only [M.horizontalB_mul_y (fun p => signPiece d (2^d) i d (p.coord M.xIndex) *
    M.incidenceDensity (M.cutoffU p)) (signPiece 1 (2^d) j 1) d,M.cutoffYX_y]

variable [M.AxisLaws]

theorem cutoff_zero_y (x : ℝ) (u : M.CutoffVertical) :
    IntervalIntegrable (fun y => M.incidenceCutoff x y u) volume 0 1 ∧
      (∫ y in (0:ℝ)..1, M.incidenceCutoff x y u) = 0 := by
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · let i := signCellIndex (2^d) x
    have ht : 0 < 2^d := by positivity
    have hd : 2^1 ∣ (2:ℕ)^d :=
      pow_dvd_pow _ ((show 1 ≤ M.weight M.xIndex from M.positive M.xIndex).trans (M.bound M.xIndex))
    obtain ⟨hi,hxi⟩ := signCellIndex_mem ht hx
    let P (j : ℕ) := M.horizontalB^[d] (M.cutoffSeed (2^d) i j)
    have hP (j : ℕ) : M.SmoothReal (P j) := (M.cutoffSeed_split _ _ _).smooth.B_iterate d
    let H (j : ℕ) (y : ℝ) := P j (M.cutoffYX x y u)
    let H' (j : ℕ) (y : ℝ) := M.cutoffPiece (2^d) i j (M.cutoffYX x y u)
    refine signCell_integral_zero ht _ H H' ?_ ?_ ?_ ?_ ?_ ?_
    · intro j y
      simp only [H,H',M.cutoffYX_eq]
      exact (hP j).hasDeriv_A (M.xAxis x * (M.verticalRealCoordinates u).val) y
    · intro j
      simp only [H',M.cutoffYX_eq]
      exact ((hP j).A.on_axis M.yIndex (M.xAxis x * (M.verticalRealCoordinates u).val)).continuous
    · intro j hj y hy
      exact M.incidenceCutoff_cell hi hj hxi hy u
    · have h : signPiece 1 (2^d) 0 1 0 = 0 := by
        simpa using signPiece_jet_left ht hd (by decide : 0 < 1)
      simp only [H,P,M.cutoffSeed_y_trace,h,mul_zero]
    · have h : signPiece 1 (2^d) (2^d-1) 1 1 = 0 := by
        simpa using signPiece_jet_right ht hd (by decide : 0 < 1)
      simp only [H,P,M.cutoffSeed_y_trace,h,mul_zero]
    · intro j hj
      have h := signPiece_jet_match ht hd (by decide : 0 < 1) hj
      simp only [iteratedDeriv_zero] at h
      simp only [H,P,M.cutoffSeed_y_trace,h]
  · simp [incidenceCutoff,hx,intervalIntegrable_const]

end GradedModel

end NilpotentActions
end

noncomputable section
open scoped ContDiff
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

abbrev TraceInput := {a : ℝ → ℝ // ContDiff ℝ ∞ a}

def traceJet (k : ℕ) (a : TraceInput) (p : M.Point ℝ) : ℝ :=
  iteratedDeriv k a.val (p.coord M.xIndex)

theorem smooth_traceJet (k : ℕ) (a : TraceInput) : M.SmoothReal (M.traceJet k a) := by
  let := M.finiteIndex
  have h : ContDiff ℝ ∞ (iteratedDeriv k a.val) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv k a.property
  exact h.comp (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.xIndex)

/-- A linear differential expression in the X factor, with smooth coefficients. -/
inductive XTrace (n : ℕ) : (TraceInput → M.Point ℝ → ℝ) → Prop
  | term {k : ℕ} (hk : k ≤ n) {f : M.Point ℝ → ℝ} (hf : M.SmoothReal f) :
      XTrace n (fun a p => M.traceJet k a p * f p)
  | add {T U : TraceInput → M.Point ℝ → ℝ} (hT : XTrace n T) (hU : XTrace n U) :
      XTrace n (fun a p => T a p + U a p)

variable {M} {n : ℕ} {T : TraceInput → M.Point ℝ → ℝ}

theorem XTrace.smooth (hT : M.XTrace n T) (a : TraceInput) : M.SmoothReal (T a) := by
  induction hT with
  | @term k _ f hf => exact (M.smooth_traceJet k a).mul hf
  | add _ _ ih jh => exact ih.add jh

theorem XTrace.eq_zero (hT : M.XTrace n T) {a : TraceInput} {p : M.Point ℝ}
    (ha : ∀ k ≤ n, iteratedDeriv k a.val (p.coord M.xIndex) = 0) : T a p = 0 := by
  induction hT with
  | @term k hk _ _ => simp only [traceJet,ha k hk,zero_mul]
  | add _ _ ih jh => simp only [ih,jh,add_zero]

theorem XTrace.congr (hT : M.XTrace n T) {a b : TraceInput} {p : M.Point ℝ}
    (hab : ∀ k ≤ n, iteratedDeriv k a.val (p.coord M.xIndex) =
      iteratedDeriv k b.val (p.coord M.xIndex)) : T a p = T b p := by
  induction hT with
  | @term k hk _ _ => simp only [traceJet,hab k hk]
  | add _ _ ih jh => simp only [ih,jh]

variable (M) [M.ProductLaws]

theorem horizontalA_traceJet (k : ℕ) (a : TraceInput) (p : M.Point ℝ) :
    M.horizontalA (M.traceJet k a) p = 0 := by
  simp only [horizontalA,traceJet,M.y_read_x]
  exact (hasDerivAt_const _ _).deriv

theorem horizontalB_traceJet (k : ℕ) (a : TraceInput) :
    M.horizontalB (M.traceJet k a) = M.traceJet (k+1) a := by
  funext p
  simp only [horizontalB,traceJet,M.x_read_x,iteratedDeriv_succ]
  simpa using deriv_comp_add_const (iteratedDeriv k a.val) (p.coord M.xIndex) 0

variable {f g : M.Point ℝ → ℝ}

theorem horizontalA_add (hf : M.SmoothReal f) (hg : M.SmoothReal g) :
    M.horizontalA (fun p => f p + g p) = fun p => M.horizontalA f p + M.horizontalA g p := by
  funext p
  exact (((hf.on_axis M.yIndex p).differentiable (by simp) 0).hasDerivAt.add
    ((hg.on_axis M.yIndex p).differentiable (by simp) 0).hasDerivAt).deriv

theorem horizontalB_add (hf : M.SmoothReal f) (hg : M.SmoothReal g) :
    M.horizontalB (fun p => f p + g p) = fun p => M.horizontalB f p + M.horizontalB g p := by
  funext p
  exact (((hf.on_axis M.xIndex p).differentiable (by simp) 0).hasDerivAt.add
    ((hg.on_axis M.xIndex p).differentiable (by simp) 0).hasDerivAt).deriv

variable {M}

theorem XTrace.A (hT : M.XTrace n T) : M.XTrace n (fun a => M.horizontalA (T a)) := by
  induction hT with
  | @term k hk f hf =>
    have he (a : TraceInput) :
        M.horizontalA (fun p => M.traceJet k a p * f p) =
          fun p => M.traceJet k a p * M.horizontalA f p := by
      rw [M.horizontalA_mul (M.smooth_traceJet k a) hf]
      simp only [M.horizontalA_traceJet,zero_mul,zero_add]
    simp only [he]
    exact .term hk hf.A
  | add hU hV ih jh =>
    have he (a : TraceInput) := M.horizontalA_add (hU.smooth a) (hV.smooth a)
    simp only [he]
    exact ih.add jh

theorem XTrace.B (hT : M.XTrace n T) : M.XTrace (n+1) (fun a => M.horizontalB (T a)) := by
  induction hT with
  | @term k hk f hf =>
    have he (a : TraceInput) := M.horizontalB_mul (M.smooth_traceJet k a) hf
    simp only [he,M.horizontalB_traceJet]
    exact XTrace.add (.term (Nat.succ_le_succ hk) hf) (.term (Nat.le.step hk) hf.B)
  | add hU hV ih jh =>
    have he (a : TraceInput) := M.horizontalB_add (hU.smooth a) (hV.smooth a)
    simp only [he]
    exact ih.add jh

theorem XTrace.B_iterate (hT : M.XTrace n T) (m : ℕ) :
    M.XTrace (n+m) (fun a => M.horizontalB^[m] (T a)) := by
  induction m with
  | zero => exact hT
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.B

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped ContDiff Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def xPrimitiveTerm (k : ℕ) (f : M.Point ℝ → ℝ) :=
  M.horizontalB^[k] (M.horizontalA (M.horizontalB^[d-(k+1)] f))

def xPrimitive (f : M.Point ℝ → ℝ) (p : M.Point ℝ) : ℝ :=
  ∑ k ∈ range d, (-1:ℝ)^k * (d.choose (k+1) : ℝ) * M.xPrimitiveTerm k f p

theorem xPrimitive_hasDeriv [M.AxisLaws] {f : M.Point ℝ → ℝ} (hf : M.SmoothReal f)
    (p : M.Point ℝ) (x : ℝ) :
    HasDerivAt (fun t => M.xPrimitive f (M.xAxis t*p))
      (M.horizontalA (M.horizontalB^[d] f) (M.xAxis x*p)) x := by
  rw [M.horizontal_commutator f hf]
  unfold xPrimitive xPrimitiveTerm
  exact HasDerivAt.fun_sum (u := range d) fun k _ =>
    ((((hf.B_iterate (d-(k+1))).A.B_iterate k).hasDeriv_B p x).const_mul
      ((-1:ℝ)^k * (d.choose (k+1) : ℝ)))

theorem xTrace_seed {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    M.XTrace 0 (fun a => M.incidenceSeed a.val b) := by
  let := M.finiteIndex
  let F (p : M.Point ℝ) := M.incidenceDensity (M.cutoffU p) * b (p.coord M.yIndex)
  have hF : M.SmoothReal F := by
    have h₁ := M.incidenceDensity_properties.1.comp M.smooth_cutoffU
    have h₂ := hb.comp (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.yIndex)
    exact h₁.mul h₂
  have he : (fun a : TraceInput => M.incidenceSeed a.val b) =
      (fun a p => M.traceJet 0 a p * F p) := by
    funext a p
    simp only [incidenceSeed,F,traceJet,iteratedDeriv_zero,mul_assoc]
  rw [he]
  exact .term le_rfl hF

theorem xTrace_primitiveTerm {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {k : ℕ} (hk : k < d) :
    M.XTrace (d-1) (fun a => M.xPrimitiveTerm k (M.incidenceSeed a.val b)) := by
  have h := (((M.xTrace_seed hb).B_iterate (d-(k+1))).A.B_iterate k)
  rw [show 0 + (d-(k+1)) + k = d-1 by omega] at h
  exact h

theorem xPrimitive_zero {p : M.Point ℝ} {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b)
    (h : ∀ k < d, iteratedDeriv k a (p.coord M.xIndex) = 0) :
    M.xPrimitive (M.incidenceSeed a b) p = 0 := by
  unfold xPrimitive
  apply sum_eq_zero
  intro k hk
  have hk' := mem_range.mp hk
  have he := (M.xTrace_primitiveTerm hb hk').eq_zero (a := ⟨a,ha⟩) (p := p)
    (fun i hi => h i (by omega))
  exact mul_eq_zero_of_right _ he

theorem xPrimitive_congr {p : M.Point ℝ} {a c b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (h : ∀ k < d, iteratedDeriv k a (p.coord M.xIndex) =
      iteratedDeriv k c (p.coord M.xIndex)) :
    M.xPrimitive (M.incidenceSeed a b) p = M.xPrimitive (M.incidenceSeed c b) p := by
  unfold xPrimitive
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have he := (M.xTrace_primitiveTerm hb hk').congr (a := ⟨a,ha⟩) (b := ⟨c,hc⟩) (p := p)
    (fun i hi => h i (by omega))
  exact congrArg (fun r => (-1:ℝ)^k * (d.choose (k+1) : ℝ) * r) he

end GradedModel

end NilpotentActions
end

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem cutoff_zero_x (y : ℝ) (v : M.CutoffVertical) :
    IntervalIntegrable (fun x => M.incidenceCutoff x y (M.cutoffU (M.cutoffXY x y v))) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, M.incidenceCutoff x y (M.cutoffU (M.cutoffXY x y v))) = 0 := by
  by_cases hy : y ∈ Ico (0:ℝ) 1
  · let j := signCellIndex (2^d) y
    have ht : 0 < 2^d := by positivity
    obtain ⟨hj,hyj⟩ := signCellIndex_mem ht hy
    let H (i : ℕ) (x : ℝ) := M.xPrimitive (M.cutoffSeed (2^d) i j) (M.cutoffXY x y v)
    let H' (i : ℕ) (x : ℝ) := M.cutoffPiece (2^d) i j (M.cutoffXY x y v)
    refine signCell_integral_zero ht _ H H' ?_ ?_ ?_ ?_ ?_ ?_
    · intro i x
      simp only [H,H',M.cutoffXY_eq]
      exact M.xPrimitive_hasDeriv (M.cutoffSeed_split _ _ _).smooth
        (M.yAxis y * (M.verticalRealCoordinates v).val) x
    · intro i
      simp only [H',M.cutoffXY_eq]
      exact ((M.cutoffPiece_split (2^d) i j).smooth.on_axis M.xIndex
        (M.yAxis y * (M.verticalRealCoordinates v).val)).continuous
    · intro i hi x hx
      have he := M.cutoffYX_U (M.cutoffXY x y v)
      rw [M.cutoffXY_x,M.cutoffXY_y] at he
      simp only [H',j,M.incidenceCutoff_cell hi hj hx hyj,he]
    · simp only [H,cutoffSeed]
      apply M.xPrimitive_zero (signPiece_smooth _ _ _ _) (signPiece_smooth _ _ _ _)
      intro k hk
      rw [M.cutoffXY_x]
      exact signPiece_jet_left ht (dvd_refl _) hk
    · simp only [H,cutoffSeed]
      apply M.xPrimitive_zero (signPiece_smooth _ _ _ _) (signPiece_smooth _ _ _ _)
      intro k hk
      rw [M.cutoffXY_x]
      exact signPiece_jet_right ht (dvd_refl _) hk
    · intro i hi
      simp only [H,cutoffSeed]
      apply M.xPrimitive_congr (signPiece_smooth _ _ _ _) (signPiece_smooth _ _ _ _)
        (signPiece_smooth _ _ _ _)
      intro k hk
      rw [M.cutoffXY_x]
      exact signPiece_jet_match ht (dvd_refl _) hk hi
  · simp [incidenceCutoff,hy,intervalIntegrable_const]

/-- On each line the integrated coordinate may pass through knots.
The free coordinates range over the entire real charts. -/
theorem cutoff_zero :
    (∀ x u, (∫ y in (0:ℝ)..1, M.incidenceCutoff x y u) = 0) ∧
    (∀ y v, (∫ x in (0:ℝ)..1, M.incidenceCutoff x y
      (M.verticalRealCoordinates.symm
        ((M.rowSwitchFactor (x,y))⁻¹ * M.verticalRealCoordinates v))) = 0) := by
  refine ⟨fun x u => (M.cutoff_zero_y x u).2,fun y v => ?_⟩
  simp only [← M.cutoffU_switch,Equiv.symm_apply_apply]
  exact (M.cutoff_zero_x y v).2

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ContDiff Topology
namespace NilpotentActions

section CompactDerivative
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ]

theorem compact_parametric_derivative (F D : ℝ → E → ℝ) (x : ℝ)
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (h : ∀ t u, HasDerivAt (fun s => F s u) (D t u) t)
    {K : Set E} (hK : IsCompact K)
    (hs : ∀ t ∈ Metric.closedBall x 1, ∀ u ∉ K, F t u = 0 ∧ D t u = 0) :
    Integrable (D x) μ ∧ HasDerivAt (fun s => ∫ u, F s u ∂μ) (∫ u, D x u ∂μ) x := by
  let S := Metric.closedBall x 1
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := (hS.prod hK).exists_bound_of_continuousOn hD.continuousOn
  have hF' (t : ℝ) : Continuous (F t) := hF.comp (continuous_const.prodMk continuous_id)
  have hD' (t : ℝ) : Continuous (D t) := hD.comp (continuous_const.prodMk continuous_id)
  have hc : HasCompactSupport (F x) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    exact fun u hu => Classical.byContradiction fun hu' =>
      hu (hs x (Metric.mem_closedBall_self (by norm_num)) u hu').1
  let B := K.indicator (fun _ => C)
  have hB : Integrable B μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (hF' t).aestronglyMeasurable)
    ((hF' x).integrable_of_hasCompactSupport hc) (hD' x).aestronglyMeasurable
    (Eventually.of_forall fun u t ht => ?_) hB (Eventually.of_forall fun u t _ => h t u)
  by_cases hu : u ∈ K
  · rw [show B u = C from indicator_of_mem hu _]
    exact hC (t,u) ⟨ht,hu⟩
  · simp [B,hu,(hs t ht u hu).2]

end CompactDerivative

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def verticalLeftMap (g : M.Vertical (R := ℝ)) (u : M.CutoffVertical) :=
  M.verticalRealCoordinates.symm (g * M.verticalRealCoordinates u)

theorem verticalRealCoordinates_neg (u : M.CutoffVertical) :
    M.verticalRealCoordinates (-u) = (M.verticalRealCoordinates u)⁻¹ := by
  apply M.verticalRealCoordinates.symm.injective
  rw [Equiv.symm_apply_apply]
  exact congrArg Neg.neg (M.verticalRealCoordinates.symm_apply_apply u).symm

theorem verticalLeftMap_preserves (g : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    MeasurePreserving (M.verticalLeftMap g) volume volume := by
  let := M.finiteIndex
  have h : M.verticalLeftMap g = Neg.neg ∘ M.verticalTranslate g⁻¹ ∘ Neg.neg := by
    funext u
    apply M.verticalRealCoordinates.injective
    simp only [Function.comp_apply,verticalLeftMap,verticalTranslate,
      M.verticalRealCoordinates_neg,Equiv.apply_symm_apply,mul_inv_rev,inv_inv]
  rw [h]
  have ht := M.verticalTranslate_preserves g⁻¹
  rw [show Fintype.ofFinite M.verticalIndices = (inferInstance : Fintype M.verticalIndices) from
    Subsingleton.elim _ _] at ht
  exact (Measure.measurePreserving_neg _).comp (ht.comp (Measure.measurePreserving_neg _))

theorem verticalLeftMap_inverse (g : M.Vertical (R := ℝ)) (u : M.CutoffVertical) :
    M.verticalLeftMap g⁻¹ (M.verticalLeftMap g u) = u := by
  simp only [verticalLeftMap,Equiv.apply_symm_apply,inv_mul_cancel_left,Equiv.symm_apply_apply]

def verticalLeftEquiv (g : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    M.CutoffVertical ≃ᵐ M.CutoffVertical := by
  letI := M.finiteIndex
  exact {
    toFun := M.verticalLeftMap g
    invFun := M.verticalLeftMap g⁻¹
    left_inv := M.verticalLeftMap_inverse g
    right_inv := fun u => by simpa using M.verticalLeftMap_inverse g⁻¹ u
    measurable_toFun := (M.verticalLeftMap_preserves g).measurable
    measurable_invFun := (M.verticalLeftMap_preserves g⁻¹).measurable }

theorem verticalLeftMap_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : M.Vertical (R := ℝ)) (f : M.CutoffVertical → E) :
    letI := M.finiteIndex
    (∫ u, f (M.verticalLeftMap g u)) = ∫ u, f u := by
  let := M.finiteIndex
  exact (M.verticalLeftMap_preserves g).integral_comp (M.verticalLeftEquiv g).measurableEmbedding f

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ContDiff
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem cutoffXY_V_YX (x y : ℝ) (u : M.CutoffVertical) :
    M.cutoffXY x y (M.cutoffV (M.cutoffYX x y u)) = M.cutoffYX x y u := by
  simpa only [M.cutoffYX_x,M.cutoffYX_y] using M.cutoffXY_V (M.cutoffYX x y u)

theorem cutoffYX_U_XY (x y : ℝ) (v : M.CutoffVertical) :
    M.cutoffYX x y (M.cutoffU (M.cutoffXY x y v)) = M.cutoffXY x y v := by
  simpa only [M.cutoffXY_x,M.cutoffXY_y] using M.cutoffYX_U (M.cutoffXY x y v)

theorem cutoffV_eq_leftMap (x y : ℝ) (u : M.CutoffVertical) :
    M.cutoffV (M.cutoffYX x y u) = M.verticalLeftMap (M.rowSwitchFactor (x,y)) u := by
  rw [verticalLeftMap,← M.cutoffV_switch,Equiv.symm_apply_apply]

theorem cutoffU_eq_leftMap (x y : ℝ) (v : M.CutoffVertical) :
    M.cutoffU (M.cutoffXY x y v) = M.verticalLeftMap (M.rowSwitchFactor (x,y))⁻¹ v := by
  rw [verticalLeftMap,← M.cutoffU_switch,Equiv.symm_apply_apply]

theorem vertical_integral_switch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : ℝ) (f : M.Point ℝ → E) :
    letI := M.finiteIndex
    (∫ u, f (M.cutoffYX x y u)) = ∫ v, f (M.cutoffXY x y v) := by
  let := M.finiteIndex
  have h := M.verticalLeftMap_integral (M.rowSwitchFactor (x,y)) (fun v => f (M.cutoffXY x y v))
  simp only [← M.cutoffV_eq_leftMap,M.cutoffXY_V_YX] at h
  exact h

set_option maxHeartbeats 800000 in
theorem smooth_cutoffXY :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × M.CutoffVertical => (M.cutoffXY p.1 p.2.1 p.2.2).coord) := by
  let := M.finiteIndex
  let U := ℝ × ℝ × M.CutoffVertical
  let a (p : U) := M.xAxis p.1
  let b (p : U) := M.yAxis p.2.1
  let c (p : U) := (M.verticalRealCoordinates p.2.2).val
  have ha : ContDiff ℝ ∞ (fun p => (a p).coord) :=
    M.smooth_axis_path M.xIndex (s := fun p : U => p.1) contDiff_fst
  have hb : ContDiff ℝ ∞ (fun p => (b p).coord) :=
    M.smooth_axis_path M.yIndex (s := fun p : U => p.2.1) contDiff_snd.fst
  have hc : ContDiff ℝ ∞ (fun p => (c p).coord) :=
    M.smooth_cutoffVertical.comp contDiff_snd.snd
  have h := M.smooth_product_path a (fun p => b p * c p) ha (M.smooth_product_path b c hb hc)
  simp only [M.cutoffXY_eq]
  exact h

set_option maxHeartbeats 900000

variable {M} {f : M.Point ℝ → ℝ}

theorem SmoothReal.continuous_YX (hf : M.SmoothReal f) (x : ℝ) :
    letI := M.finiteIndex
    Continuous (fun z : ℝ × M.CutoffVertical => f (M.cutoffYX x z.1 z.2)) := by
  let := M.finiteIndex
  have h := hf.comp (z := fun p : ℝ × ℝ × M.CutoffVertical => M.cutoffYX p.2.1 p.1 p.2.2)
    M.smooth_cutoffYX
  have hP : Continuous (fun p : ℝ × M.CutoffVertical => (p.1,x,p.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have h' := h.continuous.comp hP
  exact h'

theorem SmoothReal.continuous_XY (hf : M.SmoothReal f) (y : ℝ) :
    letI := M.finiteIndex
    Continuous (fun z : ℝ × M.CutoffVertical => f (M.cutoffXY z.1 y z.2)) := by
  let := M.finiteIndex
  have h := hf.comp (z := fun p : ℝ × ℝ × M.CutoffVertical => M.cutoffXY p.1 p.2.1 p.2.2)
    M.smooth_cutoffXY
  have hP : Continuous (fun p : ℝ × M.CutoffVertical => (p.1,y,p.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have h' := h.continuous.comp hP
  exact h'

variable (M)

theorem continuous_switch :
    letI := M.finiteIndex
    Continuous (fun p : ℝ × ℝ × M.CutoffVertical => M.cutoffV (M.cutoffYX p.1 p.2.1 p.2.2)) := by
  let := M.finiteIndex
  have h := (M.smooth_cutoffV.comp M.smooth_cutoffYX).continuous
  have hP : Continuous (fun p : ℝ × ℝ × M.CutoffVertical => (p.2.1,p.1,p.2.2)) :=
    continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
  have h' := h.comp hP
  exact h'

theorem continuous_inverse_switch :
    letI := M.finiteIndex
    Continuous (fun p : ℝ × ℝ × M.CutoffVertical => M.cutoffU (M.cutoffXY p.1 p.2.1 p.2.2)) := by
  let := M.finiteIndex
  exact (M.smooth_cutoffU.comp M.smooth_cutoffXY).continuous

variable [M.AxisLaws]

theorem vertical_integral_A (hf : M.SmoothReal f) (hs : M.VerticalSupport f) (x y : ℝ) :
    letI := M.finiteIndex
    HasDerivAt (fun t => ∫ u, f (M.cutoffYX x t u))
      (∫ u, M.horizontalA f (M.cutoffYX x y u)) y := by
  let := M.finiteIndex
  let F (t : ℝ) (u : M.CutoffVertical) := f (M.cutoffYX x t u)
  let D (t : ℝ) (u : M.CutoffVertical) := M.horizontalA f (M.cutoffYX x t u)
  have hd (t : ℝ) (u : M.CutoffVertical) : HasDerivAt (fun s => F s u) (D t u) t := by
    simp only [F,D,M.cutoffYX_eq]
    exact hf.hasDeriv_A _ _
  have hsA : M.VerticalSupport (M.horizontalA f) := hs.direction M.yIndex
  refine (compact_parametric_derivative (μ := volume) F D y (hf.continuous_YX x)
    (hf.A.continuous_YX x) hd (isCompact_closedBall 0 2) ?_).2
  intro t _ u hu
  have hu' : 2 < ‖M.cutoffU (M.cutoffYX x t u)‖ := by
    simpa only [M.cutoffU_YX,Metric.mem_closedBall,dist_zero_right,not_le] using hu
  exact ⟨hs _ hu',hsA _ hu'⟩

omit [M.AxisLaws] in
theorem switch_compact_support (x y : ℝ) :
    letI := M.finiteIndex
    ∃ K : Set M.CutoffVertical, IsCompact K ∧
      ∀ t ∈ Metric.closedBall x 1, ∀ v ∉ K, 2 < ‖M.cutoffU (M.cutoffXY t y v)‖ := by
  let := M.finiteIndex
  let φ (p : ℝ × M.CutoffVertical) := M.cutoffV (M.cutoffYX p.1 y p.2)
  have hP : Continuous (fun p : ℝ × M.CutoffVertical => (p.1,y,p.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have h' := M.continuous_switch.comp hP
  have hc : Continuous φ := h'
  have hK := ((isCompact_closedBall x 1).prod
    (isCompact_closedBall (0 : M.CutoffVertical) 2)).image hc
  refine ⟨_,hK,?_⟩
  intro t ht v hv
  apply lt_of_not_ge
  intro hu
  apply hv
  refine ⟨(t,M.cutoffU (M.cutoffXY t y v)),⟨ht,?_⟩,?_⟩
  · exact (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hu))
  · exact congrArg M.cutoffV (M.cutoffYX_U_XY t y v) |>.trans (M.cutoffV_XY t y v)

theorem vertical_integral_B (hf : M.SmoothReal f) (hs : M.VerticalSupport f) (x y : ℝ) :
    letI := M.finiteIndex
    HasDerivAt (fun t => ∫ u, f (M.cutoffYX t y u))
      (∫ u, M.horizontalB f (M.cutoffYX x y u)) x := by
  let := M.finiteIndex
  let F (t : ℝ) (v : M.CutoffVertical) := f (M.cutoffXY t y v)
  let D (t : ℝ) (v : M.CutoffVertical) := M.horizontalB f (M.cutoffXY t y v)
  have hd (t : ℝ) (v : M.CutoffVertical) : HasDerivAt (fun s => F s v) (D t v) t := by
    simp only [F,D,M.cutoffXY_eq]
    exact hf.hasDeriv_B _ _
  have hsB : M.VerticalSupport (M.horizontalB f) := hs.direction M.xIndex
  obtain ⟨K,hK,h⟩ := M.switch_compact_support x y
  have he : (fun t => ∫ u, f (M.cutoffYX t y u)) = (fun t => ∫ v, f (M.cutoffXY t y v)) :=
    funext fun t => M.vertical_integral_switch t y f
  rw [he,M.vertical_integral_switch x y (M.horizontalB f)]
  refine (compact_parametric_derivative (μ := volume) F D x (hf.continuous_XY y)
    (hf.B.continuous_XY y) hd hK ?_).2
  intro t ht v hv
  have hu := h t ht v hv
  exact ⟨hs _ hu,hsB _ hu⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ContDiff
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

omit [M.AxisLaws] in
theorem incidenceSeed_integral (a b : ℝ → ℝ) (x y : ℝ) :
    letI := M.finiteIndex
    (∫ u, M.incidenceSeed a b (M.cutoffYX x y u)) = a x * b y := by
  let := M.finiteIndex
  simp only [incidenceSeed,M.cutoffYX_x,M.cutoffYX_y,M.cutoffU_YX]
  rw [integral_mul_const,integral_const_mul,M.incidenceDensity_properties.2.2.1,mul_one]

theorem incidenceSeed_integral_B {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (n : ℕ) (x y : ℝ) :
    letI := M.finiteIndex
    (∫ u, M.horizontalB^[n] (M.incidenceSeed a b) (M.cutoffYX x y u)) =
      iteratedDeriv n a x * b y := by
  let := M.finiteIndex
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply,iteratedDeriv_zero,M.incidenceSeed_integral]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hs := (M.incidenceSeed_split ha hb).smooth.B_iterate n
    have hu := (M.verticalSupport_seed a b).B_iterate n
    have h := (M.vertical_integral_B hs hu x y).deriv
    simp only [ih,deriv_mul_const_field] at h
    rw [iteratedDeriv_succ]
    exact h.symm

theorem incidenceSeed_integral_AB {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (n : ℕ) (x y : ℝ) :
    letI := M.finiteIndex
    (∫ u, M.horizontalA (M.horizontalB^[n] (M.incidenceSeed a b)) (M.cutoffYX x y u)) =
      iteratedDeriv n a x * deriv b y := by
  let := M.finiteIndex
  have hs := (M.incidenceSeed_split ha hb).smooth.B_iterate n
  have hu := (M.verticalSupport_seed a b).B_iterate n
  have h := (M.vertical_integral_A hs hu x y).deriv
  simp only [M.incidenceSeed_integral_B ha hb,deriv_const_mul_field] at h
  exact h.symm

theorem cutoffPiece_integral (t i j : ℕ) (x y : ℝ) :
    letI := M.finiteIndex
    (∫ u, M.cutoffPiece t i j (M.cutoffYX x y u)) =
      signPiece d t i 0 x * signPiece 1 t j 0 y := by
  let := M.finiteIndex
  have h := M.incidenceSeed_integral_AB (signPiece_smooth d t i d) (signPiece_smooth 1 t j 1) d x y
  rw [signPiece_iteratedDeriv _ _ _ le_rfl,Nat.sub_self,(signPiece_hasDerivAt 1 t j 0 y).deriv] at h
  exact h

/-- The cell's smooth extension gives the sign product at its left endpoints as well. -/
theorem cutoff_vertical (x y : ℝ) :
    letI := M.finiteIndex
    (∫ u, M.incidenceCutoff x y u) = realDyadicSign d x * realDyadicSign 1 y := by
  let := M.finiteIndex
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · by_cases hy : y ∈ Ico (0:ℝ) 1
    · have ht : 0 < (2:ℕ)^d := by positivity
      have hd : 2^1 ∣ (2:ℕ)^d := pow_dvd_pow _
        ((show 1 ≤ M.weight M.xIndex from M.positive M.xIndex).trans (M.bound M.xIndex))
      obtain ⟨hi,hxi⟩ := signCellIndex_mem ht hx
      obtain ⟨hj,hyj⟩ := signCellIndex_mem ht hy
      simp only [M.incidenceCutoff_cell hi hj hxi hyj]
      rw [M.cutoffPiece_integral,signPiece_eq ht hi (dvd_refl _) 0 hxi,
        signPiece_eq ht hj hd 0 hyj,signJet_zero,signJet_zero]
    · simp [incidenceCutoff,hy,realDyadicSign]
  · simp [incidenceCutoff,hx,realDyadicSign]

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal
namespace NilpotentActions

section Pairing
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem eLpNorm_two_real {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,one_div]
  exact ENNReal.toReal_ofReal (by positivity)

theorem bounded_weighted_pairing {f g : Ω → ℂ} {W : Ω → ℝ} {C : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hm : Measurable W) (hC : 0 ≤ C)
    (hw : ∀ ω, ‖W ω‖ ≤ C) :
    Integrable (fun ω => star (f ω) * (W ω : ℂ) * g ω) μ ∧
    ‖∫ ω, star (f ω) * (W ω : ℂ) * g ω ∂μ‖ ≤
      C * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  let D (ω : Ω) := C * (‖f ω‖ * ‖g ω‖)
  have hD : Integrable D μ := (hf.norm.integrable_mul hg.norm).const_mul C
  have hle : ∀ᵐ ω ∂μ, ‖star (f ω) * (W ω : ℂ) * g ω‖ ≤ D ω := by
    apply Eventually.of_forall
    intro ω
    simp only [norm_mul,norm_star,Complex.norm_real,D]
    rw [mul_comm ‖f ω‖,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ω) (by positivity)
  refine ⟨hD.mono' ((hf.aestronglyMeasurable.star.mul hm.complex_ofReal.aestronglyMeasurable).mul
    hg.aestronglyMeasurable) hle,(norm_integral_le_of_norm_le hD hle).trans ?_⟩
  unfold D
  rw [integral_const_mul,mul_assoc,eLpNorm_two_real hf,eLpNorm_two_real hg]
  apply mul_le_mul_of_nonneg_left _ hC
  exact integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)

end Pairing

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem incidenceCutoff_measurable :
    letI := M.finiteIndex
    Measurable (fun z : ℝ × ℝ × M.CutoffVertical => M.incidenceCutoff z.2.1 z.1 z.2.2) := by
  let := M.finiteIndex
  let I := Fin (2^d) × Fin (2^d)
  let Z := ℝ × ℝ × M.CutoffVertical
  let F (k : I) (z : Z) := M.cutoffPiece (2^d) k.1 k.2 (M.cutoffYX z.2.1 z.1 z.2.2)
  let S (k : I) := {z : Z | z.2.1 ∈ signCell (2^d) k.1 ∧ z.1 ∈ signCell (2^d) k.2}
  have hm (k : I) : Measurable (F k) :=
    ((M.cutoffPiece_split _ _ _).smooth.comp
      (z := fun z : Z => M.cutoffYX z.2.1 z.1 z.2.2) M.smooth_cutoffYX).continuous.measurable
  have hs (k : I) : MeasurableSet (S k) :=
    (measurableSet_Ico.preimage measurable_snd.fst).inter (measurableSet_Ico.preimage measurable_fst)
  have he : (fun z : Z => M.incidenceCutoff z.2.1 z.1 z.2.2) =
      fun z => ∑ k : I, (S k).indicator (F k) z := by
    funext z
    refine (sum_signCell_mask (t := 2^d) (x := z.2.1) (y := z.1) (by positivity) ?_).trans ?_
    · intro hw
      obtain ⟨hx,hy,_⟩ := M.incidenceCutoff_support hw
      exact ⟨hx,hy⟩
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : z.2.1 ∈ signCell (2^d) k.1 ∧ z.1 ∈ signCell (2^d) k.2
      · rw [indicator_of_mem (show z ∈ S k from h),ite_eq_left h]
        exact M.incidenceCutoff_cell k.1.isLt k.2.isLt h.1 h.2 _
      · rw [indicator_of_notMem (show z ∉ S k from h),ite_eq_right h]
  rw [he]
  exact Finset.measurable_sum _ fun k _ => (hm k).indicator (hs k)

theorem incidenceCutoff_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ C := by
  let := M.finiteIndex
  obtain ⟨I,hI,a,b,ha,hb,he⟩ := M.cutoff_expansion_scalar
  choose A hA using fun i => (ha i).1
  choose B hB using fun i => (hb i).1
  have hA₀ (i) : 0 ≤ A i := (norm_nonneg _).trans (hA i 0)
  have hB₀ (i) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  refine ⟨∑ i, A i * B i,Finset.sum_nonneg fun i _ => mul_nonneg (hA₀ i) (hB₀ i),?_⟩
  intro x y u
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hA i _) (hB i _) (norm_nonneg _) (hA₀ i)

end GradedModel

def incidenceHorizontal : Measure ℝ := volume.restrict (Ico 0 1)

instance incidenceHorizontal_probability : IsProbabilityMeasure incidenceHorizontal := by
  constructor
  simp [incidenceHorizontal,Real.volume_Ico]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

abbrev RealIncidenceRow := ℝ × M.CutoffVertical
abbrev IncidenceEdge := (ℝ × ℝ) × M.CutoffVertical

def incidenceCube (B : ℕ) : Set M.CutoffVertical :=
  Set.pi univ (fun _ => Ico (-(B:ℝ)) B)

def incidenceWindowSet (B : ℕ) : Set M.RealIncidenceRow := Ico 0 1 ×ˢ M.incidenceCube B

theorem incidenceCube_measurable (B : ℕ) : MeasurableSet (M.incidenceCube B) := by
  let := M.finiteIndex
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem incidenceWindowSet_measurable (B : ℕ) : MeasurableSet (M.incidenceWindowSet B) :=
  measurableSet_Ico.prod (M.incidenceCube_measurable B)

theorem incidenceCube_of_norm_lt {B : ℕ} {u : M.CutoffVertical} :
    letI := M.finiteIndex
    ‖u‖ < B → u ∈ M.incidenceCube B := by
  let := M.finiteIndex
  intro hu i _
  have h : |u i| < B := (norm_le_pi_norm u i).trans_lt hu
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

theorem incidenceCube_volume (B : ℕ) :
    letI := M.finiteIndex
    volume (M.incidenceCube B) = ENNReal.ofReal ((2*(B:ℝ))^Fintype.card M.verticalIndices) := by
  let := M.finiteIndex
  rw [incidenceCube,volume_pi_pi]
  simp [Real.volume_Ico,sub_neg_eq_add,← two_mul,ENNReal.ofReal_pow (by positivity : 0 ≤ 2*(B:ℝ))]

theorem incidenceCube_volume_pos {B : ℕ} (hB : 0 < B) :
    letI := M.finiteIndex
    0 < volume (M.incidenceCube B) ∧ volume (M.incidenceCube B) < ∞ := by
  let := M.finiteIndex
  rw [M.incidenceCube_volume]
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity),ENNReal.ofReal_lt_top⟩

def incidenceVertical (B : ℕ) : Measure M.CutoffVertical :=
  letI := M.finiteIndex
  (volume (M.incidenceCube B))⁻¹ • volume

instance incidenceVertical_sfinite (B : ℕ) : SFinite (M.incidenceVertical B) := by
  let := M.finiteIndex
  unfold incidenceVertical
  infer_instance

abbrev incidenceRowVolume (B : ℕ) : Measure M.RealIncidenceRow :=
  incidenceHorizontal.prod (M.incidenceVertical B)

abbrev incidenceEdges (B : ℕ) : Measure M.IncidenceEdge :=
  (incidenceHorizontal.prod incidenceHorizontal).prod (M.incidenceVertical B)

def incidenceProbability (B : ℕ) : Measure M.RealIncidenceRow :=
  (M.incidenceRowVolume B).restrict (M.incidenceWindowSet B)

theorem incidenceProbability_isProbability {B : ℕ} (hB : 0 < B) :
    IsProbabilityMeasure (M.incidenceProbability B) := by
  let := M.finiteIndex
  constructor
  have hm : incidenceHorizontal (Ico 0 1) = 1 := by
    simp [incidenceHorizontal,Measure.restrict_apply measurableSet_Ico,Real.volume_Ico]
  obtain ⟨h₀,h₁⟩ := M.incidenceCube_volume_pos hB
  rw [incidenceProbability,Measure.restrict_apply_univ,incidenceWindowSet,incidenceRowVolume,
    Measure.prod_prod,hm,one_mul]
  unfold incidenceVertical
  exact ENNReal.inv_mul_cancel h₀.ne' h₁.ne

def extendIncidence (B : ℕ) (f : M.RealIncidenceRow → ℂ) :=
  (M.incidenceWindowSet B).indicator f

theorem extendIncidence_memLp {B : ℕ} {f : M.RealIncidenceRow → ℂ}
    (hf : MemLp f 2 (M.incidenceProbability B)) :
    MemLp (M.extendIncidence B f) 2 (M.incidenceRowVolume B) :=
  (memLp_indicator_iff_restrict (M.incidenceWindowSet_measurable B).nullMeasurableSet).mpr hf

theorem extendIncidence_eLpNorm (B : ℕ) (f : M.RealIncidenceRow → ℂ) :
    eLpNorm (M.extendIncidence B f) 2 (M.incidenceRowVolume B) =
      eLpNorm f 2 (M.incidenceProbability B) :=
  eLpNorm_indicator_eq_eLpNorm_restrict (M.incidenceWindowSet_measurable B).nullMeasurableSet

variable [M.ProductLaws]

def IsIncidenceRadius (B : ℕ) : Prop :=
  0 < B ∧ ∀ x y u, M.incidenceCutoff x y u ≠ 0 →
    (x,u) ∈ M.incidenceWindowSet B ∧ (y,M.cutoffV (M.cutoffYX x y u)) ∈ M.incidenceWindowSet B

theorem exists_incidenceRadius : ∃ B, M.IsIncidenceRadius B := by
  let := M.finiteIndex
  obtain ⟨B,hB,h⟩ := M.cutoff_radius
  refine ⟨B,hB,?_⟩
  intro x y u hw
  obtain ⟨hx,hy,_⟩ := M.incidenceCutoff_support hw
  obtain ⟨hu,hv⟩ := h x y u hw
  exact ⟨⟨hx,M.incidenceCube_of_norm_lt hu⟩,⟨hy,M.incidenceCube_of_norm_lt hv⟩⟩

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Edges use (y,x,u), so the first projection forgets y. -/
def incidenceLeft (p : M.IncidenceEdge) : M.RealIncidenceRow := (p.1.2,p.2)

def edgeSwitch (p : M.IncidenceEdge) : M.IncidenceEdge :=
  (p.1.swap, M.cutoffV (M.cutoffYX p.1.2 p.1.1 p.2))

def edgeInverse (p : M.IncidenceEdge) : M.IncidenceEdge :=
  (p.1.swap, M.cutoffU (M.cutoffXY p.1.1 p.1.2 p.2))

def incidenceRight (p : M.IncidenceEdge) : M.RealIncidenceRow := M.incidenceLeft (M.edgeSwitch p)

theorem incidenceVertical_leftMap (B : ℕ) (g : M.Vertical (R := ℝ)) :
    MeasurePreserving (M.verticalLeftMap g) (M.incidenceVertical B) (M.incidenceVertical B) := by
  let := M.finiteIndex
  have h := M.verticalLeftMap_preserves g
  refine ⟨h.measurable,?_⟩
  unfold incidenceVertical
  rw [Measure.map_smul,h.map_eq]
  exact h.aemeasurable

theorem edgeSwitch_preserves (B : ℕ) :
    MeasurePreserving M.edgeSwitch (M.incidenceEdges B) (M.incidenceEdges B) := by
  let := M.finiteIndex
  let φ (p : ℝ × ℝ) (u : M.CutoffVertical) := M.cutoffV (M.cutoffYX p.2 p.1 u)
  have hc : Continuous (fun z : M.IncidenceEdge => (z.1.2,z.1.1,z.2)) :=
    continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd)
  have hm : Measurable (Function.uncurry φ) := (M.continuous_switch.comp hc).measurable
  have hs : MeasurePreserving Prod.swap (incidenceHorizontal.prod incidenceHorizontal)
      (incidenceHorizontal.prod incidenceHorizontal) := Measure.measurePreserving_swap
  refine hs.skew_product hm (Eventually.of_forall fun p => ?_)
  have he : φ p = M.verticalLeftMap (M.rowSwitchFactor p.swap) := by
    funext u
    exact M.cutoffV_eq_leftMap _ _ _
  rw [he]
  exact (M.incidenceVertical_leftMap B _).map_eq

def edgeEquiv : M.IncidenceEdge ≃ᵐ M.IncidenceEdge where
  toFun := M.edgeSwitch
  invFun := M.edgeInverse
  left_inv := by
    rintro ⟨⟨y,x⟩,u⟩
    simp [edgeInverse,edgeSwitch,M.cutoffXY_V_YX,M.cutoffU_YX]
  right_inv := by
    rintro ⟨⟨x,y⟩,v⟩
    simp [edgeInverse,edgeSwitch,M.cutoffYX_U_XY,M.cutoffV_XY]
  measurable_toFun := (M.edgeSwitch_preserves 1).measurable
  measurable_invFun := by
    let := M.finiteIndex
    have hc : Continuous (fun z : M.IncidenceEdge => (z.1.1,z.1.2,z.2)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    exact (measurable_swap.comp measurable_fst).prodMk (M.continuous_inverse_switch.comp hc).measurable

theorem edgeInverse_preserves (B : ℕ) :
    MeasurePreserving M.edgeInverse (M.incidenceEdges B) (M.incidenceEdges B) := by
  have h : MeasurePreserving M.edgeEquiv (M.incidenceEdges B) (M.incidenceEdges B) :=
    M.edgeSwitch_preserves B
  exact h.symm

omit [M.ProductLaws] in
theorem incidenceLeft_preserves (B : ℕ) :
    MeasurePreserving M.incidenceLeft (M.incidenceEdges B) (M.incidenceRowVolume B) :=
  measurePreserving_snd.comp
    (measurePreserving_prodAssoc incidenceHorizontal incidenceHorizontal (M.incidenceVertical B))

theorem incidenceRight_preserves (B : ℕ) :
    MeasurePreserving M.incidenceRight (M.incidenceEdges B) (M.incidenceRowVolume B) :=
  (M.incidenceLeft_preserves B).comp (M.edgeSwitch_preserves B)

omit [M.ProductLaws] in
theorem incidenceEdges_integral {B : ℕ} {f : M.IncidenceEdge → ℂ}
    (hf : Integrable f (M.incidenceEdges B)) :
    (∫ p, f p ∂M.incidenceEdges B) =
      ∫ q, ∫ t, f ((t,q.1),q.2) ∂incidenceHorizontal ∂M.incidenceRowVolume B := by
  have h := (measurePreserving_prodAssoc incidenceHorizontal incidenceHorizontal
    (M.incidenceVertical B)).symm
  have hi := h.integrable_comp_of_integrable hf
  exact (h.integral_comp' f).symm.trans (integral_prod_symm _ hi)

theorem incidenceEdges_integral_inverse {B : ℕ} {f : M.IncidenceEdge → ℂ}
    (hf : Integrable f (M.incidenceEdges B)) :
    (∫ p, f p ∂M.incidenceEdges B) =
      ∫ q, ∫ t, f (M.edgeInverse ((t,q.1),q.2)) ∂incidenceHorizontal ∂M.incidenceRowVolume B := by
  have h := M.edgeInverse_preserves B
  have hi := h.integrable_comp_of_integrable hf
  exact (h.integral_comp M.edgeEquiv.symm.measurableEmbedding f).symm.trans
    (M.incidenceEdges_integral hi)

def incidenceWeight (p : M.IncidenceEdge) := M.incidenceCutoff p.1.2 p.1.1 p.2

theorem incidenceWeight_measurable [M.AxisLaws] : Measurable M.incidenceWeight :=
  M.incidenceCutoff_measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

def incidenceIntegrand (B : ℕ) (f g : M.RealIncidenceRow → ℂ) (p : M.IncidenceEdge) : ℂ :=
  star (M.extendIncidence B f (M.incidenceLeft p)) * (M.incidenceWeight p : ℂ) *
    M.extendIncidence B g (M.incidenceRight p)

def incidencePairing (B : ℕ) (f g : M.RealIncidenceRow → ℂ) : ℂ :=
  ∫ p, M.incidenceIntegrand B f g p ∂M.incidenceEdges B

variable [M.AxisLaws]

theorem incidencePairing_bound {B : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ C)
    {f g : M.RealIncidenceRow → ℂ} (hf : MemLp f 2 (M.incidenceProbability B))
    (hg : MemLp g 2 (M.incidenceProbability B)) :
    Integrable (M.incidenceIntegrand B f g) (M.incidenceEdges B) ∧
    ‖M.incidencePairing B f g‖ ≤ C * (eLpNorm f 2 (M.incidenceProbability B)).toReal *
      (eLpNorm g 2 (M.incidenceProbability B)).toReal := by
  have hf' := M.extendIncidence_memLp hf
  have hg' := M.extendIncidence_memLp hg
  have hL := M.incidenceLeft_preserves B
  have hR := M.incidenceRight_preserves B
  have h := bounded_weighted_pairing (hf'.comp_measurePreserving hL) (hg'.comp_measurePreserving hR)
    M.incidenceWeight_measurable hC (fun p => hw _ _ _)
  rw [eLpNorm_comp_measurePreserving hf'.aestronglyMeasurable hL,
    eLpNorm_comp_measurePreserving hg'.aestronglyMeasurable hR,
    M.extendIncidence_eLpNorm,M.extendIncidence_eLpNorm] at h
  exact h

theorem incidenceIntegrand_integrable {B : ℕ} {f g : M.RealIncidenceRow → ℂ}
    (hf : MemLp f 2 (M.incidenceProbability B)) (hg : MemLp g 2 (M.incidenceProbability B)) :
    Integrable (M.incidenceIntegrand B f g) (M.incidenceEdges B) := by
  obtain ⟨C,hC,hw⟩ := M.incidenceCutoff_bounded
  exact (M.incidencePairing_bound hC hw hf hg).1

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace NilpotentActions

theorem incidenceHorizontal_zero {f : ℝ → ℝ} (hf : (∫ x in (0:ℝ)..1, f x) = 0) :
    (∫ x, (f x : ℂ) ∂incidenceHorizontal) = 0 := by
  rw [integral_complex_ofReal,incidenceHorizontal,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,hf,Complex.ofReal_zero]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem incidenceIntegrand_apply {B : ℕ} (hB : M.IsIncidenceRadius B)
    (f g : M.RealIncidenceRow → ℂ) (x y : ℝ) (u : M.CutoffVertical) :
    M.incidenceIntegrand B f g ((y,x),u) =
      star (f (x,u)) * (M.incidenceCutoff x y u : ℂ) * g (y,M.cutoffV (M.cutoffYX x y u)) := by
  by_cases hw : M.incidenceCutoff x y u = 0
  · simp [incidenceIntegrand,incidenceWeight,hw]
  · obtain ⟨h₁,h₂⟩ := hB.2 x y u hw
    simp only [incidenceIntegrand,incidenceWeight,extendIncidence,incidenceLeft,incidenceRight,
      edgeSwitch,Prod.swap,indicator_of_mem h₁,indicator_of_mem h₂]

theorem incidenceIntegrand_apply_inverse {B : ℕ} (hB : M.IsIncidenceRadius B)
    (f g : M.RealIncidenceRow → ℂ) (x y : ℝ) (v : M.CutoffVertical) :
    M.incidenceIntegrand B f g (M.edgeInverse ((x,y),v)) =
      star (f (x,M.cutoffU (M.cutoffXY x y v))) *
        (M.incidenceCutoff x y (M.cutoffU (M.cutoffXY x y v)) : ℂ) * g (y,v) := by
  change M.incidenceIntegrand B f g ((y,x),M.cutoffU (M.cutoffXY x y v)) = _
  rw [M.incidenceIntegrand_apply hB,M.cutoffYX_U_XY,M.cutoffV_XY]

variable [M.AxisLaws]

theorem incidencePairing_one_right {B : ℕ} (hB : M.IsIncidenceRadius B)
    {f : M.RealIncidenceRow → ℂ} (hf : MemLp f 2 (M.incidenceProbability B)) :
    M.incidencePairing B f 1 = 0 := by
  let := M.incidenceProbability_isProbability hB.1
  have hi : Integrable (M.incidenceIntegrand B f 1) (M.incidenceEdges B) :=
    M.incidenceIntegrand_integrable hf (memLp_const (1:ℂ))
  unfold incidencePairing
  rw [M.incidenceEdges_integral hi]
  have h (q : M.RealIncidenceRow) :
      (∫ t, M.incidenceIntegrand B f 1 ((t,q.1),q.2) ∂incidenceHorizontal) = 0 := by
    simp only [M.incidenceIntegrand_apply hB,Pi.one_apply,mul_one]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (incidenceHorizontal_zero (M.cutoff_zero_y q.1 q.2).2)
  simp only [h,integral_zero]

theorem incidencePairing_one_left {B : ℕ} (hB : M.IsIncidenceRadius B)
    {g : M.RealIncidenceRow → ℂ} (hg : MemLp g 2 (M.incidenceProbability B)) :
    M.incidencePairing B 1 g = 0 := by
  let := M.incidenceProbability_isProbability hB.1
  have hi : Integrable (M.incidenceIntegrand B 1 g) (M.incidenceEdges B) :=
    M.incidenceIntegrand_integrable (memLp_const (1:ℂ)) hg
  unfold incidencePairing
  rw [M.incidenceEdges_integral_inverse hi]
  have h (q : M.RealIncidenceRow) :
      (∫ t, M.incidenceIntegrand B 1 g (M.edgeInverse ((t,q.1),q.2)) ∂incidenceHorizontal) = 0 := by
    simp only [M.incidenceIntegrand_apply_inverse hB,Pi.one_apply,star_one,one_mul]
    rw [integral_mul_const]
    exact mul_eq_zero_of_left (incidenceHorizontal_zero (M.cutoff_zero_x q.1 q.2).2) _
  simp only [h,integral_zero]

theorem incidencePairing_add_left {B : ℕ} (hB : M.IsIncidenceRadius B)
    {f f' g : M.RealIncidenceRow → ℂ} (hf : MemLp f 2 (M.incidenceProbability B))
    (hf' : MemLp f' 2 (M.incidenceProbability B)) (hg : MemLp g 2 (M.incidenceProbability B)) :
    M.incidencePairing B (f+f') g = M.incidencePairing B f g + M.incidencePairing B f' g := by
  unfold incidencePairing
  rw [← integral_add (M.incidenceIntegrand_integrable hf hg) (M.incidenceIntegrand_integrable hf' hg)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  rintro ⟨⟨y,x⟩,u⟩
  simp only [M.incidenceIntegrand_apply hB,Pi.add_apply,star_add,add_mul]

theorem incidencePairing_add_right {B : ℕ} (hB : M.IsIncidenceRadius B)
    {f g g' : M.RealIncidenceRow → ℂ} (hf : MemLp f 2 (M.incidenceProbability B))
    (hg : MemLp g 2 (M.incidenceProbability B)) (hg' : MemLp g' 2 (M.incidenceProbability B)) :
    M.incidencePairing B f (g+g') = M.incidencePairing B f g + M.incidencePairing B f g' := by
  unfold incidencePairing
  rw [← integral_add (M.incidenceIntegrand_integrable hf hg) (M.incidenceIntegrand_integrable hf hg')]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  rintro ⟨⟨y,x⟩,u⟩
  simp only [M.incidenceIntegrand_apply hB,Pi.add_apply,mul_add]

omit [M.AxisLaws] in
theorem incidencePairing_smul {B : ℕ} (hB : M.IsIncidenceRadius B)
    (f g : M.RealIncidenceRow → ℂ) (a b : ℂ) :
    M.incidencePairing B (a • f) (b • g) = star a * b * M.incidencePairing B f g := by
  unfold incidencePairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  rintro ⟨⟨y,x⟩,u⟩
  simp only [M.incidenceIntegrand_apply hB,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

/-- Both windows have the same probability measure. The normalization of the edge
measure agrees with the row measure under each of the two projections. -/
theorem realIncidence :
    letI := M.finiteIndex
    ∃ (B : ℕ) (C : ℝ), M.IsIncidenceRadius B ∧ IsProbabilityMeasure (M.incidenceProbability B) ∧
      0 ≤ C ∧ (∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ C) ∧
      (∀ x u, (∫ y in (0:ℝ)..1, M.incidenceCutoff x y u) = 0) ∧
      (∀ y v, (∫ x in (0:ℝ)..1, M.incidenceCutoff x y (M.cutoffU (M.cutoffXY x y v))) = 0) ∧
      (∀ x y, (∫ u, M.incidenceCutoff x y u) = realDyadicSign d x * realDyadicSign 1 y) ∧
      (∀ f g : M.RealIncidenceRow → ℂ, MemLp f 2 (M.incidenceProbability B) →
        MemLp g 2 (M.incidenceProbability B) →
        ‖M.incidencePairing B f g‖ ≤ C * (eLpNorm f 2 (M.incidenceProbability B)).toReal *
          (eLpNorm g 2 (M.incidenceProbability B)).toReal) ∧
      ∀ f : M.RealIncidenceRow → ℂ, MemLp f 2 (M.incidenceProbability B) →
        M.incidencePairing B f 1 = 0 ∧ M.incidencePairing B 1 f = 0 := by
  let := M.finiteIndex
  obtain ⟨B,hB⟩ := M.exists_incidenceRadius
  obtain ⟨C,hC,hw⟩ := M.incidenceCutoff_bounded
  exact ⟨B,C,hB,M.incidenceProbability_isProbability hB.1,hC,hw,
    fun x u => (M.cutoff_zero_y x u).2,fun y v => (M.cutoff_zero_x y v).2,
    M.cutoff_vertical,fun _ _ hf hg => (M.incidencePairing_bound hC hw hf hg).2,
    fun _ hf => ⟨M.incidencePairing_one_right hB hf,M.incidencePairing_one_left hB hf⟩⟩

end GradedModel

end NilpotentActions
end
