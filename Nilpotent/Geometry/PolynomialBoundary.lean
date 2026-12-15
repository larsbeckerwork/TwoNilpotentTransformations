module

public import Nilpotent.Geometry.ProductTiles

/-!
# Polynomial boundary
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Polynomial
open scoped Classical ENNReal
namespace NilpotentActions

private theorem eval_norm_factorization (P : Polynomial ℂ) (z : ℂ) :
    ‖P.eval z‖ = ‖P.leadingCoeff‖*(P.roots.map fun b => ‖z-b‖).prod := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul]
  exact congrArg (fun r : ℝ => ‖P.leadingCoeff‖*r)
    (P.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun b : ℂ => z-b)).symm

/-- A real point in the sublevel set lies close to the real part of some complex root.
The factorization at zero controls the product of the distances to the roots. -/
private theorem sublevel_near_root (P : Polynomial ℂ) {M : ℕ}
    (hdeg : P.natDegree ≤ M) (hP : ‖P.eval 0‖ = 1)
    {R s x : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hM : 0 < M)
    (hx : x ∈ Icc 0 R) (hsmall : ‖P.eval (x : ℂ)‖ ≤ s^M) :
    ∃ b ∈ P.roots, x ∈ Icc (b.re-2*R*s) (b.re+2*R*s) := by
  have hp0 : P ≠ 0 := by intro h; simp [h] at hP
  have hnorm : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0)
  have hAt0 : ‖P.leadingCoeff‖*(P.roots.map fun b => ‖b‖).prod = 1 := by
    simpa only [zero_sub,norm_neg] using (eval_norm_factorization P 0).symm.trans hP
  have hc : P.roots.card ≤ M := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans_le hdeg
  have hs₁ : s < 1 := by linarith
  have hRoot : P.roots ≠ 0 := by
    intro hz
    simp [hz] at hAt0
    rw [eval_norm_factorization,hz] at hsmall
    simp [hAt0] at hsmall
    exact (pow_lt_one₀ hs.le hs₁ hM.ne').not_ge hsmall
  have hNonzero (b : ℂ) (hb : b ∈ P.roots) : b ≠ 0 := by
    rintro rfl
    have he : P.eval 0 = 0 := (mem_roots hp0).mp hb
    simp [he] at hP
  obtain ⟨b,hb,hDist⟩ : ∃ b ∈ P.roots, ‖(x : ℂ)-b‖ ≤ s*‖b‖ := by
    by_contra! h
    have hProd := Multiset.prod_map_lt_prod_map hRoot (fun b : ℂ => s*‖b‖)
      (fun b : ℂ => ‖(x : ℂ)-b‖) (fun b hb => mul_pos hs (norm_pos_iff.mpr (hNonzero b hb))) h
    rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate] at hProd
    have hStrict := mul_lt_mul_of_pos_left hProd hnorm
    rw [mul_left_comm, hAt0, mul_one, ← eval_norm_factorization] at hStrict
    exact hStrict.not_ge (hsmall.trans (pow_le_pow_of_le_one hs.le hs₁.le hc))
  have hX : ‖(x : ℂ)‖ ≤ R := by rw [Complex.norm_real,Real.norm_of_nonneg hx.1]; exact hx.2
  have hTriangle := norm_sub_le (x : ℂ) ((x : ℂ)-b)
  rw [sub_sub_cancel] at hTriangle
  have hB : ‖b‖ ≤ 2*R := by
    have h := mul_le_mul_of_nonneg_right hs' (norm_nonneg b)
    linarith
  have hRe := Complex.abs_re_le_norm ((x : ℂ)-b)
  rw [Complex.sub_re,Complex.ofReal_re] at hRe
  have hClose : |x-b.re| ≤ 2*R*s :=
    hRe.trans (hDist.trans ((mul_le_mul_of_nonneg_left hB hs.le).trans_eq (mul_comm _ _)))
  have hBoth := abs_le.mp hClose
  exact ⟨b,hb,by constructor <;> linarith⟩

set_option maxHeartbeats 950000 in
/-- The normalization at the ray origin gives a uniform bound for the length of the sublevel set. -/
theorem raySublevel {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ M) (hP : |P.eval 0| = 1)
    {u : ℝ} (hu : 0 < u) :
    volume {x : ℝ | x ∈ Icc 0 R ∧ |P.eval x| ≤ u} ≤
      ENNReal.ofReal (4*R*(M : ℝ)*u^(1/(M : ℝ))) := by
  let s := u^(1/(M : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hu _
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : s^M = u := by
    dsimp [s]
    rw [← Real.rpow_mul_natCast hu.le,div_mul_cancel₀ _ (by linarith),Real.rpow_one]
  let E := {x : ℝ | x ∈ Icc 0 R ∧ |P.eval x| ≤ u}
  change volume E ≤ ENNReal.ofReal (4*R*(M : ℝ)*s)
  by_cases hs' : s ≤ 1/2
  · let Q := P.map Complex.ofRealHom
    have hq (x : ℝ) : ‖Q.eval (x : ℂ)‖ = |P.eval x| := by
      rw [show (x : ℂ) = Complex.ofRealHom x from rfl,eval_map,eval₂_at_apply]
      exact Complex.norm_real _
    have hq0 : ‖Q.eval 0‖ = 1 := by simpa using (hq 0).trans hP
    have hqd : Q.natDegree ≤ M := (natDegree_map_le (f := Complex.ofRealHom)).trans hdeg
    let roots := Q.roots.toFinset
    let J (b : ℂ) := Icc (b.re-2*R*s) (b.re+2*R*s)
    have hCover : E ⊆ ⋃ b ∈ roots, J b := by
      intro x hx
      have hSmall : ‖Q.eval (x : ℂ)‖ ≤ s^M := by rw [hq,hp]; exact hx.2
      obtain ⟨b,hb,hx'⟩ := sublevel_near_root Q hqd hq0 hs hs' hM hx.1 hSmall
      exact mem_iUnion₂.mpr ⟨b,Multiset.mem_toFinset.mpr hb,hx'⟩
    have hCard : roots.card ≤ M :=
      (Multiset.toFinset_card_le (m := Q.roots)).trans
        ((IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans_le hqd)
    have hLength (b : ℂ) : volume (J b) = ENNReal.ofReal (4*R*s) := by
      change volume (Icc (b.re-2*R*s) (b.re+2*R*s)) = _
      rw [Real.volume_Icc,show b.re+2*R*s-(b.re-2*R*s) = 4*R*s by ring]
    calc
      volume E ≤ ∑ b ∈ roots, volume (J b) := (measure_mono hCover).trans (measure_biUnion_finset_le _ _)
      _ = roots.card • ENNReal.ofReal (4*R*s) := by simp only [hLength,Finset.sum_const]
      _ ≤ ENNReal.ofReal (4*R*(M : ℝ)*s) := by
        rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hn : (roots.card : ℝ) ≤ M := by exact_mod_cast hCard
        calc
          (roots.card : ℝ)*(4*R*s) ≤ (M : ℝ)*(4*R*s) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ = _ := by ring
  · refine (measure_mono (show E ⊆ Icc 0 R from fun _ h => h.1)).trans ?_
    rw [Real.volume_Icc,sub_zero]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : (1 : ℝ) ≤ 4*s := by linarith
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (le_mul_of_one_le_right (by positivity) hMr)) hR.le
    nlinarith only [h₂]

end NilpotentActions
end

/-! Restrict a multivariate polynomial to affine lines. For the
estimate near a zero divide out one linear factor and apply the interval estimate to the quotient. -/

noncomputable section
open Polynomial MeasureTheory Set
open scoped Classical ENNReal

namespace NilpotentActions

variable {ι : Type*}

def tubeRay (p : MvPolynomial ι ℝ) (a v : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom C (fun i => C (a i) + X * C (v i)) p

theorem tubeRay_degree (p : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    (tubeRay p a v).natDegree ≤ p.totalDegree := by
  let u i := C (a i) + X * C (v i)
  have hu i : (u i).natDegree ≤ 1 := by
    refine natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact (natDegree_mul_le.trans (by simp))
  unfold tubeRay
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : (∏ i ∈ k.support, u i^k i).natDegree ≤ ∑ i ∈ k.support, k i := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left (k i) (hu i)
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hprod.trans (MvPolynomial.le_totalDegree hk))

theorem tubeRay_eval (p : MvPolynomial ι ℝ) (a v : ι → ℝ) (t : ℝ) :
    (tubeRay p a v).eval t = MvPolynomial.eval (a+t • v) p := by
  have he : (evalRingHom t).comp C = RingHom.id ℝ := by ext; simp
  change evalRingHom t (MvPolynomial.eval₂Hom C (fun i => C (a i) + X*C (v i)) p) = _
  rw [MvPolynomial.map_eval₂Hom,he]
  simp only [map_add,map_mul,coe_evalRingHom,eval_C,eval_X]
  rfl

/-- The interval estimate with normalization by the value at the initial point. -/
theorem raySublevel_scaled {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ M) (hP : 0 < |P.eval 0|)
    {u : ℝ} (hu : 0 < u) :
    volume {x : ℝ | x ∈ Icc 0 R ∧ |P.eval x| ≤ u*|P.eval 0|} ≤
      ENNReal.ofReal (4*R*(M:ℝ)*u^(1/(M:ℝ))) := by
  let Q := C (P.eval 0)⁻¹ * P
  have hQ (x : ℝ) : |Q.eval x| = |P.eval x| / |P.eval 0| := by
    simp only [Q,eval_mul,eval_C,abs_mul,abs_inv,div_eq_inv_mul]
  have hQ₀ := (hQ 0).trans (div_self hP.ne')
  have hd : Q.natDegree ≤ M := natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hdeg)
  refine le_trans (measure_mono ?_) (raySublevel hM hR Q hd hQ₀ hu)
  exact fun x hx => ⟨hx.1,(hQ x).trans_le ((div_le_iff₀ hP).mpr hx.2)⟩

set_option maxHeartbeats 600000 in
/-- Factoring out the root at ε leaves a quotient bounded on [2,3].
A second use of the interval estimate bounds that quotient at zero uniformly in its coefficients. -/
theorem nearRoot_ray {M : ℕ} (hM : 1 ≤ M) :
    ∃ L > (0:ℝ), ∀ (P : Polynomial ℝ), P.natDegree ≤ M →
      ∀ {ε A : ℝ}, 0 < ε → ε ≤ 1 → 0 < A → P.eval ε = 0 →
      (∀ t ∈ Icc (2:ℝ) 3, |P.eval t| ≤ A) → |P.eval 0| ≤ (L*ε)*A := by
  have hM₀ : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let s := 1/(24*(M:ℝ))
  let u := s^M
  have hs : 0 < s := by unfold s; positivity
  have hu : 0 < u := pow_pos hs _
  have he : 4*3*(M:ℝ)*u^(1/(M:ℝ)) = 1/2 := by
    unfold u
    rw [← Real.rpow_natCast_mul hs.le,mul_one_div_cancel hM₀.ne',Real.rpow_one]
    unfold s
    field_simp
    ring
  refine ⟨u⁻¹,by positivity,?_⟩
  intro P hd ε A hε hε' hA hroot hBound
  by_cases hz : P = 0
  · rw [hz,eval_zero,abs_zero]; positivity
  obtain ⟨D,hD⟩ := (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hDd : D.natDegree ≤ M :=
    (natDegree_le_of_dvd (show D ∣ P from ⟨_,hD.trans (mul_comm _ _)⟩) hz).trans hd
  have hval (t : ℝ) : |P.eval t| = |t-ε| * |D.eval t| := by
    rw [hD,eval_mul,eval_sub,eval_X,eval_C,abs_mul]
  have hsmall (t : ℝ) (ht : t ∈ Icc (2:ℝ) 3) : |D.eval t| ≤ A := by
    have ht' : 1 ≤ |t-ε| := (show 1 ≤ t-ε by linarith [ht.1]).trans (le_abs_self _)
    exact (le_mul_of_one_le_left (abs_nonneg _) ht').trans ((hval t).symm.trans_le (hBound t ht))
  have h₀ : |D.eval 0| ≤ A / u := by
    by_contra! h
    have hpos := (div_pos hA hu).trans h
    have hA' : A ≤ u*|D.eval 0| := by rw [mul_comm]; exact ((div_lt_iff₀ hu).mp h).le
    have hm := raySublevel_scaled hM (show (0:ℝ) < 3 by norm_num) D hDd hpos hu
    have ht : volume (Icc (2:ℝ) 3) ≤ ENNReal.ofReal (1/2) := by
      rw [← he]
      refine le_trans (measure_mono ?_) hm
      intro t ht
      exact ⟨⟨by linarith [ht.1],ht.2⟩,(hsmall t ht).trans hA'⟩
    rw [Real.volume_Icc] at ht
    exact (not_le.mpr (by norm_num : (1/2:ℝ) < 3-2))
      ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ht)
  rw [hval,zero_sub,abs_neg,abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left h₀ hε.le).trans_eq (by ring)

end NilpotentActions
end

/-! Compare volumes on an interval of dilations, then use Fubini.
Every scale in [1/2,1] covers the target set from the same ball of directions. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal Pointwise

namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem tubeSlice_volume (a : E) {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R)
    (D : Set E) (hD : ∀ x ∈ D, ‖x‖ ≤ R) {r : ℝ} (hr : r ∈ Icc (1/2:ℝ) 1) :
    μ D ≤ μ (((fun v : E => a + r • v) ⁻¹' D) ∩ closedBall 0 (4*R)) := by
  let S := ((fun v : E => a + r • v) ⁻¹' D) ∩ closedBall 0 (4*R)
  have hr₀ : 0 < r := by linarith [hr.1]
  have hsub : (fun x => a+x) ⁻¹' D ⊆ r • S := by
    intro x hx
    have h : ‖x‖ ≤ 2*R := by
      have he := norm_sub_le (a+x) a
      rw [add_sub_cancel_left] at he
      linarith [hD (a+x) hx]
    have he : r • r⁻¹ • x = x := smul_inv_smul₀ hr₀.ne' _
    refine ⟨r⁻¹ • x,⟨?_,?_⟩,he⟩
    · change a + r • r⁻¹ • x ∈ D
      rw [he]
      exact hx
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
        ← div_eq_inv_mul,div_le_iff₀ hr₀]
      nlinarith [hr.1]
  calc
    _ = μ ((fun x => a+x) ⁻¹' D) := (measure_preimage_add μ a D).symm
    _ ≤ μ (r • S) := measure_mono hsub
    _ = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ S := μ.addHaar_smul_of_nonneg hr₀.le S
    _ ≤ μ S := mul_le_of_le_one_left bot_le
      (ENNReal.ofReal_le_one.mpr (pow_le_one₀ hr₀.le hr.2))

set_option maxHeartbeats 700000 in
/-- Uniform slice length S on rays through a bounds volume in a fixed ball.
The normalization uses the length of the dilation interval [1/2,1]. -/
theorem tubeVolume_of_rays (a : E) {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R)
    (D : Set E) (hDm : MeasurableSet D) (hD : ∀ x ∈ D, ‖x‖ ≤ R)
    (S : ℝ≥0∞) (hS : ∀ v : E, volume {r : ℝ | r ∈ Icc 0 1 ∧ a + r • v ∈ D} ≤ S) :
    μ D ≤ 2 * (S * μ (closedBall 0 (4*R))) := by
  let I := Icc (1/2:ℝ) 1
  let B := closedBall (0:E) (4*R)
  let P := {z : E × ℝ | a + z.2 • z.1 ∈ D}
  have hP : MeasurableSet P :=
    hDm.preimage (show Continuous (fun z : E × ℝ => a + z.2 • z.1) by fun_prop).measurable
  have hI : MeasurableSet I := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_closedBall
  have hleft : μ D * volume I ≤ ((μ.restrict B).prod (volume.restrict I)) P := by
    rw [Measure.prod_apply_symm hP]
    have hm : μ D * volume I = ∫⁻ _ : ℝ, μ D ∂volume.restrict I := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    rw [hm]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hI] with r hr
    rw [Measure.restrict_apply' hB]
    exact tubeSlice_volume μ a hR ha D hD hr
  have hright : ((μ.restrict B).prod (volume.restrict I)) P ≤ S * μ B := by
    rw [Measure.prod_apply hP]
    have hm : S * μ B = ∫⁻ _ : E, S ∂μ.restrict B := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    rw [hm]
    refine lintegral_mono fun v => ?_
    rw [Measure.restrict_apply' hI]
    refine le_trans (measure_mono ?_) (hS v)
    intro r hr
    exact ⟨⟨by linarith [hr.2.1],hr.2.2⟩,hr.1⟩
  have hi : (2:ℝ≥0∞) * volume I = 1 := by
    unfold I
    rw [Real.volume_Icc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc
    _ = 2 * (μ D * volume I) := by rw [mul_left_comm,hi,mul_one]
    _ ≤ _ := mul_le_mul_right (hleft.trans hright) _

end NilpotentActions
end

/-! A coefficient-independent bound for polynomial zero-set tubes
in a bounded cube. We integrate over dilations in [1/2,1]
instead of using polar coordinates. -/

noncomputable section
open MeasureTheory Set Metric
open scoped Classical ENNReal

namespace NilpotentActions

variable {ι : Type*} [Fintype ι]

/-- Choose a point of positive maximum modulus on the enlarged cube. -/
theorem tubeAnchor {R : ℝ} (hR : 1 ≤ R) (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    ∃ a : ι → ℝ, ‖a‖ ≤ R ∧ 0 < |MvPolynomial.eval a p| ∧
      ∀ x : ι → ℝ, ‖x‖ ≤ R → |MvPolynomial.eval x p| ≤ |MvPolynomial.eval a p| := by
  have hR₀ := zero_le_one.trans hR
  have hc := (MvPolynomial.continuous_eval p).abs
  obtain ⟨a,ha,hmax⟩ := (isCompact_closedBall (0 : ι → ℝ) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR₀⟩ hc.continuousOn
  have hm (x : ι → ℝ) (hx : ‖x‖ ≤ R) : |MvPolynomial.eval x p| ≤ |MvPolynomial.eval a p| :=
    hmax (mem_closedBall_zero_iff.mpr hx)
  refine ⟨a,mem_closedBall_zero_iff.mp ha,?_,hm⟩
  by_contra! hz
  apply hp
  refine MvPolynomial.funext_set (fun _ => Icc (-1:ℝ) 1) (fun _ => Icc_infinite (by norm_num)) ?_
  intro x hx
  have h : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hx i (mem_univ i))
  rw [map_zero]
  exact abs_nonpos_iff.mp ((hm x (h.trans hR)).trans hz)

def polynomialTubeSet (R : ℝ) (p : MvPolynomial ι ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  {x | ‖x‖ ≤ R ∧ ∃ y, MvPolynomial.eval y p = 0 ∧ ‖x-y‖ ≤ ε}

theorem tubeSublevel {M : ℕ} (hM : 1 ≤ M) :
    ∃ L > (0:ℝ), ∀ (p : MvPolynomial ι ℝ), p.totalDegree ≤ M →
    ∀ (R A ε : ℝ), 0 < A → 0 < ε → ε ≤ 1 →
      (∀ x, ‖x‖ ≤ R+3 → |MvPolynomial.eval x p| ≤ A) →
      ∀ x ∈ polynomialTubeSet R p ε, |MvPolynomial.eval x p| ≤ L*ε*A := by
  obtain ⟨L,hL,h⟩ := nearRoot_ray hM
  refine ⟨L,hL,?_⟩
  intro p hd R A ε hA hε hε' hmax x hx
  obtain ⟨hx,y,hy,hxy⟩ := hx
  let v := ε⁻¹ • (y-x)
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),← div_eq_inv_mul,
      div_le_one hε,norm_sub_rev]
    exact hxy
  have hroot : (tubeRay p x v).eval ε = 0 := by
    unfold v
    rw [tubeRay_eval,smul_inv_smul₀ hε.ne',show x+(y-x) = y by abel,hy]
  have h0 : (tubeRay p x v).eval 0 = MvPolynomial.eval x p := by
    rw [tubeRay_eval,zero_smul,add_zero]
  rw [← h0]
  refine h _ ((tubeRay_degree _ _ _).trans hd) hε hε' hA hroot ?_
  intro t ht
  rw [tubeRay_eval]
  apply hmax
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  rw [norm_smul,Real.norm_of_nonneg ht₀]
  exact (mul_le_of_le_one_right ht₀ hv).trans ht.2

set_option maxHeartbeats 900000 in
/-- Uniform over all nonzero real polynomials of total degree at most M,
including constant polynomials. The norm is the supremum of the coordinate norms. -/
theorem polynomialTube (ι : Type*) [Fintype ι] {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > (0:ℝ), ∀ (p : MvPolynomial ι ℝ), p ≠ 0 → p.totalDegree ≤ M →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      volume (polynomialTubeSet R p ε) ≤ ENNReal.ofReal (C * ε^(1/(M:ℝ))) := by
  obtain ⟨L,hL,hsub⟩ := tubeSublevel (ι := ι) hM
  let B := closedBall (0 : ι → ℝ) (4*(R+3))
  let V := (volume B).toReal
  let α := 1/(M:ℝ)
  let C := 2*(4*(M:ℝ)*L^α*V)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro p hp hd ε hε hε'
  obtain ⟨a,ha,hpos,hmax⟩ := tubeAnchor (R := R+3) (by linarith) p hp
  let A := |MvPolynomial.eval a p|
  let D := {x : ι → ℝ | ‖x‖ ≤ R ∧ |MvPolynomial.eval x p| ≤ (L*ε)*A}
  have hD : MeasurableSet D :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le (MvPolynomial.continuous_eval p).abs.measurable measurable_const)
  have hTube : polynomialTubeSet R p ε ⊆ D :=
    fun x hx => ⟨hx.1,hsub p hd R A ε hpos hε hε' hmax x hx⟩
  have hDir (v : ι → ℝ) :
      volume {r : ℝ | r ∈ Icc 0 1 ∧ a+r • v ∈ D} ≤
        ENNReal.ofReal (4*1*(M:ℝ)*(L*ε)^α) := by
    have he : (tubeRay p a v).eval 0 = MvPolynomial.eval a p := by
      rw [tubeRay_eval,zero_smul,add_zero]
    have h := raySublevel_scaled hM (show (0:ℝ) < 1 by norm_num) (tubeRay p a v)
      ((tubeRay_degree _ _ _).trans hd) (by rw [he]; exact hpos) (mul_pos hL hε)
    refine le_trans (measure_mono ?_) h
    intro r hr
    refine ⟨hr.1,?_⟩
    rw [he,tubeRay_eval]
    exact hr.2.2
  have h := tubeVolume_of_rays volume a (show 0 ≤ R+3 by linarith) ha D hD
    (fun x hx => hx.1.trans (by linarith)) _ hDir
  have hB : volume B = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)).symm
  refine (measure_mono hTube).trans (h.trans ?_)
  rw [hB,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow hL.le hε.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show C ≤ C+1 by linarith) (show 0 ≤ ε^α by positivity))
  unfold C
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev PatchAxis := Option (Option M.verticalIndices)

/-- The order is column, row, then the free vertical coordinates. -/
def patchSlice (side : ProductTileSide) : (R × R × M.Vertical (R := R)) ≃ M.Point R :=
  match side with
  | .P => M.fullSliceYX
  | .S => M.fullSliceXY

def patchCoord (side : ProductTileSide) (g : M.Point R) (i : M.PatchAxis) : R :=
  let p := (M.patchSlice side).symm g
  match i with
  | none => p.1
  | some none => p.2.1
  | some (some j) => p.2.2.val.coord j.val

theorem patchCoord_slice (side : ProductTileSide) (z x : R) (u : M.Vertical (R := R))
    (i : M.PatchAxis) :
    M.patchCoord side (M.patchSlice side (z,x,u)) i =
      match i with
      | none => z
      | some none => x
      | some (some j) => u.val.coord j.val := by
  unfold patchCoord
  rw [Equiv.symm_apply_apply]

theorem patchSlice_natural [M.AxisLaws] (side : ProductTileSide) (φ : R →+* S)
    (z x : R) (u : M.Vertical (R := R)) :
    M.coefficientHom φ (M.patchSlice side (z,x,u)) =
      M.patchSlice side (φ z,φ x,M.verticalCoefficientHom φ u) := by
  cases side with
  | P =>
    change M.coefficientHom φ (M.yAxis (-x-z) * M.xAxis x * u.val) =
      M.yAxis (-(φ x)-φ z) * M.xAxis (φ x) * M.coefficientHom φ u.val
    rw [map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis,map_sub,map_neg]
  | S =>
    change M.coefficientHom φ (M.xAxis (-x-z) * M.yAxis x * u.val) =
      M.xAxis (-(φ x)-φ z) * M.yAxis (φ x) * M.coefficientHom φ u.val
    rw [map_mul,map_mul,M.coefficientHom_xAxis,M.coefficientHom_yAxis,map_sub,map_neg]

theorem patchCoord_natural [M.AxisLaws] (side : ProductTileSide) (φ : R →+* S) (g : M.Point R) (i : M.PatchAxis) :
    φ (M.patchCoord side g i) = M.patchCoord side (M.coefficientHom φ g) i := by
  obtain ⟨⟨z,x,u⟩,rfl⟩ := (M.patchSlice (R := R) side).surjective g
  rw [M.patchSlice_natural,M.patchCoord_slice,M.patchCoord_slice]
  rcases i with _ | (_ | i) <;> rfl

theorem patchCoord_surjective (side : ProductTileSide) (i : M.PatchAxis) :
    Function.Surjective (fun g : M.Point ℝ => M.patchCoord side g i) := by
  intro a
  rcases i with _ | (_ | i)
  · exact ⟨M.patchSlice side (a,0,1),M.patchCoord_slice _ _ _ _ _⟩
  · exact ⟨M.patchSlice side (0,a,1),M.patchCoord_slice _ _ _ _ _⟩
  · let u : M.Vertical (R := ℝ) := ⟨M.coordinateAxis i.val a,by
      change Multiplicative.ofAdd ((M.coordinateAxis i.val a).coord M.xIndex,
        (M.coordinateAxis i.val a).coord M.yIndex) = 1
      simp [coordinateAxis,i.property.1.symm,i.property.2.symm]⟩
    refine ⟨M.patchSlice side (0,0,u),?_⟩
    change M.patchCoord side (M.patchSlice side (0,0,u)) (some (some i)) = a
    rw [M.patchCoord_slice]
    simp [u,coordinateAxis]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Parameters are the side of the face, the dilation ratio and
the coordinates of the change of anchor, respectively. -/
abbrev PatchParameters := MvPolynomial (Option (Option M.Index)) ℝ

def faceParameters (a r : ℝ) (h : M.Point ℝ) : M.PatchParameters →+* ℝ :=
  eval fun
    | none => a
    | some none => r
    | some (some i) => h.coord i

def universalFace (side : ProductTileSide) (i : M.PatchAxis) :
    MvPolynomial M.Index M.PatchParameters :=
  M.patchCoord side
    (M.dilate (R := MvPolynomial M.Index M.PatchParameters) (C (X (some none))) ⟨X⟩ * ⟨fun j => C (X (some (some j)))⟩) i - C (X none)

def facePolynomial (side : ProductTileSide) (i : M.PatchAxis) (a r : ℝ) (h : M.Point ℝ) :
    MvPolynomial M.Index ℝ :=
  MvPolynomial.map (M.faceParameters a r h) (M.universalFace side i)

def faceDegree (side : ProductTileSide) : ℕ := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  exact max 1 (univ.sup fun i : M.PatchAxis => (M.universalFace side i).totalDegree)

theorem faceDegree_pos (side : ProductTileSide) : 1 ≤ M.faceDegree side := le_max_left _ _

theorem facePolynomial_degree (side : ProductTileSide) (i : M.PatchAxis) (a r : ℝ)
    (h : M.Point ℝ) : (M.facePolynomial side i a r h).totalDegree ≤ M.faceDegree side := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  have hle : (M.facePolynomial side i a r h).totalDegree ≤ (M.universalFace side i).totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  exact hle.trans ((Finset.le_sup (f := fun j => (M.universalFace side j).totalDegree)
    (mem_univ i)).trans (le_max_right _ _))


theorem eval_facePolynomial [M.AxisLaws] (side : ProductTileSide) (i : M.PatchAxis)
    (a r : ℝ) (h : M.Point ℝ) (x : M.Index → ℝ) :
    eval x (M.facePolynomial side i a r h) = M.patchCoord side (M.dilate r ⟨x⟩ * h) i - a := by
  let φ := (eval x).comp (MvPolynomial.map (M.faceParameters a r h))
  have hC (j : Option (Option M.Index)) :
      φ (C (X j)) = (match j with | none => a | some none => r | some (some l) => h.coord l) := by
    simp [φ,faceParameters]
  have hX (j : M.Index) : φ (X j) = x j := by simp [φ]
  have hd : M.coefficientHom φ (M.dilate (R := MvPolynomial M.Index M.PatchParameters) (C (X (some none))) ⟨X⟩) = M.dilate r ⟨x⟩ := by
    ext j
    change φ ((C (X (some none))) ^ M.weight j * X j) = r ^ M.weight j * x j
    rw [map_mul,map_pow,hC,hX]
  have hh : M.coefficientHom φ ⟨fun j => C (X (some (some j)))⟩ = h := by
    ext j
    exact hC (some (some j))
  change φ (M.universalFace side i) = _
  rw [universalFace,map_sub,M.patchCoord_natural,map_mul,hd,hh,hC]

theorem facePolynomial_ne [M.AxisLaws] (side : ProductTileSide) (i : M.PatchAxis)
    (a : ℝ) {r : ℝ} (hr : r ≠ 0) (h : M.Point ℝ) :
    M.facePolynomial side i a r h ≠ 0 := by
  obtain ⟨g,hg⟩ := M.patchCoord_surjective side i (a+1)
  obtain ⟨x,hx⟩ := (M.dilationEquiv r hr).surjective (g*h⁻¹)
  change M.dilate r x = g*h⁻¹ at hx
  change M.patchCoord side g i = a+1 at hg
  intro he
  have he' := M.eval_facePolynomial side i a r h x.coord
  rw [he,map_zero] at he'
  change (0:ℝ) = M.patchCoord side (M.dilate r x * h) i - a at he'
  rw [hx,inv_mul_cancel_right,hg] at he'
  linarith

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace NilpotentActions

theorem allIntervals_frontier {E ι : Type*} [TopologicalSpace E] [Finite ι]
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) {x : E}
    (hx : x ∈ frontier {y | ∀ i, f i y ∈ Set.Ico (0:ℝ) 1}) :
    (∀ i, f i x ∈ Set.Icc (0:ℝ) 1) ∧ ∃ i, f i x = 0 ∨ f i x = 1 := by
  have hcl (i : ι) : f i x ∈ Set.Icc (0:ℝ) 1 :=
    closure_minimal (s := {y | ∀ j, f j y ∈ Set.Ico (0:ℝ) 1}) (t := f i ⁻¹' Set.Icc (0:ℝ) 1)
      (fun y hy => Set.Ico_subset_Icc_self (hy i)) (isClosed_Icc.preimage (hf i)) hx.1
  refine ⟨hcl,?_⟩
  by_contra! hn
  have ho : IsOpen (⋂ i, f i ⁻¹' Set.Ioo (0:ℝ) 1) :=
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hf i)
  apply hx.2
  refine interior_maximal (s := {y | ∀ j, f j y ∈ Set.Ico (0:ℝ) 1}) ?_ ho ?_
  · exact fun y hy i => Set.Ioo_subset_Ico_self (Set.mem_iInter.mp hy i)
  · exact Set.mem_iInter.mpr fun i => ⟨lt_of_le_of_ne (hcl i).1 (hn i).1.symm,
      lt_of_le_of_ne (hcl i).2 (hn i).2⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def faceWindow (side : ProductTileSide) (r : ℝ) (h : M.Point ℝ) : Set (M.Index → ℝ) :=
  {x | ∀ i, M.patchCoord side (M.dilate r ⟨x⟩ * h) i ∈ Set.Ico (0:ℝ) 1}

def patchWindow (side : ProductTileSide) (r : ℝ) (h : M.Point ℝ) : Set (M.Index → ℝ) :=
  M.faceWindow side 1 1 ∩ M.faceWindow side r h

abbrev FaceLabel := Bool × Bool × M.PatchAxis

def boundaryPolynomial (side : ProductTileSide) (r : ℝ) (h : M.Point ℝ) (j : M.FaceLabel) :=
  M.facePolynomial side j.2.2 (if j.2.1 then 1 else 0)
    (if j.1 then r else 1) (if j.1 then h else 1)

theorem continuous_patchCoord (side : ProductTileSide) (r : ℝ) (h : M.Point ℝ) (i : M.PatchAxis) :
    Continuous fun x : M.Index → ℝ => M.patchCoord side (M.dilate r ⟨x⟩ * h) i := by
  simpa only [M.eval_facePolynomial,sub_zero] using
    (M.facePolynomial side i 0 r h).continuous_eval

theorem faceWindow_frontier (side : ProductTileSide) (r : ℝ) (h : M.Point ℝ)
    {x : M.Index → ℝ} (hx : x ∈ frontier (M.faceWindow side r h)) :
    ∃ a : Bool, ∃ i : M.PatchAxis, eval x (M.facePolynomial side i (if a then 1 else 0) r h) = 0 := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  obtain ⟨i,hi⟩ := (allIntervals_frontier _ (M.continuous_patchCoord side r h) hx).2
  rcases hi with h₀|h₁
  · exact ⟨false,i,(M.eval_facePolynomial side i 0 r h x).trans (sub_eq_zero.mpr h₀)⟩
  · exact ⟨true,i,(M.eval_facePolynomial side i 1 r h x).trans (sub_eq_zero.mpr h₁)⟩

theorem patchFaceCover (side : ProductTileSide) {r : ℝ} (hr : 0 < r) (h : M.Point ℝ) :
    (∀ j, M.boundaryPolynomial side r h j ≠ 0 ∧
      (M.boundaryPolynomial side r h j).totalDegree ≤ M.faceDegree side) ∧
    ∀ x ∈ frontier (M.patchWindow side r h), ∃ j, eval x (M.boundaryPolynomial side r h j) = 0 := by
  constructor
  · intro j
    exact ⟨M.facePolynomial_ne _ _ _ (by split <;> positivity) _,M.facePolynomial_degree _ _ _ _ _⟩
  intro x hx
  rcases frontier_inter_subset (M.faceWindow side 1 1) (M.faceWindow side r h) hx with ha|hb
  · obtain ⟨a,i,he⟩ := M.faceWindow_frontier _ _ _ ha.1
    exact ⟨(false,a,i),he⟩
  · obtain ⟨a,i,he⟩ := M.faceWindow_frontier _ _ _ hb.2
    exact ⟨(true,a,i),he⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def normalizedAt (s : ℕ) (a g : M.Point ℝ) : M.Index → ℝ :=
  (M.dilate (s:ℝ)⁻¹ (g * a⁻¹)).coord

def realAnchor (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :=
  M.latticeReal (M.productTileAnchor side s i)

theorem normalize_transition {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (a b g : M.Point ℝ) :
    M.dilate ((s:ℝ)/t) ⟨M.normalizedAt s a g⟩ * M.dilate (t:ℝ)⁻¹ (a*b⁻¹) =
      (⟨M.normalizedAt t b g⟩ : M.Point ℝ) := by
  rw [← M.scaledChart_transition_identity (by positivity : (t:ℝ) ≠ 0)]
  change M.dilate (t:ℝ)⁻¹ (M.dilate (s:ℝ) (M.dilate (s:ℝ)⁻¹ (g*a⁻¹))*a*b⁻¹) = _
  rw [M.dilate_comp,mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0),M.dilate_one,inv_mul_cancel_right]
  rfl

theorem dilate_patchSlice (side : ProductTileSide) (t z x : ℝ) (u : M.Vertical (R := ℝ)) :
    M.dilate t (M.patchSlice side (z,x,u)) =
      M.patchSlice side (t*z,t*x,M.verticalDilation t u) := by
  cases side with
  | P =>
    change M.dilate t (M.product (M.product (M.yAxis (-x-z)) (M.xAxis x)) u.val) =
      M.yAxis (-(t*x)-t*z)*M.xAxis (t*x)*M.dilate t u.val
    rw [M.dilate_product,M.dilate_product,M.dilate_coordinateAxis t _ M.yIndex M.yWeight,
      M.dilate_coordinateAxis t _ M.xIndex M.xWeight,mul_sub,mul_neg]
    rfl
  | S =>
    change M.dilate t (M.product (M.product (M.xAxis (-x-z)) (M.yAxis x)) u.val) =
      M.xAxis (-(t*x)-t*z)*M.yAxis (t*x)*M.dilate t u.val
    rw [M.dilate_product,M.dilate_product,M.dilate_coordinateAxis t _ M.xIndex M.xWeight,
      M.dilate_coordinateAxis t _ M.yIndex M.yWeight,mul_sub,mul_neg]
    rfl

theorem normalize_tile (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (r : M.IncidenceRow) (z : ℤ) :
    let u := (M.tileRecenter side (M.productTileAnchor side s i) r).2
    M.normalizedAt s (M.realAnchor side s i) (M.matrixPoint side (r,z)) =
      (M.patchSlice side ((s:ℝ)⁻¹*((z-i.col*s:ℤ):ℝ),(s:ℝ)⁻¹*((r.1-i.row*s:ℤ):ℝ),
        M.scaledVerticalGrid s u)).coord := by
  intro u
  let φ := Int.castRingHom ℝ
  change (M.dilate (s:ℝ)⁻¹ (M.coefficientHom φ (M.productTilePoint side (r,z)) *
    (M.coefficientHom φ (M.productTileAnchor side s i))⁻¹)).coord = _
  rw [← map_inv,← map_mul,M.productTilePoint_recenter]
  have he : M.tileBaseAnchor side (r.1-i.row*s) (z-i.col*s) * u.val =
      M.patchSlice side (z-i.col*s,r.1-i.row*s,u) := by cases side <;> rfl
  rw [he,M.patchSlice_natural,M.dilate_patchSlice]
  rfl

theorem patchSlice_window (side : ProductTileSide) (z x : ℝ) (u : M.Vertical (R := ℝ)) :
    (M.patchSlice side (z,x,u)).coord ∈ M.faceWindow side 1 1 ↔
      (x ∈ Set.Ico (0:ℝ) 1 ∧ ∀ i, u.val.coord i ∈ Set.Ico (0:ℝ) 1) ∧ z ∈ Set.Ico (0:ℝ) 1 := by
  change (∀ i, M.patchCoord side (M.dilate 1 (M.patchSlice side (z,x,u)) * 1) i ∈ _) ↔ _
  rw [M.dilate_one,mul_one]
  constructor
  · intro h
    refine ⟨⟨?_,fun i => ?_⟩,?_⟩
    · simpa only [M.patchCoord_slice] using h (some none)
    · by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
      · simpa only [M.patchCoord_slice] using h (some (some ⟨i,hi⟩))
      have hu : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) :=
        congrArg Multiplicative.toAdd u.property
      have hz : u.val.coord i = 0 := by
        simp only [not_and_or,not_not] at hi
        rcases hi with rfl|rfl
        · exact congrArg Prod.fst hu
        · exact congrArg Prod.snd hu
      simpa [hz] using (show (0:ℝ) ∈ Set.Ico 0 1 by simp)
    · simpa only [M.patchCoord_slice] using h none
  · rintro ⟨⟨hx,hu⟩,hz⟩ i
    rw [M.patchCoord_slice]
    rcases i with _ | (_ | i)
    · exact hz
    · exact hx
    · exact hu _

private theorem tileInterval_scaled {s : ℕ} (hs : 0 < s) (z j : ℤ) :
    (s:ℝ)⁻¹*((z-j*s:ℤ):ℝ) ∈ Set.Ico (0:ℝ) 1 ↔ z ∈ tileInterval s j := by
  have hp : 0 < (s:ℝ) := by positivity
  rw [Set.mem_Ico,← div_eq_inv_mul,le_div_iff₀ hp,div_lt_iff₀ hp,zero_mul,one_mul,
    ← tileInterval_offset,mem_Ico]
  norm_cast

theorem mem_baseWindow (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (p : M.MatrixEntry) :
    M.normalizedAt s (M.realAnchor side s i) (M.matrixPoint side p) ∈ M.faceWindow side 1 1 ↔
      p ∈ M.productTile side s i := by
  obtain ⟨r,z⟩ := p
  rw [M.normalize_tile,M.patchSlice_window,tileInterval_scaled hs,tileInterval_scaled hs,
    M.mem_productTile_iff_cube side hs]

def patchShift (side : ProductTileSide) (s t : ℕ) (i j : M.ProductTileIndex) :=
  M.dilate (t:ℝ)⁻¹ (M.realAnchor side s i * (M.realAnchor side t j)⁻¹)

theorem mem_patchWindow (side : ProductTileSide) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (i j : M.ProductTileIndex) (p : M.MatrixEntry) :
    M.normalizedAt s (M.realAnchor side s i) (M.matrixPoint side p) ∈
      M.patchWindow side ((s:ℝ)/t) (M.patchShift side s t i j) ↔
      p ∈ M.productTile side s i ∩ M.productTile side t j := by
  rw [patchWindow,Set.mem_inter_iff,M.mem_baseWindow side hs,mem_inter]
  apply and_congr_right
  intro _
  rw [← M.mem_baseWindow side ht j p]
  simp only [faceWindow,Set.mem_setOf_eq,patchShift,M.normalize_transition hs ht,M.dilate_one,mul_one]

end NilpotentActions.GradedModel
end

/-! Half-open lattice rectangles in the normalized coordinates of a size-s tile. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

/-- Dilation by 1/s gives the lower corner. Each edge is one dilated lattice step. -/
def patchGrid (s : ℕ) (g : M.Point ℤ) : Set (M.Index → ℝ) :=
  let a := (M.dilate (s:ℝ)⁻¹ (M.latticeReal g)).coord
  Set.pi Set.univ (fun i => Set.Ico (a i) (a i + ((s:ℝ)⁻¹)^M.weight i))

theorem mem_patchGrid {s : ℕ} {g : M.Point ℤ} {x : M.Index → ℝ} :
    x ∈ M.patchGrid s g ↔ ∀ i, ((s:ℝ)⁻¹)^M.weight i * g.coord i ≤ x i ∧
      x i < ((s:ℝ)⁻¹)^M.weight i * g.coord i + ((s:ℝ)⁻¹)^M.weight i :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

theorem measurableSet_patchGrid (s : ℕ) (g : M.Point ℤ) : MeasurableSet (M.patchGrid s g) := by
  let _ := M.finiteIndex
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

theorem patchGrid_floor {s : ℕ} (hs : 1 ≤ s) (g : M.Point ℤ) {x : M.Index → ℝ}
    (hx : x ∈ M.patchGrid s g) (i : M.Index) :
    ⌊x i / ((s:ℝ)⁻¹)^M.weight i⌋ = g.coord i := by
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hp : 0 < ((s:ℝ)⁻¹)^M.weight i := by positivity
  obtain ⟨hl,hu⟩ := M.mem_patchGrid.mp hx i
  refine Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩
  · rwa [mul_comm]
  · rwa [add_mul,one_mul,mul_comm]

theorem patchGrid_pairwise {s : ℕ} (hs : 1 ≤ s) :
    Pairwise (fun g h => Disjoint (M.patchGrid s g) (M.patchGrid s h)) := by
  intro g h hne
  refine Set.disjoint_left.mpr fun x hx hy => hne ?_
  ext i
  exact (M.patchGrid_floor hs g hx i).symm.trans (M.patchGrid_floor hs h hy i)

theorem patchGrid_pairwiseDisjoint {s : ℕ} (hs : 1 ≤ s) (S : Set (M.Point ℤ)) :
    S.PairwiseDisjoint (M.patchGrid s) :=
  fun _ _ _ _ h => M.patchGrid_pairwise hs h

theorem patchGrid_volume (s : ℕ) (g : M.Point ℤ) :
    letI := M.finiteIndex
    volume (M.patchGrid s g) = ENNReal.ofReal (((s:ℝ)^M.homogeneousDimension)⁻¹) := by
  let _ := M.finiteIndex
  unfold patchGrid
  rw [Real.volume_pi_Ico]
  simp only [add_sub_cancel_left]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),Finset.prod_pow_eq_pow_sum,
    inv_pow,homogeneousDimension]

theorem patchGrid_norm_sub {s : ℕ} (hs : 1 ≤ s) (g : M.Point ℤ) {x : M.Index → ℝ}
    (hx : x ∈ M.patchGrid s g) :
    letI := M.finiteIndex
    ‖x - (M.dilate (s:ℝ)⁻¹ (M.latticeReal g)).coord‖ ≤ (s:ℝ)⁻¹ := by
  let _ := M.finiteIndex
  have hs₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let a := (M.dilate (s:ℝ)⁻¹ (M.latticeReal g)).coord
  obtain ⟨hl,hu⟩ := hx i (Set.mem_univ i)
  change |x i - a i| ≤ (s:ℝ)⁻¹
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  have hp : ((s:ℝ)⁻¹)^M.weight i ≤ (s:ℝ)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (zero_lt_one.trans_le hs₁) (le_self_pow₀ hs₁ (M.positive i).ne')
  exact (sub_le_iff_le_add.mpr (by rw [add_comm]; exact hu.le :
    x i ≤ ((s:ℝ)⁻¹)^M.weight i + a i)).trans hp

theorem patchGrid_union_volume {s : ℕ} (hs : 1 ≤ s) (S : Finset (M.Point ℤ)) :
    letI := M.finiteIndex
    volume (⋃ g ∈ S, M.patchGrid s g) =
      ENNReal.ofReal ((S.card:ℝ) * ((s:ℝ)^M.homogeneousDimension)⁻¹) := by
  let _ := M.finiteIndex
  have hd := M.patchGrid_pairwiseDisjoint hs (S : Set (M.Point ℤ))
  have hm (g) (_ : g ∈ S) := M.measurableSet_patchGrid s g
  rw [measure_biUnion_finset hd hm]
  simp only [M.patchGrid_volume,sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem gauge_norm_small {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (g : M.Point ℝ) (hg : M.gauge g ≤ A*ε) :
    letI := M.finiteIndex
    ‖g.coord‖ ≤ A^d*ε := by
  let := M.finiteIndex
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine ((M.gauge_le_iff _ (by positivity : 0 ≤ A*ε)).mp hg i).trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ hA (M.bound i))
    (by simpa only [pow_one] using pow_le_pow_of_le_one hε hε' (M.positive i))
    (by positivity) (by positivity)

/-- In normalized coordinates, a small displacement of the group point
moves each coordinate by at most a uniform multiple of the scale ratio. -/
theorem gaugeDist_norm_small {A : ℝ} (hA : 1 ≤ A) :
    letI := M.finiteIndex
    ∃ C ≥ (1:ℝ), ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ g y : M.Point ℝ,
      M.gauge y ≤ A → M.gaugeDist g y ≤ A*ε → ‖g.coord-y.coord‖ ≤ C*ε := by
  let := M.finiteIndex
  obtain ⟨K,hK⟩ := M.realRightTranslation_lipschitz (A^d)
  refine ⟨max 1 ((K:ℝ)*A^d),le_max_left _ _,?_⟩
  intro ε hε hε' g y hy hg
  have hY : ‖y.coord‖ ≤ A^d := by
    simpa using M.gauge_norm_small hA zero_le_one le_rfl y (by simpa using hy)
  let u := g*y⁻¹
  have hu := M.gauge_norm_small hA hε hε' u hg
  have hu' : ‖u.coord‖ ≤ A^d := hu.trans (mul_le_of_le_one_right (by positivity) hε')
  have h := (hK y hY).dist_le_mul _ (mem_closedBall_zero_iff.mpr hu') 0
    (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity))
  have he : M.realRightTranslation y u.coord = g.coord :=
    congrArg Point.coord (inv_mul_cancel_right g y)
  have hz : M.realRightTranslation y 0 = y.coord := congrArg Point.coord (one_mul y)
  rw [he,hz,dist_eq_norm,dist_zero_right] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hu (NNReal.coe_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε

theorem normalizedAt_dist {s : ℕ} (hs : 0 < s) (a g y : M.Point ℝ) :
    M.gaugeDist ⟨M.normalizedAt s a g⟩ ⟨M.normalizedAt s a y⟩ =
      (s:ℝ)⁻¹ * M.gaugeDist g y := by
  change M.gauge (M.dilationHom (s:ℝ)⁻¹ (g*a⁻¹)*(M.dilationHom (s:ℝ)⁻¹ (y*a⁻¹))⁻¹) = _
  rw [← map_inv,← map_mul]
  change M.gauge (M.dilate (s:ℝ)⁻¹ _) = _
  rw [M.gauge_dilate (by positivity : 0 < (s:ℝ)⁻¹)]
  exact congrArg ((s:ℝ)⁻¹ * ·) (M.gaugeDist_mul_right g y a⁻¹)

end NilpotentActions.GradedModel
end

/-! The normalized tile and its closure have the same gauge bound,
uniformly in the coarser tile used to form the patch. -/

noncomputable section
open Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem patchSlice_gauge (side : ProductTileSide) {z x : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (u : M.Vertical (R := ℝ)) (hu : M.gauge u.val ≤ 1) :
    M.gauge (M.patchSlice side (z,x,u)) ≤ M.productTileRadius := by
  have h : |-x-z| + |x| ≤ 3 := by
    rw [abs_of_nonpos (show -x-z ≤ 0 by linarith [hx.1,hz.1]),abs_of_nonneg hx.1]
    linarith [hx.2,hz.2]
  have hC := zero_le_one.trans M.one_le_gaugeConstant
  have haxis (i j : M.Index) (hi : M.weight i = 1) (hj : M.weight j = 1) :
      M.gauge (M.coordinateAxis i (-x-z) * M.coordinateAxis j x * u.val) ≤ M.productTileRadius := by
    refine (M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hu) hC)
    refine (M.gauge_mul _ _).trans ?_
    rw [M.gauge_coordinateAxis i hi,M.gauge_coordinateAxis j hj]
    exact mul_le_mul_of_nonneg_left h hC
  cases side with
  | P => exact haxis _ _ M.yWeight M.xWeight
  | S => exact haxis _ _ M.xWeight M.yWeight

variable [M.AxisLaws]

theorem faceWindow_gauge (side : ProductTileSide) (g : M.Point ℝ)
    (hg : g.coord ∈ closure (M.faceWindow side 1 1)) :
    M.gauge g ≤ M.productTileRadius := by
  have hcoord (i : M.PatchAxis) : M.patchCoord side g i ∈ Set.Icc (0:ℝ) 1 := by
    let f (x : M.Index → ℝ) := M.patchCoord side (M.dilate 1 ⟨x⟩ * 1) i
    have hc : f g.coord ∈ Set.Icc (0:ℝ) 1 :=
      closure_minimal (s := M.faceWindow side 1 1) (t := f ⁻¹' Set.Icc (0:ℝ) 1)
        (fun _ hx => Set.Ico_subset_Icc_self (hx i))
        (isClosed_Icc.preimage (M.continuous_patchCoord side 1 1 i)) hg
    simpa only [f,M.dilate_one,mul_one] using hc
  obtain ⟨⟨z,x,u⟩,rfl⟩ := (M.patchSlice (R := ℝ) side).surjective g
  simp only [M.patchCoord_slice] at hcoord
  refine M.patchSlice_gauge side (z := z) (x := x) (hcoord none) (hcoord (some none)) u ?_
  apply (M.gauge_le_iff _ zero_le_one).mpr
  intro i
  rw [one_pow]
  have hu : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) := congrArg toAdd u.property
  by_cases hix : i = M.xIndex
  · rw [hix, (show u.val.coord M.xIndex = 0 from congrArg Prod.fst hu),abs_zero]
    exact zero_le_one
  by_cases hiy : i = M.yIndex
  · rw [hiy, (show u.val.coord M.yIndex = 0 from congrArg Prod.snd hu),abs_zero]
    exact zero_le_one
  have hv : u.val.coord i ∈ Set.Icc (0:ℝ) 1 := hcoord (some (some ⟨i,hix,hiy⟩))
  rw [abs_of_nonneg hv.1]
  exact hv.2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The witness lies on the real boundary, in the normalized chart of the
finer of the two intersecting tiles. Only g is required to be a lattice point. -/
def nearPatch (side : ProductTileSide) (s : ℕ) (a : M.Point ℤ) (r : ℝ) (h : M.Point ℝ)
    (D : ℝ) (g : M.Point ℤ) : Prop :=
  ∃ y : M.Point ℝ, M.normalizedAt s (M.latticeReal a) y ∈ frontier (M.patchWindow side r h) ∧
    M.gaugeDist (M.latticeReal g) y ≤ D

omit [M.AxisLaws] in
theorem patchGrid_normalized {s : ℕ} (hs : 1 ≤ s) (a g : M.Point ℤ)
    {x : M.Index → ℝ} (hx : x ∈ M.patchGrid s (g*a⁻¹)) :
    letI := M.finiteIndex
    ‖x - M.normalizedAt s (M.latticeReal a) (M.latticeReal g)‖ ≤ (s:ℝ)⁻¹ := by
  let := M.finiteIndex
  have he : M.latticeReal (g*a⁻¹) = M.latticeReal g * (M.latticeReal a)⁻¹ := by
    change M.coefficientHom (Int.castRingHom ℝ) _ = _
    rw [map_mul,map_inv]
    rfl
  simpa only [he,normalizedAt] using M.patchGrid_norm_sub hs _ hx

theorem patchGrid_faceCover (side : ProductTileSide) (D : ℝ) :
    letI := M.finiteIndex
    ∃ R ≥ (1:ℝ), ∃ A ≥ (1:ℝ), ∀ {t : ℝ} {s : ℕ}, 1 ≤ t → t ≤ (s:ℝ) →
      ∀ (a : M.Point ℤ) {r : ℝ}, 0 < r → ∀ (h : M.Point ℝ) (g : M.Point ℤ),
      M.nearPatch side s a r h (D*t) g → ∀ x ∈ M.patchGrid s (g*a⁻¹),
      ‖x‖ ≤ R ∧ ∃ j y, eval y (M.boundaryPolynomial side r h j) = 0 ∧ ‖x-y‖ ≤ A*t/(s:ℝ) := by
  let := M.finiteIndex
  let B := max (max 1 M.productTileRadius) D
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨C,hC,hclose⟩ := M.gaugeDist_norm_small hB
  refine ⟨1+C+B^d,by linarith [show 0 ≤ B^d by positivity],1+C,by linarith,?_⟩
  intro t s ht hts a r hr h g hn x hx
  obtain ⟨y,hy,hd⟩ := hn
  let Y : M.Point ℝ := ⟨M.normalizedAt s (M.latticeReal a) y⟩
  let G : M.Point ℝ := ⟨M.normalizedAt s (M.latticeReal a) (M.latticeReal g)⟩
  have hs : 1 ≤ s := by exact_mod_cast ht.trans hts
  have hs' : 0 < (s:ℝ) := by positivity
  have ht' : 0 < t := by positivity
  have hy' : M.gauge Y ≤ B :=
    (M.faceWindow_gauge side Y (closure_mono Set.inter_subset_left hy.1)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have he := (div_le_one hs').mpr hts
  have hg : M.gaugeDist G Y ≤ B*(t/s) := by
    dsimp only [G,Y]
    rw [M.normalizedAt_dist hs,← mul_div_assoc,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hd.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le)) (by positivity)
  have hxy : ‖x-Y.coord‖ ≤ (1+C)*(t/s) := by
    rw [add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub x G.coord Y.coord).trans
      (add_le_add ((M.patchGrid_normalized hs a g hx).trans ?_)
        (hclose (by positivity) he G Y hy' hg))
    rw [← one_div]
    exact div_le_div_of_nonneg_right ht hs'.le
  obtain ⟨j,hj⟩ := (M.patchFaceCover side hr h).2 _ hy
  refine ⟨?_,j,Y.coord,hj,by rwa [mul_div_assoc]⟩
  have hY : ‖Y.coord‖ ≤ B^d := by
    simpa using M.gauge_norm_small hB zero_le_one le_rfl Y (by simpa using hy')
  exact (norm_le_norm_sub_add x Y.coord).trans
    (add_le_add (hxy.trans (mul_le_of_le_one_right (by positivity) he)) hY)

end NilpotentActions.GradedModel
end

noncomputable section
open scoped Classical
namespace NilpotentActions.GradedModel

private theorem crossing_witness {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (S : Set E) (hS : IsPreconnected S) (f : E → F) (hf : Continuous f)
    (U : Set F) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hpx : f x ∈ U) (hpy : f y ∉ U) : ∃ z ∈ S, f z ∈ frontier U := by
  by_contra h
  have hin (z) (hz : z ∈ S) (hc : f z ∈ closure U) : f z ∈ interior U := by
    by_contra hn
    exact h ⟨z,hz,hc,hn⟩
  have hcov : S ⊆ (f ⁻¹' interior U) ∪ (f ⁻¹' (closure U)ᶜ) := by
    intro z hz
    by_cases hc : f z ∈ closure U
    · exact Or.inl (hin z hz hc)
    · exact Or.inr hc
  have hnot : f y ∉ closure U := fun hc => hpy (interior_subset (hin y hy hc))
  obtain ⟨z,_,hi,hc⟩ := hS _ _ (isOpen_interior.preimage hf)
    (isClosed_closure.isOpen_compl.preimage hf) hcov
    ⟨x,hx,hin x hx (subset_closure hpx)⟩ ⟨y,hy,hnot⟩
  exact (show f z ∉ closure U from hc) (subset_closure (interior_subset hi))

variable {d : ℕ} (M : GradedModel d)

theorem gaugeBox_convex {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ {x : M.Index → ℝ | M.gauge ⟨x⟩ ≤ r} := by
  intro x hx y hy a b ha hb hab
  apply (M.gauge_le_iff _ hr).mpr
  intro i
  have hu : |x i| ≤ r ^ M.weight i := (M.gauge_le_iff ⟨x⟩ hr).mp hx i
  have hv : |y i| ≤ r ^ M.weight i := (M.gauge_le_iff ⟨y⟩ hr).mp hy i
  change |a * x i + b * y i| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq ?_
  rw [← add_mul,hab,one_mul]

variable [M.ProductLaws]

theorem continuous_patchRecenter (s : ℕ) (a b : M.Point ℝ) :
    Continuous fun z : M.Index → ℝ => M.normalizedAt s a ((⟨z⟩ : M.Point ℝ)*b) := by
  apply continuous_pi
  intro i
  let k := b*a⁻¹
  have hpair : Continuous (fun z : M.Index → ℝ => Sum.elim z k.coord) := by
    apply continuous_pi
    rintro (j | j)
    · exact continuous_apply j
    · exact continuous_const
  have h : Continuous (fun z : M.Index → ℝ => ((⟨z⟩ : M.Point ℝ)*k).coord i) := by
    change Continuous (fun z : M.Index → ℝ => z i+k.coord i+
      (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim z k.coord))
    have hcorr : Continuous fun z : M.Index → ℝ =>
        (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim z k.coord) := by
      simpa only [Function.comp_def,MvPolynomial.eval_map] using
        (MvPolynomial.map (Int.castRingHom ℝ) (M.correction i)).continuous_eval.comp hpair
    exact ((continuous_apply i).add continuous_const).add hcorr
  simp only [normalizedAt,dilate,mul_assoc]
  exact continuous_const.mul h

/-- If two points of a tile of scale t lie on opposite sides of a patch,
the patch boundary comes within the tile diameter of the first point.
The gauge ball around the anchor is convex in coordinates relative to the anchor. -/
theorem patchCrossing [M.AxisLaws] (side : ProductTileSide) {s t u : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (i j b : M.ProductTileIndex)
    {p q : M.MatrixEntry}
    (hp : p ∈ M.productTile side t b) (hq : q ∈ M.productTile side t b)
    (hpin : p ∈ M.productTile side s i ∩ M.productTile side u j)
    (hqout : q ∉ M.productTile side s i ∩ M.productTile side u j) :
    M.nearPatch side s (M.productTileAnchor side s i) ((s:ℝ)/u)
      (M.patchShift side s u i j) (M.productTileDiameter*t) (M.productTilePoint side p) := by
  let a := M.realAnchor side s i
  let c := M.realAnchor side t b
  let Z := {x : M.Index → ℝ | M.gauge ⟨x⟩ ≤ M.productTileRadius*t}
  let P := M.patchWindow side ((s:ℝ)/u) (M.patchShift side s u i j)
  let f := fun x : M.Index → ℝ => M.normalizedAt s a ((⟨x⟩ : M.Point ℝ)*c)
  let z := fun w : M.MatrixEntry => (M.matrixPoint side w*c⁻¹).coord
  have hz (w) (hw : w ∈ M.productTile side t b) : z w ∈ Z :=
    M.productTile_point_bound side ht b hw
  have he (w) : f (z w) ∈ P ↔ w ∈ M.productTile side s i ∩ M.productTile side u j := by
    change M.normalizedAt s a ((M.matrixPoint side w*c⁻¹)*c) ∈ P ↔ _
    rw [inv_mul_cancel_right]
    exact M.mem_patchWindow side hs hu i j w
  have hR : 0 ≤ M.productTileRadius*t := mul_nonneg M.productTileRadius_nonneg (Nat.cast_nonneg _)
  have hZ : IsPreconnected Z := (M.gaugeBox_convex hR).isPreconnected
  obtain ⟨x,hx,hfx⟩ := crossing_witness Z hZ f (M.continuous_patchRecenter s a c) P (hz p hp)
    (hz q hq) ((he p).mpr hpin) (fun h => hqout ((he q).mp h))
  let w := (⟨x⟩ : M.Point ℝ)*c
  refine ⟨w,hfx,?_⟩
  have hw : M.gaugeDist w c ≤ M.productTileRadius*t := by
    unfold gaugeDist w
    rw [mul_inv_cancel_right]
    exact hx
  change M.gaugeDist (M.matrixPoint side p) w ≤ _
  refine (M.gaugeDist_triangle _ c _).trans ?_
  rw [M.gaugeDist_symm c,productTileDiameter,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (M.productTile_point_bound side ht b hp) hw)
    (zero_le_one.trans M.one_le_gaugeConstant)

end NilpotentActions.GradedModel
end

/-! Sum a uniform family of polynomial tube bounds and count the
disjoint half-open rectangles they cover. -/

noncomputable section
open MeasureTheory Finset Metric
open scoped Classical ENNReal

namespace NilpotentActions.GradedModel

/-- The volume constant depends on the dimension, number of faces, degree
and enclosing cube. For large radii the cube itself gives the estimate. -/
theorem patchTubeFamily (σ : Type*) (ι : Type*) [Fintype σ] [Fintype ι] {M₀ : ℕ} (hM : 1 ≤ M₀)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ (P : ι → MvPolynomial σ ℝ), (∀ i, P i ≠ 0) →
      (∀ i, (P i).totalDegree ≤ M₀) → ∀ {ε : ℝ}, 0 < ε →
      volume (⋃ i, polynomialTubeSet R (P i) ε) ≤
        ENNReal.ofReal (C * ε^(1/(M₀:ℝ))) := by
  obtain ⟨L,hL,h⟩ := polynomialTube σ hM (zero_le_one.trans hR)
  let B := closedBall (0 : σ → ℝ) R
  let V := (volume B).toReal
  let C := max ((Fintype.card ι:ℝ)*L) (V+1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC : 0 < C := (show 0 < V+1 by positivity).trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro P hp hd ε hε
  rcases le_or_gt ε 1 with hε' | hε'
  · calc
      _ ≤ ∑ i, volume (polynomialTubeSet R (P i) ε) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : ι, ENNReal.ofReal (L * ε^(1/(M₀:ℝ))) :=
        sum_le_sum fun i _ => h _ (hp i) (hd i) hε hε'
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity),← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hB : volume B = ENNReal.ofReal V :=
      (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
    have hsub : (⋃ i, polynomialTubeSet R (P i) ε) ⊆ B := by
      intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact mem_closedBall_zero_iff.mpr hi.1
    have hVC : V ≤ C := (show V ≤ V+1 by linarith).trans (le_max_right _ _)
    refine (measure_mono hsub).trans (hB.trans_le (ENNReal.ofReal_le_ofReal ?_))
    exact hVC.trans (le_mul_of_one_le_right hC.le
      (Real.one_le_rpow hε'.le (by positivity)))

variable {d : ℕ} (M : GradedModel d)

/-- Each lattice point contributes volume s^(-q). The bound is simultaneous
in t, s, the coefficients of all the faces, and the finite point set W. -/
theorem patchGrid_tube_count (ι : Type*) [Fintype ι] {M₀ : ℕ} (hM : 1 ≤ M₀)
    {R A : ℝ} (hR : 1 ≤ R) (hA : 1 ≤ A) :
    letI := M.finiteIndex
    ∃ C > (0:ℝ), ∀ {t : ℝ} {s : ℕ}, 1 ≤ t → t ≤ (s:ℝ) →
      ∀ P : ι → MvPolynomial M.Index ℝ, (∀ i, P i ≠ 0) →
      (∀ i, (P i).totalDegree ≤ M₀) → ∀ W : Finset (M.Point ℤ),
      (∀ g ∈ W, ∀ x ∈ M.patchGrid s g, ‖x‖ ≤ R ∧
        ∃ i y, MvPolynomial.eval y (P i) = 0 ∧ ‖x-y‖ ≤ A*t/(s:ℝ)) →
      (W.card:ℝ) ≤ C*(t/(s:ℝ))^(1/(M₀:ℝ))*(s:ℝ)^M.homogeneousDimension := by
  let _ := M.finiteIndex
  obtain ⟨L,hL,h⟩ := patchTubeFamily M.Index ι hM hR
  let α := 1/(M₀:ℝ)
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨L*A^α,by positivity,?_⟩
  intro t s ht hts P hp hd W hW
  have ht₀ := zero_lt_one.trans_le ht
  have hs₀ := ht₀.trans_le hts
  have hs : 1 ≤ s := by exact_mod_cast ht.trans hts
  let ε := A*t/(s:ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have hsub : (⋃ g ∈ W, M.patchGrid s g) ⊆ ⋃ i, polynomialTubeSet R (P i) ε := by
    intro x hx
    obtain ⟨g,hg,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hn,i,y,hy,he⟩ := hW g hg x hx
    exact Set.mem_iUnion.mpr ⟨i,hn,y,hy,he⟩
  have hv := (measure_mono hsub).trans (h P hp hd hε)
  rw [M.patchGrid_union_volume hs W,ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hv
  have he : ε^α = A^α*(t/(s:ℝ))^α := by
    unfold ε
    rw [mul_div_assoc,Real.mul_rpow hA₀.le (by positivity)]
  change (W.card:ℝ) ≤ L*A^α*(t/(s:ℝ))^α*(s:ℝ)^M.homogeneousDimension
  rw [mul_assoc L,← he]
  exact hv

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Counting measure of an arbitrary finite set in a boundary neighborhood.
The coefficient and exponent are independent of the two tile anchors. -/
theorem patchBoundary_points (side : ProductTileSide) (D : ℝ) :
    ∃ C > (0:ℝ), ∀ {t : ℝ} {s : ℕ}, 1 ≤ t → t ≤ (s:ℝ) →
      ∀ (a : M.Point ℤ) {r : ℝ}, 0 < r → ∀ (h : M.Point ℝ) (W : Finset M.MatrixEntry),
      (∀ p ∈ W, M.nearPatch side s a r h (D*t) (M.productTilePoint side p)) →
      (W.card:ℝ) ≤ C*(t/s)^(1/(M.faceDegree side:ℝ))*(s:ℝ)^M.homogeneousDimension := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  obtain ⟨R,hR,A,hA,hcover⟩ := M.patchGrid_faceCover side D
  obtain ⟨C,hC,hcount⟩ := M.patchGrid_tube_count M.FaceLabel (M.faceDegree_pos side) hR hA
  refine ⟨C,hC,?_⟩
  intro t s ht hts a r hr h W hW
  let e := ((M.productTilePoint side).trans (Equiv.mulRight a⁻¹)).toEmbedding
  have hf := (M.patchFaceCover side hr h).1
  rw [← card_map (f := e) (s := W)]
  refine hcount ht hts (M.boundaryPolynomial side r h) (fun i => (hf i).1)
    (fun i => (hf i).2) _ ?_
  intro g hg
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hg
  exact hcover ht hts a hr h _ (hW p hp)

/-- The only requirements on each chart are the diameter bound and a
point within the given enlargement distance of the boundary. -/
theorem patchBoundary (side : ProductTileSide) (B D : ℝ) :
    ∃ C > (0:ℝ), ∀ {t : ℝ} {s : ℕ}, 1 ≤ t → t ≤ (s:ℝ) →
      ∀ (a : M.Point ℤ) {r : ℝ}, 0 < r → ∀ (h : M.Point ℝ) {ι : Type*}
      (S : Finset ι) (W : ι → Finset M.MatrixEntry),
      (S : Set ι).PairwiseDisjoint W →
      (∀ i ∈ S, ∀ p ∈ W i, ∀ q ∈ W i,
        M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ B*t) →
      (∀ i ∈ S, ∃ q ∈ W i, M.nearPatch side s a r h (D*t) (M.productTilePoint side q)) →
      (∑ i ∈ S, ((W i).card:ℝ)) ≤
        C*(t/s)^(1/(M.faceDegree side:ℝ))*(s:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,hcount⟩ := M.patchBoundary_points side (M.gaugeConstant*(B+D))
  refine ⟨C,hC,?_⟩
  intro t s ht hts a r hr h ι S W hdis hdiam hhit
  rw [← Nat.cast_sum,← card_biUnion hdis]
  refine hcount ht hts a hr h _ ?_
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  obtain ⟨q,hq,y,hy,hd⟩ := hhit i hi
  refine ⟨y,hy,(M.gaugeDist_triangle _ (M.matrixPoint side q) _).trans ?_⟩
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hdiam i hi p hp q hq) hd)
    (zero_le_one.trans M.one_le_gaugeConstant)

theorem patchBoundary_tiles (side : ProductTileSide) :
    ∃ C > (0:ℝ), ∀ {t s : ℕ}, 1 ≤ t → t ≤ s →
      ∀ (a : M.Point ℤ) {r : ℝ}, 0 < r → ∀ (h : M.Point ℝ) (S : Finset M.ProductTileIndex),
      (∀ i ∈ S, ∃ p ∈ M.productTile side t i,
        M.nearPatch side s a r h (M.productTileDiameter*t) (M.productTilePoint side p)) →
      (S.card:ℝ)*(t:ℝ)^M.homogeneousDimension ≤
        C*((t:ℝ)/s)^(1/(M.faceDegree side:ℝ))*(s:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,hcount⟩ := M.patchBoundary side M.productTileDiameter M.productTileDiameter
  refine ⟨C,hC,?_⟩
  intro t s ht hts a r hr h S hh
  have hb := hcount (t := (t:ℝ)) (s := s) (by exact_mod_cast ht)
    (by exact_mod_cast hts) a hr h S (M.productTile side t)
    (fun _ _ _ _ hij => M.productTile_disjoint side ht hij)
    (fun i _ _ hp _ hq => M.productTile_diameter side ht i hp hq) hh
  simpa only [M.productTile_card,Nat.cast_pow,sum_const,nsmul_eq_mul] using hb

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- A family of fine tiles, each containing a point in the patch and
one outside, has small total volume uniformly in the coarser scale u. -/
theorem patchBoundary_separating (side : ProductTileSide) :
    ∃ C > (0:ℝ), ∀ {s t u : ℕ}, 1 ≤ t → t ≤ s → 0 < u →
      ∀ (i j : M.ProductTileIndex) (S : Finset M.ProductTileIndex),
      let P := M.productTile side s i ∩ M.productTile side u j
      (∀ b ∈ S, ∃ p ∈ M.productTile side t b, ∃ q ∈ M.productTile side t b, p ∈ P ∧ q ∉ P) →
      (S.card:ℝ)*(t:ℝ)^M.homogeneousDimension ≤
        C*((t:ℝ)/s)^(1/(M.faceDegree side:ℝ))*(s:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.patchBoundary_tiles side
  refine ⟨C,hC,?_⟩
  intro s t u ht hts hu i j S P hS
  have hs : 0 < s := ht.trans hts
  refine h ht hts (M.productTileAnchor side s i) (r := (s:ℝ)/u)
    (by positivity) (M.patchShift side s u i j) S ?_
  intro b hb
  obtain ⟨p,hp,q,hq,h₁,h₂⟩ := hS b hb
  exact ⟨p,hp,M.patchCrossing side hs ht hu i j b hp hq h₁ h₂⟩

end NilpotentActions.GradedModel
end
