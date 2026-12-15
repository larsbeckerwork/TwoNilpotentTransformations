module

public import Nilpotent.Ergodic.JumpEvents
public import Nilpotent.Groups.Actions

/-!
# Sampling
-/

@[expose] public section

section
open MeasureTheory Filter Set
open scoped Topology
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {T S : Flow μ} {F G : Ω → ℂ}

theorem measurable_cont_sample (hf : Measurable F) (hg : Measurable G) (R : ℝ) :
    Measurable fun x => cont T S F G x R := by
  have hi : Measurable (fun p : ℝ × Ω => F (T.act p.1 p.2) * G (S.act p.1 p.2)) :=
    (hf.comp T.joint).mul (hg.comp S.joint)
  exact measurable_const.mul hi.stronglyMeasurable.integral_prod_left'.measurable

theorem continuousOn_normalized_primitive {f : ℝ → ℂ}
    (hf : ∀ R > (0 : ℝ), IntegrableOn f (Icc 0 R) volume) :
    ContinuousOn (fun R : ℝ => (R : ℂ)⁻¹ * ∫ t in Icc 0 R, f t) (Ioi 0) := by
  intro R hR
  have hR' : 0 < R := hR
  have hi : IntegrableOn f (Icc 0 (R+1)) volume := hf _ (by linarith)
  have hprim : ContinuousAt (fun r => ∫ t in Icc 0 r, f t) R :=
    (intervalIntegral.continuousOn_primitive_Icc hi).continuousAt (Icc_mem_nhds hR' (by linarith))
  have hcast : ContinuousAt (fun r : ℝ => (r : ℂ)) R :=
    Complex.continuous_ofReal.continuousAt
  exact ((hcast.inv₀ (by exact_mod_cast hR'.ne')).mul hprim).continuousWithinAt

theorem continuousOn_cont_of_locallyIntegrable (x : Ω)
    (h : ∀ R > (0 : ℝ), IntegrableOn
      (fun t => F (T.act t x) * G (S.act t x)) (Icc 0 R) volume) :
    ContinuousOn (cont T S F G x) (Ioi 0) :=
  continuousOn_normalized_primitive h

theorem continuousOn_cont_unit (hf : Measurable F) (hg : Measurable G)
    (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1) (x : Ω) :
    ContinuousOn (cont T S F G x) (Ioi 0) := by
  apply continuousOn_cont_of_locallyIntegrable
  intro R _
  have hT : Measurable fun t : ℝ => T.act t x :=
    T.joint.comp (measurable_id.prodMk measurable_const)
  have hS : Measurable fun t : ℝ => S.act t x :=
    S.joint.comp (measurable_id.prodMk measurable_const)
  apply IntegrableOn.of_bound (by simp) ((hf.comp hT).mul (hg.comp hS)).aestronglyMeasurable 1
  exact Eventually.of_forall fun t => by
    change ‖F (T.act t x) * G (S.act t x)‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul (hbF (T.act t x)) (hbG (S.act t x)) (norm_nonneg _) (by norm_num)

theorem norm_cont_le_one (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1)
    (x : Ω) {R : ℝ} (hR : 0 < R) : ‖cont T S F G x R‖ ≤ 1 := by
  unfold cont
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hI : ‖∫ t in Icc 0 R, F (T.act t x) * G (S.act t x)‖ ≤ R := by
    have hh := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Icc 0 R) (C := 1) (f := fun t => F (T.act t x) * G (S.act t x))
      (by simp [Real.volume_Icc]) (fun t _ => by
        rw [norm_mul]
        exact (mul_le_mul (hbF (T.act t x)) (hbG (S.act t x))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    simpa [Real.volume_real_Icc_of_le hR.le] using hh
  exact (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')

theorem measurable_disc_sample {U V : Equiv.Perm Ω} (hU : MeasurePreserving U μ μ)
    (hV : MeasurePreserving V μ μ) (hf : Measurable F) (hg : Measurable G) (N : ℕ) :
    Measurable fun x => disc U V F G x N := by
  unfold disc
  apply measurable_const.mul
  refine Finset.measurable_sum _ fun i _ => ?_
  simp only [Equiv.Perm.coe_pow]
  exact (hf.comp (hU.iterate i).measurable).mul (hg.comp (hV.iterate i).measurable)

omit [MeasurableSpace Ω] in
theorem norm_disc_le_one (U V : Equiv.Perm Ω) (hbF : ∀ x, ‖F x‖ ≤ 1)
    (hbG : ∀ x, ‖G x‖ ≤ 1) (x : Ω) {n : ℕ} (hn : 0 < n) :
    ‖disc U V F G x n‖ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold disc
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ i ∈ Finset.range n, F ((U^i) x) * G ((V^i) x)‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact (mul_le_mul (hbF _) (hbG _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn'.le)).trans_eq (inv_mul_cancel₀ hn'.ne')

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace NilpotentActions

private def timeTranslation : C(ℝ, C(ℝ, ℝ)) :=
  (ContinuousMap.mk (fun p : ℝ × ℝ => p.2 + p.1) (continuous_snd.add continuous_fst)).curry

private theorem timeTranslation_preserves (s : ℝ) :
    MeasurePreserving (timeTranslation s) volume volume :=
  measurePreserving_add_right volume s

set_option maxHeartbeats 800000 in
theorem tendsto_integral_norm_translate_sub {f : ℝ → ℂ} (hf : Integrable f volume) :
    Tendsto (fun s : ℝ => ∫ t : ℝ, ‖f (t+s) - f t‖) (𝓝 0) (𝓝 0) := by
  let g := (memLp_one_iff_integrable.mpr hf).toLp f
  let v (s : ℝ) := Lp.compMeasurePreserving (timeTranslation s) (timeTranslation_preserves s) g
  have hc : Continuous v :=
    (continuous_const : Continuous fun _ : ℝ => g).compMeasurePreservingLp
      timeTranslation.continuous timeTranslation_preserves ENNReal.one_ne_top
  have hg : (g : ℝ → ℂ) =ᵐ[volume] f := MemLp.coeFn_toLp _
  have hv (s : ℝ) : (v s : ℝ → ℂ) =ᵐ[volume] fun t => f (t+s) := by
    refine (Lp.coeFn_compMeasurePreserving g (timeTranslation_preserves s)).trans ?_
    exact (timeTranslation_preserves s).quasiMeasurePreserving.ae hg
  have hv0 : v 0 = g := by
    apply Lp.ext
    filter_upwards [hv 0, hg] with t ht ht'
    rw [ht, ht', add_zero]
  have hnorm (s : ℝ) : ‖v s - g‖ = ∫ t : ℝ, ‖f (t+s) - f t‖ := by
    have hsub : (v s - g : Lp ℂ 1 volume) =ᵐ[volume] fun t => f (t+s) - f t := by
      filter_upwards [Lp.coeFn_sub (v s) g, hv s, hg] with t ht hs hf'
      simpa only [Pi.sub_apply, hs, hf'] using ht
    have hfi : AEStronglyMeasurable (fun t : ℝ => f (t+s) - f t) volume :=
      ((timeTranslation_preserves s).integrable_comp_of_integrable hf).aestronglyMeasurable.sub
        hf.aestronglyMeasurable
    rw [Lp.norm_def, eLpNorm_congr_ae hsub, eLpNorm_one_eq_lintegral_enorm hfi,
      integral_norm_eq_lintegral_enorm hfi]
  have ht := (hc.continuousAt.sub continuousAt_const : ContinuousAt (fun s => v s - g) 0).norm
  change Tendsto (fun s => ‖v s - g‖) (𝓝 0) (𝓝 ‖v 0 - g‖) at ht
  simpa only [hnorm, hv0, sub_self, norm_zero] using ht

theorem tendsto_interval_norm_translate_sub {f : ℝ → ℂ} (hf : Measurable f)
    {K : ℝ} (hb : ∀ t, ‖f t‖ ≤ K) :
    Tendsto (fun s : ℝ => ∫ t in Icc (0 : ℝ) 1, ‖f (t+s) - f t‖) (𝓝 0) (𝓝 0) := by
  let A := Icc (-1 : ℝ) 2
  let f₀ := A.indicator f
  have hf₀ : Integrable f₀ volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact IntegrableOn.of_bound (by simp [Real.volume_Icc]) hf.aestronglyMeasurable K
      (Eventually.of_forall hb)
  apply squeeze_zero' (Eventually.of_forall fun s => integral_nonneg fun _ => norm_nonneg _)
    _ (tendsto_integral_norm_translate_sub hf₀)
  have hn : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 := by
    change {s : ℝ | |s| < 1} ∈ 𝓝 0
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
  filter_upwards [hn] with s hs
  have hEq : (∫ t in Icc (0 : ℝ) 1, ‖f (t+s) - f t‖) =
      ∫ t in Icc (0 : ℝ) 1, ‖f₀ (t+s) - f₀ t‖ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' : t ∈ A := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hts : t+s ∈ A := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hs
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [f₀, Set.indicator_of_mem ht', Set.indicator_of_mem hts]
  rw [hEq]
  exact setIntegral_le_integral
    (((timeTranslation_preserves s).integrable_comp_of_integrable hf₀).sub hf₀).norm
    (Eventually.of_forall fun _ => norm_nonneg _)

/-- The mean displacement under a jointly measurable flow is measurable in time. -/
theorem measurable_flow_mean_translate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (T : Flow μ) {F : Ω → ℂ} (hF : Measurable F) :
    Measurable (fun s : ℝ => ∫ x, ‖F (T.act s x) - F x‖ ∂μ) := by
  have h : Measurable (fun p : ℝ × Ω => ‖F (T.act p.1 p.2) - F p.2‖) :=
    ((hF.comp T.joint).sub (hF.comp measurable_snd)).norm
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- Joint measurability and invariance imply continuity in mean at time zero. -/
theorem flow_tendsto_mean_translate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (T : Flow μ) {F : Ω → ℂ} (hF : Measurable F)
    {K : ℝ} (hb : ∀ x, ‖F x‖ ≤ K) :
    Tendsto (fun s : ℝ => ∫ x, ‖F (T.act s x) - F x‖ ∂μ) (𝓝 0) (𝓝 0) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let D (s : ℝ) (p : ℝ × Ω) := ‖F (T.act (p.1+s) p.2) - F (T.act p.1 p.2)‖
  have hD (s : ℝ) : Measurable (D s) :=
    ((hF.comp (T.joint.comp ((measurable_fst.add_const s).prodMk measurable_snd))).sub
      (hF.comp T.joint)).norm
  have hnorm (s : ℝ) (p : ℝ × Ω) : ‖D s p‖ ≤ 2*K := by
    change ‖‖F (T.act (p.1+s) p.2) - F (T.act p.1 p.2)‖‖ ≤ 2*K
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hb (T.act (p.1+s) p.2), hb (T.act p.1 p.2)])
  have hi (s : ℝ) : Integrable (D s) (ν.prod μ) :=
    Integrable.of_bound (hD s).aestronglyMeasurable (2*K) (Eventually.of_forall (hnorm s))
  have hchange (s t : ℝ) :
      (∫ x, D s (t,x) ∂μ) = ∫ x, ‖F (T.act s x) - F x‖ ∂μ := by
    let e := (T.mp t).toMeasurableEquiv
    have he : MeasurePreserving e μ μ := (T.mp t).1
    have hcomp := he.integral_comp' (fun x => ‖F (T.act s x) - F x‖)
    change (∫ x, ‖F (T.act s (T.act t x)) - F (T.act t x)‖ ∂μ) = _ at hcomp
    have hact : T.act (t+s) = T.act s * T.act t := by rw [add_comm, T.add]
    simpa only [D, hact, Equiv.Perm.coe_mul, Function.comp_apply] using hcomp
  have heq (s : ℝ) : (∫ x, ‖F (T.act s x) - F x‖ ∂μ) =
      ∫ x, ∫ t, D s (t,x) ∂ν ∂μ := by
    rw [← integral_prod_symm _ (hi s), integral_prod _ (hi s)]
    simp_rw [hchange]
    simp [ν, integral_const, Measure.real, Real.volume_Icc]
  simp_rw [heq]
  have hout (s : ℝ) : AEStronglyMeasurable (fun x => ∫ t, D s (t,x) ∂ν) μ :=
    (hD s).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  have hdom (s : ℝ) (x : Ω) : ‖∫ t, D s (t,x) ∂ν‖ ≤ 2*K := by
    calc
      _ ≤ ∫ t, ‖D s (t,x)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, 2*K ∂ν := integral_mono
        (Integrable.of_bound (((hD s).comp (measurable_id.prodMk measurable_const)).norm).aestronglyMeasurable
          (2*K) (Eventually.of_forall fun t => by simpa using hnorm s (t,x)))
        (integrable_const _) fun t => hnorm s (t,x)
      _ = _ := by simp [ν, integral_const, Measure.real, Real.volume_Icc]
  have hpoint (x : Ω) : Tendsto (fun s => ∫ t, D s (t,x) ∂ν) (𝓝 0) (𝓝 0) := by
    exact tendsto_interval_norm_translate_sub
      (f := fun t => F (T.act t x))
      (hF.comp (T.joint.comp (measurable_id.prodMk measurable_const)))
      (fun t => hb (T.act t x))
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun _ => 2*K) (Eventually.of_forall hout)
    (Eventually.of_forall fun s => Eventually.of_forall (hdom s))
    (integrable_const _) (Eventually.of_forall hpoint)

end NilpotentActions
end

section
open MeasureTheory
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem Flow.act_nat_mul (T : Flow μ) (s : ℝ) (n : ℕ) :
    T.act ((n : ℝ) * s) = T.act s ^ n := by
  induction n with
  | zero => simp [T.zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, T.add, ih, pow_succ]

theorem flow_sample_class {d : ℕ} {T S : Flow μ}
    (hd : ClassLE d (Set.range T.act ∪ Set.range S.act)) (s : ℝ) :
    ClassLE d {T.act s, S.act s} := by
  apply hd.mono _ le_rfl
  intro p hp
  change p = T.act s ∨ p = S.act s at hp
  rcases hp with hp | hp
  · exact Or.inl ⟨s, hp.symm⟩
  · have he : p = S.act s := hp
    exact Or.inr ⟨s, he.symm⟩

theorem DiscreteJumps.sample_flow_at {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : DiscreteJumps.{u})
    (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T S : Flow μ),
      ClassLE d (Set.range T.act ∪ Set.range S.act) →
      ∀ (s : ℝ) (F G : Ω → ℂ), UnitInput μ F → UnitInput μ G →
      JumpBound μ (disc (T.act s) (S.act s) F G) C δ := by
  obtain ⟨C, hC, h⟩ := h d δ hδ
  exact ⟨C, hC, fun T S hd s F G hF hG =>
    h Ω μ (T.act s) (S.act s) (T.mp s) (S.mp s) (flow_sample_class hd s) F G hF hG⟩

def rationalMeshIndex (m : ℕ) (r : ℚ) : ℕ :=
  (m / r.den) * r.num.natAbs

theorem rationalMeshIndex_cast {m : ℕ} {r : ℚ} (hr : 0 < r) (hd : r.den ∣ m) :
    (rationalMeshIndex m r : ℝ) = (m : ℝ) * (r : ℝ) := by
  have hnum : (0 : ℤ) ≤ r.num := (Rat.num_pos.mpr hr).le
  have hrat : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast r.num_div_den.symm
  have hd' : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  obtain ⟨k, rfl⟩ := hd
  rw [rationalMeshIndex, Nat.mul_div_cancel_left _ r.den_pos, hrat]
  push_cast
  have hnat : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hnum)
  rw [hnat]
  field_simp

theorem rationalMeshIndex_pos {m : ℕ} (hm : 0 < m) {r : ℚ} (hr : 0 < r) (hd : r.den ∣ m) :
    0 < rationalMeshIndex m r := by
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm
  have hrc : (0 : ℝ) < r := by exact_mod_cast hr
  exact_mod_cast (show (0 : ℝ) < (rationalMeshIndex m r : ℝ) by
    rw [rationalMeshIndex_cast hr hd]
    exact mul_pos hmc hrc)

theorem jumpsOn_rationalMesh {m : ℕ} (hm : 0 < m) {R : Set ℚ}
    (hR : ∀ r ∈ R, 0 < r ∧ r.den ∣ m) {δ : ℝ} {J : ℕ} {a : ℕ → ℂ}
    (h : JumpsOn R δ J (a ∘ rationalMeshIndex m)) : Jumps δ J a := by
  obtain ⟨l, r, hlr, ho⟩ := h
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm
  have hle {u v : ℚ} (hu : u ∈ R) (hv : v ∈ R) (h : u ≤ v) :
      rationalMeshIndex m u ≤ rationalMeshIndex m v := by
    have h' : (u : ℝ) ≤ v := by exact_mod_cast h
    have hc : (rationalMeshIndex m u : ℝ) ≤ (rationalMeshIndex m v : ℝ) := by
      rw [rationalMeshIndex_cast (hR _ hu).1 (hR _ hu).2,
        rationalMeshIndex_cast (hR _ hv).1 (hR _ hv).2]
      exact mul_le_mul_of_nonneg_left h' hmc.le
    exact_mod_cast hc
  have hlt {u v : ℚ} (hu : u ∈ R) (hv : v ∈ R) (h : u < v) :
      rationalMeshIndex m u < rationalMeshIndex m v := by
    have h' : (u : ℝ) < v := by exact_mod_cast h
    have hc : (rationalMeshIndex m u : ℝ) < (rationalMeshIndex m v : ℝ) := by
      rw [rationalMeshIndex_cast (hR _ hu).1 (hR _ hu).2,
        rationalMeshIndex_cast (hR _ hv).1 (hR _ hv).2]
      exact mul_lt_mul_of_pos_left h' hmc
    exact_mod_cast hc
  refine ⟨rationalMeshIndex m ∘ l, rationalMeshIndex m ∘ r, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨hli, hri, _, hi, hδ⟩ := hlr i
    exact ⟨rationalMeshIndex_pos hm (hR _ hli).1 (hR _ hli).2, hlt hli hri hi, hδ⟩
  · exact hle (hlr i).2.1 (hlr j).1 (ho i j hij)

end NilpotentActions
end

section
open Filter MeasureTheory Set Finset
open scoped Topology Interval
namespace NilpotentActions

theorem integral_equal_intervals {f : ℝ → ℂ} (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (s : ℝ) (n : ℕ) :
    (∫ t in 0..(n : ℝ)*s, f t) = ∑ i ∈ range n, ∫ t in 0..s, f (t+(i : ℝ)*s) := by
  simp_rw [intervalIntegral.integral_comp_add_right, zero_add]
  have h :
      (∑ i ∈ range n, ∫ t in (i : ℝ)*s..((i+1 : ℕ) : ℝ)*s, f t) =
        ∫ t in (0 : ℕ)*s..(n : ℝ)*s, f t :=
    intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf _ _)
  simpa only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_comm s] using h.symm

theorem normalized_near_zero_integral {f : ℝ → ℝ} (h : Tendsto f (𝓝 0) (𝓝 0)) :
    Tendsto (fun s : ℝ => s⁻¹ * ∫ t in Icc 0 s, f t) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (Metric.tendsto_nhds.mp h) (ε/2) (half_pos hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hh
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r :=
    (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with s hs hsr
  rw [dist_eq_norm, sub_zero, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have hnorm : ‖∫ t in Icc 0 s, f t‖ ≤ (ε/2) * s := by
    have hsup : ∀ t ∈ Icc 0 s, ‖f t‖ ≤ ε/2 := by
      intro t ht
      have ht' : t ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2.trans_lt hsr
      have hval : dist (f t) 0 < ε/2 := hball ht'
      simpa only [dist_eq_norm, sub_zero] using hval.le
    have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp [Real.volume_Icc]) hsup
    simpa [Real.volume_real_Icc_of_le hs.le, mul_comm] using hi
  calc
    _ ≤ s⁻¹ * ((ε/2)*s) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hs.le)
    _ = ε/2 := by field_simp
    _ < ε := by linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The product error on one mesh cell is bounded by the two single-input
    translation errors, after integration over the probability space. -/
theorem integral_flow_product_diff_le (T S : Flow μ) {F G : Ω → ℂ}
    (hf : Measurable F) (hg : Measurable G)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (t s : ℝ) :
    (∫ x, ‖F (T.act (t+s) x) * G (S.act (t+s) x) -
        F (T.act t x) * G (S.act t x)‖ ∂μ)
      ≤ (∫ x, ‖F (T.act s x) - F x‖ ∂μ) + (∫ x, ‖G (S.act s x) - G x‖ ∂μ) := by
  let a (x : Ω) := F (T.act (t+s) x)
  let b (x : Ω) := G (S.act (t+s) x)
  let a₀ (x : Ω) := F (T.act t x)
  let b₀ (x : Ω) := G (S.act t x)
  have ha : Measurable a := hf.comp (T.mp _).1.measurable
  have hb : Measurable b := hg.comp (S.mp _).1.measurable
  have ha₀ : Measurable a₀ := hf.comp (T.mp _).1.measurable
  have hb₀ : Measurable b₀ := hg.comp (S.mp _).1.measurable
  have habdiff (x : Ω) :
      ‖a x*b x - a₀ x*b₀ x‖ ≤ ‖a x - a₀ x‖ + ‖b x - b₀ x‖ := by
    rw [show a x*b x-a₀ x*b₀ x = (a x-a₀ x)*b x+a₀ x*(b x-b₀ x) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add
      (mul_le_of_le_one_right (norm_nonneg _) (hG _))
      (mul_le_of_le_one_left (norm_nonneg _) (hF _))
  have haI : Integrable (fun x => ‖a x - a₀ x‖) μ := by
    apply Integrable.of_bound ((ha.sub ha₀).norm.aestronglyMeasurable) 2
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hF (T.act (t+s) x), hF (T.act t x)])
  have hbI : Integrable (fun x => ‖b x - b₀ x‖) μ := by
    apply Integrable.of_bound ((hb.sub hb₀).norm.aestronglyMeasurable) 2
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hG (S.act (t+s) x), hG (S.act t x)])
  have hleft : Integrable (fun x => ‖a x*b x-a₀ x*b₀ x‖) μ := by
    apply (haI.add hbI).mono' (((ha.mul hb).sub (ha₀.mul hb₀)).norm.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖‖a x*b x-a₀ x*b₀ x‖‖ ≤ ‖a x-a₀ x‖ + ‖b x-b₀ x‖
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact habdiff x
  have hh := integral_mono hleft (haI.add hbI) habdiff
  change (∫ x, ‖a x*b x-a₀ x*b₀ x‖ ∂μ) ≤
    (∫ x, (‖a x-a₀ x‖ + ‖b x-b₀ x‖) ∂μ) at hh
  rw [integral_add haI hbI] at hh
  have hsT : T.act (t+s) = T.act s * T.act t := by rw [add_comm, T.add]
  have hsS : S.act (t+s) = S.act s * S.act t := by rw [add_comm, S.add]
  let eT := (T.mp t).toMeasurableEquiv
  let eS := (S.mp t).toMeasurableEquiv
  have heT : MeasurePreserving eT μ μ := (T.mp t).1
  have heS : MeasurePreserving eS μ μ := (S.mp t).1
  have hT := heT.integral_comp' (fun x => ‖F (T.act s x)-F x‖)
  have hS := heS.integral_comp' (fun x => ‖G (S.act s x)-G x‖)
  change (∫ x, ‖F (T.act s (T.act t x))-F (T.act t x)‖ ∂μ) = _ at hT
  change (∫ x, ‖G (S.act s (S.act t x))-G (S.act t x)‖ ∂μ) = _ at hS
  simpa only [a, b, a₀, b₀, hsT, hsS, Equiv.Perm.coe_mul, Function.comp_apply, hT, hS] using hh

def flowProduct (T S : Flow μ) (F G : Ω → ℂ) (t : ℝ) (x : Ω) : ℂ :=
  F (T.act t x) * G (S.act t x)

noncomputable def meanTranslationError (T : Flow μ) (F : Ω → ℂ) (s : ℝ) : ℝ :=
  ∫ x, ‖F (T.act s x) - F x‖ ∂μ

omit [IsProbabilityMeasure μ] in
theorem measurable_flowProduct (T S : Flow μ) {F G : Ω → ℂ}
    (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun p : ℝ × Ω => flowProduct T S F G p.1 p.2) :=
  (hf.comp T.joint).mul (hg.comp S.joint)

omit [IsProbabilityMeasure μ] in
theorem norm_flowProduct_le_one (T S : Flow μ) {F G : Ω → ℂ}
    (hf : ∀ x, ‖F x‖ ≤ 1) (hg : ∀ x, ‖G x‖ ≤ 1) (t : ℝ) (x : Ω) :
    ‖flowProduct T S F G t x‖ ≤ 1 := by
  rw [flowProduct, norm_mul]
  exact (mul_le_mul (hf _) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem flowCell_error (T S : Flow μ) {F G : Ω → ℂ}
    (hf : Measurable F) (hg : Measurable G)
    (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1) (t h : ℝ) :
    (∫ x, ‖∫ s in Icc 0 h, (flowProduct T S F G (t+s) x -
        flowProduct T S F G t x)‖ ∂μ)
      ≤ ∫ s in Icc 0 h, (meanTranslationError T F s + meanTranslationError S G s) := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 h)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let D (p : ℝ × Ω) :=
    flowProduct T S F G (t+p.1) p.2 - flowProduct T S F G t p.2
  have hm := measurable_flowProduct T S hf hg
  have hmD : Measurable D :=
    (hm.comp ((measurable_fst.const_add t).prodMk measurable_snd)).sub
      (hm.comp (measurable_const.prodMk measurable_snd))
  have hbD (p : ℝ × Ω) : ‖D p‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      have h₁ := norm_flowProduct_le_one T S hbF hbG (t+p.1) p.2
      have h₂ := norm_flowProduct_le_one T S hbF hbG t p.2
      linarith)
  have hiD : Integrable D (ν.prod μ) :=
    Integrable.of_bound hmD.aestronglyMeasurable 2 (Eventually.of_forall hbD)
  have hFint : Integrable (meanTranslationError T F) ν := by
    let f (p : ℝ × Ω) := F (T.act p.1 p.2) - F p.2
    have hmF : Measurable f := (hf.comp T.joint).sub (hf.comp measurable_snd)
    have hiF : Integrable f (ν.prod μ) :=
      Integrable.of_bound hmF.aestronglyMeasurable 2 (Eventually.of_forall fun p =>
        (norm_sub_le _ _).trans (by linarith [hbF (T.act p.1 p.2), hbF p.2]))
    exact hiF.norm.integral_prod_left
  have hGint : Integrable (meanTranslationError S G) ν := by
    let g (p : ℝ × Ω) := G (S.act p.1 p.2) - G p.2
    have hmG : Measurable g := (hg.comp S.joint).sub (hg.comp measurable_snd)
    have hiG : Integrable g (ν.prod μ) :=
      Integrable.of_bound hmG.aestronglyMeasurable 2 (Eventually.of_forall fun p =>
        (norm_sub_le _ _).trans (by linarith [hbG (S.act p.1 p.2), hbG p.2]))
    exact hiG.norm.integral_prod_left
  change (∫ x, ‖∫ s, D (s,x) ∂ν‖ ∂μ) ≤ _
  calc
    _ ≤ ∫ x, ∫ s, ‖D (s,x)‖ ∂ν ∂μ := integral_mono hiD.integral_prod_right.norm
      hiD.norm.integral_prod_right (fun x => norm_integral_le_integral_norm _)
    _ = ∫ s, ∫ x, ‖D (s,x)‖ ∂μ ∂ν := integral_integral_swap hiD.norm.swap
    _ ≤ _ := integral_mono hiD.norm.integral_prod_left (hFint.add hGint)
      (fun s => integral_flow_product_diff_le T S hf hg hbF hbG t s)

set_option maxHeartbeats 900000 in
/-- The error between a real interval average and its uniform left-endpoint mesh. -/
theorem flowMesh_error (T S : Flow μ) {F G : Ω → ℂ}
    (hf : Measurable F) (hg : Measurable G)
    (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    (∫ x, ‖cont T S F G x ((n : ℝ)*h) - disc (T.act h) (S.act h) F G x n‖ ∂μ)
      ≤ h⁻¹ * ∫ s in Icc 0 h, (meanTranslationError T F s + meanTranslationError S G s) := by
  let φ := flowProduct T S F G
  let ν := (volume : Measure ℝ).restrict (Icc 0 h)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let e (i : ℕ) (x : Ω) := ∫ s, (φ ((i : ℝ)*h+s) x - φ ((i : ℝ)*h) x) ∂ν
  let K := ∫ s in Icc 0 h, (meanTranslationError T F s + meanTranslationError S G s)
  have hm : Measurable (fun p : ℝ × Ω => φ p.1 p.2) := measurable_flowProduct T S hf hg
  have hi (x : Ω) (a b : ℝ) : IntervalIntegrable (fun t => φ t x) volume a b := by
    apply IntegrableOn.intervalIntegrable
    exact IntegrableOn.of_bound (by simp [Set.uIcc, Real.volume_Icc])
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun t => norm_flowProduct_le_one T S hbF hbG t x)
  have hc (i : ℕ) (x : Ω) : e i x =
      (∫ s, φ (s+(i : ℝ)*h) x ∂ν) - (h : ℂ) * φ ((i : ℝ)*h) x := by
    have hm' : Measurable (fun s : ℝ => φ ((i : ℝ)*h+s) x) :=
      hm.comp ((measurable_id.const_add _).prodMk measurable_const)
    have hi' : Integrable (fun s : ℝ => φ ((i : ℝ)*h+s) x) ν :=
      Integrable.of_bound hm'.aestronglyMeasurable 1
        (Eventually.of_forall fun s => norm_flowProduct_le_one T S hbF hbG _ x)
    change (∫ s, (φ ((i : ℝ)*h+s) x - φ ((i : ℝ)*h) x) ∂ν) = _
    rw [integral_sub hi' (integrable_const _), integral_const]
    have hν : ν.real Set.univ = h := by
      simp [ν, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hh.le]
    rw [hν, Complex.real_smul]
    congr 2
    funext s
    rw [add_comm]
  have hsplit (x : Ω) : (∫ t in Icc 0 ((n : ℝ)*h), φ t x) =
      ∑ i ∈ range n, ∫ s, φ (s+(i : ℝ)*h) x ∂ν := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
      integral_equal_intervals (hi x)]
    apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_of_le hh.le, ← integral_Icc_eq_integral_Ioc]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have heq (x : Ω) : cont T S F G x ((n : ℝ)*h) - disc (T.act h) (S.act h) F G x n =
      ((n : ℂ)*(h : ℂ))⁻¹ * ∑ i ∈ range n, e i x := by
    unfold cont disc
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast,
      ← T.act_nat_mul h, ← S.act_nat_mul h]
    change ((n : ℂ)*(h : ℂ))⁻¹ * (∫ t in Icc 0 ((n : ℝ)*h), φ t x) -
      (n : ℂ)⁻¹ * (∑ i ∈ range n, φ ((i : ℝ)*h) x) =
      ((n : ℂ)*(h : ℂ))⁻¹ * ∑ i ∈ range n, e i x
    rw [hsplit]
    simp only [hc, sum_sub_distrib, ← mul_sum]
    have halg (A B : ℂ) :
        ((n : ℂ)*(h : ℂ))⁻¹ * A - (n : ℂ)⁻¹ * B =
          ((n : ℂ)*(h : ℂ))⁻¹ * (A - (h : ℂ) * B) := by
      field_simp
    exact halg _ _
  have he (i : ℕ) : Integrable (e i) μ := by
    let D (p : ℝ × Ω) := φ ((i : ℝ)*h+p.1) p.2 - φ ((i : ℝ)*h) p.2
    have hm1 : Measurable (fun p : ℝ × Ω => ((i : ℝ)*h+p.1,p.2)) :=
      by fun_prop
    have hm2 : Measurable (fun p : ℝ × Ω => ((i : ℝ)*h,p.2)) :=
      by fun_prop
    have hmD : Measurable D := (hm.comp hm1).sub (hm.comp hm2)
    have hiD : Integrable D (ν.prod μ) :=
      Integrable.of_bound hmD.aestronglyMeasurable 2 (Eventually.of_forall fun p =>
        (norm_sub_le _ _).trans (by
          have h₁ := norm_flowProduct_le_one T S hbF hbG ((i : ℝ)*h+p.1) p.2
          have h₂ := norm_flowProduct_le_one T S hbF hbG ((i : ℝ)*h) p.2
          linarith))
    have hD_right : Integrable (fun x : Ω => ∫ s : ℝ, D (s,x) ∂ν) μ := hiD.integral_prod_right
    simpa only [D,e] using hD_right
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let c := ((n : ℝ)*h)⁻¹
  have hc' : 0 ≤ c := inv_nonneg.mpr (mul_nonneg hnr.le hh.le)
  have hoff (x : Ω) : ‖cont T S F G x ((n : ℝ)*h) - disc (T.act h) (S.act h) F G x n‖
      ≤ c * ∑ i ∈ range n, ‖e i x‖ := by
    rw [heq, norm_mul, norm_inv, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc'
  have hInt : Integrable (fun x => c * ∑ i ∈ range n, ‖e i x‖) μ :=
    (integrable_finsetSum _ fun i _ => (he i).norm).const_mul c
  have hLeft : Integrable
      (fun x => ‖cont T S F G x ((n : ℝ)*h) - disc (T.act h) (S.act h) F G x n‖) μ := by
    simp_rw [heq]
    exact ((integrable_finsetSum _ fun i _ => he i).const_mul _).norm
  calc
    _ ≤ ∫ x, c * ∑ i ∈ range n, ‖e i x‖ ∂μ := integral_mono hLeft hInt hoff
    _ = c * ∑ i ∈ range n, ∫ x, ‖e i x‖ ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (he i).norm)]
    _ ≤ c * (∑ _i ∈ range n, K) := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => flowCell_error T S hf hg hbF hbG ((i : ℝ)*h) h) hc'
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, c, K]
      field_simp

theorem flowMesh_tendsto {ι : Type*} {l : Filter ι}
    (T S : Flow μ) {F G : Ω → ℂ}
    (hf : Measurable F) (hg : Measurable G)
    (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1)
    (n : ι → ℕ) (mesh : ι → ℝ) (hn : ∀ᶠ j in l, 0 < n j)
    (hh : Tendsto mesh l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun j => ∫ x, ‖cont T S F G x ((n j : ℝ)*mesh j) -
      disc (T.act (mesh j)) (S.act (mesh j)) F G x (n j)‖ ∂μ) l (𝓝 0) := by
  have hmean :
      Tendsto (fun s => meanTranslationError T F s + meanTranslationError S G s)
        (𝓝 0) (𝓝 0) := by
    simpa only [meanTranslationError, zero_add] using
      (flow_tendsto_mean_translate T hf hbF).add (flow_tendsto_mean_translate S hg hbG)
  have hnorm := (normalized_near_zero_integral hmean).comp hh
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    _ hnorm
  have hpos : ∀ᶠ j in l, 0 < mesh j := hh.eventually self_mem_nhdsWithin
  filter_upwards [hn, hpos] with j hj hj'
  exact flowMesh_error T S hf hg hbF hbG hj' hj

end NilpotentActions
end

section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace NilpotentActions

theorem Jumps.eventually_of_tendsto {ι β : Type*} [LinearOrder ι] [Zero ι] {l : Filter β}
    {a : ι → ℂ} {b : β → ι → ℂ} {δ : ℝ} {J : ℕ}
    (h : Jumps δ J a) (hb : ∀ t, Tendsto (fun j => b j t) l (𝓝 (a t))) :
    ∀ᶠ j in l, Jumps δ J (b j) := by
  obtain ⟨u, v, hu, horder⟩ := h
  have hij : ∀ᶠ j in l, ∀ i : Fin J, δ < ‖b j (v i) - b j (u i)‖ :=
    eventually_all.mpr fun i =>
      tendsto_const_nhds.eventually_lt ((hb (v i)).sub (hb (u i))).norm (hu i).2.2
  filter_upwards [hij] with j hj
  exact ⟨u, v, fun i => ⟨(hu i).1, (hu i).2.1, hj i⟩, horder⟩

/-- Strict jump estimates persist under almost-everywhere convergence of the samples. -/
theorem jumpBound_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [Zero ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a : Ω → ι → ℂ} {b : ℕ → Ω → ι → ℂ}
    {C δ : ℝ} (hb : ∀ n, JumpBound μ (b n) C δ)
    (h : ∀ᵐ x ∂μ, ∀ t, Tendsto (fun n => b n x t) atTop (𝓝 (a x t))) :
    JumpBound μ a C δ := by
  intro J hJ
  let E (n : ℕ) := {x | Jumps δ J (b n x)}
  let tail (k : ℕ) := {x | ∀ n ≥ k, x ∈ E n}
  have ht : Monotone tail := by
    intro k j hkj x hx n hn
    exact hx n (hkj.trans hn)
  have htail (k : ℕ) : μ.real (tail k) ≤ C * Rate J :=
    (measureReal_mono (fun x (hx : x ∈ tail k) => hx k le_rfl)).trans (hb k J hJ)
  have hlim : μ.real (⋃ k, tail k) ≤ C * Rate J := by
    apply le_of_tendsto
      ((ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ k, tail k))).tendsto.comp
        (tendsto_measure_iUnion_atTop (μ := μ) ht))
    exact Eventually.of_forall htail
  have hsub : ∀ᵐ x ∂μ, x ∈ {x | Jumps δ J (a x)} → x ∈ ⋃ k, tail k := by
    filter_upwards [h] with x hx hax
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hax.eventually_of_tendsto hx)
    exact mem_iUnion.mpr ⟨k, hk⟩
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans hlim

/-- One subsequence gives simultaneous almost-everywhere convergence on a finite mesh. -/
theorem finite_samples_subsequence {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {a : Ω → ι → ℂ} {b : ℕ → Ω → ι → ℂ}
    (hi : ∀ n i, Integrable (fun x => b n x i - a x i) μ)
    (ht : ∀ i, Tendsto (fun n => ∫ x, ‖b n x i - a x i‖ ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => b (k n) x i) atTop (𝓝 (a x i)) := by
  let e (n : ℕ) (x : Ω) := ∑ i, ‖b n x i - a x i‖
  have he (n : ℕ) : Integrable (e n) μ :=
    integrable_finsetSum _ fun i _ => (hi n i).norm
  have he₀ (n : ℕ) (x : Ω) : 0 ≤ e n x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum : Tendsto (fun n => ∫ x, e n x ∂μ) atTop (𝓝 0) := by
    simp only [e, integral_finsetSum _ (fun i _ => (hi _ i).norm)]
    simpa using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  have hlp : Tendsto (fun n => eLpNorm (e n - (0 : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
    have hnorm (n : ℕ) : eLpNorm (e n - (0 : Ω → ℝ)) 1 μ =
        ENNReal.ofReal (∫ x, e n x ∂μ) := by
      simp only [sub_zero, eLpNorm_one_eq_lintegral_enorm (he n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm (he n), Real.norm_of_nonneg (he₀ n _)]
    simpa only [hnorm, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero hlp
  obtain ⟨k, hk, hka⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨k, hk, ?_⟩
  filter_upwards [hka] with x hx i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    Finset.single_le_sum (fun j _ => norm_nonneg (b (k n) x j - a x j)) (Finset.mem_univ i)) hx

theorem measureReal_le_of_eventually_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Set Ω} {E : ℕ → Set Ω} {c : ℝ}
    (hc : ∀ n, μ.real (E n) ≤ c)
    (h : ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ n in atTop, x ∈ E n) : μ.real A ≤ c := by
  let tail (k : ℕ) := {x | ∀ n ≥ k, x ∈ E n}
  have hmono : Monotone tail := fun _ _ hkj _ hx n hn => hx n (hkj.trans hn)
  have hlim : μ.real (⋃ k, tail k) ≤ c := by
    apply le_of_tendsto
      ((ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ k, tail k))).tendsto.comp
        (tendsto_measure_iUnion_atTop (μ := μ) hmono))
    exact Eventually.of_forall fun k =>
      (measureReal_mono (s₁ := tail k) (s₂ := E k) (fun _ hx => hx k le_rfl)).trans (hc k)
  have hsub : ∀ᵐ x ∂μ, x ∈ A → x ∈ ⋃ k, tail k := by
    filter_upwards [h] with x hx hA
    exact mem_iUnion.mpr (eventually_atTop.mp (hx hA))
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans hlim

theorem JumpsOn.eventually_of_tendsto {ι β : Type*} [LinearOrder ι] [Zero ι] {l : Filter β}
    {a : ι → ℂ} {b : β → ι → ℂ} {R : Set ι} {δ : ℝ} {J : ℕ}
    (h : JumpsOn R δ J a) (hb : ∀ t ∈ R, Tendsto (fun j => b j t) l (𝓝 (a t))) :
    ∀ᶠ j in l, JumpsOn R δ J (b j) := by
  obtain ⟨u, v, hu, horder⟩ := h
  have hij : ∀ᶠ j in l, ∀ i : Fin J, δ < ‖b j (v i) - b j (u i)‖ :=
    eventually_all.mpr fun i =>
      tendsto_const_nhds.eventually_lt
        ((hb (v i) (hu i).2.1).sub (hb (u i) (hu i).1)).norm (hu i).2.2.2.2
  filter_upwards [hij] with j hj
  exact ⟨u, v, fun i => ⟨(hu i).1, (hu i).2.1, (hu i).2.2.1, (hu i).2.2.2.1, hj i⟩, horder⟩

end NilpotentActions
end

section
open Filter Set
open scoped Topology
namespace NilpotentActions

theorem jumps_rat_iff {a : ℝ → ℂ} (ha : ContinuousOn a (Ioi 0))
    (δ : ℝ) (J : ℕ) : Jumps δ J (fun q : ℚ => a q) ↔ Jumps δ J a := by
  constructor
  · rintro ⟨l, r, h, ho⟩
    refine ⟨fun i => (l i : ℝ), fun i => (r i : ℝ), fun i => ?_, fun i j hij => ?_⟩
    · change (0 : ℝ) < (l i : ℝ) ∧ (l i : ℝ) < (r i : ℝ) ∧ _
      exact ⟨by exact_mod_cast (h i).1, by exact_mod_cast (h i).2.1, (h i).2.2⟩
    · change (r i : ℝ) ≤ (l j : ℝ)
      exact_mod_cast ho i j hij
  · rintro ⟨l, r, h, ho⟩
    classical
    let ends := Finset.univ.image l ∪ Finset.univ.image r
    let I := ↥ends
    let p : I → ℝ := fun v => v.val
    let il (i : Fin J) : I := ⟨l i, Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ i))⟩
    let ir (i : Fin J) : I := ⟨r i, Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ i))⟩
    have hp (v : I) : 0 < p v := by
      rcases Finset.mem_union.mp v.property with hl | hr
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hl
        simpa [p, hi] using (h i).1
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
        simpa [p, hi] using (h i).1.trans (h i).2.1
    have hpos : ∀ᶠ f : I → ℝ in 𝓝 p, ∀ v, 0 < f v :=
      eventually_all.mpr fun v => continuousAt_const.eventually_lt (continuous_apply v).continuousAt (hp v)
    have hord : ∀ᶠ f : I → ℝ in 𝓝 p, ∀ v w, p v < p w → f v < f w := by
      refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
      by_cases hv : p v < p w
      · filter_upwards [(continuous_apply v).continuousAt.eventually_lt
            (continuous_apply w).continuousAt hv] with f hf using fun _ => hf
      · exact Eventually.of_forall fun _ h' => (hv h').elim
    have hcont (v : I) : ContinuousAt (fun f : I → ℝ => a (f v)) p := by
      have hv : ContinuousAt a (p v) := ha.continuousAt (isOpen_Ioi.mem_nhds (hp v))
      have heval : ContinuousAt (fun f : I → ℝ => f v) p := (continuous_apply v).continuousAt
      exact (ContinuousAt.comp (f := fun f : I → ℝ => f v) hv heval)
    have hjumps : ∀ᶠ f : I → ℝ in 𝓝 p, ∀ i : Fin J,
        δ < ‖a (f (ir i)) - a (f (il i))‖ :=
      eventually_all.mpr fun i => continuousAt_const.eventually_lt
        ((hcont (ir i)).sub (hcont (il i))).norm (h i).2.2
    have hnear : {f | (∀ v, 0 < f v) ∧ (∀ v w, p v < p w → f v < f w) ∧
        ∀ i, δ < ‖a (f (ir i)) - a (f (il i))‖} ∈ 𝓝 p := hpos.and (hord.and hjumps)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    have hselect (v : I) : ∃ q : ℚ, dist (q : ℝ) (p v) < ε := by
      obtain ⟨q, hlq, hqr⟩ := exists_rat_btwn (show p v - ε < p v + ε by linarith)
      refine ⟨q, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    choose q hq using hselect
    have hqball : (fun v => (q v : ℝ)) ∈ Metric.ball p ε :=
      (dist_pi_lt_iff hε).2 hq
    obtain ⟨hqpos, hqord, hqjump⟩ := hball hqball
    refine ⟨q ∘ il, q ∘ ir, fun i => ⟨?_, ?_, hqjump i⟩, fun i j hij => ?_⟩
    · change (0 : ℚ) < q (il i)
      exact_mod_cast (show (0 : ℝ) < (q (il i) : ℝ) from hqpos (il i))
    · change q (il i) < q (ir i)
      exact_mod_cast (show (q (il i) : ℝ) < (q (ir i) : ℝ) from hqord (il i) (ir i) (h i).2.1)
    · rcases lt_or_eq_of_le (ho i j hij) with hlt | he
      · change q (ir i) ≤ q (il j)
        exact_mod_cast (show (q (ir i) : ℝ) ≤ (q (il j) : ℝ) from (hqord (ir i) (il j) hlt).le)
      · have hh : ir i = il j := Subtype.ext he
        simp only [Function.comp_apply, hh, le_refl]

end NilpotentActions
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace NilpotentActions

theorem jumpBound_real_of_rat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → ℝ → ℂ} {C δ : ℝ}
    (hc : ∀ᵐ x ∂μ, ContinuousOn (a x) (Ioi 0))
    (h : JumpBound μ (fun x (q : ℚ) => a x q) C δ) :
    JumpBound μ a C δ := by
  intro J hJ
  have heq : {x | Jumps δ J (a x)} =ᵐ[μ] {x | Jumps δ J (fun q : ℚ => a x q)} := by
    filter_upwards [hc] with x hx
    exact (jumps_rat_iff hx δ J).symm
  rw [measureReal_congr heq]
  exact h J hJ

theorem jumpBound_real_of_sample_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a : Ω → ℝ → ℂ} {b : ℕ → Ω → ℚ → ℂ} {C δ : ℝ}
    (hc : ∀ᵐ x ∂μ, ContinuousOn (a x) (Ioi 0))
    (hb : ∀ n, JumpBound μ (b n) C δ)
    (h : ∀ᵐ x ∂μ, ∀ q : ℚ, Tendsto (fun n => b n x q) atTop (𝓝 (a x q))) :
    JumpBound μ a C δ :=
  jumpBound_real_of_rat hc (jumpBound_of_ae_tendsto hb h)

end NilpotentActions
end

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Topology
namespace NilpotentActions

/-- A uniform bound for discrete mesh paths transfers to any finite set of
    positive rational observation times. -/
theorem flow_rational_finset_jumps {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (T S : Flow μ) {F G : Ω → ℂ}
    (hf : Measurable F) (hg : Measurable G)
    (hbF : ∀ x, ‖F x‖ ≤ 1) (hbG : ∀ x, ‖G x‖ ≤ 1) (R : Finset ℚ)
    (hR : ∀ r ∈ R, 0 < r) {C δ : ℝ}
    (hd : ∀ h > 0, JumpBound μ (disc (T.act h) (S.act h) F G) C δ) (J : ℕ)
    (hJ : 1 ≤ J) :
    μ.real {x | JumpsOn (R : Set ℚ) δ J (fun r => cont T S F G x r)} ≤ C * Rate J := by
  classical
  let D : ℕ := ∏ r ∈ R, r.den
  let m (k : ℕ) := (k+1)*D
  let step (k : ℕ) := (m k : ℝ)⁻¹
  let b (k : ℕ) (x : Ω) (r : ℚ) :=
    disc (T.act (step k)) (S.act (step k)) F G x (rationalMeshIndex (m k) r)
  let a (x : Ω) (r : ℚ) := cont T S F G x r
  have hD : 0 < D := prod_pos fun r _ => r.den_pos
  have hm (k : ℕ) : 0 < m k := Nat.mul_pos (Nat.succ_pos _) hD
  have hstep (k : ℕ) : 0 < step k := inv_pos.mpr (by exact_mod_cast hm k)
  have hdiv (k : ℕ) (r : ℚ) (hr : r ∈ R) : r.den ∣ m k :=
    (dvd_prod_of_mem Rat.den hr).trans (Nat.dvd_mul_left _ _)
  have hrec (k : ℕ) (r : ℚ) (hr : r ∈ R) :
      (rationalMeshIndex (m k) r : ℝ) * step k = (r : ℝ) := by
    rw [rationalMeshIndex_cast (hR _ hr) (hdiv _ _ hr)]
    have hne : (m k : ℝ) ≠ 0 := by exact_mod_cast (hm k).ne'
    dsimp [step]
    field_simp
  have hs : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hstep⟩
    have hmTop : Tendsto (fun k => (m k : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) ?_ tendsto_natCast_atTop_atTop
      intro k
      have hle : k ≤ m k := by
        have hh := Nat.mul_le_mul_left (k+1) (show 1 ≤ D from hD)
        simpa [m] using (Nat.le_succ k).trans (by simpa using hh)
      exact_mod_cast hle
    exact tendsto_inv_atTop_zero.comp hmTop
  have hn (k : ℕ) (r : R) : 0 < rationalMeshIndex (m k) r.val :=
    rationalMeshIndex_pos (hm k) (hR _ r.property) (hdiv _ _ r.property)
  have ht (r : R) : Tendsto (fun k => ∫ x, ‖b k x r - a x r‖ ∂μ) atTop (𝓝 0) := by
    have hh := flowMesh_tendsto T S hf hg hbF hbG
      (fun k => rationalMeshIndex (m k) r.val) step (Eventually.of_forall fun k => hn k r) hs
    simpa only [hrec _ _ r.property, a, b, norm_sub_rev] using hh
  have hi (k : ℕ) (r : R) : Integrable (fun x => b k x r - a x r) μ := by
    have hb : Measurable (fun x => b k x r) :=
      measurable_disc_sample (T.mp _).1 (S.mp _).1 hf hg _
    have ha : Measurable (fun x => a x r) := measurable_cont_sample hf hg _
    apply Integrable.of_bound (hb.sub ha).aestronglyMeasurable 2
    exact Eventually.of_forall fun x => (norm_sub_le _ _).trans (by
      have h₁ := norm_disc_le_one (T.act (step k)) (S.act (step k)) hbF hbG x (hn k r)
      have hr : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast hR _ r.property
      have h₂ := norm_cont_le_one (T := T) (S := S) hbF hbG x hr
      change ‖b k x r‖ ≤ 1 at h₁
      change ‖a x r‖ ≤ 1 at h₂
      linarith)
  obtain ⟨k, _, hk⟩ := finite_samples_subsequence (ι := R) hi ht
  apply measureReal_le_of_eventually_mem
    (E := fun j => {x | JumpsOn (R : Set ℚ) δ J (b (k j) x)})
  · intro j
    have hs' : {x | JumpsOn (R : Set ℚ) δ J (b (k j) x)} ⊆
        {x | Jumps δ J (disc (T.act (step (k j))) (S.act (step (k j))) F G x)} := by
      intro x hx
      exact jumpsOn_rationalMesh (hm _) (fun r hr => ⟨hR r hr, hdiv _ r hr⟩) hx
    exact (measureReal_mono hs').trans (hd _ (hstep _) _ hJ)
  · filter_upwards [hk] with x hx hax
    exact JumpsOn.eventually_of_tendsto hax fun r hr => hx ⟨r,hr⟩

private theorem rational_jumpBound_of_finite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a : Ω → ℚ → ℂ} {C δ : ℝ}
    (h : ∀ R : Finset ℚ, (∀ r ∈ R, 0 < r) → ∀ J ≥ 1,
      μ.real {x | JumpsOn (R : Set ℚ) δ J (a x)} ≤ C * Rate J) :
    JumpBound μ a C δ := by
  classical
  let q (n : ℕ) : ℚ := (Encodable.decode n : Option ℚ).getD 1
  let R (n : ℕ) := ((range n).image q).filter fun r => 0 < r
  have hpos (n : ℕ) (r : ℚ) (hr : r ∈ R n) : 0 < r := (mem_filter.mp hr).2
  have hmono : Monotone (fun n => (R n : Set ℚ)) := by
    rintro n m hnm r hr
    obtain ⟨hr₁, hr₂⟩ := mem_filter.mp hr
    obtain ⟨i, hi, hir⟩ := mem_image.mp hr₁
    exact mem_filter.mpr
      ⟨mem_image.mpr ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le hnm), hir⟩, hr₂⟩
  have hunion : (⋃ n, (R n : Set ℚ)) = Set.Ioi 0 := by
    ext r
    constructor
    · intro hr
      obtain ⟨n, hn⟩ := mem_iUnion.mp hr
      exact hpos n _ hn
    · intro hr
      apply mem_iUnion.mpr
      refine ⟨Encodable.encode r+1, mem_filter.mpr ⟨?_, hr⟩⟩
      exact mem_image.mpr ⟨Encodable.encode r, mem_range.mpr (Nat.lt_succ_self _), by simp [q]⟩
  intro J hJ
  let E (n : ℕ) := {x | JumpsOn (R n : Set ℚ) δ J (a x)}
  have hE : Monotone E := by
    intro n m hnm x hx
    obtain ⟨l, r, hlr, ho⟩ := hx
    exact ⟨l, r, fun i => ⟨hmono hnm (hlr i).1, hmono hnm (hlr i).2.1, (hlr i).2.2⟩, ho⟩
  have heq : (⋃ n, E n) = {x | Jumps δ J (a x)} := by
    rw [show (⋃ n, E n) = {x | JumpsOn (⋃ n, (R n : Set ℚ)) δ J (a x)}
      from jumpEventsOn_iUnion hmono δ J, hunion]
    ext x
    change JumpsOn (Set.Ioi (0 : ℚ)) δ J (a x) ↔ Jumps δ J (a x)
    constructor
    · rintro ⟨l, r, hlr, ho⟩
      exact ⟨l, r, fun i => (hlr i).2.2, ho⟩
    · rintro ⟨l, r, hlr, ho⟩
      exact ⟨l, r, fun i => ⟨(hlr i).1, (hlr i).1.trans (hlr i).2.1, hlr i⟩, ho⟩
  rw [← heq]
  apply le_of_tendsto
    ((ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ n, E n))).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := μ) hE))
  exact Eventually.of_forall fun n => h (R n) (hpos n) J hJ

/-- The continuous jump estimate follows with the same constant for a given class and size. -/
theorem continuousJumps_of_discreteJumps (hd : DiscreteJumps.{u}) : ContinuousJumps.{u} := by
  intro d δ hδ
  obtain ⟨C, hC, hdis⟩ := hd d δ hδ
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ T S hclass F G hF hG
  obtain ⟨f, hf, hbF, hF'⟩ := hF.exists_measurable_rep
  obtain ⟨g, hg, hbG, hG'⟩ := hG.exists_measurable_rep
  have huF : UnitInput μ f := ⟨hf.aestronglyMeasurable, Eventually.of_forall hbF⟩
  have huG : UnitInput μ g := ⟨hg.aestronglyMeasurable, Eventually.of_forall hbG⟩
  have hd' (s : ℝ) (_ : 0 < s) : JumpBound μ (disc (T.act s) (S.act s) f g) C δ :=
    hdis Ω μ (T.act s) (S.act s) (T.mp s) (S.mp s) (flow_sample_class hclass s) f g huF huG
  have hr : JumpBound μ (cont T S f g) C δ := by
    apply jumpBound_real_of_rat (Eventually.of_forall (continuousOn_cont_unit hf hg hbF hbG))
    apply rational_jumpBound_of_finite
    intro R hR J hJ
    exact flow_rational_finset_jumps T S hf hg hbF hbG R hR hd' J hJ
  intro J hJ
  have heq : {x | Jumps δ J (cont T S F G x)} =ᵐ[μ] {x | Jumps δ J (cont T S f g x)} :=
    (cont_ae_eq T S hF' hG').mono fun _ hx => Iff.of_eq (congrArg (Jumps δ J) hx)
  rw [measureReal_congr heq]
  exact hr J hJ

end NilpotentActions
end
