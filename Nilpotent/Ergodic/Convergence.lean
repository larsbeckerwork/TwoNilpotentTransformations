module

public import Nilpotent.Ergodic.Sampling

/-!
# Convergence
-/

@[expose] public section

section
open Filter
open scoped Topology

namespace NilpotentActions

variable {ι : Type*} [LinearOrder ι] [Zero ι] {a : ι → ℂ} {δ : ℝ}

/-- If every tail contains a jump then it contains lists of every finite length. -/
theorem jumps_of_tail
    (h : ∀ t : ι, ∃ l r, t ≤ l ∧ 0 < l ∧ l < r ∧ δ < ‖a r - a l‖)
    (t : ι) (J : ℕ) : Jumps δ J a := by
  suffices ∀ J (t : ι), ∃ l r : Fin J → ι,
      (∀ i, t ≤ l i ∧ 0 < l i ∧ l i < r i ∧ δ < ‖a (r i) - a (l i)‖) ∧
      ∀ i j, i < j → r i ≤ l j by
    obtain ⟨l, r, hl, hr⟩ := this J t
    exact ⟨l, r, fun i => (hl i).2, hr⟩
  intro n
  induction n with
  | zero =>
    intro t
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro t
    obtain ⟨u, v, htu, hu, huv, hδ⟩ := h t
    obtain ⟨l, r, hl, hr⟩ := ih v
    refine ⟨Fin.cons u l, Fin.cons v r, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa only [Fin.cons_zero] using And.intro htu ⟨hu, huv, hδ⟩
      · simpa only [Fin.cons_succ] using
          And.intro (htu.trans (huv.le.trans (hl k).1)) (hl k).2
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;>
        refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · intro _
        simpa only [Fin.cons_zero, Fin.cons_succ] using (hl j').1
      · simp
      · intro hij
        simpa only [Fin.cons_succ] using hr i' j' (Fin.succ_lt_succ_iff.mp hij)

theorem cauchy_of_finite_jumps (hpos : ∃ t : ι, 0 < t)
    (h : ∀ m : ℕ, 0 < m → ∃ J : ℕ, ¬ Jumps (1 / (m : ℝ)) J a) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  obtain ⟨t₀, ht₀⟩ := hpos
  let : Nonempty ι := ⟨t₀⟩
  apply CompleteSpace.complete
  change CauchySeq a
  rw [Metric.cauchySeq_iff]
  intro ε hε
  by_contra! hbad
  obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹)
  have hm0 : 0 < m := by
    exact_mod_cast (inv_pos.mpr hε).trans hm
  have hmε : 1 / (m : ℝ) < ε := by
    have hmc : (0 : ℝ) < m := by exact_mod_cast hm0
    apply (div_lt_iff₀ hmc).2
    have hh := (inv_lt_iff_one_lt_mul₀ hε).1 hm
    simpa [mul_comm] using hh
  obtain ⟨J, hJ⟩ := h m hm0
  apply hJ (jumps_of_tail (a := a) ?_ t₀ J)
  intro t
  obtain ⟨i, hi, j, hj, hd⟩ := hbad (max t t₀)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ⟨i, j, (le_max_left _ _).trans hi, ht₀.trans_le ((le_max_right _ _).trans hi),
      hij, hmε.trans_le (by simpa [dist_eq_norm, norm_sub_rev] using hd)⟩
  · subst j
    simp at hd
    exact (not_lt_of_ge hd hε).elim
  · exact ⟨j, i, (le_max_left _ _).trans hj, ht₀.trans_le ((le_max_right _ _).trans hj),
      hij, hmε.trans_le (by simpa [dist_eq_norm] using hd)⟩

end NilpotentActions
end

section
open Filter MeasureTheory
open scoped Topology
namespace NilpotentActions

theorem rate_tendsto_zero : Tendsto Rate atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => Real.log 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h₂ : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using h₁.add h₂)
  · exact Eventually.of_forall fun n => div_nonneg
      (Real.log_nonneg (show (1 : ℝ) ≤ 2 + (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]))
      (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < n := by linarith
    change Real.log (2 + (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      Real.log 2 / Real.sqrt (n : ℝ) + Real.log (n : ℝ) / Real.sqrt (n : ℝ)
    rw [← add_div, ← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith))
      (Real.sqrt_nonneg _)

/-- A jump bound on every reciprocal scale implies an almost-everywhere limit. -/
theorem ae_converges_of_jumpBounds {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    [Zero ι] {μ : Measure Ω} [IsFiniteMeasure μ] {a : Ω → ι → ℂ}
    (hpos : ∃ t : ι, 0 < t)
    (h : ∀ m : ℕ, 0 < m → ∃ C : ℝ, JumpBound μ a C (1 / (m : ℝ))) :
    ConvergesAE μ a := by
  have hm (m : ℕ) (hm0 : 0 < m) : ∀ᵐ x ∂μ, ∃ J, ¬ Jumps (1 / (m : ℝ)) J (a x) := by
    obtain ⟨C, hC⟩ := h m hm0
    let E := {x | ∀ J, Jumps (1 / (m : ℝ)) J (a x)}
    have hh : μ.real E ≤ 0 := by
      have hlim : Tendsto (fun J => C * Rate J) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul rate_tendsto_zero
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with J hJ
      exact (measureReal_mono (μ := μ) (s₁ := E)
        (s₂ := {x | Jumps (1 / (m : ℝ)) J (a x)}) (fun _ hx => hx J)).trans (hC J hJ)
    have hz : μ E = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
        (le_antisymm hh ENNReal.toReal_nonneg)
    have hgood : ∀ᵐ x ∂μ, x ∉ E := by
      rw [ae_iff]
      simpa using hz
    filter_upwards [hgood] with x hx
    simpa [E] using hx
  have hgood : ∀ᵐ x ∂μ, ∀ m : ℕ, 0 < m → ∃ J, ¬ Jumps (1 / (m : ℝ)) J (a x) := by
    rw [ae_all_iff]
    intro m
    by_cases hm0 : 0 < m
    · filter_upwards [hm m hm0] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ h' => (hm0 h').elim
  filter_upwards [hgood] with x hx using cauchy_of_finite_jumps hpos hx

end NilpotentActions
end

noncomputable section
open MeasureTheory
namespace NilpotentActions

variable {Ω : Type*}

def orbitSum (U : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, f ((U^[i]) x)

def prefixMax (U : Ω → Ω) (f : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max (prefixMax U f n x) (orbitSum U f (n+1) x)

theorem prefix_succ (U : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    orbitSum U f (n+1) x = f x + orbitSum U f n (U x) := by
  unfold orbitSum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]

theorem prefixMax_succ (U : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    prefixMax U f (n+1) x = max 0 (f x + prefixMax U f n (U x)) := by
  induction n with
  | zero => simp [prefixMax, orbitSum]
  | succ n ih =>
    change max (prefixMax U f (n+1) x) (orbitSum U f (n+2) x) = _
    rw [ih, show n+2 = n+1+1 by rfl, prefix_succ, max_assoc, ← add_max]
    rfl

theorem prefixMax_nonneg (U : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :
    0 ≤ prefixMax U f n x := by
  cases n with
  | zero => rfl
  | succ n => rw [prefixMax_succ]; exact le_max_left _ _

theorem prefix_le_prefixMax (U : Ω → Ω) (f : Ω → ℝ) {n K : ℕ} (h : n ≤ K) (x : Ω) :
    orbitSum U f n x ≤ prefixMax U f K x := by
  induction K with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp [orbitSum, prefixMax]
  | succ K ih =>
    rcases lt_or_eq_of_le h with h' | rfl
    · exact (ih (Nat.le_of_lt_succ h')).trans (le_max_left _ _)
    · exact le_max_right _ _

variable [MeasurableSpace Ω]

theorem prefixMax_integrable {μ : Measure Ω} {U : Ω → Ω} (hU : MeasurePreserving U μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) : Integrable (prefixMax U f n) μ := by
  induction n with
  | zero => exact integrable_zero Ω ℝ μ
  | succ n ih =>
    simp only [show prefixMax U f (n+1) = fun x => max 0 (f x + prefixMax U f n (U x)) from
      funext (prefixMax_succ U f n)]
    have h := (hf.add (hU.integrable_comp_of_integrable ih)).pos_part
    simpa only [max_comm, Function.comp_apply, Pi.add_apply] using h

theorem measurable_prefixMax {U : Ω → Ω} (hU : Measurable U)
    {f : Ω → ℝ} (hf : Measurable f) (K : ℕ) : Measurable (prefixMax U f K) := by
  induction K with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [show prefixMax U f (k+1) = fun x => max 0 (f x + prefixMax U f k (U x)) from
      funext (prefixMax_succ U f k)]
    exact measurable_const.max (hf.add (ih.comp hU))

/-- The finite maximal ergodic integral inequality. -/
theorem integral_nonneg_on_pos_prefixMax {μ : Measure Ω} {U : Ω ≃ᵐ Ω}
    (hU : MeasurePreserving U μ μ) {f : Ω → ℝ} (hf : Integrable f μ) (hm : Measurable f)
    (K : ℕ) : 0 ≤ ∫ x in {x | 0 < prefixMax U f K x}, f x ∂μ := by
  classical
  let E := {x | 0 < prefixMax U f K x}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_prefixMax U.measurable hm K)
  rw [← integral_indicator hE]
  have hint := prefixMax_integrable hU hf K
  have hintU := hU.integrable_comp_of_integrable hint
  calc
    0 = ∫ x, (prefixMax U f K x - prefixMax U f K (U x)) ∂μ := by
      change 0 = ∫ x, (prefixMax U f K x - (prefixMax U f K ∘ U) x) ∂μ
      rw [integral_sub hint hintU]
      simp only [Function.comp_apply, hU.integral_comp' (prefixMax U f K), sub_self]
    _ ≤ _ := integral_mono (hint.sub hintU) (hf.indicator hE) (by
      intro x
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        change prefixMax U f K x - prefixMax U f K (U x) ≤ f x
        change 0 < prefixMax U f K x at hx
        cases K with
        | zero => simp [prefixMax] at hx
        | succ k =>
          rw [prefixMax_succ] at hx ⊢
          have hp : 0 < f x + prefixMax U f k (U x) := by
            simpa only [lt_max_iff, lt_irrefl, false_or] using hx
          rw [max_eq_right hp.le]
          have hs : prefixMax U f k (U x) ≤ prefixMax U f (k+1) (U x) :=
            le_max_left _ _
          linarith
      · rw [Set.indicator_of_notMem hx]
        change ¬ 0 < prefixMax U f K x at hx
        linarith [prefixMax_nonneg U f K (U x)])

/-- Weak type (1,1) for the maximum over the first K discrete averages. -/
theorem measure_firstAverages_gt {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω ≃ᵐ Ω}
    (hU : MeasurePreserving U μ μ) {g : Ω → ℝ} (hg : Integrable g μ)
    (hgm : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) (K : ℕ) {threshold : ℝ} (hposThreshold : 0 < threshold) :
    μ.real {x | ∃ n : ℕ, 0 < n ∧ n ≤ K ∧ threshold < orbitSum U g n x / n}
      ≤ (∫ x, g x ∂μ) / threshold := by
  let f := fun x => g x - threshold
  let E := {x | 0 < prefixMax U f K x}
  have hf : Integrable f μ := hg.sub (integrable_const _)
  have hfm : Measurable f := hgm.sub measurable_const
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_prefixMax U.measurable hfm K)
  have hsub : {x | ∃ n : ℕ, 0 < n ∧ n ≤ K ∧ threshold < orbitSum U g n x / n} ⊆ E := by
    rintro x ⟨n, hn, hnK, hnx⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hxp : 0 < orbitSum U f n x := by
      unfold orbitSum
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hh := (lt_div_iff₀ hn').mp hnx
      unfold orbitSum at hh
      rwa [sub_pos, mul_comm]
    exact hxp.trans_le (prefix_le_prefixMax U f hnK x)
  have hh := integral_nonneg_on_pos_prefixMax hU hf hfm K
  change 0 ≤ ∫ x in E, (g x - threshold) ∂μ at hh
  rw [integral_sub hg.integrableOn (integrable_const threshold).integrableOn, setIntegral_const,
    smul_eq_mul] at hh
  have hle : (∫ x in E, g x ∂μ) ≤ ∫ x, g x ∂μ :=
    setIntegral_le_integral hg (Filter.Eventually.of_forall hg₀)
  have hfin : μ.real E ≤ (∫ x, g x ∂μ) / threshold := by
    apply (le_div_iff₀ hposThreshold).2
    linarith
  exact (measureReal_mono hsub).trans hfin

end NilpotentActions
end

section
open MeasureTheory
open scoped ENNReal
namespace NilpotentActions

/-- On a finite measure space we may lower one exponent to make the pair conjugate. -/
theorem Admissible.exists_conjugate {p q : ℝ≥0∞} (h : Admissible p q) :
    ∃ r : ℝ≥0∞, r ≤ q ∧ p.HolderConjugate r := by
  obtain ⟨hp, _, hpq⟩ := h
  refine ⟨(1-p⁻¹)⁻¹, ?_, ENNReal.HolderConjugate.inv_one_sub_inv' hp⟩
  have hp' := ENNReal.inv_le_one.mpr hp
  apply ENNReal.inv_le_inv.mp
  rw [inv_inv]
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top hp') hpq

theorem Admissible.memLp_conjugate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} (h : Admissible p q) {G : Ω → ℂ}
    (hg : MemLp G q μ) : ∃ r : ℝ≥0∞, MemLp G r μ ∧ p.HolderConjugate r := by
  obtain ⟨r, hr, hp⟩ := h.exists_conjugate
  exact ⟨r, hg.mono_exponent hr, hp⟩

/-- The finite-exponent Hölder estimate used for orbit averages. -/
theorem integral_norm_product_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℝ} (hpq : p.HolderConjugate q) {F G : Ω → ℂ}
    (hf : MemLp F (ENNReal.ofReal p) μ) (hg : MemLp G (ENNReal.ofReal q) μ) :
    (∫ x, ‖F x * G x‖ ∂μ) ≤
      (∫ x, ‖F x‖ ^ p ∂μ) ^ (1/p) * (∫ x, ‖G x‖ ^ q ∂μ) ^ (1/q) := by
  simp only [norm_mul]
  exact integral_mul_norm_le_Lp_mul_Lq hpq hf hg

/-- The endpoint estimate keeps the uniform bound as a real scalar. -/
theorem integral_norm_product_le_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → ℂ} {B : ℝ} (hf : Integrable F μ) (hg : AEStronglyMeasurable G μ)
    (hb : ∀ᵐ x ∂μ, ‖G x‖ ≤ B) :
    (∫ x, ‖F x * G x‖ ∂μ) ≤ (∫ x, ‖F x‖ ∂μ) * B := by
  have hm : AEStronglyMeasurable (fun x => ‖F x * G x‖) μ :=
    (hf.aestronglyMeasurable.mul hg).norm
  have hi : Integrable (fun x => ‖F x‖ * B) μ := hf.norm.mul_const B
  have hdom : ∀ᵐ x ∂μ, ‖‖F x * G x‖‖ ≤ ‖F x‖ * B := by
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  rw [← integral_mul_const]
  exact integral_mono_ae (hi.mono' hm hdom) hi (by
    filter_upwards [hdom] with x hx
    simpa only [Real.norm_of_nonneg (norm_nonneg (_ : ℂ))] using hx)

end NilpotentActions
end

section
open MeasureTheory Filter Set
open scoped ENNReal
namespace NilpotentActions

/-- Hölder's inequality with the probability normalization of a discrete prefix. -/
theorem norm_prefix_product_le {f g : ℕ → ℂ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {n : ℕ} (hn : 0 < n) :
    ‖(n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, (f i * g i)‖ ≤
      ((∑ i ∈ Finset.range n, ‖f i‖ ^ p) / n) ^ (1/p) *
      ((∑ i ∈ Finset.range n, ‖g i‖ ^ q) / n) ^ (1/q) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hpq' : (1/p : ℝ) + 1/q = 1 := by
    simpa only [one_div, inv_one] using hpq.inv_add_inv_eq_inv
  let F := ∑ i ∈ Finset.range n, ‖f i‖ ^ p
  let G := ∑ i ∈ Finset.range n, ‖g i‖ ^ q
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hprod : ‖∑ i ∈ Finset.range n, (f i * g i)‖ ≤ F ^ (1/p) * G ^ (1/q) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    exact Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  change _ ≤ (F/n) ^ (1/p) * (G/n) ^ (1/q)
  rw [Real.div_rpow hF hnr.le, Real.div_rpow hG hnr.le, div_mul_div_comm,
    ← Real.rpow_add hnr, hpq', Real.rpow_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hnr.le)

/-- Hölder's inequality for a normalized positive-length time interval. -/
theorem norm_time_product_le {f g : ℝ → ℂ} {p q R : ℝ} (hpq : p.HolderConjugate q)
    (hR : 0 < R) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Icc 0 R)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Icc 0 R))) :
    ‖(R : ℂ)⁻¹ * ∫ t in Icc 0 R, f t * g t‖ ≤
      ((∫ t in Icc 0 R, ‖f t‖ ^ p) / R) ^ (1/p) *
      ((∫ t in Icc 0 R, ‖g t‖ ^ q) / R) ^ (1/q) := by
  have hpq' : (1/p : ℝ) + 1/q = 1 := by
    simpa only [one_div, inv_one] using hpq.inv_add_inv_eq_inv
  have hF : 0 ≤ ∫ t in Icc 0 R, ‖f t‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hG : 0 ≤ ∫ t in Icc 0 R, ‖g t‖ ^ q :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hprod := (norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 R))
    (fun t => f t * g t)).trans (integral_norm_product_le hpq hf hg)
  rw [Real.div_rpow hF hR.le, Real.div_rpow hG hR.le, div_mul_div_comm,
    ← Real.rpow_add hR, hpq', Real.rpow_one]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hR.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The joint map that keeps time and applies the flow on each time fibre. -/
theorem flow_skew_measurePreserving (T : Flow μ) (ν : Measure ℝ) :
    MeasurePreserving (fun p : ℝ × Ω => (p.1, T.act p.1 p.2)) (ν.prod μ) (ν.prod μ) := by
  let Φ := fun p : ℝ × Ω => (p.1, T.act p.1 p.2)
  have hm : Measurable Φ := measurable_fst.prodMk T.joint
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro t
  let sₜ := (fun x => (t,x)) ⁻¹' s
  have hst : MeasurableSet sₜ := (measurable_const.prodMk measurable_id) hs
  change μ ((T.act t) ⁻¹' sₜ) = μ sₜ
  exact (T.mp t).1.measure_preimage hst.nullMeasurableSet

theorem flow_product_locallyIntegrable (T S : Flow μ) {p q : ℝ≥0∞}
    (hpq : Admissible p q) {F G : Ω → ℂ} (hf : MemLp F p μ) (hg : MemLp G q μ) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, IntegrableOn
      (fun t => F (T.act t x) * G (S.act t x)) (Icc 0 R) volume := by
  obtain ⟨r, hgr, hpr⟩ := hpq.memLp_conjugate hg
  let : ENNReal.HolderConjugate p r := hpr
  have hN (N : ℕ) : ∀ᵐ x ∂μ, IntegrableOn
      (fun t => F (T.act t x) * G (S.act t x)) (Icc 0 (N : ℝ)) volume := by
    let ν := (volume : Measure ℝ).restrict (Icc 0 (N : ℝ))
    let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    have hF : MemLp (fun z : ℝ × Ω => F (T.act z.1 z.2)) p (ν.prod μ) :=
      (hf.comp_snd ν).comp_measurePreserving (flow_skew_measurePreserving T ν)
    have hG : MemLp (fun z : ℝ × Ω => G (S.act z.1 z.2)) r (ν.prod μ) :=
      (hgr.comp_snd ν).comp_measurePreserving (flow_skew_measurePreserving S ν)
    have hprod : Integrable (fun z : ℝ × Ω => F (T.act z.1 z.2) * G (S.act z.1 z.2))
        (ν.prod μ) := memLp_one_iff_integrable.mp (hF.fun_mul hG)
    exact hprod.prod_left_ae
  have hbig := ae_all_iff.mpr hN
  filter_upwards [hbig] with x hx R
  obtain ⟨N, hRN⟩ := exists_nat_gt R
  exact (hx N).mono_set (Icc_subset_Icc_right hRN.le)

/-- A finite spatial Lp norm gives locally finite time Lp norms on a common conull set. -/
theorem flow_memLp_time_sections (T : Flow μ) {p : ℝ} (hp : 0 < p) {f : Ω → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hm : Measurable f) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, MemLp (fun t => f (T.act t x)) (ENNReal.ofReal p)
      (volume.restrict (Icc 0 R)) := by
  have hf' : Integrable (fun x => ‖f x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top
  have hN (N : ℕ) : ∀ᵐ x ∂μ, IntegrableOn (fun t => ‖f (T.act t x)‖ ^ p) (Icc 0 (N : ℝ)) := by
    let ν : Measure ℝ := volume.restrict (Icc 0 (N : ℝ))
    let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    have hi : Integrable (fun z : ℝ × Ω => ‖f (T.act z.1 z.2)‖ ^ p) (ν.prod μ) :=
      (flow_skew_measurePreserving T ν).integrable_comp_of_integrable (hf'.comp_snd ν)
    exact hi.prod_left_ae
  filter_upwards [ae_all_iff.mpr hN] with x hx R
  obtain ⟨N, hRN⟩ := exists_nat_gt R
  have hmeas : Measurable (fun t => f (T.act t x)) :=
    hm.comp (T.joint.comp (measurable_id.prodMk measurable_const))
  apply (integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by simp [hp]) ENNReal.ofReal_ne_top).1
  change IntegrableOn (fun t => ‖f (T.act t x)‖ ^ (ENNReal.ofReal p).toReal) (Icc 0 R)
  rw [ENNReal.toReal_ofReal hp.le]
  exact (hx N).mono_set (Icc_subset_Icc_right hRN.le)

theorem norm_time_product_le_of_bound {f g : ℝ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (Icc 0 R)) (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 R)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 R), ‖g t‖ ≤ B) :
    ‖(R : ℂ)⁻¹ * ∫ t in Icc 0 R, f t * g t‖ ≤ ((∫ t in Icc 0 R, ‖f t‖) / R) * B := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  exact (norm_integral_le_integral_norm _).trans (integral_norm_product_le_of_ae_bound hf hg hb)

theorem norm_prefix_product_le_of_bound {f g : ℕ → ℂ} {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hb : ∀ i < n, ‖g i‖ ≤ B) :
    ‖(n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, (f i * g i)‖ ≤
      ((∑ i ∈ Finset.range n, ‖f i‖) / n) * B := by
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb i (Finset.mem_range.mp hi)) (norm_nonneg _)

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology
namespace NilpotentActions

/-- Weak type (1,1) for the maximum over all positive discrete averaging times. -/
theorem measure_discreteMax_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω ≃ᵐ Ω} (hU : MeasurePreserving U μ μ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hgm : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {threshold : ℝ} (hposThreshold : 0 < threshold) :
    μ.real {x | ∃ n : ℕ, 0 < n ∧ threshold < orbitSum U g n x / n}
      ≤ (∫ x, g x ∂μ) / threshold := by
  let E (K : ℕ) := {x | ∃ n : ℕ, 0 < n ∧ n ≤ K ∧ threshold < orbitSum U g n x / n}
  have hm : Monotone E := by
    rintro K L hKL x ⟨n, hn, hnK, hx⟩
    exact ⟨n, hn, hnK.trans hKL, hx⟩
  have heq : {x | ∃ n : ℕ, 0 < n ∧ threshold < orbitSum U g n x / n} = ⋃ K, E K := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨n, hn, hx⟩ => ⟨n, n, hn, le_rfl, hx⟩,
      fun ⟨_, n, hn, _, hx⟩ => ⟨n, hn, hx⟩⟩
  rw [heq]
  apply le_of_tendsto
    ((ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ K, E K))).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := μ) hm))
  exact Eventually.of_forall fun K => measure_firstAverages_gt hU hg hgm hg₀ K hposThreshold

private def flowChunk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Flow μ) (g : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, g (T.act t x)

/-- Weak type (1,1) for flow averages over times at least one. -/
theorem measure_flowMax_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (T : Flow μ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hgm : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {threshold : ℝ} (hthreshold : 0 < threshold) :
    μ.real {x | ∃ R : ℝ, 1 ≤ R ∧ threshold < (∫ t in Icc 0 R, g (T.act t x)) / R}
      ≤ 2 * (∫ x, g x ∂μ) / threshold := by
  let U := (T.mp 1).toMeasurableEquiv
  have hU : MeasurePreserving U μ μ := (T.mp 1).1
  let D (p : ℝ × Ω) := g (T.act p.1 p.2)
  have hmD : Measurable D := hgm.comp T.joint
  have hdi (n : ℕ) : Integrable D ((volume.restrict (Icc 0 (n : ℝ))).prod μ) := by
    let ν : Measure ℝ := volume.restrict (Icc 0 (n : ℝ))
    let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    exact (flow_skew_measurePreserving T ν).integrable_comp_of_integrable (hg.comp_snd ν)
  have hdi₁ : Integrable D ((volume.restrict (Icc 0 (1 : ℝ))).prod μ) := by simpa using hdi 1
  have hmeas : Measurable (flowChunk T g) := hmD.stronglyMeasurable.integral_prod_left'.measurable
  have hchunk : Integrable (flowChunk T g) μ := hdi₁.integral_prod_right
  have hnonneg : ∀ x, 0 ≤ flowChunk T g x := fun x => integral_nonneg fun t => hg₀ _
  have hmass : (∫ x, flowChunk T g x ∂μ) = ∫ x, g x ∂μ := by
    change (∫ x, ∫ t in Icc (0 : ℝ) 1, D (t,x) ∂volume ∂μ) = _
    let ν : Measure ℝ := volume.restrict (Icc 0 1)
    have hswap : Integrable (Function.uncurry fun x t => D (t,x)) (μ.prod ν) := hdi₁.swap
    rw [integral_integral_swap hswap]
    have hsame (t : ℝ) : (∫ x, D (t,x) ∂μ) = ∫ x, g x ∂μ := by
      let e := (T.mp t).toMeasurableEquiv
      have he : MeasurePreserving e μ μ := (T.mp t).1
      change (∫ x, g (e x) ∂μ) = _
      exact he.integral_comp' g
    simp [hsame, ν, Measure.real, Real.volume_Icc]
  have hlocal (n : ℕ) : ∀ᵐ x ∂μ, IntegrableOn (fun t => D (t,x)) (Icc 0 (n : ℝ)) :=
    (hdi n).prod_left_ae
  have hsub : ∀ᵐ x ∂μ,
      x ∈ {x | ∃ R : ℝ, 1 ≤ R ∧ threshold < (∫ t in Icc 0 R, D (t,x)) / R} →
      x ∈ {x | ∃ n : ℕ, 0 < n ∧ threshold/2 < orbitSum U (flowChunk T g) n x / n} := by
    filter_upwards [ae_all_iff.mpr hlocal] with x hx
    have hpower (n : ℕ) : (U^[n]) x = T.act (n : ℝ) x := by
      change ((fun y => T.act 1 y)^[n]) x = _
      rw [← Equiv.Perm.coe_pow, ← T.act_nat_mul 1 n, mul_one]
    have hstep (n : ℕ) : flowChunk T g ((U^[n]) x) =
        ∫ t in (n : ℝ)..(n : ℝ)+1, D (t,x) := by
      rw [hpower, flowChunk, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      have heq (t : ℝ) : g (T.act t (T.act (n : ℝ) x)) = D (t+(n : ℝ),x) := by
        change _ = g (T.act (t+(n : ℝ)) x)
        rw [T.add, Equiv.Perm.mul_apply]
      simp_rw [heq]
      have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
        (fun t => D (t,x)) (n : ℝ)
      rw [zero_add, add_comm (1 : ℝ)] at hshift
      exact hshift
    have hsum (n : ℕ) : orbitSum U (flowChunk T g) n x = ∫ t in 0..(n : ℝ), D (t,x) := by
      induction n with
      | zero => simp [orbitSum]
      | succ n ih =>
        have hi : IntegrableOn (fun t => D (t,x)) (Ioc 0 ((n : ℝ)+1)) volume := by
          apply (show IntegrableOn (fun t => D (t,x)) (Icc 0 ((n : ℝ)+1)) volume by
            simpa only [Nat.cast_succ] using hx (n+1)).mono_set Ioc_subset_Icc_self
        have h₁ : IntervalIntegrable (fun t => D (t,x)) volume 0 (n : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2
            (hi.mono_set (Ioc_subset_Ioc_right (by linarith)))
        have h₂ : IntervalIntegrable (fun t => D (t,x)) volume (n : ℝ) ((n : ℝ)+1) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
            (hi.mono_set (Ioc_subset_Ioc_left (by positivity)))
        unfold orbitSum at ih ⊢
        rw [sum_range_succ, ih, hstep, Nat.cast_succ,
          intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    rintro ⟨R, hR, hbad⟩
    let n := ⌈R⌉₊
    have hRn : R ≤ (n : ℝ) := Nat.le_ceil R
    have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hnR : (n : ℝ) ≤ 2*R := by
      have hlt : (n : ℝ) < R+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hIR : (∫ t in Icc 0 R, D (t,x)) ≤ orbitSum U (flowChunk T g) n x := by
      rw [hsum, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set ((hx n).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => hg₀ _) (Ioc_subset_Ioc_right hRn).eventuallySubset
    have h₁ := (lt_div_iff₀ (show 0 < R by linarith)).mp hbad
    refine ⟨n, hn, (lt_div_iff₀ (by exact_mod_cast hn)).2 ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hnR (show 0 ≤ threshold/2 by positivity)]
  calc
    _ ≤ μ.real {x | ∃ n : ℕ, 0 < n ∧ threshold/2 < orbitSum U (flowChunk T g) n x / n} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ (∫ x, flowChunk T g x ∂μ) / (threshold/2) :=
      measure_discreteMax_gt hU hchunk hmeas hnonneg (by positivity)
    _ = _ := by rw [hmass]; ring

end NilpotentActions
end

section
open Filter MeasureTheory Set
open scoped Topology
namespace NilpotentActions

/-- A decreasing sequence of nonnegative errors with vanishing superlevel measures
    at all reciprocal scales tends to zero almost everywhere. -/
theorem ae_tendsto_zero_of_antitone_superlevels {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {e : ℕ → Ω → ℝ}
    (h0 : ∀ᵐ x ∂μ, ∀ n, 0 ≤ e n x) (hmono : ∀ᵐ x ∂μ, Antitone fun n => e n x)
    (h : ∀ m : ℕ, 0 < m →
      Tendsto (fun n => μ.real {x | 1 / (m : ℝ) < e n x}) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => e n x) atTop (𝓝 0) := by
  have hfinite (m : ℕ) (hm : 0 < m) :
      ∀ᵐ x ∂μ, ∃ n, e n x ≤ 1 / (m : ℝ) := by
    let E := {x | ∀ n, 1 / (m : ℝ) < e n x}
    have hE : μ.real E ≤ 0 := by
      apply ge_of_tendsto (h m hm)
      exact Eventually.of_forall fun n => measureReal_mono (s₁ := E)
        (s₂ := {x | 1 / (m : ℝ) < e n x}) (fun _ hx => hx n)
    have hz : μ E = 0 := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
      (le_antisymm hE ENNReal.toReal_nonneg)
    have hae : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hz
    filter_upwards [hae] with x hx
    simpa [E, not_lt] using hx
  have hall : ∀ᵐ x ∂μ, ∀ m : ℕ, 0 < m → ∃ n, e n x ≤ 1 / (m : ℝ) := by
    rw [ae_all_iff]
    intro m
    by_cases hm : 0 < m
    · filter_upwards [hfinite m hm] with _ hx using fun _ => hx
    · exact Eventually.of_forall fun _ hm' => (hm hm').elim
  filter_upwards [h0, hmono, hall] with x hx hxm hxo
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hm0 : 0 < m := by exact_mod_cast (inv_pos.mpr hε).trans hm
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm0
  have hε' : 1 / (m : ℝ) < ε :=
    (div_lt_iff₀ hmc).2 (by
      simpa only [mul_comm] using (inv_lt_iff_one_lt_mul₀ hε).mp hm)
  obtain ⟨n, hn⟩ := hxo m hm0
  refine ⟨n, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx k)]
  exact ((hxm hk).trans hn).trans_lt hε'

/-- If positive integrable orbit errors go to zero in integral, they are uniformly
    small along almost every orbit after a suitable cutoff. -/
theorem ae_orbit_errors_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : Ω ≃ᵐ Ω} (hU : MeasurePreserving U μ μ)
    {g : ℕ → Ω → ℝ} (hi : ∀ k, Integrable (g k) μ) (hm : ∀ k, Measurable (g k))
    (hpos : ∀ k x, 0 ≤ g k x)
    (hlim : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      orbitSum U (g k) n x / n < ε := by
  have hone (m : ℕ) (hm0 : 0 < m) : ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      orbitSum U (g k) n x / n ≤ 1 / (m : ℝ) := by
    have hmc : (0 : ℝ) < m := by exact_mod_cast hm0
    let δ := 1 / (m : ℝ)
    have hδ : 0 < δ := div_pos zero_lt_one hmc
    let E := {x | ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ δ < orbitSum U (g k) n x / n}
    have ht : Tendsto (fun k => (∫ x, g k x ∂μ) / δ) atTop (𝓝 0) := by
      simpa using hlim.div_const δ
    have hE : μ.real E ≤ 0 := by
      apply ge_of_tendsto ht
      exact Eventually.of_forall fun k =>
        (measureReal_mono (s₁ := E)
          (s₂ := {x | ∃ n : ℕ, 0 < n ∧ δ < orbitSum U (g k) n x / n})
          (fun _ hx => hx k)).trans (measure_discreteMax_gt hU (hi k) (hm k) (hpos k) hδ)
    have hz : μ E = 0 := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
      (le_antisymm hE ENNReal.toReal_nonneg)
    have hae : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hz
    filter_upwards [hae] with x hx
    simpa [E, δ, not_lt] using hx
  have hall : ∀ᵐ x ∂μ, ∀ m : ℕ, 0 < m → ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      orbitSum U (g k) n x / n ≤ 1 / (m : ℝ) := by
    rw [ae_all_iff]
    intro m
    by_cases hm0 : 0 < m
    · filter_upwards [hone m hm0] with _ hx using fun _ => hx
    · exact Eventually.of_forall fun _ hm' => (hm0 hm').elim
  filter_upwards [hall] with x hx ε hε
  obtain ⟨m, hm'⟩ := exists_nat_gt ε⁻¹
  have hm0 : 0 < m := by exact_mod_cast (inv_pos.mpr hε).trans hm'
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm0
  have hε' : 1 / (m : ℝ) < ε :=
    (div_lt_iff₀ hmc).2 (by
      simpa only [mul_comm] using (inv_lt_iff_one_lt_mul₀ hε).mp hm')
  obtain ⟨k, hk⟩ := hx m hm0
  exact ⟨k, fun n hn => (hk n hn).trans_lt hε'⟩

/-- A uniform weak estimate makes the family pointwise bounded almost everywhere. -/
theorem ae_uniform_bound_of_weak {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → ι → ℝ} {K : ℝ}
    (h : ∀ r > (0 : ℝ), μ.real {x | ∃ t, r < A x t} ≤ K/r) :
    ∀ᵐ x ∂μ, ∃ B > (0 : ℝ), ∀ t, A x t ≤ B := by
  let E := {x | ∀ n : ℕ, ∃ t, (n+1 : ℝ) < A x t}
  have hlim : Tendsto (fun n : ℕ => K / (n+1 : ℝ)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
      intro n
      linarith
    rw [show (fun n : ℕ => K / (n+1 : ℝ)) =
        (fun n : ℕ => K * (((fun r : ℝ => r⁻¹) ∘ fun k : ℕ => (k : ℝ)+1) n)) by
      funext n
      simp only [Function.comp_apply, div_eq_mul_inv]]
    rw [← mul_zero K]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htop)
  have hm : μ.real E ≤ 0 := by
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun n =>
      (measureReal_mono (s₁ := E) (s₂ := {x | ∃ t, (n+1 : ℝ) < A x t})
        (fun x hx => hx n)).trans (h _ (by positivity))
  have hz : μ E = 0 := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
    (le_antisymm hm ENNReal.toReal_nonneg)
  have hae : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hz
  filter_upwards [hae] with x hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ t, A x t ≤ (n+1 : ℝ) := by simpa [E, not_lt] using hx
  exact ⟨n+1, by positivity, hn⟩

/-- The tail integrals of a nonnegative integrable function tend to zero. -/
theorem integral_norm_tail_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℂ} (hF : Measurable F) {g : Ω → ℝ} (hg : Integrable g μ)
    (hgn : ∀ x, 0 ≤ g x) : Tendsto
      (fun k : ℕ => ∫ x, {x | (k : ℝ) < ‖F x‖}.indicator g x ∂μ) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ by simp]
  apply tendsto_integral_filter_of_dominated_convergence g
  · exact Eventually.of_forall fun k =>
      (hg.indicator (measurableSet_lt measurable_const hF.norm)).aestronglyMeasurable
  · exact Eventually.of_forall fun k => Eventually.of_forall fun x => by
      by_cases hx : x ∈ {x | (k : ℝ) < ‖F x‖}
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (hgn x)]
      · rw [indicator_of_notMem hx, norm_zero]
        exact hgn x
  · exact hg
  · exact Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      obtain ⟨k, hk⟩ := exists_nat_gt ‖F x‖
      filter_upwards [eventually_ge_atTop k] with n hn
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
      have hx : x ∉ {x | (n : ℝ) < ‖F x‖} := not_lt_of_ge (hk.le.trans hkn)
      exact (indicator_of_notMem hx g).symm

/-- Weak estimates with vanishing constants give uniform decay along an antitone family. -/
theorem ae_uniform_decay_of_weak {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ℕ → Ω → ι → ℝ} {K : ℕ → ℝ}
    (hm : ∀ᵐ x ∂μ, ∀ t, Antitone (fun k => A k x t)) (hK : Tendsto K atTop (𝓝 0))
    (h : ∀ k r, 0 < r → μ.real {x | ∃ t, r < A k x t} ≤ K k/r) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ t, A j x t < ε := by
  have hr (m : ℕ) : ∀ᵐ x ∂μ, ∃ k, ∀ t, A k x t ≤ 1 / ((m : ℝ)+1) := by
    let r := 1/((m : ℝ)+1)
    let E := {x | ∀ k, ∃ t, r < A k x t}
    have hlim : Tendsto (fun k => K k/r) atTop (𝓝 0) := by simpa using hK.div_const r
    have hE : μ.real E ≤ 0 := by
      apply ge_of_tendsto hlim
      exact Eventually.of_forall fun k =>
        (measureReal_mono (s₁ := E) (s₂ := {x | ∃ t, r < A k x t}) (fun _ hx => hx k)).trans
          (h k r (by positivity))
    have hz := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
      (le_antisymm hE ENNReal.toReal_nonneg)
    have hae : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hz
    filter_upwards [hae] with x hx
    simpa [E, r, not_lt] using hx
  filter_upwards [ae_all_iff.mpr hr, hm] with x hx hmono ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hmlt : ε⁻¹ < (m : ℝ)+1 := by linarith
  have hh : 1/((m : ℝ)+1) < ε := (div_lt_iff₀ (by positivity)).2 (by
    simpa only [mul_comm] using (inv_lt_iff_one_lt_mul₀ hε).mp hmlt)
  obtain ⟨k, hk⟩ := hx m
  exact ⟨k, fun j hj t => ((hmono t hj).trans (hk t)).trans_lt hh⟩

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

private theorem sum_residue_classes {A : Type*} [AddCommMonoid A] (f : ℕ → A) (r m : ℕ) :
    (∑ n ∈ range (r*m), f n) = ∑ a ∈ range r, ∑ j ∈ range m, f (r*j+a) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp_rw [sum_range_succ]
      rw [sum_add_distrib]

/-- Split an averaging interval into residue classes, keeping the two actions separate. -/
theorem disc_residue_classes {Ω : Type*} (U V : Equiv.Perm Ω) (F G : Ω → ℂ)
    (x : Ω) (r m : ℕ) :
    disc U V F G x (r*m) = (r : ℂ)⁻¹ * ∑ a ∈ range r,
      disc (U^r) (V^r) (F ∘ ⇑(U^a)) (G ∘ ⇑(V^a)) x m := by
  have hs (a : ℕ) :
      (∑ j ∈ range m, F ((U^(r*j+a)) x) * G ((V^(r*j+a)) x)) =
        ∑ j ∈ range m, F ((U^a) (((U^r)^j) x)) * G ((V^a) (((V^r)^j) x)) := by
    apply sum_congr rfl
    intro j _
    rw [show r*j+a = a+r*j by omega, pow_add, pow_add, pow_mul, pow_mul]
    rfl
  unfold disc
  rw [sum_residue_classes, Nat.cast_mul, mul_inv_rev]
  simp_rw [Function.comp_apply, hs]
  rw [← mul_sum, ← mul_assoc, mul_comm (r : ℂ)⁻¹]

theorem preserves_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Equiv.Perm Ω} (hU : Preserves μ U) (a : ℕ) : Preserves μ (U^a) := by
  have hpow (h : MeasurePreserving U μ μ) : MeasurePreserving (U^a : Equiv.Perm Ω) μ μ := by
    simpa only [Equiv.Perm.coe_pow] using h.iterate a
  refine ⟨hpow hU.1, ?_⟩
  change MeasurePreserving (⇑((U^a)⁻¹)) μ μ
  rw [← inv_pow]
  have hinv : MeasurePreserving (U⁻¹ : Equiv.Perm Ω) μ μ := hU.2
  simpa only [Equiv.Perm.coe_pow] using hinv.iterate a

theorem memLp_comp_perm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Equiv.Perm Ω} (hU : Preserves μ U) {f : Ω → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (a : ℕ) :
    MemLp (f ∘ ⇑(U^a)) p μ ∧ eLpNorm (f ∘ ⇑(U^a)) p μ = eLpNorm f p μ := by
  have ha := (preserves_pow hU a).1
  exact ⟨hf.comp_measurePreserving ha, eLpNorm_comp_measurePreserving hf.aestronglyMeasurable ha⟩

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal Topology
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
theorem disc_sub_split (U V : Equiv.Perm Ω) (F F' G G' : Ω → ℂ) (x : Ω) (n : ℕ) :
    disc U V F G x n - disc U V F' G' x n =
      disc U V (F-F') G x n + disc U V F' (G-G') x n := by
  unfold disc
  rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.sub_apply]
  ring

theorem cont_sub_split (T S : Flow μ) (F F' G G' : Ω → ℂ) (x : Ω) (R : ℝ)
    (h₁ : IntegrableOn (fun t => F (T.act t x) * G (S.act t x)) (Set.Icc 0 R) volume)
    (h₂ : IntegrableOn (fun t => F' (T.act t x) * G' (S.act t x)) (Set.Icc 0 R) volume)
    (h₃ : IntegrableOn (fun t => (F-F') (T.act t x) * G (S.act t x)) (Set.Icc 0 R) volume)
    (h₄ : IntegrableOn (fun t => F' (T.act t x) * (G-G') (S.act t x)) (Set.Icc 0 R) volume) :
    cont T S F G x R - cont T S F' G' x R =
      cont T S (F-F') G x R + cont T S F' (G-G') x R := by
  unfold cont
  rw [← mul_add, ← mul_sub, ← integral_add h₃ h₄, ← integral_sub h₁ h₂]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.sub_apply]
  ring

noncomputable def cutoffInput (k : ℕ) (f : Ω → ℂ) : Ω → ℂ :=
  {x | ‖f x‖ ≤ (k : ℝ)}.indicator f

theorem measurable_cutoffInput {f : Ω → ℂ} (hf : Measurable f) (k : ℕ) :
    Measurable (cutoffInput k f) := hf.indicator (measurableSet_le hf.norm measurable_const)

omit [MeasurableSpace Ω] in
theorem norm_cutoffInput_le (k : ℕ) (f : Ω → ℂ) (x : Ω) :
    ‖cutoffInput k f x‖ ≤ min (k : ℝ) ‖f x‖ := by
  by_cases hx : x ∈ {x | ‖f x‖ ≤ (k : ℝ)}
  · rw [cutoffInput, indicator_of_mem hx, min_eq_right hx]
  · rw [cutoffInput, indicator_of_notMem hx, norm_zero]
    exact le_min (by positivity) (norm_nonneg _)

omit [MeasurableSpace Ω] in
theorem norm_cutoff_sub_rpow (k : ℕ) (f : Ω → ℂ) {p : ℝ} (hp : p ≠ 0) (x : Ω) :
    ‖(f-cutoffInput k f) x‖ ^ p =
      {x | (k : ℝ) < ‖f x‖}.indicator (fun y => ‖f y‖ ^ p) x := by
  by_cases hx : x ∈ {x | ‖f x‖ ≤ (k : ℝ)}
  · have hx' : x ∉ {x | (k : ℝ) < ‖f x‖} := by
      change ¬ (k : ℝ) < ‖f x‖
      exact not_lt_of_ge hx
    rw [Pi.sub_apply, cutoffInput, indicator_of_mem hx, sub_self, norm_zero, indicator_of_notMem hx']
    exact Real.zero_rpow hp
  · have hx' : x ∈ {x | (k : ℝ) < ‖f x‖} := by
      change (k : ℝ) < ‖f x‖
      exact lt_of_not_ge hx
    rw [Pi.sub_apply, cutoffInput, indicator_of_notMem hx, sub_zero, indicator_of_mem hx']

theorem memLp_cutoffInput {f : Ω → ℂ} (hm : Measurable f) {p : ℝ≥0∞}
    (hf : MemLp f p μ) (k : ℕ) : MemLp (cutoffInput k f) p μ :=
  hf.of_le (measurable_cutoffInput hm k).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_cutoffInput_le k f x).trans (min_le_right _ _))

section OrbitPowers

variable [IsFiniteMeasure μ]

/-- The same truncations work for every observation time in a one-sided maximal estimate. -/
theorem ae_orbit_power_cutoffs {ι : Type*} (avg : (Ω → ℝ) → Ω → ι → ℝ)
    (hmono : ∀ {g h : Ω → ℝ}, Integrable h μ → Integrable g μ →
      (∀ y, g y ≤ h y) → ∀ᵐ x ∂μ, ∀ t, avg g x t ≤ avg h x t)
    (C : ℝ)
    (hweak : ∀ {g : Ω → ℝ}, Measurable g → Integrable g μ → (∀ x, 0 ≤ g x) → ∀ r > 0,
      μ.real {x | ∃ t, r < avg g x t} ≤ C * (∫ x, g x ∂μ)/r)
    {p : ℝ} (hp : 0 < p) {f : Ω → ℂ} (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, (∃ B > (0 : ℝ), ∀ t, avg (fun y => ‖f y‖ ^ p) x t ≤ B) ∧
      ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ t,
        avg (fun y => ‖(f-cutoffInput j f) y‖ ^ p) x t < ε := by
  let g := fun y => ‖f y‖ ^ p
  let h (k : ℕ) := {x | (k : ℝ) < ‖f x‖}.indicator g
  have hgm : Measurable g := (Real.continuous_rpow_const hp.le).measurable.comp hm.norm
  have hgi : Integrable g μ := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top
  have hg₀ (y : Ω) : 0 ≤ g y := Real.rpow_nonneg (norm_nonneg _) _
  have hmset (k : ℕ) : MeasurableSet {x | (k : ℝ) < ‖f x‖} := measurableSet_lt measurable_const hm.norm
  have hhm (k : ℕ) : Measurable (h k) := hgm.indicator (hmset k)
  have hhi (k : ℕ) : Integrable (h k) μ := hgi.indicator (hmset k)
  have hh₀ (k : ℕ) (x : Ω) : 0 ≤ h k x := indicator_nonneg (fun y _ => hg₀ y) x
  have hanti (k j : ℕ) : ∀ᵐ x ∂μ, k ≤ j → ∀ t, avg (h j) x t ≤ avg (h k) x t := by
    by_cases hkj : k ≤ j
    · have hle : ∀ x, h j x ≤ h k x := by
        intro x
        by_cases hx : x ∈ {x | (j : ℝ) < ‖f x‖}
        · have hy : x ∈ {x | (k : ℝ) < ‖f x‖} :=
            (show (k : ℝ) ≤ j by exact_mod_cast hkj).trans_lt hx
          simp only [h, indicator_of_mem hx, indicator_of_mem hy, le_rfl]
        · change {y | (j : ℝ) < ‖f y‖}.indicator g x ≤ h k x
          rw [indicator_of_notMem hx]
          exact hh₀ k x
      exact (hmono (hhi k) (hhi j) hle).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hh => (hkj hh).elim
  have hanti' : ∀ᵐ x ∂μ, ∀ t, Antitone (fun k => avg (h k) x t) := by
    filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (hanti k)] with x hx t i j hij
    exact hx i j hij t
  have hzero : Tendsto (fun k => C * ∫ x, h k x ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (integral_norm_tail_tendsto hm hgi hg₀)
  have hdecay := ae_uniform_decay_of_weak hanti' hzero (fun k r hr => hweak (hhm k) (hhi k) (hh₀ k) r hr)
  filter_upwards [ae_uniform_bound_of_weak (hweak hgm hgi hg₀), hdecay] with x hx hdec
  refine ⟨hx, ?_⟩
  simp_rw [norm_cutoff_sub_rpow _ _ hp.ne']
  exact hdec

def discOrbitMean (U : Equiv.Perm Ω) (g : Ω → ℝ) (x : Ω) (n : {k : ℕ // 0 < k}) : ℝ :=
  orbitSum U g n.val x / n.val

def flowOrbitMean (T : Flow μ) (g : Ω → ℝ) (x : Ω) (R : Ici (1 : ℝ)) : ℝ :=
  (∫ t in Icc 0 R.val, g (T.act t x)) / R.val

theorem ae_disc_orbit_power_cutoffs {U : Equiv.Perm Ω} (hU : Preserves μ U)
    {p : ℝ} (hp : 0 < p) {f : Ω → ℂ} (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, (∃ B > (0 : ℝ), ∀ n, discOrbitMean U (fun y => ‖f y‖ ^ p) x n ≤ B) ∧
      ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ n,
        discOrbitMean U (fun y => ‖(f-cutoffInput j f) y‖ ^ p) x n < ε := by
  apply ae_orbit_power_cutoffs (discOrbitMean U) ?_ 1 ?_ hp hm hf
  · intro g h _ _ hle
    exact Eventually.of_forall fun x n => by
      unfold discOrbitMean orbitSum
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hle _) (by positivity)
  · intro g hg hi hg₀ r hr
    have hmeas : MeasurePreserving hU.toMeasurableEquiv μ μ := hU.1
    have heq : {x | ∃ n, r < discOrbitMean U g x n} =
        {x | ∃ n : ℕ, 0 < n ∧ r < orbitSum hU.toMeasurableEquiv g n x / n} := by
      ext x
      exact ⟨fun ⟨n, hn⟩ => ⟨n.val, n.property, hn⟩, fun ⟨n, hn, hbad⟩ => ⟨⟨n, hn⟩, hbad⟩⟩
    rw [heq, one_mul]
    exact measure_discreteMax_gt hmeas hi hg hg₀ hr

private theorem flow_real_sections (T : Flow μ) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, IntegrableOn (fun t => g (T.act t x)) (Icc 0 R) := by
  have hN (N : ℕ) : ∀ᵐ x ∂μ, IntegrableOn (fun t => g (T.act t x)) (Icc 0 (N : ℝ)) := by
    let ν : Measure ℝ := volume.restrict (Icc 0 (N : ℝ))
    let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    have hi : Integrable (fun p : ℝ × Ω => g (T.act p.1 p.2)) (ν.prod μ) :=
      (flow_skew_measurePreserving T ν).integrable_comp_of_integrable (hg.comp_snd ν)
    exact hi.prod_left_ae
  filter_upwards [ae_all_iff.mpr hN] with x hx R
  obtain ⟨N, hN⟩ := exists_nat_gt R
  exact (hx N).mono_set (Icc_subset_Icc_right hN.le)

theorem ae_flow_orbit_power_cutoffs (T : Flow μ)
    {p : ℝ} (hp : 0 < p) {f : Ω → ℂ} (hm : Measurable f) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ x ∂μ, (∃ B > (0 : ℝ), ∀ R, flowOrbitMean T (fun y => ‖f y‖ ^ p) x R ≤ B) ∧
      ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ R,
        flowOrbitMean T (fun y => ‖(f-cutoffInput j f) y‖ ^ p) x R < ε := by
  apply ae_orbit_power_cutoffs (flowOrbitMean T) ?_ 2 ?_ hp hm hf
  · intro g h hhi hgi hle
    filter_upwards [flow_real_sections T hhi, flow_real_sections T hgi] with x hx hy R
    unfold flowOrbitMean
    have hR : 1 ≤ R.val := R.property
    exact div_le_div_of_nonneg_right (integral_mono (hy R) (hx R) fun t => hle _) (by linarith)
  · intro g hg hi hg₀ r hr
    have heq : {x | ∃ R, r < flowOrbitMean T g x R} =
        {x | ∃ R : ℝ, 1 ≤ R ∧ r < (∫ t in Icc 0 R, g (T.act t x)) / R} := by
      ext x
      exact ⟨fun ⟨R, hR⟩ => ⟨R.val, R.property, hR⟩, fun ⟨R, hR, hbad⟩ => ⟨⟨R, hR⟩, hbad⟩⟩
    rw [heq]
    exact measure_flowMax_gt T hi hg hg₀ hr

end OrbitPowers

private theorem uniform_product_error {ι : Type*} {a b : ℕ → ι → ℝ} {e : ℕ → ι → ℝ}
    {p q B D : ℝ} (hp : 0 < p) (hq : 0 < q) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha₀ : ∀ k t, 0 ≤ a k t) (hb₀ : ∀ k t, 0 ≤ b k t)
    (ha : ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ t, a j t < ε)
    (hb : ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ t, b j t < ε)
    (he : ∀ k t, e k t ≤ (a k t)^(1/p) * D^(1/q) + B^(1/p) * (b k t)^(1/q)) :
    ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ t, e j t < ε := by
  let φ (r : ℝ) := r^(1/p) * D^(1/q) + B^(1/p) * r^(1/q)
  have hc : Continuous φ := ((Real.continuous_rpow_const (by positivity)).mul continuous_const).add
    (continuous_const.mul (Real.continuous_rpow_const (by positivity)))
  have hzero : φ 0 = 0 := by
    dsimp [φ]
    rw [Real.zero_rpow (show (1/p : ℝ) ≠ 0 by positivity),
      Real.zero_rpow (show (1/q : ℝ) ≠ 0 by positivity), zero_mul, mul_zero, add_zero]
  intro ε hε
  obtain ⟨r, hr, hφ⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsmall : φ s < ε := by
    have hh := hφ (show dist s 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; dsimp [s]; linarith)
    rw [hzero, Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  obtain ⟨i, hi⟩ := ha s hs
  obtain ⟨j, hj⟩ := hb s hs
  refine ⟨max i j, fun k hk t => ?_⟩
  apply lt_of_le_of_lt ((he k t).trans ?_) hsmall
  dsimp [φ]
  have hp' := Real.rpow_le_rpow (ha₀ k t) (hi k ((le_max_left _ _).trans hk) t).le
    (show 0 ≤ 1/p by positivity)
  have hq' := Real.rpow_le_rpow (hb₀ k t) (hj k ((le_max_right _ _).trans hk) t).le
    (show 0 ≤ 1/q by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hD _))
    (mul_le_mul_of_nonneg_left hq' (Real.rpow_nonneg hB _))

omit [MeasurableSpace Ω] in
private theorem discOrbitMean_nonneg (U : Equiv.Perm Ω) {g : Ω → ℝ} (h : ∀ y, 0 ≤ g y)
    (x : Ω) (n : {k : ℕ // 0 < k}) : 0 ≤ discOrbitMean U g x n := by
  unfold discOrbitMean orbitSum
  exact div_nonneg (sum_nonneg fun i _ => h _) (by positivity)

/-- Finite conjugate exponents give uniform truncation of the discrete averages almost everywhere. -/
theorem ae_disc_cutoff_uniform_finite [IsFiniteMeasure μ] {U V : Equiv.Perm Ω}
    (hU : Preserves μ U) (hV : Preserves μ V) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : Ω → ℂ} (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ, 0 < n →
      dist (disc U V f g x n) (disc U V (cutoffInput j f) (cutoffInput j g) x n) < ε := by
  filter_upwards [ae_disc_orbit_power_cutoffs hU hpq.pos hmf hf,
    ae_disc_orbit_power_cutoffs hV hpq.symm.pos hmg hg] with x hx hy
  obtain ⟨⟨B, hB, hBF⟩, hAF⟩ := hx
  obtain ⟨⟨D, hD, hDG⟩, hAG⟩ := hy
  let a (k : ℕ) (n : {i : ℕ // 0 < i}) := discOrbitMean U (fun y => ‖(f-cutoffInput k f) y‖ ^ p) x n
  let b (k : ℕ) (n : {i : ℕ // 0 < i}) := discOrbitMean V (fun y => ‖(g-cutoffInput k g) y‖ ^ q) x n
  let e (k : ℕ) (n : {i : ℕ // 0 < i}) :=
    dist (disc U V f g x n) (disc U V (cutoffInput k f) (cutoffInput k g) x n)
  have ha₀ (k : ℕ) (n : {i : ℕ // 0 < i}) : 0 ≤ a k n :=
    discOrbitMean_nonneg U (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x n
  have hb₀ (k : ℕ) (n : {i : ℕ // 0 < i}) : 0 ≤ b k n :=
    discOrbitMean_nonneg V (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x n
  have hholder (F G : Ω → ℂ) (n : {i : ℕ // 0 < i}) :
      ‖disc U V F G x n‖ ≤
        (discOrbitMean U (fun y => ‖F y‖ ^ p) x n)^(1/p) *
        (discOrbitMean V (fun y => ‖G y‖ ^ q) x n)^(1/q) := by
    simpa only [disc, discOrbitMean, orbitSum, ← Equiv.Perm.coe_pow] using
      norm_prefix_product_le (f := fun i => F ((U^i) x)) (g := fun i => G ((V^i) x)) hpq n.property
  have he (k : ℕ) (n : {i : ℕ // 0 < i}) :
      e k n ≤ (a k n)^(1/p)*D^(1/q)+B^(1/p)*(b k n)^(1/q) := by
    unfold e
    rw [dist_eq_norm, disc_sub_split]
    refine (norm_add_le _ _).trans (add_le_add ((hholder _ _ n).trans ?_) ((hholder _ _ n).trans ?_))
    · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (ha₀ k n) _)
      exact Real.rpow_le_rpow (discOrbitMean_nonneg V (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x n)
        (hDG n) (one_div_nonneg.mpr hpq.symm.pos.le)
    · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hb₀ k n) _)
      have hle : discOrbitMean U (fun y => ‖cutoffInput k f y‖ ^ p) x n ≤ B := by
        apply le_trans _ (hBF n)
        unfold discOrbitMean orbitSum
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _)
          ((norm_cutoffInput_le k f _).trans (min_le_right _ _)) hpq.pos.le
      exact Real.rpow_le_rpow (discOrbitMean_nonneg U (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x n)
        hle (one_div_nonneg.mpr hpq.pos.le)
  intro ε hε
  obtain ⟨k, hk⟩ := uniform_product_error hpq.pos hpq.symm.pos hB.le hD.le ha₀ hb₀ hAF hAG he ε hε
  exact ⟨k, fun j hj n hn => hk j hj ⟨n, hn⟩⟩

private theorem flowOrbitMean_nonneg (T : Flow μ) {g : Ω → ℝ} (h : ∀ y, 0 ≤ g y)
    (x : Ω) (R : Ici (1 : ℝ)) : 0 ≤ flowOrbitMean T g x R := by
  have hR : 1 ≤ R.val := R.property
  exact div_nonneg (integral_nonneg fun t => h _) (by linarith)

/-- Finite conjugate exponents give uniform truncation of the flow averages almost everywhere. -/
theorem ae_flow_cutoff_uniform_finite [IsFiniteMeasure μ] (T S : Flow μ)
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℂ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ R : ℝ, 1 ≤ R →
      dist (cont T S f g x R) (cont T S (cutoffInput j f) (cutoffInput j g) x R) < ε := by
  filter_upwards [ae_flow_orbit_power_cutoffs T hpq.pos hmf hf,
    ae_flow_orbit_power_cutoffs S hpq.symm.pos hmg hg,
    flow_memLp_time_sections T hpq.pos hf hmf, flow_memLp_time_sections S hpq.symm.pos hg hmg]
    with x hx hy hfx hgx
  obtain ⟨⟨B, hB, hBF⟩, hAF⟩ := hx
  obtain ⟨⟨D, hD, hDG⟩, hAG⟩ := hy
  let a (k : ℕ) (R : Ici (1 : ℝ)) := flowOrbitMean T (fun y => ‖(f-cutoffInput k f) y‖ ^ p) x R
  let b (k : ℕ) (R : Ici (1 : ℝ)) := flowOrbitMean S (fun y => ‖(g-cutoffInput k g) y‖ ^ q) x R
  let e (k : ℕ) (R : Ici (1 : ℝ)) :=
    dist (cont T S f g x R) (cont T S (cutoffInput k f) (cutoffInput k g) x R)
  have ha₀ (k : ℕ) (R : Ici (1 : ℝ)) : 0 ≤ a k R :=
    flowOrbitMean_nonneg T (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x R
  have hb₀ (k : ℕ) (R : Ici (1 : ℝ)) : 0 ≤ b k R :=
    flowOrbitMean_nonneg S (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x R
  have hholder (F G : Ω → ℂ) (R : Ici (1 : ℝ))
      (hF : MemLp (fun t => F (T.act t x)) (ENNReal.ofReal p) (volume.restrict (Icc 0 R.val)))
      (hG : MemLp (fun t => G (S.act t x)) (ENNReal.ofReal q) (volume.restrict (Icc 0 R.val))) :
      ‖cont T S F G x R‖ ≤ (flowOrbitMean T (fun y => ‖F y‖ ^ p) x R)^(1/p) *
        (flowOrbitMean S (fun y => ‖G y‖ ^ q) x R)^(1/q) :=
    norm_time_product_le hpq (zero_lt_one.trans_le R.property) hF hG
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have he (k : ℕ) (R : Ici (1 : ℝ)) :
      e k R ≤ (a k R)^(1/p)*D^(1/q)+B^(1/p)*(b k R)^(1/q) := by
    let η := volume.restrict (Icc 0 R.val)
    have hmfk : Measurable (fun t => cutoffInput k f (T.act t x)) := (measurable_cutoffInput hmf k).comp
      (T.joint.comp (measurable_id.prodMk measurable_const))
    have hmgk : Measurable (fun t => cutoffInput k g (S.act t x)) := (measurable_cutoffInput hmg k).comp
      (S.joint.comp (measurable_id.prodMk measurable_const))
    have hfk : MemLp (fun t => cutoffInput k f (T.act t x)) (ENNReal.ofReal p) η :=
      (hfx R).of_le hmfk.aestronglyMeasurable (Eventually.of_forall fun t =>
        (norm_cutoffInput_le k f _).trans (min_le_right _ _))
    have hgk : MemLp (fun t => cutoffInput k g (S.act t x)) (ENNReal.ofReal q) η :=
      (hgx R).of_le hmgk.aestronglyMeasurable (Eventually.of_forall fun t =>
        (norm_cutoffInput_le k g _).trans (min_le_right _ _))
    have hfsub : MemLp (fun t => (f-cutoffInput k f) (T.act t x)) (ENNReal.ofReal p) η := (hfx R).sub hfk
    have hgsub : MemLp (fun t => (g-cutoffInput k g) (S.act t x)) (ENNReal.ofReal q) η := (hgx R).sub hgk
    unfold e
    rw [dist_eq_norm, cont_sub_split T S f (cutoffInput k f) g (cutoffInput k g) x R
      (memLp_one_iff_integrable.mp ((hfx R).fun_mul (hgx R)))
      (memLp_one_iff_integrable.mp (hfk.fun_mul hgk))
      (memLp_one_iff_integrable.mp (hfsub.fun_mul (hgx R)))
      (memLp_one_iff_integrable.mp (hfk.fun_mul hgsub))]
    refine (norm_add_le _ _).trans (add_le_add ((hholder _ _ R hfsub (hgx R)).trans ?_)
      ((hholder _ _ R hfk hgsub).trans ?_))
    · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (ha₀ k R) _)
      exact Real.rpow_le_rpow (flowOrbitMean_nonneg S (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x R)
        (hDG R) (one_div_nonneg.mpr hpq.symm.pos.le)
    · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hb₀ k R) _)
      have hle : flowOrbitMean T (fun y => ‖cutoffInput k f y‖ ^ p) x R ≤ B := by
        apply le_trans _ (hBF R)
        unfold flowOrbitMean
        apply div_le_div_of_nonneg_right _ (zero_lt_one.trans_le R.property).le
        have hiF := (hfx R).integrable_norm_rpow (by simp [hpq.pos]) ENNReal.ofReal_ne_top
        have hik := hfk.integrable_norm_rpow (by simp [hpq.pos]) ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hpq.pos.le] at hiF hik
        exact integral_mono hik hiF fun t => Real.rpow_le_rpow (norm_nonneg _)
          ((norm_cutoffInput_le k f _).trans (min_le_right _ _)) hpq.pos.le
      exact Real.rpow_le_rpow (flowOrbitMean_nonneg T (fun _ => Real.rpow_nonneg (norm_nonneg _) _) x R)
        hle (one_div_nonneg.mpr hpq.pos.le)
  intro ε hε
  obtain ⟨k, hk⟩ := uniform_product_error hpq.pos hpq.symm.pos hB.le hD.le ha₀ hb₀ hAF hAG he ε hε
  exact ⟨k, fun j hj R hR => hk j hj ⟨R, hR⟩⟩

theorem ae_disc_cutoff_uniform_endpoint [IsFiniteMeasure μ] {U V : Equiv.Perm Ω}
    (hU : Preserves μ U) {f g : Ω → ℂ} (hmf : Measurable f) (hf : Integrable f μ)
    {B : ℝ} (hB : 0 ≤ B) (hbg : ∀ y, ‖g y‖ ≤ B) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ, 0 < n →
      dist (disc U V f g x n) (disc U V (cutoffInput j f) g x n) < ε := by
  have hf' : MemLp f (ENNReal.ofReal 1) μ := by simpa using memLp_one_iff_integrable.mpr hf
  filter_upwards [ae_disc_orbit_power_cutoffs hU zero_lt_one hmf hf'] with x hx ε hε
  obtain ⟨k, hk⟩ := hx.2 (ε/(B+1)) (by positivity)
  refine ⟨k, fun j hj n hn => ?_⟩
  have hsplit : disc U V f g x n - disc U V (cutoffInput j f) g x n =
      disc U V (f-cutoffInput j f) g x n := by
    rw [disc_sub_split, sub_self]
    simp [disc]
  rw [dist_eq_norm, hsplit]
  let a := discOrbitMean U (fun y => ‖(f-cutoffInput j f) y‖) x ⟨n,hn⟩
  have ha : a < ε/(B+1) := by simpa only [Real.rpow_one, a] using hk j hj ⟨n,hn⟩
  have ha₀ : 0 ≤ a := discOrbitMean_nonneg U (fun _ => norm_nonneg _) x _
  have hhold : ‖disc U V (f-cutoffInput j f) g x n‖ ≤ a*B := by
    simpa only [disc, a, discOrbitMean, orbitSum, ← Equiv.Perm.coe_pow] using
      norm_prefix_product_le_of_bound (f := fun i => (f-cutoffInput j f) ((U^i) x))
        (g := fun i => g ((V^i) x)) hn (fun i _ => hbg _)
  exact hhold.trans_lt (by
    have hlt := (lt_div_iff₀ (show 0 < B+1 by positivity)).1 ha
    nlinarith)

theorem ae_flow_cutoff_uniform_endpoint [IsFiniteMeasure μ] (T S : Flow μ)
    {f g : Ω → ℂ} (hmf : Measurable f) (hmg : Measurable g) (hf : Integrable f μ)
    {B : ℝ} (hB : 0 ≤ B) (hbg : ∀ y, ‖g y‖ ≤ B) :
    ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ k : ℕ, ∀ j ≥ k, ∀ R : ℝ, 1 ≤ R →
      dist (cont T S f g x R) (cont T S (cutoffInput j f) g x R) < ε := by
  have hf' : MemLp f (ENNReal.ofReal 1) μ := by simpa using memLp_one_iff_integrable.mpr hf
  filter_upwards [ae_flow_orbit_power_cutoffs T zero_lt_one hmf hf',
    flow_memLp_time_sections T zero_lt_one hf' hmf] with x hx hfx ε hε
  obtain ⟨k, hk⟩ := hx.2 (ε/(B+1)) (by positivity)
  refine ⟨k, fun j hj R hR => ?_⟩
  let η := volume.restrict (Icc 0 R)
  have hF : MemLp (fun t => f (T.act t x)) 1 η := by simpa using hfx R
  have hmeasF : Measurable (fun t => cutoffInput j f (T.act t x)) := (measurable_cutoffInput hmf j).comp
    (T.joint.comp (measurable_id.prodMk measurable_const))
  have hmeasG : Measurable (fun t => g (S.act t x)) := hmg.comp
    (S.joint.comp (measurable_id.prodMk measurable_const))
  have h₁ : MemLp (fun t => cutoffInput j f (T.act t x)) 1 η := hF.of_le hmeasF.aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_cutoffInput_le j f _).trans (min_le_right _ _))
  have h₂ : MemLp (fun t => g (S.act t x)) ∞ η := memLp_top_of_bound hmeasG.aestronglyMeasurable B
    (Eventually.of_forall fun _ => hbg _)
  have hsub : MemLp (fun t => (f-cutoffInput j f) (T.act t x)) 1 η := hF.sub h₁
  let : ENNReal.HolderConjugate 1 ∞ := ENNReal.HolderConjugate.top_one.symm
  have hsplit : cont T S f g x R - cont T S (cutoffInput j f) g x R =
      cont T S (f-cutoffInput j f) g x R := by
    rw [cont_sub_split T S f (cutoffInput j f) g g x R
      (memLp_one_iff_integrable.mp (hF.fun_mul h₂)) (memLp_one_iff_integrable.mp (h₁.fun_mul h₂))
      (memLp_one_iff_integrable.mp (hsub.fun_mul h₂)) (by simp), sub_self]
    simp [cont]
  rw [dist_eq_norm, hsplit]
  let a := flowOrbitMean T (fun y => ‖(f-cutoffInput j f) y‖) x ⟨R,hR⟩
  have ha : a < ε/(B+1) := by simpa only [Real.rpow_one, a] using hk j hj ⟨R,hR⟩
  have ha₀ : 0 ≤ a := flowOrbitMean_nonneg T (fun _ => norm_nonneg _) x _
  have hhold : ‖cont T S (f-cutoffInput j f) g x R‖ ≤ a*B :=
    norm_time_product_le_of_bound (zero_lt_one.trans_le hR) (memLp_one_iff_integrable.mp hsub)
      hmeasG.aestronglyMeasurable (Eventually.of_forall fun _ => hbg _)
  exact hhold.trans_lt (by
    have hlt := (lt_div_iff₀ (show 0 < B+1 by positivity)).1 ha
    nlinarith)

end NilpotentActions
end

section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace NilpotentActions

/-- The limit property is closed under approximation uniform on a tail. -/
theorem converges_of_uniform_tail_approximation {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {a : ι → ℂ} {b : ℕ → ι → ℂ}
    (hb : ∀ k, ∃ L, Tendsto (b k) atTop (𝓝 L))
    (h : ∀ ε > (0 : ℝ), ∃ (k : ℕ) (T : ι), ∀ t ≥ T, dist (a t) (b k t) < ε) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  apply CompleteSpace.complete
  change CauchySeq a
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, T, hk⟩ := h (ε/3) (by positivity)
  obtain ⟨L, hL⟩ := hb k
  obtain ⟨R, hR⟩ := (Metric.cauchySeq_iff.1 (hL.cauchySeq)) (ε/3) (by positivity)
  refine ⟨T ⊔ R, fun m hm n hn => ?_⟩
  have h₁ := hk m (le_sup_left.trans hm)
  have h₂ := hk n (le_sup_left.trans hn)
  have h₃ := hR m (le_sup_right.trans hm) n (le_sup_right.trans hn)
  calc
    dist (a m) (a n) ≤ dist (a m) (b k m) + dist (b k m) (a n) := dist_triangle _ _ _
    _ ≤ dist (a m) (b k m) + (dist (b k m) (b k n) + dist (a n) (b k n)) := by
      gcongr
      rw [dist_comm (a n)]
      exact dist_triangle _ _ _
    _ < ε := by linarith

theorem ae_converges_of_uniform_tail_approximation {Ω ι : Type*} [MeasurableSpace Ω]
    [Nonempty ι] [SemilatticeSup ι] {μ : Measure Ω} {a : Ω → ι → ℂ} {b : ℕ → Ω → ι → ℂ}
    (hb : ∀ k, ConvergesAE μ (b k))
    (h : ∀ᵐ x ∂μ, ∀ ε > (0 : ℝ), ∃ (k : ℕ) (T : ι),
      ∀ t ≥ T, dist (a x t) (b k x t) < ε) :
    ConvergesAE μ a := by
  have hg : ∀ᵐ x ∂μ, ∀ k, ∃ L, Tendsto (b k x) atTop (𝓝 L) := ae_all_iff.mpr hb
  filter_upwards [hg, h] with x hx ha using converges_of_uniform_tail_approximation hx ha

private theorem ae_bounded_rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hm : Measurable f) (hf : MemLp f ∞ μ) :
    ∃ (g : Ω → ℂ) (B : ℝ), 0 ≤ B ∧ Measurable g ∧ (∀ x, ‖g x‖ ≤ B) ∧ f =ᵐ[μ] g := by
  have ht : eLpNormEssSup f μ < ∞ := by
    simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top
  obtain ⟨B, hB⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  change ∀ᵐ x ∂μ, ‖f x‖₊ ≤ B at hB
  obtain ⟨k, hk⟩ := exists_nat_gt (B : ℝ)
  refine ⟨cutoffInput k f, k, by positivity, measurable_cutoffInput hm k,
    fun x => (norm_cutoffInput_le k f x).trans (min_le_left _ _), ?_⟩
  filter_upwards [hB] with x hx
  have hle : ‖f x‖ ≤ (B : ℝ) := hx
  exact (Set.indicator_of_mem (show x ∈ {y | ‖f y‖ ≤ (k : ℝ)} from hle.trans hk.le) f).symm

private theorem ae_discrete_limit_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Equiv.Perm Ω} (hU : Preserves μ U) (hV : Preserves μ V)
    {F F' G G' : Ω → ℂ} (hF : F =ᵐ[μ] F') (hG : G =ᵐ[μ] G')
    (h : ConvergesAE μ (disc U V F' G')) : ConvergesAE μ (disc U V F G) := by
  filter_upwards [disc_ae_eq hU.1 hV.1 hF hG, h] with x hx ha
  rwa [hx]

private theorem ae_flow_limit_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (T S : Flow μ)
    {F F' G G' : Ω → ℂ} (hF : F =ᵐ[μ] F') (hG : G =ᵐ[μ] G')
    (h : ConvergesAE μ (cont T S F' G')) : ConvergesAE μ (cont T S F G) := by
  filter_upwards [cont_ae_eq T S hF hG, h] with x hx ha
  rwa [hx]

private theorem disc_swap {Ω : Type*} (U V : Equiv.Perm Ω) (F G : Ω → ℂ) :
    disc U V F G = disc V U G F := by
  funext x n
  unfold disc
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem cont_swap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T S : Flow μ) (F G : Ω → ℂ) : cont T S F G = cont S T G F := by
  funext x R
  unfold cont
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Almost-everywhere convergence on bounded pairs extends to all admissible pairs. -/
theorem extend_discrete_bounded_limit {U V : Equiv.Perm Ω} (hU : Preserves μ U) (hV : Preserves μ V)
    (hb : ∀ (f g : Ω → ℂ), Measurable f → Measurable g → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
      (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) → ConvergesAE μ (disc U V f g))
    {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ}
    (hF : MemLp F p μ) (hG : MemLp G q μ) : ConvergesAE μ (disc U V F G) := by
  obtain ⟨r, hG, hpr⟩ := hpq.memLp_conjugate hG
  let f := hF.aestronglyMeasurable.mk F
  let g := hG.aestronglyMeasurable.mk G
  have hmf : Measurable f := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmg : Measurable g := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ae_discrete_limit_of_ae_eq hU hV hF.aestronglyMeasurable.ae_eq_mk hG.aestronglyMeasurable.ae_eq_mk ?_
  have hf : MemLp f p μ := hF.ae_eq hF.aestronglyMeasurable.ae_eq_mk
  have hg : MemLp g r μ := hG.ae_eq hG.aestronglyMeasurable.ae_eq_mk
  have endpoint {U' V' : Equiv.Perm Ω} (hU' : Preserves μ U') (hV' : Preserves μ V')
      (hbounded : ∀ (f' g' : Ω → ℂ), Measurable f' → Measurable g' → (∃ M : ℝ, ∀ x, ‖f' x‖ ≤ M) →
        (∃ M : ℝ, ∀ x, ‖g' x‖ ≤ M) → ConvergesAE μ (disc U' V' f' g'))
      {f' g' : Ω → ℂ} (hmf' : Measurable f') (hmg' : Measurable g')
      (hi : MemLp f' 1 μ) (hh : MemLp g' ∞ μ) : ConvergesAE μ (disc U' V' f' g') := by
    obtain ⟨g₀, B, hB, hm₀, hB₀, hEq⟩ := ae_bounded_rep hmg' hh
    apply ae_discrete_limit_of_ae_eq hU' hV' Filter.EventuallyEq.rfl hEq
    apply ae_converges_of_uniform_tail_approximation
      (b := fun k => disc U' V' (cutoffInput k f') g₀)
    · intro k
      exact hbounded _ _ (measurable_cutoffInput hmf' _) hm₀
        ⟨k, fun x => (norm_cutoffInput_le k f' x).trans (min_le_left _ _)⟩ ⟨B, hB₀⟩
    · filter_upwards [ae_disc_cutoff_uniform_endpoint hU' hmf' (memLp_one_iff_integrable.mp hi) hB hB₀]
        with x hx ε hε
      obtain ⟨k, hk⟩ := hx ε hε
      exact ⟨k, 1, fun n hn => hk k le_rfl n hn⟩
  by_cases hp : p = ∞
  · let : (∞ : ℝ≥0∞).HolderConjugate r := hp ▸ hpr
    let : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
    have hrr : r = 1 := ENNReal.HolderConjugate.unique ∞ r 1
    rw [hp] at hf
    rw [hrr] at hg
    rw [disc_swap U V]
    apply endpoint hV hU (fun g' f' hg' hf' bg bf => by rw [disc_swap V U]; exact hb f' g' hf' hg' bf bg)
      hmg hmf hg hf
  by_cases hr : r = ∞
  · let : (∞ : ℝ≥0∞).HolderConjugate p := hr ▸ hpr.symm
    let : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
    have hpp : p = 1 := ENNReal.HolderConjugate.unique ∞ p 1
    rw [hpp] at hf
    rw [hr] at hg
    exact endpoint hU hV hb hmf hmg hf hg
  let : p.HolderConjugate r := hpr
  have hreal := ENNReal.HolderConjugate.toReal_of_ne_top hp hr
  have hfp : MemLp f (ENNReal.ofReal p.toReal) μ := by simpa [hp] using hf
  have hgr : MemLp g (ENNReal.ofReal r.toReal) μ := by simpa [hr] using hg
  apply ae_converges_of_uniform_tail_approximation
    (b := fun k => disc U V (cutoffInput k f) (cutoffInput k g))
  · intro k
    exact hb _ _ (measurable_cutoffInput hmf _) (measurable_cutoffInput hmg _)
      ⟨k, fun x => (norm_cutoffInput_le k f x).trans (min_le_left _ _)⟩
      ⟨k, fun x => (norm_cutoffInput_le k g x).trans (min_le_left _ _)⟩
  · filter_upwards [ae_disc_cutoff_uniform_finite hU hV hreal hmf hmg hfp hgr] with x hx ε hε
    obtain ⟨k, hk⟩ := hx ε hε
    exact ⟨k, 1, fun n hn => hk k le_rfl n hn⟩

/-- The continuous extension uses the same cutoff index for both inputs and all large times. -/
theorem extend_flow_bounded_limit (T S : Flow μ)
    (hb : ∀ (f g : Ω → ℂ), Measurable f → Measurable g → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
      (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) → ConvergesAE μ (cont T S f g))
    {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ}
    (hF : MemLp F p μ) (hG : MemLp G q μ) : ConvergesAE μ (cont T S F G) := by
  obtain ⟨r, hG, hpr⟩ := hpq.memLp_conjugate hG
  let f := hF.aestronglyMeasurable.mk F
  let g := hG.aestronglyMeasurable.mk G
  have hmf : Measurable f := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hmg : Measurable g := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ae_flow_limit_of_ae_eq T S hF.aestronglyMeasurable.ae_eq_mk hG.aestronglyMeasurable.ae_eq_mk ?_
  have hf : MemLp f p μ := hF.ae_eq hF.aestronglyMeasurable.ae_eq_mk
  have hg : MemLp g r μ := hG.ae_eq hG.aestronglyMeasurable.ae_eq_mk
  have endpoint (T' S' : Flow μ)
      (hbounded : ∀ (f' g' : Ω → ℂ), Measurable f' → Measurable g' → (∃ M : ℝ, ∀ x, ‖f' x‖ ≤ M) →
        (∃ M : ℝ, ∀ x, ‖g' x‖ ≤ M) → ConvergesAE μ (cont T' S' f' g'))
      {f' g' : Ω → ℂ} (hmf' : Measurable f') (hmg' : Measurable g')
      (hi : MemLp f' 1 μ) (hh : MemLp g' ∞ μ) : ConvergesAE μ (cont T' S' f' g') := by
    obtain ⟨g₀, B, hB, hm₀, hB₀, hEq⟩ := ae_bounded_rep hmg' hh
    apply ae_flow_limit_of_ae_eq T' S' Filter.EventuallyEq.rfl hEq
    apply ae_converges_of_uniform_tail_approximation
      (b := fun k => cont T' S' (cutoffInput k f') g₀)
    · intro k
      exact hbounded _ _ (measurable_cutoffInput hmf' _) hm₀
        ⟨k, fun x => (norm_cutoffInput_le k f' x).trans (min_le_left _ _)⟩ ⟨B, hB₀⟩
    · filter_upwards [ae_flow_cutoff_uniform_endpoint T' S' hmf' hm₀ (memLp_one_iff_integrable.mp hi) hB hB₀]
        with x hx ε hε
      obtain ⟨k, hk⟩ := hx ε hε
      exact ⟨k, 1, fun R hR => hk k le_rfl R hR⟩
  by_cases hp : p = ∞
  · let : (∞ : ℝ≥0∞).HolderConjugate r := hp ▸ hpr
    let : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
    have hrr : r = 1 := ENNReal.HolderConjugate.unique ∞ r 1
    rw [hp] at hf
    rw [hrr] at hg
    rw [cont_swap T S]
    apply endpoint S T (fun g' f' hg' hf' bg bf => by rw [cont_swap S T]; exact hb f' g' hf' hg' bf bg)
      hmg hmf hg hf
  by_cases hr : r = ∞
  · let : (∞ : ℝ≥0∞).HolderConjugate p := hr ▸ hpr.symm
    let : (∞ : ℝ≥0∞).HolderConjugate 1 := ENNReal.HolderConjugate.top_one
    have hpp : p = 1 := ENNReal.HolderConjugate.unique ∞ p 1
    rw [hpp] at hf
    rw [hr] at hg
    exact endpoint T S hb hmf hmg hf hg
  let : p.HolderConjugate r := hpr
  have hreal := ENNReal.HolderConjugate.toReal_of_ne_top hp hr
  have hfp : MemLp f (ENNReal.ofReal p.toReal) μ := by simpa [hp] using hf
  have hgr : MemLp g (ENNReal.ofReal r.toReal) μ := by simpa [hr] using hg
  apply ae_converges_of_uniform_tail_approximation
    (b := fun k => cont T S (cutoffInput k f) (cutoffInput k g))
  · intro k
    exact hb _ _ (measurable_cutoffInput hmf _) (measurable_cutoffInput hmg _)
      ⟨k, fun x => (norm_cutoffInput_le k f x).trans (min_le_left _ _)⟩
      ⟨k, fun x => (norm_cutoffInput_le k g x).trans (min_le_left _ _)⟩
  · filter_upwards [ae_flow_cutoff_uniform_finite T S hreal hmf hmg hfp hgr] with x hx ε hε
    obtain ⟨k, hk⟩ := hx ε hε
    exact ⟨k, 1, fun R hR => hk k le_rfl R hR⟩

end NilpotentActions
end

section
open MeasureTheory Filter
open scoped Topology
namespace NilpotentActions

theorem discreteConverges_unit_of_discreteJumps {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {U V : Equiv.Perm Ω}
    (h : DiscreteJumps.{u}) (hU : Preserves μ U) (hV : Preserves μ V)
    (hd : ClassLE d {U,V}) {F G : Ω → ℂ} (hF : UnitInput μ F) (hG : UnitInput μ G) :
    ConvergesAE μ (disc U V F G) := by
  apply ae_converges_of_jumpBounds ⟨1, Nat.zero_lt_one⟩
  intro m hm
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C, _, hC⟩ := h d (1 / (m : ℝ)) (div_pos zero_lt_one hmc)
  exact ⟨C, hC Ω μ U V hU hV hd F G hF hG⟩

theorem unitInput_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℂ} (hf : AEStronglyMeasurable F μ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ M) : UnitInput μ (fun x => F x / (M : ℂ)) := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    change AEStronglyMeasurable (F * fun _ => (M : ℂ)⁻¹) μ
    exact hf.mul aestronglyMeasurable_const
  · filter_upwards [hb] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_iff₀ hM, one_mul]
    exact hx

theorem discreteConverges_bounded_of_discreteJumps {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {U V : Equiv.Perm Ω}
    (h : DiscreteJumps.{u}) (hU : Preserves μ U) (hV : Preserves μ V)
    (hd : ClassLE d {U,V}) {F G : Ω → ℂ} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hbF : ∀ᵐ x ∂μ, ‖F x‖ ≤ M) (hbG : ∀ᵐ x ∂μ, ‖G x‖ ≤ N) :
    ConvergesAE μ (disc U V F G) := by
  let F₁ := fun x => F x / (M : ℂ)
  let G₁ := fun x => G x / (N : ℂ)
  have h₁ := discreteConverges_unit_of_discreteJumps h hU hV hd
    (unitInput_div hF hM hbF) (unitInput_div hG hN hbG)
  have hmc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have heq x k : disc U V F G x k = ((M : ℂ) * (N : ℂ)) * disc U V F₁ G₁ x k := by
    have hs : (∑ i ∈ Finset.range k, F ((U ^ i) x) * G ((V ^ i) x)) =
        ((M : ℂ) * (N : ℂ)) * ∑ i ∈ Finset.range k, F₁ ((U ^ i) x) * G₁ ((V ^ i) x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [F₁, G₁]
      field_simp
    unfold disc
    rw [hs]
    ring
  filter_upwards [h₁] with x hx
  obtain ⟨z, hz⟩ := hx
  exact ⟨(M : ℂ) * (N : ℂ) * z, by
    change Tendsto (fun k => disc U V F G x k) atTop _
    simp_rw [heq]
    exact tendsto_const_nhds.mul hz⟩

/-- The discrete jump estimate implies the discrete limit at all admissible exponents. -/
theorem discreteLimit_of_discreteJumps (h : DiscreteJumps.{u}) : DiscreteLimit.{u} := by
  intro d Ω _ μ _ U V hU hV hd p q hpq F G hF hG
  refine extend_discrete_bounded_limit hU hV ?_ hpq hF hG
  rintro f g hmf hmg ⟨M, hM⟩ ⟨N, hN⟩
  exact discreteConverges_bounded_of_discreteJumps h hU hV hd hmf.aestronglyMeasurable
    hmg.aestronglyMeasurable (zero_lt_one.trans_le (le_max_left 1 M))
    (zero_lt_one.trans_le (le_max_left 1 N))
    (Eventually.of_forall fun x => (hM x).trans (le_max_right 1 M))
    (Eventually.of_forall fun x => (hN x).trans (le_max_right 1 N))

end NilpotentActions
end

section
open MeasureTheory Filter
open scoped Topology
namespace NilpotentActions

theorem continuousConverges_unit_of_continuousJumps {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {T S : Flow μ}
    (h : ContinuousJumps.{u}) (hd : ClassLE d (Set.range T.act ∪ Set.range S.act))
    {F G : Ω → ℂ} (hF : UnitInput μ F) (hG : UnitInput μ G) :
    ConvergesAE μ (cont T S F G) := by
  apply ae_converges_of_jumpBounds ⟨1, zero_lt_one⟩
  intro m hm
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨C, _, hC⟩ := h d (1 / (m : ℝ)) (div_pos zero_lt_one hmc)
  exact ⟨C, hC Ω μ T S hd F G hF hG⟩

theorem continuousConverges_bounded_of_continuousJumps {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {T S : Flow μ}
    (h : ContinuousJumps.{u}) (hd : ClassLE d (Set.range T.act ∪ Set.range S.act))
    {F G : Ω → ℂ} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hbF : ∀ᵐ x ∂μ, ‖F x‖ ≤ M) (hbG : ∀ᵐ x ∂μ, ‖G x‖ ≤ N) :
    ConvergesAE μ (cont T S F G) := by
  let F₁ := fun x => F x / (M : ℂ)
  let G₁ := fun x => G x / (N : ℂ)
  have h₁ := continuousConverges_unit_of_continuousJumps h hd
    (unitInput_div hF hM hbF) (unitInput_div hG hN hbG)
  have hmc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have heq x R : cont T S F G x R = ((M : ℂ) * (N : ℂ)) * cont T S F₁ G₁ x R := by
    have hi : (∫ t in Set.Icc 0 R, F (T.act t x) * G (S.act t x)) =
        ((M : ℂ) * (N : ℂ)) * ∫ t in Set.Icc 0 R, F₁ (T.act t x) * G₁ (S.act t x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F₁, G₁]
      field_simp
    unfold cont
    rw [hi]
    ring
  filter_upwards [h₁] with x hx
  obtain ⟨z, hz⟩ := hx
  exact ⟨(M : ℂ) * (N : ℂ) * z, by
    change Tendsto (fun R => cont T S F G x R) atTop _
    simp_rw [heq]
    exact tendsto_const_nhds.mul hz⟩

/-- The continuous jump estimate implies the continuous limit at all admissible exponents. -/
theorem continuousLimit_of_continuousJumps (h : ContinuousJumps.{u}) : ContinuousLimit.{u} := by
  intro d Ω _ μ _ T S hd p q hpq F G hF hG
  refine extend_flow_bounded_limit T S ?_ hpq hF hG
  rintro f g hmf hmg ⟨M, hM⟩ ⟨N, hN⟩
  exact continuousConverges_bounded_of_continuousJumps h hd hmf.aestronglyMeasurable
    hmg.aestronglyMeasurable (zero_lt_one.trans_le (le_max_left 1 M))
    (zero_lt_one.trans_le (le_max_left 1 N))
    (Eventually.of_forall fun x => (hM x).trans (le_max_right 1 M))
    (Eventually.of_forall fun x => (hN x).trans (le_max_right 1 N))

end NilpotentActions
end
