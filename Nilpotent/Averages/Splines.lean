module

public import Nilpotent.Averages.DyadicSigns

/-!
# Splines
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Convolution Interval
namespace NilpotentActions

def box (a : ℝ) : ℝ → ℝ := (Ico 0 a).indicator (fun _ => 1)

theorem integrable_box (a : ℝ) : Integrable (box a) volume :=
  (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

theorem integral_box {a : ℝ} (ha : 0 ≤ a) : ∫ t, box a t = a := by
  rw [box, integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico_of_le ha]
  simp

theorem box_convolution {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) (x : ℝ) :
    (box a ⋆ f) x = ∫ t in x-a..x, f t := by
  change (∫ t : ℝ, box a t * f (x-t)) = _
  have h (t : ℝ) : box a t * f (x-t) = (Ico 0 a).indicator (fun t => f (x-t)) t := by
    by_cases ht : t ∈ Ico 0 a
    · simp [box, indicator_of_mem ht]
    · simp [box, indicator_of_notMem ht]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_comp_sub_left, sub_zero]

theorem continuous_box_convolution {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : Integrable f volume) : Continuous (box a ⋆ f) := by
  have hprim := intervalIntegral.continuous_primitive (fun b c => hf.intervalIntegrable) (0 : ℝ)
  have hEq : (box a ⋆ f) = fun x => (∫ t in 0..x, f t) - ∫ t in 0..x-a, f t := by
    funext x
    rw [box_convolution ha, intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable (a := 0) (b := x)) (hf.intervalIntegrable (a := 0) (b := x-a))]
  rw [hEq]
  exact hprim.sub (hprim.comp (continuous_id.sub continuous_const))

theorem integral_box_convolution {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : Integrable f volume) : ∫ x, (box a ⋆ f) x = a * ∫ x, f x := by
  rw [integral_convolution _ (integrable_box a) hf, integral_box ha]
  rfl

theorem box_convolution_support {a b : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hs : ∀ t ∉ Icc (0 : ℝ) b, f t = 0) (x : ℝ) (hx : x ∉ Icc 0 (a+b)) :
    (box a ⋆ f) x = 0 := by
  rw [box_convolution ha, intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  apply hs
  intro ht'
  exact hx ⟨ht'.1.trans ht.2, by linarith [ht.1, ht'.2]⟩

/-- A list of additional widths convolves a fixed initial box with those boxes. -/
def boxChain (base : ℝ) : List ℝ → ℝ → ℝ
  | [] => box base
  | a :: rest => box a ⋆ boxChain base rest

theorem integrable_boxChain (base : ℝ) (rest : List ℝ) : Integrable (boxChain base rest) volume := by
  induction rest with
  | nil => exact integrable_box base
  | cons a rest ih => exact (integrable_box a).integrable_convolution _ ih

theorem boxChain_nonneg (base : ℝ) (rest : List ℝ) (x : ℝ) : 0 ≤ boxChain base rest x := by
  induction rest generalizing x with
  | nil =>
    change 0 ≤ box base x
    unfold box
    by_cases h : x ∈ Ico 0 base <;> simp [h]
  | cons a rest ih =>
    change 0 ≤ ∫ t : ℝ, box a t * boxChain base rest (x-t)
    apply integral_nonneg
    intro t
    apply mul_nonneg _ (ih _)
    unfold box
    by_cases h : t ∈ Ico 0 a <;> simp [h]

theorem integral_boxChain {base : ℝ} (hb : 0 ≤ base) (rest : List ℝ)
    (hr : ∀ a ∈ rest, 0 ≤ a) : ∫ t, boxChain base rest t = base * rest.prod := by
  induction rest with
  | nil => simp [boxChain, integral_box hb]
  | cons a rest ih =>
    change (∫ t, (box a ⋆ boxChain base rest) t) = base * (a * rest.prod)
    rw [integral_box_convolution (hr a (List.mem_cons_self ..)) (integrable_boxChain base rest),
      ih (fun t ht => hr t (List.mem_cons_of_mem a ht))]
    ring

theorem boxChain_eq_zero_outside {base : ℝ} (rest : List ℝ)
    (hr : ∀ a ∈ rest, 0 ≤ a) (x : ℝ) (hx : x ∉ Icc 0 (base + rest.sum)) :
    boxChain base rest x = 0 := by
  induction rest generalizing x with
  | nil =>
    change box base x = 0
    have h : x ∉ Ico 0 base := fun hm => hx ⟨hm.1, by simpa using hm.2.le⟩
    simp [box, h]
  | cons a rest ih =>
    change (box a ⋆ boxChain base rest) x = 0
    exact box_convolution_support (hr a (List.mem_cons_self ..))
      (fun t ht => ih (fun z hz => hr z (List.mem_cons_of_mem a hz)) t ht) x
      (by simpa [List.sum_cons, add_comm, add_left_comm, add_assoc] using hx)

theorem continuous_boxChain_cons {a : ℝ} (ha : 0 ≤ a) (base : ℝ) (rest : List ℝ) :
    Continuous (boxChain base (a :: rest)) :=
  continuous_box_convolution ha (integrable_boxChain base rest)

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Convolution Interval
namespace NilpotentActions

/-- The normalization at degree zero includes the right-hand endpoint value. -/
def truncatedPower (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ n / n.factorial else 0

theorem measurable_truncatedPower (n : ℕ) : Measurable (truncatedPower n) := by
  unfold truncatedPower
  exact (measurable_id.pow_const n |>.div_const _).ite measurableSet_Ici measurable_const

theorem continuous_truncatedPower_succ (n : ℕ) : Continuous (truncatedPower (n+1)) := by
  have he : truncatedPower (n+1) = fun x => (max 0 x)^(n+1) / ((n+1).factorial : ℝ) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [truncatedPower, ite_eq_left hx, max_eq_right hx]
    · rw [truncatedPower, ite_eq_right hx, max_eq_left (le_of_not_ge hx), zero_pow (Nat.succ_ne_zero _), zero_div]
  rw [he]
  exact ((continuous_const.max continuous_id).pow _).div_const _

theorem truncatedPower_zero_degree (x : ℝ) :
    truncatedPower 0 x = if 0 ≤ x then 1 else 0 := by
  simp [truncatedPower]

theorem truncatedPower_succ_left {n : ℕ} {x : ℝ} (hx : x ≤ 0) :
    truncatedPower (n+1) x = 0 := by
  rcases lt_or_eq_of_le hx with hx | rfl
  · simp [truncatedPower, hx.not_ge]
  · simp [truncatedPower]

theorem intervalIntegrable_truncatedPower (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (truncatedPower n) volume a b := by
  apply IntegrableOn.intervalIntegrable
  have hpoly : IntegrableOn (fun t : ℝ => t ^ n / n.factorial) (uIcc a b) volume := by
    exact ((continuous_id.pow n).div_const _).continuousOn.integrableOn_Icc
  apply hpoly.norm.mono' (measurable_truncatedPower n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    unfold truncatedPower
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

private theorem integral_truncatedPower_nonneg (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, truncatedPower n x) = truncatedPower (n+1) b - truncatedPower (n+1) a := by
  have ht : ∫ x in a..b, truncatedPower n x = ∫ x in a..b, x ^ n / (n.factorial : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : 0 ≤ x := by
      rw [uIcc_of_le hab] at hx
      exact ha.trans hx.1
    simp [truncatedPower, hx']
  rw [ht, intervalIntegral.integral_div, integral_pow]
  rw [truncatedPower, truncatedPower, ite_eq_left ha, ite_eq_left (ha.trans hab), Nat.factorial_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private theorem integral_truncatedPower_nonpos (n : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    (∫ x in a..b, truncatedPower n x) = 0 := by
  have h : (∫ x in a..b, truncatedPower n x) = ∫ _ : ℝ in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro x hx
    simp [truncatedPower, (hx.2.trans_le hb).not_ge]
  simpa using h

theorem integral_truncatedPower (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, truncatedPower n x) = truncatedPower (n+1) b - truncatedPower (n+1) a := by
  by_cases ha : 0 ≤ a
  · exact integral_truncatedPower_nonneg n ha hab
  by_cases hb : b ≤ 0
  · rw [integral_truncatedPower_nonpos n hab hb, truncatedPower_succ_left hb,
      truncatedPower_succ_left (le_of_not_ge ha), sub_zero]
  have ha' : a ≤ 0 := le_of_not_ge ha
  have hb' : 0 ≤ b := le_of_not_ge hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_truncatedPower n a 0) (intervalIntegrable_truncatedPower n 0 b),
    integral_truncatedPower_nonpos n ha' le_rfl,
    integral_truncatedPower_nonneg n le_rfl hb',
    truncatedPower_succ_left (n := n) le_rfl, truncatedPower_succ_left ha', zero_add]

theorem box_convolution_truncatedPower {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (x : ℝ) :
    (box c ⋆ truncatedPower n) x = truncatedPower (n+1) x - truncatedPower (n+1) (x-c) :=
  (box_convolution hc _ _).trans (integral_truncatedPower n (by linarith))

theorem truncatedPower_zero_difference {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    truncatedPower 0 x - truncatedPower 0 (x-c) = box c x := by
  rw [truncatedPower_zero_degree, truncatedPower_zero_degree, box]
  by_cases hx : 0 ≤ x
  · by_cases hxc : x < c
    · have hxc' : ¬ 0 ≤ x-c := by linarith
      have hm : x ∈ Ico 0 c := ⟨hx, hxc⟩
      simp [hx, hxc', indicator_of_mem hm]
    · have hxc' : 0 ≤ x-c := sub_nonneg.mpr (le_of_not_gt hxc)
      have hm : x ∉ Ico 0 c := fun h => hxc h.2
      simp [hx, hxc', indicator_of_notMem hm]
  · have hxc : ¬ 0 ≤ x-c := by linarith
    have hm : x ∉ Ico 0 c := fun h => hx h.1
    simp [hx, hxc]

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set
open scoped Convolution Interval
namespace NilpotentActions

def finiteDifference (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun x => f x - f (x-c)

def iteratedDifference (widths : List ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  widths.foldr finiteDifference f

private theorem finiteDifference_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (c a b : ℝ) :
    IntervalIntegrable (finiteDifference c f) volume a b := by
  have hshift : IntervalIntegrable (fun x => f (x-c)) volume a b := by
    simpa only [sub_add_cancel] using (hf (a-c) (b-c)).comp_sub_right c
  exact (hf a b).sub hshift

private theorem iteratedDifference_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (widths : List ℝ) (a b : ℝ) :
    IntervalIntegrable (iteratedDifference widths f) volume a b := by
  induction widths generalizing a b with
  | nil => exact hf a b
  | cons c tail ih => exact finiteDifference_intervalIntegrable ih c a b

theorem finiteDifference_box_convolution {a : ℝ} (ha : 0 ≤ a) (c : ℝ) {f : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) :
    finiteDifference c (box a ⋆ f) = box a ⋆ finiteDifference c f := by
  funext x
  rw [finiteDifference, box_convolution ha, box_convolution ha, box_convolution ha,
    show x-c-a = x-a-c by ring, ← intervalIntegral.integral_comp_sub_right]
  have hshift : IntervalIntegrable (fun t => f (t-c)) volume (x-a) x := by
    simpa only [sub_add_cancel] using (hf (x-a-c) (x-c)).comp_sub_right c
  exact (intervalIntegral.integral_sub (hf (x-a) x) hshift).symm

theorem iteratedDifference_box_convolution {a : ℝ} (ha : 0 ≤ a) (widths : List ℝ)
    {f : ℝ → ℝ} (hf : ∀ u v, IntervalIntegrable f volume u v) :
    iteratedDifference widths (box a ⋆ f) = box a ⋆ iteratedDifference widths f := by
  induction widths with
  | nil => rfl
  | cons c widths ih =>
    change finiteDifference c (iteratedDifference widths (box a ⋆ f)) =
      box a ⋆ finiteDifference c (iteratedDifference widths f)
    rw [ih, finiteDifference_box_convolution ha _ (iteratedDifference_intervalIntegrable hf widths)]

/-- The finite difference of order `n+1` of the truncated power of degree `n` is a box spline. -/
theorem iteratedDifference_truncatedPower {base : ℝ} (hb : 0 ≤ base) (widths : List ℝ)
    (hw : ∀ c ∈ widths, 0 ≤ c) :
    iteratedDifference (widths ++ [base]) (truncatedPower widths.length) = boxChain base widths := by
  have hcomm (a c : ℝ) (f : ℝ → ℝ) : finiteDifference a (finiteDifference c f) =
      finiteDifference c (finiteDifference a f) := by
    funext x
    simp only [finiteDifference]
    rw [show x-a-c = x-c-a by ring]
    ring
  have hfold (a : ℝ) (w : List ℝ) (f : ℝ → ℝ) :
      finiteDifference a (iteratedDifference w f) = iteratedDifference w (finiteDifference a f) := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      change finiteDifference a (finiteDifference c (iteratedDifference w f)) =
        finiteDifference c (iteratedDifference w (finiteDifference a f))
      rw [hcomm, ih]
  induction widths with
  | nil =>
    funext x
    exact truncatedPower_zero_difference hb x
  | cons a widths ih =>
    have ha : 0 ≤ a := hw a (List.mem_cons_self ..)
    have hw' (c : ℝ) (hc : c ∈ widths) : 0 ≤ c := hw c (List.mem_cons_of_mem a hc)
    have hbox' : finiteDifference a (truncatedPower (widths.length+1)) =
        box a ⋆ truncatedPower widths.length :=
      funext fun x => (box_convolution_truncatedPower ha _ x).symm
    change finiteDifference a (iteratedDifference (widths ++ [base])
      (truncatedPower (widths.length+1))) = box a ⋆ boxChain base widths
    rw [hfold, hbox',
      iteratedDifference_box_convolution ha _ (intervalIntegrable_truncatedPower _), ih hw']

private theorem integrable_compact_convolution {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (hg : Measurable g)
    (hb : ∀ a b : ℝ, ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖g t‖ ≤ M) (x : ℝ) :
    Integrable (fun t => f t * g (x-t)) volume := by
  obtain ⟨M, hM, hbound⟩ := hb (x-B) (x-A)
  refine (hf.norm.mul_const M).mono' (hf.aestronglyMeasurable.mul
    (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun t => by
    by_cases ht : t ∈ Icc A B
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact hbound _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simp [hs t ht]

set_option maxHeartbeats 700000 in
private theorem finiteDifference_convolution_eq {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (c : ℝ)
    (hg : Measurable g) (hb : ∀ a b : ℝ, ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖g t‖ ≤ M) :
    finiteDifference c f ⋆ g = f ⋆ finiteDifference c g := by
  funext x
  have hmain := integrable_compact_convolution hf hs hg hb x
  have hshift := integrable_compact_convolution hf hs hg hb (x-c)
  have htranslate (t : ℝ) : f (t-c)*g (x-t) = (fun u => f u*g ((x-c)-u)) (t-c) := by
    change _ = f (t-c)*g ((x-c)-(t-c))
    rw [show (x-c)-(t-c) = x-t by ring]
  have hcomp : MeasurePreserving (fun t : ℝ => t-c) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c)
  have hsecond : Integrable (fun t => f (t-c)*g (x-t)) volume := by
    simp_rw [htranslate]
    have hh := hcomp.integrable_comp_of_integrable (g := fun u => f u*g ((x-c)-u)) hshift
    exact hh
  have hright (t : ℝ) : f t*g ((x-t)-c) = f t*g ((x-c)-t) := by
    rw [show x-t-c = x-c-t by ring]
  change (∫ t, (f t-f (t-c))*g (x-t)) = ∫ t, f t*(g (x-t)-g (x-t-c))
  simp_rw [sub_mul, mul_sub, hright]
  rw [integral_sub hmain hsecond, integral_sub hmain hshift]
  congr 1
  simp_rw [htranslate]
  simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun u => f u*g ((x-c)-u)) (-c)

theorem finiteDifference_convolution_output {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (c : ℝ)
    (hg : Measurable g) (hb : ∀ a b : ℝ, ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖g t‖ ≤ M) :
    finiteDifference c f ⋆ g = finiteDifference c (f ⋆ g) := by
  rw [finiteDifference_convolution_eq hf hs c hg hb]
  funext x
  change (∫ t, f t*(g (x-t)-g (x-t-c))) = (∫ t, f t*g (x-t)) - ∫ t, f t*g (x-c-t)
  simp_rw [mul_sub, show ∀ t : ℝ, x-t-c = x-c-t by intro t; ring]
  exact integral_sub (integrable_compact_convolution hf hs hg hb x)
    (integrable_compact_convolution hf hs hg hb (x-c))

private theorem finiteDifference_integrable {f : ℝ → ℝ} (hf : Integrable f volume) (c : ℝ) :
    Integrable (finiteDifference c f) volume := by
  have hcomp : MeasurePreserving (fun t : ℝ => t-c) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c)
  exact hf.sub (hcomp.integrable_comp_of_integrable hf)

private theorem finiteDifference_eq_zero_outside {f : ℝ → ℝ} {A B : ℝ}
    (hs : ∀ t ∉ Icc A B, f t = 0) {c : ℝ} (hc : 0 ≤ c) :
    ∀ t ∉ Icc A (B+c), finiteDifference c f t = 0 := by
  intro t ht
  have ht₁ : t ∉ Icc A B := fun h => ht ⟨h.1, by linarith [h.2]⟩
  have ht₂ : t-c ∉ Icc A B := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [finiteDifference, hs t ht₁, hs _ ht₂, sub_self]

theorem iteratedDifference_convolution_eq {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (hg : Measurable g)
    (hb : ∀ a b : ℝ, ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖g t‖ ≤ M)
    (widths : List ℝ) (hw : ∀ c ∈ widths, 0 ≤ c) :
    iteratedDifference widths f ⋆ g = f ⋆ iteratedDifference widths g := by
  have haux (w : List ℝ) (hw : ∀ c ∈ w, 0 ≤ c) :
      Integrable (iteratedDifference w f) volume ∧
      ∀ t ∉ Icc A (B+w.sum), iteratedDifference w f t = 0 := by
    induction w with
    | nil => exact ⟨hf, by simpa [iteratedDifference] using hs⟩
    | cons c w ih =>
      obtain ⟨hi, hh⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
      refine ⟨finiteDifference_integrable hi c, ?_⟩
      simpa [iteratedDifference, List.sum_cons, add_comm, add_left_comm, add_assoc] using
        finiteDifference_eq_zero_outside hh (hw c (List.mem_cons_self ..))
  induction widths generalizing g with
  | nil => rfl
  | cons c widths ih =>
    have hrest (y : ℝ) (hy : y ∈ widths) : 0 ≤ y := hw y (List.mem_cons_of_mem _ hy)
    obtain ⟨hi, hh⟩ := haux widths hrest
    have hm : Measurable (finiteDifference c g) := hg.sub (hg.comp (measurable_id.sub_const c))
    have hbound (a b : ℝ) : ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖finiteDifference c g t‖ ≤ M := by
      obtain ⟨N, hN, h₁⟩ := hb a b
      obtain ⟨P, hP, h₂⟩ := hb (a-c) (b-c)
      refine ⟨N+P, add_nonneg hN hP, fun t ht => (norm_sub_le _ _).trans (add_le_add (h₁ t ht) ?_)⟩
      exact h₂ _ ⟨sub_le_sub_right ht.1 c, sub_le_sub_right ht.2 c⟩
    change (finiteDifference c (iteratedDifference widths f)) ⋆ g =
      f ⋆ finiteDifference c (iteratedDifference widths g)
    rw [finiteDifference_convolution_eq hi hh c hg hb, ih hm hbound hrest]
    congr 1
    clear hg hb hm hbound hi hh haux hrest hw ih
    induction widths with
    | nil => rfl
    | cons a w ih =>
      change finiteDifference a (iteratedDifference w (finiteDifference c g)) =
        finiteDifference c (finiteDifference a (iteratedDifference w g))
      rw [ih]
      funext x
      simp only [finiteDifference]
      rw [show x-a-c = x-c-a by ring]
      ring

/-- Convolution with the signed difference of a compactly supported function lowers the spike to a spline. -/
theorem iteratedDifference_convolution_spike {f : ℝ → ℝ} {A B base : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0)
    (hb : 0 ≤ base) (widths : List ℝ) (hw : ∀ c ∈ widths, 0 ≤ c) :
    iteratedDifference (widths ++ [base]) f ⋆ truncatedPower widths.length = f ⋆ boxChain base widths := by
  have hbounded (a b : ℝ) : ∃ M ≥ 0, ∀ t ∈ Icc a b, ‖truncatedPower widths.length t‖ ≤ M := by
    refine ⟨(max 0 b)^widths.length / (widths.length.factorial : ℝ), by positivity, ?_⟩
    intro t ht
    by_cases hp : 0 ≤ t
    · have ht₀ : 0 ≤ t ^ widths.length / (widths.length.factorial : ℝ) := by positivity
      rw [truncatedPower, ite_eq_left hp, Real.norm_of_nonneg ht₀]
      gcongr
      exact ht.2.trans (le_max_right _ _)
    · rw [truncatedPower, ite_eq_right hp, norm_zero]
      positivity
  have hwidths (c : ℝ) (hc : c ∈ widths ++ [base]) : 0 ≤ c := by
    rcases List.mem_append.mp hc with hc' | hc'
    · exact hw c hc'
    · obtain rfl := List.mem_singleton.mp hc'
      exact hb
  rw [iteratedDifference_convolution_eq hf hs (measurable_truncatedPower _) hbounded _ hwidths,
    iteratedDifference_truncatedPower hb widths hw]

end NilpotentActions
end

noncomputable section
open Set MeasureTheory
open scoped Convolution
namespace NilpotentActions

/-- Successive choices of binary digit with widths $1/2,1/4,\ldots,2^{-d}$. -/
def dyadicWidths : ℕ → List ℝ
  | 0 => []
  | d+1 => (1/2) :: (dyadicWidths d).map (fun a => a/2)

theorem dyadicWidths_length (d : ℕ) : (dyadicWidths d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [dyadicWidths, ih]

theorem dyadicWidths_positive (d : ℕ) : ∀ a ∈ dyadicWidths d, 0 < a := by
  induction d with
  | zero => simp [dyadicWidths]
  | succ d ih =>
    intro a ha
    change a ∈ (1/2 : ℝ) :: (dyadicWidths d).map (fun b => b/2) at ha
    rcases List.mem_cons.mp ha with rfl | h
    · norm_num
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact div_pos (ih b hb) (by norm_num)

theorem dyadicWidths_sum (d : ℕ) : dyadicWidth d + (dyadicWidths d).sum = 1 := by
  have hsum (l : List ℝ) : (l.map (fun a => a/2)).sum = l.sum/2 := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  induction d with
  | zero => simp [dyadicWidth, dyadicWidths]
  | succ d ih =>
    simp only [dyadicWidth, dyadicWidths, List.sum_cons, hsum]
    linarith

theorem dyadicWidth_positive (d : ℕ) : 0 < dyadicWidth d := by
  rw [dyadicWidth_eq]
  positivity

def splineWidths (d : ℕ) : List ℝ :=
  (1/2 : ℝ) :: (1/2 : ℝ) :: (1/2 : ℝ) :: (1/2 : ℝ) :: dyadicWidths d

def boxSpline (d : ℕ) : ℝ → ℝ := boxChain (dyadicWidth d) (splineWidths d)

theorem splineWidths_positive (d : ℕ) (r : ℝ) (hr : r ∈ splineWidths d) : 0 < r := by
  simp only [splineWidths, List.mem_cons, or_self_left] at hr
  rcases hr with rfl | hr
  · norm_num
  · exact dyadicWidths_positive d r hr

theorem integrable_boxSpline (d : ℕ) : Integrable (boxSpline d) volume := integrable_boxChain _ _

theorem boxSpline_nonneg (d : ℕ) (x : ℝ) : 0 ≤ boxSpline d x := boxChain_nonneg _ _ _

theorem boxSpline_mass_pos (d : ℕ) : 0 < ∫ x, boxSpline d x := by
  change 0 < ∫ x, boxChain (dyadicWidth d) (splineWidths d) x
  rw [integral_boxChain (dyadicWidth_positive d).le _ (fun r hr => (splineWidths_positive d r hr).le)]
  exact mul_pos (dyadicWidth_positive d) (List.prod_pos (splineWidths_positive d))

theorem boxSpline_eq_zero_outside (d : ℕ) (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 3) : boxSpline d x = 0 := by
  have hsum : dyadicWidth d + (splineWidths d).sum = 3 := by
    simp only [splineWidths, List.sum_cons]
    linarith [dyadicWidths_sum d]
  exact boxChain_eq_zero_outside (splineWidths d) (fun a ha => (splineWidths_positive d a ha).le)
    x (by simpa only [hsum] using hx)

private theorem iteratedDifference_half (c : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDifference (c.map (fun a => a/2)) (fun y => f (2*y)) x = iteratedDifference c f (2*x) := by
  induction c generalizing x with
  | nil => rfl
  | cons a c ih =>
    change iteratedDifference (c.map (fun a => a/2)) (fun y => f (2*y)) x -
        iteratedDifference (c.map (fun a => a/2)) (fun y => f (2*y)) (x-a/2) =
      iteratedDifference c f (2*x) - iteratedDifference c f (2*x-a)
    rw [ih, ih, show 2*(x-a/2) = 2*x-a by ring]

private theorem box_half_width (a : ℝ) (x : ℝ) : box (a/2) x = box a (2*x) := by
  have h : x ∈ Ico (0 : ℝ) (a/2) ↔ 2*x ∈ Ico (0 : ℝ) a := by
    simp only [mem_Ico]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases hx : x ∈ Ico (0 : ℝ) (a/2)
  · rw [box, box, indicator_of_mem hx, indicator_of_mem (h.mp hx)]
  · rw [box, box, indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]

theorem realDyadicSign_eq_iteratedDifference (d : ℕ) :
    realDyadicSign d = iteratedDifference (dyadicWidths d) (box (dyadicWidth d)) := by
  induction d with
  | zero =>
    funext x
    by_cases h : x ∈ Ico (0 : ℝ) 1 <;> simp [realDyadicSign, iteratedDifference, dyadicWidths, dyadicWidth, box, h]
  | succ d ih =>
    have hBox : box (dyadicWidth (d+1)) = fun x => box (dyadicWidth d) (2*x) := by
      funext x
      exact box_half_width _ _
    funext x
    rw [realDyadicSign_succ, ih, hBox]
    change _ = iteratedDifference ((dyadicWidths d).map (fun a => a/2))
        (fun y => box (dyadicWidth d) (2*y)) x -
      iteratedDifference ((dyadicWidths d).map (fun a => a/2)) (fun y => box (dyadicWidth d) (2*y)) (x-1/2)
    rw [iteratedDifference_half, iteratedDifference_half, show 2*(x-1/2) = 2*x-1 by ring]

theorem half_sign_eq_difference : realDyadicSign 1 = finiteDifference (1/2) (box (1/2)) := by
  rw [realDyadicSign_eq_iteratedDifference]
  simp [dyadicWidths, dyadicWidth, iteratedDifference]

private theorem measurable_realDyadicSign (d : ℕ) : Measurable (realDyadicSign d) := by
  induction d with
  | zero =>
    convert (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1)) using 1
    funext x
    by_cases h : x ∈ Ico (0 : ℝ) 1 <;> simp [realDyadicSign, h]
  | succ d ih =>
    change Measurable (fun x => realDyadicSign (d+1) x)
    simp_rw [realDyadicSign_succ]
    exact (ih.comp (measurable_const.mul measurable_id)).sub
      (ih.comp ((measurable_const.mul measurable_id).sub_const 1))

private theorem norm_realDyadicSign_le_one (d : ℕ) (x : ℝ) : ‖realDyadicSign d x‖ ≤ 1 := by
  by_cases h : x ∈ Ico (0 : ℝ) 1
  · simp [realDyadicSign, h, norm_prod, norm_pow]
  · simp [realDyadicSign, h]

theorem integrable_realDyadicSign (d : ℕ) : Integrable (realDyadicSign d) volume := by
  have h : IntegrableOn (realDyadicSign d) (Ico (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound (by simp [Real.volume_Ico]) (measurable_realDyadicSign d).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_realDyadicSign_le_one d))
  convert h.integrable_indicator measurableSet_Ico using 1
  funext x
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, realDyadicSign, ite_eq_right hx]

private theorem half_box_norm_convolution_le {g : ℝ → ℝ} {M : ℝ}
    (h : ∀ x, ‖g x‖ ≤ M) (x : ℝ) : ‖(box (1/2) ⋆ g) x‖ ≤ M/2 := by
  rw [box_convolution (by norm_num), intervalIntegral.integral_of_le (by linarith)]
  have hi : Integrable (fun _ : ℝ => M) (volume.restrict (Ioc (x-1/2) x)) := by
    rw [← IntegrableOn]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have h₁ := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (x-1/2) x)) g
  by_cases hg : Integrable g (volume.restrict (Ioc (x-1/2) x))
  · refine h₁.trans ((integral_mono hg.norm hi h).trans_eq ?_)
    rw [integral_const]
    have he : (volume.restrict (Ioc (x-1/2) x)).real univ = 1/2 := by
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, show x-(x-1/2) = 1/2 by ring,
        ENNReal.toReal_ofReal (by norm_num)]
    rw [he, smul_eq_mul]
    ring
  · rw [integral_undef hg, norm_zero]
    exact div_nonneg ((norm_nonneg (g x)).trans (h x)) (by norm_num)

set_option maxHeartbeats 3000000 in
/-- The sign convolution has two half-width differences and one difference for each binary digit. -/
theorem sign_convolution_eq (d : ℕ) :
    realDyadicSign 1 ⋆ (realDyadicSign 1 ⋆ realDyadicSign d) =
      iteratedDifference (1/2 :: 1/2 :: dyadicWidths d) (boxChain (dyadicWidth d) [1/2,1/2]) := by
  let g := realDyadicSign d
  let b := box (1/2)
  let m := b ⋆ g
  have hb : Integrable b volume := integrable_box _
  have hs (t : ℝ) (ht : t ∉ Icc (0 : ℝ) (1/2)) : b t = 0 := by
    exact indicator_of_notMem (fun h : t ∈ Ico (0 : ℝ) (1/2) => ht ⟨h.1,h.2.le⟩) _
  have h₁ : finiteDifference (1/2) b ⋆ g = finiteDifference (1/2) m :=
    finiteDifference_convolution_output hb hs _ (measurable_realDyadicSign d)
      (fun _ _ => ⟨1, zero_le_one, fun x _ => norm_realDyadicSign_le_one d x⟩)
  have hi : Integrable m volume := hb.integrable_convolution _ (integrable_realDyadicSign d)
  have hm : Measurable m := (continuous_box_convolution (by norm_num) (integrable_realDyadicSign d)).measurable
  have hm₀ (x : ℝ) : ‖m x‖ ≤ 1/2 := by
    simpa only [m, b, g, one_div] using half_box_norm_convolution_le (norm_realDyadicSign_le_one d) x
  have h₂ : finiteDifference (1/2) b ⋆ finiteDifference (1/2) m =
      finiteDifference (1/2) (b ⋆ finiteDifference (1/2) m) :=
    finiteDifference_convolution_output hb hs _ (hm.sub (hm.comp (measurable_id.sub_const _)))
      (fun _ _ => ⟨1, zero_le_one, fun x _ => (norm_sub_le _ _).trans (by linarith [hm₀ x, hm₀ (x-1/2)])⟩)
  rw [half_sign_eq_difference, h₁, h₂, ← finiteDifference_box_convolution (by norm_num) _
    (fun _ _ => hi.intervalIntegrable)]
  have hbase : ∀ a c, IntervalIntegrable (box (dyadicWidth d)) volume a c :=
    fun _ _ => (integrable_box _).intervalIntegrable
  have hmid : ∀ a c, IntervalIntegrable (box (1/2) ⋆ box (dyadicWidth d)) volume a c :=
    fun _ _ => ((integrable_box (1/2)).integrable_convolution _ (integrable_box _)).intervalIntegrable
  change finiteDifference (1/2) (finiteDifference (1/2) (box (1/2) ⋆ (box (1/2) ⋆ realDyadicSign d))) =
    finiteDifference (1/2) (finiteDifference (1/2) (iteratedDifference (dyadicWidths d)
      (box (1/2) ⋆ (box (1/2) ⋆ box (dyadicWidth d)))))
  rw [realDyadicSign_eq_iteratedDifference, ← iteratedDifference_box_convolution (by norm_num) _ hbase,
    ← iteratedDifference_box_convolution (by norm_num) _ hmid]

/-- The sign convolution against the truncated power equals the ordinary box convolution. -/
theorem sign_convolution_spike (d : ℕ) (w : List ℝ) (a : ℝ)
    (hsplit : (1/2 : ℝ) :: (1/2 : ℝ) :: dyadicWidths d = w ++ [a]) :
    (realDyadicSign 1 ⋆ (realDyadicSign 1 ⋆ realDyadicSign d)) ⋆ truncatedPower (d+1) =
      boxChain (dyadicWidth d) [1/2,1/2] ⋆ boxChain a w := by
  have hpos (c : ℝ) (hc : c ∈ (1/2 : ℝ) :: (1/2 : ℝ) :: dyadicWidths d) : 0 < c := by
    rcases List.mem_cons.mp hc with rfl | hc
    · norm_num
    rcases List.mem_cons.mp hc with rfl | hc
    · norm_num
    exact dyadicWidths_positive d c hc
  have ha : 0 ≤ a := (hpos a (by rw [hsplit]; simp)).le
  have hw (c : ℝ) (hc : c ∈ w) : 0 ≤ c := (hpos c (by rw [hsplit]; exact List.mem_append_left _ hc)).le
  have hl := congrArg List.length hsplit
  simp only [List.length_cons, dyadicWidths_length, List.length_append, List.length_nil] at hl
  have hlen : d+1 = w.length := by omega
  rw [sign_convolution_eq, hsplit, hlen]
  exact iteratedDifference_convolution_spike (integrable_boxChain _ _)
    (fun x hx => boxChain_eq_zero_outside _ (by intro b h; simp at h; simp [h]) x hx) ha w hw

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set
open scoped Convolution
namespace NilpotentActions

private theorem box_nonnegative (a x : ℝ) : 0 ≤ box a x := by
  by_cases h : x ∈ Ico 0 a <;> simp [box, h]

theorem box_translate_sub_eq {W s : ℝ} (hW : 0 ≤ W) (hs : 0 ≤ s) (x : ℝ) :
    box W (x-s) - box W x = box s (x-W) - box s x := by
  simp_rw [← truncatedPower_zero_difference hW, ← truncatedPower_zero_difference hs]
  rw [show x-s-W = x-W-s by ring]
  ring

/-- Translating an interval by a nonnegative distance changes its indicator by at most twice that distance in L1. -/
theorem integral_norm_box_translate_sub_le {W s : ℝ} (hW : 0 ≤ W) (hs : 0 ≤ s) :
    (∫ x, ‖box W (x-s) - box W x‖) ≤ 2*s := by
  have hpres : MeasurePreserving (fun x : ℝ => x-W) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-W)
  have hi : Integrable (fun x => box s (x-W)) volume :=
    hpres.integrable_comp_of_integrable (integrable_box s)
  have hnorm (x : ℝ) : ‖box s (x-W)‖ = box s (x-W) := Real.norm_of_nonneg (box_nonnegative _ _)
  have hnorm' (x : ℝ) : ‖box s x‖ = box s x := Real.norm_of_nonneg (box_nonnegative _ _)
  simp_rw [box_translate_sub_eq hW hs]
  calc
    _ ≤ ∫ x, box s (x-W) + box s x :=
      integral_mono (hi.sub (integrable_box s)).norm (hi.add (integrable_box s))
        (fun x => by
          change ‖box s (x-W)-box s x‖ ≤ box s (x-W)+box s x
          simpa only [hnorm, hnorm'] using norm_sub_le (box s (x-W)) (box s x))
    _ = _ := by
      rw [integral_add hi (integrable_box s)]
      have hshift : (∫ x, box s (x-W)) = ∫ x, box s x := by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (box s) (-W)
      rw [hshift, integral_box hs]
      ring

def normalizedBox (W : ℝ) : ℝ → ℝ := fun x => W⁻¹ * box W x

theorem integrable_normalizedBox (W : ℝ) : Integrable (normalizedBox W) volume :=
  (integrable_box W).const_mul _

theorem integral_normalizedBox {W : ℝ} (hW : 0 < W) : (∫ x, normalizedBox W x) = 1 := by
  unfold normalizedBox
  rw [integral_const_mul, integral_box hW.le, inv_mul_cancel₀ hW.ne']

theorem integral_norm_normalizedBox_translate_sub_le {W s : ℝ} (hW : 0 < W) (hs : 0 ≤ s) :
    (∫ x, ‖normalizedBox W (x-s) - normalizedBox W x‖) ≤ 2*s/W := by
  simp only [normalizedBox, ← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hW.le), integral_const_mul]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_box_translate_sub_le hW.le hs) (inv_nonneg.mpr hW.le)

/-- Smoothing a normalized interval by a nonnegative compact probability kernel changes it by at most `2*H/W`. -/
theorem normalizedBox_smoothing_error {g : ℝ → ℝ} {W H : ℝ} (hW : 0 < W)
    (hg : Integrable g volume) (hpos : ∀ s, 0 ≤ g s) (hmass : ∫ s, g s = 1)
    (hsupp : ∀ s ∉ Icc (0 : ℝ) H, g s = 0) :
    (∫ x, ‖(g ⋆ normalizedBox W) x - normalizedBox W x‖) ≤ 2*H/W := by
  let b := normalizedBox W
  let F (p : ℝ × ℝ) := g p.2 * b (p.1-p.2)
  let G (p : ℝ × ℝ) := g p.2 * b p.1
  have hb : Integrable b volume := integrable_normalizedBox W
  have hF : Integrable F (volume.prod volume) := hg.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hb
  have hG : Integrable G (volume.prod volume) := (hg.mul_prod hb).swap
  have hdiff : Integrable (F-G) (volume.prod volume) := hF.sub hG
  have heq : ∀ᵐ x : ℝ, (g ⋆ b) x - b x = ∫ s, (F-G) (x,s) := by
    filter_upwards [hF.prod_right_ae, hG.prod_right_ae] with x hx hx'
    change (∫ s, F (x,s)) - b x = ∫ s, F (x,s)-G (x,s)
    rw [integral_sub hx hx']
    congr 1
    change b x = ∫ s, g s*b x
    rw [integral_mul_const, hmass, one_mul]
  calc
    _ = ∫ x, ‖∫ s, (F-G) (x,s)‖ := integral_congr_ae (heq.mono fun _ h => congrArg norm h)
    _ ≤ ∫ x, ∫ s, ‖(F-G) (x,s)‖ :=
      integral_mono hdiff.integral_prod_left.norm hdiff.norm.integral_prod_left
        (fun x => norm_integral_le_integral_norm _)
    _ = ∫ s, ∫ x, ‖(F-G) (x,s)‖ := by
      exact integral_integral_swap (show Integrable (Function.uncurry fun x s => ‖(F-G) (x,s)‖)
        (volume.prod volume) from hdiff.norm)
    _ ≤ ∫ s, g s*(2*H/W) := by
      apply integral_mono hdiff.norm.integral_prod_right (hg.mul_const _)
      intro s
      have he (x : ℝ) : ‖(F-G) (x,s)‖ = g s * ‖b (x-s)-b x‖ := by
        change ‖g s*b (x-s) - g s*b x‖ = _
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hpos s)]
      simp_rw [he, integral_const_mul]
      by_cases hs : s ∈ Icc (0 : ℝ) H
      · apply mul_le_mul_of_nonneg_left _ (hpos s)
        exact (integral_norm_normalizedBox_translate_sub_le hW hs.1).trans
          (div_le_div_of_nonneg_right (by linarith [hs.2]) hW.le)
      · rw [hsupp s hs, zero_mul, zero_mul]
    _ = _ := by rw [integral_mul_const, hmass, one_mul]

theorem normalizedBox_smoothing_mass {g : ℝ → ℝ} {W : ℝ} (hW : 0 < W)
    (hg : Integrable g volume) (hmass : ∫ s, g s = 1) :
    (∫ x, (g ⋆ normalizedBox W) x) = 1 := by
  rw [integral_convolution _ hg (integrable_normalizedBox W), hmass, integral_normalizedBox hW]
  exact one_mul 1

theorem normalizedBox_smoothing_support {g : ℝ → ℝ} {W H : ℝ}
    (hs : ∀ s ∉ Icc (0 : ℝ) H, g s = 0) (x : ℝ) (hx : x ∉ Icc 0 (H+W)) :
    (g ⋆ normalizedBox W) x = 0 := by
  change (∫ s, g s * normalizedBox W (x-s)) = 0
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun s => by
    by_cases h : s ∈ Icc (0 : ℝ) H
    · have h' : x-s ∉ Ico (0 : ℝ) W := fun hs' => hx ⟨by linarith [h.1, hs'.1], by linarith [h.2, hs'.2]⟩
      simp [normalizedBox, box, h']
    · simp [hs s h]

theorem choose_smoothing_width {η : ℝ} (hη : 0 < η) :
    ∃ W : ℕ, 0 < W ∧ 6/(W : ℝ) ≤ η/2 := by
  obtain ⟨W, hW⟩ := exists_nat_gt (12/η)
  have hWr : 0 < (W : ℝ) := (show 0 < 12/η by positivity).trans hW
  refine ⟨W, by exact_mod_cast hWr, (div_le_iff₀ hWr).2 ?_⟩
  nlinarith [(div_lt_iff₀ hη).1 hW]

/-- The normalized box spline has mass one and is supported in `[0,3]`. -/
def probabilityBoxSpline (d : ℕ) (x : ℝ) : ℝ :=
  (∫ t, boxSpline d t)⁻¹ * boxSpline d x

theorem probabilityBoxSpline_mass (d : ℕ) : (∫ x, probabilityBoxSpline d x) = 1 := by
  unfold probabilityBoxSpline
  rw [integral_const_mul, inv_mul_cancel₀ (boxSpline_mass_pos d).ne']

theorem exists_initial_smoothing (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ W : ℕ, 0 < W ∧ 6/(W : ℝ) ≤ η/2 ∧
      let g := probabilityBoxSpline d ⋆ normalizedBox W
      (∫ x, g x) = 1 ∧ (∫ x, ‖g x - normalizedBox W x‖) ≤ η/2 ∧
        ∀ x ∉ Icc (0 : ℝ) ((W : ℝ)+3), g x = 0 := by
  obtain ⟨W, hW, hηW⟩ := choose_smoothing_width hη
  refine ⟨W,hW,hηW,?_⟩
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hi : Integrable (probabilityBoxSpline d) volume := (integrable_boxSpline d).const_mul _
  have hgn (s : ℝ) : 0 ≤ probabilityBoxSpline d s :=
    mul_nonneg (inv_nonneg.mpr (boxSpline_mass_pos d).le) (boxSpline_nonneg d s)
  have hs (s : ℝ) (hs : s ∉ Icc (0 : ℝ) 3) : probabilityBoxSpline d s = 0 := by
    rw [probabilityBoxSpline, boxSpline_eq_zero_outside d s hs, mul_zero]
  refine ⟨normalizedBox_smoothing_mass hW' hi (probabilityBoxSpline_mass d), ?_, ?_⟩
  · exact (normalizedBox_smoothing_error hW' hi hgn (probabilityBoxSpline_mass d) hs).trans (by norm_num; exact hηW)
  · intro x hx
    apply normalizedBox_smoothing_support hs x
    simpa only [add_comm (3 : ℝ)] using hx

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Set
namespace NilpotentActions

def unitBin (w : ℤ) : Set ℝ := Set.Ico (w : ℝ) ((w : ℝ)+1)

def binIntegral (f : ℝ → ℝ) (w : ℤ) : ℝ := ∫ t in unitBin w, f t

theorem unitBin_disjoint {i j : ℤ} (h : i ≠ j) : Disjoint (unitBin i) (unitBin j) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  rcases lt_or_gt_of_ne h with hi | hj
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact (not_lt_of_ge (h'.trans ht'.1)) ht.2
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    exact (not_lt_of_ge (h'.trans ht.1)) ht'.2

theorem sum_abs_binIntegral_le (s : Finset ℤ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∑ w ∈ s, |binIntegral f w|) ≤ ∫ t, |f t| := by
  calc
    _ ≤ ∑ w ∈ s, ∫ t in unitBin w, |f t| := by
      apply sum_le_sum
      intro w _
      exact norm_integral_le_integral_norm (μ := volume.restrict (unitBin w)) f
    _ = ∫ t in ⋃ w ∈ s, unitBin w, |f t| := by
      symm
      exact integral_biUnion_finset s (fun _ _ => measurableSet_Ico)
        (fun _ _ _ _ h => unitBin_disjoint h) (fun _ _ => hf.norm.integrableOn)
    _ ≤ _ := setIntegral_le_integral hf.norm (Filter.Eventually.of_forall fun _ => abs_nonneg _)

theorem sum_abs_binIntegral_sub_le (s : Finset ℤ) {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∑ w ∈ s, |binIntegral f w - binIntegral g w|) ≤ ∫ t, |f t-g t| := by
  have heq (w : ℤ) : binIntegral f w - binIntegral g w = binIntegral (f-g) w := by
    unfold binIntegral
    change _ = ∫ t in unitBin w, f t - g t
    rw [integral_sub hf.integrableOn hg.integrableOn]
  simpa only [heq, Pi.sub_apply] using sum_abs_binIntegral_le s (hf.sub hg)

theorem binIntegral_interval (N : ℕ) (w : ℤ) :
    binIntegral (box N) w = if 0 ≤ w ∧ w < (N : ℤ) then 1 else 0 := by
  unfold binIntegral
  by_cases hw : 0 ≤ w ∧ w < (N : ℤ)
  · have h0 : (0 : ℝ) ≤ w := by exact_mod_cast hw.1
    have hN : (w : ℝ)+1 ≤ N := by exact_mod_cast (show w+1 ≤ (N : ℤ) by omega)
    have heq : (∫ t in unitBin w, box N t) = ∫ _ in unitBin w, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      have hm : t ∈ Ico (0 : ℝ) (N : ℝ) := ⟨h0.trans ht.1, ht.2.trans_le hN⟩
      simp [box, indicator_of_mem hm]
    rw [heq, setIntegral_const, unitBin, Real.volume_real_Ico_of_le (by linarith), ite_eq_left hw]
    simp
  · rw [ite_eq_right hw]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hn : t ∉ Ico (0 : ℝ) (N : ℝ) := by
      intro ht'
      rcases lt_or_ge w 0 with hneg | hpos
      · have hwc : (w : ℝ)+1 ≤ 0 := by exact_mod_cast (show w+1 ≤ 0 by omega)
        exact (not_lt_of_ge (hwc.trans ht'.1)) ht.2
      · have hwc : (N : ℝ) ≤ w := by
          exact_mod_cast (show (N : ℤ) ≤ w by omega)
        exact (not_lt_of_ge (hwc.trans ht.1)) ht'.2
    simp [box, indicator_of_notMem hn]

def dilationDensity (r : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun t => r⁻¹*f (t/r)

theorem integrable_dilationDensity {f : ℝ → ℝ} (hf : Integrable f volume) {r : ℝ} (hr : r ≠ 0) :
    Integrable (dilationDensity r f) volume := (hf.comp_div hr).const_mul _

theorem integral_abs_dilationDensity {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    (∫ x, |dilationDensity r f x|) = ∫ x, |f x| := by
  simp only [dilationDensity, abs_mul, abs_of_pos (inv_pos.mpr hr), integral_const_mul]
  have he := Measure.integral_comp_div (fun x => |f x|) r
  rw [abs_of_pos hr, smul_eq_mul] at he
  rw [he, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

theorem binIntegral_eq_zero_outside {f : ℝ → ℝ} {B : ℝ}
    (hs : ∀ t ∉ Icc 0 B, f t = 0) {w : ℤ} (hw : w < 0 ∨ B < (w : ℝ)) :
    binIntegral f w = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  apply hs
  intro ht'
  rcases hw with h | h
  · have h₁ : (w : ℝ)+1 ≤ 0 := by exact_mod_cast (show w+1 ≤ 0 by omega)
    exact (not_lt_of_ge ht'.1) (ht.2.trans_le h₁)
  · exact (not_lt_of_ge ht'.2) (h.trans_le ht.1)

theorem binIntegral_dilation_finite_support {f : ℝ → ℝ} {B r : ℝ} (hr : 0 < r)
    (hs : ∀ t ∉ Icc 0 B, f t = 0) :
    ∃ s : Finset ℤ, (∀ w ∈ s, 0 ≤ w) ∧ ∀ w ∉ s, binIntegral (dilationDensity r f) w = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (r*B)
  refine ⟨Finset.Icc 0 (N : ℤ), fun w hw => (Finset.mem_Icc.mp hw).1, fun w hw => ?_⟩
  apply binIntegral_eq_zero_outside (B := r*B)
  · intro t ht
    unfold dilationDensity
    rw [hs _ (fun hy => ht ⟨by simpa only [zero_mul] using (le_div_iff₀ hr).1 hy.1,
      by rw [mul_comm r B]; exact (div_le_iff₀ hr).1 hy.2⟩), mul_zero]
  · by_cases h : 0 ≤ w
    · right
      have hlt : (N : ℤ) < w := lt_of_not_ge (fun hh => hw (Finset.mem_Icc.mpr ⟨h,hh⟩))
      have hcast : (N : ℝ) < w := by exact_mod_cast hlt
      exact hN.trans hcast
    · exact Or.inl (lt_of_not_ge h)

theorem dilationDensity_normalizedBox {r W : ℝ} (hr : 0 < r) :
    dilationDensity r (normalizedBox W) = normalizedBox (r*W) := by
  funext x
  have hmb : x/r ∈ Ico (0 : ℝ) W ↔ x ∈ Ico (0 : ℝ) (r*W) := by
    simp only [Set.mem_Ico, le_div_iff₀ hr, zero_mul, div_lt_iff₀ hr, mul_comm W r]
  by_cases h : x ∈ Ico (0 : ℝ) (r*W)
  · simp [dilationDensity, normalizedBox, box, indicator_of_mem h, indicator_of_mem (hmb.mpr h), mul_inv_rev, mul_comm]
  · simp [dilationDensity, normalizedBox, box, indicator_of_notMem h, indicator_of_notMem (mt hmb.mp h)]

theorem sum_abs_binIntegral_dilation_le (s : Finset ℤ) {f : ℝ → ℝ} (hf : Integrable f volume)
    {r : ℝ} (hr : 0 < r) : (∑ w ∈ s, |binIntegral (dilationDensity r f) w|) ≤ ∫ t, |f t| := by
  exact (sum_abs_binIntegral_le s (integrable_dilationDensity hf hr.ne')).trans_eq (integral_abs_dilationDensity hr)

theorem sum_abs_binIntegral_dilation_sub_box (s : Finset ℤ) {f : ℝ → ℝ} (hf : Integrable f volume)
    {W r : ℝ} (hr : 0 < r) {N : ℕ} (hN : (N : ℝ) = r*W) :
    (∑ w ∈ s, |binIntegral (dilationDensity r f) w-
      (if 0 ≤ w ∧ w < (N : ℤ) then (N : ℝ)⁻¹ else 0)|) ≤ ∫ t, |f t-normalizedBox W t| := by
  have he (w : ℤ) : binIntegral (dilationDensity r (normalizedBox W)) w =
      if 0 ≤ w ∧ w < (N : ℤ) then (N : ℝ)⁻¹ else 0 := by
    rw [dilationDensity_normalizedBox hr, ← hN]
    change (∫ t in unitBin w, (N : ℝ)⁻¹*box N t) = _
    rw [integral_const_mul, show (∫ t in unitBin w, box N t) = binIntegral (box N) w from rfl,
      binIntegral_interval]
    split <;> simp
  simp_rw [← he]
  have h := sum_abs_binIntegral_sub_le s (integrable_dilationDensity hf hr.ne')
    (integrable_dilationDensity (integrable_normalizedBox W) hr.ne')
  convert h using 1
  have heq (t : ℝ) : dilationDensity r f t - dilationDensity r (normalizedBox W) t =
      dilationDensity r (f-normalizedBox W) t := by simp [dilationDensity, mul_sub]
  simp_rw [heq]
  exact (integral_abs_dilationDensity hr).symm

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
namespace NilpotentActions

/-- One term of a compact integral functional, either an atom or a constant density on an interval. -/
inductive IntegralPiece where
  | point (x : ℝ)
  | interval (a b : ℝ)

namespace IntegralPiece

def apply (f : ℝ → ℝ) : IntegralPiece → ℝ
  | .point x => f x
  | .interval a b => ∫ x in a..b, f x

def affine (s c : ℝ) : IntegralPiece → ℝ × IntegralPiece
  | .point x => (1, .point (s*x+c))
  | .interval a b => (s⁻¹, .interval (s*a+c) (s*b+c))

theorem apply_affine (s c : ℝ) (hs : s ≠ 0) (f : ℝ → ℝ) (t : IntegralPiece) :
    t.apply (fun x => f (s*x+c)) = (t.affine s c).1 * (t.affine s c).2.apply f := by
  cases t with
  | point x => simp [apply, affine]
  | interval a b =>
      change (∫ x in a..b, (fun y => f (y+c)) (s*x)) = s⁻¹ * ∫ x in s*a+c..s*b+c, f x
      rw [intervalIntegral.integral_comp_mul_left (fun y => f (y+c)) hs,
        intervalIntegral.integral_comp_add_right, smul_eq_mul]

private theorem translate_moment (p g : ℝ → ℝ) (c : ℝ) :
    (∫ x, p x * g (x-c)) = ∫ x, p (x+c) * g x := by
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun x => p x * g (x-c)) c
  simpa only [add_sub_cancel_right] using h.symm

theorem apply_moment_swap (p g : ℝ → ℝ) (t : IntegralPiece)
    (h : ∀ a b : ℝ, Integrable (fun z : ℝ × ℝ => p z.1 * g (z.1-z.2))
      (volume.prod (volume.restrict (Ioc a b)))) :
    (∫ x, p x * t.apply (fun y => g (x-y))) =
      t.apply (fun y => ∫ x, p (x+y) * g x) := by
  cases t with
  | point c => exact translate_moment p g c
  | interval a b =>
    have hswap (a b : ℝ) (hab : a ≤ b) :
        (∫ x, p x * (∫ y in a..b, g (x-y))) = ∫ y in a..b, ∫ x, p (x+y)*g x := by
      simp_rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
      rw [integral_integral_swap (show Integrable (Function.uncurry fun x y => p x * g (x-y))
        (volume.prod (volume.restrict (Ioc a b))) from h a b)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => translate_moment p g y)
    simp only [apply]
    rcases le_total a b with hab | hba
    · exact hswap a b hab
    · simp_rw [intervalIntegral.integral_symm b a, mul_neg, integral_neg]
      rw [hswap b a hba]

theorem compact_moment_integrand {p g : ℝ → ℝ} {A B : ℝ} (hp : Continuous p)
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc A B, g x = 0) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => p z.1 * g (z.1-z.2)) (volume.prod (volume.restrict (Ioc a b))) := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hi : Integrable (fun z : ℝ × ℝ => g (z.1-z.2)) (volume.prod ν) := by
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const _
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, one_mul] using
      hconst.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖p x‖)
    (K := Icc (a+A) (b+B)) hp.norm.continuousOn
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => p z.1*g (z.1-z.2)) (volume.prod ν) :=
    (hp.measurable.comp measurable_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable
  refine (hi.norm.const_mul (max 0 M)).mono' hmeas ?_
  have hae : ∀ᵐ y ∂ν, y ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := ν)).ae hae]
    with z hz
  change z.2 ∈ Ioc a b at hz
  change ‖p z.1*g (z.1-z.2)‖ ≤ max 0 M * ‖g (z.1-z.2)‖
  by_cases h : z.1-z.2 ∈ Icc A B
  · have hmem : z.1 ∈ Icc (a+A) (b+B) := ⟨by linarith [hz.1,h.1], by linarith [hz.2,h.2]⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hmem)).trans (le_max_right _ _)) (norm_nonneg _)
  · simp [hs _ h]

theorem apply_moment_swap_compact {p g : ℝ → ℝ} {A B : ℝ} (hp : Continuous p)
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc A B, g x = 0) (t : IntegralPiece) :
    (∫ x, p x * t.apply (fun y => g (x-y))) =
      t.apply (fun y => ∫ x, p (x+y) * g x) :=
  apply_moment_swap p g t (compact_moment_integrand hp hg hs)

theorem integrable_moment_compact {p g : ℝ → ℝ} {A B : ℝ} (hp : Continuous p)
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc A B, g x = 0) (t : IntegralPiece) :
    Integrable (fun x => p x * t.apply (fun y => g (x-y))) volume := by
  cases t with
  | point c =>
    have hi : Integrable (fun x => g (x-c)) volume := by
      have hp : MeasurePreserving (fun x : ℝ => x-c) volume volume := by
        simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-c)
      exact hp.integrable_comp_of_integrable hg
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (f := fun x => ‖p x‖)
      (K := Icc (A+c) (B+c)) hp.norm.continuousOn
    refine (hi.norm.const_mul (max 0 M)).mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      change ‖p x*g (x-c)‖ ≤ max 0 M * ‖g (x-c)‖
      by_cases h : x-c ∈ Icc A B
      · have hmem : x ∈ Icc (A+c) (B+c) := ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ hmem)).trans (le_max_right _ _)) (norm_nonneg _)
      · simp [hs _ h]
  | interval a b =>
    have hi (a b : ℝ) (hab : a ≤ b) : Integrable (fun x => p x * ∫ y in a..b, g (x-y)) volume := by
      have h := (compact_moment_integrand hp hg hs a b).integral_prod_left
      simp_rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
      exact h
    change Integrable (fun x => p x * ∫ y in a..b, g (x-y)) volume
    rcases le_total a b with hab | hba
    · exact hi a b hab
    · simp_rw [intervalIntegral.integral_symm b a, mul_neg]
      exact (hi b a hba).neg

def massBound : IntegralPiece → ℝ
  | .point _ => 1
  | .interval a b => |b-a|

def Within (A B : ℝ) : IntegralPiece → Prop
  | .point x => x ∈ Icc A B
  | .interval a b => uIcc a b ⊆ Icc A B

theorem apply_congrOn {A B : ℝ} {p q : ℝ → ℝ} {t : IntegralPiece} (ht : t.Within A B)
    (h : EqOn p q (Icc A B)) : t.apply p = t.apply q := by
  cases t with
  | point x => exact h ht
  | interval a b => exact intervalIntegral.integral_congr fun x hx => h (ht hx)

theorem apply_add (t : IntegralPiece) {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hg : ∀ a b, IntervalIntegrable g volume a b) :
    t.apply (fun x => f x+g x) = t.apply f+t.apply g := by
  cases t with
  | point x => rfl
  | interval a b => exact intervalIntegral.integral_add (hf a b) (hg a b)

theorem apply_smul (t : IntegralPiece) (c : ℝ) (f : ℝ → ℝ) :
    t.apply (fun x => c*f x) = c*t.apply f := by
  cases t with
  | point x => rfl
  | interval a b => exact intervalIntegral.integral_const_mul _ _

theorem abs_apply_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) (t : IntegralPiece) :
    |t.apply f| ≤ t.massBound*C := by
  cases t with
  | point x => simpa only [apply, massBound, one_mul] using h x
  | interval a b =>
    simpa only [apply, massBound, ← Real.norm_eq_abs, mul_comm (‖b-a‖)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
        (f := f) (fun x _ => by simpa only [Real.norm_eq_abs] using h x))

end IntegralPiece

abbrev CompactFunctional := List (ℝ × IntegralPiece)

namespace CompactFunctional

def eval (L : CompactFunctional) (f : ℝ → ℝ) : ℝ := (L.map fun p => p.1 * p.2.apply f).sum

def weightBound (L : CompactFunctional) : ℝ := (L.map fun p => |p.1| * p.2.massBound).sum

theorem eval_zero (L : CompactFunctional) : eval L (fun _ => 0) = 0 := by
  have he (t : IntegralPiece) : t.apply (fun _ => 0) = 0 := by cases t <;> simp [IntegralPiece.apply]
  simp [eval, he]

theorem eval_congrOn {L : CompactFunctional} {A B : ℝ} {p q : ℝ → ℝ}
    (hL : ∀ z ∈ L, z.2.Within A B) (h : EqOn p q (Icc A B)) : eval L p = eval L q := by
  unfold eval
  congr 1
  exact List.map_congr_left (fun z hz => congrArg (z.1 * ·) (z.2.apply_congrOn (hL z hz) h))

theorem eval_add (L : CompactFunctional) {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hg : ∀ a b, IntervalIntegrable g volume a b) :
    eval L (fun x => f x+g x) = eval L f+eval L g := by
  induction L with
  | nil => simp [eval]
  | cons z L ih =>
    change z.1*z.2.apply (fun x => f x+g x)+eval L (fun x => f x+g x) =
      (z.1*z.2.apply f+eval L f)+(z.1*z.2.apply g+eval L g)
    rw [z.2.apply_add hf hg, ih]
    ring

theorem eval_smul (L : CompactFunctional) (c : ℝ) (f : ℝ → ℝ) :
    eval L (fun x => c*f x) = c*eval L f := by
  induction L with
  | nil => simp [eval]
  | cons z L ih =>
    change z.1*z.2.apply (fun x => c*f x)+eval L (fun x => c*f x) = c*(z.1*z.2.apply f+eval L f)
    rw [z.2.apply_smul, ih]
    ring

theorem abs_eval_le (L : CompactFunctional) {f : ℝ → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    |eval L f| ≤ weightBound L*C := by
  induction L with
  | nil => simp [eval, weightBound]
  | cons z L ih =>
    change |z.1*z.2.apply f+eval L f| ≤ (|z.1| * z.2.massBound+weightBound L)*C
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (z.2.abs_apply_le h) (abs_nonneg _)

def scale (z : ℝ) (L : CompactFunctional) : CompactFunctional := L.map (fun p => (z*p.1,p.2))

def push (s c : ℝ) (L : CompactFunctional) : CompactFunctional :=
  L.map (fun p => let q := p.2.affine s c; (p.1*q.1,q.2))

theorem eval_append (A B : CompactFunctional) (f : ℝ → ℝ) :
    eval (A ++ B) f = eval A f + eval B f := by simp [eval]

theorem eval_scale (z : ℝ) (A : CompactFunctional) (f : ℝ → ℝ) : eval (scale z A) f = z*eval A f := by
  induction A with
  | nil => simp [eval, scale]
  | cons a A ih =>
    change (z*a.1)*a.2.apply f + eval (scale z A) f = z*(a.1*a.2.apply f+eval A f)
    rw [ih]
    ring

theorem eval_push (s c : ℝ) (hs : s ≠ 0) (A : CompactFunctional) (f : ℝ → ℝ) :
    eval (push s c A) f = eval A (fun x => f (s*x+c)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (a.1*(a.2.affine s c).1)*(a.2.affine s c).2.apply f + eval (push s c A) f =
      a.1*a.2.apply (fun x => f (s*x+c)) + eval A (fun x => f (s*x+c))
    rw [ih, a.2.apply_affine s c hs]
    ring

def averageTranslations (origins : List ℝ) (A : CompactFunctional) : CompactFunctional :=
  scale (origins.length : ℝ)⁻¹ (origins.flatMap (fun c => push 1 c A))

theorem eval_averageTranslations (origins : List ℝ) (A : CompactFunctional) (f : ℝ → ℝ) :
    eval (averageTranslations origins A) f = (origins.length : ℝ)⁻¹ *
      (origins.map (fun c => eval A (fun x => f (x+c)))).sum := by
  rw [averageTranslations, eval_scale]
  congr 1
  induction origins with
  | nil => rfl
  | cons c origins ih =>
    rw [List.flatMap_cons, eval_append, eval_push _ _ one_ne_zero, ih, List.map_cons, List.sum_cons]
    simp only [one_mul]

theorem eval_moment_swap_compact {p g : ℝ → ℝ} {A B : ℝ} (hp : Continuous p)
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc A B, g x = 0) (L : CompactFunctional) :
    (∫ x, p x * eval L (fun y => g (x-y))) = eval L (fun y => ∫ x, p (x+y) * g x) := by
  have hI (L : CompactFunctional) : Integrable (fun x => p x * eval L (fun y => g (x-y))) volume := by
    induction L with
    | nil => simp [eval]
    | cons z L ih =>
      have h := ((IntegralPiece.integrable_moment_compact hp hg hs z.2).const_mul z.1).add ih
      apply h.congr
      exact Filter.Eventually.of_forall fun x => by
        change z.1*(p x*z.2.apply (fun y => g (x-y)))+p x*eval L (fun y => g (x-y)) =
          p x*eval (z::L) (fun y => g (x-y))
        simp only [eval, List.map_cons, List.sum_cons]
        ring
  induction L with
  | nil => simp [eval]
  | cons z L ih =>
    have he (x : ℝ) : p x * eval (z::L) (fun y => g (x-y)) =
        z.1 * (p x * z.2.apply (fun y => g (x-y))) + p x * eval L (fun y => g (x-y)) := by
      simp only [eval, List.map_cons, List.sum_cons]
      ring
    simp_rw [he]
    rw [integral_add ((IntegralPiece.integrable_moment_compact hp hg hs z.2).const_mul z.1) (hI L),
      integral_const_mul, IntegralPiece.apply_moment_swap_compact hp hg hs, ih]
    rfl

end CompactFunctional

end NilpotentActions
end

noncomputable section
open Filter Finset Matrix MeasureTheory
open scoped Topology
namespace NilpotentActions

private theorem small_linear_solution {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hb : Continuous b) (hdet : (A 0).det ≠ 0) (hb₀ : b 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ c : Fin n → ℝ, A s *ᵥ c = b s ∧ ∑ i, |c i| ≤ ε := by
  let c (s : ℝ) : Fin n → ℝ := (A s).det⁻¹ • ((A s).adjugate *ᵥ b s)
  have hdetc : Continuous (fun s => (A s).det) := hA.matrix_det
  have hc (i : Fin n) : ContinuousAt (fun s => c s i) 0 := by
    have hinv := hdetc.continuousAt.inv₀ hdet
    have hsum : Continuous (fun s => ((A s).adjugate *ᵥ b s) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => (hA.matrix_adjugate.matrix_elem i j).mul
        ((continuous_apply j).comp hb)
    exact hinv.mul hsum.continuousAt
  have hc0 : c 0 = 0 := by simp [c, hb₀]
  have hcSum : Tendsto (fun s => ∑ i, |c s i|) (𝓝 0) (𝓝 0) := by
    have hsum := tendsto_finsetSum univ (fun i _ => (hc i).abs.tendsto)
    simpa [hc0] using hsum
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), ∑ i, |c s i| < ε :=
    hcSum.eventually (eventually_lt_nhds hε)
  filter_upwards [hdetc.continuousAt.eventually_ne hdet, he] with s hs hsmall
  refine ⟨c s, ?_, hsmall.le⟩
  rw [show c s = (A s).det⁻¹ • ((A s).adjugate *ᵥ b s) from rfl, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, inv_mul_cancel₀ hs, one_smul]

def scaledMomentMatrix {n : ℕ} (moment : ℕ → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r i => ∑ k ∈ range (r.val+1), ((i.val : ℝ)+1)^(r.val-k) * s^k * moment k * (r.val.choose k : ℝ)

def scaledMomentTarget {n : ℕ} (moment : ℕ → ℝ) (s : ℝ) (r : Fin n) : ℝ :=
  if r.val = 0 then 0 else -(s^r.val * moment r.val)

theorem scaledMomentMatrix_zero {n : ℕ} {mom : ℕ → ℝ} (h₀ : mom 0 = 1) :
    scaledMomentMatrix (n := n) mom 0 = (vandermonde (fun i : Fin n => (i.val : ℝ)+1))ᵀ := by
  ext r i
  change (∑ k ∈ range (r.val+1), ((i.val : ℝ)+1)^(r.val-k) * (0 : ℝ)^k * mom k * (r.val.choose k : ℝ)) = _
  rw [sum_eq_single 0]
  · simp [h₀, Matrix.vandermonde]
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- The scaled finite moment equations have solutions of arbitrarily small coefficient sum. -/
theorem small_scaled_moment_solution {n : ℕ} {mom : ℕ → ℝ} (h₀ : mom 0 = 1)
    (target : ℕ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ c : Fin n → ℝ,
      scaledMomentMatrix mom s *ᵥ c = scaledMomentTarget target s ∧ ∑ i, |c i| ≤ η/2 := by
  apply small_linear_solution _ _ ?_ ?_ ?_ ?_ (by positivity)
  · refine continuous_matrix fun r i => ?_
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul (continuous_id.pow k)).mul continuous_const).mul continuous_const
  · apply continuous_pi
    intro r
    unfold scaledMomentTarget
    split
    · exact continuous_const
    · exact ((continuous_id.pow _).mul continuous_const).neg
  · rw [scaledMomentMatrix_zero h₀, det_transpose, det_vandermonde_ne_zero_iff]
    intro i j hij
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  · funext r
    by_cases h : r.val = 0 <;> simp [scaledMomentTarget, h, zero_pow]

def functionalMoment (g : ℝ → ℝ) (k : ℕ) : ℝ := ∫ w, w^k*g w

theorem scaledMomentMatrix_integral {n : ℕ} {g : ℝ → ℝ}
    (hg : ∀ k : ℕ, Integrable (fun w => w^k*g w) volume) (s : ℝ) (r i : Fin n) :
    scaledMomentMatrix (functionalMoment g) s r i = ∫ w, ((i.val : ℝ)+1+s*w)^r.val*g w := by
  have hpow (w : ℝ) : ((i.val : ℝ)+1+s*w)^r.val*g w =
      ∑ k ∈ range (r.val+1), (((i.val : ℝ)+1)^(r.val-k)*s^k*(r.val.choose k : ℝ))*(w^k*g w) := by
    rw [add_comm ((i.val : ℝ)+1), add_pow, Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  simp_rw [hpow]
  rw [integral_finsetSum _ (fun k _ => (hg k).const_mul _)]
  unfold scaledMomentMatrix functionalMoment
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul]
  ring

theorem smallMomentSolution {n : ℕ} {g f : ℝ → ℝ} (h₀ : ∫ w, g w = 1)
    (hg : ∀ k : ℕ, Integrable (fun w => w^k*g w) volume) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ A : ℝ in atTop, ∃ c : Fin n → ℝ, (∑ i, |c i|) ≤ η/2 ∧
      ∀ r : Fin n, (∑ i : Fin n, c i * ∫ w, ((i.val : ℝ)+1+A⁻¹*w)^r.val*g w) =
        if r.val = 0 then 0 else -(A⁻¹^r.val * ∫ w, w^r.val*f w) := by
  have hg₀ : functionalMoment g 0 = 1 := by simpa [functionalMoment] using h₀
  have h := tendsto_inv_atTop_zero.eventually (small_scaled_moment_solution (n := n) hg₀ (functionalMoment f) hη)
  filter_upwards [h] with A hA
  obtain ⟨c, hsolve, hsmall⟩ := hA
  refine ⟨c, hsmall, fun r => ?_⟩
  have he := congrFun hsolve r
  simp only [Matrix.mulVec, dotProduct, scaledMomentMatrix_integral hg, scaledMomentTarget,
    functionalMoment] at he
  simpa only [mul_comm] using he

end NilpotentActions
end

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Convolution
namespace NilpotentActions

def momentCorrected {n : ℕ} (f g : ℝ → ℝ) (A : ℝ) (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  f x + ∑ i : Fin n, c i * g (x-((i.val : ℝ)+1)*A)

private theorem integrable_translate {g : ℝ → ℝ} (hg : Integrable g volume) (s : ℝ) :
    Integrable (fun x => g (x-s)) volume := by
  have h : MeasurePreserving (fun x : ℝ => x-s) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-s)
  exact h.integrable_comp_of_integrable hg

theorem integrable_momentCorrected {n : ℕ} {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (A : ℝ) (c : Fin n → ℝ) : Integrable (momentCorrected f g A c) volume :=
  hf.add (integrable_finsetSum _ fun i _ => (integrable_translate hg _).const_mul _)

theorem continuous_momentCorrected {n : ℕ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (A : ℝ) (c : Fin n → ℝ) : Continuous (momentCorrected f g A c) :=
  hf.add (continuous_finsetSum _ fun i _ => continuous_const.mul (hg.comp (continuous_id.sub continuous_const)))

/-- A correction by translated copies costs at most the sum of its absolute coefficients times the mass. -/
theorem momentCorrected_error {n : ℕ} {f g b : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (hb : Integrable b volume)
    (hpos : ∀ x, 0 ≤ g x) (hmass : ∫ x, g x = 1) (A : ℝ) (c : Fin n → ℝ) :
    (∫ x, ‖momentCorrected f g A c x - b x‖) ≤ (∫ x, ‖f x-b x‖) + ∑ i, |c i| := by
  let C (i : Fin n) (x : ℝ) := c i*g (x-((i.val : ℝ)+1)*A)
  have hi (i : Fin n) : Integrable (C i) volume := (integrable_translate hg _).const_mul _
  have hnorm : Integrable (fun x => ‖f x-b x‖ + ∑ i, ‖C i x‖) volume :=
    (hf.sub hb).norm.add (integrable_finsetSum _ fun i _ => (hi i).norm)
  calc
    _ ≤ ∫ x, (‖f x-b x‖ + ∑ i, ‖C i x‖) := by
      apply integral_mono ((integrable_momentCorrected hf hg A c).sub hb).norm hnorm
      intro x
      change ‖f x + ∑ i, C i x - b x‖ ≤ _
      rw [show f x + ∑ i, C i x - b x = (f x-b x)+∑ i, C i x by ring]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = _ := by
      change (∫ x, ‖(f-b) x‖ + ∑ i, ‖C i x‖) = _
      rw [integral_add (hf.sub hb).norm (integrable_finsetSum _ fun i _ => (hi i).norm),
        integral_finsetSum _ (fun i _ => (hi i).norm)]
      congr 1
      apply sum_congr rfl
      intro i _
      have he (s : ℝ) : (∫ x, g (x-s)) = ∫ x, g x := by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure ℝ)) g (-s)
      simp only [C, norm_mul, Real.norm_eq_abs (c i), Real.norm_of_nonneg (hpos _),
        integral_const_mul, he, hmass, mul_one]

theorem momentCorrected_eq_zero_outside {n : ℕ} {f g : ℝ → ℝ} {A W : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x ∉ Set.Icc 0 (W+3), f x = 0) (hg : ∀ x ∉ Set.Icc 0 3, g x = 0)
    (c : Fin n → ℝ) (x : ℝ) (hx : x ∉ Icc (0 : ℝ) (max W ((n : ℝ)*A)+3)) :
    momentCorrected f g A c x = 0 := by
  unfold momentCorrected
  have hmax := le_max_left W ((n : ℝ)*A)
  rw [hf _ (fun h => hx ⟨h.1, by linarith [h.2]⟩), zero_add]
  apply sum_eq_zero
  intro i _
  have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have h₁ := mul_le_mul_of_nonneg_right hi hA
  have h₂ : 0 ≤ ((i.val : ℝ)+1)*A := by positivity
  have h₃ := le_max_right W ((n : ℝ)*A)
  have hnot : x-((i.val : ℝ)+1)*A ∉ Icc (0 : ℝ) 3 := by
    intro h
    exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [hg _ hnot, mul_zero]

theorem momentCorrected_moment {n : ℕ} {f g : ℝ → ℝ} {L R : ℝ} (hg : Integrable g volume)
    (hs : ∀ x ∉ Icc L R, g x = 0) (A : ℝ) (c : Fin n → ℝ) (k : ℕ)
    (hf : Integrable (fun x => x^k*f x) volume) :
    functionalMoment (momentCorrected f g A c) k = functionalMoment f k +
      ∑ i : Fin n, c i * ∫ w, (w+((i.val : ℝ)+1)*A)^k*g w := by
  have hi (i : Fin n) : Integrable (fun x => x^k*g (x-((i.val : ℝ)+1)*A)) volume :=
    IntegralPiece.integrable_moment_compact (continuous_id.pow k) hg hs (.point _)
  unfold functionalMoment momentCorrected
  simp_rw [mul_add, mul_sum, show ∀ (i : Fin n) (x : ℝ), x^k*(c i*g (x-((i.val : ℝ)+1)*A)) =
    c i*(x^k*g (x-((i.val : ℝ)+1)*A)) by intros; ring]
  rw [integral_add hf (integrable_finsetSum _ fun i _ => (hi i).const_mul _),
    integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul]
  have he := IntegralPiece.apply_moment_swap_compact (continuous_id.pow k) hg hs
    (.point (((i.val : ℝ)+1)*A))
  exact congrArg (fun z => c i*z) he

theorem momentCorrected_of_scaled_equations {n : ℕ} {f g : ℝ → ℝ} {L R A : ℝ} (hA : 0 < A)
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc L R, g x = 0)
    (hf : ∀ k : ℕ, Integrable (fun x => x^k*f x) volume) {c : Fin n → ℝ}
    (heq : ∀ r : Fin n, (∑ i : Fin n, c i * ∫ w, ((i.val : ℝ)+1+A⁻¹*w)^r.val*g w) =
      if r.val = 0 then 0 else -(A⁻¹^r.val * ∫ w, w^r.val*f w)) :
    ∀ r : Fin n, functionalMoment (momentCorrected f g A c) r.val =
      if r.val = 0 then functionalMoment f 0 else 0 := by
  intro r
  rw [momentCorrected_moment hg hs A c r.val (hf r.val)]
  have hrow (i : Fin n) : (∫ w, (w+((i.val : ℝ)+1)*A)^r.val*g w) =
      A^r.val * ∫ w, ((i.val : ℝ)+1+A⁻¹*w)^r.val*g w := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      change (w+((i.val : ℝ)+1)*A)^r.val*g w = A^r.val*(((i.val : ℝ)+1+A⁻¹*w)^r.val*g w)
      rw [show w+((i.val : ℝ)+1)*A = A*((i.val : ℝ)+1+A⁻¹*w) by field_simp; ring, mul_pow]
      ring
  have hsum : (∑ i : Fin n, c i * ∫ w, (w+((i.val : ℝ)+1)*A)^r.val*g w) =
      A^r.val * (∑ i : Fin n, c i * ∫ w, ((i.val : ℝ)+1+A⁻¹*w)^r.val*g w) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hrow]; ring
  rw [hsum, heq r]
  by_cases h : r.val = 0
  · simp [h]
  · have hpow : A^r.val * A⁻¹^r.val = 1 := by rw [← mul_pow, mul_inv_cancel₀ hA.ne', one_pow]
    simp only [h, ite_false, mul_neg, ← mul_assoc, hpow, one_mul, functionalMoment, add_neg_cancel]

private theorem integrable_pow_mul_of_support {g : ℝ → ℝ} {B : ℝ} (hg : Integrable g volume)
    (hs : ∀ x ∉ Icc (0 : ℝ) B, g x = 0) (k : ℕ) : Integrable (fun x => x^k*g x) volume := by
  have h := IntegralPiece.integrable_moment_compact (continuous_id.pow k) hg hs (.point 0)
  simpa only [IntegralPiece.apply, sub_zero, Pi.pow_apply, id_eq] using h

theorem continuous_probabilityBoxSpline (d : ℕ) : Continuous (probabilityBoxSpline d) := by
  have h : Continuous (boxSpline d) := continuous_boxChain_cons (by norm_num) _ _
  exact continuous_const.mul h

def momentFunctional {n : ℕ} (W A : ℝ) (c : Fin n → ℝ) : CompactFunctional :=
  (W⁻¹, .interval 0 W) :: (List.finRange n).map (fun i => (c i, .point (((i.val : ℝ)+1)*A)))

theorem eval_momentFunctional {n : ℕ} {W : ℝ} (hW : 0 ≤ W) (A : ℝ) (c : Fin n → ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    (momentFunctional W A c).eval (fun y => g (x-y)) = momentCorrected (g ⋆ normalizedBox W) g A c x := by
  have hbase : (g ⋆ normalizedBox W) x = W⁻¹ * ∫ y in 0..W, g (x-y) := by
    rw [convolution_lsmul_swap, intervalIntegral.integral_of_le hW]
    simp only [smul_eq_mul, normalizedBox, box]
    have he (y : ℝ) : g (x-y)*(W⁻¹*(Ico 0 W).indicator (fun _ => (1 : ℝ)) y) =
        W⁻¹ * (Ico 0 W).indicator (fun y => g (x-y)) y := by
      by_cases hy : y ∈ Ico 0 W <;> simp [hy, mul_comm]
    simp_rw [he, integral_const_mul, integral_indicator measurableSet_Ico,
      Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc]
  rw [momentCorrected, hbase]
  simp [momentFunctional, CompactFunctional.eval, IntegralPiece.apply, List.map_map,
    Function.comp_def, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]

/-- A single signed kernel has unit mass, vanishing low moments, and small distance to a normalized interval. -/
theorem exists_moment_kernel (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (W : ℕ) (B : ℝ) (f : ℝ → ℝ) (L : CompactFunctional), 0 < W ∧
      (∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y))) ∧ Integrable f volume ∧ Continuous f ∧
      (∀ x ∉ Icc 0 B, f x = 0) ∧ (∫ x, f x) = 1 ∧ (∫ x, ‖f x-normalizedBox W x‖) ≤ η ∧
      ∀ k : ℕ, 0 < k → k < d+2 → functionalMoment f k = 0 := by
  obtain ⟨W,hW,_,h⟩ := exists_initial_smoothing d hη
  let g := probabilityBoxSpline d
  let F := g ⋆ normalizedBox W
  obtain ⟨hFmass, hFerror, hFsupp⟩ : (∫ x, F x) = 1 ∧
      (∫ x, ‖F x-normalizedBox W x‖) ≤ η/2 ∧ ∀ x ∉ Icc (0 : ℝ) ((W : ℝ)+3), F x = 0 := h
  have hg : Integrable g volume := (integrable_boxSpline d).const_mul _
  have hs (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 3) : g x = 0 := by
    dsimp [g, probabilityBoxSpline]
    rw [boxSpline_eq_zero_outside d x hx, mul_zero]
  have hgpos (x : ℝ) : 0 ≤ g x := mul_nonneg (inv_nonneg.mpr (boxSpline_mass_pos d).le) (boxSpline_nonneg d x)
  have hgmass : ∫ x, g x = 1 := probabilityBoxSpline_mass d
  have hi : Integrable F volume := hg.integrable_convolution _ (integrable_normalizedBox _)
  have hgc : Continuous g := continuous_probabilityBoxSpline d
  have hFcont : Continuous F := by
    have hgcs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx => by_contra fun hn => hx (hs x hn))
    exact hgcs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hgc (integrable_normalizedBox W).locallyIntegrable
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (smallMomentSolution (n := d+2) (f := F) hgmass (integrable_pow_mul_of_support hg hs) hη)
  let A := max 1 a
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c,hc,hE⟩ := ha A (le_max_right _ _)
  let f := momentCorrected F g A c
  have hm := momentCorrected_of_scaled_equations hA hg hs (integrable_pow_mul_of_support hi hFsupp) hE
  refine ⟨W, max (W : ℝ) ((d+2 : ℕ)*A)+3, f, momentFunctional W A c, hW,
    fun x => (eval_momentFunctional (by positivity) A c g x).symm, integrable_momentCorrected hi hg A c,
    continuous_momentCorrected hFcont hgc A c, momentCorrected_eq_zero_outside hA.le hFsupp hs c, ?_, ?_, ?_⟩
  · have hh := hm (0 : Fin (d+2))
    simpa [f, functionalMoment, hFmass] using hh
  · have he := momentCorrected_error hi hg (integrable_normalizedBox W) hgpos hgmass A c
    change (∫ x, ‖f x-normalizedBox W x‖) ≤ _ at he
    linarith
  · intro k hk hkd
    have hh := hm ⟨k,hkd⟩
    simpa only [f, hk.ne', if_false] using hh

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset Set
open scoped Convolution Interval
namespace NilpotentActions

private theorem box_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    box (a+b) x = box a x + box b (x-a) := by
  rw [← truncatedPower_zero_difference (add_nonneg ha hb), ← truncatedPower_zero_difference ha,
    ← truncatedPower_zero_difference hb, show x-(a+b) = x-a-b by ring]
  ring

theorem box_subdivision {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (x : ℝ) :
    box ((m : ℝ)*a) x = ∑ i ∈ range m, box a (x-(i : ℝ)*a) := by
  induction m with
  | zero => simp [box]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, box_add (by positivity) ha, ih, sum_range_succ]

theorem dilationDensity_box_subdivision {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    dilationDensity m (box a) x = (m : ℝ)⁻¹ * ∑ i ∈ range m, box a (x-(i : ℝ)*a) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have he : box a (x/(m : ℝ)) = box ((m : ℝ)*a) x := by
    have h : x/(m : ℝ) ∈ Ico (0 : ℝ) a ↔ x ∈ Ico (0 : ℝ) ((m : ℝ)*a) := by
      simp only [Set.mem_Ico, le_div_iff₀ hmr, div_lt_iff₀ hmr, zero_mul, mul_comm a]
    by_cases hx : x/(m : ℝ) ∈ Ico (0 : ℝ) a
    · rw [box, box, indicator_of_mem hx, indicator_of_mem (h.mp hx)]
    · rw [box, box, indicator_of_notMem hx, indicator_of_notMem (mt h.mpr hx)]
  rw [dilationDensity, he, box_subdivision ha]

theorem dilationDensity_convolution {r : ℝ} (hr : 0 < r) (f g : ℝ → ℝ) :
    dilationDensity r (f ⋆ g) = dilationDensity r f ⋆ dilationDensity r g := by
  funext x
  let H (u : ℝ) := f u*g (x/r-u)
  have h (t : ℝ) : r⁻¹*f (t/r)*(r⁻¹*g ((x-t)/r)) = (r⁻¹*r⁻¹)*H (t/r) := by
    dsimp [H]
    rw [sub_div]
    ring
  change r⁻¹ * (∫ t, H t) = ∫ t, r⁻¹*f (t/r)*(r⁻¹*g ((x-t)/r))
  simp_rw [h, integral_const_mul]
  have hscale : (∫ t, H (t/r)) = r * ∫ t, H t := by
    rw [Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul]
  rw [hscale]
  have hcoef : (r⁻¹*r⁻¹)*r = r⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rw [← mul_assoc, hcoef]

theorem integral_dilationDensity_moment {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) (k : ℕ) :
    functionalMoment (dilationDensity r f) k = r^k * functionalMoment f k := by
  unfold functionalMoment dilationDensity
  let H (u : ℝ) := u^k * f u
  have h (x : ℝ) : x^k*(r⁻¹*f (x/r)) = (r⁻¹*r^k)*H (x/r) := by
    dsimp [H]
    rw [show x^k = r^k*(x/r)^k by rw [← mul_pow]; congr 1; field_simp]
    ring
  simp_rw [h, integral_const_mul]
  rw [Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul]
  change (r⁻¹*r^k)*(r*∫ x, H x) = r^k * ∫ x, H x
  field_simp

private theorem box_shift_convolution (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (∫ t, box a (t-b)*f (x-t)) = (box a ⋆ f) (x-b) := by
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t => box a (t-b)*f (x-t)) b
  change _ = ∫ t, box a t*f (x-b-t)
  rw [← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change box a (t+b-b)*f (x-(t+b)) = box a t*f (x-b-t)
    rw [add_sub_cancel_right, show x-(t+b) = x-b-t by ring]

private theorem box_abs_le_one (a x : ℝ) : ‖box a x‖ ≤ 1 := by
  by_cases h : x ∈ Ico 0 a <;> simp [box, h]

private theorem integrable_box_shift_mul {f : ℝ → ℝ} (hf : Integrable f volume) (a b x : ℝ) :
    Integrable (fun t => box a (t-b)*f (x-t)) volume := by
  have hb := ((integrable_box a).aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving)
  have hp := hf.comp_sub_left x
  apply hp.norm.mono' (hb.mul hp.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    change ‖box a (t-b)*f (x-t)‖ ≤ ‖f (x-t)‖
    calc
      _ = ‖box a (t-b)‖*‖f (x-t)‖ := norm_mul _ _
      _ ≤ 1*‖f (x-t)‖ := mul_le_mul_of_nonneg_right (box_abs_le_one a (t-b)) (norm_nonneg (f (x-t)))
      _ = _ := one_mul _

theorem dilationDensity_box_convolution {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ) :
    dilationDensity m (box a ⋆ f) x =
      (m : ℝ)⁻¹ * ∑ i ∈ range m, (box a ⋆ dilationDensity m f) (x-(i : ℝ)*a) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hif : Integrable (dilationDensity m f) volume :=
    (hf.comp_div (ne_of_gt hm')).const_mul _
  rw [dilationDensity_convolution hm']
  change (∫ t, dilationDensity m (box a) t * dilationDensity m f (x-t)) = _
  simp_rw [dilationDensity_box_subdivision ha hm, mul_assoc, sum_mul, integral_const_mul]
  rw [integral_finsetSum _ fun _ _ => integrable_box_shift_mul hif _ _ _]
  simp_rw [box_shift_convolution]

/-- Sums of offsets obtained by subdividing each box, with multiplicity. -/
def refinementShifts (m : ℕ) : List ℝ → List ℝ
  | [] => [0]
  | a :: rest => (List.finRange m).flatMap fun i => (refinementShifts m rest).map fun c => (i.val : ℝ)*a+c

private theorem flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h, ih, Nat.add_mul, Nat.add_comm]

theorem length_refinementShifts (m : ℕ) (l : List ℝ) : (refinementShifts m l).length = m^l.length := by
  induction l with
  | nil => simp [refinementShifts]
  | cons a l ih =>
    rw [refinementShifts, flatMap_length_const _ _ ((refinementShifts m l).length) (fun i => List.length_map _), ih]
    simp [pow_succ, Nat.mul_comm]

private theorem flatMap_sum_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem box_convolution_list_translate {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (hf : Integrable f volume) (l : List ℝ) (c x : ℝ) :
    (box a ⋆ (fun y => c*(l.map fun b => f (y-b)).sum)) x =
      c*(l.map fun b => (box a ⋆ f) (x-b)).sum := by
  rw [box_convolution ha, intervalIntegral.integral_const_mul]
  congr 1
  have hi (b : ℝ) : Integrable (fun y => f (y-b)) volume := hf.comp_sub_right b
  have hI (l : List ℝ) : Integrable (fun y => (l.map fun b => f (y-b)).sum) volume := by
    induction l with
    | nil => simp
    | cons b l ih => exact (hi b).add ih
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add (hi b).intervalIntegrable (hI l).intervalIntegrable, ih,
      box_convolution ha, intervalIntegral.integral_comp_sub_right]
    rw [show x-a-b = x-b-a by ring]

theorem dilationDensity_boxChain {m : ℕ} (hm : 0 < m) {base : ℝ} (hb : 0 ≤ base)
    (rest : List ℝ) (hr : ∀ a ∈ rest, 0 ≤ a) (x : ℝ) :
    dilationDensity m (boxChain base rest) x =
      ((refinementShifts m (rest ++ [base])).length : ℝ)⁻¹ *
        ((refinementShifts m (rest ++ [base])).map (fun b => boxChain base rest (x-b))).sum := by
  induction rest generalizing x with
  | nil =>
    rw [boxChain, dilationDensity_box_subdivision hb hm, length_refinementShifts]
    simp only [List.nil_append, List.length_cons, List.length_nil, zero_add, pow_one, refinementShifts]
    congr 1
    rw [flatMap_sum_map, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
    symm
    simpa [Function.comp_def] using (Fin.sum_univ_eq_sum_range (fun i => box base (x-(i : ℝ)*base)) m)
  | cons a rest ih =>
    have ha := hr a (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, 0 ≤ b := fun b h => hr b (List.mem_cons_of_mem _ h)
    let s := refinementShifts m (rest ++ [base])
    have hd : dilationDensity m (boxChain base rest) =
        fun y => (s.length : ℝ)⁻¹ * (s.map fun b => boxChain base rest (y-b)).sum := by
      funext y
      exact ih hrest y
    change dilationDensity m (box a ⋆ boxChain base rest) x = _
    rw [dilationDensity_box_convolution ha hm (integrable_boxChain _ _), hd]
    simp_rw [box_convolution_list_translate ha (integrable_boxChain _ _), ← mul_sum]
    have hc : ((refinementShifts m ((a::rest) ++ [base])).length : ℝ)⁻¹ = (m : ℝ)⁻¹*(s.length : ℝ)⁻¹ := by
      change ((refinementShifts m (a :: (rest ++ [base]))).length : ℝ)⁻¹ = _
      rw [refinementShifts, flatMap_length_const _ _ s.length (fun i => List.length_map _),
        List.length_finRange, Nat.cast_mul, mul_inv]
    rw [hc, ← mul_assoc]
    congr 1
    simp only [List.cons_append, refinementShifts, flatMap_sum_map, List.map_map, Function.comp_def, boxChain]
    rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_congr
    intro i
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    rw [show x-(i.val : ℝ)*a-b = x-((i.val : ℝ)*a+b) by ring]
    rfl

def splineRefinementShifts (d m : ℕ) : List ℝ :=
  refinementShifts m (splineWidths d ++ [dyadicWidth d])

theorem dilationDensity_probabilityBoxSpline (d : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    dilationDensity m (probabilityBoxSpline d) x = ((splineRefinementShifts d m).length : ℝ)⁻¹ *
      ((splineRefinementShifts d m).map fun b => probabilityBoxSpline d (x-b)).sum := by
  let q := (∫ t, boxSpline d t)⁻¹
  let s := splineRefinementShifts d m
  have h := dilationDensity_boxChain hm (dyadicWidth_positive d).le (splineWidths d)
    (fun a ha => (splineWidths_positive d a ha).le) x
  change dilationDensity m (boxSpline d) x = (s.length : ℝ)⁻¹ * (s.map fun b => boxSpline d (x-b)).sum at h
  change (m : ℝ)⁻¹*(q*boxSpline d (x/(m : ℝ))) = (s.length : ℝ)⁻¹*(s.map fun b => q*boxSpline d (x-b)).sum
  have hq : (s.map fun b => q*boxSpline d (x-b)).sum = q*(s.map fun b => boxSpline d (x-b)).sum := by
    induction s with
    | nil => simp
    | cons b s ih => simp [ih, mul_add]
  rw [hq]
  calc
    _ = q*dilationDensity m (boxSpline d) x := by unfold dilationDensity; ring
    _ = _ := by rw [h]; ring

def refinedFunctional (d m : ℕ) (L : CompactFunctional) : CompactFunctional :=
  CompactFunctional.averageTranslations (splineRefinementShifts d m) (L.push m 0)

set_option maxHeartbeats 800000 in
/-- At integer scale the subdivided boxes contribute translations of the dilated functional. -/
theorem eval_refinedFunctional (d : ℕ) {m : ℕ} (hm : 0 < m) (L : CompactFunctional) (x : ℝ) :
    (refinedFunctional d m L).eval (fun y => probabilityBoxSpline d (x-y)) =
      dilationDensity m (fun t => L.eval (fun y => probabilityBoxSpline d (t-y))) x := by
  let g := probabilityBoxSpline d
  let s := splineRefinementShifts d m
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [refinedFunctional, CompactFunctional.eval_averageTranslations]
  simp_rw [CompactFunctional.eval_push _ _ hm', add_zero]
  change (s.length : ℝ)⁻¹*(s.map fun b => L.eval (fun y => g (x-(m*y+b)))).sum =
    (m : ℝ)⁻¹ * L.eval (fun y => g (x/(m : ℝ)-y))
  have hs (s : List ℝ) : (s.map fun b => L.eval (fun y => g (x-(m*y+b)))).sum =
      L.eval (fun y => (s.map fun b => g (x-(m*y+b))).sum) := by
    have hc (b : ℝ) : Continuous (fun y : ℝ => g (x-(m*y+b))) := (continuous_probabilityBoxSpline d).comp
      (continuous_const.sub ((continuous_const.mul continuous_id).add continuous_const))
    have hsum (s : List ℝ) : Continuous (fun y : ℝ => (s.map fun b => g (x-(m*y+b))).sum) := by
      induction s with
      | nil => exact continuous_const
      | cons b s ih => exact (hc b).add ih
    induction s with
    | nil => simpa only [List.map_nil, List.sum_nil] using (L.eval_zero).symm
    | cons b s ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, L.eval_add (fun a b' => (hc b).intervalIntegrable _ _) (fun a b' => (hsum s).intervalIntegrable _ _)]
  rw [hs, ← L.eval_smul, ← L.eval_smul]
  congr 1
  funext y
  have h := dilationDensity_probabilityBoxSpline d hm (x-m*y)
  rw [show x/(m : ℝ)-y = (x-m*y)/(m : ℝ) by field_simp]
  rw [show (s.map fun b => g (x-(m*y+b))).sum = (s.map fun b => g (x-m*y-b)).sum by
    apply congrArg List.sum
    exact List.map_congr_left fun b _ => congrArg g (by ring)]
  exact h.symm

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Set
namespace NilpotentActions

private theorem eval_sum_continuous {ι : Type*} (L : CompactFunctional) (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    L.eval (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CompactFunctional.eval_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [L.eval_add (fun a b => (hf i).intervalIntegrable _ _)
      (fun a b => (continuous_finsetSum _ fun j _ => hf j).intervalIntegrable _ _), ih]

/-- Vanishing moments annihilate all translated powers of the same degree. -/
theorem eval_shifted_pow_eq_zero (L : CompactFunctional) {n : ℕ}
    (h : ∀ k ≤ n, L.eval (fun x => x^k) = 0) (z : ℝ) : L.eval (fun x => (z-x)^n) = 0 := by
  have he (x : ℝ) : (z-x)^n = ∑ k ∈ range (n+1), ((-1 : ℝ)^k*z^(n-k)*(n.choose k : ℝ))*x^k := by
    rw [sub_eq_neg_add, add_pow]
    apply sum_congr rfl
    intro k _
    rw [show -x = (-1 : ℝ)*x by ring, mul_pow]
    ring
  simp_rw [he]
  let p (k : ℕ) (x : ℝ) := ((-1 : ℝ)^k*z^(n-k)*(n.choose k : ℝ))*x^k
  change L.eval (fun x => ∑ k ∈ range (n+1), p k x) = 0
  rw [eval_sum_continuous L _ p (fun _ => continuous_const.mul (continuous_id.pow _))]
  apply sum_eq_zero
  intro k hk
  dsimp only [p]
  rw [L.eval_smul, h k (Nat.le_of_lt_succ (mem_range.mp hk)), mul_zero]

def compactPrimitive (L : CompactFunctional) (n : ℕ) (w : ℝ) : ℝ :=
  L.eval (fun x => truncatedPower n (w-x))

theorem compactPrimitive_continuous (L : CompactFunctional) (n : ℕ) : Continuous (compactPrimitive L (n+1)) := by
  unfold compactPrimitive CompactFunctional.eval
  induction L with
  | nil => exact continuous_const
  | cons z L ih =>
    change Continuous (fun w => z.1*z.2.apply (fun x => truncatedPower (n+1) (w-x)) +
      (L.map fun p => p.1*p.2.apply (fun x => truncatedPower (n+1) (w-x))).sum)
    apply (continuous_const.mul ?_).add ih
    cases z.2 with
    | point p => exact (continuous_truncatedPower_succ n).comp (continuous_id.sub continuous_const)
    | interval a b =>
      let H (v : ℝ) := ∫ x in 0..v, truncatedPower (n+1) x
      have hH : Continuous H := intervalIntegral.continuous_primitive
        (intervalIntegrable_truncatedPower (n+1)) 0
      have he : (fun w => IntegralPiece.apply (fun x => truncatedPower (n+1) (w-x)) (.interval a b)) =
          fun w => H (w-a)-H (w-b) := by
        funext w
        rw [IntegralPiece.apply, intervalIntegral.integral_comp_sub_left]
        change _ = (∫ t in 0..w-a, truncatedPower (n+1) t) - ∫ t in 0..w-b, truncatedPower (n+1) t
        rw [intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_truncatedPower _ _ _) (intervalIntegrable_truncatedPower _ _ _)]
      rw [he]
      exact (hH.comp (continuous_id.sub continuous_const)).sub (hH.comp (continuous_id.sub continuous_const))

theorem compactPrimitive_eq_zero_outside (L : CompactFunctional) {A B : ℝ} {n : ℕ}
    (hL : ∀ p ∈ L, p.2.Within A B) (h : ∀ k ≤ n, L.eval (fun x => x^k) = 0)
    (z : ℝ) (hz : z ∉ Icc A B) : compactPrimitive L n z = 0 := by
  unfold compactPrimitive
  by_cases hz₁ : z < A
  · rw [CompactFunctional.eval_congrOn hL (q := fun _ => 0), CompactFunctional.eval_zero]
    intro x hx
    unfold truncatedPower
    exact ite_eq_right (by linarith [hx.1])
  · have hz₂ : B < z := lt_of_not_ge (fun h => hz ⟨le_of_not_gt hz₁, h⟩)
    rw [CompactFunctional.eval_congrOn hL (q := fun x => (n.factorial : ℝ)⁻¹*(z-x)^n),
      L.eval_smul, eval_shifted_pow_eq_zero L h z, mul_zero]
    intro x hx
    change (if 0 ≤ z-x then (z-x)^n / n.factorial else 0) = _
    rw [ite_eq_left (by linarith [hx.2] : 0 ≤ z-x), div_eq_inv_mul]

theorem moments_of_functional_convolution (L : CompactFunctional) {g : ℝ → ℝ} {A B : ℝ}
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc A B, g x = 0) (r : ℕ) :
    (∫ x, x^r * L.eval (fun y => g (x-y))) =
      ∑ k ∈ range (r+1), ((r.choose k : ℝ) * ∫ x, x^(r-k)*g x) * L.eval (fun y => y^k) := by
  have hi (j : ℕ) : Integrable (fun x => x^j*g x) volume := by
    have h := IntegralPiece.integrable_moment_compact (continuous_id.pow j) hg hs (.point 0)
    simpa only [IntegralPiece.apply, sub_zero, Pi.pow_apply, id_eq] using h
  have he (y : ℝ) : (∫ x, (x+y)^r*g x) =
      ∑ k ∈ range (r+1), ((r.choose k : ℝ) * ∫ x, x^(r-k)*g x)*y^k := by
    have he' (x : ℝ) : (x+y)^r*g x = ∑ k ∈ range (r+1),
        ((r.choose k : ℝ)*y^k)*(x^(r-k)*g x) := by
      rw [add_comm x y, add_pow, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    simp_rw [he']
    rw [integral_finsetSum _ fun k _ => (hi (r-k)).const_mul _]
    exact sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
  have hswap := L.eval_moment_swap_compact (continuous_id.pow r) hg hs
  simp only [Pi.pow_apply, id_eq] at hswap
  rw [hswap]
  simp_rw [he]
  let p (k : ℕ) (y : ℝ) := ((r.choose k : ℝ)*∫ x, x^(r-k)*g x)*y^k
  change L.eval (fun y => ∑ k ∈ range (r+1), p k y) = _
  rw [eval_sum_continuous L _ p (fun _ => continuous_const.mul (continuous_id.pow _))]
  exact sum_congr rfl fun k _ => L.eval_smul _ _

/-- Convolution with a unit-mass kernel preserves the first order of moment cancellation. -/
theorem functional_moments_zero_of_convolution (L : CompactFunctional) {g : ℝ → ℝ} {A B : ℝ}
    (hg : Integrable g volume) (hs : ∀ x ∉ Icc A B, g x = 0) (hm : ∫ x, g x = 1) {n : ℕ}
    (hz : ∀ r < n, (∫ x, x^r*L.eval (fun y => g (x-y))) = 0) :
    ∀ r < n, L.eval (fun y => y^r) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    have h := hz r hr
    rw [moments_of_functional_convolution L hg hs, sum_range_succ] at h
    have hz' : (∑ k ∈ range r, ((r.choose k : ℝ)*∫ x, x^(r-k)*g x)*L.eval (fun y => y^k)) = 0 := by
      exact sum_eq_zero fun k hk => by rw [ih k (mem_range.mp hk) ((mem_range.mp hk).trans hr), mul_zero]
    simpa [hz', hm] using h

theorem CompactFunctional.exists_support_interval (L : CompactFunctional) :
    ∃ A B : ℝ, A ≤ B ∧ ∀ p ∈ L, p.2.Within A B := by
  induction L with
  | nil => exact ⟨0,0,le_rfl,by simp⟩
  | cons p L ih =>
    obtain ⟨A,B,hAB,hL⟩ := ih
    obtain ⟨a,b,hab,hp⟩ : ∃ a b : ℝ, a ≤ b ∧ p.2.Within a b := by
      cases he : p.2 with
      | point x => exact ⟨x,x,le_rfl,by simp [he, IntegralPiece.Within]⟩
      | interval a b => exact ⟨min a b,max a b,min_le_max,by simp [IntegralPiece.Within, Set.uIcc]⟩
    have hmono {u v : ℝ} {z : IntegralPiece} (huz : min a A ≤ u) (hvz : v ≤ max b B)
        (hz : z.Within u v) : z.Within (min a A) (max b B) := by
      have hsub := Icc_subset_Icc huz hvz
      cases z with
      | point x => exact hsub hz
      | interval c d => exact hz.trans hsub
    refine ⟨min a A, max b B, (min_le_left _ _).trans (hab.trans (le_max_left _ _)), ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hmono (min_le_left _ _) (le_max_left _ _) hp
    · exact hmono (min_le_right _ _) (le_max_right _ _) (hL z hz)

def splineDifferenceFunctional (d m : ℕ) (L : CompactFunctional) : CompactFunctional :=
  refinedFunctional d (m+1) L ++ (refinedFunctional d m L).scale (-1)

theorem eval_splineDifferenceFunctional (d : ℕ) {m : ℕ} (hm : 0 < m) (L : CompactFunctional)
    {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y))) (x : ℝ) :
    (splineDifferenceFunctional d m L).eval (fun y => probabilityBoxSpline d (x-y)) =
      dilationDensity (m+1 : ℕ) f x - dilationDensity m f x := by
  rw [splineDifferenceFunctional, CompactFunctional.eval_append, CompactFunctional.eval_scale,
    eval_refinedFunctional d (Nat.succ_pos m), eval_refinedFunctional d hm, ← funext hf]
  ring

theorem splineDifferenceFunctional_moments (d : ℕ) {m : ℕ} (hm : 0 < m) (L : CompactFunctional)
    {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y)))
    (hi : Integrable f volume) {B : ℝ} (hs : ∀ x ∉ Icc (0 : ℝ) B, f x = 0)
    (hmom : ∀ k : ℕ, 0 < k → k < d+2 → functionalMoment f k = 0) :
    ∀ k < d+2, (splineDifferenceFunctional d m L).eval (fun y => y^k) = 0 := by
  let g := probabilityBoxSpline d
  have hgi : Integrable g volume := (integrable_boxSpline d).const_mul _
  have hgs (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 3) : g x = 0 := by
    dsimp [g, probabilityBoxSpline]
    rw [boxSpline_eq_zero_outside d x hx, mul_zero]
  apply functional_moments_zero_of_convolution _ hgi hgs (probabilityBoxSpline_mass d)
  intro k hk
  change (∫ x, x^k*(splineDifferenceFunctional d m L).eval
    (fun y => probabilityBoxSpline d (x-y))) = 0
  simp_rw [eval_splineDifferenceFunctional d hm L hf, mul_sub]
  have hI {r : ℝ} (hr : 0 < r) : Integrable (fun x => x^k*dilationDensity r f x) volume := by
    have hi' := IntegralPiece.integrable_moment_compact (continuous_id.pow k) hi hs (.point 0)
    have H : Integrable (fun x => x^k*f x) volume := by
      simpa only [IntegralPiece.apply, sub_zero, Pi.pow_apply, id_eq] using hi'
    refine ((H.comp_div hr.ne').const_mul (r⁻¹*r^k)).congr ?_
    exact Filter.Eventually.of_forall fun x => by
      change (r⁻¹*r^k)*((x/r)^k*f (x/r)) = x^k*(r⁻¹*f (x/r))
      rw [show x^k = r^k*(x/r)^k by rw [← mul_pow]; congr 1; field_simp]
      ring
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr' : 0 < ((m+1 : ℕ) : ℝ) := by positivity
  rw [integral_sub (hI hr') (hI hr)]
  change functionalMoment (dilationDensity _ f) k - functionalMoment (dilationDensity _ f) k = 0
  rw [integral_dilationDensity_moment hr', integral_dilationDensity_moment hr]
  rcases Nat.eq_zero_or_pos k with rfl | hkp
  · simp
  · simp [hmom _ hkp hk]

theorem splineDifference_primitive_continuous_compact (d : ℕ) {m : ℕ} (hm : 0 < m)
    (L : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y)))
    (hi : Integrable f volume) {B : ℝ} (hs : ∀ x ∉ Icc (0 : ℝ) B, f x = 0)
    (hmom : ∀ k : ℕ, 0 < k → k < d+2 → functionalMoment f k = 0) :
    Continuous (compactPrimitive (splineDifferenceFunctional d m L) (d+1)) ∧
    HasCompactSupport (compactPrimitive (splineDifferenceFunctional d m L) (d+1)) := by
  obtain ⟨a,b,_,hA⟩ := (splineDifferenceFunctional d m L).exists_support_interval
  refine ⟨compactPrimitive_continuous _ d,
    HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc ?_⟩
  intro z hz
  by_contra h
  exact hz (compactPrimitive_eq_zero_outside _ hA
    (fun k hk => splineDifferenceFunctional_moments d hm L hf hi hs hmom k (Nat.lt_succ_of_le hk)) z h)

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory Set
open scoped Convolution Interval
namespace NilpotentActions

private theorem continuous_boundedOn_Icc {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Icc a b, ‖g t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image (f := fun t => ‖g t‖) hg.norm.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun t ht => (hC (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩

private theorem compact_convolution_integrable {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (hg : Continuous g) (x : ℝ) :
    Integrable (fun t => f t*g (x-t)) volume := by
  obtain ⟨C,hC,hb⟩ := continuous_boundedOn_Icc hg (x-B) (x-A)
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul
    ((hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun t => by
    change ‖f t*g (x-t)‖ ≤ C*‖f t‖
    by_cases ht : t ∈ Icc A B
    · rw [norm_mul, mul_comm (‖f t‖)]
      exact mul_le_mul_of_nonneg_right (hb _ ⟨by linarith [ht.2],by linarith [ht.1]⟩) (norm_nonneg _)
    · simp [hs _ ht]

private theorem compact_convolution_integrable_prod {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (hg : Continuous g) (x a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => f z.1*g (x-z.1-z.2)) (volume.prod (volume.restrict (Ioc a b))) := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  obtain ⟨C,hC,hb⟩ := continuous_boundedOn_Icc hg (x-B-b) (x-A-a)
  have hi := hf.comp_fst ν
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => g (x-z.1-z.2)) (volume.prod ν) := by
    exact (hg.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).aestronglyMeasurable
  refine (hi.norm.const_mul C).mono' (hi.aestronglyMeasurable.mul hmeas) ?_
  have hae : ∀ᵐ y ∂ν, y ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := ν)).ae hae] with z hz
  change z.2 ∈ Ioc a b at hz
  change ‖f z.1*g (x-z.1-z.2)‖ ≤ C*‖f z.1‖
  by_cases ht : z.1 ∈ Icc A B
  · rw [norm_mul, mul_comm (‖f z.1‖)]
    exact mul_le_mul_of_nonneg_right (hb _ ⟨by linarith [ht.2,hz.2], by linarith [ht.1,hz.1]⟩) (norm_nonneg _)
  · simp [hs _ ht]

private theorem integralPiece_compact_convolution {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (hg : Continuous g)
    (x : ℝ) (p : IntegralPiece) :
    Integrable (fun t => f t*p.apply (fun y => g (x-t-y))) volume ∧
      (∫ t, f t*p.apply (fun y => g (x-t-y))) = p.apply (fun y => (f ⋆ g) (x-y)) := by
  have he (y t : ℝ) : x-t-y = x-y-t := by ring
  cases p with
  | point y =>
    simp only [IntegralPiece.apply, he y]
    exact ⟨compact_convolution_integrable hf hs hg (x-y), rfl⟩
  | interval a b =>
    have H (a b : ℝ) (hab : a ≤ b) :
        Integrable (fun t => f t*(∫ y in a..b, g (x-t-y))) volume ∧
          (∫ t, f t*(∫ y in a..b, g (x-t-y))) = ∫ y in a..b, (f ⋆ g) (x-y) := by
      simp_rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
      have hp := compact_convolution_integrable_prod hf hs hg x a b
      refine ⟨hp.integral_prod_left, ?_⟩
      rw [integral_integral_swap hp]
      simp_rw [he, convolution_lsmul, smul_eq_mul]
    simp only [IntegralPiece.apply]
    rcases le_total a b with h | h
    · exact H a b h
    · simp_rw [intervalIntegral.integral_symm b a, mul_neg, integral_neg]
      exact ⟨(H b a h).1.neg, congrArg Neg.neg (H b a h).2⟩

/-- Interchange a compact real integral functional and convolution by a compact integrable kernel. -/
theorem CompactFunctional.convolution_eval_swap (L : CompactFunctional) {f g : ℝ → ℝ} {A B : ℝ}
    (hf : Integrable f volume) (hs : ∀ t ∉ Icc A B, f t = 0) (hg : Continuous g) (x : ℝ) :
    (f ⋆ (fun z => L.eval (fun y => g (z-y)))) x = L.eval (fun y => (f ⋆ g) (x-y)) := by
  change (∫ t, f t*L.eval (fun y => g (x-t-y))) = _
  have hI (L : CompactFunctional) : Integrable (fun t => f t*L.eval (fun y => g (x-t-y))) volume := by
    induction L with
    | nil => simp [CompactFunctional.eval]
    | cons p L ih =>
      have hp := (integralPiece_compact_convolution hf hs hg x p.2).1
      refine ((hp.const_mul p.1).add ih).congr (Eventually.of_forall fun t => ?_)
      change p.1*(f t*p.2.apply (fun y => g (x-t-y))) + f t*CompactFunctional.eval L (fun y => g (x-t-y)) =
        f t*CompactFunctional.eval (p::L) (fun y => g (x-t-y))
      simp only [CompactFunctional.eval, List.map_cons, List.sum_cons]
      ring
  induction L with
  | nil => simp [CompactFunctional.eval]
  | cons p L ih =>
    have he (t : ℝ) : f t*CompactFunctional.eval (p::L) (fun y => g (x-t-y)) =
        p.1*(f t*p.2.apply (fun y => g (x-t-y))) + f t*CompactFunctional.eval L (fun y => g (x-t-y)) := by
      simp only [CompactFunctional.eval, List.map_cons, List.sum_cons]
      ring
    simp_rw [he]
    have hp := integralPiece_compact_convolution hf hs hg x p.2
    rw [integral_add (hp.1.const_mul _) (hI L), integral_const_mul, hp.2, ih]
    rfl

theorem convolution_comm_real (f g : ℝ → ℝ) : f ⋆ g = g ⋆ f := by
  funext x
  rw [convolution_lsmul_swap, convolution_lsmul]
  simp_rw [smul_eq_mul, mul_comm]

theorem convolution_bounded_by_integral {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (x : ℝ) :
    ‖(f ⋆ g) x‖ ≤ C*(∫ t, ‖f t‖) := by
  have hm := hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x)
  have hi := hf.mul_bdd hm (Eventually.of_forall fun t => hC (x-t))
  change ‖∫ t, f t*g (x-t)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono hi.norm (hf.norm.const_mul C)
  intro t
  change ‖f t*g (x-t)‖ ≤ C*‖f t‖
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem convolution_assoc_of_last_bounded {f g k : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hk : AEStronglyMeasurable k volume) {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C) :
    (f ⋆ g) ⋆ k = f ⋆ (g ⋆ k) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hL (x y z : ℝ) : L (L x y) z = L x (L y z) := mul_assoc ..
  have hfg := hf.ae_convolution_exists L hg
  have hgk' (x : ℝ) : ConvolutionExistsAt (fun x => ‖g x‖) (fun x => ‖k x‖) x
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    have hm := hk.norm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x)
    have hBnd : ∀ᵐ y : ℝ ∂volume, ‖‖k (x-y)‖‖ ≤ C :=
      Eventually.of_forall fun y => (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hC (x-y))
    exact hg.norm.mul_bdd hm hBnd
  let U := (fun x => ‖g x‖) ⋆ (fun x => ‖k x‖)
  have hU : AEStronglyMeasurable U volume := hg.norm.aestronglyMeasurable.convolution L hk.norm
  have hU' (x : ℝ) : ‖U x‖ ≤ C*(∫ t, ‖g t‖) := by
    simpa [U] using convolution_bounded_by_integral hg.norm hk.norm (fun x => by simpa using hC x) x
  funext x
  have hi : ConvolutionExistsAt (fun x => ‖f x‖) U x (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hf.norm.mul_bdd (hU.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x))
      (Eventually.of_forall fun y => hU' (x-y))
  exact convolution_assoc L L L L hL hf.aestronglyMeasurable hg.aestronglyMeasurable hk hfg
    (Eventually.of_forall hgk') hi

private theorem boxChain_bounded (base : ℝ) (w : List ℝ) : ∃ C, ∀ x, ‖boxChain base w x‖ ≤ C := by
  induction w with
  | nil =>
    refine ⟨1,fun x => ?_⟩
    by_cases h : x ∈ Ico 0 base <;> simp [boxChain,box,h]
  | cons a w ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C*(∫ t, ‖box a t‖), convolution_bounded_by_integral (integrable_box a)
      (integrable_boxChain _ _).aestronglyMeasurable hC⟩

private theorem boxChain_append_convolution (a b : ℝ) (w s : List ℝ) :
    boxChain a w ⋆ boxChain b s = boxChain b (w ++ a::s) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨C,hC⟩ := boxChain_bounded b s
    change (box c ⋆ boxChain a w) ⋆ boxChain b s = box c ⋆ boxChain b (w ++ a::s)
    rw [convolution_assoc_of_last_bounded (integrable_box c) (integrable_boxChain a w)
      (integrable_boxChain b s).aestronglyMeasurable hC, ih]

private theorem boxChain_perm (base : ℝ) {s t : List ℝ} (h : s.Perm t) : boxChain base s = boxChain base t := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun f => box a ⋆ f) ih
  | swap a b s =>
    obtain ⟨C,hC⟩ := boxChain_bounded base s
    have hassoc (x y : ℝ) : (box x ⋆ box y) ⋆ boxChain base s = box x ⋆ (box y ⋆ boxChain base s) :=
      convolution_assoc_of_last_bounded (integrable_box x) (integrable_box y) (integrable_boxChain _ _).aestronglyMeasurable hC
    change box b ⋆ (box a ⋆ boxChain base s) = box a ⋆ (box b ⋆ boxChain base s)
    rw [← hassoc, ← hassoc, convolution_comm_real (box b)]
  | trans _ _ ih ih' => exact ih.trans ih'

def splineSign (d : ℕ) : ℝ → ℝ := realDyadicSign 1 ⋆ (realDyadicSign 1 ⋆ realDyadicSign d)

theorem splineSign_convolution_spike (d : ℕ) : splineSign d ⋆ truncatedPower (d+1) = boxSpline d := by
  let w := (1/2 : ℝ) :: (1/2 : ℝ) :: dyadicWidths d
  have hw : w ≠ [] := by simp [w]
  have snoc (l : List ℝ) (hl : l ≠ []) : ∃ s a, l = s ++ [a] := by
    induction l with
    | nil => exact (hl rfl).elim
    | cons a l ih =>
      rcases l with _ | ⟨b,l⟩
      · exact ⟨[],a,rfl⟩
      · obtain ⟨s,c,h⟩ := ih (by simp)
        exact ⟨a::s,c,congrArg (List.cons a) h⟩
  obtain ⟨s,a,hs⟩ := snoc w hw
  rw [splineSign, sign_convolution_spike d s a hs, convolution_comm_real, boxChain_append_convolution, boxSpline]
  apply boxChain_perm
  change (s ++ a::[1/2,1/2]).Perm ([1/2,1/2] ++ w)
  rw [hs]
  simpa only [List.append_assoc, List.singleton_append] using
    (List.perm_append_comm (l₁ := s ++ [a]) (l₂ := [1/2,1/2]))

theorem integrable_splineSign (d : ℕ) : Integrable (splineSign d) volume :=
  (integrable_realDyadicSign 1).integrable_convolution _
    ((integrable_realDyadicSign 1).integrable_convolution _ (integrable_realDyadicSign d))

theorem splineSign_eq_zero_outside (d : ℕ) (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 3) : splineSign d x = 0 := by
  have hset (j : ℕ) : Function.support (realDyadicSign j) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    by_contra hn
    exact ht (by rw [realDyadicSign, ite_eq_right (fun h : t ∈ Ico 0 1 => hn ⟨h.1,h.2.le⟩)])
  by_contra hn
  obtain ⟨a,ha,b,hb,rfl⟩ := support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ) hn
  obtain ⟨c,hc,e,he,rfl⟩ := support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ) ha
  have h₁ := hset d hc
  have h₂ := hset 1 he
  have h₃ := hset 1 hb
  exact hx ⟨by linarith [h₁.1,h₂.1,h₃.1], by linarith [h₁.2,h₂.2,h₃.2]⟩

def splinePrimitive (d m : ℕ) (L : CompactFunctional) (x : ℝ) : ℝ :=
  (∫ t, boxSpline d t)⁻¹ * compactPrimitive (splineDifferenceFunctional d m L) (d+1) x

theorem splineDifferences_scale_one (d : ℕ) {m : ℕ} (hm : 0 < m) (L : CompactFunctional)
    {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y))) :
    splineSign d ⋆ splinePrimitive d m L = dilationDensity (m+1 : ℕ) f - dilationDensity m f := by
  funext x
  let q := (∫ t, boxSpline d t)⁻¹
  let A := splineDifferenceFunctional d m L
  change (∫ t, splineSign d t * (q*compactPrimitive A (d+1) (x-t))) = _
  simp_rw [show ∀ t : ℝ, splineSign d t*(q*compactPrimitive A (d+1) (x-t)) =
    q*(splineSign d t*compactPrimitive A (d+1) (x-t)) by intro t; ring, integral_const_mul]
  change q*((splineSign d ⋆ compactPrimitive A (d+1)) x) = _
  rw [show compactPrimitive A (d+1) = (fun z => A.eval (fun y => truncatedPower (d+1) (z-y))) by rfl,
    A.convolution_eval_swap (integrable_splineSign d) (splineSign_eq_zero_outside d) (continuous_truncatedPower_succ d),
    splineSign_convolution_spike, ← A.eval_smul]
  exact eval_splineDifferenceFunctional d hm L hf x

theorem dilationDensity_comp (s r : ℝ) (f : ℝ → ℝ) :
    dilationDensity s (dilationDensity r f) = dilationDensity (r*s) f := by
  funext x
  unfold dilationDensity
  rw [div_div, mul_inv, mul_comm s r]
  ring

/-- The difference of consecutive normalized dilations is a sign convolution. -/
theorem splineDifferences (d : ℕ) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (L : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y))) :
    dilationDensity (((m+1 : ℕ) : ℝ)*t) f - dilationDensity ((m : ℝ)*t) f =
      dilationDensity t (splineSign d) ⋆ dilationDensity t (splinePrimitive d m L) := by
  rw [← dilationDensity_convolution ht, splineDifferences_scale_one d hm L hf,
    ← dilationDensity_comp, ← dilationDensity_comp]
  funext x
  simp [dilationDensity, mul_sub]

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
namespace NilpotentActions

def dyadicLeadingMoment (d : ℕ) : ℝ :=
  ((2 : ℝ)^d)⁻¹ * (-1 : ℝ)^d * d.factorial * ∏ i ∈ range d, ((2 : ℝ)^(i+1))⁻¹

theorem dyadicLeadingMoment_succ (d : ℕ) :
    dyadicLeadingMoment (d+1) =
      -((d+1 : ℕ) : ℝ)*dyadicLeadingMoment d / (2 : ℝ)^(d+1+1) := by
  unfold dyadicLeadingMoment
  rw [prod_range_succ,Nat.factorial_succ,Nat.cast_mul]
  simp only [pow_succ]
  ring

def signMomentStep (p : ℕ) (m : ℕ → ℝ) :=
  -(∑ k ∈ range p, (p.choose k : ℝ)*m k)/(2 : ℝ)^(p+1)

/-- Both measures give the same recurrence after splitting at one half. -/
theorem moments_of_half_step (m : ℕ → ℕ → ℝ) (h0 : m 0 0 = 1)
    (h : ∀ d p, m (d+1) p = signMomentStep p (m d)) (d : ℕ) :
    (∀ p < d, m d p = 0) ∧ m d d = dyadicLeadingMoment d := by
  induction d with
  | zero => simp [dyadicLeadingMoment,h0]
  | succ d ih =>
    constructor
    · intro p hp
      rw [h,signMomentStep,sum_eq_zero,neg_zero,zero_div]
      intro k hk
      rw [ih.1 k (by have := mem_range.mp hk; omega),mul_zero]
    · rw [h,signMomentStep,sum_range_succ,sum_eq_zero,zero_add,ih.2,Nat.choose_succ_self_right,
        dyadicLeadingMoment_succ]
      · ring
      · intro k hk
        rw [ih.1 k (mem_range.mp hk),mul_zero]

theorem signPowerDifference (x : ℝ) (p : ℕ) :
    x^p - (x+1)^p = -∑ k ∈ range p, (p.choose k : ℝ) * x^k := by
  rw [add_pow,sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
  simp_rw [mul_comm (x^_) (Nat.cast _ : ℝ)]
  ring

def realSignMoment (d p : ℕ) := ∫ x : ℝ, x^p*realDyadicSign d x

theorem integrable_signMoment (d : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * realDyadicSign d x) volume := by
  have hs : ∀ x ∉ Set.Icc (0 : ℝ) 1, realDyadicSign d x = 0 := by
    intro x hx
    rw [realDyadicSign,ite_eq_right (fun h => hx (Set.Ico_subset_Icc_self h))]
  have hi := IntegralPiece.integrable_moment_compact hf (integrable_realDyadicSign d) hs (.point 0)
  simpa only [IntegralPiece.apply,sub_zero] using hi

theorem realSignMoment_zero : realSignMoment 0 0 = 1 := by
  have h : realDyadicSign 0 = box 1 := by
    rw [realDyadicSign_eq_iteratedDifference]; rfl
  simpa only [realSignMoment,h,pow_zero,one_mul] using integral_box (show (0 : ℝ) ≤ 1 by norm_num)

set_option maxHeartbeats 800000 in
theorem realSignMoment_succ (d p : ℕ) :
    realSignMoment (d+1) p = signMomentStep p (realSignMoment d) := by
  let f (x : ℝ) := x^p*realDyadicSign d x
  let g (x : ℝ) := (x+1)^p*realDyadicSign d x
  have hf : Integrable f := integrable_signMoment d (continuous_id.pow p)
  have hg : Integrable g := integrable_signMoment d (by fun_prop)
  have h (x : ℝ) : x^p*realDyadicSign (d+1) x = (f (2*x)-g (2*x-1))/2^p := by
    rw [realDyadicSign_succ]
    dsimp only [f,g]
    rw [sub_add_cancel,mul_pow]
    field_simp
  have htr : (∫ x, g (x-1)) = ∫ x, g x := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := volume) g (-1)
  have hDiff : (∫ x, f x - g x) = -(∑ k ∈ range p, (p.choose k : ℝ)*realSignMoment d k) := by
    have he (x : ℝ) : f x - g x = -(∑ k ∈ range p, (p.choose k : ℝ) * (x^k * realDyadicSign d x)) := by
      dsimp only [f,g]
      rw [← sub_mul,signPowerDifference,neg_mul,sum_mul]
      simp only [mul_assoc]
    simp_rw [he]
    rw [integral_neg,integral_finsetSum _ fun k _ =>
      (integrable_signMoment d (f := fun x : ℝ => x^k) (by fun_prop)).const_mul (p.choose k : ℝ)]
    simp only [integral_const_mul,realSignMoment]
  change (∫ x : ℝ, x^p*realDyadicSign (d+1) x) = _
  simp_rw [h]
  rw [integral_div,Measure.integral_comp_mul_left (fun y => f y - g (y-1)) 2,
    integral_sub hf (hg.comp_sub_right 1),htr,← integral_sub hf hg,hDiff,abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),
    smul_eq_mul,signMomentStep,pow_succ]
  ring


def gridSignMoment (d t p : ℕ) : ℝ :=
  (∑ i ∈ range t, ((i : ℝ)/t)^p * realDyadicSign d ((i : ℝ)/t))/t

theorem gridSignMoment_zero {t : ℕ} (ht : 0 < t) : gridSignMoment 0 t 0 = 1 := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h (i : ℕ) (hi : i ∈ range t) : realDyadicSign 0 ((i : ℝ)/t) = 1 := by
    have hx : (i : ℝ)/t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by positivity,(div_lt_one ht').mpr (by exact_mod_cast mem_range.mp hi)⟩
    simp [realDyadicSign,hx]
  unfold gridSignMoment
  simp only [pow_zero,one_mul]
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,mul_one,div_self ht'.ne']

theorem gridSignMoment_pair {t : ℕ} (ht : 0 < t) (d p : ℕ) (i : ℕ) (hi : i < t) :
    let u := (i : ℝ)/t
    let a := (i : ℝ)/((t+t : ℕ) : ℝ)
    let b := ((t+i : ℕ) : ℝ)/((t+t : ℕ) : ℝ)
    a^p*realDyadicSign (d+1) a + b^p*realDyadicSign (d+1) b =
      -(∑ k ∈ range p, (p.choose k : ℝ)*(u^k*realDyadicSign d u))/2^p := by
  intro u a b
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hu : u < 1 := (div_lt_one ht').mpr (by exact_mod_cast hi)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have ha : 2*a = u := by dsimp [a,u]; push_cast; field_simp; ring
  have hb : 2*b = u+1 := by dsimp [b,u]; push_cast; field_simp; ring
  have h₁ : realDyadicSign d (u-1) = 0 := by
    rw [realDyadicSign,ite_eq_right (fun h => by linarith [h.1])]
  have h₂ : realDyadicSign d (u+1) = 0 := by
    rw [realDyadicSign,ite_eq_right (fun h => by linarith [h.2])]
  rw [realDyadicSign_succ,realDyadicSign_succ,ha,hb,add_sub_cancel_right,h₁,h₂,sub_zero,zero_sub]
  rw [show a = u/2 by linarith,show b = (u+1)/2 by linarith,div_pow u 2 p,div_pow (u+1) 2 p]
  simp_rw [← mul_assoc,← sum_mul,← neg_mul,← signPowerDifference]
  ring

theorem gridSignMoment_succ {t : ℕ} (ht : 0 < t) (d p : ℕ) :
    gridSignMoment (d+1) (t+t) p = signMomentStep p (gridSignMoment d t) := by
  unfold gridSignMoment signMomentStep
  rw [sum_range_add,← sum_add_distrib,sum_congr rfl (fun i hi => gridSignMoment_pair ht d p i (mem_range.mp hi))]
  dsimp only
  rw [← sum_div,sum_neg_distrib,sum_comm]
  simp_rw [← mul_sum,← mul_div_assoc,← sum_div]
  rw [Nat.cast_add,pow_succ]
  ring

theorem signMoments (d : ℕ) :
    ((∀ p < d, realSignMoment d p = 0) ∧ realSignMoment d d = dyadicLeadingMoment d) ∧
    ∀ {t : ℕ}, 0 < t → 2^d ∣ t →
      (∀ p < d, gridSignMoment d t p = 0) ∧ gridSignMoment d t d = dyadicLeadingMoment d := by
  refine ⟨moments_of_half_step realSignMoment realSignMoment_zero realSignMoment_succ d,?_⟩
  rintro t ht ⟨m,rfl⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at ht)
  let M (k : ℕ) := gridSignMoment k (2^k*m)
  refine moments_of_half_step M (by simpa [M] using gridSignMoment_zero hm) ?_ d
  intro j p
  unfold M
  rw [pow_succ',mul_assoc,two_mul,gridSignMoment_succ (by positivity)]


theorem gridSignMoment_cast {t : ℕ} (ht : 0 < t) (d p : ℕ) :
    (gridSignMoment d t p : ℂ) =
      (∑ i ∈ range t, ((i : ℂ)/t)^p * sign d t i)/t := by
  simp only [gridSignMoment,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,realDyadicSign_sample ht (mem_range.mp hi)]

theorem halfSignMean :
    (∫ x, realDyadicSign 1 x) = 0 ∧
    ∀ {t : ℕ}, 0 < t → 2 ∣ t → (∑ i ∈ range t, sign 1 t i)/(t : ℂ) = 0 := by
  constructor
  · simpa [realSignMoment] using (signMoments 1).1.1 0 (by decide)
  · intro t ht hd
    have he := gridSignMoment_cast ht 1 0
    rw [((signMoments 1).2 ht (by simpa using hd)).1 0 (by decide)] at he
    simpa using he.symm

end NilpotentActions
end
