module

public import Mathlib

/-!
# Denominators
-/

@[expose] public section

noncomputable section
open Finset Complex
namespace NilpotentActions

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

def distanceToInteger (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distanceToInteger_add_le (x y : ℝ) :
    distanceToInteger (x+y) ≤ distanceToInteger x + distanceToInteger y := by
  calc
    _ ≤ |x+y - ((round x + round y : ℤ) : ℝ)| := round_le _ _
    _ ≤ _ := by
      push_cast
      rw [show x+y - ((round x : ℝ) + (round y : ℝ)) =
        (x - (round x : ℝ)) + (y - (round y : ℝ)) by ring]
      exact abs_add_le _ _

theorem distanceToInteger_int_mul_le (k : ℤ) (x : ℝ) :
    distanceToInteger ((k : ℝ)*x) ≤ |(k : ℝ)| * distanceToInteger x := by
  calc
    _ ≤ |(k : ℝ)*x - ((k * round x : ℤ) : ℝ)| := round_le _ _
    _ = _ := by rw [Int.cast_mul, ← mul_sub, abs_mul]; rfl

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) * (↑x+↑y)) =
      Complex.I * (2 * (Real.pi : ℂ) * ↑x) + Complex.I * (2 * (Real.pi : ℂ) * ↑y) by ring, Complex.exp_add]

theorem phase_intCast (j : ℤ) : phase j = 1 := by
  unfold phase
  push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) * j) = (j : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem phase_nat_mul (k : ℕ) (x : ℝ) : phase ((k : ℝ)*x) = phase x ^ k := by
  induction k with
  | zero => simp [phase]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

theorem four_distanceToInteger_le (x : ℝ) : 4 * distanceToInteger x ≤ ‖1 - phase x‖ := by
  let r := x - (round x : ℝ)
  have hphase : phase x = phase r := by
    have h : phase (r + (round x : ℝ)) = phase r := by rw [phase_add, phase_intCast, mul_one]
    rwa [show r + (round x : ℝ) = x by dsimp [r]; ring] at h
  have hr : |r| ≤ 1 / 2 := abs_sub_round _
  have hpi : |Real.pi * r| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin hpi
  have hp : (2 / Real.pi) * |Real.pi*r| = 2 * |r| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hp] at hsin
  change 4 * |r| ≤ _
  rw [hphase, norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * r) / 2 = Real.pi*r by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith

theorem norm_geom_le (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ j ∈ range n, z ^ j‖ ≤ n := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_pow, hz]

theorem norm_geom_mul_gap_le (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ j ∈ range n, z ^ j‖ * ‖1-z‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul_neg]
  simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (z^n)

/-- The normalized sum over any consecutive interval of at most T integers. -/
theorem phase_interval_bound (T n : ℕ) (hn : n ≤ T) (hT : 0 < T)
    (w : ℤ) (x : ℝ) :
    ‖∑ j ∈ range n, phase (((w : ℝ)+(j : ℝ))*x)‖ / (T : ℝ) ≤
      if distanceToInteger x = 0 then 1 else min 1 ((T : ℝ)*distanceToInteger x)⁻¹ := by
  rw [show (∑ j ∈ range n, phase (((w : ℝ)+(j : ℝ))*x)) =
      phase ((w : ℝ)*x) * ∑ j ∈ range n, phase x ^ j by
    rw [mul_sum]
    simp only [add_mul, phase_add, phase_nat_mul]]
  rw [norm_mul, norm_phase, one_mul]
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hlarge : ‖∑ j ∈ range n, phase x ^ j‖ / (T : ℝ) ≤ 1 :=
    (div_le_one hTr).2 ((norm_geom_le _ (norm_phase x) _).trans (by exact_mod_cast hn))
  by_cases h : distanceToInteger x = 0
  · simpa [h] using hlarge
  simp only [h, ite_false, le_min_iff]
  refine ⟨hlarge, ?_⟩
  have hp : 0 < distanceToInteger x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
  have ha := norm_geom_mul_gap_le _ (norm_phase x) n
  have hb := mul_le_mul_of_nonneg_left (four_distanceToInteger_le x)
    (norm_nonneg (∑ j ∈ range n, phase x ^ j))
  rw [mul_comm (T : ℝ) (distanceToInteger x), ← one_div, ← div_div]
  apply div_le_div_of_nonneg_right _ hTr.le
  apply (le_div_iff₀ hp).2
  nlinarith only [ha, hb]

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

/-- The diameter of an ordered finite set bounds the spacing of two adjacent points. -/
theorem exists_gap_le_of_card {s : Finset ℤ} {T D : ℝ}
    (hcard : 2 ≤ s.card) (hbox : ∀ h ∈ s, |(h : ℝ)| ≤ T)
    (hmass : 2*T ≤ ((s.card : ℝ)-1)*D) :
    ∃ a ∈ s, ∃ b ∈ s, a < b ∧ (b : ℝ) - a ≤ D := by
  classical
  let f := s.orderEmbOfFin rfl
  let i₀ : Fin s.card := ⟨0, by omega⟩
  have hmem (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  by_contra! h
  have hspread (j : ℕ) (hj : j < s.card) :
      (f i₀ : ℝ) + (j : ℝ)*D ≤ f ⟨j,hj⟩ := by
    induction j with
    | zero => simp [i₀]
    | succ j ih =>
      have hPrev : j < s.card := by omega
      have hInc : f ⟨j,hPrev⟩ < f ⟨j+1,hj⟩ := f.strictMono (by simp)
      have hgap := h _ (hmem _) _ (hmem _) hInc
      push_cast
      linarith [ih hPrev]
  have hb : s.card-1 < s.card := by omega
  let iLast : Fin s.card := ⟨s.card-1,hb⟩
  have hj : 0 < s.card-1 := by omega
  have hPrev : s.card-1-1 < s.card := by omega
  let iPrev : Fin s.card := ⟨s.card-1-1,hPrev⟩
  have hInc : f iPrev < f iLast := f.strictMono (show iPrev.val < iLast.val by dsimp [iPrev, iLast]; omega)
  have hgap := h _ (hmem _) _ (hmem _) hInc
  have hs := hspread (s.card-1-1) hPrev
  have ht₁ := (abs_le.mp (hbox _ (hmem i₀))).1
  have ht₂ := (abs_le.mp (hbox _ (hmem iLast))).2
  have hc : ((s.card-1-1 : ℕ) : ℝ) + 1 = (s.card : ℝ) - 1 := by
    push_cast [Nat.cast_sub (show 1 ≤ s.card-1 by omega), Nat.cast_sub (show 1 ≤ s.card by omega)]
    ring
  have he : (↑(s.card-1-1) : ℝ)*D + D = ((s.card : ℝ)-1)*D := by
    rw [← hc]; ring
  change (f i₀ : ℝ) + (↑(s.card-1-1) : ℝ)*D ≤ f iPrev at hs
  linarith only [hgap, hs, ht₁, ht₂, hmass, he]

theorem distanceToInteger_neg (x : ℝ) : distanceToInteger (-x) = distanceToInteger x := by
  have h (y : ℝ) : distanceToInteger (-y) ≤ distanceToInteger y := by
    calc
      _ ≤ |-y - ((-round y : ℤ) : ℝ)| := round_le _ _
      _ = _ := by
        rw [Int.cast_neg, show -y - -(round y : ℝ) = -(y - (round y : ℝ)) by ring, abs_neg]
        rfl
  exact le_antisymm (h x) (by simpa using h (-x))

theorem distanceToInteger_add_int (x : ℝ) (j : ℤ) : distanceToInteger (x+j) = distanceToInteger x := by
  have h (y : ℝ) (k : ℤ) : distanceToInteger (y+k) ≤ distanceToInteger y := by
    calc
      _ ≤ |y+k - ((round y+k : ℤ) : ℝ)| := round_le _ _
      _ = _ := by push_cast; rw [add_sub_add_right_eq_sub]; rfl
  exact le_antisymm (h x j) (by simpa using h (x+j) (-j))

/-- Integers in a real interval of length ℓ number at most 1+ℓ. -/
theorem card_int_le_of_interval {s : Finset ℤ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ s, (x : ℝ) ∈ Set.Icc a b) : (s.card : ℝ) ≤ b-a+1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  let l := s.min' hs
  let u := s.max' hs
  have hsub : s ⊆ Finset.Icc l u := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hlu : l ≤ u := s.min'_le u (s.max'_mem hs)
  have hc : (s.card : ℤ) ≤ u+1-l := by
    rw [← Int.card_Icc_of_le l u (show l ≤ u+1 by omega)]
    exact_mod_cast card_le_card hsub
  have hc' : (s.card : ℝ) ≤ (u : ℝ)+1-l := by exact_mod_cast hc
  linarith [((h l (s.min'_mem hs)).1), ((h u (s.max'_mem hs)).2)]

/-- Count integer multiples of a positive number lying close to an integer on a bounded interval. -/
theorem card_small_multiple {s : Finset ℤ} {ρ H η : ℝ} (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hη : 0 ≤ η) (hbox : ∀ a ∈ s, |(a : ℝ)*ρ| ≤ 2*H)
    (hnear : ∀ a ∈ s, distanceToInteger ((a : ℝ)*ρ) ≤ η) :
    (s.card : ℝ) ≤ (4*H+3)*(1+2*η/ρ) := by
  classical
  let j (a : ℤ) := round ((a : ℝ)*ρ)
  let u := s.image j
  have hu : (u.card : ℝ) ≤ 4*H+3 := by
    refine (card_int_le_of_interval (s := u) (a := -(2*H+1)) (b := 2*H+1) (by linarith) ?_).trans_eq (by ring)
    intro k hk
    obtain ⟨a, ha, hja⟩ := mem_image.mp hk
    have hΔ := abs_le.mp (abs_sub_round ((a : ℝ)*ρ))
    change -(1/2) ≤ (a : ℝ)*ρ - (j a : ℝ) ∧ (a : ℝ)*ρ - (j a : ℝ) ≤ 1/2 at hΔ
    have hlim := abs_le.mp (hbox a ha)
    subst k
    exact ⟨by linarith [hΔ.2, hlim.1], by linarith [hΔ.1, hlim.2]⟩
  have hf (k : ℤ) : ((s.filter fun a => j a = k).card : ℝ) ≤ 1+2*η/ρ := by
    refine (card_int_le_of_interval (a := ((k : ℝ)-η)/ρ) (b := ((k : ℝ)+η)/ρ)
      (div_le_div_of_nonneg_right (by linarith) hρ.le) ?_).trans_eq ?_
    · intro a ha
      obtain ⟨hma, hk⟩ := mem_filter.mp ha
      have hnear' := hnear a hma
      change |(a : ℝ)*ρ - (j a : ℝ)| ≤ η at hnear'
      rw [hk] at hnear'
      exact ⟨(div_le_iff₀ hρ).2 (by linarith [(abs_le.mp hnear').1]),
        (le_div_iff₀ hρ).2 (by linarith [(abs_le.mp hnear').2])⟩
    · field_simp
      ring
  have hsum : (s.card : ℝ) = ∑ k ∈ u, ((s.filter fun a => j a = k).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := s) (t := u) (f := j) (fun a ha => mem_image_of_mem j ha)
  calc
    (s.card : ℝ) = _ := hsum
    _ ≤ ∑ _ ∈ u, (1+2*η/ρ) := sum_le_sum fun k _ => hf k
    _ = (u.card : ℝ)*(1+2*η/ρ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)

/-- Many nearly integral multiples give a small denominator and an improved error. -/
theorem many_multiples_small_denominator {s : Finset ℤ} {x T H κ ε : ℝ}
    (hH : 1 ≤ H) (hκ : 0 < κ) (hε : 0 ≤ ε) (hTε : T*ε ≤ H)
    (hlarge : 100*(1+H) < κ*T) (hcard : κ*T ≤ (s.card : ℝ))
    (hbox : ∀ a ∈ s, |(a : ℝ)| ≤ T) (hgood : ∀ a ∈ s, distanceToInteger ((a : ℝ)*x) ≤ ε) :
    ∃ b : ℤ, 1 ≤ b ∧ (b : ℝ) ≤ 4/κ ∧
      distanceToInteger ((b : ℝ)*x) ≤ 16*(1+H)*(b : ℝ)*ε/(κ*T) := by
  have hT : 0 < T := (mul_pos_iff_of_pos_left hκ).1 (by linarith)
  have hsize : 2 ≤ s.card := by
    have h' : (2 : ℝ) ≤ s.card := by linarith
    exact_mod_cast h'
  have hmass : 2*T ≤ ((s.card : ℝ)-1)*(4/κ) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hκ).2
    nlinarith only [hlarge, hH, hcard]
  obtain ⟨a, ha, c, hc, hac, hgap⟩ := exists_gap_le_of_card hsize hbox hmass
  let b := c-a
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hbc : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb' : (b : ℝ) ≤ 4/κ := by push_cast [b]; exact hgap
  let z := (b : ℝ)*x - (round ((b : ℝ)*x) : ℝ)
  let ρ := |z|
  have hρ₂ : ρ ≤ 2*ε := by
    change distanceToInteger ((b : ℝ)*x) ≤ _
    have he : (b : ℝ)*x = (c : ℝ)*x + -((a : ℝ)*x) := by push_cast [b]; ring
    rw [he]
    exact (distanceToInteger_add_le _ _).trans (by
      rw [distanceToInteger_neg]
      linarith [hgood c hc, hgood a ha])
  refine ⟨b, hb, hb', ?_⟩
  change ρ ≤ _
  have htotal : 0 < κ*T := mul_pos hκ hT
  by_cases hz : ρ = 0
  · rw [hz]; positivity
  have hρ : 0 < ρ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
  have hbox' (i : ℤ) (hi : i ∈ s) : |(i : ℝ)*ρ| ≤ 2*H := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      _ ≤ T*(2*ε) := mul_le_mul (hbox i hi) hρ₂ hρ.le hT.le
      _ ≤ _ := by nlinarith only [hTε]
  have hnear' (i : ℤ) (hi : i ∈ s) : distanceToInteger ((i : ℝ)*ρ) ≤ (b : ℝ)*ε := by
    have hs : distanceToInteger ((i : ℝ)*ρ) = distanceToInteger ((i : ℝ)*z) := by
      rcases le_or_gt 0 z with h | h
      · simp only [ρ, abs_of_nonneg h]
      · rw [show ρ = -z from abs_of_neg h, mul_neg, distanceToInteger_neg]
    have he : (i : ℝ)*z = (b : ℝ)*((i : ℝ)*x) + ((-(i*round ((b : ℝ)*x)) : ℤ) : ℝ) := by
      dsimp [z]
      push_cast
      ring
    rw [hs, he, distanceToInteger_add_int]
    exact (distanceToInteger_int_mul_le b _).trans (by
      rw [abs_of_pos hbc]
      exact mul_le_mul_of_nonneg_left (hgood _ hi) hbc.le)
  have hc' := (hcard.trans (card_small_multiple hρ (by linarith) (mul_nonneg hbc.le hε) hbox' hnear'))
  have hhalf : 4*H+3 ≤ κ*T/2 := by linarith
  have hdiv : κ*T/2 ≤ (4*H+3)*(2*((b : ℝ)*ε)/ρ) := by
    linarith only [hc', hhalf]
  have hd : κ*T/2 ≤ (4*H+3)*(2*((b : ℝ)*ε))/ρ := by
    exact hdiv.trans_eq (mul_div_assoc (4*H+3) (2*((b : ℝ)*ε)) ρ).symm
  have hden := (le_div_iff₀ hρ).1 hd
  apply (le_div_iff₀ htotal).2
  have hcomp := mul_le_mul_of_nonneg_right (show 4*H+3 ≤ 4*(1+H) by linarith)
    (show 0 ≤ (b : ℝ)*ε by positivity)
  nlinarith only [hden, hcomp]

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

def geometricCutoff (T x : ℝ) : ℝ :=
  if distanceToInteger x = 0 then 1 else min 1 (T*distanceToInteger x)⁻¹

theorem geometricCutoff_nonneg {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : 0 ≤ geometricCutoff T x := by
  unfold geometricCutoff
  split
  · exact zero_le_one
  · exact le_min zero_le_one (inv_nonneg.mpr (mul_nonneg hT (abs_nonneg _)))

theorem geometricCutoff_le_one (T x : ℝ) : geometricCutoff T x ≤ 1 := by
  unfold geometricCutoff
  split
  · rfl
  · exact min_le_left _ _

theorem scale_mul_distance_le_of_cutoff {T x eta : ℝ} (hT : 0 < T) (heta : 0 < eta)
    (h : eta ≤ geometricCutoff T x) : T*distanceToInteger x ≤ eta⁻¹ := by
  by_cases hd : distanceToInteger x = 0
  · rw [hd,mul_zero]
    exact inv_nonneg.mpr heta.le
  · rw [geometricCutoff, ite_eq_right hd, le_min_iff] at h
    exact le_inv_of_le_inv₀ heta h.2

def differenceInterval (T : ℕ) : Finset ℤ := Icc (-(T : ℤ)) T

theorem differenceInterval_card (T : ℕ) : (differenceInterval T).card = 2*T+1 := by
  unfold differenceInterval
  rw [Int.card_Icc]
  omega

def cutoffAverage (T : ℕ) : ℕ → ℝ → ℝ
  | 0, x => geometricCutoff T x
  | j+1, x => ∑ h ∈ differenceInterval T, cutoffAverage T j ((h : ℝ)*x) / (differenceInterval T).card

theorem cutoffAverage_nonneg (T j : ℕ) (x : ℝ) : 0 ≤ cutoffAverage T j x := by
  induction j generalizing x with
  | zero => exact geometricCutoff_nonneg (Nat.cast_nonneg _) _
  | succ j ih => exact sum_nonneg fun h _ => div_nonneg (ih _) (Nat.cast_nonneg _)

theorem cutoffAverage_le_one (T j : ℕ) (x : ℝ) : cutoffAverage T j x ≤ 1 := by
  induction j generalizing x with
  | zero => exact geometricCutoff_le_one _ _
  | succ j ih =>
    have hp : 0 < ((differenceInterval T).card : ℝ) := by rw [differenceInterval_card]; positivity
    unfold cutoffAverage
    rw [← sum_div, div_le_one hp]
    calc
      _ ≤ ∑ _ ∈ differenceInterval T, (1 : ℝ) := sum_le_sum fun h _ => ih ((h : ℝ)*x)
      _ = _ := by simp

private theorem average_density {ι : Type*} (s : Finset ι) {f : ι → ℝ} {eta : ℝ}
    (heta : 0 ≤ eta) (h₁ : ∀ a ∈ s, f a ≤ 1)
    (h : eta*(s.card : ℝ) ≤ ∑ a ∈ s, f a) :
    eta/2*(s.card : ℝ) ≤ ((s.filter (fun a => eta/2 ≤ f a)).card : ℝ) := by
  classical
  let t := s.filter (fun a => eta/2 ≤ f a)
  have hts : t ⊆ s := filter_subset _ _
  have hg (a : ι) (ha : a ∈ s) : f a ≤ (if eta/2 ≤ f a then (1 : ℝ) else 0)+eta/2 := by
    split
    · linarith [h₁ a ha]
    · linarith
  have hsum := sum_le_sum hg
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite, mul_zero, add_zero, mul_one] at hsum
  change (∑ a ∈ s, f a) ≤ (t.card : ℝ)+(s.card : ℝ)*(eta/2) at hsum
  linarith

private theorem some_many_equal_labels {s : Finset ℤ} {H : ℕ} (hH : 0 < H)
    (label : ℤ → ℤ) (hlabel : ∀ a ∈ s, 1 ≤ label a ∧ label a ≤ H) :
    ∃ b ∈ Icc (1 : ℤ) (H : ℤ), (s.card : ℝ)/H ≤ ((s.filter fun a => label a = b).card : ℝ) := by
  classical
  let t := Icc (1 : ℤ) (H : ℤ)
  have ht : t.card = H := by dsimp [t]; rw [Int.card_Icc]; omega
  have hEq := card_eq_sum_card_fiberwise (s := s) (t := t) (f := label)
    (fun a ha => mem_Icc.mpr (hlabel a ha))
  have hn : t.Nonempty := card_pos.mp (ht ▸ hH)
  by_contra! h
  have hs := sum_lt_sum_of_nonempty
    (s := t) (f := fun b => ((s.filter fun a => label a = b).card : ℝ))
    (g := fun _ => (s.card : ℝ)/H) hn h
  rw [sum_const, nsmul_eq_mul, ht, mul_div_cancel₀ _ (by positivity : (H : ℝ) ≠ 0)] at hs
  exact (not_lt_of_ge (by exact_mod_cast hEq.le)) hs

theorem dense_cutoff_level {T j : ℕ} {x eta : ℝ} (hT : 0 < T) (heta : 0 < eta)
    (h : eta ≤ cutoffAverage T (j+1) x) :
    eta*(T : ℝ) ≤ (((differenceInterval T).filter (fun a : ℤ => eta/2 ≤ cutoffAverage T j ((a : ℝ)*x))).card : ℝ) := by
  classical
  have hp : 0 < ((differenceInterval T).card : ℝ) := by rw [differenceInterval_card]; positivity
  rw [cutoffAverage, ← sum_div, le_div_iff₀ hp] at h
  have hg := average_density (differenceInterval T) heta.le (fun a _ => cutoffAverage_le_one _ _ _) h
  rw [differenceInterval_card, Nat.cast_add, Nat.cast_mul] at hg
  norm_num at hg
  linarith

def inverseCutoffHeight : ℕ → ℝ → ℝ
  | 0, eta => eta⁻¹
  | j+1, eta =>
    let H : ℕ := max 1 ⌈inverseCutoffHeight j (eta/2)⌉₊
    (200*(1+(H : ℝ))*(H : ℝ)/eta)^(j+2)

theorem cutoffAverage_inverse (T j : ℕ) (hT : 0 < T) (x : ℝ) {eta : ℝ} (heta : 0 < eta) (heta₁ : eta ≤ 1)
    (h : eta ≤ cutoffAverage T j x) :
    ∃ a : ℤ, 1 ≤ a ∧ (a : ℝ) ≤ inverseCutoffHeight j eta ∧
      (T : ℝ)^(j+1)*distanceToInteger ((a : ℝ)*x) ≤ inverseCutoffHeight j eta := by
  classical
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  have hT₁ : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  induction j generalizing x eta with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    simp only [inverseCutoffHeight, Nat.zero_add, Int.cast_one, pow_one, one_mul]
    exact ⟨(one_le_inv₀ heta).mpr heta₁, scale_mul_distance_le_of_cutoff hTr heta h⟩
  | succ j ih =>
    let H : ℕ := max 1 ⌈inverseCutoffHeight j (eta/2)⌉₊
    have hH : 1 ≤ H := le_max_left _ _
    have hHr : 1 ≤ (H : ℝ) := by exact_mod_cast hH
    have hHp : 0 < (H : ℝ) := zero_lt_one.trans_le hHr
    have hHb : inverseCutoffHeight j (eta/2) ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈inverseCutoffHeight j (eta/2)⌉₊)
    let κ := eta/(H : ℝ)
    have hk : 0 < κ := div_pos heta hHp
    have hk₁ : κ ≤ 1 := (div_le_one hHp).mpr (heta₁.trans hHr)
    let s := (differenceInterval T).filter (fun a : ℤ => eta/2 ≤ cutoffAverage T j ((a : ℝ)*x))
    let U := 200*(1+(H : ℝ))/κ
    have hu₂ : 2 ≤ U := (le_div_iff₀ hk).mpr (by nlinarith)
    have hu : 1 ≤ U := by linarith
    have hUeq : inverseCutoffHeight (j+1) eta = U^(j+2) := by
      unfold inverseCutoffHeight
      dsimp only [U,κ,H]
      congr 1
      field_simp
    rw [hUeq]
    have hu2pow : U^2 ≤ U^(j+2) := pow_le_pow_right₀ hu (by omega)
    by_cases hLarge : 100*(1+(H : ℝ)) < κ*T
    · have hlabel (a : ℤ) (ha : a ∈ s) : ∃ b : ℤ, 1 ≤ b ∧ b ≤ H ∧
          (T : ℝ)^(j+1)*distanceToInteger ((b : ℝ)*((a : ℝ)*x)) ≤ (H : ℝ) := by
        obtain ⟨b,hb,hb₁,hb₂⟩ := ih ((a : ℝ)*x) (by positivity : 0 < eta/2) (by linarith) (mem_filter.mp ha).2
        exact ⟨b,hb,by exact_mod_cast hb₁.trans hHb,hb₂.trans hHb⟩
      let label (a : ℤ) := if ha : a ∈ s then Classical.choose (hlabel a ha) else 1
      have hl (a : ℤ) (ha : a ∈ s) : 1 ≤ label a ∧ label a ≤ H ∧
          (T : ℝ)^(j+1)*distanceToInteger ((label a : ℝ)*((a : ℝ)*x)) ≤ (H : ℝ) := by
        simpa [label,ha] using Classical.choose_spec (hlabel a ha)
      obtain ⟨b,hb,hbc⟩ := some_many_equal_labels (zero_lt_one.trans_le hH) label
        (fun a ha => ⟨(hl a ha).1,(hl a ha).2.1⟩)
      have hb₁ := (mem_Icc.mp hb).1
      have hb₂ : (b : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hb).2
      have hbp : 0 < (b : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hb₁)
      let s₀ := s.filter fun a => label a = b
      let ε := (H : ℝ)/(T : ℝ)^(j+1)
      have hε : 0 ≤ ε := by dsimp [ε]; positivity
      have hTε : (T : ℝ)*ε ≤ H := by
        unfold ε
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (pow_pos hTr _)).mpr
        have ht' : (T : ℝ) ≤ (T : ℝ)^(j+1) := by simpa using (pow_le_pow_right₀ hT₁ (show 1 ≤ j+1 by omega))
        nlinarith only [mul_le_mul_of_nonneg_right ht' hHp.le]
      have hs : κ*T ≤ (s₀.card : ℝ) := by
        apply le_trans _ hbc
        have hden : eta*(T : ℝ) ≤ (s.card : ℝ) := dense_cutoff_level hT heta h
        dsimp [κ]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hden hHp.le
      have hbox (a : ℤ) (ha : a ∈ s₀) : |(a : ℝ)| ≤ T := by
        have ha' := mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1
        exact_mod_cast abs_le.mpr ha'
      have hnear (a : ℤ) (ha : a ∈ s₀) : distanceToInteger ((a : ℝ)*((b : ℝ)*x)) ≤ ε := by
        obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
        have he := (hl a ha₁).2.2
        rw [ha₂, mul_comm ((T : ℝ)^(j+1)), ← le_div_iff₀ (pow_pos hTr _)] at he
        simpa only [mul_left_comm] using he
      obtain ⟨c,hc₁,hc₂,hc₃⟩ := many_multiples_small_denominator hHr hk hε hTε hLarge hs hbox hnear
      have hcp : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc₁)
      have hDom : (4/κ)*(H : ℝ) ≤ U := by
        dsimp only [U]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hk.le
      refine ⟨c*b,one_le_mul_of_one_le_of_one_le hc₁ hb₁, ?_, ?_⟩
      · rw [Int.cast_mul]
        exact ((mul_le_mul hc₂ hb₂ hbp.le (by positivity)).trans hDom).trans (by
          simpa using pow_le_pow_right₀ hu (show 1 ≤ j+2 by omega))
      · rw [Int.cast_mul,mul_assoc]
        apply le_trans _ hu2pow
        have hscaled := mul_le_mul_of_nonneg_left hc₃ (pow_nonneg hTr.le (j+2))
        have hcancel : (T : ℝ)^(j+2)*(16*(1+(H : ℝ))*(c : ℝ)*ε/(κ*T)) =
            16*(1+(H : ℝ))*(c : ℝ)*(H : ℝ)/κ := by
          dsimp only [ε]
          rw [pow_succ (T : ℝ) (j+1)]
          field_simp
        rw [hcancel] at hscaled
        refine hscaled.trans ?_
        have hfactor : 16*(1+(H : ℝ))*(H : ℝ)/κ ≤ 16*(1+(H : ℝ))^2/κ := by
          apply div_le_div_of_nonneg_right _ hk.le
          nlinarith
        have hcompare : 16*(1+(H : ℝ))*(c : ℝ)*(H : ℝ)/κ ≤ (4/κ)*(16*(1+(H : ℝ))^2/κ) := by
          rw [show 16*(1+(H : ℝ))*(c : ℝ)*(H : ℝ)/κ = (c : ℝ)*(16*(1+(H : ℝ))*(H : ℝ)/κ) by ring]
          exact mul_le_mul hc₂ hfactor (by positivity) (by positivity)
        apply hcompare.trans
        dsimp only [U]
        have hbase : 0 ≤ ((1+(H : ℝ))/κ)^2 := sq_nonneg _
        calc
          _ = 64*((1+(H : ℝ))/κ)^2 := by ring
          _ ≤ 40000*((1+(H : ℝ))/κ)^2 := by gcongr; norm_num
          _ = _ := by ring
    · have hsmall : (T : ℝ) ≤ U := (le_div_iff₀ hk).mpr (by linarith [mul_comm κ (T : ℝ)])
      refine ⟨1,le_rfl,by simpa using one_le_pow₀ hu (n := j+2), ?_⟩
      have hd : distanceToInteger x ≤ 1 := (abs_sub_round x).trans (by norm_num)
      simp only [Int.cast_one,one_mul]
      calc
        _ ≤ (T : ℝ)^(j+2) := mul_le_of_le_one_right (pow_nonneg hTr.le _) hd
        _ ≤ _ := pow_le_pow_left₀ hTr.le hsmall _

theorem inverseCutoffHeight_nonneg (j : ℕ) {eta : ℝ} (heta : 0 < eta) :
    0 ≤ inverseCutoffHeight j eta := by
  cases j <;> simp only [inverseCutoffHeight] <;> positivity

/-- For a fixed number of differences the inverse height grows polynomially in the inverse density. -/
theorem inverseCutoffHeight_polynomial (j : ℕ) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∀ eta : ℝ, 0 < eta → eta ≤ 1 → inverseCutoffHeight j eta ≤ C*eta⁻¹^n := by
  induction j with
  | zero => exact ⟨1,1,le_rfl,by simp [inverseCutoffHeight]⟩
  | succ j ih =>
    obtain ⟨C,n,hC,hprev⟩ := ih
    let B : ℝ := C*2^n+1
    have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg (zero_le_one.trans hC) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]
    have hconst : 1 ≤ 200*(B+1)*B := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)) hB
    refine ⟨(200*(B+1)*B)^(j+2), (2*n+1)*(j+2), one_le_pow₀ hconst, ?_⟩
    intro eta heta heta₁
    let z := eta⁻¹
    have hz : 1 ≤ z := (one_le_inv₀ heta).mpr heta₁
    have hzpow : 1 ≤ z^n := one_le_pow₀ hz
    have hp := hprev (eta/2) (by positivity) (by linarith)
    have hp' : inverseCutoffHeight j (eta/2) ≤ C*2^n*z^n := by
      rw [show (eta/2)⁻¹ = 2*z by dsimp [z]; field_simp, mul_pow, ← mul_assoc] at hp
      exact hp
    let H : ℕ := max 1 ⌈inverseCutoffHeight j (eta/2)⌉₊
    have hh : (H : ℝ) ≤ B*z^n := by
      dsimp only [H]
      rw [Nat.cast_max, max_le_iff, Nat.cast_one]
      exact ⟨one_le_mul_of_one_le_of_one_le hB hzpow,
        (Nat.ceil_lt_add_one (inverseCutoffHeight_nonneg j (by positivity : 0 < eta/2))).le.trans (by
          dsimp [B]
          linarith only [hp',hzpow])⟩
    have hplus : 1+(H : ℝ) ≤ (B+1)*z^n := by linarith only [hh,hzpow]
    change (200*(1+(H : ℝ))*(H : ℝ)/eta)^(j+2) ≤ _
    have hbase : 200*(1+(H : ℝ))*(H : ℝ)/eta ≤ (200*(B+1)*B)*z^(2*n+1) := by
      calc
        _ = 200*((1+(H : ℝ))*(H : ℝ))*z := by dsimp [z]; ring
        _ ≤ 200*((B+1)*z^n*(B*z^n))*z := by
          gcongr
        _ = _ := by rw [pow_succ, two_mul, pow_add]; ring
    exact (pow_le_pow_left₀ (by positivity) hbase _).trans_eq (by rw [mul_pow, ← pow_mul])

theorem scalarInverse (j : ℕ) : ∃ C : ℝ, ∃ n : ℕ, 1 ≤ C ∧
    ∀ (T : ℕ), 0 < T → ∀ (x eta : ℝ), 0 < eta → eta ≤ 1 → eta ≤ cutoffAverage T j x →
      ∃ a : ℤ, 1 ≤ a ∧ max (a : ℝ) ((T : ℝ)^(j+1)*distanceToInteger ((a : ℝ)*x)) ≤ C*eta⁻¹^n := by
  obtain ⟨C,n,hC,h⟩ := inverseCutoffHeight_polynomial j
  refine ⟨C,n,hC,?_⟩
  intro T hT x eta heta heta₁ hAvg
  obtain ⟨a,ha,ha₁,ha₂⟩ := cutoffAverage_inverse T j hT x heta heta₁ hAvg
  exact ⟨a,ha,(max_le ha₁ ha₂).trans (h eta heta heta₁)⟩

end NilpotentActions
end
