module

public import Nilpotent.Statements

/-!
# Dyadic signs
-/

@[expose] public section

section
namespace NilpotentActions

section GridAddress

variable (γ : ℤ) (t : ℤ)

/-- An integer is uniquely specified by its cell index and its offset. -/
def gridAddress (ht : 0 < t) : ℤ ≃ ℤ × Set.Ico (0 : ℤ) t where
  toFun x := ((x - γ) / t, ⟨(x - γ) % t, Int.emod_nonneg _ ht.ne',
    Int.emod_lt_of_pos _ ht⟩)
  invFun p := γ + p.1 * t + p.2
  left_inv x := by
    dsimp
    have h := Int.emod_add_ediv_mul (x - γ) t
    linarith only [h]
  right_inv p := by
    obtain ⟨i, r, hr⟩ := p
    have hr0 : 0 ≤ r := hr.1
    have hrt : r < t := hr.2
    ext
    · change (γ + i * t + r - γ) / t = i
      rw [show γ + i * t + r - γ = r + i * t by ring, Int.add_mul_ediv_right _ _ ht.ne']
      simp [Int.ediv_eq_zero_of_lt hr0 hrt]
    · change (γ + i * t + r - γ) % t = r
      rw [show γ + i * t + r - γ = r + i * t by ring, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt hr0 hrt

theorem gridAddress_left_of_origin (ht : 0 < t) :
    (gridAddress γ t ht (γ - 1)).1 = -1 := by
  change (γ - 1 - γ) / t = -1
  rw [show γ - 1 - γ = -1 by ring, Int.neg_one_ediv, Int.sign_eq_one_of_pos ht]

theorem gridAddress_right_endpoint (ht : 0 < t) (i : ℤ) :
    gridAddress γ t ht (γ + (i+1)*t) = (i+1, ⟨0, le_rfl, ht⟩) := by
  apply (gridAddress γ t ht).symm.injective
  rw [Equiv.symm_apply_apply]
  change γ + (i+1)*t = γ + (i+1)*t + 0
  rw [add_zero]

/-- A coarse interval of length m*s is the union of m consecutive children. -/
theorem mem_coarse_iff_child {s m : ℤ} (hs : 0 < s) (i x : ℤ) :
    x ∈ Set.Ico (γ + i * (m*s)) (γ + (i+1) * (m*s)) ↔
      ∃ j ∈ Set.Ico (0 : ℤ) m,
        x ∈ Set.Ico (γ + (i*m+j)*s) (γ + (i*m+j+1)*s) := by
  constructor
  · intro hx
    let u := x - (γ + i*(m*s))
    have hu : 0 ≤ u := sub_nonneg.mpr hx.1
    have hu' : u < m*s := by
      have := hx.2
      dsimp [u]
      linarith
    let j := u / s
    let v := u % s
    have hv : 0 ≤ v := Int.emod_nonneg _ hs.ne'
    have hv' : v < s := Int.emod_lt_of_pos _ hs
    have huv : v + j*s = u := Int.emod_add_ediv_mul _ _
    have hj : 0 ≤ j := Int.ediv_nonneg hu hs.le
    have hj' : j < m := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_right hh hs.le
      linarith
    refine ⟨j, ⟨hj, hj'⟩, ?_, ?_⟩
    · change γ + (i*m+j)*s ≤ x
      dsimp [u] at huv
      linarith
    · change x < γ + (i*m+j+1)*s
      dsimp [u] at huv
      linarith
  · rintro ⟨j, hj, hx⟩
    have hj' : j + 1 ≤ m := by
      have := hj.2
      omega
    have hlow := mul_nonneg hj.1 hs.le
    have hhigh := mul_le_mul_of_nonneg_right hj' hs.le
    have hx₁ := hx.1
    have hx₂ := hx.2
    change γ + (i*m+j)*s ≤ x at hx₁
    change x < γ + (i*m+j+1)*s at hx₂
    exact ⟨by linarith, by linarith⟩

end GridAddress

theorem scale_succ_mul {L kmax k : ℕ} (hk : k < kmax) :
    scale L kmax k = L * scale L kmax (k+1) := by
  unfold scale
  rw [show kmax + 1 - k = kmax + 1 - (k + 1) + 1 by omega, pow_succ']

end NilpotentActions
end

noncomputable section
open Finset Set
namespace NilpotentActions

def realDyadicSign (d : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) 1 then ∏ r ∈ range d, (-1 : ℝ)^⌊(2 : ℝ)^(r+1)*x⌋₊ else 0

theorem realDyadicSign_sample {d t i : ℕ} (ht : 0 < t) (hi : i < t) :
    (realDyadicSign d ((i : ℝ)/t) : ℂ) = sign d t i := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hx : (i : ℝ)/t ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one htr).2 (by exact_mod_cast hi)⟩
  rw [realDyadicSign, ite_eq_left hx, sign]
  push_cast
  apply prod_congr rfl
  intro r _
  have he : (2 : ℝ)^(r+1)*((i : ℝ)/t) = ((2^(r+1)*i : ℕ) : ℝ)/t := by
    push_cast
    ring
  rw [he, Nat.floor_div_natCast, Nat.floor_natCast]

theorem realDyadicSign_constant_on_cell {d t i : ℕ} (ht : 0 < t) (hi : i < t)
    (hd : 2^d ∣ t) {x : ℝ} (hx : x ∈ Ico ((i : ℝ)/t) (((i : ℝ)+1)/t)) :
    (realDyadicSign d x : ℂ) = sign d t i := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hx₀ : 0 ≤ x := (div_nonneg (by positivity) htr.le).trans hx.1
  have hxt : x < 1 := hx.2.trans_le ((div_le_one htr).2 (by exact_mod_cast Nat.succ_le_of_lt hi))
  rw [realDyadicSign, ite_eq_left (show x ∈ Ico (0 : ℝ) 1 from ⟨hx₀,hxt⟩), sign]
  push_cast
  apply prod_congr rfl
  intro r hr
  let m : ℕ := 2^(r+1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨s, hs⟩ := (pow_dvd_pow 2 (mem_range.mp hr)).trans hd
  change t = m*s at hs
  have hsp : 0 < s := Nat.pos_of_ne_zero (fun h => by simp [h] at hs; omega)
  have hsr : (0 : ℝ) < s := by exact_mod_cast hsp
  have hcast : (t : ℝ) = (m : ℝ)*s := by exact_mod_cast hs
  have hl : (i : ℝ)/s ≤ (m : ℝ)*x := by
    have he : (m : ℝ)*((i : ℝ)/t) = (i : ℝ)/s := by rw [hcast]; field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left hx.1 hmr.le
  have hu : (m : ℝ)*x < ((i : ℝ)+1)/s := by
    have he : (m : ℝ)*(((i : ℝ)+1)/t) = ((i : ℝ)+1)/s := by rw [hcast]; field_simp
    rw [← he]
    exact mul_lt_mul_of_pos_left hx.2 hmr
  have hfloor : ⌊(m : ℝ)*x⌋₊ = i/s := by
    apply (Nat.floor_eq_iff (mul_nonneg hmr.le hx₀)).2
    have hld : (i / s)*s ≤ i := Nat.div_mul_le_self _ _
    have hud : i+1 ≤ (i/s+1)*s := by
      have h := Nat.mod_add_div i s
      have hrem := Nat.mod_lt i hsp
      rw [Nat.add_mul, one_mul, Nat.mul_comm (i/s)]
      omega
    have hld' : ((i/s : ℕ) : ℝ)*s ≤ i := by exact_mod_cast hld
    have hud' : (i : ℝ)+1 ≤ (((i/s : ℕ) : ℝ)+1)*s := by exact_mod_cast hud
    exact ⟨((le_div_iff₀ hsr).2 hld').trans hl, hu.trans_le ((div_le_iff₀ hsr).2 hud')⟩
  have hdv : m*i/t = i/s := by rw [hs, Nat.mul_div_mul_left _ _ hm]
  have hreal : (m : ℝ) = (2 : ℝ)^(r+1) := by simp [m]
  rw [← hreal, ← show m = 2^(r+1) from rfl, hfloor, hdv]

/-- Adding the coarsest binary digit gives the difference of the two half-scale signs. -/
theorem realDyadicSign_succ (d : ℕ) (x : ℝ) :
    realDyadicSign (d+1) x = realDyadicSign d (2*x) - realDyadicSign d (2*x-1) := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [realDyadicSign, ite_eq_left hx, prod_range_succ']
    by_cases hhalf : x < 1/2
    · have hleft : 2*x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have hright : 2*x-1 ∉ Ico (0 : ℝ) 1 := fun h => by linarith [h.1]
      have hfloor : ⌊2*x⌋₊ = 0 := (Nat.floor_eq_iff hleft.1).2 (by simpa using hleft)
      rw [realDyadicSign, ite_eq_left hleft, realDyadicSign, ite_eq_right hright, sub_zero]
      simp only [zero_add, pow_one, hfloor, pow_zero, mul_one]
      apply prod_congr rfl
      intro r _
      rw [show (2 : ℝ)^(r+1+1)*x = 2^(r+1)*(2*x) by rw [pow_succ]; ring]
    · have hleft : 2*x ∉ Ico (0 : ℝ) 1 := fun h => by linarith [h.2]
      have hright : 2*x-1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      have hfloor : ⌊2*x⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [hright.1])).2 (by
        norm_num
        exact ⟨by linarith [hright.1], by linarith [hright.2]⟩)
      rw [realDyadicSign, ite_eq_right hleft, realDyadicSign, ite_eq_left hright, zero_sub]
      simp only [zero_add, pow_one, hfloor, mul_neg_one]
      congr 1
      apply prod_congr rfl
      intro r _
      let k : ℕ := 2^(r+1)
      have hk : (k : ℝ) = (2 : ℝ)^(r+1) := by simp [k]
      have he : (2 : ℝ)^(r+1+1)*x = (2 : ℝ)^(r+1)*(2*x-1)+(k : ℝ) := by
        rw [pow_succ, hk]
        ring
      rw [he, Nat.floor_add_natCast (mul_nonneg (by positivity) hright.1), pow_add]
      have hk₁ : (-1 : ℝ)^k = 1 := by
        dsimp [k]
        rw [pow_succ, Nat.mul_comm, pow_mul]
        norm_num
      rw [hk₁, mul_one]
  · have hleft : 2*x ∉ Ico (0 : ℝ) 1 := by
      intro h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have hright : 2*x-1 ∉ Ico (0 : ℝ) 1 := by
      intro h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [realDyadicSign, ite_eq_right hx, ite_eq_right hleft, ite_eq_right hright, sub_self]

/-- The sign on a dyadic cell is the product of the signs of the binary choices for its start. -/
def dyadicPieces : ℕ → List (ℝ × ℝ)
  | 0 => [(0,1)]
  | d+1 => (dyadicPieces d).map (fun p => (p.1/2, p.2)) ++
      (dyadicPieces d).map (fun p => ((p.1+1)/2, -p.2))

def dyadicWidth : ℕ → ℝ
  | 0 => 1
  | d+1 => dyadicWidth d / 2

theorem dyadicWidth_eq (d : ℕ) : dyadicWidth d = ((2 : ℝ)^d)⁻¹ := by
  induction d with
  | zero => simp [dyadicWidth]
  | succ d ih => rw [dyadicWidth, ih, pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]

theorem realDyadicSign_eq_piece_sum (d : ℕ) (x : ℝ) :
    realDyadicSign d x = ((dyadicPieces d).map fun p =>
      if x ∈ Ico p.1 (p.1+dyadicWidth d) then p.2 else 0).sum := by
  induction d generalizing x with
  | zero => simp [realDyadicSign, dyadicPieces, dyadicWidth]
  | succ d ih =>
    rw [realDyadicSign_succ, ih (2*x), ih (2*x-1), sub_eq_add_neg]
    simp only [dyadicPieces, dyadicWidth, List.map_append, List.sum_append, List.map_map]
    have hleft (p : ℝ × ℝ) :
        (if 2*x ∈ Ico p.1 (p.1+dyadicWidth d) then p.2 else 0) =
          (if x ∈ Ico (p.1/2) (p.1/2+dyadicWidth d/2) then p.2 else 0) := by
      have hiff : 2*x ∈ Ico p.1 (p.1+dyadicWidth d) ↔
          x ∈ Ico (p.1/2) (p.1/2+dyadicWidth d/2) := by
        simp only [Set.mem_Ico]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [hiff]
    have hright (p : ℝ × ℝ) :
        -(if 2*x-1 ∈ Ico p.1 (p.1+dyadicWidth d) then p.2 else 0) =
          (if x ∈ Ico ((p.1+1)/2) ((p.1+1)/2+dyadicWidth d/2) then -p.2 else 0) := by
      have hiff : 2*x-1 ∈ Ico p.1 (p.1+dyadicWidth d) ↔
          x ∈ Ico ((p.1+1)/2) ((p.1+1)/2+dyadicWidth d/2) := by
        simp only [Set.mem_Ico]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [hiff]
      split <;> simp
    have hmap : -((dyadicPieces d).map (fun p =>
        if 2*x-1 ∈ Ico p.1 (p.1+dyadicWidth d) then p.2 else 0)).sum =
        ((dyadicPieces d).map (fun p =>
          -(if 2*x-1 ∈ Ico p.1 (p.1+dyadicWidth d) then p.2 else 0))).sum := by
      induction dyadicPieces d <;> simp_all [add_comm]
    rw [hmap]
    simp_rw [hleft, hright]
    rfl

example : List.map (sign 2 4) [0,1,2,3] = [1,-1,-1,1] := by
  norm_num [sign, prod_range_succ]

end NilpotentActions
end
