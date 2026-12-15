module

public import Nilpotent.Arithmetic.Denominators
public import Nilpotent.Averages.DyadicSigns
public import Nilpotent.Groups.Coordinates

/-!
# Test forms
-/

@[expose] public section

noncomputable section
open Finset
namespace NilpotentActions

variable {ν : Type}

/-- A form evaluated on a common finite set of vertical coordinates. -/
def wideForm (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P H S : Kernel ν) : ℂ :=
  form ({ A with vertical := fun _ => V } : Geometry ν) 0 t a P H S

theorem form_eq_wideForm (A : Geometry ν) (D t : ℕ) (a : Origins) (P H S : Kernel ν) :
    form A D t a P H S = wideForm A (A.vertical D) t a P H S := rfl

theorem wideForm_congr_vertical {A : Geometry ν} {V W : Finset ν} {t : ℕ} {a : Origins}
    {P H S : Kernel ν} (hVW : V ⊆ W) (hP : ∀ x z u, u ∉ V → P x z u = 0) :
    wideForm A V t a P H S = wideForm A W t a P H S := by
  classical
  unfold wideForm form
  congr 1
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  exact sum_subset hVW fun u _ hu => by simp [hP _ _ u hu]

theorem form_eq_wideForm_of_inBox {A : Geometry ν} {D t : ℕ} {a : Origins} {P H S : Kernel ν}
    {V : Finset ν} (hP : InBox A D P) (hV : A.vertical D ⊆ V) :
    form A D t a P H S = wideForm A V t a P H S := by
  rw [form_eq_wideForm]
  exact wideForm_congr_vertical hV fun x z u hu => by
    by_contra h
    exact hu ((hP x z u).2 h).2.2

theorem wideForm_add_left (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P P' H S : Kernel ν) :
    wideForm A V t a (P+P') H S = wideForm A V t a P H S+wideForm A V t a P' H S := by
  simp only [wideForm, form, Pi.add_apply, star_add, add_mul, sum_add_distrib, mul_add]

theorem wideForm_add_middle (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P H H' S : Kernel ν) :
    wideForm A V t a P (H+H') S = wideForm A V t a P H S+wideForm A V t a P H' S := by
  simp only [wideForm, form, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem wideForm_add_right (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P H S S' : Kernel ν) :
    wideForm A V t a P H (S+S') = wideForm A V t a P H S+wideForm A V t a P H S' := by
  simp only [wideForm, form, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem wideForm_sub_left (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P P' H S : Kernel ν) :
    wideForm A V t a (P-P') H S = wideForm A V t a P H S-wideForm A V t a P' H S := by
  simp only [wideForm, form, Pi.sub_apply, star_sub, sub_mul, sum_sub_distrib, mul_sub]

theorem wideForm_sub_middle (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P H H' S : Kernel ν) :
    wideForm A V t a P (H-H') S = wideForm A V t a P H S-wideForm A V t a P H' S := by
  simp only [wideForm, form, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem wideForm_sub_right (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (P H S S' : Kernel ν) :
    wideForm A V t a P H (S-S') = wideForm A V t a P H S-wideForm A V t a P H S' := by
  simp only [wideForm, form, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem wideForm_smul_left (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins) (c : ℂ) (P H S : Kernel ν) :
    wideForm A V t a (c • P) H S = star c * wideForm A V t a P H S := by
  unfold wideForm form
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  rw [mul_left_comm (star c)]
  simp_rw [mul_sum]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun u _ => ?_
  ring

theorem form_nonzero_has_coordinates {A : Geometry ν} {D t : ℕ} {a : Origins} {P H S : Kernel ν}
    (hP : InBox A D P) (hH : InBox A D H) (hn : form A D t a P H S ≠ 0) :
    ∃ i j l : ℕ, i < t ∧ j < t ∧ l < t ∧
      |a.1+(i : ℤ)| ≤ D ∧ |a.2.1+(j : ℤ)| ≤ D ∧ |a.2.2+(l : ℤ)| ≤ D := by
  by_contra! h
  apply hn
  unfold form
  rw [sum_eq_zero, mul_zero]
  intro i hi
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro l hl
  apply sum_eq_zero
  intro u _
  let x := a.1+(i : ℤ)
  let y := a.2.1+(j : ℤ)
  let z := a.2.2+(l : ℤ)
  by_cases hp : P x z u = 0
  · simp [x,z] at hp
    simp [hp]
  by_cases hh : H x y u = 0
  · simp [x,y] at hh
    simp [hh]
  have hp' := (hP x z u).2 hp
  have hh' := (hH x y u).2 hh
  exact (not_lt_of_ge hp'.2.1 (h i j l (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hl) hp'.1 hh'.2.1)).elim

private theorem gridIndex_bound {v gamma : ℤ} {t i D : ℕ} (ht : 0 < t) (hi : i < t)
    (h : |gamma+v*(t : ℤ)+(i : ℤ)| ≤ D) : |v| ≤ (D : ℤ)+|gamma|+t := by
  have hi' : |(i : ℤ)| ≤ (t : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hi.le
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hP : |v| ≤ |v| * (t : ℤ) := by simpa using mul_le_mul_of_nonneg_left ht' (abs_nonneg v)
  have he : v*(t : ℤ) = (gamma+v*t+i)-gamma-i := by ring
  calc
    _ ≤ |v| * (t : ℤ) := hP
    _ = |v*(t : ℤ)| := by rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    _ ≤ _ := by
      rw [he]
      have h₁ : |gamma+v*(t : ℤ)+(i : ℤ)-gamma-(i : ℤ)| ≤
          |gamma+v*(t : ℤ)+(i : ℤ)-gamma|+|(i : ℤ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (gamma+v*(t : ℤ)+(i : ℤ)-gamma) (-(i : ℤ))
      have h₂ : |gamma+v*(t : ℤ)+(i : ℤ)-gamma| ≤ |gamma+v*(t : ℤ)+(i : ℤ)|+|gamma| := by
        simpa [sub_eq_add_neg] using abs_add_le (gamma+v*(t : ℤ)+(i : ℤ)) (-gamma)
      omega

def finiteTriples (D L kmax : ℕ) (gamma : Origins) : Finset Triple :=
  let K := D + gamma.1.natAbs + gamma.2.1.natAbs + gamma.2.2.natAbs +
    ∑ k ∈ range (kmax+1), scale L kmax k
  let I : Finset ℤ := Icc (-(K : ℤ)) K
  (range (kmax+1)) ×ˢ (I ×ˢ (I ×ˢ I))

theorem mem_finiteTriples_of_nonzero {A : Geometry ν} {D L kmax C₀ : ℕ} {gamma : Origins}
    {P H S : Kernel ν} (hL : 0 < L) (hP : InBox A D P) (hH : InBox A D H) {h : Triple}
    (ha : Allowed L kmax C₀ gamma h)
    (hne : form A D (scale L kmax h.1) (grid gamma (scale L kmax h.1) h) P H S ≠ 0) :
    h ∈ finiteTriples D L kmax gamma := by
  let t := scale L kmax h.1
  let K := D + gamma.1.natAbs + gamma.2.1.natAbs + gamma.2.2.natAbs +
    ∑ k ∈ range (kmax+1), scale L kmax k
  have ht : 0 < t := pow_pos hL _
  have hk : h.1 ∈ range (kmax+1) := mem_range.mpr (Nat.lt_succ_of_le ha.1)
  have hts : t ≤ ∑ k ∈ range (kmax+1), scale L kmax k :=
    single_le_sum (f := fun k => scale L kmax k) (fun _ _ => Nat.zero_le _) hk
  obtain ⟨i,j,l,hi,hj,hl,hx,hy,hz⟩ := form_nonzero_has_coordinates hP hH hne
  have x₁ := gridIndex_bound ht hi hx
  have y₁ := gridIndex_bound ht hj hy
  have z₁ := gridIndex_bound ht hl hz
  have hKb (x : ℤ) (hx : x = gamma.1 ∨ x = gamma.2.1 ∨ x = gamma.2.2) :
      (D : ℤ)+|x|+(t : ℤ) ≤ K := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show D+x.natAbs+t ≤ K by
      unfold K
      rcases hx with rfl | rfl | rfl <;> omega)
  unfold finiteTriples
  simp only [mem_product,mem_Icc,← abs_le]
  exact ⟨hk,x₁.trans (hKb _ (Or.inl rfl)), y₁.trans (hKb _ (Or.inr (Or.inl rfl))),
    z₁.trans (hKb _ (Or.inr (Or.inr rfl)))⟩

def completeAllowed (D L kmax C₀ : ℕ) (gamma : Origins) : Finset Triple := by
  classical
  exact (finiteTriples D L kmax gamma).filter (Allowed L kmax C₀ gamma)

theorem costLE_iff_complete {A : Geometry ν} {D L kmax C₀ : ℕ} {P S : Kernel ν}
    {H : ℕ → Kernel ν} {b : ℝ} (hL : 0 < L) (hP : InBox A D P)
    (hH : ∀ k ≤ kmax, InBox A D (H k)) : CostLE A D L kmax C₀ P S H b ↔
      ∀ gamma : Origins, (∑ h ∈ completeAllowed D L kmax C₀ gamma,
        ‖form A D (scale L kmax h.1) (grid gamma (scale L kmax h.1) h) P (H h.1) S‖) ≤ b := by
  classical
  constructor
  · intro h gamma
    exact h gamma _ fun h hh => (mem_filter.mp hh).2
  · intro h gamma R hR
    let C := completeAllowed D L kmax C₀ gamma
    let q (k : Triple) := ‖form A D (scale L kmax k.1) (grid gamma (scale L kmax k.1) k) P (H k.1) S‖
    have hz (k : Triple) (hk : k ∈ R) (hn : k ∉ C) : q k = 0 := by
      apply norm_eq_zero.mpr
      by_contra hne
      have ha := hR k hk
      exact hn (mem_filter.mpr ⟨mem_finiteTriples_of_nonzero hL hP (hH k.1 ha.1) ha hne,ha⟩)
    change (∑ k ∈ R, q k) ≤ b
    calc
      _ = ∑ k ∈ R ∩ C, q k := (sum_subset inter_subset_left (fun k hk hnk => hz k hk
        (fun h => hnk (mem_inter.mpr ⟨hk,h⟩)))).symm
      _ ≤ ∑ k ∈ C, q k := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := h gamma

def incidenceBox (A : Geometry ν) (D : ℕ) : Finset (ℤ × ℤ × ν) :=
  let I := Icc (-(D : ℤ)) (D : ℤ)
  I ×ˢ (I ×ˢ A.vertical D)

theorem mask_inter_incidenceBox [DecidableEq ν] {A : Geometry ν} {D : ℕ}
    (E : Finset (ℤ × ℤ × ν)) {H : Kernel ν} (hH : InBox A D H) :
    mask (E ∩ incidenceBox A D) H = mask E H := by
  funext x y u
  by_cases h : H x y u = 0
  · simp [mask,h]
  · have ⟨hx,hy,hu⟩ := (hH x y u).2 h
    have he : (x,y,u) ∈ incidenceBox A D := by
      simp [incidenceBox,mem_product,mem_Icc, ← abs_le, hx,hy,hu]
    simp [mask, he]

theorem ceil_radius_cost {D : ℝ} (hD : 1 ≤ D) (q : ℕ) :
    D ≤ (⌈D⌉₊ : ℝ) ∧ (⌈D⌉₊ : ℝ)^q ≤ (2 : ℝ)^q*D^q := by
  refine ⟨Nat.le_ceil _,?_⟩
  have h := Nat.ceil_lt_add_one (zero_le_one.trans hD)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

def allowedFamilyIndices (C₀ t : ℕ) (gamma : Origins) : Finset ℤ :=
  let a := ((gamma.1+gamma.2.1+gamma.2.2 : ℤ) : ℝ)/(t : ℝ)
  Icc ⌈-(C₀ : ℝ)-a⌉ ⌊(C₀ : ℝ)-a⌋

theorem mem_allowedFamilyIndices {C₀ t : ℕ} (ht : 0 < t) (gamma : Origins) (q : ℤ) :
    q ∈ allowedFamilyIndices C₀ t gamma ↔
      |gamma.1+gamma.2.1+gamma.2.2+(t : ℤ)*q| ≤ (C₀ : ℤ)*t := by
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  let s : ℤ := gamma.1+gamma.2.1+gamma.2.2
  change q ∈ Icc ⌈-(C₀ : ℝ)-(s : ℝ)/t⌉ ⌊(C₀ : ℝ)-(s : ℝ)/t⌋ ↔ |s+(t : ℤ)*q| ≤ (C₀ : ℤ)*t
  rw [mem_Icc,Int.ceil_le,Int.le_floor]
  have hcast : |s+(t : ℤ)*q| ≤ (C₀ : ℤ)*t ↔ |(s : ℝ)+(t : ℝ)*q| ≤ (C₀ : ℝ)*t := by exact_mod_cast Iff.rfl
  rw [hcast,abs_le]
  constructor
  · rintro ⟨hl,hr⟩
    have h₁ : -(C₀ : ℝ) ≤ (q : ℝ)+(s : ℝ)/t := by linarith
    have h₂ : (q : ℝ)+(s : ℝ)/t ≤ C₀ := by linarith
    constructor
    · have h := mul_le_mul_of_nonneg_right h₁ htr.le
      rw [add_mul,div_mul_cancel₀ _ htr.ne'] at h
      linarith
    · have h := mul_le_mul_of_nonneg_right h₂ htr.le
      rw [add_mul,div_mul_cancel₀ _ htr.ne'] at h
      linarith
  · rintro ⟨hl,hr⟩
    have hl' : -(C₀ : ℝ) ≤ ((s : ℝ)+(t : ℝ)*q)/(t : ℝ) :=
      (le_div_iff₀ htr).mpr (by linarith)
    have hr' : ((s : ℝ)+(t : ℝ)*q)/(t : ℝ) ≤ (C₀ : ℝ) :=
      (div_le_iff₀ htr).mpr hr
    rw [add_div, mul_div_cancel_left₀ _ htr.ne'] at hl' hr'
    constructor <;> linarith

theorem allowedFamilyIndices_card (C₀ t : ℕ) (gamma : Origins) :
    (allowedFamilyIndices C₀ t gamma).card ≤ 2*C₀+1 := by
  let a := ((gamma.1+gamma.2.1+gamma.2.2 : ℤ) : ℝ)/(t : ℝ)
  have h := card_int_le_of_interval (s := allowedFamilyIndices C₀ t gamma)
    (a := -(C₀ : ℝ)-a) (b := (C₀ : ℝ)-a) (by linarith [Nat.cast_nonneg (α := ℝ) C₀]) (by
      intro q hq
      change q ∈ Icc ⌈-(C₀ : ℝ)-a⌉ ⌊(C₀ : ℝ)-a⌋ at hq
      rw [mem_Icc, Int.ceil_le, Int.le_floor] at hq
      exact hq)
  have he : ((allowedFamilyIndices C₀ t gamma).card : ℝ) ≤ ((2*C₀+1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast he

theorem allowedFamilyIndices_nonempty {C₀ : ℕ} (hC : 1 ≤ C₀) (t : ℕ) (gamma : Origins) :
    (allowedFamilyIndices C₀ t gamma).Nonempty := by
  let a := ((gamma.1+gamma.2.1+gamma.2.2 : ℤ) : ℝ)/(t : ℝ)
  refine ⟨round (-a), ?_⟩
  change round (-a) ∈ Icc ⌈-(C₀ : ℝ)-a⌉ ⌊(C₀ : ℝ)-a⌋
  rw [mem_Icc, Int.ceil_le, Int.le_floor]
  have h := abs_le.mp (abs_sub_round (-a))
  have hC' : 1 ≤ (C₀ : ℝ) := by exact_mod_cast hC
  constructor <;> linarith

theorem allowed_iff_family {L kmax C₀ : ℕ} (hL : 0 < L) (gamma : Origins) (p : Triple) :
    Allowed L kmax C₀ gamma p ↔ p.1 ≤ kmax ∧
      p.2.1+p.2.2.1+p.2.2.2 ∈ allowedFamilyIndices C₀ (scale L kmax p.1) gamma := by
  unfold Allowed
  dsimp only
  have ht : 0 < scale L kmax p.1 := pow_pos hL _
  rw [mem_allowedFamilyIndices ht]
  have he : (grid gamma (scale L kmax p.1) p).1+(grid gamma (scale L kmax p.1) p).2.1+
      (grid gamma (scale L kmax p.1) p).2.2 =
        gamma.1+gamma.2.1+gamma.2.2+(scale L kmax p.1 : ℤ)*(p.2.1+p.2.2.1+p.2.2.2) := by
    unfold grid
    ring
  rw [he]

/-- Change the first kernel, then the third, then the middle kernel. -/
theorem wideForm_bands {ν : Type} (A : Geometry ν) (V : Finset ν) (t : ℕ) (a : Origins)
    (P P' H H' S S' : Kernel ν) :
    wideForm A V t a P' H' S' - wideForm A V t a P H S =
      wideForm A V t a (P'-P) H S + wideForm A V t a P' H (S'-S) + wideForm A V t a P' (H'-H) S' := by
  rw [wideForm_sub_left, wideForm_sub_middle, wideForm_sub_right]
  ring

end NilpotentActions
end
