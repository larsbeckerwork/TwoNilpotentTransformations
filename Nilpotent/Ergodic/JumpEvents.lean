module

public import Nilpotent.Averages.DyadicSigns

/-!
# Jump events
-/

@[expose] public section

section
/-! Ordered subsequences of jump witnesses. See §1. -/
namespace NilpotentActions

variable {ι : Type*} [LinearOrder ι] [Zero ι] {a : ι → ℂ} {δ : ℝ} {J K : ℕ}

theorem Jumps.subsequence (h : Jumps δ J a) (e : Fin K → Fin J) (he : StrictMono e) :
    Jumps δ K a := by
  obtain ⟨l, r, hp, ho⟩ := h
  exact ⟨l ∘ e, r ∘ e, fun i => hp (e i), fun i j hij => ho _ _ (he hij)⟩

theorem Jumps.shorten (h : Jumps δ J a) (hk : K ≤ J) : Jumps δ K a :=
  h.subsequence (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) (fun _ _ hlt => hlt)

theorem jumps_iff_exists_ge :
    Jumps δ J a ↔ ∃ K : ℕ, J ≤ K ∧ Jumps δ K a :=
  ⟨fun h => ⟨J, le_rfl, h⟩, fun ⟨_, hle, h⟩ => h.shorten hle⟩

theorem jumps_zero (δ : ℝ) (a : ι → ℂ) : Jumps δ 0 a :=
  ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

omit [Zero ι] in
theorem jump_starts_strict {l r : Fin J → ι} (hp : ∀ i, l i < r i)
    (ho : ∀ i j, i < j → r i ≤ l j) : StrictMono l :=
  fun i j hij => lt_of_lt_of_le (hp i) (ho i j hij)

end NilpotentActions
end

noncomputable section
open MeasureTheory
namespace NilpotentActions

/-- The index of a candidate for finite variation depends only on endpoint order. -/
structure OrderedList (R : Type*) [LinearOrder R] (J : ℕ) where
  length : Fin (J+1)
  left : Fin length.val → R
  right : Fin length.val → R
  strict : ∀ i, left i < right i
  ordered : ∀ i j, i < j → right i ≤ left j

namespace OrderedList
variable {R : Type*} [LinearOrder R] {J : ℕ}

instance [Finite R] : Finite (OrderedList R J) :=
  Finite.of_injective
    (fun t : OrderedList R J => (⟨t.length, t.left, t.right⟩ :
      Σ n : Fin (J+1), (Fin n.val → R) × (Fin n.val → R)))
    (by rintro ⟨n, l, r, _, _⟩ ⟨n', l', r', _, _⟩ h
        cases h
        rfl)

instance : Inhabited (OrderedList R J) :=
  ⟨⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

def cost (t : OrderedList R J) (a : R → ℂ) : ℝ :=
  ∑ i, ‖a (t.right i) - a (t.left i)‖

theorem cost_le (t : OrderedList R J) {a : R → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ r, ‖a r‖ ≤ M) : t.cost a ≤ 2 * J * M := by
  unfold cost
  calc
    _ ≤ ∑ _i : Fin t.length.val, (2 * M) :=
      Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans (by
        have h₁ := ha (t.right i)
        have h₂ := ha (t.left i)
        linarith)
    _ = (t.length.val : ℝ) * (2 * M) := by simp
    _ ≤ 2 * J * M := by
      have h : (t.length.val : ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ t.length.isLt
      nlinarith only [mul_le_mul_of_nonneg_right h hM]

variable [Fintype R]

local instance : Fintype (OrderedList R J) := Fintype.ofFinite _

/-- Maximum of the total increments of all lists of length at most J. -/
def selectedMax (a : R → ℂ) : ℝ :=
  Finset.univ.sup' ⟨default, Finset.mem_univ _⟩ (fun t : OrderedList R J => t.cost a)

theorem le_selectedMax (t : OrderedList R J) (a : R → ℂ) : t.cost a ≤ selectedMax (J := J) a :=
  Finset.le_sup' (fun t : OrderedList R J => t.cost a) (Finset.mem_univ t)

theorem selectedMax_attained (a : R → ℂ) :
    ∃ t : OrderedList R J, t.cost a = selectedMax (J := J) a := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (OrderedList R J))) ⟨default, Finset.mem_univ _⟩ (fun t => t.cost a)
  exact ⟨t, ht.symm⟩

theorem selectedMax_le {a : R → ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : ∀ r, ‖a r‖ ≤ M) :
    selectedMax (J := J) a ≤ 2 * J * M := by
  obtain ⟨t, ht⟩ := selectedMax_attained (J := J) a
  rw [← ht]
  exact t.cost_le hM ha

theorem selectedMax_nonneg (a : R → ℂ) : 0 ≤ selectedMax (J := J) a := by
  have h := le_selectedMax (default : OrderedList R J) a
  change (∑ i : Fin 0, ‖a (Fin.elim0 i)-a (Fin.elim0 i)‖) ≤ selectedMax (J := J) a at h
  simpa using h

theorem selectedMax_le_of_increment_bound {a : R → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l r : R, l < r → ‖a r-a l‖ ≤ B) : selectedMax (J := J) a ≤ J*B := by
  obtain ⟨t, ht⟩ := selectedMax_attained (J := J) a
  rw [← ht, cost]
  calc
    _ ≤ ∑ _i : Fin t.length.val, B := Finset.sum_le_sum fun i _ => h _ _ (t.strict i)
    _ = (t.length.val : ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ t.length.isLt) hB

omit [Fintype R] in
theorem cost_gt_of_increments (t : OrderedList R J) {a : R → ℂ} {δ : ℝ}
    (ht : 0 < t.length.val) (hδ : ∀ i, δ < ‖a (t.right i) - a (t.left i)‖) :
    (t.length.val : ℝ) * δ < t.cost a := by
  have hne : (Finset.univ : Finset (Fin t.length.val)).Nonempty :=
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  calc
    _ = ∑ _i : Fin t.length.val, δ := by simp
    _ < _ := Finset.sum_lt_sum_of_nonempty hne fun i _ => hδ i

theorem selectedMax_gt_of_ordered_jumps {a : R → ℂ} {δ : ℝ} (hJ : 0 < J)
    (l r : Fin J → R) (hlr : ∀ i, l i < r i ∧ δ < ‖a (r i)-a (l i)‖)
    (ho : ∀ i j, i < j → r i ≤ l j) : (J : ℝ)*δ < selectedMax (J := J) a := by
  let t : OrderedList R J := ⟨⟨J, Nat.lt_succ_self J⟩, l, r, fun i => (hlr i).1, ho⟩
  exact (t.cost_gt_of_increments hJ (fun i => (hlr i).2)).trans_le (le_selectedMax t a)

theorem measurable_selectedMax {Ω : Type*} [MeasurableSpace Ω] {a : Ω → R → ℂ}
    (ha : ∀ r, Measurable (fun x => a x r)) :
    Measurable fun x => selectedMax (J := J) (a x) := by
  have hne : (Finset.univ : Finset (OrderedList R J)).Nonempty :=
    ⟨default, Finset.mem_univ _⟩
  have h := Finset.measurable_sup' hne
    (f := fun (t : OrderedList R J) x => t.cost (a x)) fun t _ =>
      Finset.measurable_sum _ fun i _ => ((ha (t.right i)).sub (ha (t.left i))).norm
  convert h using 1
  funext x
  exact (Finset.sup'_apply hne (fun (t : OrderedList R J) x => t.cost (a x)) x).symm

end OrderedList
end NilpotentActions
end

section
namespace NilpotentActions

/-- The mesh is indexed by successive blocks, with the junction assigned to the new block. -/
def meshLength (L M : ℕ) : ℕ := (L - 1) * M

def meshTime (L M n : ℕ) : ℕ :=
  (M + n % meshLength L M) * L ^ (n / meshLength L M + 1)

theorem meshTime_block {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M) (j i : ℕ)
    (hi : i < meshLength L M) :
    meshTime L M (i + j * meshLength L M) = (M+i) * L^(j+1) := by
  have hb : 0 < meshLength L M := Nat.mul_pos (by omega) hM
  unfold meshTime
  rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hi, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem meshTime_edge {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M) (j i : ℕ)
    (hi : i < meshLength L M) :
    meshTime L M (i + j * meshLength L M + 1) = (M+i+1) * L^(j+1) := by
  have hb : 0 < meshLength L M := Nat.mul_pos (by omega) hM
  by_cases hit : i+1 < meshLength L M
  · rw [show i+j*meshLength L M+1 = i+1+j*meshLength L M by omega,
      meshTime_block hL hM j (i+1) hit]
    rw [Nat.add_assoc]
  · have hi' : i+1 = meshLength L M := by omega
    rw [show i+j*meshLength L M+1 = 0+(j+1)*meshLength L M by
      rw [zero_add, Nat.succ_mul]
      omega, meshTime_block hL hM (j+1) 0 hb]
    have hM' : M + meshLength L M = M * L := by
      unfold meshLength
      rw [mul_comm (L-1), add_comm M, ← Nat.mul_succ]
      congr 1
      omega
    rw [Nat.add_zero, Nat.add_assoc M i 1, hi', hM', pow_succ']
    ring

theorem meshTime_strictMono {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M) :
    StrictMono (meshTime L M) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hb : 0 < meshLength L M := Nat.mul_pos (by omega) hM
  have hi := Nat.mod_lt n hb
  have hr := Nat.mod_add_div n (meshLength L M)
  rw [mul_comm (meshLength L M)] at hr
  rw [← hr, meshTime_block hL hM _ _ hi, meshTime_edge hL hM _ _ hi]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

theorem meshTime_start {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M) :
    meshTime L M 0 = M * L := by
  have hb : 0 < meshLength L M := Nat.mul_pos (by omega) hM
  simpa using meshTime_block hL hM 0 0 hb

theorem meshTime_terminal {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M) (j : ℕ) :
    meshTime L M (j * meshLength L M) = M * L^(j+1) := by
  have hb : 0 < meshLength L M := Nat.mul_pos (by omega) hM
  simpa using meshTime_block hL hM j 0 hb

theorem meshTime_succ_div_le {L M : ℕ} (hL : 2 ≤ L) (hM : 0 < M) (n : ℕ) :
    (meshTime L M (n+1) : ℝ) / (meshTime L M n : ℝ) ≤ 1 + 1/(M : ℝ) := by
  have hb : 0 < meshLength L M := Nat.mul_pos (by omega) hM
  have hi := Nat.mod_lt n hb
  have hr := Nat.mod_add_div n (meshLength L M)
  rw [mul_comm (meshLength L M)] at hr
  rw [← hr, meshTime_block hL hM _ _ hi, meshTime_edge hL hM _ _ hi]
  push_cast
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hy : (0 : ℝ) < (M : ℝ) + (n % meshLength L M : ℕ) := by positivity
  have hpow : (0 : ℝ) < (L : ℝ) ^ (n / meshLength L M + 1) := pow_pos hL' _
  rw [mul_div_mul_right _ _ hpow.ne']
  rw [add_div, div_self hy.ne']
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_left zero_le_one hM' (le_add_of_nonneg_right (Nat.cast_nonneg _)))

end NilpotentActions
end

section
open Finset
namespace NilpotentActions

/-- The total variation of the indicator of a half-open interval along an ordered sequence. -/
theorem intervalIndicator_variation {ι : Type*} [LinearOrder ι]
    {f : ℕ → ι} (hf : Monotone f) {l r : ι} (hlr : l ≤ r) (K : ℕ) :
    (∑ k ∈ range K, |(if l ≤ f (k+1) ∧ f (k+1) < r then (1 : ℝ) else 0) -
      (if l ≤ f k ∧ f k < r then 1 else 0)|) ≤ 2 := by
  classical
  let u (t : ι) : ℕ → ℝ := fun k => if t ≤ f k then 1 else 0
  have hu (t : ι) : Monotone (u t) := by
    intro k j hk
    by_cases ht : t ≤ f k
    · simp [u, ht, ht.trans (hf hk)]
    · simp only [u, ht, ite_false]
      split <;> norm_num
  have hdiff (k : ℕ) : (if l ≤ f k ∧ f k < r then (1 : ℝ) else 0) = u l k - u r k := by
    by_cases hr : r ≤ f k
    · simp [u, hr, hlr.trans hr, not_lt_of_ge hr]
    · simp only [u, hr, ite_false, sub_zero, lt_of_not_ge hr, and_true]
  simp only [hdiff]
  calc
    _ ≤ ∑ k ∈ range K, ((u l (k+1)-u l k)+(u r (k+1)-u r k)) := by
      apply sum_le_sum
      intro k _
      rw [show (u l (k+1)-u r (k+1))-(u l k-u r k) =
        (u l (k+1)-u l k)-(u r (k+1)-u r k) by ring]
      apply abs_le.mpr
      have h₁ := hu l (Nat.le_succ k)
      have h₂ := hu r (Nat.le_succ k)
      constructor <;> linarith
    _ = (u l K-u l 0)+(u r K-u r 0) := by
      rw [sum_add_distrib, sum_range_sub, sum_range_sub]
    _ ≤ 2 := by
      have h₁ (t : ι) : u t K ≤ 1 := by unfold u; split <;> norm_num
      have h₀ (t : ι) : 0 ≤ u t 0 := by unfold u; split <;> norm_num
      linarith [h₁ l, h₁ r, h₀ l, h₀ r]

noncomputable def jumpSelector {ι : Type*} [LinearOrder ι] {J : ℕ}
    (l r : Fin J → ι) (phase : Fin J → ℂ) (t : ι) : ℂ :=
  ∑ i, if l i ≤ t ∧ t < r i then phase i else 0

theorem norm_jumpSelector_le {ι : Type*} [LinearOrder ι] {J : ℕ}
    {l r : Fin J → ι} {phase : Fin J → ℂ} (ho : ∀ i j, i < j → r i ≤ l j)
    (hp : ∀ i, ‖phase i‖ ≤ 1) (t : ι) : ‖jumpSelector l r phase t‖ ≤ 1 := by
  classical
  by_cases h : ∃ i, l i ≤ t ∧ t < r i
  · obtain ⟨i, hi⟩ := h
    unfold jumpSelector
    rw [sum_eq_single i]
    · simpa [hi] using hp i
    · intro j _ hj
      apply ite_eq_right
      intro hj'
      rcases lt_or_gt_of_ne hj with hji | hij
      · exact (not_lt_of_ge ((ho j i hji).trans hi.1)) hj'.2
      · exact (not_lt_of_ge ((ho i j hij).trans hj'.1)) hi.2
    · simp
  · unfold jumpSelector
    rw [sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ⟨i, hi⟩))]
    simp

theorem jumpSelector_variation {ι : Type*} [LinearOrder ι] {J : ℕ}
    {l r : Fin J → ι} {phase : Fin J → ℂ} (hlr : ∀ i, l i ≤ r i)
    (hp : ∀ i, ‖phase i‖ ≤ 1) {f : ℕ → ι} (hf : Monotone f) (K : ℕ) :
    (∑ k ∈ range K, ‖jumpSelector l r phase (f (k+1)) - jumpSelector l r phase (f k)‖)
      ≤ 2 * (J : ℝ) := by
  classical
  let u (i : Fin J) (k : ℕ) : ℝ := if l i ≤ f k ∧ f k < r i then 1 else 0
  have hterm (i : Fin J) (k : ℕ) :
      (if l i ≤ f k ∧ f k < r i then phase i else 0) = phase i * (u i k : ℂ) := by
    unfold u
    split <;> simp
  have hk (k : ℕ) :
      ‖jumpSelector l r phase (f (k+1)) - jumpSelector l r phase (f k)‖
        ≤ ∑ i, |u i (k+1) - u i k| := by
    unfold jumpSelector
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [hterm, hterm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp i)
  calc
    _ ≤ ∑ k ∈ range K, ∑ i, |u i (k+1) - u i k| := sum_le_sum fun k _ => hk k
    _ = ∑ i, ∑ k ∈ range K, |u i (k+1) - u i k| := sum_comm
    _ ≤ ∑ _i : Fin J, (2 : ℝ) :=
      sum_le_sum fun i _ => intervalIndicator_variation hf (hlr i) K
    _ = _ := by simp [mul_comm]

theorem jumpSelector_variation_antitone {ι : Type*} [LinearOrder ι] {J : ℕ}
    {l r : Fin J → ι} {phase : Fin J → ℂ} (hlr : ∀ i, l i ≤ r i)
    (hp : ∀ i, ‖phase i‖ ≤ 1) {f : ℕ → ι} (hf : Antitone f) (K : ℕ) :
    (∑ k ∈ range K, ‖jumpSelector l r phase (f (k+1)) - jumpSelector l r phase (f k)‖)
      ≤ 2 * (J : ℝ) := by
  let g (k : ℕ) := f (K-k)
  have hg : Monotone g := fun i j hij => hf (Nat.sub_le_sub_left hij K)
  have hv := jumpSelector_variation hlr hp hg K
  refine le_trans ?_ hv
  apply le_of_eq
  have he (k : ℕ) (hk : k ∈ range K) :
      ‖jumpSelector l r phase (f ((K-1-k)+1)) - jumpSelector l r phase (f (K-1-k))‖ =
      ‖jumpSelector l r phase (g (k+1)) - jumpSelector l r phase (g k)‖ := by
    have hk' := mem_range.mp hk
    dsimp [g]
    rw [show K-1-k+1 = K-k by omega, show K-1-k = K-(k+1) by omega, norm_sub_rev]
  rw [← sum_range_reflect]
  exact sum_congr rfl he

/-- Cut off a family of ordered selectors to the permitted spatial box. -/
noncomputable def orderedSelectorKernel {ν : Type} (A : Geometry ν) (D J : ℕ)
    (u : ℤ → ℤ → ν → OrderedList ℕ J)
    (φ : ∀ x y v, Fin (u x y v).length.val → ℂ) (time : ℕ → ℕ) : ℕ → Kernel ν := by
  classical
  exact fun k x y v => if |x| ≤ (D : ℤ) ∧ |y| ≤ (D : ℤ) ∧ v ∈ A.vertical D then
    jumpSelector (u x y v).left (u x y v).right (φ x y v) (time k) else 0

theorem orderedSelectorKernel_inBox {ν : Type} (A : Geometry ν) (D J : ℕ)
    (u : ℤ → ℤ → ν → OrderedList ℕ J)
    (φ : ∀ x y v, Fin (u x y v).length.val → ℂ) (hp : ∀ x y v i, ‖φ x y v i‖ ≤ 1)
    (time : ℕ → ℕ) (k : ℕ) : InBox A D (orderedSelectorKernel A D J u φ time k) := by
  classical
  intro x y v
  by_cases h : |x| ≤ (D : ℤ) ∧ |y| ≤ (D : ℤ) ∧ v ∈ A.vertical D
  · simp only [orderedSelectorKernel, ite_eq_left h]
    exact ⟨norm_jumpSelector_le (u x y v).ordered (hp x y v) _, fun _ => h⟩
  · simp [orderedSelectorKernel, h]

theorem orderedSelectorKernel_vary {ν : Type} (A : Geometry ν) (D J : ℕ)
    (u : ℤ → ℤ → ν → OrderedList ℕ J)
    (φ : ∀ x y v, Fin (u x y v).length.val → ℂ) (hp : ∀ x y v i, ‖φ x y v i‖ ≤ 1)
    {time : ℕ → ℕ} (ht : Antitone time) (K : ℕ) : Vary K (orderedSelectorKernel A D J u φ time) J := by
  classical
  intro x y v
  by_cases h : |x| ≤ (D : ℤ) ∧ |y| ≤ (D : ℤ) ∧ v ∈ A.vertical D
  · simp only [orderedSelectorKernel, ite_eq_left h]
    have hb := jumpSelector_variation_antitone (fun i => ((u x y v).strict i).le) (hp x y v) ht K
    have hle : ((u x y v).length.val : ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ (u x y v).length.isLt
    exact hb.trans (by linarith)
  · simp [orderedSelectorKernel, h]

end NilpotentActions
end

section
open Finset
namespace NilpotentActions

noncomputable def jumpPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

theorem norm_jumpPhase (z : ℂ) : ‖jumpPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [jumpPhase, hz]
  · simp [jumpPhase, hz, norm_ne_zero_iff.mpr hz]

theorem jumpPhase_mul (z : ℂ) : jumpPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [jumpPhase, hz]
  · rw [jumpPhase, ite_eq_right hz, div_mul_eq_mul_div]
    change (starRingEnd ℂ) z * z / (‖z‖ : ℂ) = (‖z‖ : ℂ)
    rw [Complex.conj_mul']
    have hn : (‖z‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hz
    exact (div_eq_iff hn).2 (pow_two _)

/-- Telescoping is performed along mesh indices, before using any approximation. -/
theorem sum_jumpPhase_increments {ι : Type*} [Fintype ι] (a : ℕ → ℂ) (l r : ι → ℕ)
    (h : ∀ i, l i ≤ r i) :
    (∑ i, ∑ k ∈ Ico (l i) (r i),
      jumpPhase (a (r i) - a (l i)) * (a (k+1) - a k)) =
      ∑ i, (‖a (r i) - a (l i)‖ : ℂ) := by
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, sum_Ico_eq_sub _ (h i), sum_range_sub, sum_range_sub]
  rw [sub_sub_sub_cancel_right, jumpPhase_mul]

/-- Each active selector multiplies a single consecutive increment. -/
theorem jumpSelector_sum_consecutive {J K : ℕ} (a : ℕ → ℂ) (l r : Fin J → ℕ)
    (hlr : ∀ i, l i ≤ r i) (hK : ∀ i, r i ≤ K) :
    (∑ k ∈ range K, jumpSelector l r (fun i => jumpPhase (a (r i)-a (l i))) k * (a (k+1)-a k)) =
      ∑ i, (‖a (r i)-a (l i)‖ : ℂ) := by
  classical
  simp only [jumpSelector, sum_mul]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_jumpPhase_increments a l r hlr)
  apply sum_congr rfl
  intro i _
  have hs : Ico (l i) (r i) ⊆ range K := by
    intro k hk
    exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (hK i))
  rw [← sum_subset hs]
  · exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_Ico.mp hk)]
  · intro k hk hnot
    have hi : ¬ (l i ≤ k ∧ k < r i) := fun h => hnot (mem_Ico.mpr h)
    rw [ite_eq_right hi, zero_mul]

/-- The selected sum equals the finite variation at a maximizing list. -/
theorem maximizing_selectedSum {J K : ℕ} (a : Fin (K+1) → ℂ) :
    ∃ t : OrderedList (Fin (K+1)) J,
      (∑ k ∈ range K, jumpSelector (fun i => (t.left i).val) (fun i => (t.right i).val)
        (fun i => jumpPhase (a (t.right i)-a (t.left i))) k *
        ((if hk : k+1 < K+1 then a ⟨k+1,hk⟩ else 0) - (if hk : k < K+1 then a ⟨k,hk⟩ else 0))) =
          (OrderedList.selectedMax (J := J) a : ℂ) := by
  classical
  obtain ⟨t, ht⟩ := OrderedList.selectedMax_attained (J := J) a
  refine ⟨t, ?_⟩
  let b (k : ℕ) := if hk : k < K+1 then a ⟨k,hk⟩ else 0
  have hb (j : Fin (K+1)) : b j.val = a j := by
    change (if j.val < K+1 then a j else 0) = a j
    exact ite_eq_left j.isLt
  have h := jumpSelector_sum_consecutive (K := K) b (fun i => (t.left i).val) (fun i => (t.right i).val)
    (fun i => (t.strict i).le) (fun i => Nat.le_of_lt_succ (t.right i).isLt)
  simp_rw [hb] at h
  change _ = _ at h
  rw [← ht, OrderedList.cost, Complex.ofReal_sum]
  exact h

end NilpotentActions
end

section
open MeasureTheory Filter
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem UnitInput.exists_measurable_rep {F : Ω → ℂ} (h : UnitInput μ F) :
    ∃ f : Ω → ℂ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ F =ᵐ[μ] f := by
  let g := h.1.mk F
  have hg : Measurable g := h.1.stronglyMeasurable_mk.measurable
  let E := {x | ‖g x‖ ≤ 1}
  have hE : MeasurableSet E := measurableSet_le hg.norm measurable_const
  refine ⟨E.indicator g, hg.indicator hE, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ E
    · change ‖g x‖ ≤ 1 at hx
      simpa only [Set.indicator_of_mem (show x ∈ E from hx)] using hx
    · simp [Set.indicator_of_notMem hx]
  · filter_upwards [h.1.ae_eq_mk, h.2] with x hx hb
    change F x = g x at hx
    have ht : x ∈ E := by change ‖g x‖ ≤ 1; rwa [← hx]
    rwa [Set.indicator_of_mem ht]

theorem disc_ae_eq {U V : Equiv.Perm Ω} (hU : MeasurePreserving U μ μ)
    (hV : MeasurePreserving V μ μ) {F F' G G' : Ω → ℂ}
    (hF : F =ᵐ[μ] F') (hG : G =ᵐ[μ] G') :
    disc U V F G =ᵐ[μ] disc U V F' G' := by
  have hF' : ∀ᵐ x ∂μ, ∀ n : ℕ, F ((U ^ n) x) = F' ((U ^ n) x) := by
    rw [ae_all_iff]
    intro n
    simpa only [Equiv.Perm.coe_pow] using (hU.iterate n).quasiMeasurePreserving.ae hF
  have hG' : ∀ᵐ x ∂μ, ∀ n : ℕ, G ((V ^ n) x) = G' ((V ^ n) x) := by
    rw [ae_all_iff]
    intro n
    simpa only [Equiv.Perm.coe_pow] using (hV.iterate n).quasiMeasurePreserving.ae hG
  filter_upwards [hF', hG'] with x hf hg
  funext N
  simp only [disc, hf, hg]

/-- Almost every orbit avoids an input's exceptional set for almost every time. -/
theorem flow_orbit_ae_eq [IsFiniteMeasure μ] (T : Flow μ) {F F' : Ω → ℂ}
    (h : F =ᵐ[μ] F') :
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, F (T.act t x) = F' (T.act t x) := by
  change ∀ᵐ x ∂μ, F x = F' x at h
  rw [ae_iff] at h
  obtain ⟨E, hsub, hE, hz⟩ := exists_measurable_superset_of_null h
  have he : ∀ᵐ x ∂μ, x ∉ E := by rw [ae_iff]; simpa using hz
  have hp : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, T.act t x ∉ E :=
    Eventually.of_forall fun t => (T.mp t).1.quasiMeasurePreserving.ae he
  have hm : MeasurableSet {p : ℝ × Ω | T.act p.1 p.2 ∉ E} := T.joint hE.compl
  have hgood := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := μ) hm).1 hp
  filter_upwards [hgood] with x hx
  filter_upwards [hx] with t ht
  by_contra hh
  exact ht (hsub hh)

theorem cont_ae_eq [IsFiniteMeasure μ] (T S : Flow μ) {F F' G G' : Ω → ℂ}
    (hf : F =ᵐ[μ] F') (hg : G =ᵐ[μ] G') :
    cont T S F G =ᵐ[μ] cont T S F' G' := by
  filter_upwards [flow_orbit_ae_eq T hf, flow_orbit_ae_eq S hg] with x hx hy
  funext R
  have hp : (fun t : ℝ => F (T.act t x) * G (S.act t x)) =ᵐ[volume]
      (fun t : ℝ => F' (T.act t x) * G' (S.act t x)) := by
    filter_upwards [hx, hy] with t ht hs
    exact congrArg₂ (· * ·) ht hs
  unfold cont
  rw [integral_congr_ae (hp.filter_mono ae_restrict_le)]

end NilpotentActions
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace NilpotentActions

variable {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι] [Zero ι] {a : Ω → ι → ℂ}

def JumpsOn (R : Set ι) (δ : ℝ) (J : ℕ) (f : ι → ℂ) : Prop :=
  ∃ l r : Fin J → ι,
    (∀ i, l i ∈ R ∧ r i ∈ R ∧ 0 < l i ∧ l i < r i ∧ δ < ‖f (r i) - f (l i)‖) ∧
    ∀ i j, i < j → r i ≤ l j

@[simp] theorem jumpsOn_univ {δ : ℝ} {J : ℕ} {f : ι → ℂ} :
    JumpsOn univ δ J f ↔ Jumps δ J f := by
  simp [JumpsOn, Jumps]

theorem measurableSet_jumpsOn [Countable ι] {R : Set ι} {δ : ℝ} {J : ℕ}
    (ha : ∀ t, Measurable fun x => a x t) : MeasurableSet {x | JumpsOn R δ J (a x)} := by
  classical
  unfold JumpsOn
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion ?_
  intro l
  refine MeasurableSet.iUnion ?_
  intro r
  have hmeas : MeasurableSet (⋂ i : Fin J, {x | δ < ‖a x (r i) - a x (l i)‖}) :=
    MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (((ha (r i)).sub (ha (l i))).norm)
  let Valid := (∀ i, l i ∈ R ∧ r i ∈ R ∧ 0 < l i ∧ l i < r i) ∧
    ∀ i j, i < j → r i ≤ l j
  by_cases hv : Valid
  · convert hmeas using 1
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => (h.1 i).2.2.2.2, fun h =>
      ⟨fun i => ⟨(hv.1 i).1, (hv.1 i).2.1, (hv.1 i).2.2.1, (hv.1 i).2.2.2, h i⟩, hv.2⟩⟩
  · convert MeasurableSet.empty (α := Ω) using 1
    ext x
    simp only [mem_ofPred_eq, notMem_empty, iff_false]
    exact fun h => hv ⟨fun i => ⟨(h.1 i).1, (h.1 i).2.1, (h.1 i).2.2.1, (h.1 i).2.2.2.1⟩, h.2⟩

omit [MeasurableSpace Ω] in
theorem jumpEventsOn_iUnion {R : ℕ → Set ι} (hR : Monotone R)
    (δ : ℝ) (J : ℕ) :
    (⋃ n, {x | JumpsOn (R n) δ J (a x)}) = {x | JumpsOn (⋃ n, R n) δ J (a x)} := by
  classical
  ext x
  rw [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨n, l, r, hlr, ho⟩
    exact ⟨l, r, fun i => ⟨mem_iUnion.mpr ⟨n, (hlr i).1⟩,
      mem_iUnion.mpr ⟨n, (hlr i).2.1⟩, (hlr i).2.2⟩, ho⟩
  · rintro ⟨l, r, hlr, ho⟩
    have hl (i : Fin J) := mem_iUnion.mp (hlr i).1
    have hr (i : Fin J) := mem_iUnion.mp (hlr i).2.1
    let nl (i : Fin J) := (hl i).choose
    let nr (i : Fin J) := (hr i).choose
    let N := max (Finset.univ.sup nl) (Finset.univ.sup nr)
    refine ⟨N, l, r, fun i => ⟨?_, ?_, (hlr i).2.2⟩, ho⟩
    · exact hR ((Finset.le_sup (f := nl) (Finset.mem_univ i)).trans (le_max_left _ _))
        (hl i).choose_spec
    · exact hR ((Finset.le_sup (f := nr) (Finset.mem_univ i)).trans (le_max_right _ _))
        (hr i).choose_spec

omit [MeasurableSpace Ω] in
theorem jumpEvents_iUnion {R : ℕ → Set ι} (hR : Monotone R) (hcover : ⋃ n, R n = univ)
    (δ : ℝ) (J : ℕ) :
    (⋃ n, {x | JumpsOn (R n) δ J (a x)}) = {x | Jumps δ J (a x)} := by
  rw [jumpEventsOn_iUnion hR, hcover]
  simp

theorem tendsto_measureReal_jumpEvents {μ : Measure Ω} [IsFiniteMeasure μ]
    {R : ℕ → Set ι} (hR : Monotone R) (hcover : ⋃ n, R n = univ) (δ : ℝ) (J : ℕ) :
    Tendsto (fun n => μ.real {x | JumpsOn (R n) δ J (a x)}) atTop
      (𝓝 (μ.real {x | Jumps δ J (a x)})) := by
  let events n := {x | JumpsOn (R n) δ J (a x)}
  have hmono : Monotone events := by
    intro n m hnm x hx
    obtain ⟨l, r, hp, ho⟩ := hx
    exact ⟨l, r, fun i => ⟨hR hnm (hp i).1, hR hnm (hp i).2.1, (hp i).2.2⟩, ho⟩
  rw [← jumpEvents_iUnion (a := a) hR hcover δ J]
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)

end NilpotentActions
end
