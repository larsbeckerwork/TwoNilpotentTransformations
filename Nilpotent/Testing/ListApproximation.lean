module

public import Nilpotent.Incidence.LineEstimates
public import Nilpotent.Matrix.BandEstimates

/-!
# Ordered lists and packing of changes

At level k the test uses report k+1, since report zero is empty. Equality
means equality of the ordered lists of functions on the physical rows.
Keeping the reports in physical coordinates allows the chart to change
without changing where a factor is evaluated.
-/

@[expose] public section

section
open Finset
namespace NilpotentActions

/-- Merge only the terms carrying a positive power of the small threshold. -/
theorem sum_polynomial_losses_le {I : Type*} (s : Finset I) {C B W : I → ℝ}
    {x σ b τ : ℝ} (hx : 1 ≤ x) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hB : ∀ i ∈ s, B i ≤ b) (hW : ∀ i ∈ s, τ ≤ W i) :
    (∑ i ∈ s, C i * x ^ B i * σ ^ W i) ≤ (∑ i ∈ s, C i) * x ^ b * σ ^ τ := by
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro i hi
  have hxB := Real.rpow_le_rpow_of_exponent_le hx (hB i hi)
  have hσW := Real.rpow_le_rpow_of_exponent_ge hσ hσ₁ (hW i hi)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left hxB (hC i hi)) hσW (Real.rpow_nonneg hσ.le _)
    (mul_nonneg (hC i hi) (Real.rpow_nonneg (zero_le_one.trans hx) _))

end NilpotentActions
end

noncomputable section
open Filter
open scoped Topology
namespace NilpotentActions

def thresholdIndex (m l₀ l : ℕ) : ℕ := (l-l₀+m-1)/m

def thresholdSchedule (m l₀ l : ℕ) : ℝ := (1/2 : ℝ)^thresholdIndex m l₀ l

theorem thresholdIndex_mono (m l₀ : ℕ) : Monotone (thresholdIndex m l₀) := by
  intro l r h
  apply Nat.div_le_div_right
  omega

theorem thresholdIndex_succ_le {m l₀ l : ℕ} (hm : 0 < m) :
    thresholdIndex m l₀ (l+1) ≤ thresholdIndex m l₀ l+1 := by
  unfold thresholdIndex
  have h : l+1-l₀+m-1 ≤ (l-l₀+m-1)+m := by omega
  calc
    _ ≤ ((l-l₀+m-1)+m)/m := Nat.div_le_div_right h
    _ = _ := by simpa using Nat.add_mul_div_left (l-l₀+m-1) 1 hm

theorem thresholdSchedule_succ {m l₀ l : ℕ} (hm : 0 < m) :
    thresholdSchedule m l₀ (l+1) ≤ thresholdSchedule m l₀ l ∧
    thresholdSchedule m l₀ l ≤ 2*thresholdSchedule m l₀ (l+1) := by
  unfold thresholdSchedule
  have hhalf : (1/2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine ⟨pow_le_pow_of_le_one hhalf.1 hhalf.2 (thresholdIndex_mono m l₀ (Nat.le_succ l)),?_⟩
  have h := pow_le_pow_of_le_one hhalf.1 hhalf.2 (thresholdIndex_succ_le (l₀ := l₀) (l := l) hm)
  rw [pow_succ] at h
  linarith

theorem thresholdSchedule_initial {m l₀ l : ℕ} (hm : 0 < m) (hl : l ≤ l₀) :
    thresholdSchedule m l₀ l = 1 := by
  unfold thresholdSchedule thresholdIndex
  rw [Nat.sub_eq_zero_of_le hl,zero_add,Nat.div_eq_of_lt (by omega),pow_zero]

theorem thresholdSchedule_block {m l₀ r i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    thresholdSchedule m l₀ (l₀+(r*m+i)) = (1/2 : ℝ)^(r+1) := by
  have hm : 0 < m := by omega
  have hindex : thresholdIndex m l₀ (l₀+(r*m+i)) = r+1 := by
    unfold thresholdIndex
    rw [show l₀+(r*m+i)-l₀ = r*m+i by omega,
      show r*m+i+m-1 = (i-1)+(r+1)*m by rw [Nat.add_mul,one_mul]; omega,
      Nat.mul_comm (r+1) m,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (by omega),zero_add]
  rw [thresholdSchedule,hindex]

theorem tendsto_thresholdSchedule {m : ℕ} (hm : 0 < m) (l₀ : ℕ) :
    Tendsto (thresholdSchedule m l₀) atTop (𝓝 0) := by
  have hindex : Tendsto (thresholdIndex m l₀) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (l₀+k*m)] with l hl
    apply (Nat.le_div_iff_mul_le hm).mpr
    unfold thresholdIndex at *
    omega
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).comp hindex

def thresholdStart (m : ℕ) (J : ℝ) : ℕ := m*⌈Real.log (2*J)/Real.log 2⌉₊

theorem thresholdStart_loss_le {m : ℕ} {B tau J : ℝ} (hJ : 1 ≤ J) (htau : 0 < tau)
    (hm : B+1 < (m : ℝ)*tau) : J^B*(2 : ℝ)^(-tau*(thresholdStart m J : ℝ)) ≤ 1 := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log J ≤ Real.log (2*J) := Real.log_le_log hJ₀ (by linarith)
  have hlog₀ := Real.log_nonneg hJ
  have hceil := Nat.le_ceil (Real.log (2*J)/Real.log 2)
  have hceil' := (div_le_iff₀ hlog₂).mp hceil
  have he : B*Real.log J + (-tau*(thresholdStart m J : ℝ))*Real.log 2 ≤ 0 := by
    unfold thresholdStart
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right (show B ≤ (m : ℝ)*tau by linarith) hlog₀
    have h₂ := mul_le_mul_of_nonneg_left (hlog.trans hceil') (show 0 ≤ (m : ℝ)*tau by positivity)
    nlinarith only [h₁,h₂]
  rw [Real.rpow_def_of_pos hJ₀,Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),← Real.exp_add,← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using he)

theorem thresholdStart_le {m : ℕ} {J : ℝ} (hJ : 1 ≤ J) :
    (thresholdStart m J : ℝ) ≤ ((m : ℝ)*(2/Real.log 2+1/Real.log 3))*Real.log (2+J) := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h₁ : Real.log 2 ≤ Real.log (2+J) := Real.log_le_log (by norm_num) (by linarith)
  have h₂ : Real.log J ≤ Real.log (2+J) := Real.log_le_log hJ₀ (by linarith)
  have h₃ : Real.log 3 ≤ Real.log (2+J) := Real.log_le_log (by norm_num) (by linarith)
  have he : Real.log (2*J)/Real.log 2 ≤ (2/Real.log 2)*Real.log (2+J) := by
    rw [Real.log_mul (by norm_num) hJ₀.ne',div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hlog₂.le
  have hc : 1 ≤ (1/Real.log 3)*Real.log (2+J) := by
    rw [one_div_mul_eq_div]
    exact (one_le_div hlog₃).mpr h₃
  have hb := Nat.ceil_lt_add_one (show 0 ≤ Real.log (2*J)/Real.log 2 by
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog₂.le)
  unfold thresholdStart
  push_cast
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (hb.le.trans (add_le_add he hc)) (Nat.cast_nonneg _)

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem thresholdSchedule_tail {m : ℕ} (hm : 0 < m) (l₀ n : ℕ) :
    thresholdSchedule m l₀ (l₀+(n+1)) = (1/2 : ℝ)^(n/m+1) := by
  have hmod := Nat.mod_lt n hm
  have hdecomp : n+1 = (n/m)*m+(n%m+1) := by
    have h := Nat.div_add_mod n m
    rw [Nat.mul_comm m (n/m)] at h
    omega
  conv_lhs => rw [hdecomp]
  exact thresholdSchedule_block (by omega) (by omega)

theorem sum_le_blocks {m N : ℕ} (hm : 0 < m) (u f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hu : ∀ n < N, u n ≤ f (n/m)) :
    (∑ n ∈ range N, u n) ≤ (m : ℝ)*∑ j ∈ range (N+1), f j := by
  let e (n : ℕ) := n/m
  have he : ∀ n ∈ range N, e n ∈ range (N+1) := by
    intro n hn
    have h := (Nat.div_le_self n m).trans_lt (mem_range.mp hn)
    exact mem_range.mpr (h.trans (Nat.lt_succ_self _))
  rw [← sum_fiberwise_of_maps_to he u,mul_sum]
  apply sum_le_sum
  intro j hj
  let s := (range N).filter (fun n => e n = j)
  have hs : s ⊆ Ico (j*m) ((j+1)*m) := by
    intro n hn
    obtain ⟨_,hr⟩ := mem_filter.mp hn
    have h₁ : j ≤ n/m := hr.ge
    have h₂ : n/m < j+1 := Nat.lt_succ_of_le hr.le
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hm).mp h₁,(Nat.div_lt_iff_lt_mul hm).mp h₂⟩
  have hcard : (s.card : ℝ) ≤ m := by
    have h := card_le_card hs
    rw [Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  calc
    ∑ n ∈ s, u n ≤ ∑ _n ∈ s, f j := sum_le_sum fun n hn => by
      obtain ⟨hn,hj'⟩ := mem_filter.mp hn
      exact (hu n (mem_range.mp hn)).trans_eq (congrArg f hj')
    _ = (s.card : ℝ)*f j := by simp
    _ ≤ (m : ℝ)*f j := mul_le_mul_of_nonneg_right hcard (hf j)

theorem half_geometric_hasSum : HasSum (fun j : ℕ => (1/2 : ℝ)^(j+1)) 1 := by
  have h : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1 <;> norm_num
  simpa [pow_succ] using h.mul_right (1/2 : ℝ)

theorem half_weighted_geometric_hasSum : HasSum (fun j : ℕ => ((j : ℝ)+1)*(1/2 : ℝ)^(j+1)) 2 := by
  have h₁ : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1 <;> norm_num
  have h₂ : HasSum (fun j : ℕ => (j : ℝ)*(1/2 : ℝ)^j) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1) using 1 <;> norm_num
  have h := (h₂.add h₁).mul_right (1/2 : ℝ)
  convert h using 1
  · funext j
    simp only [Pi.add_apply,pow_succ]
    ring
  · norm_num

theorem thetaSeries {m : ℕ} (hm : 0 < m) (l₀ N : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    (∑ n ∈ range N, thresholdSchedule m l₀ (l₀+(n+1)) *
      (1+Real.log (2*J/thresholdSchedule m l₀ (l₀+(n+1))))) ≤
      (m : ℝ)*(4+(Real.log 3)⁻¹)*Real.log (2+J) := by
  let C := 1+Real.log (2*J)
  let f (j : ℕ) := (1/2 : ℝ)^(j+1)*(C+((j : ℝ)+1)*Real.log 2)
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hC : 0 ≤ C := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hf (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  have hu (n : ℕ) : thresholdSchedule m l₀ (l₀+(n+1)) *
      (1+Real.log (2*J/thresholdSchedule m l₀ (l₀+(n+1)))) = f (n/m) := by
    rw [thresholdSchedule_tail hm,Real.log_div (by positivity) (by positivity),Real.log_pow]
    have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
    dsimp only [f,C]
    rw [hlog,Nat.cast_succ]
    ring
  have hs : HasSum f (C+2*Real.log 2) := by
    have h := (half_geometric_hasSum.mul_left C).add (half_weighted_geometric_hasSum.mul_right (Real.log 2))
    convert h using 1
    · funext j
      simp only [f,Pi.add_apply]
      ring
    · ring
  have hb : ∑ j ∈ range (N+1), f j ≤ C+2*Real.log 2 := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ fun j _ => hf j
  have h₂ : Real.log 2 ≤ Real.log (2+J) := Real.log_le_log (by norm_num) (by linarith)
  have h₃ : Real.log 3 ≤ Real.log (2+J) := Real.log_le_log (by norm_num) (by linarith)
  have h₄ : Real.log J ≤ Real.log (2+J) := Real.log_le_log hJ₀ (by linarith)
  have h₁ : 1 ≤ (Real.log 3)⁻¹*Real.log (2+J) := by
    rw [inv_mul_eq_div]
    exact (one_le_div (Real.log_pos (by norm_num))).mpr h₃
  have htop : C+2*Real.log 2 ≤ (4+(Real.log 3)⁻¹)*Real.log (2+J) := by
    dsimp [C]
    rw [Real.log_mul (by norm_num) hJ₀.ne',add_mul]
    linarith
  exact (sum_le_blocks hm _ f hf fun n _ => (hu n).le).trans
    ((mul_le_mul_of_nonneg_left (hb.trans htop) (Nat.cast_nonneg _)).trans_eq (by ring))

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

def sigmaPower (tau : ℝ) (l : ℕ) : ℝ := (2 : ℝ)^(-tau*(l : ℝ))

theorem sigmaPower_eq {tau : ℝ} (l : ℕ) : sigmaPower tau l = ((1/2 : ℝ)^l)^tau := by
  unfold sigmaPower
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by positivity),Real.log_pow]
  have hhalf : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [hhalf]
  congr 1
  ring

theorem powerSeries_term {m : ℕ} (hm : 0 < m) (l₀ n : ℕ) {J B tau : ℝ}
    (hJ : 1 ≤ J) (htau : 0 < tau) (hgap : B+1 < (m : ℝ)*tau)
    (hstart : J^B*sigmaPower tau l₀ ≤ 1) :
    (J/thresholdSchedule m l₀ (l₀+(n+1)))^B*sigmaPower tau (l₀+(n+1)) ≤
      (2 : ℝ)^B*(1/2 : ℝ)^(n/m) := by
  let j := n/m
  let L := Real.log 2
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hlog : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hhalf : Real.log (1/2 : ℝ) = -L := by rw [one_div,Real.log_inv]
  have hstart' : B*Real.log J-tau*(l₀ : ℝ)*L ≤ 0 := by
    have h : Real.exp (B*Real.log J-tau*(l₀ : ℝ)*L) ≤ Real.exp 0 := by
      rw [Real.exp_zero]
      convert hstart using 1
      unfold sigmaPower
      rw [Real.rpow_def_of_pos hJ₀,Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),← Real.exp_add]
      congr 1
      dsimp [L]
      ring
    exact Real.exp_le_exp.mp h
  have hleft : (J/thresholdSchedule m l₀ (l₀+(n+1)))^B*sigmaPower tau (l₀+(n+1)) =
      Real.exp (B*(Real.log J+((j : ℝ)+1)*L)-tau*((l₀ : ℝ)+(n : ℝ)+1)*L) := by
    rw [thresholdSchedule_tail hm]
    change (J/(1/2 : ℝ)^(j+1))^B*sigmaPower tau (l₀+(n+1)) = _
    unfold sigmaPower
    rw [Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),← Real.exp_add,
      Real.log_div hJ₀.ne' (by positivity),Real.log_pow,hhalf]
    push_cast
    congr 1
    dsimp only [L]
    ring
  have hright : (2 : ℝ)^B*(1/2 : ℝ)^j = Real.exp ((B-(j : ℝ))*L) := by
    rw [← Real.rpow_natCast (1/2 : ℝ) j,Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_def_of_pos (by norm_num : 0 < (1/2 : ℝ)),← Real.exp_add,hhalf]
    congr 1
    dsimp only [L]
    ring
  have hblock : (j : ℝ)*(m : ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have hcoef : B*((j : ℝ)+1)-tau*((n : ℝ)+1) ≤ B-(j : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hblock htau.le
    have h₂ := mul_le_mul_of_nonneg_right hgap.le (show (0 : ℝ) ≤ j by positivity)
    nlinarith only [h₁,h₂,htau.le]
  rw [hleft,hright]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hcoef hlog
  nlinarith only [h,hstart']

theorem powerSeries {m : ℕ} (hm : 0 < m) (l₀ N : ℕ) {J B tau : ℝ}
    (hJ : 1 ≤ J) (htau : 0 < tau) (hgap : B+1 < (m : ℝ)*tau)
    (hstart : J^B*sigmaPower tau l₀ ≤ 1) :
    (∑ n ∈ range N, (J/thresholdSchedule m l₀ (l₀+(n+1)))^B*sigmaPower tau (l₀+(n+1))) ≤
      2*(m : ℝ)*(2 : ℝ)^B := by
  let f (j : ℕ) := (2 : ℝ)^B*(1/2 : ℝ)^j
  have hf (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  have hs : HasSum f ((2 : ℝ)^B*2) := by
    have h : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1 <;> norm_num
    exact h.mul_left _
  have hsum : ∑ j ∈ range (N+1), f j ≤ (2 : ℝ)^B*2 := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ fun j _ => hf j
  exact (sum_le_blocks hm _ f hf (fun n _ => powerSeries_term hm l₀ n hJ htau hgap hstart)).trans
    ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring))

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Sign cancellation and the strict inequality used in the localization sum. -/
structure RatioArithmetic (d L : ℕ) : Prop where
  large : 2 ≤ L
  even : 2 ∣ L
  divides : 2^d ∣ L
  growth : 2 < (L:ℝ)^(1/(d:ℝ))
  cancel : (∑ i ∈ range L, sign d L i) = 0
  child : ∀ {s b i : ℕ}, b < L → i < s → sign d (L*s) (b*s+i) = sign d L b

theorem ratioArithmetic {n : ℕ} (hd : 0 < d) (hn : d < n) : RatioArithmetic d (2^n) := by
  have he : 2 ∣ (2:ℕ)^n := dvd_pow_self _ (by omega)
  have hp : 0 < (2:ℕ)^n := by positivity
  have h := pow_dvd_pow 2 hn.le
  refine ⟨Nat.le_of_dvd hp he,he,h,?_,horizontalSign_zero hd hp h,
    fun hb hi => horizontalSign_child h hb hi⟩
  rw [one_div,Real.lt_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by positivity),
    Real.rpow_natCast]
  push_cast
  exact pow_lt_pow_right₀ (by norm_num) hn

def RatioFactorization (L : ℕ) : Prop :=
  ∀ (hL : 2 ≤ L) (side : ProductTileSide) {K D : ℕ}, scale L K 0 ≤ D → ∀ F : M.EntryKernel,
    M.entrySupported (M.matrixBox D) F → (∀ p, ‖F p‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → Nonempty (M.BandFactorization side hL K D F σ)

def RatioLocalization (L : ℕ) (B : ℝ) : Prop :=
  ∀ D : ℝ, ∃ a : ℝ, 0 < a ∧
    ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j),
      ∀ k, ObservationAncestors c t L k →
      ∀ (m : Fin (k+1) → M.IncidenceRow) (r : M.IncidenceRow),
      let P := M.observationSequence side c ht
      let R := M.observationDistance side (c k) r (m (Fin.last k)) / t k
      (t k)^M.rowDimension * posterior P m r ≤ B * Real.exp (-(1/2:ℝ)*R) ∧
        (R ≤ D → a ≤ (t k)^M.rowDimension * posterior P m r)

def RatioQuartic (L : ℕ) : Prop :=
  letI := M.finiteIndex
  ∀ B C : ℕ, 0 < B → ∀ hL : 2 ≤ L, ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (γ : Origins) (R : Finset Triple),
    (∀ p ∈ R, Allowed L K C γ p) →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    (∑ p ∈ R, ∫⁻ ξ, ENNReal.ofReal (M.translatedProductCost B L K γ P S p ξ)) ≤
      ENNReal.ofReal (H*σ^2*M.bandVolume D)

/-- The grid is fixed before the cube radius B and the allowed
offset C. The factorization includes both patch absorption estimates. -/
theorem validRatios :
    ∃ n₀ ≥ d, ∃ V > (0:ℝ), ∀ n ≥ n₀,
      RatioArithmetic d (2^n) ∧ M.RatioFactorization (2^n) ∧
      M.RatioLocalization (2^n) V ∧ M.RatioQuartic (2^n) := by
  letI := M.finiteIndex
  obtain ⟨P,_,hp⟩ := M.factorWithChanges
  obtain ⟨S,V,_,hv,hs⟩ := M.posteriorLocal
  obtain ⟨Q,_,hq⟩ := M.window_quartic_uniform
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max (P:ℝ) (max S Q)) (one_lt_two (α := ℝ))
  refine ⟨max (d+1) m,by omega,V,hv,?_⟩
  intro n hn
  have hd := M.positive M.xIndex |>.trans_le (M.bound M.xIndex)
  have h := ratioArithmetic hd (show d < n by omega)
  have ht : max (P:ℝ) (max S Q) ≤ ((2^n:ℕ):ℝ) := by
    push_cast
    exact hm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  obtain ⟨hu,hw⟩ := max_le_iff.mp hb
  refine ⟨h,fun hL => hp hL (by exact_mod_cast ha),?_,fun B C hB hL => hq B C hB hL hw h.even⟩
  intro D
  obtain ⟨a,ha,hpost⟩ := hs D
  exact ⟨a,ha,fun side c _ ht => hpost side c ht hu⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

structure ListParameters.Admissible (P : ListParameters) : Prop where
  pos : 0 < P.δ
  small : P.δ ≤ 1
  threshold : 0 < P.lambdaMin
  count : 8 ≤ P.δ^2*(P.R:ℝ)
  vertex : 8 ≤ P.K^2*P.β

theorem listParams_admissible {θ p : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hp : 0 < p) :
    (listParams θ p).Admissible := by
  let P := listParams θ p
  obtain ⟨hK,hδ,hd,_,ht,_⟩ := listParams_bounds hθ hθ' hp
  have hk : 0 < P.K := by unfold P; linarith
  refine ⟨hδ,hd,ht,?_,?_⟩
  · have h : 8*(P.δ⁻¹)^2 ≤ (P.R:ℝ) := Nat.le_ceil _
    have hd' : 0 < P.δ := hδ
    exact le_trans (le_of_eq (by field_simp : (8:ℝ) = P.δ^2*(8*(P.δ⁻¹)^2)))
      (mul_le_mul_of_nonneg_left h (sq_nonneg P.δ))
  · change 8 ≤ P.K^2*(8*(P.K⁻¹)^2)
    exact le_of_eq (by field_simp)

def ListParameters.price (P : ListParameters) := min 1 (min (P.δ^2/2) P.lambdaMin)

theorem ListParameters.Admissible.price_pos {P : ListParameters} (hp : P.Admissible) :
    0 < P.price := lt_min zero_lt_one (lt_min (by positivity [hp.pos]) hp.threshold)

variable {X Y E : Type*}

namespace IncidenceListState

def Within (P : ListParameters) (S : IncidenceListState X Y) : Prop :=
  S.GoodFactors P.δ ∧ S.additions ≤ P.R

theorem initial_within (P : ListParameters) : (initial X Y).Within P := by
  simp [Within,GoodFactors,initial]

def openMass (S : IncidenceListState X Y) (x : X) (y : Y) :=
  maskValue (S.reportedX x) + maskValue (S.reportedY y)

def deletedMass (S : IncidenceListState X Y) (x : X) (y : Y) : ℝ :=
  (if S.activeX x = false then 1 else 0) + (if S.activeY y = false then 1 else 0)

/-- The cost of a state at an edge. Keeping half the charge for each
addition pays for changes to the reported list. -/
def edgeCost (S : IncidenceListState X Y) (P : ListParameters)
    (H : X → Y → ℂ) (x : X) (y : Y) :=
  P.δ^2/2*(S.additions:ℝ) + P.K^2*S.deletedMass x y +
    ‖S.residual H x y‖^2 + S.openMass x y

theorem openMass_bounds (S : IncidenceListState X Y) (x : X) (y : Y) :
    0 ≤ S.openMass x y ∧ S.openMass x y ≤ 2 := by
  unfold openMass maskValue
  split_ifs <;> norm_num

theorem deletedMass_bounds (S : IncidenceListState X Y) (x : X) (y : Y) :
    0 ≤ S.deletedMass x y ∧ S.deletedMass x y ≤ 2 := by
  unfold deletedMass
  split_ifs <;> norm_num

theorem edgeCost_nonneg (S : IncidenceListState X Y) (P : ListParameters)
    (H : X → Y → ℂ) (x y) : 0 ≤ S.edgeCost P H x y := by
  have hd := (S.deletedMass_bounds x y).1
  have ho := (S.openMass_bounds x y).1
  unfold edgeCost
  positivity

theorem residual_bound {P : ListParameters} (hp : P.Admissible)
    {S : IncidenceListState X Y} (hs : S.Within P)
    {H : X → Y → ℂ} (hh : ∀ x y, ‖H x y‖ ≤ 1) (x y) :
    ‖S.residual H x y‖ ≤ 1+P.R := by
  unfold residual
  split
  · refine (norm_sub_le _ _).trans (add_le_add (hh _ _) ?_)
    have hb : ∀ q ∈ S.pairs, ‖q.1 x*q.2 y‖ ≤ 1 := by
      intro q hq
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((hs.1 q hq).2 y)).trans
        (((hs.1 q hq).1 x).trans hp.small)
    have hl : S.pairs.length ≤ P.R := S.additions_eq_length.symm.le.trans hs.2
    refine le_trans ?_ (Nat.cast_le.mpr hl)
    clear hl
    generalize S.pairs = l at hb ⊢
    induction l with
    | nil => simp
    | cons q l ih =>
      have h := add_le_add (hb q (List.mem_cons_self ..))
        (ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)))
      simpa [add_comm] using (norm_add_le _ _).trans h
  · rw [norm_zero]
    positivity

def ListCostBound (P : ListParameters) : ℝ :=
  P.δ^2/2*P.R + P.K^2*2 + (1+P.R)^2 + 2

theorem edgeCost_bound {P : ListParameters} (hp : P.Admissible)
    {S : IncidenceListState X Y} (hs : S.Within P)
    {H : X → Y → ℂ} (hh : ∀ x y, ‖H x y‖ ≤ 1) (x y) :
    S.edgeCost P H x y ≤ ListCostBound P := by
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs.2) (by positivity))
    (mul_le_mul_of_nonneg_left (S.deletedMass_bounds x y).2 (sq_nonneg _)))
    (pow_le_pow_left₀ (norm_nonneg _) (residual_bound hp hs hh x y) 2))
    (S.openMass_bounds x y).2

theorem edgeCost_variation {P : ListParameters} (hp : P.Admissible)
    {S : IncidenceListState X Y} (hs : S.Within P)
    {H G : X → Y → ℂ} (hh : ∀ x y, ‖H x y‖ ≤ 1) (hg : ∀ x y, ‖G x y‖ ≤ 1) (x y) :
    S.edgeCost P H x y ≤ S.edgeCost P G x y + 2*(1+P.R)*‖H x y-G x y‖ := by
  have hd : ‖S.residual H x y‖-‖S.residual G x y‖ ≤ ‖H x y-G x y‖ := by
    refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
    unfold residual
    split <;> simp
  have hb := add_le_add (residual_bound hp hs hh x y) (residual_bound hp hs hg x y)
  have he := mul_le_mul hd hb (by positivity) (norm_nonneg _)
  unfold edgeCost
  nlinarith only [he]

end IncidenceListState

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.FrozenIncidenceCell

variable {X Y E : Type*} [Fintype X] [Fintype Y]
    (c : FrozenIncidenceCell X Y E) (P : ListParameters)

def reportedMass (S : IncidenceListState X Y) :=
  ∑ e ∈ c.edges, c.edgeMass e * S.openMass (c.vertexX e) (c.vertexY e)

def passCost (S : IncidenceListState X Y) :=
  P.δ^2/2*(S.additions:ℝ) + P.K^2*cellExcludedVertexMass c.rowX c.rowY S +
    residualEnergy c.mass (S.residual c.frozenInput) + c.reportedMass S

theorem passCost_drop {P : ListParameters} (hp : P.Admissible)
    (S : IncidenceListState X Y) :
    let U := (c.pass P.K hp.pos P.R P.β S).state
    c.passCost P U + P.δ^2/2*((U.additions:ℝ)-S.additions) ≤ c.passCost P S ∧
      S.KeepsHistory P.δ U ∧ S.additions ≤ U.additions := by
  intro U
  have hh : S.KeepsHistory P.δ U := incidenceCellPass_keepsHistory c.mass c.mass_nonneg c.mass_one
    c.rowX c.rowY c.rowX_nonneg c.rowY_nonneg c.mass_rowX c.mass_rowY P.K hp.pos
    c.frozenInput P.R P.β S
  have hc : S.additions ≤ U.additions := by
    rw [S.additions_eq_length,U.additions_eq_length]
    exact hh.1.length_le
  refine ⟨?_,hh,hc⟩
  have hm : c.reportedMass U = c.reportedMass S := by
    simp only [reportedMass,IncidenceListState.openMass,hh.2.2.2.1,hh.2.2.2.2.1]
  have hd := c.pass_charge_budget P.K hp.pos P.R P.β S
  unfold passCost
  rw [hm]
  linarith only [hd]

theorem passCost_sync (S : IncidenceListState X Y) :
    c.passCost P S.synchronize +
      S.reportedGap c.edges c.vertexX c.vertexY c.edgeMass = c.passCost P S := by
  have hm : c.reportedMass S.synchronize +
      S.reportedGap c.edges c.vertexX c.vertexY c.edgeMass = c.reportedMass S := by
    rw [reportedMass,reportedMass,IncidenceListState.reportedGap,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_add,IncidenceListState.reportedGapAt,
      maskDrop_eq_value_sub (S.active_reportedX _),maskDrop_eq_value_sub (S.active_reportedY _)]
    simp only [IncidenceListState.openMass,IncidenceListState.synchronize]
    ring
  unfold passCost
  rw [add_assoc,hm]
  rfl

theorem reportAfter_drop (S : IncidenceListState X Y) :
    let T := S.reportAfter c.edges c.vertexX c.vertexY c.edgeMass P.lambdaMin
    c.passCost P T + (if P.lambdaMin < S.reportedGap c.edges c.vertexX c.vertexY c.edgeMass
        then P.lambdaMin else 0) ≤ c.passCost P S := by
  intro T
  unfold T IncidenceListState.reportAfter
  split
  next h => exact (add_le_add le_rfl h.le).trans_eq (c.passCost_sync P S)
  next => simp

theorem passCost_initial (hF : ∀ x y, ‖c.frozenInput x y‖ ≤ 1)
    (hm : (∑ e ∈ c.edges, c.edgeMass e) = 1) :
    c.passCost P (.initial X Y) ≤ 3 := by
  have h := initialResidual_energy c.mass c.mass_nonneg c.frozenInput hF
  rw [c.mass_one] at h
  have ho : c.reportedMass (.initial X Y) = 2 := by
    simp only [reportedMass,IncidenceListState.openMass,IncidenceListState.initial,maskValue,
      ite_true,← sum_mul,hm]
    norm_num
  have hv : cellExcludedVertexMass c.rowX c.rowY (.initial X Y) = 0 := by
    simp [IncidenceListState.initial,cellExcludedVertexMass]
  rw [passCost,ho,hv,show (IncidenceListState.initial X Y).additions = 0 from rfl]
  push_cast
  linarith only [h]

theorem passCost_failed {P : ListParameters} (hp : P.Admissible)
    (he : ∀ e ∈ c.edges, 0 ≤ c.edgeMass e) (S : IncidenceListState X Y)
    (hs : (c.pass P.K hp.pos P.R P.β S).stop ≠ .accepted) :
    4 ≤ c.passCost P S := by
  let D := incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY P.K hp.pos c.frozenInput
  let out := c.pass P.K hp.pos P.R P.β S
  let U := out.state
  have hd := c.passCost_drop hp S
  have hu : c.passCost P U ≤ c.passCost P S :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Nat.cast_le.mpr hd.2.2)))).trans hd.1
  have hE : 0 ≤ residualEnergy c.mass (U.residual c.frozenInput) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (c.mass_nonneg _ _) (sq_nonneg _)
  have hV : 0 ≤ cellExcludedVertexMass c.rowX c.rowY U :=
    add_nonneg (sum_nonneg fun x _ => c.rowX_nonneg x) (sum_nonneg fun y _ => c.rowY_nonneg y)
  have ho : 0 ≤ c.reportedMass U :=
    sum_nonneg fun e h => mul_nonneg (he _ h) (U.openMass_bounds _ _).1
  have hSound := processCell_sound D P.R P.β S
  change (match out.stop with
    | .accepted => D.fibreBound U ∧ D.boundedTests U ∧ D.excludedMass U ≤ P.β
    | .excludedMass => P.β < D.excludedMass U
    | .additionLimit => P.R ≤ D.count U) at hSound
  refine le_trans ?_ hu
  unfold passCost
  cases h : out.stop with
  | accepted => exact False.elim (hs h)
  | excludedMass =>
    rw [h] at hSound
    change P.β < cellExcludedMass c.mass U at hSound
    have ht := hp.vertex.trans (mul_le_mul_of_nonneg_left
      (hSound.le.trans (c.excludedMass_le_vertexMass U)) (sq_nonneg _))
    linarith only [hE,ho,ht,show 0 ≤ P.δ^2/2*(U.additions:ℝ) by positivity]
  | additionLimit =>
    rw [h] at hSound
    change P.R ≤ U.additions at hSound
    have ht := hp.count.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hSound) (sq_nonneg _))
    linarith only [hE,ho,ht,mul_nonneg (sq_nonneg P.K) hV]

theorem passCost_report {P : ListParameters} (hp : P.Admissible)
    (he : ∀ e ∈ c.edges, 0 ≤ c.edgeMass e) (hm : (∑ e ∈ c.edges, c.edgeMass e) = 1)
    (hF : ∀ x y, ‖c.frozenInput x y‖ ≤ 1) (S : IncidenceListState X Y) :
    let T := c.report P.K hp.pos P.R P.β P.lambdaMin S
    c.passCost P T + (if T.reportedList ≠ S.reportedList then P.price else 0) ≤
      c.passCost P S := by
  intro T
  let U := (c.choosePass P.K hp.pos P.R P.β S).state
  let gap := U.reportedGap c.edges c.vertexX c.vertexY c.edgeMass
  have hsync : c.passCost P T + (if P.lambdaMin < gap then P.lambdaMin else 0) ≤
      c.passCost P U := c.reportAfter_drop P U
  have hsync' : c.passCost P T ≤ c.passCost P U :=
    (le_add_of_nonneg_right (by split; exact hp.threshold.le; exact le_rfl)).trans hsync
  have hpay : (if T.reportedList ≠ S.reportedList then P.price else 0) ≤ P.price := by
    split
    · exact le_rfl
    · exact hp.price_pos.le
  by_cases ha : (c.pass P.K hp.pos P.R P.β S).stop = .accepted
  · have hd : c.passCost P U + P.δ^2/2*((U.additions:ℝ)-S.additions) ≤ c.passCost P S ∧
        S.KeepsHistory P.δ U ∧ S.additions ≤ U.additions := by
      unfold U choosePass
      rw [ite_eq_left ha]
      exact c.passCost_drop hp S
    have hu : c.passCost P U ≤ c.passCost P S := (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hd.2.2)))).trans hd.1
    by_cases hg : P.lambdaMin < gap
    · rw [ite_eq_left hg] at hsync
      exact (add_le_add le_rfl (hpay.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
        (hsync.trans hu)
    by_cases hc : U.additions = S.additions
    · have ht : T.reportedList = S.reportedList := reportedList_no_append_no_sync P.δ
        hd.2.1 hc c.edges c.vertexX c.vertexY c.edgeMass (le_of_not_gt hg)
      rw [ite_eq_right (not_not.mpr ht),add_zero]
      exact hsync'.trans hu
    · have hadd : (S.additions:ℝ)+1 ≤ U.additions := by
        exact_mod_cast (show S.additions+1 ≤ U.additions from lt_of_le_of_ne hd.2.2 (Ne.symm hc))
      have h₁ : 1 ≤ (U.additions:ℝ)-S.additions := by linarith
      exact (add_le_add hsync' (hpay.trans (((min_le_right _ _).trans (min_le_left _ _)).trans
        (le_mul_of_one_le_right (by positivity) h₁)))).trans hd.1
  · have hv : c.passCost P U ≤ c.passCost P (.initial X Y) := by
      unfold U choosePass
      rw [ite_eq_right ha]
      have hd := c.passCost_drop hp (.initial X Y)
      exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Nat.cast_le.mpr hd.2.2)))).trans hd.1
    have ht := hsync'.trans (hv.trans (c.passCost_initial P hF hm))
    exact ((add_le_add ht (hpay.trans (min_le_left _ _))).trans_eq (by norm_num : (3:ℝ)+1 = 4)).trans
      (c.passCost_failed hp he S ha)

end NilpotentActions.FrozenIncidenceCell
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

structure CellGraph (E X Y : Type*) where
  edges : Finset E
  x : E → X
  y : E → Y
  μ : ℝ
  pos : 0 < μ
  total : ∑ _ ∈ edges, μ = 1

namespace CellGraph

variable {E X Y : Type*} [Fintype X] [Fintype Y] (c : CellGraph E X Y)

def mass (a : X) (b : Y) := ∑ e ∈ c.edges, if c.x e = a ∧ c.y e = b then c.μ else 0

omit [Fintype X] [Fintype Y] in
theorem mass_nonneg (a : X) (b : Y) : 0 ≤ c.mass a b :=
  sum_nonneg fun _ _ => ite_nonneg c.pos.le le_rfl

theorem mass_sum (f : X → Y → ℝ) :
    (∑ a, ∑ b, c.mass a b * f a b) = ∑ e ∈ c.edges, c.μ * f (c.x e) (c.y e) := by
  simp only [mass,sum_mul]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := c.edges)]
  rw [sum_comm (s := (univ : Finset X)) (t := c.edges)]
  refine sum_congr rfl fun e _ => ?_
  simp [ite_mul,ite_and]

theorem mass_sum_complex (f : X → Y → ℂ) :
    (∑ a, ∑ b, (c.mass a b:ℂ) * f a b) = ∑ e ∈ c.edges, (c.μ:ℂ) * f (c.x e) (c.y e) := by
  simp only [mass,Complex.ofReal_sum,sum_mul,apply_ite Complex.ofReal,Complex.ofReal_zero]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := c.edges)]
  rw [sum_comm (s := (univ : Finset X)) (t := c.edges)]
  refine sum_congr rfl fun e _ => ?_
  simp [ite_mul,ite_and]

theorem mass_one : (∑ a, ∑ b, c.mass a b) = 1 := by
  simpa using (c.mass_sum (fun _ _ => 1)).trans (by simpa using c.total)

def asCell (H : X → Y → ℂ) : FrozenIncidenceCell X Y E where
  mass := c.mass
  mass_nonneg := c.mass_nonneg
  mass_one := c.mass_one
  rowX a := ∑ b, c.mass a b
  rowY b := ∑ a, c.mass a b
  rowX_nonneg _ := sum_nonneg fun _ _ => c.mass_nonneg _ _
  rowY_nonneg _ := sum_nonneg fun _ _ => c.mass_nonneg _ _
  mass_rowX _ := le_rfl
  mass_rowY _ := le_rfl
  frozenInput := H
  edges := c.edges
  vertexX := c.x
  vertexY := c.y
  edgeMass _ := c.μ

theorem vertexMass (H : X → Y → ℂ) (S : IncidenceListState X Y) :
    cellExcludedVertexMass (c.asCell H).rowX (c.asCell H).rowY S =
      ∑ e ∈ c.edges, c.μ * S.deletedMass (c.x e) (c.y e) := by
  rw [← c.mass_sum]
  simp only [IncidenceListState.deletedMass,mul_add,sum_add_distrib,cellExcludedVertexMass,
    sum_filter,asCell,mul_ite,mul_one,mul_zero]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    split <;> simp_all
  · rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset Y))]
    refine sum_congr rfl fun y _ => ?_
    split <;> simp_all

theorem cost_sum (P : ListParameters) (H : X → Y → ℂ) (S : IncidenceListState X Y) :
    (c.asCell H).passCost P S = ∑ e ∈ c.edges, c.μ*S.edgeCost P H (c.x e) (c.y e) := by
  rw [FrozenIncidenceCell.passCost,c.vertexMass]
  have hr : residualEnergy (c.asCell H).mass (S.residual (c.asCell H).frozenInput) =
      ∑ e ∈ c.edges, c.μ * ‖S.residual H (c.x e) (c.y e)‖^2 :=
    c.mass_sum (fun i j => ‖S.residual H i j‖^2)
  rw [hr]
  simp only [IncidenceListState.edgeCost,mul_add,sum_add_distrib,← sum_mul,c.total,one_mul,
    mul_left_comm c.μ (P.K^2),← mul_sum]
  simp only [FrozenIncidenceCell.reportedMass,asCell,← mul_sum]

theorem processCost {P : ListParameters} (hp : P.Admissible) (H : X → Y → ℂ)
    (hH : ∀ x y, ‖H x y‖ ≤ 1) (S : IncidenceListState X Y) :
    let T := (c.asCell H).report P.K hp.pos P.R P.β P.lambdaMin S
    (∑ e ∈ c.edges, T.edgeCost P H (c.x e) (c.y e)) +
      c.edges.card * (if T.reportedList ≠ S.reportedList then P.price else 0) ≤
      ∑ e ∈ c.edges, S.edgeCost P H (c.x e) (c.y e) := by
  intro T
  have h := (c.asCell H).passCost_report hp (fun _ _ => c.pos.le) c.total hH S
  dsimp only at h
  rw [c.cost_sum,c.cost_sum,← mul_sum,← mul_sum] at h
  have hc := c.total
  rw [sum_const,nsmul_eq_mul,mul_comm] at hc
  apply le_of_mul_le_mul_left _ c.pos
  rw [mul_add,← mul_assoc c.μ, hc,one_mul]
  exact h

end CellGraph
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem listCell_ancestor {i j : ℕ} (hi : i ≤ j) {p q : M.Point ℤ}
    (hpq : M.digitAddress i p = M.digitAddress i q) :
    M.digitAddress j p = M.digitAddress j q := by
  have hp := (M.digitAddress_eq_iff i _ _).mp hpq
  have hq := (M.digitAddress_eq_iff i q _).mp rfl
  have hq' := (M.digitAddress_eq_iff j q _).mp rfl
  exact (M.digitAddress_eq_iff j _ _).mpr
    (((M.digitCell_le_or_disjoint hi _ _).resolve_right
      (fun h => Set.disjoint_left.mp h hq hq')) hp)

structure ListTree (X Y : Type*) where
  ℓ : ℕ
  K : ℕ
  x : M.Point ℤ → X
  y : M.Point ℤ → Y
  H : ℕ → X → Y → ℂ
  unit : ∀ k a b, ‖H k a b‖ ≤ 1
  P : ListParameters
  valid : P.Admissible

namespace ListTree

variable {M} {X Y : Type*} [Fintype X] [Fintype Y] (T : M.ListTree X Y)

def depth (k : ℕ) := markDepth T.ℓ T.K k

omit [M.ProductLaws] [Fintype X] [Fintype Y] in
theorem depth_anti : Antitone T.depth :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)

def graph (k : ℕ) (p : M.Point ℤ) : CellGraph (M.Point ℤ) X Y where
  edges := M.latticeCellFinset (T.depth k) p
  x := T.x
  y := T.y
  μ := M.cellEdgeMass (T.depth k)
  pos := by unfold cellEdgeMass; positivity
  total := M.cellMass_probability _ _

def state : ℕ → M.Point ℤ → IncidenceListState X Y
  | 0, _ => .initial X Y
  | k+1, e =>
    let p := M.digitAddress (T.depth k) e
    ((T.graph k p).asCell (T.H (k+1))).report T.P.K T.valid.pos
      T.P.R T.P.β T.P.lambdaMin (state k e)

theorem state_within (k : ℕ) (e : M.Point ℤ) : (T.state k e).Within T.P := by
  induction k with
  | zero => exact IncidenceListState.initial_within _
  | succ k ih =>
    rw [state]
    exact FrozenIncidenceCell.report_preserves _ _ _ _ _ _ _ ih.1 ih.2

theorem state_before {k : ℕ} {e f : M.Point ℤ}
    (h : M.digitAddress (T.depth k) e = M.digitAddress (T.depth k) f) :
    T.state k e = T.state k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := M.listCell_ancestor (T.depth_anti (Nat.le_succ k)) h
    rw [state,state,hp,ih hp]

theorem state_after {k : ℕ} {e f : M.Point ℤ}
    (h : M.digitAddress (T.depth k) e = M.digitAddress (T.depth k) f) :
    T.state (k+1) e = T.state (k+1) f := by
  rw [state,state,h,T.state_before h]

def paid (k : ℕ) (e : M.Point ℤ) : ℝ :=
  if (T.state (k+1) e).reportedList ≠ (T.state k e).reportedList then T.P.price else 0

theorem paid_nonneg (k : ℕ) (e : M.Point ℤ) : 0 ≤ T.paid k e := by
  unfold paid
  split
  · exact T.valid.price_pos.le
  · exact le_rfl

def energy (k : ℕ) (e : M.Point ℤ) :=
  (T.state k e).edgeCost T.P (T.H k) (T.x e) (T.y e)

def stepEnergy (k : ℕ) (e : M.Point ℤ) :=
  (T.state k e).edgeCost T.P (T.H (k+1)) (T.x e) (T.y e)

def variation (k : ℕ) (e : M.Point ℤ) :=
  ‖T.H (k+1) (T.x e) (T.y e) - T.H k (T.x e) (T.y e)‖

theorem energy_variation (k : ℕ) (e : M.Point ℤ) :
    T.stepEnergy k e ≤ T.energy k e + 2*(1+T.P.R)*T.variation k e :=
  IncidenceListState.edgeCost_variation T.valid (T.state_within k e)
    (T.unit (k+1)) (T.unit k) _ _

omit [Fintype X] [Fintype Y] in
theorem edge_address {k : ℕ} {p e : M.Point ℤ} (h : e ∈ (T.graph k p).edges) :
    M.digitAddress (T.depth k) e = p :=
  (M.digitAddress_eq_iff _ _ _).mpr ((M.mem_latticeCellFinset _ _ _).mp h)

omit [Fintype X] [Fintype Y] in
theorem graph_nonempty (k : ℕ) (p : M.Point ℤ) : (T.graph k p).edges.Nonempty := by
  change (M.latticeCellFinset _ _).Nonempty
  rw [← card_pos,M.card_latticeCellFinset]
  positivity

theorem process_cell (k : ℕ) (p : M.Point ℤ) :
    (∑ e ∈ (T.graph k p).edges, (T.energy (k+1) e + T.paid k e)) ≤
      ∑ e ∈ (T.graph k p).edges, T.stepEnergy k e := by
  obtain ⟨w,hw⟩ := T.graph_nonempty k p
  have hp := (T.graph k p).processCost T.valid (T.H (k+1)) (T.unit (k+1)) (T.state k w)
  have he : ((T.graph k p).asCell (T.H (k+1))).report T.P.K T.valid.pos
      T.P.R T.P.β T.P.lambdaMin (T.state k w) = T.state (k+1) w := by
    rw [state,T.edge_address hw]
  dsimp only at hp
  rw [he,← nsmul_eq_mul,← sum_const,← sum_add_distrib] at hp
  have hh e (h : e ∈ (T.graph k p).edges) :
      M.digitAddress (T.depth k) e = M.digitAddress (T.depth k) w :=
    (T.edge_address h).trans (T.edge_address hw).symm
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hp.trans_eq (sum_congr rfl ?_))
  · intro e h
    rw [energy,paid,T.state_before (hh e h),T.state_after (hh e h)]
    rfl
  · intro e h
    rw [stepEnergy,T.state_before (hh e h)]
    rfl

def ClosedAt (k : ℕ) (B : Finset (M.Point ℤ)) : Prop :=
  ∀ e ∈ B, (T.graph k (M.digitAddress (T.depth k) e)).edges ⊆ B

omit [Fintype X] [Fintype Y] in
theorem closed_lattice {k m : ℕ} (h : T.depth k ≤ m) (p : M.Point ℤ) :
    T.ClosedAt k (M.latticeCellFinset m p) := by
  intro e he f hf
  rw [M.mem_latticeCellFinset,← M.digitAddress_eq_iff] at he ⊢
  exact (M.listCell_ancestor h (T.edge_address hf)).trans he

theorem process_step {k : ℕ} {B : Finset (M.Point ℤ)} (hc : T.ClosedAt k B) :
    (∑ e ∈ B, (T.energy (k+1) e + T.paid k e)) ≤ ∑ e ∈ B, T.stepEnergy k e := by
  let a := M.digitAddress (T.depth k)
  have ha : ∀ e ∈ B, a e ∈ B.image a := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to ha,← sum_fiberwise_of_maps_to ha]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  have he : B.filter (fun e => a e = a w) = (T.graph k (a w)).edges := by
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨_,he⟩
      exact (M.mem_latticeCellFinset _ _ _).mpr ((M.digitAddress_eq_iff _ _ _).mp he)
    · exact fun h => ⟨hc _ hw h,T.edge_address h⟩
  rw [he]
  exact T.process_cell _ _

end ListTree
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel.ListTree

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X Y : Type*}
    [Fintype X] [Fintype Y] (T : M.ListTree X Y)

def changeBudget (P : ListParameters) (J : ℝ) :=
  (IncidenceListState.ListCostBound P + 2*(1+P.R)*(2*J))/P.price

theorem changeBudget_nonneg {P : ListParameters} (hp : P.Admissible) {J : ℝ} (hj : 0 ≤ J) :
    0 ≤ changeBudget P J := by
  have h := hp.price_pos
  unfold changeBudget IncidenceListState.ListCostBound
  positivity

theorem process_step_sum {k : ℕ} {B : Finset (M.Point ℤ)} (hc : T.ClosedAt k B) :
    (∑ e ∈ B, T.paid k e) ≤ (∑ e ∈ B, T.energy k e) - (∑ e ∈ B, T.energy (k+1) e) +
      2*(1+T.P.R)*(∑ e ∈ B, T.variation k e) := by
  have h := (T.process_step hc).trans (sum_le_sum fun e _ => T.energy_variation k e)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  linarith only [h]

theorem process_sum {b : ℕ} (hb : b ≤ T.K+1) {J : ℝ}
    (hv : ∀ e, (∑ k ∈ range (T.K+1), T.variation k e) ≤ 2*J)
    (B : Finset (M.Point ℤ)) (hc : ∀ k ≥ b, T.ClosedAt k B) :
    (∑ k ∈ Ico b (T.K+1), ∑ e ∈ B, T.paid k e) ≤
      T.P.price * (changeBudget T.P J*B.card) := by
  have h := sum_le_sum (s := Ico b (T.K+1))
    (fun k hk => T.process_step_sum (hc k (mem_Ico.mp hk).1))
  have htel : (∑ k ∈ Ico b (T.K+1),
      ((∑ e ∈ B, T.energy k e) - (∑ e ∈ B, T.energy (k+1) e))) =
      (∑ e ∈ B, T.energy b e) - (∑ e ∈ B, T.energy (T.K+1) e) := by
    have hi := sum_Ico_sub (fun k => ∑ e ∈ B, T.energy k e) hb
    rw [sum_sub_distrib] at hi ⊢
    linarith only [hi]
  rw [sum_add_distrib,htel,
    ← mul_sum,sum_comm (t := B) (f := fun k e => T.variation k e)] at h
  have he : (∑ e ∈ B, T.energy b e) ≤ ∑ _ ∈ B, IncidenceListState.ListCostBound T.P :=
    sum_le_sum fun e _ => IncidenceListState.edgeCost_bound T.valid (T.state_within b e) (T.unit b) _ _
  have hz : 0 ≤ (∑ e ∈ B, T.energy (T.K+1) e) :=
    sum_nonneg fun e _ => IncidenceListState.edgeCost_nonneg _ _ _ _ _
  have hw : (∑ e ∈ B, ∑ k ∈ Ico b (T.K+1), T.variation k e) ≤ ∑ _ ∈ B, 2*J := by
    refine sum_le_sum fun e _ => le_trans ?_ (hv e)
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) (fun _ _ _ => norm_nonneg _)
  refine h.trans ((add_le_add ((sub_le_self _ hz).trans he)
    (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,changeBudget,
    ← mul_assoc T.P.price,mul_div_cancel₀ _ T.valid.price_pos.ne']
  ring

end NilpotentActions.GradedModel.ListTree
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel.ListTree

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X Y : Type*}
    [Fintype X] [Fintype Y] (T : M.ListTree X Y)

def marked (U : Finset (M.Point ℤ)) : Finset M.CellLabel :=
  (((range (T.K+1)) ×ˢ U).filter fun p =>
    (T.state (p.1+1) p.2).reportedList ≠ (T.state p.1 p.2).reportedList).image
      fun p => (T.depth p.1,M.digitAddress (T.depth p.1) p.2)

theorem mem_marked {U : Finset (M.Point ℤ)} {k : ℕ} (hk : k ≤ T.K) {e : M.Point ℤ}
    (he : e ∈ U) (hc : (T.state (k+1) e).reportedList ≠ (T.state k e).reportedList) :
    (T.depth k,M.digitAddress (T.depth k) e) ∈ T.marked U :=
  mem_image.mpr ⟨(k,e),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hk),he⟩,hc⟩,rfl⟩

theorem marked_spec {U : Finset (M.Point ℤ)} (hu : ∀ k, T.ClosedAt k U)
    {q : M.CellLabel} (hq : q ∈ T.marked U) :
    ∃ k ≤ T.K, q.1 = T.depth k ∧ M.latticeCellFinset q.1 q.2 ⊆ U ∧
      ∀ e ∈ M.latticeCellFinset q.1 q.2, T.paid k e = T.P.price := by
  obtain ⟨⟨k,w⟩,hw,rfl⟩ := mem_image.mp hq
  obtain ⟨h,hc⟩ := mem_filter.mp hw
  obtain ⟨hk,hU⟩ := mem_product.mp h
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),rfl,hu k w hU,?_⟩
  intro e he
  have ha : M.digitAddress (T.depth k) e = M.digitAddress (T.depth k) w :=
    (M.digitAddress_eq_iff _ _ _).mpr ((M.mem_latticeCellFinset _ _ _).mp he)
  rw [paid,T.state_before ha,T.state_after ha,ite_eq_left hc]

set_option maxHeartbeats 900000 in
theorem packing_bound {U : Finset (M.Point ℤ)} (hu : ∀ k, T.ClosedAt k U)
    {J : ℝ} (hv : ∀ e, (∑ k ∈ range (T.K+1), T.variation k e) ≤ 2*J)
    {b : ℕ} (hb : b ≤ T.K+1) (B : Finset (M.Point ℤ)) (hc : ∀ k ≥ b, T.ClosedAt k B)
    (Q : Finset M.CellLabel) (hq : Q ⊆ T.marked U)
    (hs : ∀ q ∈ Q, M.latticeCellFinset q.1 q.2 ⊆ B)
    (hd : ∀ q ∈ Q, ∀ k, q.1 = T.depth k → b ≤ k) :
    ∑ q ∈ Q, M.cellVolume q ≤ changeBudget T.P J * B.card := by
  choose! f hf hg _ hp using (show ∀ q ∈ Q, ∃ k ≤ T.K, q.1 = T.depth k ∧
      M.latticeCellFinset q.1 q.2 ⊆ U ∧
        ∀ e ∈ M.latticeCellFinset q.1 q.2, T.paid k e = T.P.price from
    fun q h => T.marked_spec hu (hq h))
  let A := Q.sigma (fun q => M.latticeCellFinset q.1 q.2)
  let φ := fun p : Σ _ : M.CellLabel, M.Point ℤ => (f p.1,p.2)
  have hinj : Set.InjOn φ A := by
    rintro ⟨q,e⟩ hue ⟨r,u⟩ hru he
    obtain ⟨hq,heq⟩ := mem_sigma.mp hue
    obtain ⟨hr,hur⟩ := mem_sigma.mp hru
    obtain ⟨hk,rfl⟩ := Prod.mk.inj he
    have hh : q.1 = r.1 := (hg q hq).trans ((congrArg T.depth hk).trans (hg r hr).symm)
    have ha := (M.digitAddress_eq_iff q.1 e q.2).mpr ((M.mem_latticeCellFinset _ _ _).mp heq)
    have ha' := (M.digitAddress_eq_iff r.1 e r.2).mpr ((M.mem_latticeCellFinset _ _ _).mp hur)
    rw [hh] at ha
    have he' : q = r := Prod.ext hh (ha.symm.trans ha')
    subst r
    rfl
  have hm : A.image φ ⊆ Ico b (T.K+1) ×ˢ B := by
    refine image_subset_iff.mpr ?_
    rintro ⟨q,e⟩ h
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp h
    exact mem_product.mpr ⟨mem_Ico.mpr
      ⟨hd _ h₁ _ (hg _ h₁),Nat.lt_succ_of_le (hf _ h₁)⟩,hs _ h₁ h₂⟩
  apply le_of_mul_le_mul_left _ T.valid.price_pos
  refine le_trans ?_ (T.process_sum hb hv B hc)
  rw [← sum_product _ _ (fun p => T.paid p.1 p.2)]
  have he : T.P.price * (∑ q ∈ Q, M.cellVolume q) = ∑ _ ∈ A, T.P.price := by
    unfold A
    rw [sum_sigma,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_const,nsmul_eq_mul,M.card_latticeCellFinset,cellVolume,mul_comm]
    push_cast
    rfl
  rw [he]
  refine sum_le_sum_of_injOn φ hinj hm ?_ (fun _ _ _ => T.paid_nonneg _ _)
  rintro ⟨q,e⟩ h
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp h
  exact (hp _ h₁ _ h₂).symm.le

theorem packing {U : Finset (M.Point ℤ)} (hu : ∀ k, T.ClosedAt k U)
    {J : ℝ} (hv : ∀ e, (∑ k ∈ range (T.K+1), T.variation k e) ≤ 2*J) :
    M.ChangePacking (T.marked U) (changeBudget T.P J) ∧
      ∑ q ∈ T.marked U, M.cellVolume q ≤ changeBudget T.P J * U.card := by
  refine ⟨?_,T.packing_bound hu hv (Nat.zero_le _) U (fun k _ => hu k) _ (Subset.refl _)
    (fun _ h => (T.marked_spec hu h).choose_spec.2.2.1) (fun _ _ _ _ => Nat.zero_le _)⟩
  intro m p
  have he : ∃ k, T.depth k ≤ m := ⟨T.K+1,by simp [depth,markDepth]⟩
  let b := Nat.find he
  have hb : b ≤ T.K+1 := Nat.find_min' he (by simp [depth,markDepth])
  have hc (k : ℕ) (hk : b ≤ k) := T.closed_lattice ((T.depth_anti hk).trans (Nat.find_spec he)) p
  have hs (q) (hq : q ∈ M.marksUnder (T.marked U) m p) :
      M.latticeCellFinset q.1 q.2 ⊆ M.latticeCellFinset m p := by
    intro e h
    rw [mem_latticeCellFinset] at h ⊢
    exact (mem_filter.mp hq).2 h
  refine (T.packing_bound hu hv hb _ hc _ (filter_subset _ _) hs ?_).trans_eq ?_
  · intro q hq k h
    refine Nat.find_min' he ?_
    have hq' := card_le_card (hs q hq)
    rw [M.card_latticeCellFinset,M.card_latticeCellFinset,h] at hq'
    have hd : 0 < M.homogeneousDimension := by
      let _ := M.finiteIndex
      exact (M.positive M.xIndex).trans_le (single_le_sum
        (f := M.weight) (fun _ _ => Nat.zero_le _) (mem_univ M.xIndex))
    by_contra! hlt
    exact hq'.not_gt (pow_lt_pow_left₀ (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hlt)
      (Nat.zero_le _) hd.ne')
  · rw [M.card_latticeCellFinset]
    push_cast
    rfl

end NilpotentActions.GradedModel.ListTree
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws]

def CellResidual (n : ℕ) (F : M.TestEntry) (B : ℝ) : Prop :=
  ∀ p : M.Point ℤ, ∀ {X Y : Type u} [Fintype X] [Fintype Y] [DecidableEq Y],
    ∀ (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow),
    Function.Injective x → Function.Injective y →
      tileCountingNorm (M.incidenceWindow (M.latticeCellFinset n p) (M.chartTest F)
        ((2:ℝ)^n) x y) ≤ B

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

theorem sampleMap_box_bound {N : ℕ} {x : ℤ} {r : M.IncidenceRow}
    (h : (r,x) ∈ M.matrixBox N) :
    M.latticeGauge (M.sampleMap (x,r)) ≤ M.productTileRadius*N := by
  obtain ⟨hy,hx,hv⟩ := (M.mem_matrixBox N _).mp h
  change M.latticeGauge (M.xAxis x * M.yAxis r.1 * r.2.val) ≤ _
  have hg := zero_le_one.trans M.one_le_gaugeConstant
  have hb : |(x:ℝ)|+|(r.1:ℝ)| ≤ 3*N := by
    change |x| ≤ (N:ℤ) at hx
    change |r.1| ≤ (N:ℤ) at hy
    exact_mod_cast (show |x|+|r.1| ≤ 3*(N:ℤ) by omega)
  have hbase := M.latticeGauge_mul (M.xAxis x) (M.yAxis r.1)
  rw [M.latticeGauge_coordinateAxis _ M.xWeight,M.latticeGauge_coordinateAxis _ M.yWeight] at hbase
  refine (M.latticeGauge_mul _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hbase.trans (mul_le_mul_of_nonneg_left hb hg))
    (M.latticeGauge_le_of_verticalBox hv)) hg).trans_eq (by unfold productTileRadius; ring)

omit [M.AxisLaws] in
theorem one_le_band_constant :
    1 ≤ M.matrixBallConstant M.productTileRadius := by
  have hg := M.one_le_gaugeConstant
  have hr := M.productTileRadius_nonneg
  unfold matrixBallConstant
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ ?_)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem rootSupport :
    ∃ B ≥ (0:ℝ), ∀ m N : ℕ, 2^m ≤ N → ∃ U : Finset (M.Point ℤ),
      U.Nonempty ∧ (U.card:ℝ) ≤ B * M.bandVolume N ∧
      (∀ e ∈ U, ∀ f, M.digitAddress m f = M.digitAddress m e → f ∈ U) ∧
      ∀ x r, (r,x) ∈ M.matrixBox N → M.sampleMap (x,r) ∈ U := by
  obtain ⟨C,hC,h⟩ := M.meetingRoots
  have hr := M.productTileRadius_nonneg
  refine ⟨C*M.productTileRadius^M.homogeneousDimension,by positivity,?_⟩
  intro m N hm
  have hr' : 1 ≤ M.productTileRadius := by
    have hg := M.one_le_gaugeConstant
    exact one_le_mul_of_one_le_of_one_le hg (by linarith)
  have hR : (2:ℝ)^m ≤ M.productTileRadius*N :=
    le_trans (by exact_mod_cast hm : (2:ℝ)^m ≤ N) (le_mul_of_one_le_left (by positivity) hr')
  obtain ⟨S,hS,hs⟩ := h m hR 1
  let U := S.biUnion (M.latticeCellFinset m)
  have hu (e : M.Point ℤ) : e ∈ U ↔ M.digitAddress m e ∈ S := by
    simp only [U,mem_biUnion,mem_latticeCellFinset,← digitAddress_eq_iff]
    simp
  have hu' (e : M.Point ℤ) (he : M.gaugeDist (M.latticeReal e) 1 ≤ M.productTileRadius*N) :
      e ∈ U :=
    (hu e).mpr ((hs _).mpr ⟨e,(M.digitAddress_eq_iff m _ _).mp rfl,he⟩)
  refine ⟨U,⟨1,hu' _ ?_⟩,?_,?_,?_⟩
  · rw [M.latticeReal_one,gaugeDist,inv_one,mul_one,(M.gauge_eq_zero_iff 1).mpr rfl]
    positivity
  · unfold U
    rw [M.digitCellUnion_card]
    rw [mul_pow,← mul_assoc] at hS
    exact hS.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) M.one_le_band_constant) (by positivity))
  · intro e he f hf
    rw [hu,hf]
    exact (hu e).mp he
  · intro x r h
    apply hu'
    rw [gaugeDist,inv_one,mul_one]
    exact M.sampleMap_box_bound h

theorem chartTest_rows (F : M.TestEntry) (e : M.Point ℤ) :
    M.chartTest F e = F (M.incidenceRowX e).1 (M.incidenceRowY e) := by
  obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective e
  rw [chartTest,Equiv.symm_apply_apply,(M.sampleMap_rows x r).1,(M.sampleMap_rows x r).2]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

abbrev RowFactors := List ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ))

def listKernel (L : ℕ → M.Point ℤ → M.RowFactors) (k : ℕ) : M.TestEntry :=
  fun x r => reportedValue (L k (M.sampleMap (x,r))) (M.referenceRow x r) r

theorem chart_listKernel (L : ℕ → M.Point ℤ → M.RowFactors) (k : ℕ) (e : M.Point ℤ) :
    M.chartTest (M.listKernel L k) e =
      reportedValue (L k e) (M.incidenceRowX e) (M.incidenceRowY e) := by
  obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective e
  rw [chartTest,Equiv.symm_apply_apply,(M.sampleMap_rows x r).1,(M.sampleMap_rows x r).2]
  rfl

structure ListResult (ℓ K N : ℕ) (H : ℕ → M.TestEntry) (A B : ℝ) where
  L : ℕ → M.Point ℤ → M.RowFactors
  initial : ∀ e, L 0 e = []
  length : ∀ k e, 1+((L k e).length:ℝ) ≤ B
  factors : ∀ k e, ∀ p ∈ L k e, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1
  U : Finset (M.Point ℤ)
  volume : (U.card:ℝ) ≤ B*M.bandVolume N
  outside : ∀ k e, e ∉ U → L k e = []
  same : ∀ k e f, M.digitAddress (markDepth ℓ K k) e = M.digitAddress (markDepth ℓ K k) f →
    L k e = L k f ∧ L (k+1) e = L (k+1) f
  T : Finset M.CellLabel
  packing : M.ChangePacking T B
  total : ∑ q ∈ T, M.cellVolume q ≤ B*M.bandVolume N
  change : ∀ k ≤ K, ∀ e, L k e ≠ L (k+1) e →
    (markDepth ℓ K k,M.digitAddress (markDepth ℓ K k) e) ∈ T
  residual : ∀ k ≤ K, M.CellResidual (markDepth ℓ K k) (H (k+1)-M.listKernel L (k+1)) A

omit [M.AxisLaws] in
theorem reportedValue_norm (W : M.RowFactors)
    (hW : ∀ p ∈ W, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1) (x y : M.IncidenceRow) :
    ‖reportedValue W x y‖ ≤ W.length := by
  unfold reportedValue
  induction W with
  | nil => simp
  | cons p a ih =>
    have h := hW p (List.mem_cons_self ..)
    have hh : ‖p.1 x * p.2 y‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h.2 y)).trans (h.1 x)
    have ha := ih (fun p hp => hW p (List.mem_cons_of_mem _ hp))
    simpa [add_comm] using (norm_add_le _ _).trans (add_le_add hh ha)

namespace ListResult

variable {M} {ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A B : ℝ}
    (W : M.ListResult ℓ K N H A B)

def C := M.listKernel W.L

omit [M.AxisLaws] in
theorem C_initial : W.C 0 = 0 := by
  funext x r
  simp [C,listKernel,W.initial,reportedValue]

omit [M.AxisLaws] in
theorem bound (hu : ∀ j x r, ‖H j x r‖ ≤ 1) (j k : ℕ) (x r) :
    ‖(H j-W.C k) x r‖ ≤ B :=
  (norm_sub_le _ _).trans ((add_le_add (hu j x r)
    (M.reportedValue_norm _ (W.factors k (M.sampleMap (x,r))) _ _)).trans (W.length k _))

theorem chart_change (k : ℕ) (hk : k ≤ K) (e : M.Point ℤ)
    (h : M.chartTest (W.C k) e ≠ M.chartTest (W.C (k+1)) e) :
    (markDepth ℓ K k,M.digitAddress (markDepth ℓ K k) e) ∈ W.T := by
  refine W.change k hk e fun h' => h ?_
  unfold C
  rw [chart_listKernel,chart_listKernel,h']

end ListResult

namespace ListTree

variable {M} {X Y : Type u} [Fintype X] [Fintype Y] (T : M.ListTree X Y)
    (U : Finset (M.Point ℤ)) (a : M.IncidenceRow → X) (b : M.IncidenceRow → Y)

def lists (k : ℕ) (e : M.Point ℤ) : M.RowFactors :=
  if e ∈ U then (T.state k e).reportedList.map fun p => (p.1 ∘ a,p.2 ∘ b) else []

omit [M.AxisLaws] in
theorem lists_zero (e : M.Point ℤ) : T.lists U a b 0 e = [] := by
  simp [lists,state,IncidenceListState.initial,IncidenceListState.reportedList]

omit [M.AxisLaws] in
theorem lists_length (k : ℕ) (e : M.Point ℤ) : (T.lists U a b k e).length ≤ T.P.R := by
  unfold lists
  split
  · rw [List.length_map,IncidenceListState.reportedList,List.length_map,
      ← IncidenceListState.additions_eq_length]
    exact (T.state_within k e).2
  · simp

omit [M.AxisLaws] in
theorem lists_factors (k : ℕ) (e : M.Point ℤ) :
    ∀ p ∈ T.lists U a b k e, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1 := by
  intro p hp
  have hw := (T.state_within k e).1
  unfold lists at hp
  split at hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := (T.state k e).reportedKernel_factor_bounds T.P.δ T.valid.pos.le T.valid.small
      (fun p h => (hw p h).1) (fun p h => (hw p h).2) q hq
    exact ⟨fun x => h.1 (a x),fun y => h.2 (b y)⟩
  · simp at hp

omit [M.AxisLaws] in
theorem lists_same (hu : ∀ k, T.ClosedAt k U) (k : ℕ) (e f : M.Point ℤ)
    (h : M.digitAddress (T.depth k) e = M.digitAddress (T.depth k) f) :
    T.lists U a b k e = T.lists U a b k f ∧
      T.lists U a b (k+1) e = T.lists U a b (k+1) f := by
  have hf : e ∈ U ↔ f ∈ U := by
    have hh (e f : M.Point ℤ) (he : e ∈ U)
        (h : M.digitAddress (T.depth k) f = M.digitAddress (T.depth k) e) : f ∈ U :=
      hu k e he ((M.mem_latticeCellFinset _ _ _).mpr ((M.digitAddress_eq_iff _ _ _).mp h))
    exact ⟨fun he => hh e f he h.symm,fun he => hh f e he h⟩
  simp only [lists,hf,T.state_before h,T.state_after h,and_self]

omit [M.AxisLaws] in
theorem lists_change (k : ℕ) (hk : k ≤ T.K) (e : M.Point ℤ)
    (h : T.lists U a b k e ≠ T.lists U a b (k+1) e) :
    (T.depth k,M.digitAddress (T.depth k) e) ∈ T.marked U := by
  refine T.mem_marked hk (by by_contra he; exact h (by simp [lists,he])) ?_
  exact fun hh => h (by simp [lists,hh])

theorem lists_value {k : ℕ} {e : M.Point ℤ} (he : e ∈ U)
    (ha : a (M.incidenceRowX e) = T.x e) (hb : b (M.incidenceRowY e) = T.y e) :
    M.chartTest (M.listKernel (T.lists U a b) k) e =
      (T.state k e).reportedKernel (T.x e) (T.y e) := by
  rw [M.chart_listKernel,lists,ite_eq_left he]
  simp [reportedValue,IncidenceListState.reportedKernel,Function.comp_def,ha,hb]

end ListTree
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 1000000 in
/-- Enlarge each projected row to a segment of length 2^n in the
opposite horizontal direction, staying in one ball of radius O(2^n). -/
theorem cellProjection_bound :
    ∃ U ≥ (0:ℝ), ∀ (n : ℕ) (p : M.Point ℤ) (π : M.Point ℤ → M.IncidenceRow),
      ∀ i : M.Index, M.weight i = 1 →
      (∀ z e, π (M.coordinateAxis i z*e) = π e) →
      M.cellRowMass n * (((M.latticeCellFinset n p).image π).card:ℝ) ≤ U := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,hdiam⟩ := M.realIncidenceCell_diameter
  let B := M.gaugeConstant*(1+C)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant
    (le_add_of_nonneg_right hC)
  have hg := zero_le_one.trans M.one_le_gaugeConstant
  let U := (3:ℝ)^Fintype.card M.Index * (2*M.gaugeConstant*B)^M.homogeneousDimension
  refine ⟨U,by unfold U; positivity,?_⟩
  intro n p π i hi hπ
  let S := M.latticeCellFinset n p
  let t := (2:ℝ)^n
  let W := S.image π
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have hS : S.Nonempty := by
    rw [← card_pos,M.card_latticeCellFinset]
    positivity
  obtain ⟨g,hg'⟩ := hS
  choose! f hf he using (show ∀ a ∈ W, ∃ u ∈ S, π u = a from fun _ h => mem_image.mp h)
  let A := W ×ˢ range (2^n)
  let F := fun a : M.IncidenceRow × ℕ => M.coordinateAxis i (a.2:ℤ)*f a.1
  have hinj : Set.InjOn F A := by
    rintro ⟨r,u⟩ hr ⟨s,v⟩ hs h
    obtain ⟨hr,_⟩ := mem_product.mp hr
    obtain ⟨hs,_⟩ := mem_product.mp hs
    change M.coordinateAxis i (u:ℤ)*f r = M.coordinateAxis i (v:ℤ)*f s at h
    have h' := congrArg π h
    rw [hπ,hπ,he r hr,he s hs] at h'
    subst s
    have ha := congrArg (fun x : M.Point ℤ => x.coord i) (mul_right_cancel h)
    simp [coordinateAxis] at ha
    rw [ha]
  have hm (e) (h : e ∈ A.image F) : M.gaugeDist (M.latticeReal e) (M.latticeReal g) ≤ B*t := by
    obtain ⟨⟨r,u⟩,ha,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hu⟩ := mem_product.mp ha
    have hd := hdiam n p _ _ ((M.latticeReal_mem_realIncidenceCell n p _).mpr
      ((M.mem_latticeCellFinset n p _).mp (hf r hr)))
      ((M.latticeReal_mem_realIncidenceCell n p _).mpr ((M.mem_latticeCellFinset n p _).mp hg'))
    rw [gaugeDist_latticeReal] at hd ⊢
    change M.latticeGauge (M.coordinateAxis i (u:ℤ)*f r*g⁻¹) ≤ _
    rw [mul_assoc]
    refine (M.latticeGauge_mul _ _).trans ?_
    rw [M.latticeGauge_coordinateAxis _ hi,Int.cast_natCast,Nat.abs_cast]
    have hu' : (u:ℝ) ≤ t := by unfold t; exact_mod_cast (mem_range.mp hu).le
    unfold B
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hu' hd) hg
  have h := M.lattice_count_real_center (one_le_mul_of_one_le_of_one_le hB ht)
    (M.latticeReal g) (A.image F) hm
  rw [card_image_of_injOn hinj,card_product,card_range] at h
  push_cast at h
  have hq : 1 ≤ M.homogeneousDimension :=
    (M.positive M.xIndex).trans_le (single_le_sum
      (f := M.weight) (fun _ _ => Nat.zero_le _) (mem_univ M.xIndex))
  change (t^(M.homogeneousDimension-1))⁻¹*(W.card:ℝ) ≤ U
  rw [inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht'
  refine h.trans_eq ?_
  unfold U
  rw [← mul_assoc (2*M.gaugeConstant) B t,mul_pow]
  rw [mul_right_comm (t^(M.homogeneousDimension-1)) _ t,← pow_succ,Nat.sub_add_cancel hq]
  ring

theorem cellRowCounts [M.AxisLaws] :
    ∃ U ≥ (0:ℝ), ∀ (n : ℕ) (p : M.Point ℤ),
      M.cellRowMass n * (((M.latticeCellFinset n p).image M.incidenceRowX).card:ℝ) ≤ U ∧
      M.cellRowMass n * (((M.latticeCellFinset n p).image M.incidenceRowY).card:ℝ) ≤ U := by
  obtain ⟨U,hU,h⟩ := M.cellProjection_bound
  exact ⟨U,hU,fun n p =>
    ⟨h n p _ _ M.yWeight M.incidenceRowX_leftY,h n p _ _ M.xWeight M.incidenceRowY_leftX⟩⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

def CellPower (m : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : M.Point ℤ) {S : Finset (M.Point ℤ)}, S ⊆ M.latticeCellFinset n p →
    ∀ {X Y : Type u} [Fintype X] [Fintype Y] [DecidableEq Y],
    ∀ (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow),
    Function.Injective x → Function.Injective y → ∀ J : M.Point ℤ → ℂ,
      let A := (M.incidenceWindow S J ((2:ℝ)^n) x y).toEuclideanLin.toContinuousLinearMap
      ‖A‖^(2*m) ≤ C*(M.cellEdgeMass n*∑ e ∈ S, ‖J e‖^(2*m)) ∧
      ‖A‖^(2*(2*m)) ≤ C^2*(M.cellEdgeMass n*∑ e ∈ S, ‖J e‖^(2*(2*m)))

set_option maxHeartbeats 1200000 in
theorem cellPower [M.BracketLaws] : ∃ m ≥ 4, ∃ C ≥ (0:ℝ), M.CellPower m C := by
  obtain ⟨m,hm,C,hC,h⟩ := M.incidenceSchatten zero_le_one zero_le_one
  refine ⟨m,hm,C,hC,?_⟩
  intro n p S hs X Y _ _ _ x y hx hy J A
  let a := M.dilate ((2:ℤ)^n) p
  let U := S.map (Equiv.mulRight a⁻¹).toEmbedding
  have hU : M.cellEdgeMass n*(U.card:ℝ) ≤ 1 := by
    rw [show U.card = S.card from card_map _]
    have hv := M.cellMass_probability n p
    rw [sum_const,nsmul_eq_mul,mul_comm] at hv
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs))
      (by unfold cellEdgeMass; positivity)).trans_eq hv
  have ht : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have he (g) (hg : g ∈ U) (b) : |(M.cycleCoord b g : ℝ)| ≤ 1*(2:ℝ)^n := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hg
    have hz' := (M.mem_latticeCellFinset _ _ _).mp (hs hz)
    obtain ⟨v,rfl⟩ := hz'
    change |(M.cycleCoord b (M.cellDivision n (v,p)*a⁻¹) : ℝ)| ≤ _
    rw [cellDivision_apply,show M.dilate ((2:ℤ)^n) p = a by rfl,mul_inv_cancel_right,one_mul]
    let i := if b then M.yIndex else M.xIndex
    have hi : M.weight i = 1 := by unfold i; split; exact M.yWeight; exact M.xWeight
    have hb := M.cellPoint_coord_weight_one n v hi
    have hp : 0 ≤ ((M.cellPoint n v).coord i:ℝ) := by exact_mod_cast hb.1
    rw [cycleCoord,abs_of_nonneg hp]
    exact_mod_cast hb.2.le
  have hb := h ht U (fun e => J (e*a)) he hU _ _
    ((M.incidenceRowX_translate a⁻¹).injective.comp hx)
    ((M.incidenceRowY_translate a⁻¹).injective.comp hy)
  unfold A
  rw [M.band_translate S J _ x y a]
  dsimp only at hb
  simp only [U,sum_map,Equiv.toEmbedding_apply,show ∀ z, (Equiv.mulRight a⁻¹) z = z*a⁻¹
    from fun _ => rfl,inv_mul_cancel_right,mul_one] at hb
  exact ⟨(opNorm_pow_le_singularSum _ (show 0 < 2*m by omega)).trans hb.1,hb.2.2⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

def CellRectangle (m : ℕ) (D U : ℝ) : Prop :=
  ∀ (n : ℕ) (q : M.Point ℤ) {X Y : Type u} [Fintype X] [Fintype Y],
  ∀ (rowX : X → M.IncidenceRow) (rowY : Y → M.IncidenceRow)
    (ix : M.Point ℤ → X) (iy : M.Point ℤ → Y),
  Function.Injective rowX → Function.Injective rowY →
  (∀ g ∈ M.latticeCellFinset n q, rowX (ix g) = M.incidenceRowX g) →
  (∀ g ∈ M.latticeCellFinset n q, rowY (iy g) = M.incidenceRowY g) →
  ∀ (E : Finset X) (F : Finset Y),
  let ν := (((2:ℝ)^n)^M.rowDimension)⁻¹
  (ν*E.card)*(ν*F.card) ≤ U →
  M.cellEdgeMass n*((M.latticeCellFinset n q).filter fun g => ix g ∈ E ∧ iy g ∈ F).card ≤
    D*((ν*E.card)*(ν*F.card))^(1/2+1/(4*(m : ℝ)))

/-- The rectangle bound for translated cells uses the same exponent m
as both Schatten estimates in `CellPower`. -/
theorem cellRectangle {m : ℕ} (hm : 4 ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (hSchatten : M.CellPower m C) (U : ℝ) :
    ∃ D ≥ (0:ℝ), M.CellRectangle m D U := by
  let r : ℝ := (2*m : ℕ)
  have hr : 1 < r := by
    have hn : 1 < 2*m := by omega
    change (1 : ℝ) < ((2*m : ℕ) : ℝ)
    exact_mod_cast hn
  let α : ℝ := 1-1/r
  let a : ℝ := (2*α)⁻¹
  let b : ℝ := 1/2+1/(2*r)
  let D := (C^(1/r))^α⁻¹*(max 1 U)^(a-b)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro n q X Y fX fY rowX rowY ix iy hX hY hx hy E F ν hZBound
  let S := M.latticeCellFinset n q
  let t := (2:ℝ)^n
  have ht : (1:ℝ) ≤ t := one_le_pow₀ (by norm_num)
  let T := S.filter fun g => ix g ∈ E ∧ iy g ∈ F
  have hSub : T ⊆ S := filter_subset _ _
  let μ := (t^M.homogeneousDimension)⁻¹
  let p := μ*T.card
  let Z := (ν*E.card)*(ν*F.card)
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let H : Matrix X Y ℂ := fun x y => M.incidenceEntry T (fun _ => 1) t (rowX x) (rowY y)
  let A := H.toEuclideanLin
  have hPair := M.incidence_rectangle_pair T rowX rowY hX hY ix iy
    (fun g hg => hx g (hSub hg)) (fun g hg => hy g (hSub hg)) E F
    (fun g hg => (mem_filter.mp hg).2.1) (fun g hg => (mem_filter.mp hg).2.2) ht'
  change inner ℂ (rowIndicator E ν) (A (rowIndicator F ν)) = (p : ℂ) at hPair
  have hTest : p ≤ ‖A.toContinuousLinearMap‖*Real.sqrt Z := by
    have hInner := norm_inner_le_norm (𝕜 := ℂ) (rowIndicator E ν) (A (rowIndicator F ν))
    rw [hPair,Complex.norm_real,Real.norm_of_nonneg hp] at hInner
    refine hInner.trans ?_
    refine (mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm (rowIndicator F ν))
      (norm_nonneg _)).trans_eq ?_
    rw [rowIndicator_norm E hν,rowIndicator_norm F hν,mul_left_comm,
      ← Real.sqrt_mul (mul_nonneg hν (by positivity))]
  have hPow := (hSchatten n q hSub rowX rowY hX hY (fun _ => 1)).1
  change ‖A.toContinuousLinearMap‖^(2*m) ≤ C*(μ*∑ e ∈ T, ‖(1:ℂ)‖^(2*m)) at hPow
  simp only [norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hPow
  have hOp : ‖A.toContinuousLinearMap‖ ≤ C^(1/r)*p^(1/r) := by
    rw [← Real.mul_rpow hC hp,one_div]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (mul_nonneg hC hp) (by linarith : 0 < r)).mpr
    simpa only [r,Real.rpow_natCast] using hPow
  have hRes := rectangle_power_bound hr hp hZ (Real.rpow_nonneg hC _) hZBound
    (hTest.trans (mul_le_mul_of_nonneg_right hOp (Real.sqrt_nonneg Z)))
  change p ≤ D*Z^(1/2+1/(4*(m : ℝ)))
  convert hRes using 3
  dsimp [r]
  push_cast
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

def rowRead {I R : Type*} [Fintype I] (x : I → R) (f : I → ℂ) (r : R) :=
  ∑ i, if r = x i then f i else 0

theorem rowRead_self {I R : Type*} [Fintype I] {x : I → R} (hx : Function.Injective x)
    (f : I → ℂ) (i : I) : rowRead x f (x i) = f i := by
  simp [rowRead,hx.eq_iff]

theorem rowRead_contract {I R J : Type*} [Fintype I] [Fintype J] {x : I → R} {y : J → R}
    (hx : Function.Injective x) (hy : Function.Injective y) (f : EuclideanSpace ℂ I) :
    ‖(WithLp.toLp 2 (fun j => rowRead x f (y j)) : EuclideanSpace ℂ J)‖ ≤ ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  let H := fun r => ‖rowRead x f r‖^2
  calc
    _ = ∑ r ∈ univ.image y, H r := (sum_image hy.injOn).symm
    _ ≤ ∑ r ∈ univ.image x ∪ univ.image y, H r :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)
    _ = ∑ r ∈ univ.image x, H r := by
      symm
      refine sum_subset subset_union_left fun r _ hr => ?_
      have hn (i) : r ≠ x i := fun h => hr (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
      simp [H,rowRead,hn]
    _ = _ := by rw [sum_image hx.injOn]; simp only [H,rowRead_self hx]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq Y] [DecidableEq B]

theorem incidenceWindow_pair (S : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ) (s : ℝ)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow)
    (f : EuclideanSpace ℂ X) (g : EuclideanSpace ℂ Y) :
    inner ℂ f ((M.incidenceWindow S R s x y).toEuclideanLin g) =
      ∑ e ∈ S, star (rowRead x f (M.incidenceRowX e)) *
        (R e/(s:ℂ)) * rowRead y g (M.incidenceRowY e) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  change (∑ i, star (f i)*(∑ j, M.incidenceEntry S R s (x i) (y j)*g j)) = _
  simp only [incidenceEntry,sum_mul,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset Y)) (t := S)]
  rw [sum_comm (s := (univ : Finset X)) (t := S)]
  refine sum_congr rfl fun e _ => ?_
  rw [rowRead,rowRead,star_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : M.incidenceRowX e = x i <;> by_cases h' : M.incidenceRowY e = y j <;>
    simp [h,h',mul_assoc]

theorem incidenceWindow_restrict (S : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ) (s : ℝ)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) (a : A → M.IncidenceRow)
    (b : B → M.IncidenceRow) (hx : Function.Injective x) (hy : Function.Injective y)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h₁ : ∀ e ∈ S, ∃ i, a i = M.incidenceRowX e)
    (h₂ : ∀ e ∈ S, ∃ j, b j = M.incidenceRowY e) :
    tileCountingNorm (M.incidenceWindow S R s x y) ≤ tileCountingNorm (M.incidenceWindow S R s a b) := by
  let T := (M.incidenceWindow S R s a b).toEuclideanLin.toContinuousLinearMap
  apply opNorm_of_unit_pairs _ (norm_nonneg _)
  intro f g hf hg
  let u : EuclideanSpace ℂ A := WithLp.toLp 2 fun i => rowRead x f (a i)
  let v : EuclideanSpace ℂ B := WithLp.toLp 2 fun j => rowRead y g (b j)
  have hu : ‖u‖ ≤ 1 := (rowRead_contract hx ha f).trans_eq hf
  have hv : ‖v‖ ≤ 1 := (rowRead_contract hy hb g).trans_eq hg
  have he : inner ℂ f ((M.incidenceWindow S R s x y).toEuclideanLin g) =
      inner ℂ u ((M.incidenceWindow S R s a b).toEuclideanLin v) := by
    rw [incidenceWindow_pair,incidenceWindow_pair]
    refine sum_congr rfl fun e h => ?_
    obtain ⟨i,hi⟩ := h₁ e h
    obtain ⟨j,hj⟩ := h₂ e h
    rw [← hi,← hj,rowRead_self ha,rowRead_self hb]
  refine le_trans (le_of_eq (congrArg norm he)) ?_
  exact (norm_inner_le_norm u (T v)).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
    ((T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem extend_cell_test {E X A : Type*} (S : Finset E) (x : E → X) (a : E → A)
    (ha : ∀ e ∈ S, ∀ f ∈ S, x e = x f → a e = a f)
    (u : A → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ g : X → ℂ, (∀ i, ‖g i‖ ≤ 1) ∧ ∀ e ∈ S, g (x e) = u (a e) := by
  let g := fun i => if h : ∃ e ∈ S, x e = i then u (a h.choose) else 0
  refine ⟨g,fun i => ?_,?_⟩
  · unfold g
    split
    · exact hu _
    · simp
  · intro e he
    have h : ∃ v ∈ S, x v = x e := ⟨e,he,rfl⟩
    rw [show g (x e) = _ from dite_eq_left h,ha _ h.choose_spec.1 _ he h.choose_spec.2]

theorem cell_fiber_rename {E X A : Type*} (S : Finset E) (x : E → X) (a : E → A)
    (ha : ∀ e ∈ S, ∀ f ∈ S, x e = x f ↔ a e = a f)
    (F : E → ℝ) (K μ : ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    (hF : ∀ i, (∑ e ∈ S.filter (fun e => x e = i), F e) ≤
      K^2*∑ _ ∈ S.filter (fun e => x e = i), μ)
    (hm : ∀ j, (∑ _ ∈ S.filter (fun e => a e = j), μ) ≤ ν) (j : A) :
    (∑ e ∈ S.filter (fun e => a e = j), F e) ≤ K^2*ν := by
  rcases (S.filter fun e => a e = j).eq_empty_or_nonempty with h | ⟨w,hw⟩
  · rw [h,sum_empty]
    positivity
  obtain ⟨hw',rfl⟩ := mem_filter.mp hw
  have he : S.filter (fun e => x e = x w) = S.filter (fun e => a e = a w) :=
    filter_congr fun e h => ha e h w hw'
  have hv := hF (x w)
  rw [he] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (hm _) (sq_nonneg _))

namespace CellGraph

variable {E X Y : Type*} [Fintype X] [Fintype Y] (c : CellGraph E X Y)

theorem fiber_sumX (f : X → Y → ℝ) (a : X) :
    (∑ e ∈ c.edges.filter (fun e => c.x e = a), c.μ * f (c.x e) (c.y e)) =
      ∑ b, c.mass a b * f a b := by
  have h := c.mass_sum fun i j => if i = a then f i j else 0
  rw [sum_filter]
  simpa [mul_ite] using h.symm

theorem fiber_sumY (f : X → Y → ℝ) (b : Y) :
    (∑ e ∈ c.edges.filter (fun e => c.y e = b), c.μ * f (c.x e) (c.y e)) =
      ∑ a, c.mass a b * f a b := by
  have h := c.mass_sum fun i j => if j = b then f i j else 0
  rw [sum_filter]
  simpa [mul_ite] using h.symm

theorem fiber_conditions {K : ℝ} {H : X → Y → ℂ} {S : IncidenceListState X Y}
    (hf : cellFibreBound c.mass (c.asCell H).rowX (c.asCell H).rowY K H S) :
    (∀ a, (∑ e ∈ c.edges.filter (fun e => c.x e = a), c.μ * ‖S.residual H (c.x e) (c.y e)‖^2)
       ≤ K^2 * ∑ _ ∈ c.edges.filter (fun e => c.x e = a), c.μ) ∧
    (∀ b, (∑ e ∈ c.edges.filter (fun e => c.y e = b), c.μ * ‖S.residual H (c.x e) (c.y e)‖^2)
       ≤ K^2 * ∑ _ ∈ c.edges.filter (fun e => c.y e = b), c.μ) := by
  constructor
  · intro a
    have hm := c.fiber_sumX (fun _ _ => 1) a
    simp only [mul_one] at hm
    rw [c.fiber_sumX (fun a b => ‖S.residual H a b‖^2),hm]
    exact hf.1 a
  · intro b
    have hm := c.fiber_sumY (fun _ _ => 1) b
    simp only [mul_one] at hm
    rw [c.fiber_sumY (fun a b => ‖S.residual H a b‖^2),hm]
    exact hf.2 b

theorem tests {A B : Type*} {δ : ℝ} {H : X → Y → ℂ} {S : IncidenceListState X Y}
    (ht : cellBoundedTests c.mass δ H S) (a : E → A) (b : E → B)
    (ha : ∀ e ∈ c.edges, ∀ f ∈ c.edges, c.x e = c.x f → a e = a f)
    (hb : ∀ e ∈ c.edges, ∀ f ∈ c.edges, c.y e = c.y f → b e = b f)
    (u : A → ℂ) (v : B → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖residualPair c.edges a b (fun _ => c.μ)
      (fun e => S.residual H (c.x e) (c.y e)) u v‖ ≤ δ := by
  obtain ⟨f,hf,he⟩ := extend_cell_test _ _ _ ha u hu
  obtain ⟨g,hg,hg'⟩ := extend_cell_test _ _ _ hb v hv
  have h := ht f g hf hg
  unfold testCorrelation at h
  simp only [mul_assoc] at h
  rw [c.mass_sum_complex (fun i j => S.residual H i j * (star (f i)*g j))] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  exact sum_congr rfl fun e h => by rw [he e h,hg' e h]; ring

theorem exclusion {β : ℝ} {S : IncidenceListState X Y} (h : cellExcludedMass c.mass S ≤ β) :
    c.μ * (c.edges.filter fun e => (S.activeX (c.x e) && S.activeY (c.y e)) = false).card ≤ β := by
  refine le_trans (le_of_eq ?_) h
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter,cellExcludedMass]
  have he := c.mass_sum fun i j => if S.activeX i && S.activeY j then 0 else 1
  simp only [mul_ite,mul_zero,mul_one] at he
  rw [he]
  refine sum_congr rfl fun e _ => ?_
  cases hx : S.activeX (c.x e) <;> cases hy : S.activeY (c.y e) <;> simp

end CellGraph
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]
    {X Y : Type u} [Fintype X] [Fintype Y]

structure FitsCell (n : ℕ) (p : M.Point ℤ) (c : CellGraph (M.Point ℤ) X Y)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) : Prop where
  edges : c.edges = M.latticeCellFinset n p
  mass : c.μ = M.cellEdgeMass n
  rowX : Function.Injective x
  rowY : Function.Injective y
  vertexX : ∀ e ∈ c.edges, x (c.x e) = M.incidenceRowX e
  vertexY : ∀ e ∈ c.edges, y (c.y e) = M.incidenceRowY e

def CellActive (q : ℕ) (A : ℝ) : Prop :=
  ∀ (n : ℕ) (p : M.Point ℤ) {X Y : Type u} [Fintype X] [Fintype Y]
    (c : CellGraph (M.Point ℤ) X Y) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow),
    M.FitsCell n p c x y → ∀ (H : X → Y → ℂ) (S : IncidenceListState X Y) {K δ : ℝ},
    0 ≤ K → 0 ≤ δ →
    cellFibreBound c.mass (c.asCell H).rowX (c.asCell H).rowY K H S →
    cellBoundedTests c.mass δ H S →
    let R (e : M.Point ℤ) := S.residual H (c.x e) (c.y e)
    let τ := 1/(2*((q:ℝ)+1))
    tileCountingNorm (M.incidenceWindow c.edges R ((2:ℝ)^n) x y) ≤ A*(K^(1-τ)*δ^τ)

omit [M.AxisLaws] in
theorem local_vertex_map (S : Finset (M.Point ℤ)) (hs : S.Nonempty)
    (f : M.Point ℤ → M.IncidenceRow) :
    ∃ a : M.Point ℤ → S.image f, ∀ e ∈ S, (a e).val = f e := by
  obtain ⟨w,hw⟩ := hs
  refine ⟨fun e => if h : e ∈ S then ⟨f e,mem_image_of_mem _ h⟩ else
    ⟨f w,mem_image_of_mem _ hw⟩,?_⟩
  intro e he
  simp [he]

set_option maxHeartbeats 1600000 in
theorem cellActive {m : ℕ} (hm : 4 ≤ m) {C : ℝ} (hC : 0 ≤ C) (hc : M.CellPower m C) :
    ∃ A ≥ (0:ℝ), M.CellActive (2*(2*m)) A := by
  obtain ⟨U,hU,hu⟩ := M.cellRowCounts
  obtain ⟨D,hD,hd⟩ := M.cellRectangle hm hC hc (U*U)
  let q := 2*(2*m)
  let τ : ℝ := 1/(2*((q:ℝ)+1))
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by unfold q; omega)
  let W := layerCost hq hU
  have hw : 0 ≤ W := layerCost_nonneg hq hU
  refine ⟨(Real.sqrt D)^(1-τ)*W*W,by positivity,?_⟩
  intro n p X Y _ _ c x y h H S K δ hK hδ hf ht R τ'
  have he : c.edges.Nonempty := by
    rw [h.edges,← card_pos,M.card_latticeCellFinset]
    positivity
  let I := c.edges.image M.incidenceRowX
  let J := c.edges.image M.incidenceRowY
  obtain ⟨a,ha⟩ := M.local_vertex_map c.edges he M.incidenceRowX
  obtain ⟨b,hb⟩ := M.local_vertex_map c.edges he M.incidenceRowY
  have hv₁ (e) (h₁ : e ∈ c.edges) (f) (h₂ : f ∈ c.edges) :
      c.x e = c.x f ↔ a e = a f := by
    rw [← h.rowX.eq_iff,← Subtype.val_inj,ha e h₁,ha f h₂,h.vertexX e h₁,h.vertexX f h₂]
  have hv₂ (e) (h₁ : e ∈ c.edges) (f) (h₂ : f ∈ c.edges) :
      c.y e = c.y f ↔ b e = b f := by
    rw [← h.rowY.eq_iff,← Subtype.val_inj,hb e h₁,hb f h₂,h.vertexY e h₁,h.vertexY f h₂]
  let ν := M.cellRowMass n
  have hn : 0 ≤ ν := by unfold ν cellRowMass; positivity
  have hI : ν*Fintype.card I ≤ U := by
    unfold I
    rw [Fintype.card_coe,h.edges]
    exact (hu n p).1
  have hJ : ν*Fintype.card J ≤ U := by
    unfold J
    rw [Fintype.card_coe,h.edges]
    exact (hu n p).2
  let _ : DecidableEq M.IncidenceRow := Classical.decEq _
  let _ : DecidableEq I := Classical.decEq _
  let _ : DecidableEq J := Classical.decEq _
  have h₁ (i : I) : (∑ _ ∈ c.edges.filter (fun e => a e = i), c.μ) ≤ ν := by
    have hh : c.edges.filter (fun e => a e = i) =
        c.edges.filter (fun e => M.incidenceRowX e = i.val) := by
      exact filter_congr fun e h => by rw [← Subtype.val_inj,ha e h]
    rw [hh,h.mass,h.edges]
    exact (M.cellRow_marginals n p i.val).1
  have h₂ (j : J) : (∑ _ ∈ c.edges.filter (fun e => b e = j), c.μ) ≤ ν := by
    have hh : c.edges.filter (fun e => b e = j) =
        c.edges.filter (fun e => M.incidenceRowY e = j.val) := by
      exact filter_congr fun e h => by rw [← Subtype.val_inj,hb e h]
    rw [hh,h.mass,h.edges]
    exact (M.cellRow_marginals n p j.val).2

  obtain ⟨hf₁,hf₂⟩ := c.fiber_conditions hf
  have hx := cell_fiber_rename _ _ _ hv₁ _ _ _ hn hf₁ h₁
  have hy := cell_fiber_rename _ _ _ hv₂ _ _ _ hn hf₂ h₂
  have htt := c.tests ht a b (fun e he f hf => (hv₁ e he f hf).mp)
    (fun e he f hf => (hv₂ e he f hf).mp)
  rw [h.mass] at hx hy htt
  let v : I → M.IncidenceRow := Subtype.val
  let w : J → M.IncidenceRow := Subtype.val
  have hrect (E : Finset I) (F : Finset J) :
      (∑ _ ∈ c.edges.filter (fun e => a e ∈ E ∧ b e ∈ F), M.cellEdgeMass n) ≤
        D*((ν*E.card)*(ν*F.card))^(1/2+1/(q:ℝ)) := by
    have hz : (ν*E.card)*(ν*F.card) ≤ U*U :=
      mul_le_mul ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hn).trans hI)
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hn).trans hJ)
        (by positivity) hU
    have hr := hd n p v w a b Subtype.val_injective Subtype.val_injective
      (fun e he => ha e (h.edges.symm ▸ he)) (fun e he => hb e (h.edges.symm ▸ he)) E F hz
    have hq' : (q:ℝ) = 4*(m:ℝ) := by unfold q; push_cast; ring
    rw [← h.edges] at hr
    rw [sum_const,nsmul_eq_mul,mul_comm,hq']
    exact hr
  refine (M.incidenceWindow_restrict c.edges R _ x y v w h.rowX h.rowY
    Subtype.val_injective Subtype.val_injective (fun e h => ⟨a e,ha e h⟩)
    (fun e h => ⟨b e,hb e h⟩)).trans ?_
  have hr := M.incidenceResidualNorm c.edges v w Subtype.val_injective Subtype.val_injective a b
    ha hb R (by positivity : 0 < (2:ℝ)^n) hq hK hδ hD hU hU hI hJ hx hy htt (by
      intro E F
      refine le_trans (le_of_eq ?_) (hrect E F)
      refine sum_congr ?_ fun _ _ => rfl
      ext e
      simp)
  refine hr.trans_eq ?_
  change (Real.sqrt D)^(1-τ) * K^(1-τ)*δ^τ*W*W = (Real.sqrt D)^(1-τ)*W*W*(K^(1-τ)*δ^τ)
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.FrozenIncidenceCell

variable {X Y E : Type*} [Fintype X] [Fintype Y] (c : FrozenIncidenceCell X Y E)

theorem chosen_valid {P : ListParameters} (hp : P.Admissible)
    {S : IncidenceListState X Y} (hS : S.Within P) :
    (c.choosePass P.K hp.pos P.R P.β S).state.Within P := by
  let D := incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY P.K hp.pos c.frozenInput
  have hh (U : IncidenceListState X Y) (h : U.Within P) :
      (c.pass P.K hp.pos P.R P.β U).state.Within P :=
    ⟨(c.passCost_drop hp U).2.1.2.2.2.2.2 h.1,processCell_count_le D P.R P.β U h.2⟩
  unfold choosePass
  dsimp only
  split
  · exact hh S hS
  · exact hh _ (IncidenceListState.initial_within _)

end NilpotentActions.FrozenIncidenceCell

namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

def CellReport (q : ℕ) (D : ℝ) : Prop :=
  ∀ (n : ℕ) (p : M.Point ℤ) {X Y : Type u} [Fintype X] [Fintype Y]
    (c : CellGraph (M.Point ℤ) X Y) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow),
    M.FitsCell n p c x y → ∀ (H : X → Y → ℂ), (∀ i j, ‖H i j‖ ≤ 1) →
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ {P : ListParameters} (hp : P.Admissible),
    P = listParams θ q → ∀ S : IncidenceListState X Y, S.Within P →
    let T := (c.asCell H).report P.K hp.pos P.R P.β P.lambdaMin S
    let R (e : M.Point ℤ) := H (c.x e) (c.y e) - T.reportedKernel (c.x e) (c.y e)
    tileCountingNorm (M.incidenceWindow c.edges R ((2:ℝ)^n) x y) ≤ D*θ

set_option maxHeartbeats 2100000 in
theorem cellReport [M.BracketLaws] :
    ∃ q ≥ 8, ∃ D ≥ (0:ℝ), M.CellReport q D := by
  obtain ⟨m,hm,C,hC,hpow⟩ := M.cellPower
  obtain ⟨A,hA,hact⟩ := M.cellActive hm hC hpow
  let q := 2*(2*m)
  have hq : 8 ≤ q := by unfold q; omega
  let B := max A ((C^2)^(1/(q:ℝ))*8^(1/(q:ℝ)))
  have hB : 0 ≤ B := le_trans hA (le_max_left _ _)
  refine ⟨q,hq,2*B+9*(C^2)^(1/(q:ℝ)),by positivity,?_⟩
  intro n p X Y _ _ c x y h H hH θ hθ hθ' P hp hP S hS T R
  let t := (2:ℝ)^n
  let U := ((c.asCell H).choosePass P.K hp.pos P.R P.β S).state
  have ht : 0 < t := by unfold t; positivity
  have hU : U.Within P := (c.asCell H).chosen_valid hp hS
  have hK : 1 ≤ P.K := by
    rw [hP]
    exact le_trans (by norm_num : (1:ℝ) ≤ 16)
      (listParams_bounds hθ hθ' (show 0 < (q:ℝ) by exact_mod_cast (show 0 < q by omega))).1
  obtain ⟨hf,hu,hv⟩ := (c.asCell H).choosePass_conditions P.K hp.pos P.R P.β S
    (by linarith [hp.count]) (by linarith [hp.vertex]) hH
  have hmass := c.exclusion (S := U) hv
  rw [h.mass] at hmass
  have hpower (J : M.Point ℤ → ℂ) :
      tileCountingNorm (M.incidenceWindow c.edges J t x y)^q ≤
        C^2 * (M.cellEdgeMass n * ∑ e ∈ c.edges, ‖J e‖^q) :=
    (hpow n p (S := c.edges) (subset_of_eq h.edges) x y h.rowX h.rowY J).2
  have hr := hact n p c x y h H U (zero_le_one.trans hK) hp.pos.le hf hu
  have ha : tileCountingNorm (M.incidenceWindow c.edges
      (fun e => H (c.x e) (c.y e)-U.approximation (c.x e) (c.y e)) t x y) ≤
      B*(P.K^(-(1/2:ℝ))+P.K^(-(2/(q:ℝ)))) := by
    apply M.activeError c.edges x y c.x c.y H U t P.K q A (C^2) hq hK ht hA (sq_nonneg _) hH
    · rw [show P.K^(-(4*(q:ℝ))) = P.δ by rw [hP]; rfl]
      exact hr
    · exact hpower _
    · rw [show 8*(P.K⁻¹)^2 = P.β by rw [hP]; rfl]
      exact hmass
  have ht' : T = U.reportAfter c.edges c.x c.y (fun _ => M.cellEdgeMass n) P.lambdaMin := by
    rw [← h.mass]
    rfl
  unfold R
  rw [ht']
  rw [hP] at hU ha ⊢
  refine M.reportedError c.edges x y c.x c.y U H hq hθ hθ' ht hB (sq_nonneg _)
    hU.2 (fun a ha => (hU.1 a ha).1) (fun a ha => (hU.1 a ha).2) ha ?_
  exact hpower _

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions.GradedModel.ListTree

theorem changeBudget_bound {P : ListParameters} (hp : P.Admissible) {J V : ℝ}
    (hV : 1 ≤ V) (hJ : 0 ≤ J) (hj : J ≤ V) (hr : P.R ≤ V)
    (hk : P.K^2 ≤ V) (hl : 2/P.lambdaMin ≤ V) :
    1+(P.R:ℝ) ≤ 17*V^3 ∧ changeBudget P J ≤ 17*V^3 := by
  have hv := zero_lt_one.trans_le hV
  have h₁ : V ≤ V^2 := by nlinarith
  have h₂ : V^2 ≤ V^3 := by nlinarith [mul_le_mul_of_nonneg_left hV (sq_nonneg V)]
  have hδ := hp.pos
  have hd : P.δ^2/2 ≤ 1 := by nlinarith [hp.small]
  have ht : 1 ≤ V*P.price := by
    rw [ListParameters.price,mul_min_of_nonneg _ _ hv.le,mul_min_of_nonneg _ _ hv.le,mul_one]
    refine le_min hV (le_min ?_ ?_)
    · nlinarith [hp.count,mul_le_mul_of_nonneg_left hr (sq_nonneg P.δ)]
    · linarith [(div_le_iff₀ hp.threshold).mp hl]
  have hc : IncidenceListState.ListCostBound P + 2*(1+P.R)*(2*J) ≤ 17*V^2 := by
    have hu : 1+(P.R:ℝ) ≤ 2*V := by linarith
    have h₃ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+P.R by positivity) hu 2
    have h₄ := mul_le_mul hu hj hJ (by positivity)
    have h₅ := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) P.R)
    unfold IncidenceListState.ListCostBound
    nlinarith only [h₁,h₃,h₄,h₅,hV,hr,hk]
  constructor
  · linarith
  · rw [changeBudget,div_le_iff₀ hp.price_pos]
    exact hc.trans ((le_mul_of_one_le_right (by positivity) ht).trans_eq (by ring))

theorem changeBudget_polynomial {p : ℝ} (hp : 8 ≤ p) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ ∀ {θ J : ℝ}, 0 < θ → θ ≤ 1 → 1 ≤ J →
      let P := listParams θ p
      1+(P.R:ℝ) ≤ C*(J/θ)^E ∧ changeBudget P J ≤ C*(J/θ)^E := by
  obtain ⟨C,E,hC,hE,h⟩ := freezingListBudget_polynomial hp
  refine ⟨17*C^3,E*3,by positivity,by positivity,?_⟩
  intro θ J hθ hθ' hJ P
  have hj := zero_le_one.trans hJ
  have hP : P.Admissible := listParams_admissible hθ hθ' (by linarith)
  let B := (P.R:ℝ)+2/P.lambdaMin
  let V := (B+(4/3)*(1+B))*(2+J/θ^p)
  have hb : 0 ≤ B := by unfold B; positivity [hP.threshold]
  have hθp : 0 < θ^p := by positivity
  have hθp' := Real.rpow_le_one hθ.le hθ' (by linarith : 0 ≤ p)
  have hj' := le_div_self hj hθp hθp'
  have hv₁ : 1 ≤ B+(4/3)*(1+B) := by linarith
  have hv₂ : 1 ≤ 2+J/θ^p := by linarith
  have h₁ : B+(4/3)*(1+B) ≤ V := le_mul_of_one_le_right (zero_le_one.trans hv₁) hv₂
  have h₂ : 2+J/θ^p ≤ V := le_mul_of_one_le_left (zero_le_one.trans hv₂) hv₁
  have hB : B ≤ V := by linarith
  have hr : (P.R:ℝ) ≤ V := (le_add_of_nonneg_right (by positivity [hP.threshold])).trans hB
  have hK : 1 ≤ P.K := le_trans (by norm_num : (1:ℝ) ≤ 16)
    (listParams_bounds hθ hθ' (by linarith : 0 < p)).1
  have ha : P.K ≤ P.δ⁻¹ := by
    change P.K ≤ (P.K^(-(4*p)))⁻¹
    rw [Real.rpow_neg (zero_le_one.trans hK),inv_inv]
    simpa using Real.rpow_le_rpow_of_exponent_le hK (by linarith : 1 ≤ 4*p)
  have hk : P.K^2 ≤ V := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hK) ha 2).trans (le_trans ?_ hr)
    have hh : 8*(P.δ⁻¹)^2 ≤ (P.R:ℝ) := Nat.le_ceil _
    linarith [sq_nonneg P.δ⁻¹]
  have hh := changeBudget_bound hP (hv₁.trans h₁) hj (by linarith : J ≤ V)
    hr hk ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hB)
  have hv : V ≤ C*(J/θ)^E := h hθ hθ' hJ
  have hfinal : 17*V^3 ≤ 17*C^3*(J/θ)^(E*3) := by
    rw [show E*3 = E*((3:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast (by positivity),
      mul_assoc,← mul_pow]
    gcongr
  exact ⟨hh.1.trans hfinal,hh.2.trans hfinal⟩

end NilpotentActions.GradedModel.ListTree
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

namespace ListTree

variable {M} {X Y : Type u} [Fintype X] [Fintype Y] (T : M.ListTree X Y)
    (U : Finset (M.Point ℤ)) (a : M.IncidenceRow → X) (b : M.IncidenceRow → Y)

set_option maxHeartbeats 1500000 in
theorem lists_residual (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ha : Function.LeftInverse a x) (hb : Function.LeftInverse b y)
    (hv : ∀ e ∈ U, x (T.x e) = M.incidenceRowX e)
    (hw : ∀ e ∈ U, y (T.y e) = M.incidenceRowY e)
    (hu : ∀ k, T.ClosedAt k U) {q : ℕ} {D θ : ℝ} (hD : 0 ≤ D) (hc : M.CellReport q D)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hp : T.P = listParams θ q) (k : ℕ) (H : M.TestEntry)
    (hH : ∀ i j, T.H (k+1) i j = H (x i).1 (y j))
    (hs : ∀ e, e ∉ U → M.chartTest H e = 0) :
    M.CellResidual (T.depth k) (H-M.listKernel (T.lists U a b) (k+1)) (D*θ) := by
  intro p I J _ _ _ v w hi hj
  let G := T.graph k p
  let R := M.chartTest (H-M.listKernel (T.lists U a b) (k+1))
  change tileCountingNorm (M.incidenceWindow G.edges R ((2:ℝ)^T.depth k) v w) ≤ _
  by_cases h : ∃ e ∈ G.edges, e ∈ U
  · obtain ⟨e,he,he'⟩ := h
    have hU : G.edges ⊆ U := by
      have hs := hu k e he'
      rw [T.edge_address he] at hs
      exact hs
    have hf : M.FitsCell (T.depth k) p G x y :=
      ⟨rfl,rfl,hx,hy,fun z hz => hv z (hU hz),fun z hz => hw z (hU hz)⟩
    have hr := hc _ _ G x y hf _ (T.unit (k+1)) hθ hθ' T.valid hp _ (T.state_within k e)
    have heq : (G.asCell (T.H (k+1))).report T.P.K T.valid.pos
        T.P.R T.P.β T.P.lambdaMin (T.state k e) = T.state (k+1) e := by
      rw [state,T.edge_address he]
    dsimp only at hr
    rw [heq] at hr
    refine (M.incidenceWindow_restrict G.edges R _ v w x y hi hj hx hy
      (fun z hz => ⟨T.x z,hv z (hU hz)⟩) (fun z hz => ⟨T.y z,hw z (hU hz)⟩)).trans ?_
    refine le_trans (le_of_eq (congrArg tileCountingNorm ?_)) hr
    ext i j
    refine sum_congr rfl fun z hz => ?_
    have hz' := hU hz
    have hv' := hv z hz'
    have hw' := hw z hz'
    have h₁ : a (M.incidenceRowX z) = T.x z := by rw [← hv',ha _]
    have h₂ : b (M.incidenceRowY z) = T.y z := by rw [← hw',hb _]
    have h₃ : R z = T.H (k+1) (T.x z) (T.y z) -
        (T.state (k+1) e).reportedKernel (T.x z) (T.y z) := by
      change M.chartTest H z - M.chartTest (M.listKernel (T.lists U a b) (k+1)) z = _
      rw [T.lists_value U a b hz' h₁ h₂,T.state_after ((T.edge_address hz).trans (T.edge_address he).symm),
        hH,hv',hw',M.chartTest_rows]
    rw [h₃]
    rfl
  · have he : M.incidenceWindow G.edges R ((2:ℝ)^T.depth k) v w = 0 := by
      ext i j
      refine sum_eq_zero fun e he => ?_
      have hn : e ∉ U := fun h' => h ⟨e,he,h'⟩
      have hz : R e = 0 := by
        change M.chartTest H e - M.chartTest (M.listKernel (T.lists U a b) (k+1)) e = 0
        simp [hs e hn,M.chart_listKernel,lists,hn,reportedValue]
      simp [hz]
    rw [he]
    simpa [tileCountingNorm] using mul_nonneg hD hθ.le

end ListTree

def BoxTest (K N : ℕ) (J : ℝ) (H : ℕ → M.TestEntry) : Prop :=
  (∀ k x r, ‖H k x r‖ ≤ 1) ∧
    (∀ k x r, (r,x) ∉ M.matrixBox N → H k x r = 0) ∧
    (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J)

set_option maxHeartbeats 1600000 in
theorem listResult_build {ℓ K N q : ℕ} {H : ℕ → M.TestEntry} {J D θ B : ℝ}
    (hH : M.BoxTest K N J H) (hD : 0 ≤ D) (hc : M.CellReport q D)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (U : Finset (M.Point ℤ)) (hu : U.Nonempty)
    (hU : ∀ e ∈ U, ∀ f, M.digitAddress (markDepth ℓ K 0) f =
      M.digitAddress (markDepth ℓ K 0) e → f ∈ U)
    (hs : ∀ x r, (r,x) ∈ M.matrixBox N → M.sampleMap (x,r) ∈ U)
    (hb : (U.card:ℝ) ≤ B*M.bandVolume N)
    (P : ListParameters) (hp : P.Admissible) (hP : P = listParams θ q)
    (hl : 1+(P.R:ℝ) ≤ B)
    (hw : ListTree.changeBudget P J ≤ B)
    (ht : ListTree.changeBudget P J * U.card ≤ B*M.bandVolume N) :
    Nonempty (M.ListResult ℓ K N H (D*θ) B) := by
  let X := U.image M.incidenceRowX
  let Y := U.image M.incidenceRowY
  obtain ⟨x,hx⟩ := M.local_vertex_map U hu M.incidenceRowX
  obtain ⟨y,hy⟩ := M.local_vertex_map U hu M.incidenceRowY
  let i : X → M.IncidenceRow := Subtype.val
  let j : Y → M.IncidenceRow := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  have hj : Function.Injective j := Subtype.val_injective
  let _ : Nonempty X := ⟨x 1⟩
  let _ : Nonempty Y := ⟨y 1⟩
  let a := Function.invFun i
  let b := Function.invFun j
  let T : M.ListTree X Y :=
    ⟨ℓ,K,x,y,fun k r s => H (max 1 k) (i r).1 (j s),fun k r s => hH.1 _ _ _,P,hp⟩
  have hu' (k : ℕ) : T.ClosedAt k U := by
    intro e he f hf
    exact hU e he f (M.listCell_ancestor (T.depth_anti (Nat.zero_le k)) (T.edge_address hf))
  have hv (e) : (∑ k ∈ range (T.K+1), T.variation k e) ≤ 2*J := by
    rw [sum_range_succ']
    have he : T.variation 0 e = 0 := by simp [ListTree.variation,T]
    rw [he,add_zero]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (hH.2.2 (i (x e)).1 (j (y e)))
    intro k _
    simp [ListTree.variation,T,testDelta]
  obtain ⟨h₁,h₂⟩ := T.packing hu' hv
  refine ⟨⟨T.lists U a b,T.lists_zero U a b,?_,T.lists_factors U a b,U,hb,?_,
    T.lists_same U a b hu',T.marked U,?_,h₂.trans ht,T.lists_change U a b,?_⟩⟩
  · exact fun k e => le_trans (add_le_add le_rfl (Nat.cast_le.mpr (T.lists_length U a b k e))) hl
  · intro k e he
    simp [ListTree.lists,he]
  · intro m p
    exact (h₁ m p).trans (mul_le_mul_of_nonneg_right hw (by positivity))
  · intro k _
    refine T.lists_residual U a b i j hi hj (Function.leftInverse_invFun hi)
      (Function.leftInverse_invFun hj) hx hy hu' hD hc hθ hθ' hP k _ ?_ ?_
    · intro r s
      simp [T]
    · intro e he
      obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective e
      rw [chartTest,Equiv.symm_apply_apply]
      exact hH.2.1 _ x r (fun h => he (hs x r h))

theorem empty_lists {ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A B : ℝ}
    (hu : ∀ k x r, ‖H k x r‖ ≤ 1) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    ∃ W : M.ListResult ℓ K N H A B, W.L = (fun _ _ => []) := by
  have hb' := zero_le_one.trans hb
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  refine ⟨⟨fun _ _ => [],fun _ => rfl,?_,?_,∅,?_,fun _ _ _ => rfl,fun _ _ _ _ => ⟨rfl,rfl⟩,
    ∅,?_,?_,?_,?_⟩,rfl⟩
  · simpa using hb
  · simp
  · simpa using mul_nonneg hb' hv
  · intro m p
    simp only [marksUnder,filter_empty,sum_empty]
    positivity
  · simpa using mul_nonneg hb' hv
  · exact fun _ _ _ h => (h rfl).elim
  · intro k hk p I J _ _ _ x y hx hy
    refine (M.emptyCellResidual _ _ _ _ _ hx hy ?_).trans ha
    intro e _
    simpa [chartTest,listKernel,reportedValue] using hu (k+1)
      (M.sampleMap.symm e).1 (M.sampleMap.symm e).2

set_option maxHeartbeats 1300000 in
theorem listResult_uniform [M.BracketLaws] :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ E ≥ (0:ℝ),
      ∀ {L ℓ K N : ℕ}, L = 2^ℓ → scale L K 0 ≤ N → ∀ {J : ℝ}, 1 ≤ J →
      ∀ H, M.BoxTest K N J H → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∃ W : M.ListResult ℓ K N H (D*θ) (C*(J/θ)^E), θ = 1 → W.L = (fun _ _ => []) := by
  obtain ⟨q,hq,D,hD,hc⟩ := M.cellReport
  obtain ⟨C,E,hC,hE,hpoly⟩ := ListTree.changeBudget_polynomial (by exact_mod_cast hq : 8 ≤ (q:ℝ))
  obtain ⟨F,hF,hU⟩ := M.rootSupport
  let B := (1+F)*(1+C)
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨max 1 D,le_max_left _ _,B,hb,E,hE,?_⟩
  intro L ℓ K N hbase hN J hJ H hh θ hθ hθ'
  have hz : 1 ≤ (J/θ)^E := Real.one_le_rpow ((one_le_div hθ).mpr (hθ'.trans hJ)) hE
  have h1 : 1 ≤ B*(J/θ)^E := one_le_mul_of_one_le_of_one_le hb hz
  by_cases he : θ = 1
  · obtain ⟨W,hw⟩ := M.empty_lists (ℓ := ℓ) (K := K) (N := N) hh.1
      (by rw [he,mul_one]; exact le_max_left 1 D : 1 ≤ max 1 D * θ) h1
    exact ⟨W,fun _ => hw⟩
  obtain ⟨U,hu,hv,hclosed,hs⟩ := hU (markDepth ℓ K 0) N
    ((markDepth_scale hbase K 0).le.trans hN)
  have hv' : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hf : F ≤ B := by unfold B; nlinarith
  have hw : C ≤ B := by unfold B; nlinarith
  have hfc : C*F ≤ B := by unfold B; nlinarith
  have hB : (U.card:ℝ) ≤ B*(J/θ)^E*M.bandVolume N :=
    hv.trans (mul_le_mul_of_nonneg_right (hf.trans
      (le_mul_of_one_le_right (zero_le_one.trans hb) hz)) hv')
  let P := listParams θ q
  have hp : P.Admissible := listParams_admissible hθ hθ'
    (by exact_mod_cast (show 0 < q by omega))
  obtain ⟨hl,ht⟩ := hpoly hθ hθ' hJ
  have hcost := mul_le_mul_of_nonneg_right hw (zero_le_one.trans hz)
  have ht' : ListTree.changeBudget P J * U.card ≤ B*(J/θ)^E*M.bandVolume N := by
    refine (mul_le_mul ht hv (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [show C*(J/θ)^E*(F*M.bandVolume N) = C*F*(J/θ)^E*M.bandVolume N by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfc (zero_le_one.trans hz)) hv'
  have hc' : M.CellReport q (max 1 D) := by
    intro n p X Y _ _ c x y h H hu θ hθ hθ' P hp hP S hS
    exact (hc n p c x y h H hu hθ hθ' hp hP S hS).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hθ.le)
  obtain ⟨W⟩ := M.listResult_build hh (by positivity) hc' hθ hθ' U hu hclosed hs hB P hp rfl
    (hl.trans hcost) (ht.trans hcost) ht'
  exact ⟨W,fun h => (he h).elim⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

structure ListSummary (L ℓ K N : ℕ) (H C : ℕ → M.TestEntry) (A B : ℝ) : Prop where
  residual : ∀ k ≤ K, M.CellResidual (markDepth ℓ K k) (H (k+1)-C (k+1)) A
  changes : ∀ γ V, M.BandChanges (L := L) γ K N H C V B B
  raw : ∀ γ V, ∀ i ∈ M.windowIndices K V, M.RawWindowBound γ H C L K i B
  bound : ∀ j k x r, ‖(H j-C k) x r‖ ≤ B
  initial : C 0 = 0

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Change the physical coordinates from ((y,v),x) to ((x,u),y),
where u is obtained by the inverse vertical shift at (x,y). -/
def exchangeEntry : M.MatrixEntry ≃ M.swapAxes.MatrixEntry :=
  M.lineCoordinates.trans (Equiv.prodCongr M.exchangeRow (Equiv.refl ℤ))

omit [M.AxisLaws] in
theorem exchangeEntry_apply (r : M.IncidenceRow) (x : ℤ) :
    M.exchangeEntry (r,x) = (M.exchangeRow (M.referenceRow x r),r.1) := rfl

theorem exchangeDelta (H : ℕ → M.TestEntry) (k : ℕ) (x : ℤ) (r : M.IncidenceRow) :
    M.swapAxes.testDelta (M.exchangeTest ∘ H) k r.1 (M.exchangeRow (M.referenceRow x r)) =
      M.testDelta H k x r := by
  simp only [testDelta,Function.comp_apply,exchangeTest_apply,← star_sub,norm_star]

theorem exchangeMask (H : ℕ → M.TestEntry) (E : Finset M.MatrixEntry) :
    M.exchangeTest ∘ M.maskTest E H =
      M.swapAxes.maskTest (E.map M.exchangeEntry.toEmbedding) (M.exchangeTest ∘ H) := by
  funext k y s
  obtain ⟨⟨r,x⟩,hp⟩ := M.exchangeEntry.surjective (s,y)
  rw [exchangeEntry_apply] at hp
  cases hp
  have hm : (M.exchangeRow (M.referenceRow x r),r.1) ∈ E.map M.exchangeEntry.toEmbedding ↔
      (r,x) ∈ E := mem_map' M.exchangeEntry.toEmbedding (a := (r,x)) (s := E)
  simp only [Function.comp_apply,exchangeTest_apply,maskTest,hm]
  split <;> simp

variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F : M.EntryKernel} {G : M.swapAxes.EntryKernel}
    (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
    (S : ∀ n, M.swapAxes.BandFactorization .P hL K N G (maskBand n))

def jointEnergy (D : ℝ) (n : ℕ) (p : M.MatrixEntry) :=
  max (M.displacedRowMax .P hL K (P n).data D (M.lineCoordinates p))
    (M.swapAxes.displacedRowMax .P hL K (S n).data D
      (M.swapAxes.lineCoordinates (M.exchangeEntry p)))

def jointMaskCost (L : ℕ) (D : ℝ) := M.maskCost L D + M.swapAxes.maskCost L D

theorem jointMaskCost_nonneg (L : ℕ) (D : ℝ) : 0 ≤ M.jointMaskCost L D :=
  add_nonneg (M.maskCost_nonneg L D) (M.swapAxes.maskCost_nonneg L D)

theorem jointEnergy_sum (D : ℝ) (n : ℕ) (U : Finset M.MatrixEntry) :
    (∑ p ∈ U, M.jointEnergy hL P S D n p) ≤ M.jointMaskCost L D*M.bandVolume N/maskBand n := by
  let e := M.exchangeEntry.trans M.swapAxes.lineCoordinates
  obtain ⟨hp,hp'⟩ := M.mask_oneSide hL .P (P n) (maskBand_pos n) D (U.image M.lineCoordinates)
  obtain ⟨hs,hs'⟩ := M.swapAxes.mask_oneSide hL .P (S n) (maskBand_pos n) D (U.image e)
  rw [sum_image M.lineCoordinates.injective.injOn] at hp'
  rw [sum_image e.injective.injOn] at hs'
  refine le_trans ?_ ((add_le_add hp' hs').trans_eq ?_)
  · rw [← sum_add_distrib]
    exact sum_le_sum fun p _ =>
      max_le (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_left (hp _))
  · rw [jointMaskCost,add_mul,add_div]
    rfl

theorem jointException_card {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (D : ℝ)
    (Q : Finset M.MatrixEntry) :
    ((Q.filter fun p => ∃ n, firstCut J β (maskBand n) < M.jointEnergy hL P S D n p).card:ℝ) ≤
      M.jointMaskCost L D*(1-maskRatio β)⁻¹*M.bandVolume N/J := by
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hc := M.jointMaskCost_nonneg L D
  refine (mask_count Q (fun n p => firstCut J β (maskBand n) < M.jointEnergy hL P S D n p)
    (show 0 ≤ M.jointMaskCost L D*M.bandVolume N/J by positivity)
    (maskRatio_pos _).le (maskRatio_lt_one hβ) ?_).trans_eq (by ring)
  intro n U hu
  have ht := maskBand_pos n
  refine le_trans ?_ (maskBand_cost hJ hβ n (by positivity))
  rw [le_div_iff₀ (by unfold firstCut; positivity),← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun p hp => (hu p hp).le).trans (M.jointEnergy_sum hL P S D n U)

def JointActiveRows (J β D : ℝ) (Q : Finset M.MatrixEntry) (H : ℕ → M.TestEntry) : Prop :=
  ∀ n, M.ActiveRowBound hL (P n) H D (firstCut J β (maskBand n)) Q ∧
    M.swapAxes.ActiveRowBound hL (S n) (M.exchangeTest ∘ H) D (firstCut J β (maskBand n))
      (Q.map M.exchangeEntry.toEmbedding)

/-- The two factor families, the observation region and scalar parameters
determine one mask before any tests, offsets or translated grids are chosen. -/
theorem jointMask {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (D : ℝ) (Q : Finset M.MatrixEntry) :
    ∃ E ⊆ Q, (E.card:ℝ) ≤ M.jointMaskCost L D*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, (r,x) ∉ Q → H (k+1) x r = H k x r) →
        M.JointActiveRows hL P S J β D Q (M.maskTest E H) := by
  let E := Q.filter fun p => ∃ n, firstCut J β (maskBand n) < M.jointEnergy hL P S D n p
  refine ⟨E,filter_subset _ _,M.jointException_card hL P S hJ hβ D Q,?_⟩
  intro H hH n
  have hb k x r (hd : 0 < M.testDelta (M.maskTest E H) k x r) :
      (r,x) ∈ Q ∧ M.jointEnergy hL P S D n (r,x) ≤ firstCut J β (maskBand n) := by
    rw [testDelta,maskTest_delta] at hd
    split at hd
    · simp at hd
    next he =>
      have hq : (r,x) ∈ Q := by
        by_contra hn
        rw [hH k x r hn,sub_self,norm_zero] at hd
        exact lt_irrefl _ hd
      exact ⟨hq,le_of_not_gt fun ht => he (mem_filter.mpr ⟨hq,n,ht⟩)⟩
  constructor
  · intro k x r hd
    obtain ⟨hq,hp⟩ := hb k x r hd
    refine ⟨hq,?_⟩
    rw [lineEnvelope,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le_iff.mp hp).1
  · intro k y s hd
    obtain ⟨⟨r,x⟩,hp⟩ := M.exchangeEntry.surjective (s,y)
    rw [exchangeEntry_apply] at hp
    cases hp
    rw [exchangeDelta] at hd
    obtain ⟨hq,hp⟩ := hb k x r hd
    refine ⟨mem_map_of_mem M.exchangeEntry.toEmbedding hq,?_⟩
    rw [lineEnvelope,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (max_le_iff.mp hp).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

omit [M.AxisLaws] in
theorem exchange_digitCell (n : ℕ) (e p : M.Point ℤ) :
    M.exchangePoint e ∈ M.swapAxes.digitCell n (M.exchangePoint p) ↔
      e ∈ M.digitCell n p := by
  induction n generalizing p with
  | zero =>
    rw [← digitAddress_eq_iff,← digitAddress_eq_iff]
    exact M.exchangePoint.injective.eq_iff
  | succ n ih =>
    rw [digitCell_children,digitCell_children,Set.mem_iUnion,Set.mem_iUnion]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨⟨M.exchangePoint.symm a.val,a.property⟩,(ih _).mp ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨⟨M.exchangePoint a.val,a.property⟩,(ih _).mpr ha⟩

omit [M.AxisLaws] in
theorem exchange_address (n : ℕ) (e : M.Point ℤ) :
    M.swapAxes.digitAddress n (M.exchangePoint e) = M.exchangePoint (M.digitAddress n e) :=
  (M.swapAxes.digitAddress_eq_iff _ _ _).mpr
    ((M.exchange_digitCell n e _).mpr ((M.digitAddress_eq_iff _ _ _).mp rfl))

omit [M.AxisLaws] in
theorem exchange_lattice (n : ℕ) (p : M.Point ℤ) :
    M.swapAxes.latticeCellFinset n (M.exchangePoint p) =
      (M.latticeCellFinset n p).map M.exchangePoint.toEquiv.toEmbedding := by
  ext e
  obtain ⟨e,rfl⟩ := M.exchangePoint.surjective e
  rw [mem_latticeCellFinset,M.exchange_digitCell,← M.mem_latticeCellFinset]
  exact (mem_map' M.exchangePoint.toEquiv.toEmbedding).symm

def exchangeLabel : M.CellLabel ≃ M.swapAxes.CellLabel :=
  Equiv.prodCongr (Equiv.refl ℕ) M.exchangePoint.toEquiv

omit [M.AxisLaws] in
theorem exchange_volume (T : Finset M.CellLabel) :
    ∑ q ∈ T.map M.exchangeLabel.toEmbedding, M.swapAxes.cellVolume q =
      ∑ q ∈ T, M.cellVolume q := by
  rw [sum_map]
  rfl

omit [M.AxisLaws] in
theorem exchange_packing {T : Finset M.CellLabel} {B : ℝ} (h : M.ChangePacking T B) :
    M.swapAxes.ChangePacking (T.map M.exchangeLabel.toEmbedding) B := by
  intro n p
  obtain ⟨p,rfl⟩ := M.exchangePoint.surjective p
  have he : M.swapAxes.marksUnder (T.map M.exchangeLabel.toEmbedding) n (M.exchangePoint p) =
      (M.marksUnder T n p).map M.exchangeLabel.toEmbedding := by
    ext q
    obtain ⟨q,rfl⟩ := M.exchangeLabel.surjective q
    have hh (S : Finset M.CellLabel) :
        M.exchangeLabel q ∈ S.map M.exchangeLabel.toEmbedding ↔ q ∈ S :=
      mem_map' M.exchangeLabel.toEmbedding
    rw [hh,marksUnder,marksUnder,mem_filter,mem_filter,hh]
    apply and_congr_right
    intro _
    change M.swapAxes.digitCell q.1 (M.exchangePoint q.2) ⊆ _ ↔ _
    constructor
    · intro h e he
      exact (M.exchange_digitCell n e p).mp (h ((M.exchange_digitCell q.1 e q.2).mpr he))
    · intro h e he
      obtain ⟨e,rfl⟩ := M.exchangePoint.surjective e
      exact (M.exchange_digitCell n e p).mpr (h ((M.exchange_digitCell q.1 e q.2).mp he))
  rw [he,M.exchange_volume]
  exact h n p

theorem exchange_sampleMap (x : ℤ) (r : M.IncidenceRow) :
    M.exchangePoint (M.sampleMap (x,r)) =
      M.swapAxes.sampleMap (r.1,M.exchangeRow (M.referenceRow x r)) := by
  let u := (M.verticalShift (x,r.1)).symm r.2
  have h : M.sampleMap (x,r) = M.rowYX ((x,r.1),u) := by
    rw [← M.rowXY_verticalShift]
    unfold u
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]
  rfl

theorem exchange_rows (e : M.Point ℤ) :
    M.swapAxes.incidenceRowX (M.exchangePoint e) = M.exchangeRow (M.incidenceRowY e) ∧
    M.swapAxes.incidenceRowY (M.exchangePoint e) = M.exchangeRow (M.incidenceRowX e) := by
  obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective e
  rw [M.exchange_sampleMap,(M.swapAxes.sampleMap_rows _ _).1,(M.swapAxes.sampleMap_rows _ _).2,
    (M.sampleMap_rows _ _).1,(M.sampleMap_rows _ _).2,M.exchange_reference]
  exact ⟨rfl,rfl⟩

theorem exchange_chartTest (F : M.TestEntry) (e : M.Point ℤ) :
    M.swapAxes.chartTest (M.exchangeTest F) (M.exchangePoint e) = star (M.chartTest F e) := by
  obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective e
  rw [M.exchange_sampleMap,chartTest,chartTest,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact M.exchangeTest_apply _ _ _

theorem exchange_window {X Y : Type*} (n : ℕ) (p : M.Point ℤ) (F : M.TestEntry)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) :
    M.swapAxes.incidenceWindow (M.swapAxes.latticeCellFinset n (M.exchangePoint p))
      (M.swapAxes.chartTest (M.exchangeTest F)) ((2:ℝ)^n) (M.exchangeRow ∘ y) (M.exchangeRow ∘ x) =
      (M.incidenceWindow (M.latticeCellFinset n p) (M.chartTest F) ((2:ℝ)^n) x y)ᴴ := by
  ext j i
  rw [M.exchange_lattice,conjTranspose_apply]
  simp only [incidenceWindow,incidenceEntry,sum_map,star_sum]
  refine sum_congr rfl fun e _ => ?_
  change (if M.swapAxes.incidenceRowX (M.exchangePoint e) = M.exchangeRow (y j) ∧
      M.swapAxes.incidenceRowY (M.exchangePoint e) = M.exchangeRow (x i) then
      M.swapAxes.chartTest (M.exchangeTest F) (M.exchangePoint e)/Complex.ofReal ((2:ℝ)^n)
      else 0) = _
  simp only [(M.exchange_rows e).1,(M.exchange_rows e).2,M.exchangeRow.injective.eq_iff,
    M.exchange_chartTest]
  by_cases h : M.incidenceRowX e = x i <;> by_cases h' : M.incidenceRowY e = y j <;>
    simp [h,h']

theorem exchange_residual {n : ℕ} {F : M.TestEntry} {A : ℝ} (h : M.CellResidual n F A) :
    M.swapAxes.CellResidual n (M.exchangeTest F) A := by
  intro p X Y _ _ _ x y hx hy
  obtain ⟨p,rfl⟩ := M.exchangePoint.surjective p
  have hh := M.exchange_window n p F (M.exchangeRow.symm ∘ y) (M.exchangeRow.symm ∘ x)
  simp only [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] at hh
  rw [hh]
  exact (Matrix.l2_opNorm_conjTranspose _).trans_le
    (h p _ _ (M.exchangeRow.symm.injective.comp hy) (M.exchangeRow.symm.injective.comp hx))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

theorem listSummary_of_changes {L ℓ K N : ℕ} {H C : ℕ → M.TestEntry} {A B : ℝ}
    (hbase : L = 2^ℓ) (T : Finset M.CellLabel)
    (hr : ∀ k ≤ K, M.CellResidual (markDepth ℓ K k) (H (k+1)-C (k+1)) A)
    (hb : ∀ j k x r, ‖(H j-C k) x r‖ ≤ B) (h₀ : C 0 = 0)
    (hp : M.ChangePacking T B) (ht : ∑ q ∈ T, M.cellVolume q ≤ B*M.bandVolume N)
    (hc : ∀ k ≤ K, ∀ e, M.chartTest (C k) e ≠ M.chartTest (C (k+1)) e →
      (markDepth ℓ K k,M.digitAddress (markDepth ℓ K k) e) ∈ T) :
    M.ListSummary L ℓ K N H C A B := by
  refine ⟨hr,?_,?_,hb,h₀⟩
  · intro γ V
    refine ⟨T,hp,ht,?_,?_⟩
    · intro i hi hn x hx r hr
      have hk := ((M.mem_windowIndices K V i).mp hi).2.1
      let e := M.sampleMap (x,r)
      let n := markDepth ℓ K i.1
      by_contra h
      have hz : M.chartTest (C i.1) e ≠ M.chartTest (C (i.1+1)) e := by
        simpa only [e,chartTest,Equiv.symm_apply_apply] using h
      refine hn ⟨_,hc _ hk e hz,hk,(markDepth_scale hbase K i.1).symm,e,?_,
        (M.digitAddress_eq_iff n e _).mp rfl⟩
      exact mem_map.mpr ⟨(x,r),mem_product.mpr ⟨hx,hr⟩,rfl⟩
    · exact fun i _ _ x _ r _ => ⟨hb (i.1+1) i.1 x r,hb (i.1+1) (i.1+1) x r⟩
  · exact fun _ _ i _ x _ r _ => ⟨hb i.1 i.1 x r,hb (i.1+1) i.1 x r⟩

namespace ListResult

variable {M} {L ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A B : ℝ}
    (W : M.ListResult ℓ K N H A B)

theorem summary (hbase : L = 2^ℓ) (hu : ∀ k x r, ‖H k x r‖ ≤ 1) :
    M.ListSummary L ℓ K N H W.C A B :=
  M.listSummary_of_changes hbase W.T W.residual (W.bound hu) W.C_initial
    W.packing W.total W.chart_change

theorem reversed (hbase : L = 2^ℓ) (hu : ∀ k x r, ‖H k x r‖ ≤ 1) :
    M.swapAxes.ListSummary L ℓ K N (M.exchangeTest ∘ H) (M.exchangeTest ∘ W.C) A B := by
  refine M.swapAxes.listSummary_of_changes hbase (W.T.map M.exchangeLabel.toEmbedding) ?_ ?_ ?_
    (M.exchange_packing W.packing) ?_ ?_
  · intro k hk
    have he (F G : M.TestEntry) : M.exchangeTest F - M.exchangeTest G = M.exchangeTest (F-G) := by
      funext y s
      simp [exchangeTest]
    rw [Function.comp_apply,Function.comp_apply,he]
    exact M.exchange_residual (W.residual k hk)
  · intro j k x r
    simp only [Function.comp_apply,Pi.sub_apply,exchangeTest,← star_sub,norm_star]
    exact W.bound hu j k _ _
  · funext y s
    simp [W.C_initial,exchangeTest]
  · rw [M.exchange_volume]
    exact W.total
  · intro k hk e he
    obtain ⟨e,rfl⟩ := M.exchangePoint.surjective e
    have hc : M.chartTest (W.C k) e ≠ M.chartTest (W.C (k+1)) e := by
      intro h
      exact he (by simp only [Function.comp_apply,M.exchange_chartTest,h])
    rw [M.exchange_address]
    exact mem_map.mpr ⟨_,W.chart_change k hk e hc,rfl⟩

end ListResult
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel.ListResult

universe u
variable {d : ℕ} {M : GradedModel.{u} d} [M.ProductLaws] [M.AxisLaws]
    {ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A B A' B' : ℝ}
    (W : M.ListResult ℓ K N H A B) (V : M.ListResult ℓ K N H A' B')

def difference (k : ℕ) (e : M.Point ℤ) : M.RowFactors :=
  subtractReportedLists (W.L k e) (V.L k e)

theorem difference_value (k : ℕ) (e : M.Point ℤ) :
    reportedValue (W.difference V k e) (M.incidenceRowX e) (M.incidenceRowY e) =
      M.chartTest (W.C k - V.C k) e := by
  change _ = M.chartTest (W.C k) e - M.chartTest (V.C k) e
  unfold C
  rw [chart_listKernel,chart_listKernel]
  exact subtractReportedLists_sum _ _ _ _

omit [M.AxisLaws] in
theorem difference_factors (k : ℕ) (e : M.Point ℤ) :
    ∀ p ∈ W.difference V k e, (∀ x, ‖p.1 x‖ ≤ 1) ∧ (∀ y, ‖p.2 y‖ ≤ 1) :=
  subtractReportedLists_bounds _ _ (W.factors k e) (V.factors k e)

omit [M.AxisLaws] in
theorem difference_length (k : ℕ) (e : M.Point ℤ) : ((W.difference V k e).length:ℝ) ≤ B+B' := by
  simp only [difference,subtractReportedLists,List.length_append,List.length_map,Nat.cast_add]
  linarith [W.length k e,V.length k e]

theorem difference_bound (k : ℕ) (x : ℤ) (r : M.IncidenceRow) :
    ‖(W.C k - V.C k) x r‖ ≤ B+B' := by
  let e := M.sampleMap (x,r)
  have h := (M.reportedValue_norm _ (W.difference_factors V k e) (M.incidenceRowX e)
    (M.incidenceRowY e)).trans (W.difference_length V k e)
  rw [W.difference_value] at h
  simpa only [chartTest,e,Equiv.symm_apply_apply] using h

theorem difference_polynomial {J θ θ' C E : ℝ} (hJ : 1 ≤ J) (hθ : 0 < θ)
    (hθ' : θ ≤ θ') (hC : 0 ≤ C) (hE : 0 ≤ E) (hB : B = C*(J/θ)^E)
    (hB' : B' = C*(J/θ')^E) (k : ℕ) (x : ℤ) (r : M.IncidenceRow) :
    ‖(W.C k-V.C k) x r‖ ≤ 2*C*(J/θ)^E := by
  refine (W.difference_bound V k x r).trans ?_
  rw [hB,hB',two_mul,add_mul]
  have hj := zero_le_one.trans hJ
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hj (hθ.le.trans hθ'))
      (div_le_div_of_nonneg_left hj hθ hθ') hE) hC)

omit [M.AxisLaws] in
theorem common (k : ℕ) (hk : k ≤ K) (U : Set (M.Point ℤ))
    (h : ¬ M.markCrossing W.T (markDepth ℓ K k) U) :
    ∃ L : M.RowFactors, ∀ e ∈ U, W.L (k+1) e = L ∧ W.L k e = L := by
  let m := markDepth ℓ K
  have hm : Antitone m := fun _ _ h => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)
  have hh (j : ℕ) (hj : j ≤ k) (e : M.Point ℤ) (he : e ∈ U)
      (hd : W.L j e ≠ W.L (j+1) e) :
      m k < m j ∧ ∀ f ∈ U, M.digitAddress (m j) f = M.digitAddress (m j) e := by
    have hp := W.change j (hj.trans hk) e hd
    have he' := (M.digitAddress_eq_iff (m j) e _).mp rfl
    have ha : ¬ (m k < m j → ∃ f ∈ U, f ∉ M.digitCell (m j) (M.digitAddress (m j) e)) :=
      fun h' => h ⟨_,hp,hm hj,⟨e,he,he'⟩,h'⟩
    have ht : m k < m j := of_not_not fun hn => ha fun h => (hn h).elim
    exact ⟨ht,fun f hf => (M.digitAddress_eq_iff _ _ _).mpr
      (of_not_not fun hn => ha fun _ => ⟨f,hf,hn⟩)⟩
  have hu (i : ℕ) (hi : i ≤ k) : ∃ L : M.RowFactors, ∀ e ∈ U, W.L i e = L := by
    induction i with
    | zero => exact ⟨[],fun e _ => W.initial e⟩
    | succ j ih =>
      by_cases hd : ∃ e ∈ U, W.L j e ≠ W.L (j+1) e
      · obtain ⟨e,he,hd⟩ := hd
        exact ⟨W.L (j+1) e,fun f hf =>
          (W.same j f e ((hh j (by omega) e he hd).2 f hf)).2⟩
      · obtain ⟨L,hL⟩ := ih (by omega)
        exact ⟨L,fun e he => (of_not_not fun hn => hd ⟨e,he,hn⟩).symm.trans (hL e he)⟩
  obtain ⟨L,hL⟩ := hu k le_rfl
  refine ⟨L,fun e he => ⟨?_,hL e he⟩⟩
  have hke : W.L k e = W.L (k+1) e :=
    of_not_not fun hn => (lt_irrefl _ (hh k le_rfl e he hn).1)
  exact hke.symm.trans (hL e he)

omit [M.AxisLaws] in
theorem difference_common (k : ℕ) (hk : k ≤ K) (U : Set (M.Point ℤ))
    (h : ¬ M.markCrossing (W.T ∪ V.T) (markDepth ℓ K k) U) :
    ∃ L : M.RowFactors, ∀ e ∈ U, W.difference V (k+1) e = L ∧ W.difference V k e = L := by
  have hn {T : Finset M.CellLabel} (ht : T ⊆ W.T ∪ V.T) :
      ¬ M.markCrossing T (markDepth ℓ K k) U := by
    rintro ⟨q,hq,h'⟩
    exact h ⟨q,ht hq,h'⟩
  obtain ⟨L,hL⟩ := W.common k hk U (hn subset_union_left)
  obtain ⟨L',hL'⟩ := V.common k hk U (hn subset_union_right)
  refine ⟨subtractReportedLists L L',fun e he => ?_⟩
  simp [difference,(hL e he).1,(hL e he).2,(hL' e he).1,(hL' e he).2]

omit [M.AxisLaws] in
theorem difference_marks :
    M.ChangePacking (W.T ∪ V.T) (B+B') ∧
      ∑ q ∈ W.T ∪ V.T, M.cellVolume q ≤ (B+B')*M.bandVolume N := by
  have hs (T T' : Finset M.CellLabel) :
      ∑ q ∈ T ∪ T', M.cellVolume q ≤ (∑ q ∈ T, M.cellVolume q)+(∑ q ∈ T', M.cellVolume q) := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => M.cellVolume_nonneg q)
  constructor
  · intro m p
    rw [marksUnder,filter_union,add_mul]
    exact (hs _ _).trans (add_le_add (W.packing m p) (V.packing m p))
  · rw [add_mul]
    exact (hs _ _).trans (add_le_add W.total V.total)

omit [M.AxisLaws]

def changed (k : ℕ) :=
  (W.U ∪ V.U).filter fun e => W.difference V k e ≠ W.difference V (k+1) e

theorem changed_mass (hℓ : 0 < ℓ) :
    ∑ k ∈ range (K+1), finiteMass (fun _ => 1) (W.changed V k) ≤
      (B+B')*M.bandVolume N := by
  let T := W.T ∪ V.T
  let m := markDepth ℓ K
  have hinj : Set.InjOn m (↑(range (K+1)) : Set ℕ) := by
    intro j hj k hk he
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    have hh := Nat.eq_of_mul_eq_mul_left hℓ he
    omega
  have hs (k) (hk : k ∈ range (K+1)) :
      W.changed V k ⊆ (T.filter fun q => q.1 = m k).biUnion
        fun q => M.latticeCellFinset q.1 q.2 := by
    intro e he
    have h : (m k,M.digitAddress (m k) e) ∈ T := by
      by_cases hW : W.L k e = W.L (k+1) e
      · refine mem_union_right _ (V.change k (Nat.le_of_lt_succ (mem_range.mp hk)) e ?_)
        intro hV
        exact (mem_filter.mp he).2 (by simp [difference,hW,hV])
      · exact mem_union_left _ (W.change k (Nat.le_of_lt_succ (mem_range.mp hk)) e hW)
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,
      (M.mem_latticeCellFinset _ _ _).mpr ((M.digitAddress_eq_iff _ _ _).mp rfl)⟩
  refine le_trans ?_ (W.difference_marks V).2
  calc
    _ ≤ ∑ k ∈ range (K+1), ∑ q ∈ T.filter (fun q => q.1 = m k), M.cellVolume q := by
      refine sum_le_sum fun k hk => ?_
      have hh := (card_le_card (hs k hk)).trans card_biUnion_le
      simpa [finiteMass,M.card_latticeCellFinset,cellVolume] using
        (Nat.cast_le.mpr hh : ((W.changed V k).card:ℝ) ≤ _)
    _ ≤ _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun q _ => ?_
      by_cases h : ∃ k ∈ range (K+1), q.1 = m k
      · obtain ⟨k,hk,he⟩ := h
        rw [sum_eq_single_of_mem k hk,ite_eq_left he]
        intro j hj hjk
        exact ite_eq_right_iff.mpr fun he' => (hjk (hinj hj hk (he'.symm.trans he))).elim
      · rw [sum_eq_zero fun k hk => ite_eq_right (fun he => h ⟨k,hk,he⟩)]
        exact M.cellVolume_nonneg _

theorem fieldVariation (hℓ : 0 < ℓ) (terms : List (ReportedFieldTerm (M.Point ℤ)))
    {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ e ∈ W.U ∪ V.U, ∀ p ∈ terms, ‖p.1 e‖ ≤ D)
    (he : ∀ e, reportedField terms [] (M.incidenceRowX e) (M.incidenceRowY e) e = 0) :
    let f k e := reportedField terms (W.difference V k e) (M.incidenceRowX e) (M.incidenceRowY e) e
    let G := (terms.length : ℝ)*D
    ∀ j, (∑ e ∈ W.U ∪ V.U, ‖f j e‖^2) +
        (∑ k ∈ range (K+1), ∑ e ∈ W.U ∪ V.U, ‖f (k+1) e-f k e‖) ≤
        (G^2+2*G)*((B+B')*M.bandVolume N) := by
  intro f G j
  let Z := (B+B')*M.bandVolume N
  have hv : finiteMass (fun _ => 1) (W.U ∪ V.U) ≤ Z := by
    simp only [finiteMass,sum_const,nsmul_eq_mul,mul_one,Z,add_mul]
    exact (Nat.cast_le.mpr (card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add W.volume V.volume)
  have ho (k e) (hn : e ∉ W.U ∪ V.U) : W.difference V k e = [] := by
    rw [mem_union,not_or] at hn
    rw [difference,W.outside k e hn.1,V.outside k e hn.2]
    rfl
  have hc (k e) (hn : e ∉ W.changed V k) :
      W.difference V (k+1) e = W.difference V k e := by
    by_cases hu : e ∈ W.U ∪ V.U
    · exact (of_not_not (fun h => hn (mem_filter.mpr ⟨hu,h⟩))).symm
    · rw [ho _ _ hu,ho _ _ hu]
  have h := listFieldVariation (fun _ => 1) (fun _ => zero_le_one) _ _ (Subset.refl _)
    (W.changed V) (fun _ => filter_subset _ _) M.incidenceRowX M.incidenceRowY terms
    (W.difference V) _ hD ht (W.difference_factors V) ho hc he hv (W.changed_mass V hℓ) j
  simpa only [one_mul,f,G,Z,add_mul] using h

end NilpotentActions.GradedModel.ListResult
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}

omit [M.AxisLaws] in
theorem exchangeKernel_box {F : M.EntryKernel} (hf : M.entrySupported (M.matrixBox N) F) :
    M.swapAxes.entrySupported (M.swapAxes.matrixBox N) (M.exchangeKernel F) := by
  intro p hp
  have he := hf (M.exchangeRow.symm p.1,p.2) hp
  rw [mem_matrixBox,mem_integerVerticalBox] at he ⊢
  exact he

/-- Factors for the original and exchanged orders are fixed before the
exceptional set is selected. All three choices precede the test family. -/
theorem bandRows (hf : M.RatioFactorization L) (hg : M.swapAxes.RatioFactorization L)
    (hN : scale L K 0 ≤ N) (F G : M.EntryKernel)
    (hF : M.entrySupported (M.matrixBox N) F) (hF' : ∀ p, ‖F p‖ ≤ 1)
    (hG : M.entrySupported (M.matrixBox N) G) (hG' : ∀ p, ‖G p‖ ≤ 1)
    {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (D : ℝ) (Q : Finset M.MatrixEntry) :
    ∃ P : ∀ n, M.BandFactorization .P hL K N F (maskBand n),
    ∃ S : ∀ n, M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel G) (maskBand n),
    ∃ E ⊆ Q, (E.card:ℝ) ≤ M.jointMaskCost L D*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, (r,x) ∉ Q → H (k+1) x r = H k x r) →
        M.JointActiveRows hL P S J β D Q (M.maskTest E H) := by
  let P := fun n => Classical.choice (hf hL .P hN F hF hF' (maskBand_pos n))
  let S := fun n => Classical.choice (hg hL .P hN (M.exchangeKernel G)
    (M.exchangeKernel_box hG) (fun p => hG' _) (maskBand_pos n))
  exact ⟨P,S,M.jointMask hL P S hJ hβ D Q⟩

omit [M.AxisLaws] in
theorem jointActiveRows_constant {F : M.EntryKernel} {G : M.swapAxes.EntryKernel}
    (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
    (S : ∀ n, M.swapAxes.BandFactorization .P hL K N G (maskBand n))
    (β D : ℝ) (Q : Finset M.MatrixEntry) (H : M.TestEntry) :
    M.JointActiveRows hL P S 1 β D Q (fun _ => H) := by
  intro n
  constructor <;> intro k x r hd <;> simp [testDelta] at hd

theorem maskTest_bounds (E Q : Finset M.MatrixEntry) (H : ℕ → M.TestEntry)
    (hs : ∀ k x r, (r,x) ∉ Q → H k x r = 0)
    (hu : ∀ k x r, ‖H k x r‖ ≤ 1) :
    (∀ k x r, (r,x) ∉ Q → M.maskTest E H k x r = 0) ∧
    (∀ k x r, ‖M.maskTest E H k x r‖ ≤ 1) ∧
    (∀ k x r, M.testDelta (M.maskTest E H) k x r ≤ M.testDelta H k x r) ∧
    (∀ x r, (∑ j ∈ range K, M.testDelta (M.maskTest E H) (j+1) x r) ≤
      ∑ j ∈ range K, M.testDelta H (j+1) x r) := by
  have hd (k x r) : M.testDelta (M.maskTest E H) k x r ≤ M.testDelta H k x r := by
    rw [testDelta,maskTest_delta,testDelta]
    split <;> simp
  refine ⟨fun k x r h => ?_,fun k x r => ?_,hd,fun x r => sum_le_sum fun j _ => hd _ _ _⟩
  · simp [maskTest,hs k x r h]
  · unfold maskTest
    split
    · simp
    · exact hu _ _ _

omit [M.AxisLaws] in
theorem exchangeEntry_card {A : ℝ} (Q : Finset M.MatrixEntry)
    (hq : (Q.card:ℝ) ≤ A*M.bandVolume N) :
    ((Q.map M.exchangeEntry.toEmbedding).card:ℝ) ≤ A*M.swapAxes.bandVolume N := by
  rw [card_map]
  exact hq

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} (hL : 2 ≤ L)

def AllLineBounds {F : M.EntryKernel}
    (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
    (D β C J : ℝ) (H : ℕ → M.TestEntry) : Prop :=
  ∀ (n : ℕ) (γ : ℤ × ℤ) (V : ℕ → Finset M.OriginChartIndex)
    (c₀ : ℕ → M.OriginChartIndex → ℤ),
    (∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i) →
      M.rawLineTotal γ hL (P n) H V c₀ ≤
        C*J^((3:ℝ)/2)*M.bandVolume N*(maskBand n)^(-1+β/8)

set_option maxHeartbeats 1200000 in
/-- Both orders use the same exponent and remove the same physical
points. The grids for the two orders may be chosen independently. -/
theorem jointMask_lines [M.BracketLaws] (L : ℕ) {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∃ C ≥ (0:ℝ), ∃ C' ≥ (0:ℝ),
      ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
        {F : M.EntryKernel} {G : M.swapAxes.EntryKernel}
        (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
        (S : ∀ n, M.swapAxes.BandFactorization .P hL K N G (maskBand n))
        {J : ℝ}, 1 ≤ J → ∀ Q : Finset M.MatrixEntry, (Q.card:ℝ) ≤ A*M.bandVolume N →
      ∃ E ⊆ Q, (E.card:ℝ) ≤ M.jointMaskCost L D*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, (r,x) ∉ Q → H k x r = 0) →
        (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
          M.AllLineBounds hL P D β C J (M.maskTest E H) ∧
          M.swapAxes.AllLineBounds hL S D β C' J (M.exchangeTest ∘ M.maskTest E H) := by
  obtain ⟨β,hβ,hβ',hb⟩ := M.rawTestVariation_both L hD
  obtain ⟨⟨C,hC,hP⟩,⟨C',hC',hS⟩⟩ := hb A hA
  refine ⟨β,hβ,hβ',C,hC,C',hC',?_⟩
  intro ℓ hbase hL K N F G P S J hJ Q hQ
  obtain ⟨E,he,hc,ha⟩ := M.jointMask hL P S (zero_lt_one.trans_le hJ) hβ D Q
  refine ⟨E,he,hc,?_⟩
  intro H hs hv
  have hb := ha H (fun k x r h => (hs (k+1) x r h).trans (hs k x r h).symm)
  have hv' (x r) : (∑ j ∈ range K, M.testDelta (M.maskTest E H) (j+1) x r) ≤ 2*J := by
    refine le_trans (sum_le_sum fun j _ => ?_) (hv x r)
    rw [testDelta,maskTest_delta,testDelta]
    split <;> simp
  constructor
  · intro n γ V c₀ h
    exact hP hbase (P n) γ _ V c₀ hJ Q hQ (hb n).1 h hv'
  · intro n γ V c₀ h
    refine hS hbase (S n) γ _ V c₀ hJ _ (M.exchangeEntry_card Q hQ) (hb n).2 h ?_
    intro y s
    obtain ⟨⟨r,x⟩,hp⟩ := M.exchangeEntry.surjective (s,y)
    rw [exchangeEntry_apply] at hp
    cases hp
    simp only [exchangeDelta]
    exact hv' x r

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- The same approximation works in the original and reversed coordinates. -/
theorem jointLists [M.BracketLaws] :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ E ≥ (0:ℝ),
      ∀ {L ℓ K N : ℕ}, L = 2^ℓ → scale L K 0 ≤ N → ∀ {J : ℝ}, 1 ≤ J →
      ∀ H, M.BoxTest K N J H → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∃ W : ℕ → M.TestEntry, (θ = 1 → W = 0) ∧
        M.ListSummary L ℓ K N H W (D*θ) (C*(J/θ)^E) ∧
        M.swapAxes.ListSummary L ℓ K N (M.exchangeTest ∘ H) (M.exchangeTest ∘ W)
          (D*θ) (C*(J/θ)^E) := by
  obtain ⟨D,hD,C,hC,E,hE,h⟩ := M.listResult_uniform
  refine ⟨D,hD,C,hC,E,hE,?_⟩
  intro L ℓ K N hbase hN J hj H hh θ hθ hθ'
  obtain ⟨W,hw⟩ := h hbase hN hj H hh hθ hθ'
  refine ⟨W.C,?_,W.summary hbase hh.1,W.reversed hbase hh.1⟩
  intro he
  funext j x r
  simp [ListResult.C,listKernel,hw he,reportedValue]

structure ScheduledLists (L ℓ K N m l₀ : ℕ) (D C E J : ℝ) (H : ℕ → M.TestEntry) where
  W : ∀ l, M.ListResult ℓ K N H (D*thresholdSchedule m l₀ l)
    (C*(J/thresholdSchedule m l₀ l)^E)
  zero : ∀ l ≤ l₀, (W l).C = 0
  first : ∀ l, M.ListSummary L ℓ K N H (W l).C (D*thresholdSchedule m l₀ l)
    (C*(J/thresholdSchedule m l₀ l)^E)
  second : ∀ l, M.swapAxes.ListSummary L ℓ K N (M.exchangeTest ∘ H) (M.exchangeTest ∘ (W l).C)
    (D*thresholdSchedule m l₀ l) (C*(J/thresholdSchedule m l₀ l)^E)
  difference : ∀ l k x r, ‖((W (l+1)).C k - (W l).C k) x r‖ ≤
    2*C*(J/thresholdSchedule m l₀ (l+1))^E

theorem scheduledLists [M.BracketLaws] :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ E ≥ (0:ℝ),
      ∀ {L ℓ K N : ℕ}, L = 2^ℓ → scale L K 0 ≤ N → ∀ {J : ℝ}, 1 ≤ J →
      ∀ H, M.BoxTest K N J H → ∀ {m : ℕ}, 0 < m → ∀ l₀,
        Nonempty (M.ScheduledLists L ℓ K N m l₀ D C E J H) := by
  obtain ⟨D,hD,C,hC,E,hE,h⟩ := M.listResult_uniform
  refine ⟨D,hD,C,hC,E,hE,?_⟩
  intro L ℓ K N hbase hN J hj H hh m hm l₀
  have hp (l) : 0 < thresholdSchedule m l₀ l := by unfold thresholdSchedule; positivity
  have hu (l) : thresholdSchedule m l₀ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose W hw using fun l => h hbase hN hj H hh (hp l) (hu l)
  refine ⟨⟨W,?_,fun l => (W l).summary hbase hh.1,fun l => (W l).reversed hbase hh.1,?_⟩⟩
  · intro l hl
    funext j x r
    simp [ListResult.C,listKernel,hw l (thresholdSchedule_initial hm hl),reportedValue]
  · intro l
    exact (W (l+1)).difference_polynomial (W l) hj (hp (l+1))
      (thresholdSchedule_succ hm).1 (zero_le_one.trans hC) hE rfl rfl

theorem BoxTest.mask {M : GradedModel.{u} d} [M.ProductLaws] [M.AxisLaws]
    {K N : ℕ} {J : ℝ} {H : ℕ → M.TestEntry} (h : M.BoxTest K N J H) (U : Finset M.MatrixEntry) :
    M.BoxTest K N J (M.maskTest U H) := by
  obtain ⟨hs,hu,_,hv⟩ := M.maskTest_bounds (K := K) U (M.matrixBox N) H h.2.1 h.1
  exact ⟨hu,hs,fun x r => (hv x r).trans (h.2.2 x r)⟩

set_option maxHeartbeats 1600000 in
/-- The factors are fixed before the test and the mask. The moving branch
chooses one exceptional set for all origins, schedules and input families. -/
theorem bandData [M.BracketLaws] :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ E ≥ (0:ℝ),
      ∀ {L ℓ K N : ℕ} (hL : 2 ≤ L), L = 2^ℓ → M.RatioFactorization L →
      M.swapAxes.RatioFactorization L → scale L K 0 ≤ N → ∀ F G : M.EntryKernel,
      M.entrySupported (M.matrixBox N) F → (∀ p, ‖F p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
      ∀ {β : ℝ}, 0 < β → ∀ R : ℝ,
      ∃ P : ∀ n, M.BandFactorization .P hL K N F (maskBand n),
      ∃ S : ∀ n, M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel G) (maskBand n),
      (∀ k, M.truncateLevels .P hL K F 1 k = F ∧ M.truncateLevels .S hL K G 1 k = G) ∧
      (∀ H : M.TestEntry, (∀ x r, ‖H x r‖ ≤ 1) → (∀ x r, (r,x) ∉ M.matrixBox N → H x r = 0) →
        M.JointActiveRows hL P S 1 β R (M.matrixBox N) (fun _ => H) ∧
        ∀ {m : ℕ}, 0 < m → Nonempty (M.ScheduledLists L ℓ K N m 0 D C E 1 (fun _ => H))) ∧
      (∀ {J : ℝ}, 1 ≤ J → ∃ U ⊆ M.matrixBox N,
        (U.card:ℝ) ≤ M.jointMaskCost L R*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
        ∀ H, M.BoxTest K N J H →
          M.JointActiveRows hL P S J β R (M.matrixBox N) (M.maskTest U H) ∧
          M.BoxTest K N J (M.maskTest U H) ∧
          ∀ {m : ℕ}, 0 < m → ∀ l₀,
            Nonempty (M.ScheduledLists L ℓ K N m l₀ D C E J (M.maskTest U H))) := by
  obtain ⟨D,hD,C,hC,E,hE,h⟩ := M.scheduledLists
  refine ⟨D,hD,C,hC,E,hE,?_⟩
  intro L ℓ K N hL hbase hf hg hN F G hF hf' hG hg' β hβ R
  let P := fun n => Classical.choice (hf hL .P hN F hF hf' (maskBand_pos n))
  let S := fun n => Classical.choice (hg hL .P hN (M.exchangeKernel G)
    (M.exchangeKernel_box hG) (fun p => hg' _) (maskBand_pos n))
  refine ⟨P,S,fun k => ⟨M.truncateLevels_one .P hL K F hf' k,
    M.truncateLevels_one .S hL K G hg' k⟩,?_,?_⟩
  · intro H hu hs
    refine ⟨M.jointActiveRows_constant hL P S β R _ H,?_⟩
    intro m hm
    exact h hbase hN le_rfl _ ⟨fun _ => hu,fun _ => hs,by simp [testDelta]⟩ hm 0
  · intro J hj
    obtain ⟨U,hu,hc,ha⟩ := M.jointMask hL P S (zero_lt_one.trans_le hj) hβ R (M.matrixBox N)
    refine ⟨U,hu,hc,?_⟩
    intro H hh
    exact ⟨ha H (fun k x r hn => (hh.2.1 (k+1) x r hn).trans (hh.2.1 k x r hn).symm),
      hh.mask U,fun hm => h hbase hN hj _ (hh.mask U) hm⟩

namespace ListResult

variable {M : GradedModel.{0} d} [M.ProductLaws] {ℓ K N : ℕ} {H : ℕ → M.TestEntry}
    {A B A' B' : ℝ} (W : M.ListResult ℓ K N H A B) (V : M.ListResult ℓ K N H A' B')

theorem changeBudget :
    M.ChangeBudget W.T (B*M.matrixBallConstant M.productTileRadius) N := by
  have hb : 0 ≤ B := le_trans (by positivity) (W.length 0 1)
  have hc := M.one_le_band_constant
  refine ⟨mul_nonneg hb (zero_le_one.trans hc),?_,?_⟩
  · rw [mul_assoc]
    exact W.total
  · intro m p
    exact (W.packing m p).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb hc) (by positivity))

def differenceBudget (M : GradedModel.{0} d) [M.ProductLaws] (B B' : ℝ) :=
  B*M.matrixBallConstant M.productTileRadius + B'*M.matrixBallConstant M.productTileRadius

def exceptionalCharts {L : ℕ} (hbase : L = 2^ℓ) (R : ℝ) (S : Finset M.BandKey)
    (hs : ∀ j ∈ S, j.1 ≤ K) : M.ExceptionalCharts R L K N (differenceBudget M B B') where
  T := W.T ∪ V.T
  marks := M.band_marks_union W.changeBudget V.changeBudget
  J := S.filter fun j => M.markCrossing (W.T ∪ V.T) (markDepth ℓ K j.1)
    (M.bandNeighborhood R (scale L K j.1) (markDepth ℓ K j.1) j.2)
  n := markDepth ℓ K
  level := fun j h => hs j (mem_filter.mp h).1
  size := fun j _ => (markDepth_scale hbase K j.1).symm
  exceptional := fun _ h => (mem_filter.mp h).2

theorem regular_chart {L : ℕ} (hbase : L = 2^ℓ) (R : ℝ) (S : Finset M.BandKey)
    (hs : ∀ j ∈ S, j.1 ≤ K) (j : M.BandKey) (hj : j ∈ S)
    (hr : j ∉ (W.exceptionalCharts V hbase R S hs).J) :
    ∃ X : M.RowFactors, ∀ e ∈ M.bandNeighborhood R (scale L K j.1) (markDepth ℓ K j.1) j.2,
      W.difference V (j.1+1) e = X ∧ W.difference V j.1 e = X :=
  W.difference_common V j.1 (hs j hj) _ (fun h => hr (mem_filter.mpr ⟨hj,h⟩))

end ListResult

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

omit [M.AxisLaws] in
/-- Distinct roots at a given depth occupy disjoint lattice cells. -/
theorem root_packing (n : ℕ) (R : Finset (M.Point ℤ)) :
    M.ChangePacking (R.image (fun p => (n,p))) 1 := by
  intro m p
  let Q := M.marksUnder (R.image fun p => (n,p)) m p
  let A := Q.sigma fun q => M.latticeCellFinset q.1 q.2
  let f : (Σ _ : M.CellLabel, M.Point ℤ) → M.Point ℤ := fun z => z.2
  have hq (q : M.CellLabel) (h : q ∈ Q) : q.1 = n := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
    rfl
  have hi : Set.InjOn f A := by
    rintro ⟨q,x⟩ h ⟨r,y⟩ h' (e : x = y)
    subst y
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨c,d'⟩ := mem_sigma.mp h'
    have ha := (M.digitAddress_eq_iff _ _ _).mpr ((M.mem_latticeCellFinset _ _ _).mp b)
    have hc := (M.digitAddress_eq_iff _ _ _).mpr ((M.mem_latticeCellFinset _ _ _).mp d')
    have he : q.1 = r.1 := (hq _ a).trans (hq _ c).symm
    rw [he] at ha
    have : q = r := Prod.ext he (ha.symm.trans hc)
    subst r
    rfl
  have hs : A.image f ⊆ M.latticeCellFinset m p := by
    rintro x hx
    obtain ⟨⟨q,y⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_sigma.mp hy
    exact (M.mem_latticeCellFinset _ _ _).mpr
      ((mem_filter.mp a).2 ((M.mem_latticeCellFinset _ _ _).mp b))
  have h := card_le_card hs
  rw [card_image_of_injOn hi,card_latticeCellFinset] at h
  rw [one_mul]
  change (∑ q ∈ Q, M.cellVolume q) ≤ _
  have he : (∑ q ∈ Q, M.cellVolume q) = (A.card:ℝ) := by
    unfold A
    rw [card_sigma]
    simp only [Nat.cast_sum,card_latticeCellFinset,Nat.cast_pow,Nat.cast_ofNat,cellVolume]
  rw [he]
  exact_mod_cast h

/-- The list approximation. Include the retained roots even if the first report is empty.
One may add any prescribed finite family of roots at the same depth. -/
theorem listResult_with_roots [M.BracketLaws] :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ E ≥ (0:ℝ),
      ∀ {L ℓ K N : ℕ}, L = 2^ℓ → scale L K 0 ≤ N → ∀ {J : ℝ}, 1 ≤ J →
      ∀ H, M.BoxTest K N J H → ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∃ W : M.ListResult ℓ K N H (D*θ) (C*(J/θ)^E),
        (θ = 1 → W.L = (fun _ _ => [])) ∧
        ∀ R : Finset (M.Point ℤ), ∃ S : Finset (M.Point ℤ), R ⊆ S ∧
          (∀ k e, M.digitAddress (markDepth ℓ K 0) e ∉ S → W.L k e = []) ∧
          M.ChangePacking (W.T ∪ S.image (fun p => (markDepth ℓ K 0,p)))
            ((C+1)*(J/θ)^E) := by
  obtain ⟨D,hd,C,hc,E,he,h⟩ := M.listResult_uniform
  refine ⟨D,hd,C,hc,E,he,?_⟩
  intro L ℓ K N hl hn J hj H hh θ ht ht'
  obtain ⟨W,hw⟩ := h hl hn hj H hh ht ht'
  refine ⟨W,hw,?_⟩
  intro R
  let n := markDepth ℓ K 0
  let S := R ∪ W.U.image (M.digitAddress n)
  refine ⟨S,subset_union_left,?_,?_⟩
  · intro k e ha
    exact W.outside k e fun hu => ha (mem_union_right _ (mem_image_of_mem _ hu))
  intro m p
  have hz : 1 ≤ (J/θ)^E := Real.one_le_rpow ((one_le_div ht).mpr (ht'.trans hj)) he
  have hb := add_le_add (W.packing m p) (M.root_packing n S m p)
  rw [← add_mul] at hb
  rw [marksUnder,filter_union]
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => M.cellVolume_nonneg q)
  · rw [add_mul,one_mul]
    exact add_le_add le_rfl hz

end NilpotentActions.GradedModel
end
