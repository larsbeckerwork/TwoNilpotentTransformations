module

public import Nilpotent.Fitting.LeastSquares

/-!
# Observation histories
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical NNReal ContDiff
namespace NilpotentActions

/-- n = k-i levels separate the current column from the ancestor. -/
def historyFactor (d : ℕ) (L δ : ℝ) (n : ℕ) (l : ℤ) :=
  (2 : ℝ)^l * (δ/L^n)^((d : ℝ)⁻¹)

theorem sum_history_powers {a b : ℤ} (hab : a ≤ b) :
    ∑ l ∈ Icc a b, (2 : ℝ)^l ≤ 2*(2 : ℝ)^b := by
  rw [Int.Icc_eq_finset_map,sum_map]
  let N := (b+1-a).toNat
  let g (j : ℕ) := (2 : ℝ)^(a+(j : ℤ))
  change ∑ j ∈ range N, g j ≤ _
  have he (j : ℕ) : g j = g (j+1)-g j := by
    unfold g
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    conv_rhs => lhs; rw [zpow_add₀ (by norm_num),zpow_one]
    ring
  have hn : a+(N : ℤ) = b+1 := by unfold N; omega
  rw [sum_congr rfl (g := fun j => g (j+1)-g j) (fun j _ => he j),sum_range_sub]
  refine (sub_le_self _ (by unfold g; positivity)).trans_eq ?_
  rw [show g N = (2 : ℝ)^(a+(N : ℤ)) from rfl,hn,zpow_add₀ (by norm_num),zpow_one,mul_comm]

theorem historyFactor_sum {L δ : ℝ} {d : ℕ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (hRatio : 2 < L^((d : ℝ)⁻¹)) (k m₀ : ℕ) (m : ℤ) (hm : -(m₀ : ℤ) ≤ m) :
    ∑ i ∈ range (k+1), ∑ l ∈ Icc (-(m₀ : ℤ)) (m+((k-i : ℕ) : ℤ)),
      historyFactor d L δ (k-i) l ≤
        (2/(1-2/L^((d : ℝ)⁻¹))) * (2 : ℝ)^m * δ^((d : ℝ)⁻¹) := by
  let α := (d : ℝ)⁻¹
  let r := 2/L^α
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity)).mpr hRatio
  have hsum : ∑ n ∈ range (k+1), r^n ≤ 1/(1-r) := by
    rw [le_div_iff₀ (by linarith),geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have hterm (n : ℕ) : ∑ l ∈ Icc (-(m₀ : ℤ)) (m+(n : ℤ)), historyFactor d L δ n l ≤
      (2*(2 : ℝ)^m*δ^α)*r^n := by
    unfold historyFactor
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (sum_history_powers (a := -(m₀ : ℤ))
      (b := m+(n : ℤ)) (by omega)) (by positivity)).trans_eq
    have hpow : (L^n)^α = (L^α)^n := by
      rw [← Real.rpow_natCast_mul hL.le,← Real.rpow_mul_natCast hL.le,mul_comm (n : ℝ)]
    change 2*(2 : ℝ)^(m+(n : ℤ))*(δ/L^n)^α = _
    rw [zpow_add₀ (by norm_num),zpow_natCast,Real.div_rpow hδ (by positivity),hpow]
    unfold r
    rw [div_pow]
    ring
  refine (sum_le_sum fun i _ => hterm (k-i)).trans ?_
  rw [← mul_sum]
  have href : (∑ i ∈ range (k+1),r^(k-i)) = ∑ i ∈ range (k+1),r^i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun i => r^i) (k+1)
  rw [href]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  unfold r α
  ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def historyProduct (p : (M.Index → ℝ) × (M.Index → ℝ)) : M.Index → ℝ :=
  ((⟨p.1⟩ : M.Point ℝ) * (⟨p.2⟩ : M.Point ℝ)).coord

def historyConjugation (p : (M.Index → ℝ) × (M.Index → ℝ)) : M.Index → ℝ :=
  M.historyProduct (M.historyProduct p,-p.1)

theorem historyConjugation_apply (a b : M.Point ℝ) :
    M.historyConjugation (a.coord,b.coord) = (a*b*a⁻¹).coord := rfl

set_option maxHeartbeats 1500000 in
theorem historyConjugation_smooth :
    letI := M.finiteIndex
    ContDiff ℝ ∞ M.historyConjugation := by
  let _ := M.finiteIndex
  have h : ContDiff ℝ ∞ M.historyProduct := contDiff_pi.mpr M.contDiff_productCoord
  have hf : ContDiff ℝ ∞ (fun p : (M.Index → ℝ) × (M.Index → ℝ) => -p.1) := contDiff_fst.neg
  exact h.comp (h.prodMk hf)

set_option maxHeartbeats 1000000 in
theorem historyConjugation_lipschitz (B : ℝ) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ a b : M.Point ℝ, ‖a.coord‖ ≤ B → ‖b.coord‖ ≤ B →
      ‖(a*b*a⁻¹).coord‖ ≤ K*‖b.coord‖ := by
  let _ := M.finiteIndex
  obtain ⟨K,hK⟩ := M.historyConjugation_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : (M.Index → ℝ) × (M.Index → ℝ)) B)
    (isCompact_closedBall (0 : (M.Index → ℝ) × (M.Index → ℝ)) B)
  refine ⟨K,fun a b ha hb => ?_⟩
  have h (v : M.Index → ℝ) (hv : ‖v‖ ≤ B) :
      (a.coord,v) ∈ Metric.closedBall (0 : (M.Index → ℝ) × (M.Index → ℝ)) B := by
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le ha hv
  have h0 : M.historyConjugation (a.coord,0) = 0 := by
    rw [show M.historyConjugation (a.coord,0) = (a*1*a⁻¹).coord from
      M.historyConjugation_apply a 1,mul_one,mul_inv_cancel]
    rfl
  have he := hK.dist_le_mul _ (h b.coord hb) _ (h 0 (by simpa using (norm_nonneg _).trans ha))
  rw [h0,M.historyConjugation_apply,dist_zero_right,Prod.dist_eq,dist_self,dist_zero_right,
    max_eq_right (norm_nonneg _)] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem historyConjugation_gauge {R : ℝ} (hR : 1 ≤ R) :
    ∃ C ≥ (1 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ R → ∀ a b : M.Point ℝ,
      M.gauge a ≤ 1 → M.gauge b ≤ ε → M.gauge (a*b*a⁻¹) ≤ C*ε^((d : ℝ)⁻¹) := by
  let _ := M.finiteIndex
  obtain ⟨K,hK⟩ := M.historyConjugation_lipschitz (R^d)
  let C := max 1 ((K : ℝ)*R^d)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_le_one.trans hC
  have hR₀ : 0 < R := by linarith
  refine ⟨C,hC,?_⟩
  intro ε hε hεR a b ha hb
  let u := ε/R
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : u ≤ 1 := (div_le_one hR₀).mpr hεR
  have huε : u ≤ ε := div_le_self hε.le hR
  have ha' : ‖a.coord‖ ≤ R^d := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he := (M.gauge_le_iff a zero_le_one).mp ha i
    rw [one_pow] at he
    exact he.trans (one_le_pow₀ hR)
  have hb' : ‖b.coord‖ ≤ R^d*u := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have he := (M.gauge_le_iff b hε.le).mp hb i
    have heq : ε = R*u := (mul_div_cancel₀ _ hR₀.ne').symm
    rw [heq,mul_pow] at he
    exact he.trans (mul_le_mul (pow_le_pow_right₀ hR (M.bound i))
      (by simpa only [pow_one] using pow_le_pow_of_le_one hu.le hu₁ (M.positive i))
      (by positivity) (by positivity))
  have hc : ‖(a*b*a⁻¹).coord‖ ≤ C*u := by
    refine (hK a b ha' (hb'.trans (mul_le_of_le_one_right (by positivity) hu₁))).trans ?_
    exact (mul_le_mul_of_nonneg_left hb' (NNReal.coe_nonneg K)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le)
  apply (M.gauge_le_iff _ (by positivity)).mpr
  intro i
  have hd : 0 < d := (M.positive i).trans_le (M.bound i)
  have hα : (d : ℝ)⁻¹*(M.weight i : ℝ) ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_one (by positivity)]
    exact_mod_cast M.bound i
  have hu' : u ≤ (ε^((d : ℝ)⁻¹))^M.weight i := by
    rw [← Real.rpow_mul_natCast hε.le]
    exact (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu hu₁ hα :
      u ≤ u^((d : ℝ)⁻¹*(M.weight i : ℝ))).trans
        (Real.rpow_le_rpow hu.le huε (by positivity))
  rw [mul_pow]
  exact ((norm_le_pi_norm _ i).trans hc).trans (mul_le_mul
    (by simpa only [pow_one] using pow_le_pow_right₀ hC (M.positive i)) hu' hu.le (by positivity))

abbrev HistoryRow := ℝ × M.Vertical (R := ℝ)

/-- When first is true this is p_c(x,u). Otherwise it is q_c(y,v). -/
def historyPoint (first : Bool) (c : ℝ) (r : M.HistoryRow) : M.Point ℝ :=
  if first then M.yAxis (-r.1-c)*M.xAxis r.1*r.2.val
  else M.xAxis (-r.1-c)*M.yAxis r.1*r.2.val

def historyTranslation (first : Bool) (c : ℝ) : M.Point ℝ :=
  if first then M.yAxis c else M.xAxis c

omit [M.ProductLaws] in
theorem historyTranslation_gauge (first : Bool) (c : ℝ) :
    M.gauge (M.historyTranslation first c) = |c| := by
  cases first
  · exact M.gauge_coordinateAxis M.xIndex M.xWeight c
  · exact M.gauge_coordinateAxis M.yIndex M.yWeight c

variable [M.AxisLaws]

theorem historyPoint_translate (first : Bool) (c b : ℝ) (r : M.HistoryRow) :
    M.historyPoint first c r = M.historyTranslation first (b-c)*M.historyPoint first b r := by
  have he : -r.1-c = b-c+(-r.1-b) := by ring
  cases first
  · change M.xAxis (-r.1-c)*M.yAxis r.1*r.2.val = M.xAxis (b-c)*
      (M.xAxis (-r.1-b)*M.yAxis r.1*r.2.val)
    simp only [he,M.xAxis_add (b-c) (-r.1-b),mul_assoc]
  · change M.yAxis (-r.1-c)*M.xAxis r.1*r.2.val = M.yAxis (b-c)*
      (M.yAxis (-r.1-b)*M.xAxis r.1*r.2.val)
    simp only [he,M.yAxis_add (b-c) (-r.1-b),mul_assoc]

set_option maxHeartbeats 1100000 in
theorem history_ancestor {R : ℝ} (hR : 1 ≤ R) :
    ∃ C ≥ (1 : ℝ), ∀ (first : Bool) {b c t ε : ℝ}, 0 < t → |b-c| ≤ t →
      0 < ε → ε ≤ R → ∀ r s : M.HistoryRow,
        M.gaugeDist (M.historyPoint first b r) (M.historyPoint first b s) ≤ ε*t →
        M.gaugeDist (M.historyPoint first c r) (M.historyPoint first c s) ≤
          C*t*ε^((d : ℝ)⁻¹) := by
  obtain ⟨C,hC,h⟩ := M.historyConjugation_gauge hR
  refine ⟨C,hC,?_⟩
  intro first b c t ε ht hbc hε hεR r s hrs
  let g := M.historyTranslation first (b-c)
  let u := M.historyPoint first b r * (M.historyPoint first b s)⁻¹
  let D := M.dilationHom t⁻¹
  have hD (x : M.Point ℝ) : M.gauge (D x) = M.gauge x / t := by
    rw [div_eq_inv_mul]
    exact M.gauge_dilate (inv_pos.mpr ht) _
  have hG : M.gauge (D g) ≤ 1 := by
    rw [hD,div_le_one ht]
    exact (M.historyTranslation_gauge first (b-c)).trans_le hbc
  have hU : M.gauge (D u) ≤ ε := by
    rw [hD,div_le_iff₀ ht]
    exact hrs
  have hC' : M.gauge (D (g*u*g⁻¹)) ≤ C*ε^((d : ℝ)⁻¹) := by
    rw [map_mul,map_mul,map_inv]
    exact h hε hεR _ _ hG hU
  rw [hD,div_le_iff₀ ht,mul_right_comm] at hC'
  rw [M.historyPoint_translate first c b r,M.historyPoint_translate first c b s,gaugeDist]
  change M.gauge (g * M.historyPoint first b r * (g * M.historyPoint first b s)⁻¹) ≤ _
  rw [mul_inv_rev,← mul_assoc, mul_assoc g]
  exact hC'

/-- At every ancestor the pairwise diameter
bound holds both in group units and in units of the corresponding radius.
The sum includes all negative lags down to -m₀. -/
theorem history_diameter {R L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ C ≥ (1 : ℝ), ∀ (first : Bool) (k m₀ : ℕ) (m : ℤ), -(m₀ : ℤ) ≤ m →
      ∀ (δ : ℝ), 0 < δ → δ ≤ R → ∀ (t c : ℕ → ℝ),
      (∀ i ≤ k, 0 < t i) → (∀ i ≤ k, t k = t i/L^(k-i)) →
      (∀ i ≤ k, |c k-c i| ≤ t i) → ∀ E : Set M.HistoryRow,
      (∀ r ∈ E, ∀ s ∈ E,
        M.gaugeDist (M.historyPoint first (c k) r) (M.historyPoint first (c k) s) ≤ δ*t k) →
      (∀ i ≤ k, ∀ r ∈ E, ∀ s ∈ E,
        let D := M.gaugeDist (M.historyPoint first (c i) r) (M.historyPoint first (c i) s)
        D ≤ C*t i*(δ/L^(k-i))^((d : ℝ)⁻¹) ∧
        ∀ l : ℤ, D/((2 : ℝ)^(-l)*t i) ≤ C*historyFactor d L δ (k-i) l) ∧
      ∑ i ∈ range (k+1), ∑ l ∈ Icc (-(m₀ : ℤ)) (m+((k-i : ℕ) : ℤ)),
        historyFactor d L δ (k-i) l ≤
          (2/(1-2/L^((d : ℝ)⁻¹))) * (2 : ℝ)^m * δ^((d : ℝ)⁻¹) := by
  obtain ⟨C,hC,h⟩ := M.history_ancestor hR
  refine ⟨C,hC,?_⟩
  intro first k m₀ m hm δ hδ hδR t c ht hscale hc E hE
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨?_,historyFactor_sum hL₀ hδ.le hRatio k m₀ m hm⟩
  intro i hi r hr s hs D
  have hti := ht i hi
  let ε := δ/L^(k-i)
  have hεR : ε ≤ R := (div_le_self hδ.le (one_le_pow₀ hL)).trans hδR
  have hD : D ≤ C*t i*ε^((d : ℝ)⁻¹) := by
    apply h first hti (hc i hi) (by unfold ε; positivity) hεR r s
    refine (hE r hr s hs).trans_eq ?_
    rw [hscale i hi]
    unfold ε
    ring
  refine ⟨hD,fun l => ?_⟩
  rw [div_le_iff₀ (by positivity),historyFactor,_root_.zpow_neg]
  refine hD.trans_eq ?_
  unfold ε
  have hn : (2 : ℝ)^l ≠ 0 := by positivity
  field_simp

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

section Atoms

variable {Ω X L : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype L]
  (μ : Measure Ω) (B : X → Set Ω) (label : Ω → L) (v : ℝ)

/-- At a fixed center record all compatible candidate rows and its label. -/
def centerRecord (z : Ω) : Finset X × L := (univ.filter (fun x => z ∈ B x),label z)

omit [MeasurableSpace Ω] [Fintype L] in
@[simp] theorem centerRecord_mem (x : X) (z : Ω) :
    x ∈ (centerRecord B label z).1 ↔ z ∈ B x := by simp [centerRecord]

def centerPart (w : Finset X × L) := {z | centerRecord B label z = w}

omit [Fintype L] in
theorem measurableSet_centerPart (hm : ∀ x, MeasurableSet (B x))
    (hl : ∀ l, MeasurableSet {z | label z = l}) (w : Finset X × L) :
    MeasurableSet (centerPart B label w) := by
  have he : centerPart B label w = {z | label z = w.2} ∩
      ⋂ x, (if x ∈ w.1 then B x else (B x)ᶜ) := by
    ext z
    rw [centerPart,Set.mem_ofPred,Prod.ext_iff,Set.mem_inter_iff,Set.mem_iInter]
    constructor
    · rintro ⟨h,k⟩
      refine ⟨k,fun x => ?_⟩
      rw [← h]
      split
      · exact (centerRecord_mem B label x z).mp (by assumption)
      · exact fun hx => (by assumption : x ∉ (centerRecord B label z).1)
          ((centerRecord_mem B label x z).mpr hx)
    · rintro ⟨k,h⟩
      refine ⟨Finset.ext fun x => ?_,k⟩
      rw [centerRecord_mem]
      specialize h x
      split at h
      · exact iff_of_true h (by assumption)
      · exact iff_of_false h (by assumption)
  rw [he]
  refine (hl _).inter (MeasurableSet.iInter fun x => ?_)
  split
  · exact hm x
  · exact (hm x).compl

def centerWeight (w : Finset X × L) : ℝ :=
  if w.1.Nonempty then μ.real (centerPart B label w)/v else 0

omit [Fintype L] in
theorem centerWeight_nonneg (hv : 0 < v) (w : Finset X × L) :
    0 ≤ centerWeight μ B label v w := by
  unfold centerWeight
  split
  · exact div_nonneg measureReal_nonneg hv.le
  · exact le_rfl

omit [Fintype L] in
theorem centerWeight_support {w : Finset X × L} (hw : 0 < centerWeight μ B label v w) :
    w.1.Nonempty ∧ ∃ z, centerRecord B label z = w := by
  unfold centerWeight at hw
  split at hw
  · refine ⟨by assumption,?_⟩
    by_contra he
    have hn : centerPart B label w = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz => he ⟨z,hz⟩)
    rw [hn,measureReal_empty,zero_div] at hw
    exact lt_irrefl _ hw
  · exact (lt_irrefl _ hw).elim

theorem centerWeight_event (hm : ∀ x, MeasurableSet (B x)) (hf : ∀ x, μ (B x) ≠ ∞)
    (hl : ∀ l, MeasurableSet {z | label z = l}) (P : Finset X × L → Prop)
    [DecidablePred P] (hP : ∀ w, P w → w.1.Nonempty) :
    (∑ w ∈ univ.filter P, centerWeight μ B label v w) =
      μ.real {z | P (centerRecord B label z)}/v := by
  let S := univ.filter P
  have hN (w) (hw : w ∈ S) := hP w (mem_filter.mp hw).2
  have hfin (w) (hw : w ∈ S) : μ (centerPart B label w) ≠ ∞ := by
    obtain ⟨x,hx⟩ := hN w hw
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := B x) ?_) (lt_top_iff_ne_top.mpr (hf x)))
    intro z hz
    rw [← centerRecord_mem B label,show centerRecord B label z = w from hz]
    exact hx
  have hd : Set.PairwiseDisjoint (↑S) (centerPart B label) := by
    intro w _ u _ h
    exact Set.disjoint_left.mpr fun z hz hz' => h
      ((show centerRecord B label z = w from hz).symm.trans hz')
  have hU : {z | P (centerRecord B label z)} = ⋃ w ∈ S, centerPart B label w := by
    ext z
    simp [S,centerPart]
  rw [hU,measureReal_biUnion_finset hd (fun w _ => measurableSet_centerPart B label hm hl w)
    hfin,sum_div]
  exact sum_congr rfl fun w hw => ite_eq_left (hN w hw)

theorem centerWeight_law (hm : ∀ x, MeasurableSet (B x)) (hf : ∀ x, μ (B x) ≠ ∞)
    (hl : ∀ l, MeasurableSet {z | label z = l}) (hv : 0 < v) (hB : ∀ x, μ.real (B x) = v)
    (x : X) : (∑ w ∈ univ.filter (fun w : Finset X × L => x ∈ w.1),
        centerWeight μ B label v w) = 1 := by
  rw [centerWeight_event μ B label v hm hf hl (fun w => x ∈ w.1) (fun _ h => ⟨x,h⟩)]
  simp only [centerRecord_mem,Set.ofPred_mem_eq,hB,div_self hv.ne']

theorem centerWeight_all (hm : ∀ x, MeasurableSet (B x)) (hf : ∀ x, μ (B x) ≠ ∞)
    (hl : ∀ l, MeasurableSet {z | label z = l}) {E : Finset X} (hE : E.Nonempty) :
    (∑ w ∈ univ.filter (fun w : Finset X × L => E ⊆ w.1), centerWeight μ B label v w) =
      μ.real (⋂ x ∈ E, B x)/v := by
  rw [centerWeight_event μ B label v hm hf hl (fun w => E ⊆ w.1) (fun _ h => hE.mono h)]
  congr 2
  ext z
  simp [Finset.subset_iff]

theorem centerWeight_any (hm : ∀ x, MeasurableSet (B x)) (hf : ∀ x, μ (B x) ≠ ∞)
    (hl : ∀ l, MeasurableSet {z | label z = l}) (E : Finset X) :
    (∑ w ∈ univ.filter (fun w : Finset X × L => ∃ x ∈ E, x ∈ w.1), centerWeight μ B label v w) =
      μ.real (⋃ x ∈ E, B x)/v := by
  rw [centerWeight_event μ B label v hm hf hl (fun w => ∃ x ∈ E, x ∈ w.1) (by
    rintro w ⟨x,_,hx⟩; exact ⟨x,hx⟩)]
  congr 2
  ext z
  simp

end Atoms

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev CenterCoords := ℝ × (M.verticalIndices → ℝ)

def centerRow (z : M.CenterCoords) : M.HistoryRow := (z.1,M.verticalRealCoordinates z.2)

def centerSection (first : Bool) (c x : ℝ) : M.Point ℝ :=
  if first then M.yAxis (-x-c)*M.xAxis x else M.xAxis (-x-c)*M.yAxis x

theorem historyPoint_centerRow (first : Bool) (c : ℝ) (z : M.CenterCoords) :
    M.historyPoint first c (M.centerRow z) =
      M.centerSection first c z.1 * (M.verticalRealCoordinates z.2).val := by
  cases first <;> rfl

theorem centerMul_measurable {Y : Type*} [MeasurableSpace Y] (a b : Y → M.Point ℝ)
    (ha : ∀ i, Measurable (fun y => (a y).coord i)) (hb : ∀ i, Measurable (fun y => (b y).coord i))
    (i : M.Index) : Measurable (fun y => (a y*b y).coord i) := by
  refine ((ha i).add (hb i)).add (M.measurable_eval_correction i
    (fun y => Sum.elim (a y).coord (b y).coord) ?_)
  rintro (j|j)
  · exact ha j
  · exact hb j

theorem centerVertical_measurable (i : M.Index) :
    Measurable (fun u : M.verticalIndices → ℝ => (M.verticalRealCoordinates u).val.coord i) := by
  change Measurable (fun u : M.verticalIndices → ℝ =>
    if h : i ≠ M.xIndex ∧ i ≠ M.yIndex then u ⟨i,h⟩ else 0)
  by_cases h : i ≠ M.xIndex ∧ i ≠ M.yIndex
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

def centerVerticalMap (a b : M.Point ℝ) (u : M.verticalIndices → ℝ) : M.verticalIndices → ℝ :=
  fun i => (a * (M.verticalRealCoordinates u).val * b).coord i.val

set_option maxHeartbeats 1200000 in
theorem centerVerticalMap_preserves (a b : M.Point ℝ) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    MeasurePreserving (M.centerVerticalMap a b) volume volume := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let U (x : M.verticalIndices → ℝ) := (M.verticalRealCoordinates x).val
  let C (i : M.verticalIndices) (x : M.verticalIndices → ℝ) :=
    (a*U x*b).coord i.val - x i
  have hm (i : M.verticalIndices) : Measurable (C i) :=
    (M.centerMul_measurable (fun x => a*U x) (fun _ => b)
      (M.centerMul_measurable (fun _ => a) U (fun _ => measurable_const)
        M.centerVertical_measurable) (fun _ => measurable_const) i.val).sub (measurable_pi_apply i)
  have hl (i : M.verticalIndices) (x y : M.verticalIndices → ℝ)
      (h : ∀ j : M.verticalIndices, M.weight j.val < M.weight i.val → x j = y j) :
      C i x = C i y := by
    let P (j : M.Index) (v w : M.Point ℝ) :=
      (M.correction j).eval₂ (Int.castRingHom ℝ) (Sum.elim v.coord w.coord)
    have he (j : M.Index) (hj : M.weight j < M.weight i.val) :
        (U x).coord j = (U y).coord j := by
      dsimp [U,verticalRealCoordinates]
      split
      · exact h _ hj
      · rfl
    have h₁ (j : M.Index) (hj : M.weight j ≤ M.weight i.val) :
        P j a (U x) = P j a (U y) := by
      refine M.correction_eval_congr_below j ?_
      rintro (k|k) hk
      · rfl
      · exact he k (lt_of_lt_of_le hk hj)
    have h₂ : P i.val (a*U x) b = P i.val (a*U y) b := by
      refine M.correction_eval_congr_below i.val ?_
      rintro (j|j) hj
      · change a.coord j+(U x).coord j+P j a (U x) = a.coord j+(U y).coord j+P j a (U y)
        rw [he j hj,h₁ j (le_of_lt hj)]
      · rfl
    have hi (z : M.verticalIndices → ℝ) : (U z).coord i.val = z i := dite_eq_left i.property
    change a.coord i.val+(U x).coord i.val+P i.val a (U x)+b.coord i.val+P i.val (a*U x) b-x i =
      a.coord i.val+(U y).coord i.val+P i.val a (U y)+b.coord i.val+P i.val (a*U y) b-y i
    rw [h₁ i.val le_rfl,h₂,hi,hi]
    ring
  have he : M.centerVerticalMap a b = triangularShift univ C := by
    funext x i
    simp only [triangularShift,mem_univ,ite_true,C]
    change (a*U x*b).coord i.val = _
    ring
  rw [he]
  exact triangularShift_preserves (fun i => M.weight i.val) C hm hl univ

/-- Right translation from H_c to H₀, reading the free coordinate of weight
one and all higher coordinates of the difference. -/
def centerShift (first : Bool) (c : ℝ) (r : M.HistoryRow) (z : M.CenterCoords) :
    M.CenterCoords :=
  (z.1 + -r.1, M.centerVerticalMap (M.centerSection first c z.1)
    (M.historyPoint first c r)⁻¹ z.2)

omit [M.ProductLaws] in
theorem centerAxis_measurable {Y : Type*} [MeasurableSpace Y] (i : M.Index)
    (f : Y → ℝ) (hf : Measurable f) (j : M.Index) :
    Measurable (fun y => (M.coordinateAxis i (f y)).coord j) := by
  by_cases h : j = i
  · simpa only [coordinateAxis,ite_eq_left h] using hf
  · simp only [coordinateAxis,ite_eq_right h]
    exact measurable_const

theorem centerShift_preserves (first : Bool) (c : ℝ) (r : M.HistoryRow) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    MeasurePreserving (M.centerShift first c r) volume volume := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let b := (M.historyPoint first c r)⁻¹
  let g (x : ℝ) := M.centerVerticalMap (M.centerSection first c x) b
  have ha (i : M.Index) : Measurable (fun z : M.CenterCoords =>
      (M.centerSection first c z.1).coord i) := by
    have hf := M.centerAxis_measurable (Y := M.CenterCoords)
    cases first
    · exact M.centerMul_measurable _ _
        (hf M.xIndex _ (measurable_fst.neg.sub measurable_const)) (hf M.yIndex _ measurable_fst) i
    · exact M.centerMul_measurable _ _
        (hf M.yIndex _ (measurable_fst.neg.sub measurable_const)) (hf M.xIndex _ measurable_fst) i
  have hm : Measurable (Function.uncurry g) := by
    apply Measurable.of_eval
    intro i
    exact M.centerMul_measurable (fun z : M.CenterCoords =>
      M.centerSection first c z.1*(M.verticalRealCoordinates z.2).val) (fun _ => b)
      (M.centerMul_measurable _ _ ha (fun j => (M.centerVertical_measurable j).comp measurable_snd))
        (fun _ => measurable_const) i.val
  exact (measurePreserving_add_right (volume : Measure ℝ) (-r.1)).skew_product hm
    (Filter.Eventually.of_forall fun x => (M.centerVerticalMap_preserves (M.centerSection first c x) b).map_eq)

def centerMeasure : Measure M.CenterCoords :=
  letI := M.finiteIndex
  letI : Fintype M.verticalIndices := Fintype.ofFinite _
  volume

def centerBox (ρ : ℝ) : Set M.CenterCoords :=
  (Set.Ioo (-ρ) ρ) ×ˢ (Set.pi Set.univ fun i : M.verticalIndices =>
    Set.Ioo (-(ρ^M.weight i.val)) (ρ^M.weight i.val))

def centerVolume (ρ : ℝ) := 2^(Nat.card M.verticalIndices+1) * ρ^M.rowDimension

def centerBall (first : Bool) (c ρ : ℝ) (r : M.HistoryRow) : Set M.CenterCoords :=
  {z | M.gaugeDist (M.historyPoint first c (M.centerRow z)) (M.historyPoint first c r) < ρ}

omit [M.ProductLaws] in
theorem centerVolume_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < M.centerVolume ρ := by
  unfold centerVolume
  positivity

omit [M.ProductLaws] in
theorem measurableSet_centerBox (ρ : ℝ) : MeasurableSet (M.centerBox ρ) := by
  let _ := M.finiteIndex
  exact measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

theorem centerBox_volume {ρ : ℝ} (hρ : 0 < ρ) :
    M.centerMeasure (M.centerBox ρ) = ENNReal.ofReal (M.centerVolume ρ) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  have hq : 2 ≤ M.homogeneousDimension := by
    have hx := sum_erase_add (univ : Finset M.Index) M.weight (mem_univ M.xIndex)
    have hy := sum_erase_add (univ.erase M.xIndex) M.weight (mem_erase.mpr ⟨M.distinct.symm,mem_univ _⟩)
    rw [M.xWeight] at hx
    rw [M.yWeight] at hy
    change _ + 1 = M.homogeneousDimension at hx
    omega
  have hb : M.rowDimension = (M.homogeneousDimension-2)+1 := by
    unfold rowDimension
    omega
  change volume (M.centerBox ρ) = _
  rw [centerBox,Measure.volume_eq_prod,Measure.prod_prod,volume_pi_pi]
  simp only [Real.volume_Ioo,sub_neg_eq_add,← two_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
    ← ENNReal.ofReal_mul (by positivity),prod_mul_distrib,prod_const,card_univ,
    prod_pow_eq_pow_sum,M.sum_weight_verticalIndices,centerVolume,Nat.card_eq_fintype_card,
    hb,pow_succ,pow_succ ρ]
  congr 1
  ring

theorem historyPoint_horizontal (first : Bool) (c : ℝ) (r : M.HistoryRow) :
    M.horizontalHom (M.historyPoint first c r) =
      Multiplicative.ofAdd (if first then (r.1,-r.1-c) else (-r.1-c,r.1)) := by
  have hu : M.horizontalHom r.2.val = 1 := r.2.property
  cases first <;> simp [historyPoint,hu,← ofAdd_add]

theorem centerHorizontal (first : Bool) (c : ℝ) (r : M.HistoryRow) (z : M.CenterCoords) :
    let g := M.historyPoint first c (M.centerRow z) * (M.historyPoint first c r)⁻¹
    |g.coord M.xIndex| = |z.1 + -r.1| ∧ |g.coord M.yIndex| = |z.1 + -r.1| := by
  intro g
  have h : (g.coord M.xIndex,g.coord M.yIndex) =
      if first then (z.1 + -r.1,-(z.1 + -r.1)) else (-(z.1 + -r.1),z.1 + -r.1) := by
    change (M.horizontalHom g).toAdd = _
    unfold g
    rw [map_mul,map_inv,M.historyPoint_horizontal,M.historyPoint_horizontal,
      toAdd_mul,toAdd_inv]
    cases first <;> ext <;> simp [centerRow] <;> ring
  rw [show g.coord M.xIndex = _ from congrArg Prod.fst h,
    show g.coord M.yIndex = _ from congrArg Prod.snd h]
  cases first <;> simp [← sub_eq_add_neg,abs_sub_comm]

theorem centerBall_preimage (first : Bool) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (r : M.HistoryRow) :
    M.centerBall first c ρ r = M.centerShift first c r ⁻¹' M.centerBox ρ := by
  ext z
  let g := M.historyPoint first c (M.centerRow z) * (M.historyPoint first c r)⁻¹
  have hx : |g.coord M.xIndex| = |z.1 + -r.1| := (M.centerHorizontal first c r z).1
  have hy : |g.coord M.yIndex| = |z.1 + -r.1| := (M.centerHorizontal first c r z).2
  have hv (i : M.verticalIndices) : (M.centerShift first c r z).2 i = g.coord i.val := by
    unfold g
    rw [M.historyPoint_centerRow]
    rfl
  change M.gauge g < ρ ↔ (M.centerShift first c r z) ∈ M.centerBox ρ
  rw [M.gauge_lt_iff _ hρ.le,centerBox,Set.mem_prod]
  change _ ↔ (z.1 + -r.1 ∈ Set.Ioo (-ρ) ρ) ∧ _
  constructor
  · intro h
    refine ⟨abs_lt.mp ?_,fun i _ => ?_⟩
    · simpa only [M.xWeight,pow_one,hx] using h M.xIndex
    · rw [hv]
      exact abs_lt.mp (h i.val)
  · rintro ⟨hh,hv'⟩ i
    by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · have he := hv' ⟨i,hi⟩ (Set.mem_univ _)
      rw [hv] at he
      exact abs_lt.mpr he
    · simp only [not_and_or,not_not] at hi
      rcases hi with rfl | rfl
      · rw [hx,M.xWeight,pow_one]
        exact abs_lt.mpr hh
      · rw [hy,M.yWeight,pow_one]
        exact abs_lt.mpr hh

theorem measurableSet_centerBall (first : Bool) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (r : M.HistoryRow) :
    MeasurableSet (M.centerBall first c ρ r) := by
  rw [M.centerBall_preimage first c hρ]
  exact (M.measurableSet_centerBox ρ).preimage (M.centerShift_preserves first c r).measurable

theorem centerBall_volume (first : Bool) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (r : M.HistoryRow) :
    M.centerMeasure (M.centerBall first c ρ r) = ENNReal.ofReal (M.centerVolume ρ) := by
  rw [M.centerBall_preimage first c hρ,← M.centerBox_volume hρ]
  exact (M.centerShift_preserves first c r).measure_preimage
    (M.measurableSet_centerBox ρ).nullMeasurableSet

theorem centerBall_real (first : Bool) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (r : M.HistoryRow) :
    M.centerMeasure.real (M.centerBall first c ρ r) = M.centerVolume ρ := by
  rw [Measure.real,M.centerBall_volume first c hρ,ENNReal.toReal_ofReal (M.centerVolume_pos hρ).le]

variable {X L : Type*} [Fintype X] [Fintype L]

def centerAtomWeight (first : Bool) (c ρ : ℝ) (rows : X → M.HistoryRow)
    (label : M.CenterCoords → L) :=
  centerWeight M.centerMeasure (fun x => M.centerBall first c ρ (rows x)) label (M.centerVolume ρ)

/-- The law given a candidate row uses
the same positive atom weights for every candidate compatible with the center.
The weight is zero outside the finite list of nonempty patterns. -/
theorem center_atom (first : Bool) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (rows : X → M.HistoryRow) (label : M.CenterCoords → L)
    (hl : ∀ l, MeasurableSet {z | label z = l}) :
    let weight := M.centerAtomWeight first c ρ rows label
    (∀ w, 0 ≤ weight w) ∧
    (∀ w, 0 < weight w → w.1.Nonempty ∧ ∃ z,
      centerRecord (fun x => M.centerBall first c ρ (rows x)) label z = w) ∧
    ∀ x : X, ∑ w ∈ univ.filter (fun w : Finset X × L => x ∈ w.1), weight w = 1 := by
  intro weight
  refine ⟨centerWeight_nonneg _ _ _ _ (M.centerVolume_pos hρ),
    fun w => centerWeight_support _ _ _ _ (w := w),?_⟩
  exact centerWeight_law _ _ _ _ (fun x => M.measurableSet_centerBall first c hρ (rows x))
    (fun x => by rw [M.centerBall_volume first c hρ]; exact ENNReal.ofReal_ne_top) hl
    (M.centerVolume_pos hρ) (fun x => M.centerBall_real first c hρ (rows x))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Each observation has a common weight on the rows compatible with it.
Only the law conditional on one row is required to have mass one. -/
structure HistoryExperiment (X Ω : Type*) [Fintype Ω] where
  compatible : Ω → Finset X
  weight : Ω → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  law : ∀ x, (∑ w, if x ∈ compatible w then weight w else 0) = 1

variable {X Ω Ψ Φ : Type*} [Fintype Ω] [Fintype Ψ] [Fintype Φ]

def HistoryExperiment.density (E : HistoryExperiment X Ω) (w : Ω) (x : X) : ℝ :=
  if x ∈ E.compatible w then E.weight w else 0

theorem HistoryExperiment.density_nonneg (E : HistoryExperiment X Ω) (w : Ω) (x : X) :
    0 ≤ E.density w x := by
  unfold density
  split
  · exact E.nonneg w
  · exact le_rfl

theorem HistoryExperiment.density_sum (E : HistoryExperiment X Ω) (x : X) :
    ∑ w, E.density w x = 1 := E.law x

/-- A refinement has one deterministic parent map. The pushforward
identity holds for every pair of a parent observation and a row. -/
structure HistoryRefines (E : HistoryExperiment X Ω) (F : HistoryExperiment X Ψ)
    (parent : Ψ → Ω) : Prop where
  subset : ∀ v, F.compatible v ⊆ E.compatible (parent v)
  push : ∀ w x, ∑ v ∈ univ.filter (fun v => parent v = w), F.density v x = E.density w x

omit [Fintype Ω] in
theorem historyFiberSum_comp (p : Ψ → Ω) (q : Φ → Ψ) (w : Ω) (f : Φ → ℝ) :
    (∑ v ∈ univ.filter (fun v => p v = w), ∑ u ∈ univ.filter (fun u => q u = v), f u) =
      ∑ u ∈ univ.filter (fun u => (p ∘ q) u = w), f u := by
  simp_rw [sum_filter (s := (univ : Finset Φ))]
  rw [sum_comm]
  simp

theorem HistoryRefines.trans {E : HistoryExperiment X Ω} {F : HistoryExperiment X Ψ}
    {G : HistoryExperiment X Φ} {p : Ψ → Ω} {q : Φ → Ψ}
    (hp : HistoryRefines E F p) (hq : HistoryRefines F G q) :
    HistoryRefines E G (p ∘ q) where
  subset v := (hq.subset v).trans (hp.subset _)
  push w x := by
    rw [← historyFiberSum_comp]
    simp_rw [hq.push]
    exact hp.push w x

namespace HistoryExperiment

def pair (E : HistoryExperiment X Ω) (F : HistoryExperiment X Ψ) :
    HistoryExperiment X (Ω × Ψ) where
  compatible w := E.compatible w.1 ∩ F.compatible w.2
  weight w := E.weight w.1 * F.weight w.2
  nonneg w := mul_nonneg (E.nonneg _) (F.nonneg _)
  law x := by
    rw [Fintype.sum_prod_type]
    have he (w v) : (if x ∈ E.compatible w ∩ F.compatible v then E.weight w * F.weight v else 0)
        = E.density w x * F.density v x := by
      simp [density,ite_mul,mul_ite,ite_and]
      split <;> simp_all
    simp_rw [he,← mul_sum,F.density_sum,mul_one,E.density_sum]

theorem pair_density (E : HistoryExperiment X Ω) (F : HistoryExperiment X Ψ) (w : Ω × Ψ) (x : X) :
    (E.pair F).density w x = E.density w.1 x * F.density w.2 x := by
  simp [density,pair,ite_mul,mul_ite,ite_and]
  split <;> simp_all

end HistoryExperiment

theorem HistoryRefines.pair {Γ : Type*} [Fintype Γ]
    {E : HistoryExperiment X Ω} {F : HistoryExperiment X Ψ}
    {G : HistoryExperiment X Φ} {H : HistoryExperiment X Γ} {p : Ψ → Ω} {q : Γ → Φ}
    (hp : HistoryRefines E F p) (hq : HistoryRefines G H q) :
    HistoryRefines (E.pair G) (F.pair H) (Prod.map p q) where
  subset v := inter_subset_inter (hp.subset _) (hq.subset _)
  push := by
    rintro ⟨w,u⟩ x
    rw [HistoryExperiment.pair_density,← hp.push,← hq.push,sum_filter,sum_filter,sum_filter,
      Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp [HistoryExperiment.pair_density,ite_mul,mul_ite,ite_and]
    split <;> simp_all

section Independent

variable {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]

abbrev HistoryChoices (A : ι → Type*) (s : Finset ι) := ∀ i : s, A i.val

def historyRestrict {s t : Finset ι} (h : s ⊆ t) (v : HistoryChoices A t) :
    HistoryChoices A s := fun i => v ⟨i.val,h i.property⟩

theorem historyIndicator_prod {J : Type*} [Fintype J] (P : J → Prop) [DecidablePred P]
    (f : J → ℝ) :
    (if ∀ i, P i then ∏ i, f i else 0) = ∏ i, if P i then f i else 0 := by
  split
  · rename_i h
    exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

namespace HistoryExperiment

variable [Fintype X] [DecidableEq ι] (E : ∀ i, HistoryExperiment X (A i))

def joint (s : Finset ι) : HistoryExperiment X (HistoryChoices A s) where
  compatible w := univ.filter (fun x => ∀ i : s, x ∈ (E i.val).compatible (w i))
  weight w := ∏ i : s, (E i.val).weight (w i)
  nonneg _ := prod_nonneg fun i _ => (E i.val).nonneg _
  law x := by
    simp only [mem_filter,mem_univ,true_and]
    trans ∑ w : HistoryChoices A s, ∏ i : s, (E i.val).density (w i) x
    · exact sum_congr rfl fun w _ => historyIndicator_prod
        (fun i : s => x ∈ (E i.val).compatible (w i)) (fun i : s => (E i.val).weight (w i))
    rw [← Fintype.prod_sum (fun i : s => fun a : A i.val => (E i.val).density a x)]
    simp [density_sum]

theorem joint_mem {s : Finset ι} {w : HistoryChoices A s} {x : X} :
    x ∈ (joint E s).compatible w ↔ ∀ i : s, x ∈ (E i.val).compatible (w i) := by
  simp [joint]

theorem joint_density (s : Finset ι) (w : HistoryChoices A s) (x : X) :
    (joint E s).density w x = ∏ i : s, (E i.val).density (w i) x := by
  unfold density
  simp only [joint_mem]
  exact historyIndicator_prod (fun i : s => x ∈ (E i.val).compatible (w i))
    (fun i : s => (E i.val).weight (w i))

set_option maxHeartbeats 900000 in
theorem joint_refines {s t : Finset ι} (h : s ⊆ t) :
    HistoryRefines (joint E s) (joint E t) (historyRestrict h) := by
  refine ⟨fun v x hx => (joint_mem E).mpr (fun i => (joint_mem E).mp hx ⟨i.val,h i.property⟩),?_⟩
  intro w x
  let f (i : t) (a : A i.val) :=
    if hi : i.val ∈ s then
      if a = w ⟨i.val,hi⟩ then (E i.val).density a x else 0
    else (E i.val).density a x
  let g (i : ι) := if hi : i ∈ s then (E i).density (w ⟨i,hi⟩) x else 1
  have he (v : HistoryChoices A t) :
      (@ite ℝ (historyRestrict h v = w) (Classical.propDecidable _) ((joint E t).density v x) 0) =
        ∏ i : t, f i (v i) := by
    rw [joint_density]
    split
    · rename_i hv
      refine prod_congr rfl fun i _ => ?_
      unfold f
      split
      · rename_i hi
        have hh : v i = w ⟨i.val,hi⟩ := congrFun hv ⟨i.val,hi⟩
        rw [ite_eq_left hh]
      · rfl
    · rename_i hv
      obtain ⟨i,hi⟩ := not_forall.mp (mt funext hv)
      refine (prod_eq_zero (mem_univ (⟨i.val,h i.property⟩ : t)) ?_).symm
      simp only [f,dite_eq_left i.property]
      exact ite_eq_right hi
  have hs (i : t) : ∑ a, f i a = g i.val := by
    by_cases hi : i.val ∈ s
    · simp [f,g,hi]
    · simp [f,g,hi,density_sum]
  rw [sum_filter,joint_density E s w x]
  refine (sum_congr rfl fun v _ => he v).trans ?_
  rw [← Fintype.prod_sum f]
  simp_rw [hs]
  rw [prod_coe_sort,← prod_subset h (f := g) (fun i _ hi => dite_eq_right hi)]
  rw [← prod_coe_sort]
  exact prod_congr rfl fun i _ => dite_eq_left i.property

/-- This identity tests coverage of all rows in D by the same history. -/
theorem joint_all (s : Finset ι) (D : Finset X) :
    (∑ w ∈ univ.filter (fun w => D ⊆ (joint E s).compatible w), (joint E s).weight w) =
      ∏ i : s, ∑ a ∈ univ.filter (fun a => D ⊆ (E i.val).compatible a), (E i.val).weight a := by
  have hs (w : HistoryChoices A s) :
      D ⊆ (joint E s).compatible w ↔ ∀ i : s, D ⊆ (E i.val).compatible (w i) := by
    exact ⟨fun h i x hx => (joint_mem E).mp (h hx) i,
      fun h x hx => (joint_mem E).mpr fun i => h i hx⟩
  simp_rw [sum_filter,hs]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ => historyIndicator_prod
    (fun i : s => D ⊆ (E i.val).compatible (w i)) (fun i : s => (E i.val).weight (w i))

end HistoryExperiment
end Independent
section Cells

variable [Fintype X]

def historyCells (u : X → ℤ) := univ.image u

def historyCell (u : X → ℤ) (x : X) : historyCells u := ⟨u x,mem_image_of_mem u (mem_univ _)⟩

def historyRead (u : X → ℤ) : HistoryExperiment X (historyCells u) where
  compatible c := univ.filter (fun x => historyCell u x = c)
  weight _ := 1
  nonneg _ := zero_le_one
  law x := by simp

theorem historyRead_mem {u : X → ℤ} {x : X} {c : historyCells u} :
    x ∈ (historyRead u).compatible c ↔ historyCell u x = c := by simp [historyRead]

theorem historyRead_density (u : X → ℤ) (c : historyCells u) (x : X) :
    (historyRead u).density c x = if historyCell u x = c then 1 else 0 := by
  simp [HistoryExperiment.density,historyRead]

def historyCellMap {u v : X → ℤ} {f : ℤ → ℤ} (h : ∀ x, f (v x) = u x)
    (c : historyCells v) : historyCells u :=
  ⟨f c.val,by
    obtain ⟨x,hx,he⟩ := mem_image.mp c.property
    exact mem_image.mpr ⟨x,hx,(h x).symm.trans (congrArg f he)⟩⟩

theorem historyCellMap_apply {u v : X → ℤ} {f : ℤ → ℤ} (h : ∀ x, f (v x) = u x) (x : X) :
    historyCellMap h (historyCell v x) = historyCell u x := Subtype.ext (h x)

theorem historyRead_refines {u v : X → ℤ} {f : ℤ → ℤ} (h : ∀ x, f (v x) = u x) :
    HistoryRefines (historyRead u) (historyRead v) (historyCellMap h) where
  subset c x hx := historyRead_mem.mpr (by rw [← historyRead_mem.mp hx,historyCellMap_apply])
  push c x := by
    rw [sum_filter,sum_eq_single (historyCell v x)]
    · simp [historyRead_density,historyCellMap_apply]
    · intro b _ hb
      simp [historyRead_density,Ne.symm hb]
    · simp

theorem historyRead_all (u : X → ℤ) (D : Finset X) (hD : D.Nonempty)
    (hu : ∀ x ∈ D, ∀ y ∈ D, u x = u y) :
    (∑ c ∈ univ.filter (fun c => D ⊆ (historyRead u).compatible c), (historyRead u).weight c) = 1 := by
  obtain ⟨x,hx⟩ := hD
  have he (c : historyCells u) : D ⊆ (historyRead u).compatible c ↔ historyCell u x = c := by
    refine ⟨fun h => historyRead_mem.mp (h hx),fun hc y hy => historyRead_mem.mpr ?_⟩
    exact (Subtype.ext (hu y hy x hx)).trans hc
  simp_rw [sum_filter,he]
  simp [historyRead]

end Cells

theorem HistoryExperiment.pair_all (E : HistoryExperiment X Ω) (F : HistoryExperiment X Ψ)
    (D : Finset X) :
    (∑ w ∈ univ.filter (fun w => D ⊆ (E.pair F).compatible w), (E.pair F).weight w) =
      (∑ w ∈ univ.filter (fun w => D ⊆ E.compatible w), E.weight w) *
      (∑ v ∈ univ.filter (fun v => D ⊆ F.compatible v), F.weight v) := by
  simp_rw [sum_filter]
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp [pair,subset_inter_iff,ite_mul,mul_ite,ite_and]
  split <;> simp_all

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

theorem roundWeightOrder : WellFounded (fun i j : M.Index => M.weight i < M.weight j) :=
  (measure M.weight).wf

def roundCorrection (h : M.Point ℝ) (i : M.Index) (b : M.Index → ℤ) : ℝ :=
  (M.correction i).eval₂ (Int.castRingHom ℝ)
    (Sum.elim (fun j => (b j : ℝ)) (fun j => -h.coord j))

def roundStage (c : ℤ) (h : M.Point ℝ) (i : M.Index)
    (lower : ∀ j : M.Index, M.weight j < M.weight i → ℤ) : ℤ :=
  let b j := if e : M.weight j < M.weight i then lower j e else 0
  if i = M.yIndex then -c - ⌊h.coord M.xIndex + 1/2⌋
  else ⌊h.coord i - M.roundCorrection h i b + 1/2⌋

/-- Round the x coordinate with ties upward and force x+y = -c.
The higher entries are rounded in order of weight after subtraction
of the product correction in the relative group coordinate. -/
def centerRound (c : ℤ) (h : M.Point ℝ) : M.Point ℤ :=
  ⟨M.roundWeightOrder.fix (M.roundStage c h)⟩

theorem centerRound_step (c : ℤ) (h : M.Point ℝ) (i : M.Index) :
    let b j := if M.weight j < M.weight i then (M.centerRound c h).coord j else 0
    (M.centerRound c h).coord i =
      if i = M.yIndex then -c - ⌊h.coord M.xIndex + 1/2⌋
      else ⌊h.coord i - M.roundCorrection h i b + 1/2⌋ := by
  change M.roundWeightOrder.fix (M.roundStage c h) i = _
  rw [WellFounded.fix_eq]
  rfl

theorem centerRound_coord (c : ℤ) (h : M.Point ℝ) {i : M.Index} (hi : i ≠ M.yIndex) :
    (M.centerRound c h).coord i =
      ⌊h.coord i - M.roundCorrection h i (M.centerRound c h).coord + 1/2⌋ := by
  have he : M.roundCorrection h i
      (fun j => if M.weight j < M.weight i then (M.centerRound c h).coord j else 0) =
      M.roundCorrection h i (M.centerRound c h).coord := by
    apply M.correction_eval_congr_below
    rintro (j|j) hj
    · exact congrArg (fun z : ℤ => (z : ℝ)) (ite_eq_left hj)
    · rfl
  rw [M.centerRound_step c h i,ite_eq_right hi,he]

theorem measurable_centerRound [M.ProductLaws] {Y : Type*} [MeasurableSpace Y] (c : ℤ) (g : Y → M.Point ℝ)
    (hg : ∀ i, Measurable (fun y => (g y).coord i)) (i : M.Index) :
    Measurable (fun y => (M.centerRound c (g y)).coord i) := by
  induction i using M.roundWeightOrder.induction with
  | h i ih =>
    let b (y : Y) (j : M.Index) :=
      if M.weight j < M.weight i then (M.centerRound c (g y)).coord j else 0
    have hb (j : M.Index) : Measurable (fun y => b y j) := by
      by_cases hj : M.weight j < M.weight i
      · simpa only [b,ite_eq_left hj] using ih j hj
      · simp only [b,ite_eq_right hj]
        exact measurable_const
    have hc : Measurable (fun y => M.roundCorrection (g y) i (b y)) := by
      apply M.measurable_eval_correction
      rintro (j|j)
      · exact (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp (hb j)
      · exact (hg j).neg
    have he (y : Y) : (M.centerRound c (g y)).coord i =
        if i = M.yIndex then -c - ⌊(g y).coord M.xIndex + 1/2⌋
        else ⌊(g y).coord i - M.roundCorrection (g y) i (b y) + 1/2⌋ :=
      M.centerRound_step _ _ _
    simp_rw [he]
    by_cases hi : i = M.yIndex
    · simp only [ite_eq_left hi]
      exact measurable_const.sub (Int.measurable_floor.comp ((hg _).add measurable_const))
    · simp only [ite_eq_right hi]
      exact Int.measurable_floor.comp (((hg i).sub hc).add measurable_const)

theorem centerRound_slice (c : ℤ) (h : M.Point ℝ) :
    M.horizontalSum (M.centerRound c h) = -c := by
  have hx := M.centerRound_coord c h M.distinct
  rw [roundCorrection,M.correction_eq_zero_at_weight_one M.xIndex M.xWeight,
    MvPolynomial.eval₂_zero,sub_zero] at hx
  rw [horizontalSum,hx,M.centerRound_step c h M.yIndex,ite_eq_left rfl]
  ring

variable [M.ProductLaws]

theorem centerRound_error (c : ℤ) (h : M.Point ℝ) (hh : M.horizontalSum h = -(c : ℝ))
    (i : M.Index) :
    |(M.latticeReal (M.centerRound c h)*h⁻¹).coord i| ≤ 1/2 := by
  let p := M.centerRound c h
  have he (j : M.Index) (hj : j ≠ M.yIndex) :
      |(M.latticeReal p*h⁻¹).coord j| ≤ 1/2 := by
    let a := M.roundCorrection h j p.coord
    have hp : p.coord j = ⌊h.coord j - a + 1/2⌋ := M.centerRound_coord c h hj
    change |(p.coord j : ℝ) + -h.coord j + a| ≤ 1/2
    rw [hp,abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (h.coord j - a + 1/2)]
    · linarith [Int.floor_le (h.coord j - a + 1/2)]
  by_cases hi : i = M.yIndex
  · have hp : M.horizontalSum (M.latticeReal p) = -(c : ℝ) := by
      change (p.coord M.xIndex : ℝ) + (p.coord M.yIndex : ℝ) = _
      rw [← Int.cast_add,show p.coord M.xIndex + p.coord M.yIndex = -c from M.centerRound_slice c h,
        Int.cast_neg]
    have hs : M.horizontalSum (M.latticeReal p*h⁻¹) = 0 := by
      rw [M.horizontalSum_mul,M.horizontalSum_inv,hp,hh,add_neg_cancel]
    rw [horizontalSum,add_comm] at hs
    rw [hi,eq_neg_of_add_eq_zero_left hs,abs_neg]
    exact he _ M.distinct
  exact he i hi

theorem centerRound_dist (c : ℤ) (h : M.Point ℝ) (hh : M.horizontalSum h = -(c : ℝ)) :
    M.gaugeDist (M.latticeReal (M.centerRound c h)) h ≤ 1 := by
  apply (M.gauge_le_iff _ zero_le_one).mpr
  intro i
  rw [one_pow]
  exact (M.centerRound_error c h hh i).trans (by norm_num)

theorem historyPoint_slice (first : Bool) (c : ℝ) (r : M.HistoryRow) :
    M.horizontalSum (M.historyPoint first c r) = -c := by
  cases first
  · exact (M.sliceXY c r).property
  · exact (M.sliceYX c r).property

set_option maxHeartbeats 900000 in
theorem measurable_historyPoint_centerRow (first : Bool) (c : ℝ) (i : M.Index) :
    Measurable (fun z : M.CenterCoords => (M.historyPoint first c (M.centerRow z)).coord i) := by
  let _ := M.finiteIndex
  have hv : Measurable (fun u : M.verticalIndices → ℝ => (M.verticalRealCoordinates u).val.coord) := by
    apply Measurable.of_eval
    intro j
    change Measurable (fun u : M.verticalIndices → ℝ =>
      if h : j ≠ M.xIndex ∧ j ≠ M.yIndex then u ⟨j,h⟩ else 0)
    by_cases h : j ≠ M.xIndex ∧ j ≠ M.yIndex
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_const
  let v (z : M.CenterCoords) : ℝ × M.RowChartSpace :=
    (c, z.1, 0, (M.verticalRealCoordinates z.2).val.coord)
  have hm : Measurable v :=
    measurable_const.prodMk (measurable_fst.prodMk
      (measurable_const.prodMk (hv.comp measurable_snd)))
  have he (z : M.CenterCoords) : (M.historyPoint first c (M.centerRow z)).coord =
      M.rowChartToGroup first (v z).1 (v z).2 := by
    simp only [v,rowChartToGroup,sub_zero,historyPoint,centerRow]
  simp_rw [he]
  exact (measurable_pi_apply i).comp
    ((M.contDiff_rowChartToGroup first).continuous.measurable.comp hm)

/-- The selecting point depends on the real center and its slice, independently
of the candidate row whose ball contains it. -/
def centerSelector (first : Bool) (c : ℤ) (z : M.CenterCoords) : M.Point ℤ :=
  M.centerRound c (M.historyPoint first c (M.centerRow z))

theorem centerSelector_spec (first : Bool) (c : ℤ) (z : M.CenterCoords) :
    M.horizontalSum (M.centerSelector first c z) = -c ∧
    M.gaugeDist (M.latticeReal (M.centerSelector first c z))
      (M.historyPoint first c (M.centerRow z)) ≤ 1 :=
  ⟨M.centerRound_slice c _, M.centerRound_dist c _ (M.historyPoint_slice _ _ _)⟩

theorem centerSelector_event (first : Bool) (c : ℤ) (P : M.Point ℤ → Prop) :
    MeasurableSet {z | P (M.centerSelector first c z)} := by
  let _ := M.finiteIndex
  let _ : Countable (M.Point ℤ) :=
    (show Function.Injective (Point.coord : M.Point ℤ → M.Index → ℤ) from
      fun _ _ h => Point.ext h).countable
  have he : {z | P (M.centerSelector first c z)} = ⋃ p : {x // P x},
      ⋂ i, {z | (M.centerSelector first c z).coord i = p.val.coord i} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · exact fun hz => ⟨⟨_,hz⟩,fun _ => rfl⟩
    · rintro ⟨p,hp⟩
      rw [show M.centerSelector first c z = p.val from Point.ext (funext hp)]
      exact p.property
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iInter fun i =>
    (M.measurable_centerRound c _ (M.measurable_historyPoint_centerRow first c) i)
      (measurableSet_singleton (p.val.coord i))

theorem centerSelector_near (first : Bool) (c : ℤ) {m₀ : ℕ} {l : ℤ}
    (hl : -(m₀ : ℤ) ≤ l) {t : ℝ} (ht : 1 ≤ t) {r : M.HistoryRow} {z : M.CenterCoords}
    (hz : z ∈ M.centerBall first c ((2 : ℝ)^(-l)*t) r) :
    M.gaugeDist (M.latticeReal (M.centerSelector first c z)) (M.historyPoint first c r) ≤
      M.gaugeConstant*(1+2^m₀)*t := by
  have hpow : (2 : ℝ)^(-l) ≤ 2^m₀ := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hdist : M.gaugeDist (M.historyPoint first c (M.centerRow z)) (M.historyPoint first c r) ≤
      2^m₀*t := le_trans (le_of_lt hz) (mul_le_mul_of_nonneg_right hpow (zero_le_one.trans ht))
  refine (M.gaugeDist_triangle _ (M.historyPoint first c (M.centerRow z)) _).trans ?_
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((M.centerSelector_spec first c z).2.trans ht) hdist)
    (zero_le_one.trans M.one_le_gaugeConstant)

theorem finite_latticeReal_close (g : M.Point ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset (M.Point ℤ), ∀ p, M.gaugeDist (M.latticeReal p) g ≤ R → p ∈ S := by
  let _ := M.finiteIndex
  let B := M.gaugeConstant * (R + M.gauge g)
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hB : 0 ≤ B := mul_nonneg hG (add_nonneg hR (M.gauge_nonneg _))
  let _ : Finite (M.latticeBall B 1) := Finite.of_equiv _ (M.latticeBallEquiv hB 1).symm
  let _ : Fintype (M.latticeBall B 1) := Fintype.ofFinite _
  refine ⟨univ.image (fun p : M.latticeBall B 1 => p.val),fun p hp => ?_⟩
  have hb := (M.gauge_mul (M.latticeReal p*g⁻¹) g).trans
    (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) hG)
  rw [inv_mul_cancel_right] at hb
  have he : M.latticeGauge (p*1⁻¹) ≤ B := by
    rw [inv_one,mul_one]
    exact hb
  exact mem_image.mpr ⟨⟨p,he⟩,mem_univ _,rfl⟩

/-- The same finite-valued label works on
all center balls with radius 2^(-l)t for l ≥ -m₀. The radius and the row
test use the unrounded center. Only the incidence list uses the selector. -/
theorem center_list {X α : Type*} [Fintype X] (first : Bool) (c : ℤ)
    (rows : X → M.HistoryRow) (m₀ n : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (physical : M.Point ℤ → List α) :
    ∃ lists : Finset (List α), ∃ label : M.CenterCoords → lists,
      (∀ j, MeasurableSet {z | label z = j}) ∧
      ∀ l : ℤ, -(m₀ : ℤ) ≤ l → ∀ x z, z ∈ M.centerBall first c ((2 : ℝ)^(-l)*t) (rows x) →
        let p := M.centerSelector first c z
        M.horizontalSum p = -c ∧
        M.gaugeDist (M.latticeReal p) (M.historyPoint first c (M.centerRow z)) ≤ 1 ∧
        M.gaugeDist (M.latticeReal p) (M.historyPoint first c (rows x)) ≤
          M.gaugeConstant * (1+2^m₀)*t ∧
        p ∈ M.digitCell n (M.digitAddress n p) ∧
        (label z).val = physical (M.digitAddress n p) := by
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have ht' := zero_le_one.trans ht
  let R := M.gaugeConstant * (1+2^m₀)*t
  have hR : 0 ≤ R := by dsimp [R]; positivity
  choose S hS using fun x => M.finite_latticeReal_close (M.historyPoint first c (rows x)) hR
  let f (p : M.Point ℤ) := physical (M.digitAddress n p)
  let lists := insert [] ((univ.biUnion S).image f)
  let encode (p : M.Point ℤ) : lists :=
    if h : f p ∈ lists then ⟨f p,h⟩ else ⟨[],mem_insert_self _ _⟩
  refine ⟨lists,fun z => encode (M.centerSelector first c z),
    fun j => M.centerSelector_event first c (fun p => encode p = j),?_⟩
  intro l hl x z hz p
  have hd := M.centerSelector_near first c hl ht hz
  have hm : f p ∈ lists := mem_insert_of_mem (mem_image.mpr
    ⟨p,mem_biUnion.mpr ⟨x,mem_univ _,hS x p hd⟩,rfl⟩)
  obtain ⟨hs,h₁⟩ := M.centerSelector_spec first c z
  refine ⟨hs,h₁,hd,(M.digitAddress_eq_iff _ _ _).mp rfl,?_⟩
  change (encode p).val = f p
  simp only [encode,dite_eq_left hm]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- At spatial level k write n = m+m₀ and j = l+m₀. The observations
are indexed by i ≤ k and j ≤ n+k-i. -/
def historyIndices (k n : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ range (n+k+1)).filter fun p => p.1 + p.2 ≤ n+k

@[simp] theorem mem_historyIndices {k n : ℕ} {p : ℕ × ℕ} :
    p ∈ historyIndices k n ↔ p.1 ≤ k ∧ p.2 ≤ n+(k-p.1) := by
  simp only [historyIndices,mem_filter,mem_product,mem_range]
  omega

theorem historyIndices_lags (k n m₀ i j : ℕ) :
    (i,j) ∈ historyIndices k n ↔
      i ≤ k ∧ (j : ℤ)-m₀ ∈ Icc (-(m₀ : ℤ)) ((n : ℤ)-m₀+((k-i : ℕ) : ℤ)) := by
  rw [mem_historyIndices,mem_Icc]
  dsimp
  omega

theorem historyIndices_lag (k n : ℕ) : historyIndices k n ⊆ historyIndices k (n+1) := by
  intro p hp
  rw [mem_historyIndices] at hp ⊢
  omega

theorem historyIndices_space (k n : ℕ) : historyIndices k (n+1) ⊆ historyIndices (k+1) n := by
  intro p hp
  rw [mem_historyIndices] at hp ⊢
  omega

def historyLast (k n : ℕ) : historyIndices k n := ⟨(k,n),by simp⟩

variable {X : Type*}

/-- The real half-open horizontal grid includes every refinement even
when the resulting width is below the lattice spacing. -/
def historyHorizontal (x : X → ℝ) (origin t : ℝ) (m₀ n : ℕ) (u : X) : ℤ :=
  ⌊(x u-origin)/t * (2 : ℝ)^(n-m₀)⌋

theorem historyHorizontal_mem (x : X → ℝ) (origin : ℝ) {t : ℝ} (ht : 0 < t)
    (m₀ n : ℕ) (u : X) (j : ℤ) :
    let s := t / (2 : ℝ)^(n-m₀)
    historyHorizontal x origin t m₀ n u = j ↔
      x u ∈ Set.Ico (origin + j*s) (origin + (j+1)*s) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have he : (x u-origin)/t * (2 : ℝ)^(n-m₀) = (x u-origin)/s := by
    unfold s
    field_simp
  rw [historyHorizontal,he,Int.floor_eq_iff,Set.mem_Ico,le_div_iff₀ hs,div_lt_iff₀ hs]
  constructor <;> intro h <;> constructor <;> linarith

def historyLagDiv (m₀ n : ℕ) := if n < m₀ then 1 else 2

theorem historyHorizontal_lag (x : X → ℝ) (origin t : ℝ) (m₀ n : ℕ) (u : X) :
    historyHorizontal x origin t m₀ (n+1) u / (historyLagDiv m₀ n : ℤ) =
      historyHorizontal x origin t m₀ n u := by
  unfold historyLagDiv historyHorizontal
  by_cases h : n < m₀
  · simp [h,show n+1-m₀ = 0 by omega,show n-m₀ = 0 by omega]
  · rw [ite_eq_right h,show n+1-m₀ = n-m₀+1 by omega,pow_succ,← mul_assoc]
    exact Int.mul_natCast_floor_div_cancel (n := 2) (by decide) _

def historySpaceDiv (L m₀ n : ℕ) := if n < m₀ then L else L/2

theorem historyHorizontal_space (x : X → ℝ) (origin t : ℝ) (m₀ n : ℕ)
    {L : ℕ} (hL : 2 ≤ L) (he : 2 ∣ L) (u : X) :
    historyHorizontal x origin (t/L) m₀ n u / (historySpaceDiv L m₀ n : ℤ) =
      historyHorizontal x origin t m₀ (n+1) u := by
  have hd : historySpaceDiv L m₀ n ≠ 0 := by unfold historySpaceDiv; split <;> omega
  have hs : (x u-origin)/(t/L) * (2 : ℝ)^(n-m₀) =
      (x u-origin)/t * (2 : ℝ)^(n+1-m₀) * (historySpaceDiv L m₀ n : ℝ) := by
    rw [div_div_eq_mul_div]
    unfold historySpaceDiv
    split
    · rw [show n+1-m₀ = 0 by omega,show n-m₀ = 0 by omega]
      ring
    · rw [show n+1-m₀ = n-m₀+1 by omega,pow_succ]
      have h : (2 : ℝ)*(↑(L/2 : ℕ) : ℝ) = L := by exact_mod_cast Nat.mul_div_cancel' he
      conv_lhs => rw [← h]
      ring
  rw [historyHorizontal,hs,Int.mul_natCast_floor_div_cancel hd]
  rfl

section Nested

variable [Fintype X] {A : ℕ × ℕ → Type*} [∀ i, Fintype (A i)]

abbrev HistoryRecord (A : ℕ × ℕ → Type*) (x : X → ℝ) (origin t : ℝ) (m₀ k n : ℕ) :=
  ↥(historyCells (historyHorizontal x origin t m₀ n)) × HistoryChoices A (historyIndices k n)

def historyExperiment (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) : HistoryExperiment X (HistoryRecord A x origin t m₀ k n) :=
  (historyRead (historyHorizontal x origin t m₀ n)).pair
    (HistoryExperiment.joint E (historyIndices k n))

theorem historyExperiment_mem (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) (u : X) (w : HistoryRecord A x origin t m₀ k n) :
    u ∈ (historyExperiment E x origin t m₀ k n).compatible w ↔
      historyHorizontal x origin t m₀ n u = w.1.val ∧
      ∀ i, u ∈ (E i.val).compatible (w.2 i) := by
  change u ∈ (historyRead (historyHorizontal x origin t m₀ n)).compatible w.1 ∩
    (HistoryExperiment.joint E (historyIndices k n)).compatible w.2 ↔ _
  rw [mem_inter,historyRead_mem,HistoryExperiment.joint_mem,Subtype.ext_iff]
  rfl

theorem historyExperiment_weight (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) (w : HistoryRecord A x origin t m₀ k n) :
    (historyExperiment E x origin t m₀ k n).weight w =
      ∏ i : historyIndices k n, (E i.val).weight (w.2 i) := by
  exact one_mul (∏ i : historyIndices k n, (E i.val).weight (w.2 i))

theorem historyExperiment_all (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) (D : Finset X) (hD : D.Nonempty)
    (hh : ∀ u ∈ D, ∀ v ∈ D, historyHorizontal x origin t m₀ n u =
      historyHorizontal x origin t m₀ n v) :
    let H := historyExperiment E x origin t m₀ k n
    (∑ w ∈ univ.filter (fun w => D ⊆ H.compatible w), H.weight w) =
      ∏ i : historyIndices k n, ∑ a ∈ univ.filter (fun a => D ⊆ (E i.val).compatible a),
        (E i.val).weight a := by
  intro H
  unfold H
  rw [historyExperiment,HistoryExperiment.pair_all,historyRead_all _ D hD hh,
    one_mul,HistoryExperiment.joint_all]

def historyLagParent (x : X → ℝ) (origin t : ℝ) (m₀ k n : ℕ) :
    HistoryRecord A x origin t m₀ k (n+1) → HistoryRecord A x origin t m₀ k n :=
  Prod.map (historyCellMap (f := fun j => j / (historyLagDiv m₀ n : ℤ))
    (historyHorizontal_lag x origin t m₀ n)) (historyRestrict (historyIndices_lag k n))

def historySpaceParent (x : X → ℝ) (origin t : ℝ) (m₀ k n : ℕ)
    {L : ℕ} (hL : 2 ≤ L) (he : 2 ∣ L) :
    HistoryRecord A x origin (t/L) m₀ (k+1) n → HistoryRecord A x origin t m₀ k (n+1) :=
  Prod.map (historyCellMap (f := fun j => j / (historySpaceDiv L m₀ n : ℤ))
    (historyHorizontal_space x origin t m₀ n hL he)) (historyRestrict (historyIndices_space k n))

/-- The terminal step in lag requires no subsequent spatial level. -/
theorem history_lag_refines (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) :
    HistoryRefines (historyExperiment E x origin t m₀ k n)
      (historyExperiment E x origin t m₀ k (n+1)) (historyLagParent x origin t m₀ k n) :=
  (historyRead_refines (f := fun j => j / (historyLagDiv m₀ n : ℤ))
    (historyHorizontal_lag x origin t m₀ n)).pair
      (HistoryExperiment.joint_refines E (historyIndices_lag k n))

/-- At a fixed column, keep one family
of center laws E for all levels. Both forgetful maps preserve the law
at every individual parent and preserve every old center component. -/
theorem history_refines (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) {L : ℕ} (hL : 2 ≤ L) (he : 2 ∣ L) :
    let H := historyExperiment E x origin t m₀ k n
    let H' := historyExperiment E x origin t m₀ k (n+1)
    let K := historyExperiment E x origin (t/L) m₀ (k+1) n
    let p := historyLagParent (A := A) x origin t m₀ k n
    let q := historySpaceParent (A := A) x origin t m₀ k n hL he
    HistoryRefines H H' p ∧ HistoryRefines H' K q ∧ HistoryRefines H K (p ∘ q) := by
  intro H H' K p q
  have hp : HistoryRefines H H' p := history_lag_refines E x origin t m₀ k n
  have hq : HistoryRefines H' K q :=
    (historyRead_refines (f := fun j => j / (historySpaceDiv L m₀ n : ℤ))
      (historyHorizontal_space x origin t m₀ n hL he)).pair
        (HistoryExperiment.joint_refines E (historyIndices_space k n))
  exact ⟨hp,hq,hp.trans hq⟩

end Nested

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Fix a column and its ancestor endpoints. The level-i label is shared
over all observation radii and subsequent histories. -/
structure HistoryScheme (X α : Type*) where
  rows : X → M.HistoryRow
  first : Bool
  m₀ : ℕ
  origin : ℝ
  endpoint : ℕ → ℤ
  time : ℕ → ℝ
  ht : ∀ i, 1 ≤ time i
  level : ℕ → ℕ
  physical : ℕ → M.Point ℤ → List α
  lists : ℕ → Finset (List α)
  label : ∀ i, M.CenterCoords → lists i
  measurable : ∀ i j, MeasurableSet {z | label i z = j}
  lookup : ∀ i (l : ℤ), -(m₀ : ℤ) ≤ l → ∀ x z,
    z ∈ M.centerBall first (endpoint i) ((2 : ℝ)^(-l)*time i) (rows x) →
    (label i z).val = physical i (M.digitAddress (level i) (M.centerSelector first (endpoint i) z))

variable {α : Type*} [Fintype X]

def buildHistoryScheme (rows : X → M.HistoryRow) (first : Bool) (m₀ : ℕ) (origin : ℝ)
    (endpoint : ℕ → ℤ) (time : ℕ → ℝ) (ht : ∀ i, 1 ≤ time i) (level : ℕ → ℕ)
    (physical : ℕ → M.Point ℤ → List α) : M.HistoryScheme X α :=
  let h i := M.center_list first (endpoint i) rows m₀ (level i) (ht i) (physical i)
  { rows, first, m₀, origin, endpoint, time, ht, level, physical
    lists := fun i => (h i).choose
    label := fun i => (h i).choose_spec.choose
    measurable := fun i => (h i).choose_spec.choose_spec.1
    lookup := fun i l hl x z hz => ((h i).choose_spec.choose_spec.2 l hl x z hz).2.2.2.2 }

namespace HistoryScheme

variable {M} (S : M.HistoryScheme X α)

abbrev Atom (p : ℕ × ℕ) := Finset X × ↥(S.lists p.1)

def radius (p : ℕ × ℕ) := (2 : ℝ)^(-((p.2 : ℤ)-S.m₀))*S.time p.1

omit [Fintype X] in
theorem radius_pos (p : ℕ × ℕ) : 0 < S.radius p :=
  mul_pos (by positivity) (zero_lt_one.trans_le (S.ht _))

def center (p : ℕ × ℕ) : HistoryExperiment X (S.Atom p) where
  compatible w := w.1
  weight := M.centerAtomWeight S.first (S.endpoint p.1) (S.radius p) S.rows (S.label p.1)
  nonneg := (M.center_atom S.first (S.endpoint p.1) (S.radius_pos p) S.rows
    (S.label p.1) (S.measurable p.1)).1
  law x := by
    rw [← sum_filter]
    exact (M.center_atom S.first (S.endpoint p.1) (S.radius_pos p) S.rows
      (S.label p.1) (S.measurable p.1)).2.2 x

def horizontal (u : X) := (S.rows u).1

abbrev Record (k n : ℕ) := HistoryRecord S.Atom S.horizontal S.origin (S.time k) S.m₀ k n

def experiment (k n : ℕ) : HistoryExperiment X (S.Record k n) :=
  historyExperiment S.center S.horizontal S.origin (S.time k) S.m₀ k n

/-- The label is read only from the last center. -/
def assignedList {k n : ℕ} (w : S.Record k n) : List α :=
  (w.2 (historyLast k n)).2.val

theorem refines (k n : ℕ) {L : ℕ} (hL : 2 ≤ L) (he : 2 ∣ L)
    (ht : S.time (k+1) = S.time k/L) :
    ∃ (p : S.Record k (n+1) → S.Record k n)
      (q : S.Record (k+1) n → S.Record k (n+1)),
    HistoryRefines (S.experiment k n) (S.experiment k (n+1)) p ∧
    HistoryRefines (S.experiment k (n+1)) (S.experiment (k+1) n) q ∧
    HistoryRefines (S.experiment k n) (S.experiment (k+1) n) (p ∘ q) ∧
    (∀ w, (p w).2 = historyRestrict (historyIndices_lag k n) w.2) ∧
    (∀ w, (q w).2 = historyRestrict (historyIndices_space k n) w.2) := by
  unfold experiment Record
  rw [ht]
  obtain ⟨hp,hq,hpq⟩ := history_refines S.center S.horizontal S.origin (S.time k) S.m₀ k n hL he
  exact ⟨_,_,hp,hq,hpq,fun _ => rfl,fun _ => rfl⟩

/-- Positive histories have genuine real centers. For each component one
center works for every compatible row simultaneously. -/
theorem center_witness {k n : ℕ} (w : S.Record k n) (hw : 0 < (S.experiment k n).weight w)
    (i : historyIndices k n) :
    ∃ z, centerRecord (fun x => M.centerBall S.first (S.endpoint i.val.1) (S.radius i.val)
      (S.rows x)) (S.label i.val.1) z = w.2 i ∧
    ∀ x ∈ (S.experiment k n).compatible w,
      z ∈ M.centerBall S.first (S.endpoint i.val.1) (S.radius i.val) (S.rows x) := by
  have hi : 0 < (S.center i.val).weight (w.2 i) := by
    refine lt_of_le_of_ne ((S.center i.val).nonneg _) (fun he => ?_)
    rw [experiment,historyExperiment_weight,prod_eq_zero (mem_univ i) he.symm] at hw
    exact lt_irrefl _ hw
  obtain ⟨_,z,hz⟩ := (M.center_atom S.first (S.endpoint i.val.1) (S.radius_pos i.val)
    S.rows (S.label i.val.1) (S.measurable i.val.1)).2.1 (w.2 i) hi
  refine ⟨z,hz,fun x hx => ?_⟩
  have hx' : x ∈ (w.2 i).1 :=
    ((historyExperiment_mem S.center S.horizontal S.origin (S.time k) S.m₀ k n x w).mp hx).2 i
  rw [← hz,centerRecord_mem] at hx'
  exact hx'

theorem last_center {k n : ℕ} (w : S.Record k n) (hw : 0 < (S.experiment k n).weight w) :
    ∃ z, ∀ x ∈ (S.experiment k n).compatible w,
      z ∈ M.centerBall S.first (S.endpoint k) (S.radius (k,n)) (S.rows x) ∧
      S.assignedList w =
        S.physical k (M.digitAddress (S.level k) (M.centerSelector S.first (S.endpoint k) z)) ∧
      M.gaugeDist (M.latticeReal (M.centerSelector S.first (S.endpoint k) z))
        (M.historyPoint S.first (S.endpoint k) (S.rows x)) ≤
          M.gaugeConstant * (1+2^S.m₀) * S.time k := by
  obtain ⟨z,hz,h⟩ := S.center_witness w hw (historyLast k n)
  have hl : -(S.m₀ : ℤ) ≤ (n : ℤ)-S.m₀ := by omega
  refine ⟨z,fun x hx => ⟨h x hx,?_,M.centerSelector_near _ _ hl (S.ht k) (h x hx)⟩⟩
  have he : S.label k z = (w.2 (historyLast k n)).2 := congrArg Prod.snd hz
  exact (congrArg Subtype.val he.symm).trans (S.lookup k _ hl x z (h x hx))

theorem compatible_diameter {k n : ℕ} (w : S.Record k n)
    (hw : 0 < (S.experiment k n).weight w) {x y : X}
    (hx : x ∈ (S.experiment k n).compatible w) (hy : y ∈ (S.experiment k n).compatible w) :
    M.gaugeDist (M.historyPoint S.first (S.endpoint k) (S.rows x))
      (M.historyPoint S.first (S.endpoint k) (S.rows y)) ≤
      2*M.gaugeConstant*S.radius (k,n) := by
  obtain ⟨z,hz⟩ := S.last_center w hw
  let h := M.historyPoint S.first (S.endpoint k) (M.centerRow z)
  refine (M.gaugeDist_triangle _ h _).trans ?_
  rw [M.gaugeDist_symm _ h]
  have ha : M.gaugeDist h (M.historyPoint S.first (S.endpoint k) (S.rows x)) < S.radius (k,n) :=
    (hz x hx).1
  have hb : M.gaugeDist h (M.historyPoint S.first (S.endpoint k) (S.rows y)) < S.radius (k,n) :=
    (hz y hy).1
  exact (mul_le_mul_of_nonneg_left (add_le_add ha.le hb.le)
    (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq (by ring)

/-- If D is horizontally contained in one cell, the weight of histories
covering D is the product of the simultaneous intersection probabilities. -/
theorem coverage (k n : ℕ) (D : Finset X) (hD : D.Nonempty)
    (hh : ∀ u ∈ D, ∀ v ∈ D, historyHorizontal S.horizontal S.origin (S.time k) S.m₀ n u =
      historyHorizontal S.horizontal S.origin (S.time k) S.m₀ n v) :
    (∑ w ∈ univ.filter (fun w => D ⊆ (S.experiment k n).compatible w),
        (S.experiment k n).weight w) =
      ∏ i : historyIndices k n, M.centerMeasure.real (⋂ x ∈ D,
        M.centerBall S.first (S.endpoint i.val.1) (S.radius i.val) (S.rows x)) /
        M.centerVolume (S.radius i.val) := by
  unfold experiment
  rw [historyExperiment_all S.center S.horizontal S.origin (S.time k) S.m₀ k n D hD hh]
  refine prod_congr rfl fun i _ => ?_
  let B (x : X) := M.centerBall S.first (S.endpoint i.val.1) (S.radius i.val) (S.rows x)
  exact centerWeight_all M.centerMeasure B (S.label i.val.1) (M.centerVolume (S.radius i.val))
    (fun x => M.measurableSet_centerBall _ _ (S.radius_pos _) (S.rows x))
    (fun x => by unfold B; rw [M.centerBall_volume _ _ (S.radius_pos _)]; exact ENNReal.ofReal_ne_top)
    (S.measurable i.val.1) hD

end HistoryScheme
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Ω Ψ Φ V : Type*} [Fintype X] [Fintype Ω] [Fintype Ψ] [Fintype Φ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The weight at a history belongs to its row measure, including the
coefficient penalty on every row. -/
def historyEnergy (E : HistoryExperiment X Ω) (w : Ω)
    (F : V →L[ℂ] EuclideanSpace ℂ X) (η : ℝ) (a : EuclideanSpace ℂ X) : ℝ :=
  fitEnergy (E.density w) F η a

theorem historyEnergy_weight (E : HistoryExperiment X Ω) (w : Ω)
    (F : V →L[ℂ] EuclideanSpace ℂ X) {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ X) :
    historyEnergy E w F η a =
      E.weight w * fitEnergy (fun x => if x ∈ E.compatible w then 1 else 0) F η a := by
  let α (x : X) : ℝ := if x ∈ E.compatible w then 1 else 0
  have hα (x) : 0 ≤ α x := by unfold α; split <;> norm_num
  have he : E.density w = fun x => E.weight w * α x := by
    funext x
    simp [HistoryExperiment.density,α,mul_ite]
  rw [historyEnergy,he,fitEnergy_scale α hα F hη (E.nonneg w)]

theorem historyEnergy_zero_density (E : HistoryExperiment X Ω) (w : Ω)
    (hw : ∀ x, E.density w x = 0) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η : ℝ) (a : EuclideanSpace ℂ X) : historyEnergy E w F η a = 0 := by
  have h := fitEnergy_bounds (E.density w) (E.density_nonneg w) F η a
  exact le_antisymm (h.2.trans (by simp [hw])) h.1

theorem historyEnergy_empty (E : HistoryExperiment X Ω) (w : Ω)
    (hw : E.compatible w = ∅) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η : ℝ) (a : EuclideanSpace ℂ X) : historyEnergy E w F η a = 0 :=
  historyEnergy_zero_density E w (by simp [HistoryExperiment.density,hw]) F η a

def historyGain (E : HistoryExperiment X Ω) (B : HistoryExperiment X Ψ)
    (p : Ψ → Ω) (w : Ω) (F : V →L[ℂ] EuclideanSpace ℂ X)
    (η : ℝ) (a : EuclideanSpace ℂ X) : ℝ :=
  (∑ v ∈ univ.filter (fun v => p v = w), historyEnergy B v F η a) - historyEnergy E w F η a

variable {E : HistoryExperiment X Ω} {B : HistoryExperiment X Ψ}
  {C : HistoryExperiment X Φ} {p : Ψ → Ω} {q : Φ → Ψ}

/-- Fix a parent first, then freeze
its design, penalty and data across every child of that parent. -/
theorem history_gain_nonneg (hp : HistoryRefines E B p) (w : Ω)
    (F : V →L[ℂ] EuclideanSpace ℂ X) {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ X) :
    0 ≤ historyGain E B p w F η a := by
  let payoff (v : V) (x : X) := 2*(star (a x)*F v x).re-‖F v x‖^2-η*‖v‖^2
  obtain ⟨⟨v,hv⟩,_⟩ := fit_operator (E.density w) (E.density_nonneg w) F hη a
  rw [historyGain,sub_nonneg]
  calc
    _ = ∑ x, E.density w x * payoff v x := hv.symm
    _ = ∑ u ∈ univ.filter (fun u => p u = w), ∑ x, B.density u x * payoff v x := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_mul,hp.push]
    _ ≤ _ := sum_le_sum fun u _ =>
      (fit_operator (B.density u) (B.density_nonneg u) F hη a).2 v

theorem history_gain_empty (hp : HistoryRefines E B p) (w : Ω) (hw : E.compatible w = ∅)
    (F : V →L[ℂ] EuclideanSpace ℂ X) (η : ℝ) (a : EuclideanSpace ℂ X) :
    historyGain E B p w F η a = 0 := by
  rw [historyGain,historyEnergy_empty E w hw,sub_zero]
  refine sum_eq_zero fun v hv => historyEnergy_empty B v ?_ F η a
  have hs := hp.subset v
  rw [(mem_filter.mp hv).2,hw] at hs
  exact subset_empty.mp hs

/-- A zero-weight parent and all its children can be ignored even if
their formal compatible sets are nonempty. -/
theorem history_gain_weight_zero (hp : HistoryRefines E B p) (w : Ω) (hw : E.weight w = 0)
    (F : V →L[ℂ] EuclideanSpace ℂ X) (η : ℝ) (a : EuclideanSpace ℂ X) :
    historyGain E B p w F η a = 0 := by
  have hz (x) : E.density w x = 0 := by simp [HistoryExperiment.density,hw]
  rw [historyGain,historyEnergy_zero_density E w hz,sub_zero]
  refine sum_eq_zero fun v hv => historyEnergy_zero_density B v (fun x => ?_) F η a
  have he : B.density v x ≤ ∑ u ∈ univ.filter (fun u => p u = w), B.density u x :=
    single_le_sum (fun u _ => B.density_nonneg u x) hv
  rw [hp.push,hz] at he
  exact le_antisymm he (B.density_nonneg _ _)

theorem historyGain_comp (E : HistoryExperiment X Ω) (B : HistoryExperiment X Ψ)
    (C : HistoryExperiment X Φ) (p : Ψ → Ω) (q : Φ → Ψ)
    (w : Ω) (F : V →L[ℂ] EuclideanSpace ℂ X) (η : ℝ) (a : EuclideanSpace ℂ X) :
    historyGain E C (p ∘ q) w F η a = historyGain E B p w F η a +
      ∑ v ∈ univ.filter (fun v => p v = w), historyGain B C q v F η a := by
  simp only [historyGain,sum_sub_distrib,historyFiberSum_comp]
  ring

/-- The additional gain is nonnegative parent by parent, with the initial
design, penalty and data used again at the intermediate histories. -/
theorem history_gain_mono (hp : HistoryRefines E B p) (hq : HistoryRefines B C q) (w : Ω)
    (F : V →L[ℂ] EuclideanSpace ℂ X) {η : ℝ} (hη : 0 ≤ η) (a : EuclideanSpace ℂ X) :
    0 ≤ historyGain E B p w F η a ∧
    historyGain E B p w F η a ≤ historyGain E C (p ∘ q) w F η a := by
  refine ⟨history_gain_nonneg hp w F hη a,?_⟩
  rw [historyGain_comp E B C p q]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => history_gain_nonneg hq v F hη a)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 1100000 in
theorem centerProduct_displacement :
    letI := M.finiteIndex
    ∃ K ≥ (1 : ℝ), ∀ a b : M.Point ℝ, ‖a.coord‖ ≤ 1 → ‖b.coord‖ ≤ 1 →
      ‖(a*b).coord-a.coord‖ ≤ K*‖b.coord‖ := by
  let _ := M.finiteIndex
  let U := (M.Index → ℝ) × (M.Index → ℝ)
  let f (p : U) := ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mpr M.contDiff_productCoord
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : U) 1) (isCompact_closedBall (0 : U) 1)
  refine ⟨max 1 (K : ℝ),le_max_left _ _,fun a b ha hb => ?_⟩
  have hm (v : M.Index → ℝ) (hv : ‖v‖ ≤ 1) : (a.coord,v) ∈ Metric.closedBall (0 : U) 1 := by
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le ha hv
  have he := hK.dist_le_mul _ (hm b.coord hb) _ (hm 0 (by simp))
  have h0 : f (a.coord,0) = a.coord := by
    change (a*1).coord = _
    rw [mul_one]
  rw [h0,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _),dist_eq_norm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [M.ProductLaws] in
theorem centerCoord_bound {a : M.Point ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : M.gauge a ≤ r) :
    letI := M.finiteIndex
    ‖a.coord‖ ≤ r := by
  let _ := M.finiteIndex
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  exact ((M.gauge_le_iff _ hr).mp ha i).trans
    (by simpa only [pow_one] using pow_le_pow_of_le_one hr hr' (M.positive i))

/-- In units of the observation radius, translating by a point of gauge ε
maps the box of radius A ≤ 1 into the box of radius B ≥ 1 if B-A ≥ K ε. -/
def CenterBoxBound (K : ℝ) : Prop :=
  ∀ {ρ ε A B : ℝ}, 0 < ρ → 0 ≤ ε → ε ≤ 1 → 0 ≤ A → A ≤ 1 → 1 ≤ B →
    A + K*ε ≤ B → ∀ x y z : M.Point ℝ,
    M.gaugeDist x y < A*ρ → M.gaugeDist y z ≤ ε*ρ → M.gaugeDist x z < B*ρ

set_option maxHeartbeats 1200000 in
theorem centerBox_bound : ∃ K ≥ (1 : ℝ), M.CenterBoxBound K := by
  let _ := M.finiteIndex
  obtain ⟨K,hK,h⟩ := M.centerProduct_displacement
  refine ⟨K,hK,?_⟩
  intro ρ ε A B hρ hε hε₁ hA hA₁ hB hAB x y z hxy hyz
  let D := M.dilationHom ρ⁻¹
  let a := D (x*y⁻¹)
  let b := D (y*z⁻¹)
  have hD (u v : M.Point ℝ) : M.gauge (D (u*v⁻¹)) = M.gaugeDist u v / ρ := by
    rw [div_eq_inv_mul]
    exact M.gauge_dilate (inv_pos.mpr hρ) _
  have ha : M.gauge a < A := by unfold a; rw [hD,div_lt_iff₀ hρ]; exact hxy
  have hb : M.gauge b ≤ ε := by unfold b; rw [hD,div_le_iff₀ hρ]; exact hyz
  have ha' := M.centerCoord_bound hA hA₁ ha.le
  have hb' := M.centerCoord_bound hε hε₁ hb
  have hd : ‖(a*b).coord-a.coord‖ ≤ K*ε := (h a b (ha'.trans hA₁) (hb'.trans hε₁)).trans
    (mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hK))
  have he : a*b = D (x*z⁻¹) := by
    unfold a b
    rw [← map_mul,← mul_assoc,inv_mul_cancel_right]
  rw [← div_lt_iff₀ hρ,← hD,← he,M.gauge_lt_iff _ (zero_le_one.trans hB)]
  intro i
  have hi : |a.coord i| < A := ((M.gauge_lt_iff _ hA).mp ha i).trans_le
    (by simpa only [pow_one] using pow_le_pow_of_le_one hA hA₁ (M.positive i))
  have hi' : |(a*b).coord i - a.coord i| ≤ K*ε :=
    (norm_le_pi_norm ((a*b).coord-a.coord) i).trans hd
  have hb' : B ≤ B^M.weight i := by simpa only [pow_one] using pow_le_pow_right₀ hB (M.positive i)
  have hs := abs_add_le ((a*b).coord i - a.coord i) (a.coord i)
  rw [sub_add_cancel] at hs
  linarith

variable {X : Type*} {first : Bool} {c ρ ε K : ℝ} {rows : X → M.HistoryRow} {E : Set X}

def CenterDiameter (first : Bool) (c ρ ε : ℝ) (rows : X → M.HistoryRow) (E : Set X) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E,
    M.gaugeDist (M.historyPoint first c (rows x)) (M.historyPoint first c (rows y)) ≤ ε*ρ

theorem centerBall_sandwich (hK : 1 ≤ K) (h : M.CenterBoxBound K)
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hsmall : K*ε ≤ 1/2)
    (hD : M.CenterDiameter first c ρ ε rows E) {x : X} (hx : x ∈ E) :
    M.centerBall first c ((1-K*ε)*ρ) (rows x) ⊆
      ⋂ y ∈ E, M.centerBall first c ρ (rows y) ∧
    (⋃ y ∈ E, M.centerBall first c ρ (rows y)) ⊆
      M.centerBall first c ((1+K*ε)*ρ) (rows x) := by
  have hε₁ := (le_mul_of_one_le_left hε hK).trans (hsmall.trans (by norm_num : (1/2 : ℝ) ≤ 1))
  have hη := mul_nonneg (zero_le_one.trans hK) hε
  constructor
  · intro z hz
    refine Set.mem_iInter.mpr fun y => Set.mem_iInter.mpr fun hy => ?_
    have H := h (A := 1-K*ε) (B := 1) hρ hε hε₁ (by linarith) (by linarith) le_rfl
      (by linarith) (M.historyPoint first c (M.centerRow z)) _ _ hz (hD x hx y hy)
    rw [one_mul] at H
    exact H
  · intro z hz
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hy,hz⟩ := Set.mem_iUnion.mp hy
    refine h (A := 1) (B := 1+K*ε) hρ hε hε₁ zero_le_one le_rfl (by linarith) le_rfl
      (M.historyPoint first c (M.centerRow z)) _ _ ?_ (hD y hy x hx)
    rw [one_mul]
    exact hz

omit [M.ProductLaws] in
theorem centerVolume_ratio {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    M.centerVolume (u*ρ) / M.centerVolume ρ = u^M.rowDimension := by
  unfold centerVolume
  rw [mul_div_mul_left _ _ (by positivity),mul_pow,mul_div_cancel_right₀ _ (by positivity)]

def centerBoundaryConstant := max (M.rowDimension : ℝ) ((2 : ℝ)^M.rowDimension-1)

theorem center_overlap_real (hK : 1 ≤ K) (h : M.CenterBoxBound K)
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hsmall : K*ε ≤ 1/2)
    (hD : M.CenterDiameter first c ρ ε rows E) (hE : E.Nonempty) :
    1-M.centerBoundaryConstant*(K*ε) ≤
        M.centerMeasure.real (⋂ x ∈ E, M.centerBall first c ρ (rows x))/M.centerVolume ρ ∧
    M.centerMeasure.real (⋃ x ∈ E, M.centerBall first c ρ (rows x))/M.centerVolume ρ ≤
        1+M.centerBoundaryConstant*(K*ε) := by
  obtain ⟨x,hx⟩ := hE
  obtain ⟨hsmallBox,hbigBox⟩ := M.centerBall_sandwich hK h hρ hε hsmall hD hx
  have hη := mul_nonneg (zero_le_one.trans hK) hε
  have hη₁ : K*ε ≤ 1 := by linarith
  have hMinus : 0 < (1-K*ε)*ρ := mul_pos (by linarith) hρ
  have hPlus : 0 < (1+K*ε)*ρ := mul_pos (by linarith) hρ
  have hfin {r : ℝ} (hr : 0 < r) :
      M.centerMeasure (M.centerBall first c r (rows x)) ≠ ⊤ := by
    rw [M.centerBall_volume first c hr]
    exact ENNReal.ofReal_ne_top
  have hfin' : M.centerMeasure (⋂ y ∈ E, M.centerBall first c ρ (rows y)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (lt_top_iff_ne_top.mpr (hfin hρ)))
    exact fun _ hz => Set.mem_iInter.mp (Set.mem_iInter.mp hz x) hx
  have h₁ := div_le_div_of_nonneg_right (measureReal_mono hsmallBox hfin') (M.centerVolume_pos hρ).le
  have h₂ := div_le_div_of_nonneg_right (measureReal_mono hbigBox (hfin hPlus)) (M.centerVolume_pos hρ).le
  rw [M.centerBall_real first c hMinus,M.centerVolume_ratio hρ] at h₁
  rw [M.centerBall_real first c hPlus,M.centerVolume_ratio hρ] at h₂
  have hlo : 1-(1-K*ε)^M.rowDimension ≤ M.centerBoundaryConstant*(K*ε) :=
    (residue_product_lower hη hη₁ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη)
  have hhi : (1+K*ε)^M.rowDimension-1 ≤ M.centerBoundaryConstant*(K*ε) :=
    (residue_product_upper hη hη₁ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)
  exact ⟨le_trans (by linarith only [hlo]) h₁,h₂.trans (by linarith only [hhi])⟩

variable {L : Type*} [Fintype X] [Fintype L]

theorem center_overlap_atoms (hK : 1 ≤ K) (h : M.CenterBoxBound K)
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hsmall : K*ε ≤ 1/2)
    {E : Finset X} (hD : M.CenterDiameter first c ρ ε rows ↑E) (hE : E.Nonempty)
    (label : M.CenterCoords → L) (hl : ∀ l, MeasurableSet {z | label z = l}) :
    let weight := M.centerAtomWeight first c ρ rows label
    1-M.centerBoundaryConstant*(K*ε) ≤
      (∑ w ∈ univ.filter (fun w : Finset X × L => E ⊆ w.1), weight w) ∧
    (∑ w ∈ univ.filter (fun w : Finset X × L => ∃ x ∈ E, x ∈ w.1), weight w) ≤
      1+M.centerBoundaryConstant*(K*ε) := by
  let B := fun x => M.centerBall first c ρ (rows x)
  have hm (x : X) : MeasurableSet (B x) := M.measurableSet_centerBall first c hρ (rows x)
  have hf (x : X) : M.centerMeasure (B x) ≠ ⊤ := by
    unfold B
    rw [M.centerBall_volume first c hρ]
    exact ENNReal.ofReal_ne_top
  dsimp only [centerAtomWeight]
  rw [centerWeight_all M.centerMeasure B label _ hm hf hl hE,
    centerWeight_any M.centerMeasure B label _ hm hf hl E]
  exact M.center_overlap_real hK h hρ hε hsmall hD hE

/-- Use a = historyFactor d L δ (k-i) l
and ρ = 2^(-l) tᵢ. The constants are independent of the number of rows and labels. -/
theorem center_overlap {C : ℝ} (hC : 1 ≤ C) :
    ∃ τ > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ (first : Bool) (c ρ a : ℝ),
      0 < ρ → 0 ≤ a → a ≤ τ → ∀ (rows : X → M.HistoryRow) (E : Finset X),
      E.Nonempty → M.CenterDiameter first c ρ (C*a) rows ↑E →
      ∀ label : M.CenterCoords → L, (∀ l, MeasurableSet {z | label z = l}) →
      let weight := M.centerAtomWeight first c ρ rows label
      1-H*a ≤ (∑ w ∈ univ.filter (fun w : Finset X × L => E ⊆ w.1), weight w) ∧
      (∑ w ∈ univ.filter (fun w : Finset X × L => ∃ x ∈ E, x ∈ w.1), weight w) ≤ 1+H*a := by
  obtain ⟨K,hK,h⟩ := M.centerBox_bound
  have hK₀ := zero_lt_one.trans_le hK
  have hC₀ := zero_lt_one.trans_le hC
  have hB : 0 ≤ M.centerBoundaryConstant := (Nat.cast_nonneg _).trans (le_max_left _ _)
  refine ⟨(1/2)/(K*C),by positivity,M.centerBoundaryConstant*(K*C),by positivity,?_⟩
  intro first c ρ a hρ ha ha' rows E hE hD label hl
  have hs : K*(C*a) ≤ 1/2 := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ha'
  rw [mul_assoc M.centerBoundaryConstant,mul_assoc K]
  exact M.center_overlap_atoms hK h hρ (mul_nonneg hC₀.le ha) hs hD hE label hl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem historyIndices_sum (k n m₀ : ℕ) (f : ℕ → ℤ → ℝ) :
    (∑ p : historyIndices k n, f p.val.1 ((p.val.2 : ℤ)-m₀)) =
    ∑ i ∈ range (k+1), ∑ l ∈ Icc (-(m₀ : ℤ)) ((n : ℤ)-m₀+((k-i : ℕ) : ℤ)), f i l := by
  have hm : ∀ p ∈ historyIndices k n, p.1 ∈ range (k+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_historyIndices.mp hp).1)
  rw [sum_coe_sort (f := fun p : ℕ × ℕ => f p.1 ((p.2 : ℤ)-m₀)),
    ← sum_fiberwise_of_maps_to (g := Prod.fst) hm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  refine sum_bij (fun p _ => (p.2 : ℤ)-m₀) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    simp only [mem_filter,mem_historyIndices] at hp
    rw [mem_Icc]
    dsimp at hp ⊢
    omega
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    simp only [mem_filter] at hp hq
    dsimp at he hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) (by dsimp; omega)
  · intro l hl
    rw [mem_Icc] at hl
    refine ⟨(i,(l+m₀).toNat),mem_filter.mpr ⟨?_,rfl⟩,?_⟩
    · rw [mem_historyIndices]
      dsimp
      omega
    · dsimp
      omega
  · intro p hp
    rw [(mem_filter.mp hp).2]

theorem historyProduct_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1-f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h₁ i)))
    nlinarith only [mul_nonneg (hf i) (sum_nonneg (s := s) fun i _ => hf i)]

variable {X : Type*} [Fintype X]

def HistoryExperiment.hit {Ω : Type*} [Fintype Ω] (H : HistoryExperiment X Ω) (D : Finset X) : ℝ :=
  ∑ w ∈ univ.filter (fun w => ∃ u ∈ D, u ∈ H.compatible w), H.weight w

omit [Fintype X] in
theorem HistoryExperiment.hit_nonneg {Ω : Type*} [Fintype Ω] (H : HistoryExperiment X Ω)
    (D : Finset X) : 0 ≤ H.hit D := sum_nonneg fun w _ => H.nonneg w

/-- A joint observation meeting D also meets D separately in each center
component. The reverse implication would allow a different row per center. -/
theorem historyExperiment_hit {A : ℕ × ℕ → Type*} [∀ i, Fintype (A i)]
    (E : ∀ i, HistoryExperiment X (A i)) (x : X → ℝ)
    (origin t : ℝ) (m₀ k n : ℕ) (D : Finset X) (hD : D.Nonempty)
    (hh : ∀ u ∈ D, ∀ v ∈ D, historyHorizontal x origin t m₀ n u =
      historyHorizontal x origin t m₀ n v) :
    (historyExperiment E x origin t m₀ k n).hit D ≤
      ∏ i : historyIndices k n, (E i.val).hit D := by
  obtain ⟨u,hu⟩ := hD
  let c := historyCell (historyHorizontal x origin t m₀ n) u
  let P (i : historyIndices k n) (a : A i.val) := ∃ r ∈ D, r ∈ (E i.val).compatible a
  let H := historyExperiment E x origin t m₀ k n
  let T := univ.filter fun w : HistoryRecord A x origin t m₀ k n => w.1 = c ∧ ∀ i, P i (w.2 i)
  have hs : H.hit D ≤ ∑ w ∈ T, H.weight w := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => H.nonneg w)
    intro w hw
    obtain ⟨_,v,hv,hv'⟩ := mem_filter.mp hw
    obtain ⟨hc,ha⟩ := (historyExperiment_mem E x origin t m₀ k n v w).mp hv'
    exact mem_filter.mpr ⟨mem_univ _,Subtype.ext (hc.symm.trans (hh v hv u hu)),
      fun i => ⟨v,hv,ha i⟩⟩
  refine hs.trans_eq ?_
  unfold T
  rw [sum_filter,Fintype.sum_prod_type,sum_eq_single c]
  · simp only [HistoryExperiment.hit,sum_filter]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [true_and]
    split
    · rename_i h
      rw [show H.weight (c,w) = _ from historyExperiment_weight E x origin t m₀ k n (c,w)]
      exact prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  · intro b _ hb
    simp [hb]
  · simp

namespace GradedModel.HistoryScheme

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {α : Type*} (S : M.HistoryScheme X α)

/-- Ancestor scale and left endpoint relations through level k. -/
def Coherent (L : ℝ) (k : ℕ) : Prop :=
  (∀ i ≤ k, S.time k = S.time i/L^(k-i)) ∧
  ∀ i ≤ k, |(S.endpoint k : ℝ)-(S.endpoint i : ℝ)| ≤ S.time i

def dist (k : ℕ) (u v : X) : ℝ :=
  M.gaugeDist (M.historyPoint S.first (S.endpoint k) (S.rows u))
    (M.historyPoint S.first (S.endpoint k) (S.rows v))

def Small (k : ℕ) (δ : ℝ) (E : Finset X) : Prop :=
  ∀ u ∈ E, ∀ v ∈ E, S.dist k u v ≤ δ*S.time k

def cell (k n : ℕ) := historyHorizontal S.horizontal S.origin (S.time k) S.m₀ n

end GradedModel.HistoryScheme
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 2100000 in
/-- All constants are chosen before the rows, labels and lags. In one
horizontal cell, small total displacement controls common and union mass. -/
theorem history_small {R L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ η > (0 : ℝ), ∀ {X α : Type*} [Fintype X] (S : M.HistoryScheme X α)
      (k n : ℕ), S.Coherent L k → ∀ δ : ℝ, 0 < δ → δ ≤ R →
      (2 : ℝ)^((n : ℤ)-S.m₀) * δ^((d : ℝ)⁻¹) ≤ η →
      ∀ D : Finset X, D.Nonempty → S.Small k δ D →
      (∀ x ∈ D, ∀ y ∈ D, S.cell k n x = S.cell k n y) →
      (1/2 : ℝ) ≤ (∑ w ∈ univ.filter (fun w => D ⊆ (S.experiment k n).compatible w),
        (S.experiment k n).weight w) ∧ (S.experiment k n).hit D ≤ Real.exp (1/2) := by
  obtain ⟨C,hC,hdiam⟩ := M.history_diameter hR hL hRatio
  obtain ⟨K,hK,hbox⟩ := M.centerBox_bound
  let B := max 1 M.centerBoundaryConstant
  let H := B*(K*C)
  let T := 2/(1-2/L^((d : ℝ)⁻¹))
  have hB : 1 ≤ B := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have hC' := zero_lt_one.trans_le hC
  have hB' := zero_lt_one.trans_le hB
  have hL' := zero_lt_one.trans_le hL
  have hH : 0 < H := by unfold H; positivity
  have hT : 0 < T := div_pos (by norm_num)
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr hRatio))
  refine ⟨(1/2)/(H*T),by positivity,?_⟩
  intro X α _ S k n hc δ hδ hδR hsmall D hD hd hh
  let a (i : historyIndices k n) :=
    historyFactor d L δ (k-i.val.1) ((i.val.2 : ℤ)-S.m₀)
  let f (i : historyIndices k n) := H*a i
  have ha (i) : 0 ≤ a i := by unfold a historyFactor; positivity
  have hf (i) : 0 ≤ f i := mul_nonneg hH.le (ha i)
  have he := hdiam S.first k S.m₀ ((n : ℤ)-S.m₀) (by omega)
    δ hδ hδR S.time (fun i => (S.endpoint i : ℝ))
    (fun i _ => zero_lt_one.trans_le (S.ht i)) hc.1 hc.2 (S.rows '' (D : Set X))
    (by rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact hd x hx y hy)
  have hsum : ∑ i, f i ≤ 1/2 := by
    have ha' : ∑ i, a i ≤ T*(2 : ℝ)^((n : ℤ)-S.m₀)*δ^((d : ℝ)⁻¹) := by
      rw [show (∑ i, a i) = _ from historyIndices_sum k n S.m₀
        (fun i l => historyFactor d L δ (k-i) l)]
      exact he.2
    unfold f
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left ha' hH.le).trans ?_
    rw [mul_assoc T,← mul_assoc,mul_comm (H*T)]
    exact (le_div_iff₀ (by positivity)).mp hsmall
  have hf' (i) : f i ≤ 1/2 := (single_le_sum (fun j _ => hf j) (mem_univ i)).trans hsum
  have ho (i : historyIndices k n) :
      1-f i ≤ (∑ w ∈ univ.filter (fun w => D ⊆ (S.center i.val).compatible w),
        (S.center i.val).weight w) ∧ (S.center i.val).hit D ≤ 1+f i := by
    have hi := (mem_historyIndices.mp i.property).1
    have hD' : M.CenterDiameter S.first (S.endpoint i.val.1) (S.radius i.val)
        (C*a i) S.rows ↑D := by
      intro x hx y hy
      apply (div_le_iff₀ (S.radius_pos i.val)).mp
      exact (he.1 _ hi _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩).2 ((i.val.2 : ℤ)-S.m₀)
    have hk : 0 ≤ K*(C*a i) := mul_nonneg hK'.le (mul_nonneg hC'.le (ha i))
    have hbound : B*(K*(C*a i)) = f i := by unfold f H; ring
    have h₁ : K*(C*a i) ≤ 1/2 :=
      ((le_mul_of_one_le_left hk hB).trans_eq hbound).trans (hf' i)
    have h₂ : M.centerBoundaryConstant*(K*(C*a i)) ≤ f i :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hk).trans_eq hbound
    obtain ⟨hx,hy⟩ := M.center_overlap_atoms hK hbox (S.radius_pos i.val)
      (mul_nonneg hC'.le (ha i)) h₁ hD' hD (S.label i.val.1) (S.measurable i.val.1)
    exact ⟨(sub_le_sub_left h₂ _).trans hx,hy.trans (add_le_add_right h₂ _)⟩
  constructor
  · unfold HistoryScheme.experiment
    rw [historyExperiment_all _ _ _ _ _ _ _ D hD hh]
    have h₁ (i) : f i ≤ 1 := (hf' i).trans (by norm_num)
    refine (show (1/2 : ℝ) ≤ 1-∑ i, f i by linarith).trans ?_
    exact (historyProduct_lower univ f hf h₁).trans
      (prod_le_prod₀ (fun i _ => sub_nonneg.mpr (h₁ i)) (fun i _ => (ho i).1))
  · refine (historyExperiment_hit S.center S.horizontal S.origin (S.time k) S.m₀ k n D hD hh).trans ?_
    refine (prod_le_prod₀ (fun i _ => (S.center i.val).hit_nonneg D)
      (fun i _ => (ho i).2)).trans ?_
    exact (Real.prod_one_add_le_exp_sum univ hf).trans (Real.exp_le_exp.mpr hsum)

/-- Choose the initial lag before specifying the row labels, retained
windows, exceptional enlargements and subdivision resolution. -/
theorem history_common_diameter {R L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ m₀ : ℕ, ∀ {X α : Type*} [Fintype X] (S : M.HistoryScheme X α),
      S.m₀ = m₀ → ∀ k : ℕ, S.Coherent L k → ∀ D : Finset X, D.Nonempty → S.Small k R D →
      (∀ x ∈ D, ∀ y ∈ D, S.cell k 0 x = S.cell k 0 y) →
      (1/2 : ℝ) ≤ ∑ w ∈ univ.filter (fun w => D ⊆ (S.experiment k 0).compatible w),
        (S.experiment k 0).weight w := by
  obtain ⟨η,hη,hs⟩ := M.history_small hR hL hRatio
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨m₀,hm⟩ := exists_pow_lt_of_lt_one
    (div_pos hη (show 0 < R^((d : ℝ)⁻¹) by positivity)) (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨m₀,?_⟩
  intro X α _ S hm₀ k hc D hD hd hh
  have he : (2 : ℝ)^((0 : ℤ)-S.m₀)*R^((d : ℝ)⁻¹) ≤ η := by
    rw [hm₀,zero_sub,zpow_neg,zpow_natCast,← inv_pow,← one_div]
    exact (le_div_iff₀ (by positivity)).mp hm.le
  exact (hs S k 0 hc R hR' le_rfl he D hD hd hh).1

/-- Real-anchor coordinates on the two types of window. -/
def HistoryScheme.Window {X α : Type*} (S : M.HistoryScheme X α) (k : ℕ)
    (A : ℝ) (D : Finset X) : Prop :=
  (∃ j : ℤ, ∀ x ∈ D, S.horizontal x ∈ Set.Ico (S.origin + j*S.time k)
    (S.origin + (j+1)*S.time k)) ∧
  ∃ g : M.Point ℝ, ∀ x ∈ D, ∃ (X Y : ℝ) (u : M.Point ℝ),
    |X| ≤ A ∧ |Y| ≤ A ∧ M.gauge u ≤ A ∧
      M.historyPoint S.first (S.endpoint k) (S.rows x) =
        M.dilate (S.time k) (if S.first then M.yAxis Y*M.xAxis X*u
          else M.xAxis X*M.yAxis Y*u)*g

omit [M.AxisLaws] in
theorem history_window_size {X α : Type*} (S : M.HistoryScheme X α) {k : ℕ}
    {A : ℝ} {D : Finset X} (h : HistoryScheme.Window M S k A D) :
    S.Small k (max 1 (2*M.gaugeConstant*M.originWindowRadius A)) D ∧
    ∀ x ∈ D, ∀ y ∈ D, S.cell k 0 x = S.cell k 0 y := by
  obtain ⟨⟨j,hj⟩,g,hg⟩ := h
  have ht := zero_lt_one.trans_le (S.ht k)
  have he (x) (hx : x ∈ D) :
      M.gaugeDist (M.historyPoint S.first (S.endpoint k) (S.rows x)) g ≤
        M.originWindowRadius A*S.time k := by
    obtain ⟨X,Y,u,hx,hy,hu,he⟩ := hg x hx
    rw [he,gaugeDist,mul_inv_cancel_right,M.gauge_dilate ht,mul_comm]
    apply mul_le_mul_of_nonneg_right _ ht.le
    obtain ⟨h₁,h₂⟩ := M.originWindow_bound hx hy hu
    split <;> assumption
  have hc (x) (hx : x ∈ D) : S.cell k 0 x = j := by
    apply (historyHorizontal_mem S.horizontal S.origin ht S.m₀ 0 x j).mpr
    simpa using hj x hx
  refine ⟨?_,fun x hx y hy => (hc x hx).trans (hc y hy).symm⟩
  intro x hx y hy
  unfold HistoryScheme.dist
  refine (M.gaugeDist_triangle _ g _).trans ?_
  rw [M.gaugeDist_symm g _]
  refine (mul_le_mul_of_nonneg_left (add_le_add (he x hx) (he y hy))
    (zero_le_one.trans M.one_le_gaugeConstant)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  exact le_of_eq (by ring)

/-- The same set of histories must
cover every row in the target simultaneously. -/
theorem history_common (A : ℝ) {L : ℝ} (hL : 1 ≤ L) (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ m₀ : ℕ, ∀ {X α : Type*} [Fintype X] (S : M.HistoryScheme X α), S.m₀ = m₀ →
      ∀ k : ℕ, S.Coherent L k → ∀ D : Finset X, D.Nonempty → HistoryScheme.Window M S k A D →
      (1/2 : ℝ) ≤ ∑ w ∈ univ.filter (fun w => D ⊆ (S.experiment k 0).compatible w),
        (S.experiment k 0).weight w := by
  obtain ⟨m₀,h⟩ := M.history_common_diameter
    (le_max_left 1 (2*M.gaugeConstant*M.originWindowRadius A)) hL hRatio
  refine ⟨m₀,?_⟩
  intro X α _ S hm k hc D hD hw
  obtain ⟨hd,hh⟩ := M.history_window_size S hw
  exact h S hm k hc D hD hd hh

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Multiplicative
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α : Type*}

def historyPackingConstant (M : GradedModel d) (R : ℝ) :=
  4*M.gaugeConstant^2 * (M.gaugeConstant*(1+R))

namespace HistoryScheme

variable (S : M.HistoryScheme X α)

theorem dist_self (k : ℕ) (x : X) : S.dist k x x = 0 := by
  rw [dist,gaugeDist,mul_inv_cancel]
  exact (M.gauge_eq_zero_iff 1).mpr rfl

theorem dist_symm (k : ℕ) (x y : X) : S.dist k x y = S.dist k y x := M.gaugeDist_symm _ _

theorem dist_triangle (k : ℕ) (x y z : X) :
    S.dist k x z ≤ M.gaugeConstant*(S.dist k x y + S.dist k y z) :=
  M.gaugeDist_triangle _ _ _

theorem horizontal_bound (k : ℕ) (x y : X) :
    |S.horizontal x - S.horizontal y| ≤ S.dist k x y := by
  let g (x : X) := M.historyPoint S.first (S.endpoint k) (S.rows x)
  have hh (x : X) : M.horizontalHom (g x) =
      ofAdd (if S.first then ((S.rows x).1,-(S.rows x).1-S.endpoint k)
        else (-(S.rows x).1-S.endpoint k,(S.rows x).1)) := by
    have hu : M.horizontalHom (S.rows x).2.val = 1 := (S.rows x).2.property
    unfold g
    cases h : S.first <;> simp [historyPoint,hu,← ofAdd_add]
  have he : (M.horizontalHom (g x * (g y)⁻¹)).toAdd.1 =
      if S.first then S.horizontal x-S.horizontal y else S.horizontal y-S.horizontal x := by
    rw [map_mul,map_inv,hh,hh,toAdd_mul,toAdd_inv]
    cases S.first <;> simp [horizontal] <;> ring
  have he' : |(g x * (g y)⁻¹).coord M.xIndex| = |S.horizontal x - S.horizontal y| := by
    change |(M.horizontalHom (g x * (g y)⁻¹)).toAdd.1| = _
    rw [he]
    split
    · rfl
    · exact abs_sub_comm _ _
  have h := (M.gauge_le_iff _ (M.gauge_nonneg (g x*(g y)⁻¹))).mp le_rfl M.xIndex
  rw [M.xWeight,pow_one,he'] at h
  exact h

theorem separated_cover (k : ℕ) (D : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ T ⊆ D, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ S.dist k x y) ∧
      ∀ x ∈ D, ∃ y ∈ T, S.dist k x y ≤ r := by
  let sep (T : Finset X) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ S.dist k x y
  let P := D.powerset.filter sep
  have hP : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun x hx => (notMem_empty x hx).elim⟩⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image P card hP
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hT
  have hs := mem_powerset.mp hsub
  refine ⟨T,hs,hsep,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ T := fun hx' => (h x hx').not_ge ((S.dist_self k x).trans_le hr.le)
  have he : insert x T ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs),?_⟩
    intro y hy z hz hyz
    rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
    · exact (hyz rfl).elim
    · exact (h z hz').le
    · rw [S.dist_symm]; exact (h y hy').le
    · exact hsep _ hy' _ hz' hyz
  have hh := hmax _ he
  rw [card_insert_of_notMem hn] at hh
  omega

set_option maxHeartbeats 1300000 in
/-- Select lattice candidates, then count them with disjoint contracted
balls in the real coset. No lower bound on the covering radius is used. -/
theorem history_packing (k : ℕ) {D : Finset X} (hD : D.Nonempty) {R u : ℝ}
    (hR : 1 ≤ R) (hu : 1 ≤ u) (hd : S.Small k R D) :
    ∃ T ⊆ D, (T.card : ℝ) ≤ (M.historyPackingConstant R * u)^M.rowDimension ∧
      ∀ x ∈ D, ∃ y ∈ T, S.dist k x y ≤ u⁻¹*S.time k/(2*M.gaugeConstant) := by
  let G := M.gaugeConstant
  let t := S.time k
  have hG : 1 ≤ G := M.one_le_gaugeConstant
  have hG' := zero_lt_one.trans_le hG
  have ht : 0 < t := zero_lt_one.trans_le (S.ht k)
  have hu' := zero_lt_one.trans_le hu
  have hR' := zero_lt_one.trans_le hR
  let r := u⁻¹*t/(2*G)
  let ρ := r/(2*G)
  let A := G*(1+R)*t
  have hr : 0 < r := by unfold r; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hA : 0 < A := by unfold A; positivity
  have hρt : ρ ≤ t := by
    have h₂ : 1 ≤ 2*G := by linarith
    exact (div_le_self hr.le h₂).trans ((div_le_self (by positivity) h₂).trans
      (mul_le_of_le_one_left ht.le (inv_le_one_of_one_le₀ hu)))
  obtain ⟨T,hs,hsep,hcov⟩ := S.separated_cover k D hr
  refine ⟨T,hs,?_,hcov⟩
  obtain ⟨x,hx⟩ := hD
  let c : ℝ := S.endpoint k
  let g (y : X) := M.historyPoint S.first c (S.rows y)
  let p (z : M.CenterCoords) := M.historyPoint S.first c (M.centerRow z)
  let B (v : ℝ) (y : X) := M.centerBall S.first c v (S.rows y)
  have hdj : (T : Set X).PairwiseDisjoint (B ρ) := by
    intro y hy z hz hne
    apply Set.disjoint_left.mpr
    intro w hw hw'
    have ha : M.gaugeDist (p w) (g y) < ρ := hw
    have hb : M.gaugeDist (p w) (g z) < ρ := hw'
    rw [M.gaugeDist_symm] at ha
    have h : S.dist k y z < r := by
      refine (M.gaugeDist_triangle (g y) (p w) (g z)).trans_lt ?_
      refine (mul_lt_mul_of_pos_left (add_lt_add ha hb) hG').trans_eq ?_
      unfold ρ
      field_simp
      ring
    exact h.not_ge (hsep y hy z hz hne)
  have hinc : (⋃ y ∈ T, B ρ y) ⊆ B A x := by
    intro w hw
    obtain ⟨y,hw⟩ := Set.mem_iUnion.mp hw
    obtain ⟨hy,hw⟩ := Set.mem_iUnion.mp hw
    have he : M.gaugeDist (p w) (g y) < t := lt_of_lt_of_le hw hρt
    refine (M.gaugeDist_triangle (p w) (g y) (g x)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le he (hd _ (hs hy) x hx)) hG').trans_eq ?_
    change G*(t+R*t) = G*(1+R)*t
    ring
  have hfin {v : ℝ} (hv : 0 < v) (y : X) : M.centerMeasure (B v y) ≠ ∞ := by
    unfold B
    rw [M.centerBall_volume _ _ hv]
    exact ENNReal.ofReal_ne_top
  have hvol := measureReal_mono hinc (hfin hA x)
  rw [measureReal_biUnion_finset hdj (fun y _ => M.measurableSet_centerBall _ _ hρ (S.rows y))
    (fun y _ => hfin hρ y)] at hvol
  simp only [B,M.centerBall_real S.first c hρ,M.centerBall_real S.first c hA,
    sum_const,nsmul_eq_mul] at hvol
  have hratio := (le_div_iff₀ (M.centerVolume_pos hρ)).mpr hvol
  have he : A = M.historyPackingConstant R * u * ρ := by
    change G*(1+R)*t = (4*G^2*(G*(1+R)))*u*(u⁻¹*t/(2*G)/(2*G))
    field_simp
    ring
  rw [he,M.centerVolume_ratio hρ] at hratio
  exact hratio

end HistoryScheme
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X : Type*}

theorem HistoryExperiment.hit_cover {Ω Y : Type*} [Fintype Ω] (H : HistoryExperiment X Ω)
    (D : Finset X) (T : Finset Y) (E : Y → Finset X) (h : ∀ x ∈ D, ∃ y ∈ T, x ∈ E y) :
    H.hit D ≤ ∑ y ∈ T, H.hit (E y) := by
  simp only [hit,sum_filter]
  rw [sum_comm (s := T)]
  refine sum_le_sum fun w _ => ?_
  have hn (y : Y) (_ : y ∈ T) :
      0 ≤ if ∃ x ∈ E y, x ∈ H.compatible w then H.weight w else 0 := by
    split
    · exact H.nonneg _
    · exact le_rfl
  split
  · rename_i hw
    obtain ⟨x,hx,hx'⟩ := hw
    obtain ⟨y,hy,hxy⟩ := h x hx
    have he := single_le_sum hn hy
    rw [ite_eq_left (show ∃ x ∈ E y, x ∈ H.compatible w from ⟨x,hxy,hx'⟩)] at he
    exact he
  · exact sum_nonneg hn

namespace GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {α : Type*}

namespace HistoryScheme

variable (S : M.HistoryScheme X α)

theorem cell_near (k n : ℕ) {x y : X}
    (hxy : S.dist k x y ≤ S.time k / (2 : ℝ)^(n-S.m₀)) :
    S.cell k n x ∈ Icc (S.cell k n y-1) (S.cell k n y+1) := by
  have ht := zero_lt_one.trans_le (S.ht k)
  let t := S.time k / (2 : ℝ)^(n-S.m₀)
  have ht' : 0 < t := by unfold t; positivity
  have hmem (u : X) : S.horizontal u ∈ Set.Ico
      (S.origin+S.cell k n u*t) (S.origin+(S.cell k n u+1)*t) :=
    (historyHorizontal_mem S.horizontal S.origin ht S.m₀ n u _).mp rfl
  obtain ⟨hx,hx'⟩ := hmem x
  obtain ⟨hy,hy'⟩ := hmem y
  have hd : |S.horizontal x-S.horizontal y| ≤ t := (S.horizontal_bound k x y).trans hxy
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  rw [mem_Icc]
  constructor
  · by_contra! he
    have h : (S.cell k n x : ℝ)+2 ≤ S.cell k n y :=
      by exact_mod_cast (by omega : S.cell k n x + 2 ≤ S.cell k n y)
    linarith only [hx',hy,h₁,mul_le_mul_of_nonneg_right h ht'.le]
  · by_contra! he
    have h : (S.cell k n y : ℝ)+2 ≤ S.cell k n x :=
      by exact_mod_cast (by omega : S.cell k n y + 2 ≤ S.cell k n x)
    linarith only [hy',hx,h₂,mul_le_mul_of_nonneg_right h ht'.le]

variable [Fintype X]

set_option maxHeartbeats 1000000 in
theorem hit_neighborhood (k n : ℕ) {u : ℝ} (hu : (2 : ℝ)^(n-S.m₀) ≤ u)
    (hh : ∀ E : Finset X, E.Nonempty → S.Small k u⁻¹ E →
      (∀ x ∈ E, ∀ y ∈ E, S.cell k n x = S.cell k n y) →
      (S.experiment k n).hit E ≤ Real.exp (1/2)) (y : X) :
    (S.experiment k n).hit (univ.filter (fun x =>
      S.dist k x y ≤ u⁻¹*S.time k/(2*M.gaugeConstant))) ≤ 3*Real.exp (1/2) := by
  let G := M.gaugeConstant
  have hG : 1 ≤ G := M.one_le_gaugeConstant
  have hG' := zero_lt_one.trans_le hG
  have ht := zero_lt_one.trans_le (S.ht k)
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  let r := u⁻¹*S.time k/(2*G)
  let D := univ.filter fun x => S.dist k x y ≤ r
  let I := Icc (S.cell k n y-1) (S.cell k n y+1)
  let E (j : ℤ) := D.filter (fun x => S.cell k n x = j)
  have hcov : ∀ x ∈ D, ∃ j ∈ I, x ∈ E j := by
    intro x hx
    refine ⟨S.cell k n x,S.cell_near k n ?_,mem_filter.mpr ⟨hx,rfl⟩⟩
    refine (mem_filter.mp hx).2.trans ?_
    refine (div_le_self (by positivity) (show 1 ≤ 2*G by linarith)).trans ?_
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left ht.le (by positivity) hu
  have hsmall (j) : S.Small k u⁻¹ (E j) := by
    intro x hx z hz
    have hx' : S.dist k x y ≤ r := (mem_filter.mp (mem_filter.mp hx).1).2
    have hz' : S.dist k z y ≤ r := (mem_filter.mp (mem_filter.mp hz).1).2
    rw [S.dist_symm] at hz'
    refine (S.dist_triangle k x y z).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hx' hz') hG'.le).trans_eq ?_
    unfold r
    field_simp
    ring
  have hcard : I.card = 3 := by unfold I; rw [Int.card_Icc]; omega
  refine ((S.experiment k n).hit_cover D I E hcov).trans ?_
  calc
    _ ≤ ∑ _j ∈ I, Real.exp (1/2) := by
      refine sum_le_sum fun j _ => ?_
      rcases (E j).eq_empty_or_nonempty with he | he
      · simp [he,HistoryExperiment.hit,Real.exp_nonneg]
      exact hh (E j) he (hsmall j) (fun x hx z hz =>
        (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
    _ = _ := by rw [sum_const,hcard,nsmul_eq_mul]; norm_num

end HistoryScheme

variable (M) [M.AxisLaws]

set_option maxHeartbeats 1600000 in
/-- Here n = m+m₀, so n-m₀ in ℕ is
max(m,0). The constant is uniform in candidate set, labels, initial lag,
spatial level and precision. R is the fixed relative chart diameter. -/
theorem history_trace_weight {R L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ C > (0 : ℝ), ∀ {X α : Type*} [Fintype X] (S : M.HistoryScheme X α)
      (k n : ℕ), S.Coherent L k → ∀ E : Finset X, S.Small k R E →
      (S.experiment k n).hit E ≤ C*2^(M.rowDimension*d*(n-S.m₀)) := by
  obtain ⟨η,hη,hsmall⟩ := M.history_small hR hL hRatio
  let N := max 1 η⁻¹
  let B := M.historyPackingConstant R
  let C := (B*N^d)^M.rowDimension * (3*Real.exp (1/2))
  have hN : 1 ≤ N := le_max_left _ _
  have hN' := zero_lt_one.trans_le hN
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hR' := zero_lt_one.trans_le hR
  have hB : 0 < B := by unfold B historyPackingConstant; positivity
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < d := (M.positive _).trans_le (M.bound M.xIndex)
  refine ⟨C,hC,?_⟩
  intro X α _ S k n hcoh E hE
  rcases E.eq_empty_or_nonempty with he | he
  · rw [he,HistoryExperiment.hit]
    simp only [notMem_empty,false_and,exists_false,filter_false,sum_empty]
    positivity
  let m := n-S.m₀
  let q := N*2^m
  let u := q^d
  have h₂ : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hq : 1 ≤ q := one_le_mul_of_one_le_of_one_le hN h₂
  have hu : 1 ≤ u := one_le_pow₀ hq
  have hu' := zero_lt_one.trans_le hu
  have hq' := zero_lt_one.trans_le hq
  have hm : (2 : ℝ)^m ≤ u :=
    (le_mul_of_one_le_left (zero_le_one.trans h₂) hN).trans (le_self_pow₀ hq hd.ne')
  have hδ : (u⁻¹)^((d : ℝ)⁻¹) = q⁻¹ := by
    unfold u
    rw [← inv_pow,← Real.rpow_natCast_mul (by positivity),
      mul_inv_cancel₀ (show (d : ℝ) ≠ 0 by positivity),Real.rpow_one]
  have hprec : (2 : ℝ)^((n : ℤ)-S.m₀)*(u⁻¹)^((d : ℝ)⁻¹) ≤ η := by
    have hp : (2 : ℝ)^((n : ℤ)-S.m₀) ≤ (2 : ℝ)^m := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by unfold m; omega)
    rw [hδ]
    refine (mul_le_mul_of_nonneg_right hp (inv_pos.mpr hq').le).trans ?_
    have hn := inv_anti₀ (inv_pos.mpr hη) (show η⁻¹ ≤ N from le_max_right _ _)
    rw [inv_inv] at hn
    refine le_trans ?_ hn
    unfold q
    exact le_of_eq (by field_simp)
  have hh (D : Finset X) (hD : D.Nonempty) (hs : S.Small k u⁻¹ D)
      (hc : ∀ x ∈ D, ∀ y ∈ D, S.cell k n x = S.cell k n y) :
      (S.experiment k n).hit D ≤ Real.exp (1/2) :=
    (hsmall S k n hcoh u⁻¹ (by positivity)
      ((inv_le_one_of_one_le₀ hu).trans hR) hprec D hD hs hc).2
  obtain ⟨T,_,hcard,hcov⟩ := S.history_packing k he hR hu hE
  let D (y : X) := univ.filter (fun x =>
    S.dist k x y ≤ u⁻¹*S.time k/(2*M.gaugeConstant))
  have hs : ∀ x ∈ E, ∃ y ∈ T, x ∈ D y := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := hcov x hx
    exact ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  refine ((S.experiment k n).hit_cover E T D hs).trans ?_
  calc
    _ ≤ ∑ _y ∈ T, 3*Real.exp (1/2) :=
      sum_le_sum fun y _ => S.hit_neighborhood k n hm hh y
    _ = (T.card : ℝ)*(3*Real.exp (1/2)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (B*u)^M.rowDimension*(3*Real.exp (1/2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C*2^(M.rowDimension*d*m) := by
      unfold C u q
      rw [mul_pow N,← mul_assoc B,mul_pow (B*N^d),← pow_mul,← pow_mul,
        show m*(d*M.rowDimension) = M.rowDimension*d*m by ring]
      ring

end GradedModel
end NilpotentActions
end
