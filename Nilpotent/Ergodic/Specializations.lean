module

public import Nilpotent.Ergodic.Convergence
public import Nilpotent.Ergodic.Transference

/-!
# Specializations
-/

@[expose] public section

noncomputable section
open Filter Finset MeasureTheory Set
namespace NilpotentActions

def residueJumpCount (r J : ℕ) : ℕ := (J-1)/r+1

private theorem residueJumpCount_bounds {r J : ℕ} (hr : 0 < r) (hJ : 0 < J) :
    0 < residueJumpCount r J ∧ residueJumpCount r J ≤ J ∧ J ≤ r*residueJumpCount r J := by
  unfold residueJumpCount
  have h₁ := Nat.div_le_self (J-1) r
  have h₂ := Nat.mod_add_div (J-1) r
  have h₃ := Nat.mod_lt (J-1) hr
  refine ⟨Nat.succ_pos _, by omega, ?_⟩
  calc
    J = (J-1)+1 := by omega
    _ = ((J-1)%r + r*((J-1)/r))+1 := by rw [h₂]
    _ ≤ r*((J-1)/r+1) := by rw [Nat.mul_add, mul_one]; omega

/-- Jumps in a mean of equally weighted paths give a subset of jumps in one path. -/
theorem jump_residue_pigeonhole {J r : ℕ} (hJ : 0 < J) (hr : 0 < r) {δ : ℝ}
    (p : Fin r → ℕ → ℂ) (h : Jumps δ J (fun t => (r : ℂ)⁻¹ * ∑ a : Fin r, p a t)) :
    ∃ a : Fin r, Jumps δ (residueJumpCount r J) (p a) := by
  classical
  obtain ⟨l, u, hw, ho⟩ := h
  have hlocal (i : Fin J) : ∃ a : Fin r, δ < ‖p a (u i)-p a (l i)‖ := by
    by_contra! hh
    have hinc := (hw i).2.2
    rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast] at hinc
    have hpos : (0 : ℝ) < r := by exact_mod_cast hr
    have hest : ‖∑ a : Fin r, (p a (u i)-p a (l i))‖ ≤ (r : ℝ)*δ := by
      exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := (univ : Finset (Fin r))) (fun a _ => hh a))
    have hcontr := mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr hpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hcontr
    exact hinc.not_ge hcontr
  choose a ha using hlocal
  have hmul : Fintype.card (Fin r) * ((J-1)/r) < Fintype.card (Fin J) := by
    simp only [Fintype.card_fin]
    have hle : r*((J-1)/r) ≤ J-1 := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self (J-1) r
    omega
  obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card a hmul
  let s := (Finset.univ : Finset (Fin J)).filter fun i => a i = b
  have hK : residueJumpCount r J ≤ s.card := hb
  let e (i : Fin (residueJumpCount r J)) : Fin s.card := ⟨i.val, i.isLt.trans_le hK⟩
  let q (i : Fin (residueJumpCount r J)) := s.orderEmbOfFin rfl (e i)
  refine ⟨b, l ∘ q, u ∘ q, fun i => ⟨(hw (q i)).1, (hw (q i)).2.1, ?_⟩,
    fun i j hij => ho _ _ ((s.orderEmbOfFin rfl).strictMono (show e i < e j from hij))⟩
  have hm : q i ∈ s := s.orderEmbOfFin_mem rfl _
  have heq : a (q i) = b := (mem_filter.mp hm).2
  rw [← heq]
  exact ha (q i)

theorem disc_round_multiple_error {Ω : Type*} (U V : Equiv.Perm Ω) {r : ℕ} (hr : 0 < r)
    (F G : Ω → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (x : Ω) {n : ℕ} (hn : r ≤ n) :
    ‖disc U V F G x n - disc U V F G x (r*(n/r))‖ ≤ 2 * (r : ℝ) / n := by
  have hm : 0 < r*(n/r) := Nat.mul_pos hr (Nat.div_pos hn hr)
  have hmn : r*(n/r) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n r
  have hrem := Nat.mod_lt n hr
  have hdecomp := Nat.mod_add_div n r
  have hrem' : (n : ℝ)-(r*(n/r) : ℕ) ≤ r := by
    rw [← Nat.cast_sub hmn]
    exact_mod_cast (show n-r*(n/r) ≤ r by omega)
  have h := prefixAverage_sub_le (fun i => F ((U^i) x) * G ((V^i) x)) (fun i => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hF _) (norm_nonneg _)).trans (by simpa using hG ((V^i) x))) hm hmn
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrem' (by norm_num)) (by positivity))

theorem lateJumps_round_multiple {Ω : Type*} (U V : Equiv.Perm Ω) {r R : ℕ}
    (hr : 0 < r) (hR : r ≤ R) {δ : ℝ} (hδ : 0 < δ) (hsmall : 2*(r : ℝ)/(R : ℝ) ≤ δ/4)
    (F G : Ω → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (hG : ∀ x, ‖G x‖ ≤ 1) (x : Ω)
    {J : ℕ} (hJ : 0 < J) (h : LateJumps R δ J (disc U V F G x)) :
    ∃ a : Fin r, Jumps (δ/2) (residueJumpCount r J)
      (disc (U^r) (V^r) (F ∘ ⇑(U^a.val)) (G ∘ ⇑(V^a.val)) x) := by
  let p (a : Fin r) := disc (U^r) (V^r) (F ∘ ⇑(U^a.val)) (G ∘ ⇑(V^a.val)) x
  have hp (j : ℕ) : disc U V F G x (r*j) = (r : ℂ)⁻¹ * ∑ a : Fin r, p a j := by
    rw [disc_residue_classes, ← Fin.sum_univ_eq_sum_range]
  obtain ⟨l,u,hw,ho⟩ := h
  have hround (n : ℕ) (hn : R ≤ n) : ‖disc U V F G x n - disc U V F G x (r*(n/r))‖ ≤ δ/4 := by
    have hRr : (0 : ℝ) < R := by exact_mod_cast hr.trans_le hR
    exact (disc_round_multiple_error U V hr F G hF hG x (hR.trans hn)).trans
      ((div_le_div_of_nonneg_left (by positivity) hRr (by exact_mod_cast hn)).trans hsmall)
  have hj : Jumps (δ/2) J (fun j => (r : ℂ)⁻¹ * ∑ a : Fin r, p a j) := by
    refine ⟨fun i => l i/r, fun i => u i/r, fun i => ?_, fun i j hij => Nat.div_le_div_right (ho i j hij)⟩
    obtain ⟨hli, hlt, hh⟩ := hw i
    have hleft := hround (l i) hli
    have hright := hround (u i) (hli.trans hlt.le)
    let A := disc U V F G x (u i)
    let B := disc U V F G x (l i)
    let A' := disc U V F G x (r*(u i/r))
    let B' := disc U V F G x (r*(l i/r))
    have he : A-B = (A-A')+(A'-B')+(B'-B) := by abel
    have hbd : ‖A-B‖ ≤ δ/4 + ‖A'-B'‖ + δ/4 := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_left hright _))
        (by simpa only [norm_sub_rev] using hleft))
    have hinc : δ/2 < ‖A'-B'‖ := by change δ < ‖A-B‖ at hh; linarith
    have hs : l i/r < u i/r := by
      apply lt_of_le_of_ne (Nat.div_le_div_right hlt.le)
      intro heq
      dsimp [A', B'] at hinc
      rw [heq, sub_self, norm_zero] at hinc
      linarith
    exact ⟨Nat.div_pos (hR.trans hli) hr, hs, by simpa only [A', B', hp] using hinc⟩
  exact jump_residue_pigeonhole hJ hr p hj

private theorem rate_residueJumpCount_le {r J : ℕ} (hr : 0 < r) (hJ : 0 < J) :
    Rate (residueJumpCount r J) ≤ Real.sqrt r * Rate J := by
  let K := residueJumpCount r J
  obtain ⟨hK, hKJ, hJK⟩ := residueJumpCount_bounds hr hJ
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have h₁ : Real.sqrt (J : ℝ) ≤ Real.sqrt r * Real.sqrt K := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ r)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hJK)
  have h₂ : Real.log (2 + (K : ℝ)) ≤ Real.log (2 + (J : ℝ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlog : 0 ≤ Real.log (2 + (J : ℝ)) := Real.log_nonneg (by linarith)
  change Rate K ≤ _
  unfold Rate
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hk) (Real.sqrt_pos.2 hj)).2
  calc
    _ ≤ Real.log (2 + (J : ℝ)) * Real.sqrt (J : ℝ) :=
      mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left h₁ hlog
      nlinarith only [hh]

/-- The jump bound also applies when a common power of the two transformations generates a nilpotent group. -/
theorem jumpBound_of_pair_powers (h : DiscreteJumps.{u}) (d r : ℕ) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > 0, ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm Ω), Preserves μ U → Preserves μ V → ClassLE d {U^r,V^r} →
      ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (disc U V F G) K δ := by
  obtain ⟨C, hC, hJumps⟩ := h d (δ/2) (by positivity)
  obtain ⟨R, hR⟩ := exists_nat_gt ((r : ℝ)+8*(r : ℝ)/δ)
  have hR₁ : r ≤ R := by
    have ht : (r : ℝ) ≤ R := by linarith [show 0 ≤ 8*(r : ℝ)/δ by positivity]
    exact_mod_cast ht
  have hRp : 0 < R := hr.trans_le hR₁
  have hRr : (0 : ℝ) < R := by exact_mod_cast hRp
  have hsmall : 2*(r : ℝ)/(R : ℝ) ≤ δ/4 := by
    apply (div_le_iff₀ hRr).2
    have he : 8*(r : ℝ)/δ < R := by linarith [Nat.cast_nonneg (α := ℝ) r]
    nlinarith [(div_lt_iff₀ hδ).1 he]
  let D := (r : ℝ)*C*Real.sqrt r
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*Real.sqrt 2 + Real.sqrt (2*(R : ℝ))/Real.log 3, ?_, ?_⟩
  · have hbase : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  · intro Ω _ μ _ U V hU hV hd F G hF hG
    obtain ⟨f, hmf, hbf, heqF⟩ := hF.exists_measurable_rep
    obtain ⟨g, hmg, hbg, heqG⟩ := hG.exists_measurable_rep
    have hl (J : ℕ) (hJ : 0 < J) :
        μ.real {x | LateJumps R δ J (disc U V f g x)} ≤ D * Rate J := by
      let k := residueJumpCount r J
      let E (a : Fin r) := {x | Jumps (δ/2) k
        (disc (U^r) (V^r) (f ∘ ⇑(U^a.val)) (g ∘ ⇑(V^a.val)) x)}
      have hsub : {x | LateJumps R δ J (disc U V f g x)} ⊆ ⋃ a, E a := by
        intro x hx
        obtain ⟨a, ha⟩ := lateJumps_round_multiple U V hr hR₁ hδ hsmall f g hbf hbg x hJ hx
        exact mem_iUnion.mpr ⟨a, ha⟩
      have he (a : Fin r) : μ.real (E a) ≤ C * Rate k := by
        have hf₁ : UnitInput μ (f ∘ ⇑(U^a.val)) :=
          ⟨(hmf.comp (preserves_pow hU a.val).1.measurable).aestronglyMeasurable, Eventually.of_forall fun _ => hbf _⟩
        have hg₁ : UnitInput μ (g ∘ ⇑(V^a.val)) :=
          ⟨(hmg.comp (preserves_pow hV a.val).1.measurable).aestronglyMeasurable, Eventually.of_forall fun _ => hbg _⟩
        exact hJumps Ω μ (U^r) (V^r) (preserves_pow hU r) (preserves_pow hV r) hd _ _ hf₁ hg₁ k
          (residueJumpCount_bounds hr hJ).1
      calc
        _ ≤ ∑ a : Fin r, μ.real (E a) := (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le E)
        _ ≤ ∑ _ : Fin r, C * Rate k := sum_le_sum fun a _ => he a
        _ = (r : ℝ)*C*Rate k := by simp [mul_assoc]
        _ ≤ D*Rate J := by
          have hcoef : 0 ≤ (r : ℝ)*C := by positivity
          change ((r : ℝ)*C)*Rate k ≤ ((r : ℝ)*C*Real.sqrt r)*Rate J
          rw [mul_assoc ((r : ℝ)*C)]
          exact mul_le_mul_of_nonneg_left (rate_residueJumpCount_le hr hJ) hcoef
    have hj := jumpBound_of_late hRp hD hl
    intro J hJ
    have heq : {x | Jumps δ J (disc U V F G x)} =ᵐ[μ] {x | Jumps δ J (disc U V f g x)} :=
      (disc_ae_eq hU.1 hV.1 heqF heqG).mono fun _ hx => Iff.of_eq (congrArg (Jumps δ J) hx)
    rw [measureReal_congr heq]
    exact hj J hJ

end NilpotentActions
end

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ENNReal
namespace NilpotentActions

/-- The factorial of the index works for every element, even for a nonnormal subgroup. -/
theorem pow_index_factorial_mem {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [H.FiniteIndex] (g : Γ) : g ^ H.index.factorial ∈ H := by
  classical
  let := Fintype.ofFinite (Γ ⧸ H)
  let ρ := MulAction.toPermHom Γ (Γ ⧸ H)
  have hcard : Fintype.card (Equiv.Perm (Γ ⧸ H)) = H.index.factorial := by
    rw [Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rfl
  have hp : ρ (g ^ H.index.factorial) = 1 := by
    rw [map_pow, ← hcard]
    exact pow_card_eq_one
  have h := congrArg (fun σ : Equiv.Perm (Γ ⧸ H) => σ (QuotientGroup.mk (1 : Γ))) hp
  change (g ^ H.index.factorial) • (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) = QuotientGroup.mk 1 at h
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h
  have hm := QuotientGroup.eq.mp h.symm
  simpa only [inv_one, one_mul] using hm

theorem classLE_pair_powers_of_finiteIndex {Γ Δ : Type*} [Group Γ] [Group Δ]
    (H : Subgroup Γ) [H.FiniteIndex] {d : ℕ} (hH : H.lowerCentralSeries d = ⊥)
    (ρ : Γ →* Δ) (g h : Γ) : ClassLE d {ρ g ^ H.index.factorial, ρ h ^ H.index.factorial} := by
  have hsubset : {g ^ H.index.factorial, h ^ H.index.factorial} ⊆ (H : Set Γ) := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> apply pow_index_factorial_mem
  have hclass : ClassLE d (H : Set Γ) := by simpa only [ClassLE, Subgroup.closure_eq] using hH
  have hpowers := (hclass.mono hsubset le_rfl).map ρ
  simpa only [Set.image_insert_eq, Set.image_singleton, map_pow] using hpowers

private theorem disc_limit_of_residue_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (U V : Equiv.Perm Ω) {r : ℕ} (hr : 0 < r) (f g : Ω → ℂ)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x y, ‖f x * g y‖ ≤ B)
    (h : ∀ a < r, ConvergesAE μ (disc (U^r) (V^r) (f ∘ ⇑(U^a)) (g ∘ ⇑(V^a)))) :
    ConvergesAE μ (disc U V f g) := by
  classical
  have hall : ∀ᵐ x ∂μ, ∀ a : ℕ, a < r → ∃ z, Tendsto
      (disc (U^r) (V^r) (f ∘ ⇑(U^a)) (g ∘ ⇑(V^a)) x) atTop (𝓝 z) := by
    apply ae_all_iff.mpr
    intro a
    by_cases ha : a < r
    · exact (h a ha).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ ha' => (ha ha').elim
  filter_upwards [hall] with x hx
  let z (a : ℕ) : ℂ := if ha : a < r then (hx a ha).choose else 0
  have hz (a : ℕ) (ha : a ∈ range r) : Tendsto
      (disc (U^r) (V^r) (f ∘ ⇑(U^a)) (g ∘ ⇑(V^a)) x) atTop (𝓝 (z a)) := by
    have hlt := mem_range.mp ha
    dsimp [z]
    rw [dite_eq_left hlt]
    exact (hx a hlt).choose_spec
  have hmultiple : Tendsto (fun n : ℕ => disc U V f g x (r*n)) atTop
      (𝓝 ((r : ℂ)⁻¹ * ∑ a ∈ range r, z a)) := by
    simp_rw [disc_residue_classes]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ hz)
  have hdiv : Tendsto (fun n : ℕ => n/r) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    refine ⟨k*r, fun n hn => ?_⟩
    exact (Nat.le_div_iff_mul_le hr).2 hn
  let a (n : ℕ) := disc U V f g x n
  let c (n : ℕ) := disc U V f g x (r*(n/r))
  have hrounded : Tendsto c atTop (𝓝 ((r : ℂ)⁻¹ * ∑ a ∈ range r, z a)) := hmultiple.comp hdiv
  have herror : Tendsto (fun n => a n - c n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (B*(2*(r : ℝ))))
    filter_upwards [eventually_ge_atTop r] with n hn
    have hm : 0 < r*(n/r) := Nat.mul_pos hr (Nat.div_pos hn hr)
    have hmn : r*(n/r) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n r
    have hrem := Nat.mod_lt n hr
    have hdecomp := Nat.mod_add_div n r
    have hrem' : (n : ℝ)-(r*(n/r) : ℕ) ≤ r := by
      rw [← Nat.cast_sub hmn]
      exact_mod_cast (show n-r*(n/r) ≤ r by omega)
    refine (prefixAverage_sub_le_of_bound (fun i => f ((U^i) x) * g ((V^i) x)) hB
      (fun i => hb _ _) hm hmn).trans ?_
    rw [← mul_div_assoc]
    have hn'' : (0 : ℝ) ≤ n := by positivity
    exact div_le_div_of_nonneg_right (by gcongr) hn''
  refine ⟨(r : ℂ)⁻¹ * ∑ a ∈ range r, z a, ?_⟩
  have ht := herror.add hrounded
  simpa only [sub_add_cancel, zero_add, a] using ht

/-- Conditional convergence for any pair with powers of a common exponent in a nilpotent group. -/
theorem discreteLimit_of_pair_powers {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : DiscreteLimit.{u}) {U V : Equiv.Perm Ω}
    (hU : Preserves μ U) (hV : Preserves μ V) {r d : ℕ} (hr : 0 < r) (hd : ClassLE d {U^r,V^r})
    {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ} (hF : MemLp F p μ) (hG : MemLp G q μ) :
    ConvergesAE μ (disc U V F G) := by
  refine extend_discrete_bounded_limit hU hV ?_ hpq hF hG
  rintro f g hmf hmg ⟨M, hM⟩ ⟨N, hN⟩
  have hM₁ (x : Ω) : ‖f x‖ ≤ max 1 M := (hM x).trans (le_max_right _ _)
  have hN₁ (x : Ω) : ‖g x‖ ≤ max 1 N := (hN x).trans (le_max_right _ _)
  have hM₀ : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hN₀ : 0 < max 1 N := zero_lt_one.trans_le (le_max_left _ _)
  have hfLp : MemLp f ∞ μ := memLp_top_of_bound hmf.aestronglyMeasurable (max 1 M) (Eventually.of_forall hM₁)
  have hgLp : MemLp g 1 μ := MemLp.of_bound hmg.aestronglyMeasurable (max 1 N) (Eventually.of_forall hN₁)
  refine disc_limit_of_residue_limits U V hr f g (mul_pos hM₀ hN₀) (fun x y => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul (hM₁ _) (hN₁ _) (norm_nonneg _) hM₀.le
  · intro a _
    exact h d Ω μ (U^r) (V^r) (preserves_pow hU r) (preserves_pow hV r) hd ∞ 1
      (by simp [Admissible]) _ _ (memLp_comp_perm_pow hU hfLp a).1 (memLp_comp_perm_pow hV hgLp a).1

theorem virtually_nilpotent_discrete_limit {Γ : Type*} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : DiscreteLimit.{u})
    (ρ : Γ →* Equiv.Perm Ω) (hρ : ∀ g, Preserves μ (ρ g))
    (H : Subgroup Γ) [H.FiniteIndex] {d : ℕ} (hH : H.lowerCentralSeries d = ⊥)
    (a b : Γ) {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ} (hF : MemLp F p μ) (hG : MemLp G q μ) :
    ConvergesAE μ (disc (ρ a) (ρ b) F G) :=
  discreteLimit_of_pair_powers h (hρ a) (hρ b) (Nat.factorial_pos H.index)
    (classLE_pair_powers_of_finiteIndex H hH ρ a b) hpq hF hG

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace NilpotentActions

def forwardDifference {Γ : Type*} [Group Γ] (g : ℤ → Γ) (n : ℤ) : Γ :=
  (g n)⁻¹ * g (n+1)

/-- Integer sequences with trivial second forward difference are affine. -/
theorem secondDifference_eq_one_iff {Γ : Type*} [Group Γ] (g : ℤ → Γ) :
    (∀ n, forwardDifference (forwardDifference g) n = 1) ↔
      ∃ a b : Γ, ∀ n : ℤ, g n = a * b^n := by
  constructor
  · intro h
    let b := forwardDifference g 0
    have hstep (n : ℤ) : forwardDifference g (n+1) = forwardDifference g n := by
      have hh := h n
      change (forwardDifference g n)⁻¹ * forwardDifference g (n+1) = 1 at hh
      have eq := congrArg (fun z => forwardDifference g n * z) hh
      simpa only [mul_inv_cancel_left, mul_one] using eq
    have hconst (n : ℤ) : forwardDifference g n = b := by
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih => exact (hstep n).trans ih
      | pred n ih =>
        have hn := hstep (-(n : ℤ)-1)
        rw [sub_add_cancel] at hn
        exact hn.symm.trans ih
    have hout (n : ℤ) : g (n+1) = g n * b := by
      have h' := hconst n
      unfold forwardDifference at h'
      rw [← h', mul_inv_cancel_left]
    refine ⟨g 0, b, fun n => ?_⟩
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hout, ih, zpow_add, zpow_one, mul_assoc]
    | pred n ih =>
      have hh := hout (-(n : ℤ)-1)
      rw [sub_add_cancel] at hh
      have heq : g (-(n : ℤ)-1) = g (-(n : ℤ)) * b⁻¹ := by rw [hh, mul_inv_cancel_right]
      rw [heq, ih, zpow_sub, zpow_one, mul_assoc]
  · rintro ⟨a, b, hg⟩
    have h (n : ℤ) : forwardDifference g n = b := by
      rw [forwardDifference, hg, hg, zpow_add, zpow_one, ← mul_assoc a, inv_mul_cancel_left]
    intro n
    rw [forwardDifference, h, h, inv_mul_cancel]

theorem difference_of_product_powers {Γ : Type*} [Group Γ] (a b : Γ) (n : ℤ) :
    forwardDifference (fun k : ℤ => a^k * b^k) n = (b^n)⁻¹ * a * b^n * b := by
  simp only [forwardDifference, mul_inv_rev, zpow_add, zpow_one]
  simp [mul_assoc]

theorem affine_disc_eq {Γ : Type*} [Group Γ] {Ω : Type*} (ρ : Γ →* Equiv.Perm Ω)
    (a b c e : Γ) (F G : Ω → ℂ) :
    (fun x (N : ℕ) => (N : ℂ)⁻¹ * ∑ n ∈ range N, F (ρ (a * b^n) x) * G (ρ (c * e^n) x)) =
      disc (ρ b) (ρ e) (F ∘ ρ a) (G ∘ ρ c) := by
  funext x N
  simp only [disc, Function.comp_apply, map_mul, map_pow, Equiv.Perm.mul_apply]

/-- Conditional convergence for affine sequences with a nilpotent pair of slopes. -/
theorem affine_discrete_limit {Γ : Type*} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : DiscreteLimit.{u})
    (ρ : Γ →* Equiv.Perm Ω) (hρ : ∀ a, Preserves μ (ρ a))
    {d : ℕ} {a b c e : Γ} (hd : ClassLE d {b,e})
    {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ}
    (hF : MemLp F p μ) (hG : MemLp G q μ) :
    ConvergesAE μ (fun x (N : ℕ) => (N : ℂ)⁻¹ * ∑ n ∈ range N,
      F (ρ (a * b^n) x) * G (ρ (c * e^n) x)) := by
  have hd' : ClassLE d {ρ b, ρ e} := by simpa only [Set.image_insert_eq, Set.image_singleton] using hd.map ρ
  rw [affine_disc_eq]
  exact h d Ω μ (ρ b) (ρ e) (hρ b) (hρ e) hd' p q hpq (F ∘ ρ a) (G ∘ ρ c)
    (hF.comp_measurePreserving (hρ a).1) (hG.comp_measurePreserving (hρ c).1)

theorem affine_discrete_jumps (h : DiscreteJumps.{u}) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {Γ : Type v} [Group Γ] (Ω : Type u) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Γ →* Equiv.Perm Ω),
      (∀ a, Preserves μ (ρ a)) → ∀ {a b c e : Γ}, ClassLE d {b,e} →
      ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G →
        JumpBound μ (fun x (N : ℕ) => (N : ℂ)⁻¹ * ∑ n ∈ range N,
          F (ρ (a * b^n) x) * G (ρ (c * e^n) x)) C δ := by
  obtain ⟨C, hC, hj⟩ := h d δ hδ
  refine ⟨C, hC, ?_⟩
  intro Γ _ Ω _ μ _ ρ hρ a b c e hd F G hF hG
  have hd' : ClassLE d {ρ b, ρ e} := by simpa only [Set.image_insert_eq, Set.image_singleton] using hd.map ρ
  have huF : UnitInput μ (F ∘ ρ a) := ⟨hF.1.comp_measurePreserving (hρ a).1,
    (hρ a).1.quasiMeasurePreserving.ae hF.2⟩
  have huG : UnitInput μ (G ∘ ρ c) := ⟨hG.1.comp_measurePreserving (hρ c).1,
    (hρ c).1.quasiMeasurePreserving.ae hG.2⟩
  rw [affine_disc_eq]
  exact hj Ω μ (ρ b) (ρ e) (hρ b) (hρ e) hd' _ _ huF huG

end NilpotentActions
end

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace NilpotentActions

variable {Ω : Type u}

def discFromOne (U V : Equiv.Perm Ω) (F G : Ω → ℂ) (x : Ω) (n : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i ∈ range n, F ((U^(i+1)) x) * G ((V^(i+1)) x)

theorem discFromOne_eq (U V : Equiv.Perm Ω) (F G : Ω → ℂ) :
    discFromOne U V F G = disc U V (F ∘ U) (G ∘ V) := by
  funext x n
  unfold discFromOne disc
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ', pow_succ']
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem UnitInput.comp_preserving {f : Ω → ℂ} {U : Ω → Ω}
    (hf : UnitInput μ f) (hU : MeasurePreserving U μ μ) : UnitInput μ (f ∘ U) :=
  ⟨hf.1.comp_quasiMeasurePreserving hU.quasiMeasurePreserving,
    hU.quasiMeasurePreserving.ae hf.2⟩

theorem discreteFromOne_jumps (h : DiscreteJumps.{u}) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm Ω), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (discFromOne U V F G) C δ := by
  obtain ⟨C, hC, hb⟩ := h d δ hδ
  refine ⟨C, hC, ?_⟩
  intro X _ ν _ U V hU hV hd F G hF hG
  rw [discFromOne_eq]
  exact hb X ν U V hU hV hd _ _ (hF.comp_preserving hU.1) (hG.comp_preserving hV.1)

theorem discreteFromOne_limit (h : DiscreteLimit.{u}) {d : ℕ} {U V : Equiv.Perm Ω}
    (hU : Preserves μ U) (hV : Preserves μ V) (hd : ClassLE d {U,V})
    {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ}
    (hF : MemLp F p μ) (hG : MemLp G q μ) : ConvergesAE μ (discFromOne U V F G) := by
  rw [discFromOne_eq]
  exact h d Ω μ U V hU hV hd p q hpq _ _
    (hF.comp_measurePreserving hU.1) (hG.comp_measurePreserving hV.1)

omit [IsProbabilityMeasure μ] in
theorem disc_integer_samples (T S : Flow μ) (F G : Ω → ℂ) (x : Ω) (n : ℕ) :
    disc (T.act 1) (S.act 1) F G x n =
      (n : ℂ)⁻¹ * ∑ i ∈ range n, F (T.act i x) * G (S.act i x) := by
  simp only [disc, ← T.act_nat_mul, ← S.act_nat_mul, mul_one]

theorem integer_samples_limit (h : DiscreteLimit.{u}) {d : ℕ} (T S : Flow μ)
    (hd : ClassLE d (Set.range T.act ∪ Set.range S.act))
    {p q : ℝ≥0∞} (hpq : Admissible p q) {F G : Ω → ℂ}
    (hF : MemLp F p μ) (hG : MemLp G q μ) :
    ConvergesAE μ (fun x (n : ℕ) => (n : ℂ)⁻¹ * ∑ i ∈ range n, F (T.act i x) * G (S.act i x)) := by
  simp_rw [← disc_integer_samples]
  exact h d Ω μ (T.act 1) (S.act 1) (T.mp 1) (S.mp 1) (flow_sample_class hd 1) p q hpq F G hF hG

theorem integer_samples_jumps (h : DiscreteJumps.{u}) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T S : Flow μ), ClassLE d (Set.range T.act ∪ Set.range S.act) →
      ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G →
        JumpBound μ (fun x (n : ℕ) => (n : ℂ)⁻¹ *
          ∑ i ∈ range n, F (T.act i x) * G (S.act i x)) C δ := by
  obtain ⟨C, hC, hb⟩ := h d δ hδ
  refine ⟨C, hC, ?_⟩
  intro X _ ν _ T S hd F G hF hG
  simp_rw [← disc_integer_samples]
  exact hb X ν (T.act 1) (S.act 1) (T.mp 1) (S.mp 1) (flow_sample_class hd 1) F G hF hG

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NilpotentActions

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev CircleState := AddCircle (1 : ℝ)
abbrev circleProbability : Measure CircleState := AddCircle.haarAddCircle

def circleTranslation (a : CircleState) : Equiv.Perm CircleState where
  toFun x := a+x
  invFun x := -a+x
  left_inv x := by simp [← add_assoc]
  right_inv x := by simp [← add_assoc]

/-- Real times act by translation on the circle, with period one. -/
def circleFlow : Flow circleProbability where
  act t := circleTranslation (t : CircleState)
  zero := by ext x; simp [circleTranslation]
  add s t := by ext x; simp [circleTranslation, add_assoc]
  joint := by
    change Measurable (fun p : ℝ × CircleState => (p.1 : CircleState) + p.2)
    exact ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst |>.add continuous_snd).measurable
  mp t := ⟨measurePreserving_add_left circleProbability (t : CircleState),
    measurePreserving_add_left circleProbability (-(t : CircleState))⟩

def identityCircleFlow : Flow circleProbability where
  act _ := 1
  zero := rfl
  add _ _ := by simp
  joint := measurable_snd
  mp _ := ⟨MeasurePreserving.id _, MeasurePreserving.id _⟩

def circleObservable : CircleState → ℂ := fourier (T := (1 : ℝ)) 1

private theorem circleObservable_coe (t : ℝ) : circleObservable (t : CircleState) = phase t := by
  rw [circleObservable, fourier_coe_apply, phase]
  congr 1
  push_cast
  ring

private theorem circleObservable_add (a b : CircleState) :
    circleObservable (a+b) = circleObservable a * circleObservable b := by
  simp [circleObservable, AddCircle.toCircle_add, Circle.coe_mul]

private theorem circleObservable_norm (x : CircleState) : ‖circleObservable x‖ = 1 := by
  rw [circleObservable, fourier_one, Circle.norm_coe]

theorem circle_discrete_constant (x : CircleState) {n : ℕ} (hn : 0 < n) :
    disc (circleFlow.act 1) (identityCircleFlow.act 1) circleObservable (fun _ => 1) x n =
      circleObservable x := by
  have hact : circleFlow.act 1 = 1 := by
    ext y
    change ((1 : ℝ) : CircleState) + y = y
    rw [AddCircle.coe_period, zero_add]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [disc, hact, hn']

theorem circle_continuous_norm_le (x : CircleState) {R : ℝ} (hR : 0 < R) :
    ‖cont circleFlow identityCircleFlow circleObservable (fun _ => 1) x R‖ ≤ 1/(Real.pi*R) := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  have hphase (s : ℝ) : phase s = Complex.exp (ω * s) := by
    unfold phase
    congr 1
    dsimp [ω]
    push_cast
    ring
  have heval (t : ℝ) : circleObservable (circleFlow.act t x) * 1 = phase t * circleObservable x := by
    change circleObservable ((t : CircleState) + x) * 1 = _
    rw [mul_one, circleObservable_add, circleObservable_coe]
  have hInt : (∫ t in Icc 0 R, phase t) = (phase R - 1) / ω := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]
    simp_rw [hphase, integral_exp_mul_complex hω, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hnormω : ‖ω‖ = 2 * Real.pi := by
    norm_num [ω, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  unfold cont
  simp_rw [heval, integral_mul_const, hInt, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hR.le, circleObservable_norm, mul_one, norm_div, hnormω]
  have hb : ‖phase R - 1‖ ≤ 2 := by simpa [norm_phase, one_add_one_eq_two] using norm_sub_le (phase R) 1
  calc
    _ ≤ R⁻¹ * (2 / (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp

theorem circle_continuous_tendsto (x : CircleState) :
    Tendsto (cont circleFlow identityCircleFlow circleObservable (fun _ => 1) x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : Tendsto (fun R : ℝ => 1/(Real.pi*R)) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => Real.pi * R) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr tendsto_id
    rw [show (fun R : ℝ => 1 / (Real.pi * R)) =
        (fun r : ℝ => r⁻¹) ∘ (fun R : ℝ => Real.pi * R) by
      funext R
      simp only [Function.comp_apply, one_div]]
    exact tendsto_inv_atTop_zero.comp h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact circle_continuous_norm_le x hR

end NilpotentActions
end
