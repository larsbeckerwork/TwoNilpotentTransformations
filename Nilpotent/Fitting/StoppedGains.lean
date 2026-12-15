module

public import Nilpotent.Fitting.ObservationHistories
public import Nilpotent.Geometry.PolynomialBoundary

/-!
# Stopped gains
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

/-- The design includes the fixed physical characters. Both the design
and data can depend on the selected list. -/
structure FrozenFit (X V : Type*) [Fintype X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] where
  design : V →L[ℂ] EuclideanSpace ℂ X
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  data : EuclideanSpace ℂ X

namespace GradedModel.HistoryScheme

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α V : Type*} [Fintype X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (S : M.HistoryScheme X α)

def lagParent (k n : ℕ) : S.Record k (n+1) → S.Record k n :=
  historyLagParent S.horizontal S.origin (S.time k) S.m₀ k n

theorem lagRefines (k n : ℕ) :
    HistoryRefines (S.experiment k n) (S.experiment k (n+1)) (S.lagParent k n) :=
  history_lag_refines S.center S.horizontal S.origin (S.time k) S.m₀ k n

def energy (k n : ℕ) (w : S.Record k n) (a : FrozenFit X V) :=
  historyEnergy (S.experiment k n) w a.design a.penalty a.data

def lagGain (k n : ℕ) (w : S.Record k n) (a : FrozenFit X V) :=
  historyGain (S.experiment k n) (S.experiment k (n+1)) (S.lagParent k n)
    w a.design a.penalty a.data

theorem lagGain_nonneg (k n : ℕ) (w : S.Record k n) (a : FrozenFit X V) :
    0 ≤ S.lagGain k n w a :=
  history_gain_nonneg (S.lagRefines k n) w a.design a.penalty_nonneg a.data

/-- The last retained level can be shortened for divisibility by 2^j.
No step or additional test interval is required past that level. -/
structure Segment where
  last : ℕ
  ratio : ℕ
  ratio_ge : 2 ≤ ratio
  even : 2 ∣ ratio
  step : ∀ k < last, S.time (k+1) = S.time k / ratio

namespace Segment

variable {S} (T : S.Segment)

def Retains (j : ℕ) : Prop := ∀ k ≤ T.last, ∃ a : ℕ, S.time k = 2^j * (a : ℝ)

omit [Fintype X] in
theorem time_le (k : ℕ) (hk : k ≤ T.last) : S.time k ≤ S.time 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [T.step k hk]
    have hr : 1 ≤ (T.ratio : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) T.ratio_ge)
    exact (div_le_self (zero_le_one.trans (S.ht _)) hr).trans (ih (by omega))

theorem exists_spaceParent (k n : ℕ) (hk : k < T.last) :
    ∃ q : S.Record (k+1) n → S.Record k (n+1),
      HistoryRefines (S.experiment k (n+1)) (S.experiment (k+1) n) q ∧
      ∀ w, (q w).2 = historyRestrict (historyIndices_space k n) w.2 := by
  obtain ⟨_,q,_,hq,_,_,h⟩ := S.refines k n T.ratio_ge T.even (T.step k hk)
  exact ⟨q,hq,h⟩

def spaceParent (k n : ℕ) (hk : k < T.last) : S.Record (k+1) n → S.Record k (n+1) :=
  (T.exists_spaceParent k n hk).choose

theorem spaceRefines (k n : ℕ) (hk : k < T.last) :
    HistoryRefines (S.experiment k (n+1)) (S.experiment (k+1) n) (T.spaceParent k n hk) :=
  (T.exists_spaceParent k n hk).choose_spec.1

def spatialGain (k n : ℕ) (hk : k < T.last) (w : S.Record k n) (a : FrozenFit X V) :=
  historyGain (S.experiment k n) (S.experiment (k+1) n)
    (S.lagParent k n ∘ T.spaceParent k n hk) w a.design a.penalty a.data

/-- g at one column, with the parent list used throughout the refinement.
The origin of a target window does not enter the observation or the data. -/
def frozenGain (a : ℕ → List α → FrozenFit X V) (k n : ℕ) (w : S.Record k n) :=
  let b := a k (S.assignedList w)
  if h : k < T.last then T.spatialGain k n h w b else S.lagGain k n w b

theorem frozen_terminal (a : ℕ → List α → FrozenFit X V) (n : ℕ) (w : S.Record T.last n) :
    T.frozenGain a T.last n w =
      S.lagGain T.last n w (a T.last (S.assignedList w)) := by
  simp [frozenGain]

/-- At each parent the one-step lag
gain is bounded by the gain to the next spatial level, with equality by
definition at the terminal level. The comparison holds for any segment. -/
theorem frozen_gain (a : ℕ → List α → FrozenFit X V) (k n : ℕ) (w : S.Record k n) :
    0 ≤ S.lagGain k n w (a k (S.assignedList w)) ∧
      S.lagGain k n w (a k (S.assignedList w)) ≤ T.frozenGain a k n w := by
  refine ⟨S.lagGain_nonneg _ _ _ _,?_⟩
  unfold frozenGain
  dsimp only
  split
  · rename_i hk
    let b := a k (S.assignedList w)
    exact (history_gain_mono (S.lagRefines k n) (T.spaceRefines k n hk)
      w b.design b.penalty_nonneg b.data).2
  · exact le_rfl

theorem frozenGain_nonneg (a : ℕ → List α → FrozenFit X V) (k n : ℕ) (w : S.Record k n) :
    0 ≤ T.frozenGain a k n w :=
  (T.frozen_gain a k n w).1.trans (T.frozen_gain a k n w).2

theorem frozenGain_empty (a : ℕ → List α → FrozenFit X V) (k n : ℕ) (w : S.Record k n)
    (hw : (S.experiment k n).compatible w = ∅) : T.frozenGain a k n w = 0 := by
  let b := a k (S.assignedList w)
  unfold frozenGain
  dsimp only
  split
  · rename_i hk
    exact history_gain_empty ((S.lagRefines k n).trans (T.spaceRefines k n hk))
      w hw b.design b.penalty b.data
  · exact history_gain_empty (S.lagRefines k n) w hw b.design b.penalty b.data

theorem frozenGain_weight_zero (a : ℕ → List α → FrozenFit X V) (k n : ℕ) (w : S.Record k n)
    (hw : (S.experiment k n).weight w = 0) : T.frozenGain a k n w = 0 := by
  let b := a k (S.assignedList w)
  unfold frozenGain
  dsimp only
  split
  · rename_i hk
    exact history_gain_weight_zero ((S.lagRefines k n).trans (T.spaceRefines k n hk))
      w hw b.design b.penalty b.data
  · exact history_gain_weight_zero (S.lagRefines k n) w hw b.design b.penalty b.data

end Segment

variable {Z : Type*} [Fintype Z]

/-- G at one spatial level and one shifted lag, summed over columns and
the histories associated with each column. -/
def frozenTotal (S : Z → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
    (a : Z → ℕ → List α → FrozenFit X V) (k n : ℕ) : ℝ :=
  ∑ z, ∑ w : (S z).Record k n, (T z).frozenGain (a z) k n w

theorem frozenTotal_nonneg (S : Z → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
    (a : Z → ℕ → List α → FrozenFit X V) (k n : ℕ) :
    0 ≤ frozenTotal S T a k n :=
  sum_nonneg fun z _ => sum_nonneg fun w _ => (T z).frozenGain_nonneg (a z) k n w

theorem frozenTotal_lag_le (S : Z → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
    (a : Z → ℕ → List α → FrozenFit X V) (k n : ℕ) :
    (∑ z, ∑ w : (S z).Record k n,
      (S z).lagGain k n w (a z k ((S z).assignedList w))) ≤ frozenTotal S T a k n :=
  sum_le_sum fun z _ => sum_le_sum fun w _ => ((T z).frozen_gain (a z) k n w).2

theorem frozenTotal_terminal (S : Z → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
    (a : Z → ℕ → List α → FrozenFit X V) (k n : ℕ) (hlast : ∀ z, (T z).last = k) :
    frozenTotal S T a k n = ∑ z, ∑ w : (S z).Record k n,
      (S z).lagGain k n w (a z k ((S z).assignedList w)) := by
  refine sum_congr rfl fun z _ => ?_
  rw [← hlast z]
  exact sum_congr rfl fun w _ => (T z).frozen_terminal (a z) n w

end GradedModel.HistoryScheme
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Transfer

variable {Ω Ψ : Type*} [Fintype Ψ]

def historyTransfer (p : Ψ → Ω) (f : Ψ → ℝ) (w : Ω) : ℝ :=
  ∑ v ∈ univ.filter (fun v => p v = w), f v

theorem historyTransfer_sum (p : Ψ → Ω) (f : Ψ → ℝ) (T : Finset Ω) :
    (∑ w ∈ T, historyTransfer p f w) = ∑ v ∈ univ.filter (fun v => p v ∈ T), f v :=
  sum_fiberwise_eq_sum_filter _ _ _ _

end Transfer

namespace GradedModel.HistoryScheme

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws]
    {X α C : Type*} [Fintype X] (S : M.HistoryScheme X α)

/-- The subcell with label j consists of the rows of target whose
cell value is j. Values of cell outside target are immaterial. -/
structure StopTree (k : ℕ) (C : Type*) where
  target : Finset X
  cell : X → C
  roots : Finset (S.Record k 0)

namespace StopTree

variable {S} {k : ℕ} (B : S.StopTree k C)

def Covers : Prop :=
  ∀ w ∈ B.roots, B.target ⊆ (S.experiment k 0).compatible w

def Inside (n : ℕ) (w : S.Record k n) : Prop :=
  ∃ j, ∀ x ∈ (S.experiment k n).compatible w, x ∈ B.target ∧ B.cell x = j

/-- A zero-weight formal record has no support. It is stopped immediately. -/
def Active (n : ℕ) (w : S.Record k n) : Prop :=
  0 < (S.experiment k n).weight w ∧
  (∃ x ∈ (S.experiment k n).compatible w, x ∈ B.target) ∧ ¬B.Inside n w

def reached : ∀ n : ℕ, Finset (S.Record k n)
  | 0 => B.roots
  | n+1 => univ.filter (fun v => S.lagParent k n v ∈
      (reached n).filter (B.Active n))

def splitting (n : ℕ) := (B.reached n).filter (B.Active n)
def terminal (n : ℕ) := (B.reached n).filter (fun w => ¬ B.Active n w)
def StopBy (N : ℕ) : Prop := ∀ w, ¬ B.Active N w

theorem reached_succ (n : ℕ) :
    B.reached (n+1) = univ.filter (fun v => S.lagParent k n v ∈ B.splitting n) := by
  rw [reached]
  rfl

theorem parent_mem {n : ℕ} {v : S.Record k (n+1)} (hv : v ∈ B.reached (n+1)) :
    S.lagParent k n v ∈ B.splitting n := by
  rw [B.reached_succ] at hv
  simpa only [mem_filter,mem_univ,true_and] using hv

theorem root_contains (n : ℕ) (w : S.Record k n) (hw : w ∈ B.reached n)
    (hpos : 0 < (S.experiment k n).weight w) :
    ∃ u ∈ B.roots, 0 < (S.experiment k 0).weight u ∧
      (S.experiment k n).compatible w ⊆ (S.experiment k 0).compatible u := by
  induction n with
  | zero =>
    rw [reached] at hw
    exact ⟨w,hw,hpos,Subset.rfl⟩
  | succ n ih =>
    obtain ⟨hp,hact⟩ := mem_filter.mp (B.parent_mem hw)
    obtain ⟨u,hu,hpos',hsub⟩ := ih _ hp hact.1
    exact ⟨u,hu,hpos',((S.lagRefines k n).subset w).trans hsub⟩

theorem terminal_cases {n : ℕ} {w : S.Record k n} (hw : w ∈ B.terminal n) :
    (S.experiment k n).weight w = 0 ∨
    Disjoint ((S.experiment k n).compatible w) B.target ∨ B.Inside n w := by
  by_cases hp : 0 < (S.experiment k n).weight w
  · right
    by_cases h : B.Inside n w
    · exact Or.inr h
    exact Or.inl (Finset.disjoint_left.mpr fun x hx hx' =>
      (mem_filter.mp hw).2 ⟨hp,⟨x,hx,hx'⟩,h⟩)
  exact Or.inl (le_antisymm (le_of_not_gt hp) ((S.experiment k n).nonneg w))

def change (f : ∀ n, S.Record k n → ℝ) (n : ℕ) (w : S.Record k n) :=
  historyTransfer (S.lagParent k n) (f (n+1)) w - f n w

theorem telescope_step (f : ∀ n, S.Record k n → ℝ) (n : ℕ) :
    (∑ w ∈ B.splitting n, change f n w) + (∑ w ∈ B.reached n, f n w) =
      (∑ v ∈ B.reached (n+1), f (n+1) v) + ∑ w ∈ B.terminal n, f n w := by
  have h : (∑ w ∈ B.splitting n, f n w) + (∑ w ∈ B.terminal n, f n w) =
      ∑ w ∈ B.reached n, f n w := sum_filter_add_sum_filter_not _ _ _
  unfold change
  rw [sum_sub_distrib,historyTransfer_sum,B.reached_succ,← h]
  ring

/-- At arbitrary final depth N the last term includes the still active
observations. A stopped observation appears only at its first stopping lag. -/
theorem telescope (f : ∀ n, S.Record k n → ℝ) (N : ℕ) :
    (∑ n ∈ range N, ∑ w ∈ B.splitting n, change f n w) +
      (∑ w ∈ B.roots, f 0 w) =
    (∑ n ∈ range N, ∑ w ∈ B.terminal n, f n w) +
      ∑ w ∈ B.reached N, f N w := by
  induction N with
  | zero => simp [reached]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih,B.telescope_step f n]

theorem stopped_telescope (f : ∀ n, S.Record k n → ℝ) {N : ℕ} (hN : B.StopBy N) :
    (∑ n ∈ range N, ∑ w ∈ B.splitting n, change f n w) +
      (∑ w ∈ B.roots, f 0 w) =
      ∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, f n w := by
  have hh : B.terminal N = B.reached N := filter_true_of_mem fun w _ => hN w
  rw [B.telescope f N,sum_range_succ,hh]

/-- Stopping conserves mass for each row individually, even for a single root. -/
theorem stopped_density {N : ℕ} (hN : B.StopBy N) (x : X) :
    (∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, (S.experiment k n).density w x) =
      ∑ w ∈ B.roots, (S.experiment k 0).density w x := by
  let f (n : ℕ) (w : S.Record k n) := (S.experiment k n).density w x
  have he (n) (w) : change f n w = 0 :=
    sub_eq_zero.mpr ((S.lagRefines k n).push w x)
  simpa only [he,sum_const_zero,zero_add] using (B.stopped_telescope f hN).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem stopped_energy {N : ℕ} (hN : B.StopBy N) (a : FrozenFit X V) :
    (∑ n ∈ range N, ∑ w ∈ B.splitting n, S.lagGain k n w a) +
      (∑ w ∈ B.roots, S.energy k 0 w a) =
      ∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, S.energy k n w a :=
  B.stopped_telescope (fun n w => S.energy k n w a) hN

theorem active_gain_le (T : S.Segment) (a : ℕ → List α → FrozenFit X V) (N : ℕ) :
    (∑ n ∈ range N, ∑ w ∈ B.splitting n, S.lagGain k n w (a k (S.assignedList w))) ≤
    ∑ n ∈ range N, ∑ w ∈ univ.filter (B.Active n), T.frozenGain a k n w := by
  refine sum_le_sum fun n _ => ?_
  refine (sum_le_sum fun w _ => (T.frozen_gain a k n w).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩)
    (fun w _ _ => T.frozenGain_nonneg a k n w)

end StopTree
end GradedModel.HistoryScheme
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def historyRealRow (r : M.IncidenceRow) : M.HistoryRow :=
  ((r.1 : ℝ), M.verticalCoefficientHom (Int.castRingHom ℝ) r.2)

theorem historyPoint_integral (first : Bool) (c : ℤ) (r : M.IncidenceRow) :
    M.historyPoint first c (M.historyRealRow r) =
      M.matrixPoint (if first then .P else .S) (r,c) := by
  cases first
  · change M.xAxis (-(r.1 : ℝ)-c)*M.yAxis (r.1 : ℝ)*M.latticeReal r.2.val =
      M.latticeReal (M.xAxis (-r.1-c)*M.yAxis r.1*r.2.val)
    rw [M.latticeReal_mul,M.latticeReal_mul]
    unfold latticeReal
    rw [M.coeffMap_coordinateAxis,M.coeffMap_coordinateAxis]
    simp
  · change M.yAxis (-(r.1 : ℝ)-c)*M.xAxis (r.1 : ℝ)*M.latticeReal r.2.val =
      M.latticeReal (M.yAxis (-r.1-c)*M.xAxis r.1*r.2.val)
    rw [M.latticeReal_mul,M.latticeReal_mul]
    unfold latticeReal
    rw [M.coeffMap_coordinateAxis,M.coeffMap_coordinateAxis]
    simp

namespace HistoryScheme

variable {M} {X α C V : Type*} (S : M.HistoryScheme X α)

def Separated (k : ℕ) : Prop := ∀ x y, x ≠ y → 1 ≤ S.dist k x y

theorem separated_integral (e : X ↪ M.IncidenceRow)
    (h : ∀ x, S.rows x = M.historyRealRow (e x)) (k : ℕ) : S.Separated k := by
  intro x y hne
  rw [dist,h x,h y,M.historyPoint_integral,M.historyPoint_integral,
    matrixPoint,matrixPoint,M.gaugeDist_latticeReal]
  apply M.one_le_latticeGauge_of_ne_one
  intro he
  have hxy := (M.productTilePoint _).injective (mul_inv_eq_one.mp he)
  exact hne (e.injective (congrArg Prod.fst hxy))

variable [Fintype X]

theorem compatible_unique (k n : ℕ) (hsep : S.Separated k)
    (hsmall : 2*M.gaugeConstant*S.radius (k,n) < 1)
    (w : S.Record k n) (hw : 0 < (S.experiment k n).weight w)
    {x y : X} (hx : x ∈ (S.experiment k n).compatible w)
    (hy : y ∈ (S.experiment k n).compatible w) : x = y := by
  by_contra he
  exact hsmall.not_ge ((hsep x y he).trans (S.compatible_diameter w hw hx hy))

/-- One terminal depth for every lag tree on a retained spatial level.
Only the coarsest scale, model and initial lag enter the choice. -/
theorem stopping_depth (T : S.Segment) :
    ∃ N : ℕ, ∀ k ≤ T.last, S.Separated k → ∀ {C : Type*} (B : S.StopTree k C), B.StopBy N := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have ht := zero_lt_one.trans_le (S.ht 0)
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one
    (div_pos zero_lt_one (show 0 < 2*M.gaugeConstant*S.time 0 by positivity))
    (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨p+S.m₀,?_⟩
  intro k hk hsep C B w hw
  have hs : 2*M.gaugeConstant*S.radius (k,p+S.m₀) < 1 := by
    rw [radius,Nat.cast_add,add_sub_cancel_right,zpow_neg,zpow_natCast,← inv_pow,← one_div]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (T.time_le k hk) (by positivity)) (by positivity)) ?_
    rw [← mul_assoc,mul_comm (2*M.gaugeConstant) _,mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp hp
  obtain ⟨hpos,⟨x,hx,hD⟩,hactive⟩ := hw
  apply hactive
  refine ⟨B.cell x,fun y hy => ?_⟩
  rw [S.compatible_unique k _ hsep hs w hpos hy hx]
  exact ⟨hD,rfl⟩

theorem stopping_depth_integral (T : S.Segment) (e : X ↪ M.IncidenceRow)
    (h : ∀ x, S.rows x = M.historyRealRow (e x)) :
    ∃ N : ℕ, ∀ k ≤ T.last, ∀ {C : Type*} (B : S.StopTree k C), B.StopBy N := by
  obtain ⟨N,hN⟩ := S.stopping_depth T
  refine ⟨N,?_⟩
  intro k hk C B
  exact hN k hk (S.separated_integral e h k) B

/-- Select the entire set of initial histories covering D. -/
def coveringTree (k : ℕ) (D : Finset X) (cell : X → C) : S.StopTree k C where
  target := D
  cell := cell
  roots := univ.filter (fun w => D ⊆ (S.experiment k 0).compatible w)

theorem coveringTree_covers (k : ℕ) (D : Finset X) (cell : X → C) :
    (S.coveringTree k D cell).Covers := by
  intro w hw
  exact (mem_filter.mp hw).2

omit [Fintype X] in
theorem coveringTree_mass [M.AxisLaws]
    (A : ℝ) {L : ℝ} (hL : 1 ≤ L) (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ m₀ : ℕ, ∀ {Y β Γ : Type*} [Fintype Y] (S : M.HistoryScheme Y β), S.m₀ = m₀ →
      ∀ k : ℕ, S.Coherent L k → ∀ D : Finset Y, D.Nonempty → Window M S k A D →
      ∀ cell : Y → Γ, (1/2 : ℝ) ≤ ∑ w ∈ (S.coveringTree k D cell).roots,
        (S.experiment k 0).weight w := by
  obtain ⟨m₀,h⟩ := M.history_common A hL hRatio
  refine ⟨m₀,?_⟩
  intro Y β Γ _ S hm k hc D hD hw cell
  exact h S hm k hc D hD hw

/-- Enough room for a selector near any descendant of a covering root.
This enlargement is fixed before the subdivision. -/
def selectionRadius := M.gaugeConstant *
  (M.gaugeConstant*(1+2^S.m₀) + 2*M.gaugeConstant*2^S.m₀)

def Good (k : ℕ) (D : Finset X) (f : List α) : Prop :=
  ∀ x ∈ D, ∀ p : M.Point ℤ, M.horizontalSum p = -S.endpoint k →
    M.gaugeDist (M.latticeReal p) (M.historyPoint S.first (S.endpoint k) (S.rows x)) ≤
      S.selectionRadius*S.time k →
    S.physical k (M.digitAddress (S.level k) p) = f

namespace StopTree

variable {S} {k : ℕ} (B : S.StopTree k C) {f : List α}

/-- Even a terminal child disjoint from the target inherits its root list
when it has positive mass and a compatible row. Only the last center
enters this estimate. -/
theorem reached_list (hc : B.Covers) (hD : B.target.Nonempty) (hg : S.Good k B.target f)
    {n : ℕ} {w : S.Record k n} (hw : w ∈ B.reached n)
    (hpos : 0 < (S.experiment k n).weight w)
    (hne : ((S.experiment k n).compatible w).Nonempty) :
    S.assignedList w = f := by
  obtain ⟨u,hu,hpos',hsub⟩ := B.root_contains n w hw hpos
  obtain ⟨x,hx⟩ := hD
  obtain ⟨y,hy⟩ := hne
  obtain ⟨z,hz⟩ := S.last_center w hpos
  obtain ⟨_,hlist,hnear⟩ := hz y hy
  rw [hlist]
  refine hg x hx _ (M.centerSelector_spec _ _ _).1 ?_
  have hdiam := S.compatible_diameter u hpos' (hsub hy) (hc u hu hx)
  have hrad : S.radius (k,0) = (2 : ℝ)^S.m₀*S.time k := by
    simp [radius]
  rw [hrad] at hdiam
  refine (M.gaugeDist_triangle _ (M.historyPoint S.first (S.endpoint k) (S.rows y)) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hnear hdiam)
    (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq ?_
  unfold selectionRadius
  ring

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem reached_energy (hc : B.Covers) (hD : B.target.Nonempty) (hg : S.Good k B.target f)
    (a : ℕ → List α → FrozenFit X V) {n : ℕ} {w : S.Record k n} (hw : w ∈ B.reached n) :
    S.energy k n w (a k (S.assignedList w)) = S.energy k n w (a k f) := by
  rcases ((S.experiment k n).compatible w).eq_empty_or_nonempty with he | he
  · unfold energy
    rw [historyEnergy_empty _ w he,historyEnergy_empty _ w he]
  rcases ((S.experiment k n).nonneg w).eq_or_lt with hz | hp
  · have hz' (x) : (S.experiment k n).density w x = 0 := by
      simp [HistoryExperiment.density,hz.symm]
    unfold energy
    rw [historyEnergy_zero_density _ w hz',historyEnergy_zero_density _ w hz']
  rw [B.reached_list hc hD hg hw hp he]

/-- Sum the actual parent-list gains over
the splitting histories. The terminal objective uses the original fit,
including on children disjoint from the target. -/
theorem stopped_gain (hc : B.Covers) (hD : B.target.Nonempty) (hg : S.Good k B.target f)
    (a : ℕ → List α → FrozenFit X V) {N : ℕ} (hN : B.StopBy N) :
    (∑ n ∈ range N, ∑ w ∈ B.splitting n, S.lagGain k n w (a k (S.assignedList w))) +
      (∑ w ∈ B.roots, S.energy k 0 w (a k f)) =
      ∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, S.energy k n w (a k f) := by
  rw [← B.stopped_energy hN (a k f)]
  refine congrArg (· + _) (sum_congr rfl fun n _ => sum_congr rfl fun w hw => ?_)
  obtain ⟨hr,hpos,⟨x,hx,_⟩,_⟩ := mem_filter.mp hw
  rw [B.reached_list hc hD hg hr hpos ⟨x,hx⟩]

/-- Dropping the root condition on the right counts each parent once.
The target intersection and subcell crossing tests remain in force. -/
theorem stopped_gain_le (hc : B.Covers) (hD : B.target.Nonempty) (hg : S.Good k B.target f)
    (T : S.Segment) (a : ℕ → List α → FrozenFit X V) {N : ℕ} (hN : B.StopBy N) :
    (∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, S.energy k n w (a k f)) -
      (∑ w ∈ B.roots, S.energy k 0 w (a k f)) ≤
    ∑ n ∈ range N, ∑ w ∈ univ.filter (B.Active n), T.frozenGain a k n w := by
  rw [← B.stopped_gain hc hD hg a hN,add_sub_cancel_right]
  exact B.active_gain_le T a N

end StopTree
end HistoryScheme
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev OriginSpace := M.verticalIndices → ℝ

def originTranslate (u : M.Vertical (R := ℝ)) (ξ : M.OriginSpace) : M.OriginSpace :=
  M.verticalRealCoordinates.symm (u * (M.verticalRealCoordinates ξ)⁻¹)

theorem originTranslate_preserves (u : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    MeasurePreserving (M.originTranslate u) volume volume := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  have hn (ξ : M.OriginSpace) : M.verticalRealCoordinates (-ξ) =
      (M.verticalRealCoordinates ξ)⁻¹ := by
    apply M.verticalRealCoordinates.symm.injective
    rw [Equiv.symm_apply_apply]
    exact congrArg Neg.neg (M.verticalRealCoordinates.symm_apply_apply ξ).symm
  have he : M.originTranslate u = M.centerVerticalMap u.val 1 ∘ Neg.neg := by
    funext ξ i
    simp only [Function.comp_apply,centerVerticalMap,mul_one,hn]
    rfl
  rw [he]
  exact (M.centerVerticalMap_preserves u.val 1).comp (Measure.measurePreserving_neg _)

def historyVertical (first : Bool) (g : M.Point ℝ) : M.Vertical (R := ℝ) :=
  if first then (M.rowYX.symm g).2 else (M.rowXY.symm g).2

theorem historyVertical_mul (first : Bool) (g : M.Point ℝ) (u : M.Vertical (R := ℝ)) :
    M.historyVertical first (g*u.val) = M.historyVertical first g * u := by
  have he : M.horizontalHom (g*u.val) = M.horizontalHom g := by
    rw [map_mul,show M.horizontalHom u.val = 1 from u.property,mul_one]
  let sec (p : ℝ × ℝ) := if first then M.yAxis p.2*M.xAxis p.1 else M.xAxis p.1*M.yAxis p.2
  have hv (x : M.Point ℝ) : (M.historyVertical first x).val =
      (sec (M.horizontalHom x).toAdd)⁻¹ * x := by cases first <;> rfl
  apply Subtype.ext
  rw [Subgroup.coe_mul,hv,hv,he,mul_assoc]

private theorem historyAxis_neg (i : M.Index) (x : ℝ) :
    M.coordinateAxis i (-x) = (M.coordinateAxis i x)⁻¹ := by
  ext j
  change (if j = i then -x else 0) = -(if j = i then x else 0)
  split <;> simp

theorem historyVertical_chart (first : Bool) (g : M.Point ℝ) :
    (M.groupToRowChart first 0 g.coord).2.2 = (M.historyVertical first g).val.coord := by
  cases first
  · change (M.yAxis (-g.coord M.yIndex)*M.xAxis (-g.coord M.xIndex)*g).coord =
      ((M.xAxis (g.coord M.xIndex)*M.yAxis (g.coord M.yIndex))⁻¹ * g).coord
    unfold xAxis yAxis
    rw [mul_inv_rev,M.historyAxis_neg,M.historyAxis_neg]
  · change (M.xAxis (-g.coord M.xIndex)*M.yAxis (-g.coord M.yIndex)*g).coord =
      ((M.yAxis (g.coord M.yIndex)*M.xAxis (g.coord M.xIndex))⁻¹ * g).coord
    unfold xAxis yAxis
    rw [mul_inv_rev,M.historyAxis_neg,M.historyAxis_neg]

set_option maxHeartbeats 1000000 in
theorem historyVertical_close (first : Bool) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C ≥ (1 : ℝ), ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → ∀ g y : M.Point ℝ,
      M.gauge y ≤ A → M.gaugeDist g y ≤ A*ε → ∀ i : M.verticalIndices,
      |(M.historyVertical first g).val.coord i.val -
        (M.historyVertical first y).val.coord i.val| ≤ C*ε := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,hclose⟩ := M.gaugeDist_norm_small hA
  let R := C+A^d
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨_,K,hK⟩ := M.rowChart_lipschitz first R
  refine ⟨max 1 ((K : ℝ)*C),le_max_left _ _,?_⟩
  intro ε hε hε' g y hy hg i
  have hdist := hclose hε hε' g y hy hg
  have hy' : ‖y.coord‖ ≤ A^d := by
    simpa using M.gauge_norm_small hA zero_le_one le_rfl y (by simpa using hy)
  have hg' : ‖g.coord‖ ≤ R := (norm_le_norm_sub_add _ _).trans
    (add_le_add (hdist.trans (mul_le_of_le_one_right (zero_le_one.trans hC) hε')) hy')
  have hh := (hK 0 (by simpa)).2.dist_le_mul g.coord (mem_closedBall_zero_iff.mpr hg')
    y.coord (mem_closedBall_zero_iff.mpr
      (hy'.trans (le_add_of_nonneg_left (zero_le_one.trans hC))))
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def,Prod.snd_sub,Prod.norm_def,
    Prod.snd_sub,M.historyVertical_chart,M.historyVertical_chart] at hh
  have hv := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  refine ((norm_le_pi_norm _ i.val).trans hv).trans ?_
  refine (mul_le_mul_of_nonneg_left hdist K.coe_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε

namespace HistoryScheme

variable {M} {X α : Type*} (S : M.HistoryScheme X α)

/-- Coordinates at the translated anchor δ_t(ξ)g₀.
The slot records the fixed horizontal interval of the current family. -/
structure OriginChart (S : M.HistoryScheme X α) (k : ℕ) where
  slot : ℤ
  base : M.Point ℝ

namespace OriginChart

variable {S} {k : ℕ} (P : S.OriginChart k)

def normalized (x : X) :=
  M.dilate (S.time k)⁻¹ (M.historyPoint S.first (S.endpoint k) (S.rows x) * P.base⁻¹)

def point (x : X) (ξ : M.OriginSpace) :=
  P.normalized x * (M.verticalRealCoordinates ξ).val⁻¹

def vertical (x : X) (ξ : M.OriginSpace) :=
  M.originTranslate (M.historyVertical S.first (P.normalized x)) ξ

theorem vertical_point (x : X) (ξ : M.OriginSpace) :
    M.verticalRealCoordinates (P.vertical x ξ) = M.historyVertical S.first (P.point x ξ) := by
  rw [vertical,originTranslate,Equiv.apply_symm_apply,point,← Subgroup.coe_inv,
    M.historyVertical_mul]

theorem point_dist (x y : X) (ξ : M.OriginSpace) :
    M.gaugeDist (P.point x ξ) (P.point y ξ) = (S.time k)⁻¹*S.dist k x y := by
  have ht := zero_lt_one.trans_le (S.ht k)
  rw [point,point,M.gaugeDist_mul_right]
  let a (u : X) := M.historyPoint S.first (S.endpoint k) (S.rows u) * P.base⁻¹
  let H := M.dilationHom (S.time k)⁻¹
  change M.gauge (H (a x) * (H (a y))⁻¹) = _
  rw [← map_inv,← map_mul]
  change M.gauge (M.dilate (S.time k)⁻¹ _) = _
  rw [M.gauge_dilate (by positivity)]
  exact congrArg ((S.time k)⁻¹ * ·) (M.gaugeDist_mul_right _ _ P.base⁻¹)

end OriginChart
end HistoryScheme
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

def lagWidth (m₀ n : ℕ) := ((2 : ℝ)^(n-m₀))⁻¹

def lagFactor (m₀ n j : ℕ) := min 1 ((2 : ℝ)^j * lagWidth m₀ n)

theorem lagWidth_bounds (m₀ n : ℕ) : 0 < lagWidth m₀ n ∧ lagWidth m₀ n ≤ 1 :=
  ⟨by unfold lagWidth; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

theorem lagFactor_eq (m₀ n j : ℕ) :
    lagFactor m₀ n j = min 1 ((2 : ℝ)^((j : ℤ)-((n : ℤ)-m₀))) := by
  unfold lagFactor lagWidth
  by_cases h : m₀ ≤ n
  · rw [← Int.ofNat_sub h,zpow_sub₀ (by norm_num),zpow_natCast,zpow_natCast,div_eq_mul_inv]
  · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero,inv_one,mul_one,
      min_eq_left (one_le_pow₀ (by norm_num)),min_eq_left]
    exact one_le_zpow₀ (by norm_num) (by omega)

def originFace (B : ℝ) (j l : ℕ) := -B + l*(2*B/2^j)

def originSlot (B : ℝ) (j : ℕ) (x : ℝ) : Fin (2^j) :=
  Fin.ofNat _ ⌊(x+B)/(2*B/2^j)⌋₊

/-- The list of faces includes l = 0 and l = 2^j. -/
theorem originSlot_same {B : ℝ} (hB : 0 < B) (j : ℕ) {x y z r : ℝ}
    (hy : y ∈ Set.Ico (-B) B) (hxy : |x-y| ≤ r) (hzy : |z-y| ≤ r)
    (h : ∀ l ∈ range (2^j+1), z ∉ Set.Icc (originFace B j l-2*r) (originFace B j l+2*r)) :
    x ∈ Set.Ico (-B) B ∧ originSlot B j x = originSlot B j y := by
  let s := 2*B/2^j
  let l := ⌊(y+B)/s⌋₊
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨hy₀,hy₁⟩ := hy
  have hy' : 0 ≤ (y+B)/s := div_nonneg (by linarith) hs.le
  have hl : l < 2^j := by
    unfold l
    rw [Nat.floor_lt hy',div_lt_iff₀ hs,Nat.cast_pow,Nat.cast_ofNat]
    have he : 2^j*s = 2*B := by unfold s; field_simp
    linarith
  have hl₀ : (l : ℝ)*s ≤ y+B := (le_div_iff₀ hs).mp (Nat.floor_le hy')
  have hl₁ : y+B < ((l : ℝ)+1)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have h₀ := h l (mem_range.mpr (by omega))
  have h₁ := h (l+1) (mem_range.mpr (by omega))
  simp only [Set.mem_Icc,originFace,Nat.cast_add,Nat.cast_one] at h₀ h₁
  change ¬(-B+(l : ℝ)*s-2*r ≤ z ∧ z ≤ -B+(l : ℝ)*s+2*r) at h₀
  change ¬(-B+((l : ℝ)+1)*s-2*r ≤ z ∧ z ≤ -B+((l : ℝ)+1)*s+2*r) at h₁
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hxy
  obtain ⟨hz₀,hz₁⟩ := abs_le.mp hzy
  have hleft : (l : ℝ)*s ≤ x+B := by
    by_contra! he
    exact h₀ ⟨by linarith,by linarith⟩
  have hright : x+B < ((l : ℝ)+1)*s := by
    by_contra! he
    exact h₁ ⟨by linarith,by linarith⟩
  have hnn := mul_nonneg (Nat.cast_nonneg l (α := ℝ)) hs.le
  have hu : ((l : ℝ)+1)*s ≤ 2*B := by
    have he : (l : ℝ)+1 ≤ (2 : ℝ)^j := by exact_mod_cast hl
    exact (mul_le_mul_of_nonneg_right he hs.le).trans_eq (by unfold s; field_simp)
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  have he : ⌊(x+B)/s⌋₊ = l := (Nat.floor_eq_iff (div_nonneg (by linarith) hs.le)).mpr
    ⟨(le_div_iff₀ hs).mpr hleft,(div_lt_iff₀ hs).mpr hright⟩
  exact congrArg (Fin.ofNat (2^j)) he

variable {ι : Type*} [Fintype ι]

def originBox (R : ℝ) : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R

def originBand (R a r : ℝ) (i : ι) : Set (ι → ℝ) :=
  Set.pi Set.univ fun j => if j = i then Set.Icc (a-r) (a+r) else Set.Icc (-R) R

def originStrips (R B r : ℝ) (j : ℕ) : Set (ι → ℝ) :=
  ⋃ i : ι, ⋃ l ∈ range (2^j+1), originBand R (originFace B j l) r i

theorem originBox_volume {R : ℝ} (hR : 0 ≤ R) :
    volume (originBox R : Set (ι → ℝ)) = ENNReal.ofReal ((2*R)^Fintype.card ι) := by
  rw [originBox,volume_pi_pi]
  simp [Real.volume_Icc,sub_neg_eq_add,← two_mul,ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R)]

theorem originBand_volume {R r : ℝ} (hR : 0 ≤ R) (_hr : 0 ≤ r) (a : ℝ) (i : ι) :
    volume (originBand R a r i) = ENNReal.ofReal ((2*R)^(Fintype.card ι-1)*(2*r)) := by
  rw [originBand,volume_pi_pi,← prod_erase_mul _ _ (mem_univ i)]
  have he (j : ι) (hj : j ∈ univ.erase i) :
      volume (if j = i then Set.Icc (a-r) (a+r) else Set.Icc (-R) R) = ENNReal.ofReal (2*R) := by
    rw [ite_eq_right (mem_erase.mp hj).1,Real.volume_Icc,sub_neg_eq_add,two_mul]
  rw [prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ i),card_univ,ite_eq_left rfl,
    Real.volume_Icc,show a+r-(a-r) = 2*r by ring]
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]

theorem originStrips_volume {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (B : ℝ) (j : ℕ) :
    volume (originStrips R B r j : Set (ι → ℝ)) ≤
      ENNReal.ofReal (Fintype.card ι * ((2 : ℝ)^j+1)*((2*R)^(Fintype.card ι-1)*(2*r))) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (sum_le_sum fun i _ => measure_biUnion_finset_le _ _).trans ?_
  simp_rw [originBand_volume hR hr]
  simp only [sum_const,nsmul_eq_mul,card_range,card_univ]
  conv_rhs =>
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  push_cast
  exact le_of_eq (mul_assoc _ _ _).symm

def originStripCost (q : ℕ) (R H : ℝ) :=
  max ((2*R)^q) ((q : ℝ)*8*(2*R)^(q-1)*H)

theorem originStripCost_nonneg (q : ℕ) {R H : ℝ} (hR : 0 ≤ R) :
    0 ≤ originStripCost q R H := le_trans (by positivity : 0 ≤ (2*R)^q) (le_max_left _ _)

theorem originStrip_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → (ι → ℝ)} (hF : MeasurePreserving F μ volume)
    {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (B : ℝ) (m₀ n j : ℕ) {E : Set Ω}
    (hbox : ∀ z ∈ E, F z ∈ originBox R)
    (hstr : j+m₀ ≤ n → ∀ z ∈ E, F z ∈ originStrips R B (2*(H*lagWidth m₀ n)) j) :
    μ E ≤ ENNReal.ofReal (originStripCost (Fintype.card ι) R H * lagFactor m₀ n j) := by
  have he := (lagWidth_bounds m₀ n).1.le
  by_cases h : j+m₀ ≤ n
  · have hm : MeasurableSet (originStrips R B (2*(H*lagWidth m₀ n)) j : Set (ι → ℝ)) := by
      unfold originStrips originBand
      refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun l =>
        MeasurableSet.iUnion fun _ => MeasurableSet.univ_pi fun a => ?_
      split <;> exact measurableSet_Icc
    have hs : (2 : ℝ)^j * lagWidth m₀ n ≤ 1 := by
      rw [lagWidth,← div_eq_mul_inv,div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hv := measure_mono (μ := μ) (show E ⊆ F ⁻¹' originStrips R B (2*(H*lagWidth m₀ n)) j
      from fun z hz => hstr h z hz)
    rw [hF.measure_preimage hm.nullMeasurableSet] at hv
    refine (hv.trans (originStrips_volume hR (by positivity) B j)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [lagFactor,min_eq_right hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hj : (2 : ℝ)^j + 1 ≤ 2 * 2^j := by linarith [show (1:ℝ) ≤ 2^j from one_le_pow₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _))
      (by positivity)).trans_eq ?_
    ring
  · have hm : MeasurableSet (originBox R : Set (ι → ℝ)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hs : 1 ≤ (2 : ℝ)^j * lagWidth m₀ n := by
      rw [lagWidth,← div_eq_mul_inv,one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hv := measure_mono (μ := μ) (show E ⊆ F ⁻¹' originBox R from fun z hz => hbox z hz)
    rw [hF.measure_preimage hm.nullMeasurableSet,originBox_volume hR] at hv
    rw [lagFactor,min_eq_left hs,mul_one]
    exact hv.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.FrozenFit

variable {X V C : Type*} [Fintype X] [Fintype C] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (a : FrozenFit X V)

def value (μ : X → ℝ) := fitEnergy μ a.design a.penalty a.data

def parts (μ : X → ℝ) (c : X → C) := fitPartitionEnergy μ c a.design a.penalty a.data

def counting (D : Finset X) (x : X) : ℝ := if x ∈ D then 1 else 0

omit [Fintype X] in
theorem counting_nonneg (D : Finset X) (x : X) : 0 ≤ counting D x := by
  unfold counting
  split <;> norm_num

/-- Unnormalized gain on a target at one column, in ambient physical row coordinates. -/
def targetGain (D : Finset X) (c : X → C) := a.parts (counting D) c - a.value (counting D)

theorem value_zero : a.value (fun _ => 0) = 0 := by
  have h := fitEnergy_bounds (fun _ : X => 0) (fun _ => le_rfl) a.design a.penalty a.data
  exact le_antisymm (h.2.trans (by simp)) h.1

theorem parts_single (μ : X → ℝ) (c : X → C) (j : C)
    (h : ∀ x, μ x ≠ 0 → c x = j) : a.parts μ c = a.value μ := by
  unfold parts fitPartitionEnergy
  rw [sum_eq_single j]
  · have he : fitCellWeights μ c j = μ := by
      funext x
      by_cases hx : μ x = 0
      · simp [fitCellWeights,hx]
      · simp [fitCellWeights,h x hx]
    rw [he]
    rfl
  · intro i _ hi
    have he : fitCellWeights μ c i = fun _ => 0 := by
      funext x
      by_cases hx : μ x = 0
      · simp [fitCellWeights,hx]
      · simp [fitCellWeights,h x hx,Ne.symm hi]
    rw [he]
    exact a.value_zero
  · simp

theorem targetGain_nonneg (D : Finset X) (c : X → C) : 0 ≤ a.targetGain D c := by
  rw [targetGain,sub_nonneg,← a.parts_single _ (fun _ => ()) () (fun _ _ => rfl)]
  exact fitPartitionEnergy_refine _ (counting_nonneg D) _ c (fun _ => ()) (fun _ => rfl)
    a.design a.penalty_nonneg a.data

/-- Evaluate all child objectives at the parent optimizer. The individual
row weights can have arbitrary finite nonnegative masses. -/
theorem value_split {I : Type*} (T : Finset I) (μ : X → ℝ) (ν : I → X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i, ∀ x, 0 ≤ ν i x)
    (hs : ∀ x, ∑ i ∈ T, ν i x = μ x) :
    a.value μ ≤ ∑ i ∈ T, a.value (ν i) := by
  let payoff (v : V) (x : X) :=
    2*(star (a.data x)*a.design v x).re-‖a.design v x‖^2-a.penalty*‖v‖^2
  obtain ⟨⟨v,hv⟩,_⟩ := fit_operator μ hμ a.design a.penalty_nonneg a.data
  calc
    _ = ∑ x, μ x * payoff v x := hv.symm
    _ = ∑ i ∈ T, ∑ x, ν i x * payoff v x := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_mul,hs]
    _ ≤ _ := sum_le_sum fun i _ =>
      (fit_operator (ν i) (hν i) a.design a.penalty_nonneg a.data).2 v

theorem parts_split {I : Type*} (T : Finset I) (μ : X → ℝ) (ν : I → X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i, ∀ x, 0 ≤ ν i x)
    (hs : ∀ x, ∑ i ∈ T, ν i x = μ x) (c : X → C) :
    a.parts μ c ≤ ∑ i ∈ T, a.parts (ν i) c := by
  unfold parts fitPartitionEnergy
  rw [sum_comm (s := T)]
  refine sum_le_sum fun j _ => a.value_split T (fitCellWeights μ c j)
    (fun i => fitCellWeights (ν i) c j) (fitCellWeights_nonneg μ hμ c j)
    (fun i => fitCellWeights_nonneg (ν i) (hν i) c j) ?_
  intro x
  by_cases hx : c x = j <;> simp [fitCellWeights,hx,hs]

def targetPartition (D : Finset X) (c : X → C) (x : X) : Option C :=
  if x ∈ D then some (c x) else none

/-- The outside of D is one more cell. Allowing it a separate fit costs
at least the gain of fitting each target subcell separately. -/
theorem target_le_parts (D : Finset X) (c : X → C) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (w : ℝ) (hw : 0 ≤ w) (hD : ∀ x ∈ D, μ x = w) :
    w*a.targetGain D c + a.value μ ≤ a.parts μ (targetPartition D c) := by
  let out (x : X) := if x ∈ D then 0 else μ x
  have ho (x) : 0 ≤ out x := by unfold out; split; exact le_rfl; exact hμ x
  have hsum : a.value μ ≤ a.value out + w*a.value (counting D) := by
    let ν (b : Bool) (x : X) := if b then w*counting D x else out x
    have hpos (b) (x) : 0 ≤ ν b x := by
      cases b
      · exact ho x
      · exact mul_nonneg hw (counting_nonneg D x)
    have hs (x) : ∑ b, ν b x = μ x := by
      by_cases hx : x ∈ D
      · simp [ν,out,hx,counting,hD x hx]
      · simp [ν,out,hx,counting]
    have h := a.value_split univ μ ν hμ hpos hs
    rw [Fintype.sum_bool] at h
    change a.value μ ≤ a.value (fun x => w*counting D x) + a.value out at h
    unfold value at h ⊢
    rw [fitEnergy_scale _ (counting_nonneg D) _ a.penalty_nonneg hw,add_comm] at h
    exact h
  have hnone : fitCellWeights μ (targetPartition D c) none = out := by
    funext x
    by_cases hx : x ∈ D <;> simp [fitCellWeights,targetPartition,out,hx]
  have hsome (j : C) : fitCellWeights μ (targetPartition D c) (some j) =
      fun x => w * fitCellWeights (counting D) c j x := by
    funext x
    by_cases hx : x ∈ D
    · simp [fitCellWeights,targetPartition,counting,hx,hD x hx,mul_ite]
    · simp [fitCellWeights,targetPartition,counting,hx]
  have hp : a.parts μ (targetPartition D c) =
      a.value out + w*a.parts (counting D) c := by
    unfold parts fitPartitionEnergy value
    rw [Fintype.sum_option,hnone,mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by
      rw [hsome,fitEnergy_scale _ (fitCellWeights_nonneg _ (counting_nonneg D) c j)
        _ a.penalty_nonneg hw]
  rw [hp,targetGain]
  linarith

end NilpotentActions.FrozenFit
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel.HistoryScheme.StopTree

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α C V : Type*}
  [Fintype X] [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {S : M.HistoryScheme X α} {k : ℕ} (B : S.StopTree k C)

/-- Split off the entire outside of the target as a single additional cell. -/
def terminalValue (a : FrozenFit X V) (n : ℕ) (w : S.Record k n) :=
  a.parts ((S.experiment k n).density w) (FrozenFit.targetPartition B.target B.cell)

theorem terminalValue_mono (a : FrozenFit X V) (n : ℕ) (w : S.Record k n) :
    0 ≤ change (B.terminalValue a) n w := by
  rw [change,sub_nonneg]
  exact a.parts_split _ _ (S.experiment k (n+1)).density
    ((S.experiment k n).density_nonneg w) (S.experiment k (n+1)).density_nonneg
    ((S.lagRefines k n).push w) _

theorem terminalValue_eq (a : FrozenFit X V) {n : ℕ} {w : S.Record k n}
    (hw : w ∈ B.terminal n) :
    B.terminalValue a n w = S.energy k n w a := by
  have hs (x) (hx : (S.experiment k n).density w x ≠ 0) :
      x ∈ (S.experiment k n).compatible w := by
    by_contra h
    exact hx (by simp [HistoryExperiment.density,h])
  rcases B.terminal_cases hw with h | h | ⟨j,h⟩
  · apply a.parts_single _ _ none
    intro x hx
    exact (hx (by simp [HistoryExperiment.density,h])).elim
  · apply a.parts_single _ _ none
    intro x hx
    exact ite_eq_right (Finset.disjoint_left.mp h (hs x hx))
  · apply a.parts_single _ _ (some j)
    intro x hx
    obtain ⟨ha,hb⟩ := h _ (hs x hx)
    simp [FrozenFit.targetPartition,ha,hb]

/-- One root or any set of covering roots may be used. Summing the split
objectives charges each terminal history once by the deterministic
parent map and uses the parent optimizer on the outside of the target. -/
theorem terminal_value_lower (hc : B.Covers) {N : ℕ} (hN : B.StopBy N)
    (a : FrozenFit X V) :
    (∑ w ∈ B.roots, (S.experiment k 0).weight w)*a.targetGain B.target B.cell ≤
      (∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, S.energy k n w a) -
      ∑ w ∈ B.roots, S.energy k 0 w a := by
  rw [le_sub_iff_add_le,sum_mul,← sum_add_distrib]
  calc
    _ ≤ ∑ w ∈ B.roots, B.terminalValue a 0 w := by
      refine sum_le_sum fun w hw => a.target_le_parts B.target B.cell _
        ((S.experiment k 0).density_nonneg w) _ ((S.experiment k 0).nonneg w) ?_
      intro x hx
      exact ite_eq_left (hc w hw hx)
    _ ≤ ∑ n ∈ range (N+1), ∑ w ∈ B.terminal n, B.terminalValue a n w := by
      rw [← B.stopped_telescope (B.terminalValue a) hN]
      exact le_add_of_nonneg_left (sum_nonneg fun n _ =>
        sum_nonneg fun w _ => B.terminalValue_mono a n w)
    _ = _ := sum_congr rfl fun n _ => sum_congr rfl fun w hw => B.terminalValue_eq a hw

/-- At a single column the gains of active
descendants dominate the target gain times the total weight of the roots. -/
theorem terminal_payoff (hc : B.Covers) (hD : B.target.Nonempty)
    {f : List α} (hg : S.Good k B.target f) (a : ℕ → List α → FrozenFit X V)
    {N : ℕ} (hN : B.StopBy N) :
    (∑ w ∈ B.roots, (S.experiment k 0).weight w)*(a k f).targetGain B.target B.cell ≤
      ∑ n ∈ range N, ∑ w ∈ B.splitting n, S.lagGain k n w (a k (S.assignedList w)) := by
  have h := B.terminal_value_lower hc hN (a k f)
  rw [← B.stopped_gain hc hD hg a hN,add_sub_cancel_right] at h
  exact h

theorem terminal_payoff_bound (hc : B.Covers) (hD : B.target.Nonempty)
    {f : List α} (hg : S.Good k B.target f) (T : S.Segment)
    (a : ℕ → List α → FrozenFit X V) {N : ℕ} (hN : B.StopBy N)
    (hm : (1/2 : ℝ) ≤ ∑ w ∈ B.roots, (S.experiment k 0).weight w) :
    (a k f).targetGain B.target B.cell ≤ 2 *
      ∑ n ∈ range N, ∑ w ∈ univ.filter (B.Active n), T.frozenGain a k n w := by
  have h := ((mul_le_mul_of_nonneg_right hm ((a k f).targetGain_nonneg B.target B.cell)).trans
    (B.terminal_payoff hc hD hg a hN)).trans (B.active_gain_le T a N)
  linarith only [h]

end NilpotentActions.GradedModel.HistoryScheme.StopTree
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α : Type*} {S : M.HistoryScheme X α}

namespace HistoryScheme

/-- A compatible set stays in one coarser horizontal cell. -/
theorem cell_constant [Fintype X] (S : M.HistoryScheme X α) {k n : ℕ}
    (w : S.Record k n) {x y : X} (hx : x ∈ (S.experiment k n).compatible w)
    (hy : y ∈ (S.experiment k n).compatible w) {l : ℕ} (hl : l ≤ n) :
    S.cell k l x = S.cell k l y := by
  induction n,hl using Nat.le_induction with
  | base =>
    have hh := historyExperiment_mem S.center S.horizontal S.origin (S.time k) S.m₀ k l
    exact ((hh x w).mp hx).1.trans ((hh y w).mp hy).1.symm
  | succ m _ ih =>
    exact ih _ ((S.lagRefines k m).subset w hx) ((S.lagRefines k m).subset w hy)

namespace OriginChart

variable {k : ℕ} (P : S.OriginChart k)

def HorizontalBound (A : ℝ) : Prop :=
  ∀ x, S.cell k 0 x = P.slot →
    |(P.normalized x).coord M.xIndex| ≤ A ∧ |(P.normalized x).coord M.yIndex| ≤ A

abbrev Label (M : GradedModel d) (j : ℕ) :=
  Fin (2^j) × (M.verticalIndices → Fin (2^j))

def code (B : ℝ) (j : ℕ) (ξ : M.OriginSpace) (x : X) : Label M j :=
  (Fin.ofNat _ ((S.cell k (j+S.m₀) x) % ((2 : ℤ)^j)).toNat,
    fun i => originSlot B j (P.vertical x ξ i))

theorem point_eq (x : X) (ξ : M.OriginSpace) :
    M.historyPoint S.first (S.endpoint k) (S.rows x) =
      M.dilate (S.time k) (P.point x ξ) *
        (M.dilate (S.time k) (M.verticalRealCoordinates ξ).val * P.base) := by
  have ht := zero_lt_one.trans_le (S.ht k)
  rw [← mul_assoc,← M.dilate_mul_point,point,inv_mul_cancel_right,
    normalized,M.dilate_comp,mul_inv_cancel₀ ht.ne',M.dilate_one,inv_mul_cancel_right]

theorem point_section (x : X) (ξ : M.OriginSpace) :
    let a := (P.normalized x).coord M.xIndex
    let b := (P.normalized x).coord M.yIndex
    let u := (M.verticalRealCoordinates (P.vertical x ξ)).val
    P.point x ξ = if S.first then M.yAxis b*M.xAxis a*u else M.xAxis a*M.yAxis b*u := by
  dsimp only
  rw [vertical,originTranslate,Equiv.apply_symm_apply,Subgroup.coe_mul,
    Subgroup.coe_inv,point]
  have hx := M.rowYX.apply_symm_apply (P.normalized x)
  have hy := M.rowXY.apply_symm_apply (P.normalized x)
  cases h : S.first
  · rw [ite_eq_right (by decide : ¬ (false = true)),← mul_assoc]
    exact congrArg (fun g => g*(M.verticalRealCoordinates ξ).val⁻¹) hy.symm
  · rw [ite_eq_left rfl,← mul_assoc]
    exact congrArg (fun g => g*(M.verticalRealCoordinates ξ).val⁻¹) hx.symm

variable [Fintype X]

def target (B : ℝ) (ξ : M.OriginSpace) : Finset X :=
  univ.filter fun x => S.cell k 0 x = P.slot ∧
    ∀ i, P.vertical x ξ i ∈ Set.Ico (-B) B

theorem mem_target {B : ℝ} {ξ : M.OriginSpace} {x : X} :
    x ∈ P.target B ξ ↔ S.cell k 0 x = P.slot ∧
      ∀ i, P.vertical x ξ i ∈ Set.Ico (-B) B := by simp [target]

def tree (B : ℝ) (j : ℕ) (ξ : M.OriginSpace) :=
  S.coveringTree k (P.target B ξ) (P.code B j ξ)

theorem target_vertical_bound {A B : ℝ} (hA : 1 ≤ A) (hB : B ≤ A)
    {ξ : M.OriginSpace} {x : X} (hx : x ∈ P.target B ξ) :
    M.gauge (M.verticalRealCoordinates (P.vertical x ξ)).val ≤ A := by
  apply (M.gauge_le_iff _ (zero_le_one.trans hA)).mpr
  intro i
  change |if h : i ≠ M.xIndex ∧ i ≠ M.yIndex then P.vertical x ξ ⟨i,h⟩ else 0| ≤ _
  split
  · rename_i hi
    obtain ⟨hl,hu⟩ := (P.mem_target.mp hx).2 ⟨i,hi⟩
    exact ((abs_le.mpr ⟨hl,hu.le⟩).trans hB).trans (le_self_pow₀ hA (M.positive i).ne')
  · rw [abs_zero]
    positivity

theorem target_window {A B : ℝ} (hA : 1 ≤ A) (hB : B ≤ A)
    (hh : P.HorizontalBound A) (ξ : M.OriginSpace) : Window M S k A (P.target B ξ) := by
  refine ⟨⟨P.slot,fun x hx => ?_⟩,M.dilate (S.time k) (M.verticalRealCoordinates ξ).val * P.base,?_⟩
  · have he := (historyHorizontal_mem S.horizontal S.origin (zero_lt_one.trans_le (S.ht k))
      S.m₀ 0 x P.slot).mp (P.mem_target.mp hx).1
    simpa using he
  intro x hx
  obtain ⟨ha,hb⟩ := hh x (P.mem_target.mp hx).1
  refine ⟨_,_,_,ha,hb,P.target_vertical_bound hA hB hx,?_⟩
  rw [P.point_eq x ξ,P.point_section]

theorem target_gauge {A B : ℝ} (hA : 1 ≤ A) (hB : B ≤ A)
    (hh : P.HorizontalBound A) {ξ : M.OriginSpace} {x : X} (hx : x ∈ P.target B ξ) :
    M.gauge (P.point x ξ) ≤ M.originWindowRadius A := by
  obtain ⟨ha,hb⟩ := hh x (P.mem_target.mp hx).1
  obtain ⟨h₁,h₂⟩ := M.originWindow_bound ha hb (P.target_vertical_bound hA hB hx)
  rw [P.point_section]
  split <;> assumption

theorem point_dist_bound {n : ℕ} (w : S.Record k n) (hw : 0 < (S.experiment k n).weight w)
    {x y : X} (hx : x ∈ (S.experiment k n).compatible w)
    (hy : y ∈ (S.experiment k n).compatible w) (ξ : M.OriginSpace) :
    M.gaugeDist (P.point x ξ) (P.point y ξ) ≤
      (2*M.gaugeConstant*2^S.m₀)*lagWidth S.m₀ n := by
  have ht := zero_lt_one.trans_le (S.ht k)
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  rw [P.point_dist]
  refine (mul_le_mul_of_nonneg_left (S.compatible_diameter w hw hx hy) (inv_pos.mpr ht).le).trans ?_
  have hp : (2 : ℝ)^(-((n : ℤ)-S.m₀)) ≤ 2^S.m₀*lagWidth S.m₀ n := by
    unfold lagWidth
    rw [← zpow_natCast,← zpow_natCast,← zpow_neg,← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  change (S.time k)⁻¹ * (2*M.gaugeConstant*((2 : ℝ)^(-((n : ℤ)-S.m₀))*S.time k)) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp ht.le) (by positivity)) (by positivity)).trans_eq ?_
  field_simp

end OriginChart
end HistoryScheme

namespace HistoryScheme.OriginChart

variable [Fintype X] {k : ℕ} (P : S.OriginChart k)

def activeSet (B : ℝ) (j n : ℕ) (w : S.Record k n) :=
  {ξ : M.OriginSpace | (P.tree B j ξ).Active n w}

omit [Fintype X] in
theorem vertical_preserves (x : X) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    MeasurePreserving (P.vertical x) volume volume :=
  M.originTranslate_preserves _

theorem measurable_target_member (B : ℝ) (x : X) :
    MeasurableSet {ξ | x ∈ P.target B ξ} := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  by_cases h : S.cell k 0 x = P.slot
  · have he : {ξ | x ∈ P.target B ξ} =
        ⋂ i : M.verticalIndices, {ξ | P.vertical x ξ i ∈ Set.Ico (-B) B} := by
      ext ξ
      simp [P.mem_target,h]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply i).comp (P.vertical_preserves x).measurable) measurableSet_Ico
  · simp [P.mem_target,h]

theorem measurable_target (B : ℝ) (D : Finset X) :
    MeasurableSet {ξ | P.target B ξ = D} := by
  have he : {ξ | P.target B ξ = D} = ⋂ x, if x ∈ D then {ξ | x ∈ P.target B ξ}
      else {ξ | x ∈ P.target B ξ}ᶜ := by
    ext ξ
    rw [Set.mem_iInter,Set.mem_ofPred]
    constructor
    · intro h x
      rw [← h]
      split
      · exact (by assumption : x ∈ P.target B ξ)
      · exact (by assumption : x ∉ P.target B ξ)
    · intro h
      apply Finset.ext
      intro x
      specialize h x
      split at h
      · exact iff_of_true h (by assumption)
      · exact iff_of_false h (by assumption)
  rw [he]
  apply MeasurableSet.iInter
  intro x
  split
  · exact P.measurable_target_member B x
  · exact (P.measurable_target_member B x).compl

omit [Fintype X] in
theorem measurable_code (B : ℝ) (j : ℕ) :
    Measurable (P.code B j) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  apply Measurable.of_eval
  intro x
  refine measurable_const.prodMk (Measurable.of_eval fun i => ?_)
  have hv := (measurable_pi_apply i).comp (P.vertical_preserves x).measurable
  exact (Measurable.of_discrete (f := Fin.ofNat (2^j))).comp
    (Nat.measurable_floor.comp ((hv.add measurable_const).div_const _))

/-- Any event determined by target membership and subcell labels is Borel. -/
theorem measurable_pattern (B : ℝ) (j : ℕ) (Q : Finset X → (X → Label M j) → Prop) :
    MeasurableSet {ξ | Q (P.target B ξ) (P.code B j ξ)} := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  have he : {ξ | Q (P.target B ξ) (P.code B j ξ)} =
      ⋃ p : {p : Finset X × (X → Label M j) // Q p.1 p.2},
        {ξ | P.target B ξ = p.val.1} ∩ {ξ | P.code B j ξ = p.val.2} := by
    ext ξ
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    constructor
    · exact fun h => ⟨⟨(_, _),h⟩,rfl,rfl⟩
    · rintro ⟨p,h₁,h₂⟩
      rw [h₁,h₂]
      exact p.property
  rw [he]
  exact MeasurableSet.iUnion fun p => (P.measurable_target _ _).inter
    (measurableSet_eq_fun (P.measurable_code B j) measurable_const)

theorem measurable_activeSet (B : ℝ) (j n : ℕ) (w : S.Record k n) :
    MeasurableSet (P.activeSet B j n w) :=
  P.measurable_pattern B j (fun D c => (S.coveringTree k D c).Active n w)

theorem active_slot {B : ℝ} {j n : ℕ} {w : S.Record k n}
    {ξ : M.OriginSpace} (ha : ξ ∈ P.activeSet B j n w) {x : X}
    (hx : x ∈ (S.experiment k n).compatible w) : S.cell k 0 x = P.slot := by
  obtain ⟨y,hy,hy'⟩ := ha.2.1
  exact (S.cell_constant w hx hy (Nat.zero_le _)).trans (P.mem_target.mp hy').1

end HistoryScheme.OriginChart
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α : Type*} [Fintype X]
    {S : M.HistoryScheme X α} {k : ℕ}

namespace HistoryScheme.OriginChart

variable (P : S.OriginChart k)

set_option maxHeartbeats 1300000 in
theorem active_cover {B H : ℝ} (hB : 0 < B) (hH : 0 ≤ H)
    {j n : ℕ} {w : S.Record k n} {x : X} (hx : x ∈ (S.experiment k n).compatible w)
    {ξ : M.OriginSpace} (ha : ξ ∈ P.activeSet B j n w)
    (hosc : ∀ y ∈ (S.experiment k n).compatible w, y ∈ P.target B ξ →
      ∀ u ∈ (S.experiment k n).compatible w, ∀ i,
      |P.vertical u ξ i-P.vertical y ξ i| ≤ H*lagWidth S.m₀ n) :
    P.vertical x ξ ∈ originBox (B+H) ∧
      (j+S.m₀ ≤ n → P.vertical x ξ ∈ originStrips (B+H) B (2*(H*lagWidth S.m₀ n)) j) := by
  obtain ⟨_,⟨y,hy,hy'⟩,hcross⟩ := ha
  have hyB := (P.mem_target.mp hy').2
  have hxy := hosc y hy hy' x hx
  have hbox : P.vertical x ξ ∈ originBox (B+H) := by
    intro i _
    have hi := hyB i
    have ht := (abs_le.mp ((hxy i).trans
      (mul_le_of_le_one_right hH (lagWidth_bounds S.m₀ n).2)))
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  refine ⟨hbox,?_⟩
  intro hn
  by_contra hno
  have havoid (i) (l : ℕ) (hl : l ∈ range (2^j+1)) :
      P.vertical x ξ i ∉ Set.Icc (originFace B j l-2*(H*lagWidth S.m₀ n))
        (originFace B j l+2*(H*lagWidth S.m₀ n)) := by
    intro hi
    apply hno
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨hl,?_⟩⟩⟩
    intro a _
    by_cases he : a = i
    · subst a
      simpa using hi
    · simpa only [ite_eq_right he] using hbox a (Set.mem_univ _)
  apply hcross
  refine ⟨P.code B j ξ y,?_⟩
  intro u hu
  have he (i) := originSlot_same hB j (hyB i) (hosc y hy hy' u hu i) (hxy i) (havoid i)
  refine ⟨P.mem_target.mpr ⟨?_,fun i => (he i).1⟩,?_⟩
  · exact (S.cell_constant w hu hy (Nat.zero_le _)).trans (P.mem_target.mp hy').1
  · change P.code B j ξ u = P.code B j ξ y
    refine Prod.ext ?_ (funext fun i => (he i).2)
    simp only [code,S.cell_constant w hu hy hn]

end HistoryScheme.OriginChart

variable (M)

set_option maxHeartbeats 1500000 in
/-- The event uses the full real origin.
For each fixed history the same compatible row is used at every origin,
including origins at which that row lies outside the target. -/
theorem active_origins {A B : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hBA : B ≤ A) (m₀ : ℕ) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    ∃ C ≥ (0 : ℝ), ∀ {X α : Type*} [Fintype X] (S : M.HistoryScheme X α),
      S.m₀ = m₀ → ∀ {k : ℕ} (P : S.OriginChart k), P.HorizontalBound A →
      ∀ j n (w : S.Record k n), volume (P.activeSet B j n w) ≤
        ENNReal.ofReal (C * lagFactor m₀ n j) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let R := max (max 1 (M.originWindowRadius A)) (2*M.gaugeConstant*2^m₀)
  have hR : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨C,hC,h₁⟩ := M.historyVertical_close true hR
  obtain ⟨D,hD,h₂⟩ := M.historyVertical_close false hR
  let H := max C D
  have hH : 0 ≤ H := (zero_le_one.trans hC).trans (le_max_left _ _)
  refine ⟨originStripCost (Fintype.card M.verticalIndices) (B+H) H,
    originStripCost_nonneg _ (by positivity),?_⟩
  intro X α _ S hm k P hp j n w
  rcases ((S.experiment k n).compatible w).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · have hz : P.activeSet B j n w = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro ξ h
      obtain ⟨y,hy,_⟩ := h.2.1
      simp [he] at hy
    rw [hz,measure_empty]
    exact bot_le
  subst m₀
  have hc (ξ) (ha : ξ ∈ P.activeSet B j n w) :
      P.vertical x ξ ∈ originBox (B+H) ∧
      (j+S.m₀ ≤ n → P.vertical x ξ ∈ originStrips (B+H) B (2*(H*lagWidth S.m₀ n)) j) := by
    refine P.active_cover hB hH hx ha ?_
    intro y hy hy' u hu i
    have hgy : M.gauge (P.point y ξ) ≤ R :=
      (P.target_gauge hA hBA hp hy').trans ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨hw₀,hw₁⟩ := lagWidth_bounds S.m₀ n
    have hdist : M.gaugeDist (P.point u ξ) (P.point y ξ) ≤ R*lagWidth S.m₀ n :=
      (P.point_dist_bound w ha.1 hu hy ξ).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) hw₀.le)
    have he (r : X) : P.vertical r ξ i =
        (M.historyVertical S.first (P.point r ξ)).val.coord i.val := by
      rw [← P.vertical_point]
      exact (congrFun (M.verticalRealCoordinates.symm_apply_apply (P.vertical r ξ)) i).symm
    rw [he u,he y]
    cases S.first
    · exact (h₂ hw₀.le hw₁ _ _ hgy hdist i).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw₀.le)
    · exact (h₁ hw₀.le hw₁ _ _ hgy hdist i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw₀.le)
  exact originStrip_bound (P.vertical_preserves x) (by positivity) hH B S.m₀ n j
    (fun ξ ha => (hc ξ ha).1) (fun hn ξ ha => (hc ξ ha).2 hn)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℕ → Type*} [∀ n, Fintype (W n)]

theorem lag_integral_one (N : ℕ) (E : ∀ n, W n → Set Ω) (hE : ∀ n w, MeasurableSet (E n w))
    (g : ∀ n, W n → ℝ) (hg : ∀ n w, 0 ≤ g n w) (f : Ω → ℝ)
    (hp : ∀ ξ, f ξ ≤ ∑ n ∈ range N, ∑ w ∈ univ.filter (fun w => ξ ∈ E n w), g n w) :
    (∫⁻ ξ, ENNReal.ofReal (f ξ) ∂μ) ≤
      ∑ n ∈ range N, ∑ w, ENNReal.ofReal (g n w) * μ (E n w) := by
  let h (n) (w : W n) := (E n w).indicator (fun _ => ENNReal.ofReal (g n w))
  have hm (n) (w : W n) : Measurable (h n w) := measurable_const.indicator (hE n w)
  calc
    _ ≤ ∫⁻ ξ, ∑ n ∈ range N, ∑ w, h n w ξ ∂μ := by
      refine lintegral_mono fun ξ => (ENNReal.ofReal_le_ofReal (hp ξ)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => sum_nonneg fun w _ => hg n w)]
      refine sum_congr rfl fun n _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => hg n w),sum_filter]
      exact sum_congr rfl fun w _ => by simp [h,Set.indicator]
    _ = _ := by
      rw [lintegral_finsetSum _ (fun n _ => Finset.measurable_sum _ (fun w _ => hm n w))]
      refine sum_congr rfl fun n _ => ?_
      rw [lintegral_finsetSum _ (fun w _ => hm n w)]
      refine sum_congr rfl fun w _ => ?_
      unfold h
      rw [lintegral_indicator (hE n w),setLIntegral_const]

/-- Sum the target events first. A history contributes at most the
measure of the active origins times its frozen gain. -/
theorem lag_integral_bound [Fintype I] (N : ℕ) (E : I → ∀ n, W n → Set Ω)
    (hE : ∀ i n w, MeasurableSet (E i n w)) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hμ : ∀ n w, ∑ i, μ (E i n w) ≤ ENNReal.ofReal (r n))
    (g : ∀ n, W n → ℝ) (hg : ∀ n w, 0 ≤ g n w) (f : I → Ω → ℝ)
    (hp : ∀ i ξ, f i ξ ≤ ∑ n ∈ range N, ∑ w ∈ univ.filter (fun w => ξ ∈ E i n w), g n w) :
    (∑ i, ∫⁻ ξ, ENNReal.ofReal (f i ξ) ∂μ) ≤
      ENNReal.ofReal (∑ n ∈ range N, r n * ∑ w, g n w) := by
  refine (sum_le_sum fun i _ => lag_integral_one (μ := μ) N (E i) (hE i) g hg (f i) (hp i)).trans ?_
  rw [sum_comm,ENNReal.ofReal_sum_of_nonneg (fun n _ =>
    mul_nonneg (hr n) (sum_nonneg fun w _ => hg n w))]
  refine sum_le_sum fun n _ => ?_
  rw [sum_comm,ENNReal.ofReal_mul (hr n),
    ENNReal.ofReal_sum_of_nonneg (fun w _ => hg n w),mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (hμ n w) (by positivity)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

theorem lagFactor_nonneg (m₀ n j : ℕ) : 0 ≤ lagFactor m₀ n j := by
  unfold lagFactor lagWidth
  positivity

namespace GradedModel.HistoryScheme

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α V I : Type*} [Fintype X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {S : M.HistoryScheme X α} {k : ℕ} {A B : ℝ}

/-- At fixed column and level each test interval determines its partner.
A retained target has a nonempty row set and a common physical list. -/
structure TargetFamily (S : M.HistoryScheme X α) (k : ℕ) (A B : ℝ) (I : Type*) where
  chart : I → S.OriginChart k
  slots : Function.Injective (fun i => (chart i).slot)
  bound : ∀ i, (chart i).HorizontalBound A
  retain : I → Set M.OriginSpace
  measurable : ∀ i, MeasurableSet (retain i)
  select : I → Finset X → List α
  nonempty : ∀ i, ∀ ξ ∈ retain i, ((chart i).target B ξ).Nonempty
  good : ∀ i, ∀ ξ ∈ retain i,
    S.Good k ((chart i).target B ξ) (select i ((chart i).target B ξ))

namespace TargetFamily

variable (F : S.TargetFamily k A B I)
  (a : ℕ → List α → FrozenFit X V)

def gain (j : ℕ) (i : I) : M.OriginSpace → ℝ :=
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  (F.retain i).indicator fun ξ =>
    (a k (F.select i ((F.chart i).target B ξ))).targetGain
      ((F.chart i).target B ξ) ((F.chart i).code B j ξ)

theorem gain_nonneg (j : ℕ) (i : I) (ξ : M.OriginSpace) : 0 ≤ F.gain a j i ξ := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  by_cases h : ξ ∈ F.retain i
  · rw [gain,Set.indicator_of_mem h]
    exact FrozenFit.targetGain_nonneg _ _ _
  · rw [gain,Set.indicator_of_notMem h]

theorem measurable_gain (j : ℕ) (i : I) : Measurable (F.gain a j i) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  apply Measurable.indicator _ (F.measurable i)
  intro s _
  exact (F.chart i).measurable_pattern B j
    (fun D c => (a k (F.select i D)).targetGain D c ∈ s)

theorem gain_le (T : S.Segment) (j N : ℕ) (i : I) (ξ : M.OriginSpace)
    (hmass : ξ ∈ F.retain i → (1/2 : ℝ) ≤
      ∑ w ∈ ((F.chart i).tree B j ξ).roots, (S.experiment k 0).weight w)
    (hstop : ((F.chart i).tree B j ξ).StopBy N) :
    F.gain a j i ξ ≤ ∑ n ∈ range N,
      ∑ w ∈ univ.filter (fun w => ξ ∈ (F.chart i).activeSet B j n w),
        2*T.frozenGain a k n w := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  by_cases h : ξ ∈ F.retain i
  · rw [gain,Set.indicator_of_mem h]
    refine (((F.chart i).tree B j ξ).terminal_payoff_bound
      (S.coveringTree_covers k _ _) (F.nonempty i ξ h) (F.good i ξ h)
      T a hstop (hmass h)).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    exact sum_congr (filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
  · rw [gain,Set.indicator_of_notMem h]
    exact sum_nonneg fun n _ =>
      sum_nonneg fun w _ => mul_nonneg (by norm_num) (T.frozenGain_nonneg a k n w)

variable [Fintype I]

/-- Every origin of activity for the same record uses the same interval.
This avoids a factor for the number of horizontal tests. -/
theorem sum_active (j n : ℕ) (w : S.Record k n) (r : ℝ) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∀ i, volume ((F.chart i).activeSet B j n w) ≤ ENNReal.ofReal r) →
    ∑ i, volume ((F.chart i).activeSet B j n w) ≤ ENNReal.ofReal r := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  intro h
  by_cases he : ∃ i, ((F.chart i).activeSet B j n w).Nonempty
  · obtain ⟨i,ξ,hξ⟩ := he
    obtain ⟨x,hx,_⟩ := hξ.2.1
    rw [sum_eq_single i]
    · exact h i
    · intro i' _ hne
      have hs : (F.chart i').activeSet B j n w = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro ξ' hξ'
        exact hne (F.slots (((F.chart i').active_slot hξ' hx).symm.trans
          ((F.chart i).active_slot hξ hx)))
      rw [hs,measure_empty]
    · exact fun hi => (hi (mem_univ _)).elim
  · rw [sum_eq_zero (fun i _ => by
      rw [Set.not_nonempty_iff_eq_empty.mp (not_exists.mp he i),measure_empty])]
    exact bot_le

/-- Counting gains divided by the volume of the vertical cube. -/
def integral (j : ℕ) : ℝ≥0∞ :=
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  ENNReal.ofReal (((2*B)^Nat.card M.verticalIndices)⁻¹) *
    ∑ i, ∫⁻ ξ, ENNReal.ofReal (F.gain a j i ξ)

theorem integral_bound (T : S.Segment) {m₀ N : ℕ} {C : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (j : ℕ)
    (hmass : ∀ i, ∀ ξ ∈ F.retain i, (1/2 : ℝ) ≤
      ∑ w ∈ ((F.chart i).tree B j ξ).roots, (S.experiment k 0).weight w)
    (hstop : ∀ i ξ, ((F.chart i).tree B j ξ).StopBy N)
    (hμ : letI := M.finiteIndex
          letI : Fintype M.verticalIndices := Fintype.ofFinite _
          ∀ i n w, volume ((F.chart i).activeSet B j n w) ≤
            ENNReal.ofReal (C*lagFactor m₀ n j)) :
    F.integral a j ≤ ENNReal.ofReal ((2*C/(2*B)^Nat.card M.verticalIndices) *
      ∑ n ∈ range N, lagFactor m₀ n j * ∑ w, T.frozenGain a k n w) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  have h := lag_integral_bound (μ := volume) N (fun i => (F.chart i).activeSet B j)
    (fun i => (F.chart i).measurable_activeSet B j)
    (fun n => C*lagFactor m₀ n j) (fun n => mul_nonneg hC (lagFactor_nonneg _ _ _))
    (fun n w => F.sum_active j n w _ (fun i => hμ i n w))
    (fun n w => 2*T.frozenGain a k n w)
    (fun n w => mul_nonneg (by norm_num) (T.frozenGain_nonneg a k n w))
    (F.gain a j) (fun i ξ => F.gain_le a T j N i ξ (hmass i ξ) (hstop i ξ))
  unfold integral
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),mul_sum (range N),mul_sum (range N)]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum]
  ring

end TargetFamily
end GradedModel.HistoryScheme
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) {X K C V : Type*} [Fintype X] [Fintype K]
  [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Whole windows with arbitrary triangular offsets have the same counting
weight. The extra factor of t counts the tested columns. -/
theorem target_rows_columns [M.ProductLaws] {t b : ℕ}
    (offset : Fin (t/1) → (i : M.verticalIndices) →
      (∀ j : M.verticalIndices, M.weight j.val < M.weight i.val → ℤ) → ℝ)
    (e : X ≃ translatedWindowRows (fun i : M.verticalIndices => M.weight i.val) 1 t b offset) :
    Fintype.card X * t = (2*b)^Nat.card M.verticalIndices * t^M.homogeneousDimension := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let w := fun i : M.verticalIndices => M.weight i.val
  let _ : ∀ x : Fin (t/1), Fintype (triangularIntegerCell w (fun i => 2*b*(t^w i/1)) (offset x)) :=
    fun x => triangularIntegerCellFintype w _ (offset x)
  have h := rowCell_card_scaled (b := b) w (fun i => M.positive i.val) (one_dvd t) offset
  have hq : 2 ≤ M.homogeneousDimension := by
    have hx := sum_erase_add (univ : Finset M.Index) M.weight (mem_univ M.xIndex)
    have hy := sum_erase_add (univ.erase M.xIndex) M.weight (mem_erase.mpr ⟨M.distinct.symm,mem_univ _⟩)
    rw [M.xWeight] at hx
    rw [M.yWeight] at hy
    change _ + 1 = M.homogeneousDimension at hx
    omega
  rw [one_pow,mul_one] at h
  rw [Fintype.card_congr e,h,Nat.card_eq_fintype_card,mul_assoc,← pow_succ]
  have he : (1+∑ i, w i)+1 = M.homogeneousDimension := by
    have hw : (∑ i, w i) = M.homogeneousDimension-2 := M.sum_weight_verticalIndices
    omega
  rw [he]

set_option maxHeartbeats 1400000 in
/-- For a window indexed by its own rows the weighted gain for probability
measure equals the sum of counting gains divided by the vertical volume. -/
theorem fitWindowGain_counting (c : X → C) (F : V →L[ℂ] EuclideanSpace ℂ X)
    {η : ℝ} (hη : 0 ≤ η) (a : K → EuclideanSpace ℂ X) {t B : ℝ} (ht : 0 < t)
    (hcard : (Fintype.card X : ℝ)*(Fintype.card K : ℝ) =
      (2*B)^Nat.card M.verticalIndices * t^M.homogeneousDimension) :
    t^M.homogeneousDimension * fitWindowGain (fun _ => 1) c F η a =
      ((2*B)^Nat.card M.verticalIndices)⁻¹ *
        ∑ z, (FrozenFit.mk F η hη (a z)).targetGain univ c := by
  rw [fitWindowGain,fitWindowEnergy,fitWindowEnergy,hcard,← mul_sub,
    ← sum_sub_distrib,← mul_assoc,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  refine congrArg (((2*B)^Nat.card M.verticalIndices)⁻¹ * ·) ?_
  refine sum_congr rfl fun z _ => ?_
  let u := FrozenFit.mk F η hη (a z)
  have hc : FrozenFit.counting (univ : Finset X) = (fun _ => 1) := by
    funext x
    simp [FrozenFit.counting]
  rw [FrozenFit.targetGain,hc,← u.parts_single _ (fun _ => ()) () (fun _ _ => rfl)]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

namespace FrozenFit

variable {X K C V : Type*} [Fintype X] [Fintype K] [Fintype C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (D : Finset X) (u : FrozenFit X V) (v : FrozenFit D V)

set_option maxHeartbeats 1100000 in
/-- Restricting a design, its data and weights to the support of the
weights preserves every penalized objective, hence the optimum. -/
theorem value_restrict (hF : ∀ b, ∀ x : D, u.design b x.val = v.design b x)
    (hη : u.penalty = v.penalty) (ha : ∀ x : D, u.data x.val = v.data x)
    (μ : X → ℝ) (ν : D → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hoff : ∀ x ∉ D, μ x = 0)
    (hon : ∀ x : D, μ x.val = ν x) :
    u.value μ = v.value ν := by
  have hν (x : D) : 0 ≤ ν x := by rw [← hon]; exact hμ _
  let P (b : V) (x : X) := μ x * (2*(star (u.data x)*u.design b x).re -
    ‖u.design b x‖^2 - u.penalty*‖b‖^2)
  let Q (b : V) (x : D) := ν x * (2*(star (v.data x)*v.design b x).re -
    ‖v.design b x‖^2 - v.penalty*‖b‖^2)
  have he (b : V) : (∑ x, P b x) = ∑ x, Q b x := by
    rw [← sum_subset (subset_univ D) (fun x _ hx => show P b x = 0 by simp [P,hoff x hx]),
      sum_subtype D (fun _ => Iff.rfl)]
    exact sum_congr rfl fun x _ => by simp only [P,Q,hon x,ha x,hF b x,hη]
  obtain ⟨⟨b,hb⟩,h₁⟩ := fit_operator μ hμ u.design u.penalty_nonneg u.data
  obtain ⟨⟨c,hc⟩,h₂⟩ := fit_operator ν hν v.design v.penalty_nonneg v.data
  exact le_antisymm (hb.symm.trans_le ((he b).trans_le (h₂ b)))
    (hc.symm.trans_le ((he c).symm.trans_le (h₁ c)))

set_option maxHeartbeats 1100000 in
theorem targetGain_restrict (hF : ∀ b, ∀ x : D, u.design b x.val = v.design b x)
    (hη : u.penalty = v.penalty) (ha : ∀ x : D, u.data x.val = v.data x)
    (c : X → C) : u.targetGain D c = v.targetGain univ (fun x => c x.val) := by
  unfold targetGain parts fitPartitionEnergy
  refine congrArg₂ (· - ·) (sum_congr rfl fun l _ => ?_)
    (value_restrict D u v hF hη ha _ _ (counting_nonneg D)
      (fun x hx => by simp [counting,hx]) (fun x => by simp [counting]))
  exact value_restrict D u v hF hη ha _ _
    (fitCellWeights_nonneg _ (counting_nonneg D) c l)
    (fun x hx => by simp [fitCellWeights,counting,hx])
    (fun x => by simp [fitCellWeights,counting])

end FrozenFit

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) {X K C V : Type*} [Fintype X] [Fintype K]
  [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The gain on the window D equals the gain computed with the ambient counting measure. -/
theorem fitWindowGain_ambient (D : Finset X) (c : X → C)
    (u : K → FrozenFit X V) (F : V →L[ℂ] EuclideanSpace ℂ D)
    {η : ℝ} (hη : 0 ≤ η) (a : K → EuclideanSpace ℂ D)
    (hF : ∀ z b, ∀ x : D, (u z).design b x.val = F b x)
    (hp : ∀ z, (u z).penalty = η) (ha : ∀ z, ∀ x : D, (u z).data x.val = a z x)
    {t B : ℝ} (ht : 0 < t)
    (hcard : (Fintype.card D : ℝ)*(Fintype.card K : ℝ) =
      (2*B)^Nat.card M.verticalIndices * t^M.homogeneousDimension) :
    t^M.homogeneousDimension * fitWindowGain (fun _ => 1) (fun x : D => c x.val) F η a =
      ((2*B)^Nat.card M.verticalIndices)⁻¹ * ∑ z, (u z).targetGain D c := by
  rw [M.fitWindowGain_counting _ F hη a ht hcard]
  refine congrArg (((2*B)^Nat.card M.verticalIndices)⁻¹ * ·) ?_
  exact sum_congr rfl fun z _ => (FrozenFit.targetGain_restrict D (u z)
    (FrozenFit.mk F η hη (a z)) (hF z) (hp z) (ha z) c).symm

end GradedModel

theorem sum_lag_bound {I : Type*} (s : Finset I) {m₀ j N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (f : I → ℝ≥0∞) (g : I → ℕ → ℝ) (hg : ∀ i n, 0 ≤ g i n)
    (h : ∀ i ∈ s, f i ≤ ENNReal.ofReal (C *
      ∑ n ∈ range N, lagFactor m₀ n j * g i n)) :
    ∑ i ∈ s, f i ≤ ENNReal.ofReal (C *
      ∑ n ∈ range N, lagFactor m₀ n j * ∑ i ∈ s, g i n) := by
  refine (sum_le_sum h).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hC
    (sum_nonneg fun n _ => mul_nonneg (lagFactor_nonneg _ _ _) (hg i n)))]
  rw [← mul_sum,sum_comm]
  simp_rw [mul_sum]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- One stopping depth for all columns with coarsest scale at most t₀. -/
theorem stopping_depth_uniform (m₀ : ℕ) {t₀ : ℝ} (ht : 0 < t₀) :
    ∃ N : ℕ, ∀ {X α C : Type*} [Fintype X] (S : M.HistoryScheme X α),
      S.m₀ = m₀ → ∀ k, S.time k ≤ t₀ → S.Separated k → ∀ B : S.StopTree k C, B.StopBy N := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one
    (div_pos zero_lt_one (show 0 < 2*M.gaugeConstant*t₀ by positivity))
    (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨p+m₀,?_⟩
  intro X α C _ S hm k hk hsep B w hw
  have hs : 2*M.gaugeConstant*S.radius (k,p+m₀) < 1 := by
    rw [HistoryScheme.radius,hm,Nat.cast_add,add_sub_cancel_right,zpow_neg,zpow_natCast,
      ← inv_pow,← one_div]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)) ?_
    rw [← mul_assoc,mul_comm (2*M.gaugeConstant) _,mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp hp
  obtain ⟨hpos,⟨x,hx,hD⟩,hactive⟩ := hw
  apply hactive
  refine ⟨B.cell x,fun y hy => ?_⟩
  rw [S.compatible_unique k _ hsep hs w hpos hy hx]
  exact ⟨hD,rfl⟩

namespace HistoryScheme

variable {M}

theorem Good.unique {X α : Type*} {S : M.HistoryScheme X α} {k : ℕ} {D : Finset X}
    {f g : List α} (hf : S.Good k D f) (hg : S.Good k D g) (hD : D.Nonempty) : f = g := by
  obtain ⟨x,hx⟩ := hD
  let y := M.historyPoint S.first (S.endpoint k) (S.rows x)
  have hG := M.one_le_gaugeConstant
  have hG' := zero_lt_one.trans_le hG
  have hR : 1 ≤ S.selectionRadius := by
    refine one_le_mul_of_one_le_of_one_le hG (le_add_of_le_of_nonneg ?_ (by positivity))
    exact one_le_mul_of_one_le_of_one_le hG (le_add_of_nonneg_right (by positivity))
  have h := (M.centerRound_dist (S.endpoint k) y (M.historyPoint_slice _ _ _)).trans
    (one_le_mul_of_one_le_of_one_le hR (S.ht k))
  exact (hf x hx _ (M.centerRound_slice _ _) h).symm.trans
    (hg x hx _ (M.centerRound_slice _ _) h)

/-- Retaining all nonempty targets with a common physical list
requires only finite membership tests. The list can be chosen once
for each row set, without any regularity assumption on the selector. -/
def allGoodTargets {X α I : Type*} [Fintype X] {S : M.HistoryScheme X α}
    {k : ℕ} {A : ℝ} (B : ℝ) (P : I → S.OriginChart k)
    (hs : Function.Injective (fun i => (P i).slot)) (hb : ∀ i, (P i).HorizontalBound A) :
    S.TargetFamily k A B I where
  chart := P
  slots := hs
  bound := hb
  retain := fun i => {ξ | ((P i).target B ξ).Nonempty ∧ ∃ f, S.Good k ((P i).target B ξ) f}
  measurable := fun i => (P i).measurable_pattern B 0
    (fun D _ => D.Nonempty ∧ ∃ f, S.Good k D f)
  select := fun _ D => if h : ∃ f, S.Good k D f then h.choose else []
  nonempty := fun _ _ h => h.1
  good := by
    intro i ξ h
    rw [dite_eq_left h.2]
    exact h.2.choose_spec

end HistoryScheme

open HistoryScheme

set_option maxHeartbeats 1900000 in
/-- The subdivision
estimate holds for any finite component family on the same histories.
Lag n represents n − m₀. The cutoff is uniform over all three choices
of frozen data, all subdivisions and all retained intervals. -/
theorem gain_by_lag [M.AxisLaws] {A B L : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hBA : B ≤ A)
    (hL : 1 ≤ L) (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ m₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ t₀ > (0 : ℝ), ∃ N : ℕ,
      ∀ {X α Z Λ V : Type*} [Fintype X] [Fintype Z] [Fintype Λ]
        [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        (S : Z → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
        (a : Λ → Z → ℕ → List α → FrozenFit X V) (K : Finset ℕ)
        {I : ℕ → Z → Type*} [∀ k z, Fintype (I k z)]
        (F : ∀ k z, (S z).TargetFamily k A B (I k z)),
        (∀ z, (S z).m₀ = m₀) → (∀ z, (S z).time 0 ≤ t₀) →
        (∀ k ∈ K, ∀ z, k ≤ (T z).last) → (∀ k ∈ K, ∀ z, (S z).Coherent L k) →
        (∀ k ∈ K, ∀ z, (S z).Separated k) → ∀ j,
          (∑ k ∈ K, ∑ l, ∑ z, (F k z).integral (a l z) j) ≤
            ENNReal.ofReal (C * ∑ n ∈ range N, lagFactor m₀ n j *
              ∑ k ∈ K, ∑ l, frozenTotal S T (a l) k n) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  obtain ⟨m₀,hmass⟩ := M.history_common A hL hRatio
  obtain ⟨D,hD,hvol⟩ := M.active_origins hA hB hBA m₀
  let C := 2*D/(2*B)^Nat.card M.verticalIndices
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨m₀,C,hC,?_⟩
  intro t₀ ht
  obtain ⟨N,hstop⟩ := M.stopping_depth_uniform m₀ ht
  refine ⟨N,?_⟩
  intro X α Z Λ V _ _ _ _ _ _ S T a K I _ F hm htime hlast hcoh hsep j
  refine sum_lag_bound K hC _ (fun k n => ∑ l, frozenTotal S T (a l) k n)
    (fun k n => sum_nonneg fun l _ => frozenTotal_nonneg S T (a l) k n) ?_
  intro k hk
  refine sum_lag_bound univ hC _ (fun l n => frozenTotal S T (a l) k n)
    (fun l n => frozenTotal_nonneg S T (a l) k n) ?_
  intro l _
  refine sum_lag_bound univ hC _
    (fun z n => ∑ w, (T z).frozenGain (a l z) k n w)
    (fun z n => sum_nonneg fun w _ => (T z).frozenGain_nonneg (a l z) k n w) ?_
  intro z _
  refine (F k z).integral_bound (a l z) (T z) hB hD j ?_ ?_ ?_
  · intro i ξ hξ
    exact hmass (S z) (hm z) k (hcoh k hk z) _ ((F k z).nonempty i ξ hξ)
      (((F k z).chart i).target_window hA hBA ((F k z).bound i) ξ)
  · intro i ξ
    exact hstop (S z) (hm z) k (((T z).time_le k (hlast k hk z)).trans (htime z))
      (hsep k hk z) (((F k z).chart i).tree B j ξ)
  · intro i n w
    exact hvol (S z) (hm z) ((F k z).chart i) ((F k z).bound i) j n w

end GradedModel
end NilpotentActions
end
