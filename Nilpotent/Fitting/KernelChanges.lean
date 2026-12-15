module

public import Nilpotent.Fitting.StoppedGains

/-!
# Kernel changes
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Ω V : Type*} [Fintype X] [Fintype Ω] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

abbrev RowOperator (X : Type*) [Fintype X] :=
  EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X

def rowMask (D : Finset X) : RowOperator X := coordinateProjection (· ∈ D)

theorem rowMask_apply (D : Finset X) (a : EuclideanSpace ℂ X) (x : X) :
    rowMask D a x = if x ∈ D then a x else 0 := rfl

theorem rowMask_le (D : Finset X) (a : EuclideanSpace ℂ X) : ‖rowMask D a‖ ≤ ‖a‖ :=
  coordinateProjection_norm_le _ _

def rowCompression (D : Finset X) (P : RowOperator X) : RowOperator X :=
  (rowMask D).adjoint ∘ₗ P ∘ₗ (rowMask D)

set_option maxHeartbeats 1500000 in
theorem rowCompression_inner (D : Finset X) (P : RowOperator X) (a b : EuclideanSpace ℂ X) :
    ⟪a,rowCompression D P b⟫_ℂ = ⟪rowMask D a,P (rowMask D b)⟫_ℂ := by
  rw [rowCompression,LinearMap.comp_apply,LinearMap.adjoint_inner_right,LinearMap.comp_apply]

theorem rowCompression_positive (D : Finset X) {P : RowOperator X} (hP : P.IsPositive) :
    (rowCompression D P).IsPositive := by
  constructor
  · intro x y
    rw [rowCompression_inner,rowCompression,LinearMap.comp_apply,LinearMap.adjoint_inner_left]
    exact hP.isSymmetric _ _
  · intro x
    rw [inner_re_symm,rowCompression_inner]
    exact hP.re_inner_nonneg_right _

theorem rowCompression_rank (D : Finset X) (P : RowOperator X) :
    Module.finrank ℂ (rowCompression D P).range ≤ Module.finrank ℂ P.range := by
  rw [rowCompression,LinearMap.range_comp]
  apply (Submodule.finrank_map_le _ _).trans
  rw [LinearMap.range_comp]
  exact Submodule.finrank_mono LinearMap.map_le_range

theorem rowCompression_sum {ι : Type*} (D : Finset X) (s : Finset ι) (P : ι → RowOperator X) :
    rowCompression D (∑ i ∈ s, P i) = ∑ i ∈ s, rowCompression D (P i) := by
  apply LinearMap.ext
  intro a
  simp only [rowCompression,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]

set_option maxHeartbeats 1700000 in
theorem positive_opNorm_of_form {P : RowOperator X} (hP : P.IsPositive) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, (⟪a,P a⟫_ℂ).re ≤ C*‖a‖^2) :
    ‖P.toContinuousLinearMap‖ ≤ C := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hP.isSymmetric]
  refine ciSup_le fun x => ?_
  change |RCLike.re ⟪P x,x⟫_ℂ / ‖x‖^2| ≤ C
  rw [abs_of_nonneg (div_nonneg (hP.re_inner_nonneg_left x) (sq_nonneg _)),inner_re_symm]
  by_cases hx : x = 0
  · simpa [hx] using hC
  exact (div_le_iff₀ (by positivity)).mpr (h x)

theorem row_trace_le (P : RowOperator X) :
    (LinearMap.trace ℂ _ P).re ≤ (Module.finrank ℂ P.range : ℝ)*‖P.toContinuousLinearMap‖ := by
  have h := norm_trace_adjoint_comp_le P LinearMap.id
  rw [LinearMap.adjoint_id,LinearMap.id_comp] at h
  have hi : ‖(LinearMap.id : RowOperator X).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  exact (Complex.re_le_norm _).trans (h.trans
    ((mul_le_of_le_one_left (nuclearNorm_nonneg P) hi).trans (nuclearNorm_le_rank_mul_norm P)))

namespace HistoryExperiment

variable (E : HistoryExperiment X Ω) (F : Ω → V →L[ℂ] EuclideanSpace ℂ X) (η : Ω → ℝ)

def fitOp (w : Ω) : RowOperator X := (fitEnergyOperator (E.density w) (F w) (η w)).toLinearMap

theorem fitOp_positive (w : Ω) : (E.fitOp F η w).IsPositive := by
  refine ⟨(fitEnergyOperator_selfAdjoint _ _ _).isSymmetric,fun x => ?_⟩
  rw [inner_re_symm]
  exact (fitEnergy_bounds _ (E.density_nonneg w) (F w) (η w) x).1

def restrictedWeight (D : Finset X) (w : Ω) :=
  if ∃ x ∈ D, x ∈ E.compatible w then E.weight w else 0

omit [Fintype X] in
theorem restrictedWeight_nonneg (D : Finset X) (w : Ω) : 0 ≤ E.restrictedWeight D w := by
  unfold restrictedWeight
  exact ite_nonneg (E.nonneg w) le_rfl

theorem fitOp_norm (D : Finset X) (w : Ω) :
    ‖(rowCompression D (E.fitOp F η w)).toContinuousLinearMap‖ ≤ E.restrictedWeight D w := by
  apply positive_opNorm_of_form (rowCompression_positive _ (E.fitOp_positive F η w))
    (E.restrictedWeight_nonneg D w)
  intro a
  rw [rowCompression_inner]
  refine (fitEnergy_bounds _ (E.density_nonneg w) (F w) (η w) (rowMask D a)).2.trans ?_
  rw [EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [rowMask_apply]
  by_cases hx : x ∈ D
  · rw [ite_eq_left hx]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases hy : x ∈ E.compatible w
    · simp [density,hy,restrictedWeight,show ∃ x ∈ D, x ∈ E.compatible w from ⟨x,hx,hy⟩]
    · simpa [density,hy] using E.restrictedWeight_nonneg D w
  · simp [hx,mul_nonneg (E.restrictedWeight_nonneg D w) (sq_nonneg ‖a x‖)]

theorem fitOp_trace (D : Finset X) (w : Ω) :
    (LinearMap.trace ℂ _ (rowCompression D (E.fitOp F η w))).re ≤
      (Module.finrank ℂ V : ℝ)*E.restrictedWeight D w := by
  refine (row_trace_le _).trans (mul_le_mul ?_ (E.fitOp_norm F η D w) (norm_nonneg _) (by positivity))
  exact_mod_cast (rowCompression_rank D _).trans (fitEnergy_rank (E.density w) (F w) (η w))

end HistoryExperiment
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

namespace HistoryExperiment

variable {X Ω V : Type*} [Fintype X] [Fintype Ω] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (E : HistoryExperiment X Ω) (T : Finset Ω)
  (F : Ω → V →L[ℂ] EuclideanSpace ℂ X) (η : Ω → ℝ)

/-- The sum uses the density of each record, so includes its weight.
The operator may retain any subset of the records. -/
def averagedFit : RowOperator X := ∑ w ∈ T, E.fitOp F η w

theorem averagedFit_positive : (E.averagedFit T F η).IsPositive :=
  LinearMap.isPositive_sum T (fun w _ => E.fitOp_positive F η w)

theorem averagedFit_form (a : EuclideanSpace ℂ X) :
    (⟪a,E.averagedFit T F η a⟫_ℂ).re =
      ∑ w ∈ T, historyEnergy E w (F w) (η w) a := by
  rw [averagedFit,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  rfl

theorem energy_sum_le (a : EuclideanSpace ℂ X) :
    ∑ w ∈ T, historyEnergy E w (F w) (η w) a ≤ ‖a‖^2 := by
  refine (sum_le_sum fun w _ => (fitEnergy_bounds _ (E.density_nonneg w) (F w) (η w) a).2).trans ?_
  rw [sum_comm,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun w _ _ => E.density_nonneg w x)).trans_eq (E.density_sum x))

theorem averagedFit_norm : ‖(E.averagedFit T F η).toContinuousLinearMap‖ ≤ 1 := by
  refine positive_opNorm_of_form (E.averagedFit_positive T F η) zero_le_one fun a => ?_
  rw [one_mul,E.averagedFit_form]
  exact E.energy_sum_le T F η a

theorem averagedFit_trace (D : Finset X) :
    (LinearMap.trace ℂ _ (rowCompression D (E.averagedFit T F η))).re ≤
      (Module.finrank ℂ V : ℝ)*E.hit D := by
  rw [averagedFit,rowCompression_sum,map_sum,Complex.re_sum]
  refine (sum_le_sum fun w _ => E.fitOp_trace F η D w).trans ?_
  rw [← mul_sum,hit,sum_filter]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun w _ _ => E.restrictedWeight_nonneg D w)) (by positivity)

theorem averagedFit_columns {Z : Type*} (K : Finset Z) (a : Z → EuclideanSpace ℂ X) :
    ∑ z ∈ K, (⟪a z,E.averagedFit T F η (a z)⟫_ℂ).re =
      ∑ z ∈ K, ∑ w ∈ T, historyEnergy E w (F w) (η w) (a z) :=
  sum_congr rfl fun z _ => E.averagedFit_form T F η (a z)

end HistoryExperiment

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The operator is fixed before
the column data and the chart of compression. The constant is uniform
over designs, penalties and subsets of histories. -/
theorem averaged_fit_operator {R L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hRatio : 2 < L^((d : ℝ)⁻¹)) :
    ∃ C > (0 : ℝ), ∀ {X α V : Type*} [Fintype X] [NormedAddCommGroup V]
      [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (S : M.HistoryScheme X α)
      (k n : ℕ), S.Coherent L k → ∀ (T : Finset (S.Record k n))
      (F : S.Record k n → V →L[ℂ] EuclideanSpace ℂ X) (η : S.Record k n → ℝ),
      let E := S.experiment k n
      let P := E.averagedFit T F η
      P.IsPositive ∧ ‖P.toContinuousLinearMap‖ ≤ 1 ∧
      (∀ a, (⟪a,P a⟫_ℂ).re = ∑ w ∈ T, historyEnergy E w (F w) (η w) a) ∧
      (∀ D : Finset X, S.Small k R D →
        (LinearMap.trace ℂ _ (rowCompression D P)).re ≤
          C * Module.finrank ℂ V * 2^(M.rowDimension*d*(n-S.m₀))) := by
  obtain ⟨C,hC,hhit⟩ := M.history_trace_weight hR hL hRatio
  refine ⟨C,hC,?_⟩
  intro X α V _ _ _ _ S k n hc T F η E P
  refine ⟨E.averagedFit_positive T F η,E.averagedFit_norm T F η,E.averagedFit_form T F η,?_⟩
  intro D hD
  refine (E.averagedFit_trace T F η D).trans ?_
  refine (mul_le_mul_of_nonneg_left (hhit S k n hc D hD) (by positivity)).trans_eq ?_
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Ω Ψ V : Type*} [Fintype X] [Fintype Ω] [Fintype Ψ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem sum_historyGain (E : HistoryExperiment X Ω) (B : HistoryExperiment X Ψ)
    (p : Ψ → Ω) (a : Ω → FrozenFit X V) :
    ∑ w, historyGain E B p w (a w).design (a w).penalty (a w).data =
      (∑ v, historyEnergy B v (a (p v)).design (a (p v)).penalty (a (p v)).data) -
      ∑ w, historyEnergy E w (a w).design (a w).penalty (a w).data := by
  unfold historyGain
  rw [sum_sub_distrib]
  refine congrArg (· - _) ?_
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := p) (fun _ _ => mem_univ _) _)
  refine sum_congr rfl fun w _ => sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]

namespace GradedModel.HistoryScheme

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {α : Type*}
  (S : M.HistoryScheme X α)

def actual (a : ℕ → List α → FrozenFit X V) (k n : ℕ) : ℝ :=
  ∑ w : S.Record k n, S.energy k n w (a k (S.assignedList w))

def replaceData (a : ℕ → List α → FrozenFit X V) (k : ℕ) (f : List α) : FrozenFit X V :=
  {a (k+1) f with data := (a k f).data}

def mixed (a : ℕ → List α → FrozenFit X V) (k n : ℕ) : ℝ :=
  ∑ w : S.Record (k+1) n, S.energy (k+1) n w (replaceData a k (S.assignedList w))

theorem actual_nonneg (a : ℕ → List α → FrozenFit X V) (k n : ℕ) :
    0 ≤ S.actual a k n :=
  sum_nonneg fun w _ => (fitEnergy_bounds _ ((S.experiment k n).density_nonneg w)
    (a k (S.assignedList w)).design (a k (S.assignedList w)).penalty
    (a k (S.assignedList w)).data).1

namespace Segment

variable {S} (T : S.Segment)

/-- Child energy with the entire fit inherited from the parent record. -/
def inherited (a : ℕ → List α → FrozenFit X V) (k n : ℕ) : ℝ :=
  if hk : k < T.last then
    ∑ v : S.Record (k+1) n, S.energy (k+1) n v
      (a k (S.assignedList (S.lagParent k n (T.spaceParent k n hk v))))
  else ∑ v : S.Record k (n+1), S.energy k (n+1) v
      (a k (S.assignedList (S.lagParent k n v)))

theorem sum_frozenGain (a : ℕ → List α → FrozenFit X V) (k n : ℕ) :
    ∑ w, T.frozenGain a k n w = T.inherited a k n - S.actual a k n := by
  by_cases hk : k < T.last
  · simp only [frozenGain,dite_eq_left hk,spatialGain,inherited]
    exact sum_historyGain _ _ (S.lagParent k n ∘ T.spaceParent k n hk)
      (fun w => a k (S.assignedList w))
  · simp only [frozenGain,dite_eq_right hk,lagGain,inherited]
    exact sum_historyGain _ _ (S.lagParent k n) (fun w => a k (S.assignedList w))

theorem terminal_bound (a : ℕ → List α → FrozenFit X V) (k n : ℕ) (hk : T.last = k)
    (b : EuclideanSpace ℂ X) (hb : ∀ f, (a k f).data = b) :
    T.inherited a k n ≤ ‖b‖^2 := by
  let u (v : S.Record k (n+1)) := a k (S.assignedList (S.lagParent k n v))
  have h := (S.experiment k (n+1)).energy_sum_le univ (fun v => (u v).design)
    (fun v => (u v).penalty) b
  rw [inherited,dite_eq_right (by omega)]
  simp only [energy,hb]
  exact h

theorem inherited_sub_mixed (a : ℕ → List α → FrozenFit X V) (k n : ℕ)
    (hk : k < T.last) (hf : ∀ f, (a k f).design = (a (k+1) f).design)
    (hp : ∀ f, (a k f).penalty = (a (k+1) f).penalty) :
    let parent := S.lagParent k n ∘ T.spaceParent k n hk
    T.inherited a k n - S.mixed a k n ≤
      ∑ v ∈ univ.filter (fun v => S.assignedList (parent v) ≠ S.assignedList v),
        S.energy (k+1) n v (a k (S.assignedList (parent v))) := by
  intro parent
  rw [inherited,dite_eq_left hk,mixed,← sum_sub_distrib,sum_filter]
  refine sum_le_sum fun v _ => ?_
  split
  · exact sub_le_self _ (fitEnergy_bounds _ ((S.experiment (k+1) n).density_nonneg v)
      _ _ _).1
  · rename_i h
    have he : S.assignedList (S.lagParent k n (T.spaceParent k n hk v)) = S.assignedList v :=
      not_ne_iff.mp h
    simp [he,energy,replaceData,hf,hp]

end Segment
end GradedModel.HistoryScheme
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem sum_spatial_difference (E F : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ range (K+1), (F k-E k)) =
      F K-E 0 + ∑ k ∈ range K, (F k-E (k+1)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ _ (k+1),ih,sum_range_succ _ k]
    ring

namespace GradedModel.HistoryScheme

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {X α Z V : Type*}
  [Fintype X] [Fintype Z] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (S : Z → M.HistoryScheme X α) (T : ∀ z, (S z).Segment)
  (a : Z → ℕ → List α → FrozenFit X V)

def actualTotal (k n : ℕ) : ℝ := ∑ z, (S z).actual (a z) k n

def inheritedTotal (k n : ℕ) : ℝ := ∑ z, (T z).inherited (a z) k n

def mixedTotal (k n : ℕ) : ℝ := ∑ z, (S z).mixed (a z) k n

theorem frozenTotal_eq (k n : ℕ) :
    frozenTotal S T a k n = inheritedTotal S T a k n - actualTotal S a k n := by
  rw [inheritedTotal,actualTotal,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => (T z).sum_frozenGain (a z) k n

/-- The index on inheritedTotal is
the parent level. Its energy is evaluated on the children. -/
theorem spatial_telescope (K n : ℕ) :
    (∑ k ∈ range (K+1), frozenTotal S T a k n) =
      inheritedTotal S T a K n - actualTotal S a 0 n +
        ∑ k ∈ range K, (inheritedTotal S T a k n - actualTotal S a (k+1) n) := by
  simp_rw [frozenTotal_eq]
  exact sum_spatial_difference (fun k => actualTotal S a k n)
    (fun k => inheritedTotal S T a k n) K

theorem inheritedTotal_bound (K n : ℕ) (hK : ∀ z, (T z).last = K)
    (b : Z → EuclideanSpace ℂ X) (hb : ∀ z f, (a z K f).data = b z) :
    inheritedTotal S T a K n ≤ ∑ z, ‖b z‖^2 :=
  sum_le_sum fun z _ => (T z).terminal_bound (a z) K n (hK z) (b z) (hb z)

theorem spatial_telescope_bound (K n : ℕ) (hK : ∀ z, (T z).last = K)
    (b : Z → EuclideanSpace ℂ X) (hb : ∀ z f, (a z K f).data = b z)
    {V₀ : ℝ} (hV : ∑ z, ‖b z‖^2 ≤ V₀) :
    (∑ k ∈ range (K+1), frozenTotal S T a k n) ≤ V₀ +
      (∑ k ∈ range K, (inheritedTotal S T a k n - mixedTotal S a k n)) +
      ∑ k ∈ range K, |mixedTotal S a k n - actualTotal S a (k+1) n| := by
  rw [spatial_telescope,add_assoc,← sum_add_distrib]
  refine add_le_add ((sub_le_self _ ?_).trans
    ((inheritedTotal_bound S T a K n hK b hb).trans hV)) ?_
  · exact sum_nonneg fun z _ => (S z).actual_nonneg (a z) 0 n
  · refine sum_le_sum fun k _ => ?_
    rw [← sub_add_sub_cancel _ (mixedTotal S a k n)]
    exact add_le_add le_rfl (le_abs_self _)

end GradedModel.HistoryScheme

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The terminal norm bound in counting measure on any finite candidate
rectangle. Both row and column sets may extend beyond the support. -/
theorem terminal_truncation_bound (side : ProductTileSide) {D L N : ℕ}
    (hL : 2 ≤ L) (hD : scale L N 0 ≤ D) (F : M.EntryKernel)
    (hs : M.entrySupported (M.matrixBox D) F) (hF : ∀ p, ‖F p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (k : ℕ) (hk : k ≤ N+1)
    (W : Finset M.IncidenceRow) (U : Finset ℤ)
    (b : U → EuclideanSpace ℂ W)
    (hb : ∀ z (x : W), b z x = M.truncateLevels side hL N F σ k (x.val,z.val)) :
    ∑ z, ‖b z‖^2 ≤ M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨B,_,h⟩ := M.truncate_levels
  obtain ⟨hp,he,_⟩ := (h side hL hD F hs hF hσ).1 k hk
  let P := M.truncateLevels side hL N F σ k
  have eq : (∑ z, ‖b z‖^2) = M.entryEnergy (W ×ˢ U) P := by
    simp_rw [EuclideanSpace.norm_sq_eq,hb]
    rw [sum_comm,entryEnergy,sum_product,sum_subtype W (fun _ => Iff.rfl)]
    exact sum_congr rfl fun x _ => (sum_subtype U (fun _ => Iff.rfl) (fun z => ‖P (x.val,z)‖^2)).symm
  rw [eq]
  refine le_trans ?_ he
  unfold entryEnergy
  let H := M.matrixBox (B*D)
  rw [← sum_subset (show (W ×ˢ U) ∩ H ⊆ W ×ˢ U from inter_subset_left) (fun p hp' hn =>
    show ‖P p‖^2 = 0 by
      have hz : P p = 0 := Classical.byContradiction fun hne => hn (mem_inter.mpr ⟨hp',hp p hne⟩)
      simp [hz])]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Z Ω V : Type*} [Fintype X] [Fintype Z] [Fintype Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 1200000 in
/-- Only rows in a positive-weight record meeting the update matter. -/
theorem HistoryExperiment.averagedFit_local (E : HistoryExperiment X Ω)
    (T : Finset Ω) (F : Ω → V →L[ℂ] EuclideanSpace ℂ X) (η : Ω → ℝ)
    (x y y' : EuclideanSpace ℂ X)
    (hloc : ∀ w, 0 < E.weight w → ∀ u ∈ E.compatible w, x u ≠ 0 →
      ∀ v ∈ E.compatible w, y v = y' v) :
    ⟪E.averagedFit T F η y,x⟫_ℂ = ⟪E.averagedFit T F η y',x⟫_ℂ := by
  rw [← sub_eq_zero,← inner_sub_left,← map_sub,(E.averagedFit_positive T F η).isSymmetric]
  rw [averagedFit,LinearMap.sum_apply,inner_sum]
  refine sum_eq_zero fun w _ => fitEnergy_support (E.density w) (F w) (η w) _ _ ?_
  by_cases hx : ∃ u ∈ E.compatible w, x u ≠ 0
  · left
    obtain ⟨u,hu,hx⟩ := hx
    ext v
    change weightRoot (E.density w) v * (y v-y' v) = 0
    rcases (E.nonneg w).eq_or_lt with hz | hp
    · simp [weightRoot,density,← hz]
    by_cases hv : v ∈ E.compatible w
    · rw [hloc w hp u hu hx v hv,sub_self,mul_zero]
    · simp [weightRoot,density,hv]
  · right
    ext v
    change weightRoot (E.density w) v * x v = 0
    by_cases hv : v ∈ E.compatible w
    · rw [show x v = 0 from Classical.byContradiction fun h => hx ⟨v,hv,h⟩,mul_zero]
    · simp [weightRoot,density,hv]

variable [DecidableEq Z]

def fitColumn (A : Matrix X Z ℂ) (z : Z) : EuclideanSpace ℂ X :=
  A.toEuclideanLin (EuclideanSpace.basisFun Z ℂ z)

omit [Fintype X] in
@[simp] theorem fitColumn_apply (A : Matrix X Z ℂ) (z : Z) (x : X) :
    fitColumn A z x = A x z := by
  simp [fitColumn,EuclideanSpace.basisFun_apply,Matrix.toLpLin_apply,PiLp.ofLp_single,Matrix.mulVec_single]

omit [Fintype X] in
theorem fitColumn_sub (A B : Matrix X Z ℂ) (z : Z) :
    fitColumn (A-B) z = fitColumn A z-fitColumn B z := by
  ext x
  simp

def fitPairing (P : RowOperator X) (A B : Matrix X Z ℂ) : ℂ :=
  ∑ z, ⟪P (fitColumn B z),fitColumn A z⟫_ℂ

def fitMatrixEnergy (P : RowOperator X) (A : Matrix X Z ℂ) : ℝ :=
  ∑ z, (⟪fitColumn A z,P (fitColumn A z)⟫_ℂ).re

set_option maxHeartbeats 1200000 in
theorem fitPairing_bound (P : RowOperator X) (hP : ‖P.toContinuousLinearMap‖ ≤ 1)
    (A B : Matrix X Z ℂ) :
    ‖fitPairing P A B‖ ≤ tileLinearRank A * tileCountingNorm A * tileCountingNorm B := by
  let L := P ∘ₗ B.toEuclideanLin
  have ht : fitPairing P A B = LinearMap.trace ℂ _ (L.adjoint ∘ₗ A.toEuclideanLin) := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun Z ℂ)]
    simp only [fitPairing,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    rfl
  have hn : ‖L.toContinuousLinearMap‖ ≤ tileCountingNorm B :=
    (ContinuousLinearMap.opNorm_comp_le P.toContinuousLinearMap
      B.toEuclideanLin.toContinuousLinearMap).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  rw [ht,mul_comm _ (tileCountingNorm B)]
  exact (norm_trace_adjoint_comp_le A.toEuclideanLin L).trans
    (mul_le_mul hn (nuclearNorm_le_rank_mul_norm _) (nuclearNorm_nonneg _) (norm_nonneg _))

theorem fitPairing_sum {ι : Type*} (P : RowOperator X) (s : Finset ι)
    (A : ι → Matrix X Z ℂ) (B : Matrix X Z ℂ) :
    fitPairing P (∑ i ∈ s, A i) B = ∑ i ∈ s, fitPairing P (A i) B := by
  simp only [fitPairing,fitColumn,map_sum,LinearMap.sum_apply,inner_sum]
  exact sum_comm

theorem fitMatrixEnergy_sub {P : RowOperator X} (hP : P.IsPositive) (A B : Matrix X Z ℂ) :
    fitMatrixEnergy P A - fitMatrixEnergy P B =
      (fitPairing P (A-B) A).re + (fitPairing P (A-B) B).re := by
  rw [fitMatrixEnergy,fitMatrixEnergy,fitPairing,fitPairing,Complex.re_sum,Complex.re_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [fitColumn_sub,inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re,
    hP.isSymmetric,hP.isSymmetric,hP.isSymmetric,hP.isSymmetric]
  have he : (⟪fitColumn B z,P (fitColumn A z)⟫_ℂ).re =
      (⟪fitColumn A z,P (fitColumn B z)⟫_ℂ).re := by
    rw [← hP.isSymmetric]
    exact inner_re_symm (𝕜 := ℂ) (P (fitColumn B z)) (fitColumn A z)
  rw [he]
  ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def testColumn (c : ℤ) (s : ℕ) := Ico c (c+s)

theorem testColumn_card (c : ℤ) (s : ℕ) : (testColumn c s).card = s := by
  simp [testColumn,Int.card_Ico]

theorem testColumn_dist {c z : ℤ} {s : ℕ} (hz : z ∈ testColumn c s) :
    |(z:ℝ)-c| ≤ s := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hz
  exact_mod_cast (show |z-c| ≤ (s:ℤ) by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; omega)

/-- Counting entire test intervals gives a uniform bound, including
those meeting the tile in a single column. -/
theorem testColumn_meeting_card (C : Finset ℤ) {s : ℕ} (hs : 0 < s)
    (hd : Set.PairwiseDisjoint (↑C : Set ℤ) (fun c => testColumn c s)) (j : ℤ) :
    (C.filter (fun c => (testColumn c s ∩ tileInterval s j).Nonempty)).card ≤ 3 := by
  let T := C.filter (fun c => (testColumn c s ∩ tileInterval s j).Nonempty)
  have hd' : Set.PairwiseDisjoint (↑T : Set ℤ) (fun c => testColumn c s) :=
    fun _ ha _ hb hab => hd (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  have hsub : T.biUnion (fun c => testColumn c s) ⊆ testColumn (j*s-s) (3*s) := by
    intro z hz
    obtain ⟨c,hc,hz⟩ := mem_biUnion.mp hz
    obtain ⟨v,hv⟩ := (mem_filter.mp hc).2
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    rw [← tileInterval_offset,mem_Ico] at hv'
    rw [testColumn,mem_Ico] at hz hv ⊢
    push_cast
    omega
  have h := card_le_card hsub
  rw [card_biUnion hd',testColumn_card] at h
  simp only [testColumn_card,sum_const,smul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_right h hs

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def fitEnlargement (m₀ : ℕ) := M.gaugeConstant *
  (2*M.gaugeConstant*2^m₀ + M.gaugeConstant*(1+M.productTileRadius))

def fitRadius (m₀ : ℕ) := M.gaugeConstant*(1+M.fitEnlargement m₀)

theorem fitRadius_nonneg (m₀ : ℕ) : 0 ≤ M.fitRadius m₀ := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hR := M.productTileRadius_nonneg
  unfold fitRadius fitEnlargement
  positivity

variable [M.AxisLaws]

theorem fitColumn_shift (first : Bool) (r : M.IncidenceRow) (c z : ℤ) :
    let side := if first then ProductTileSide.P else ProductTileSide.S
    M.gaugeDist (M.matrixPoint side (r,c)) (M.matrixPoint side (r,z)) = |(z:ℝ)-c| := by
  dsimp only
  rw [← M.historyPoint_integral first,← M.historyPoint_integral first,
    M.historyPoint_translate first c z,gaugeDist,mul_inv_cancel_right,M.historyTranslation_gauge]

variable {M} {α : Type*} {W : Finset M.IncidenceRow}

set_option maxHeartbeats 1000000 in
/-- Any record meeting the tile at a tested column stays inside D.
The entire product D × K lies in one uniformly enlarged ball. -/
theorem HistoryScheme.fit_enlargement (S : M.HistoryScheme W α)
    (hrow : ∀ x, S.rows x = M.historyRealRow x.val) {s : ℕ} (hs : 0 < s)
    (k n : ℕ) (ht : S.time k = s) (i : M.ProductTileIndex) :
    let side := if S.first then ProductTileSide.P else ProductTileSide.S
    let K := testColumn (S.endpoint k) s
    let g := M.latticeReal (M.productTileAnchor side s i)
    ∃ D : Finset M.IncidenceRow,
      (∀ p ∈ D ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ M.fitRadius S.m₀*s) ∧
      ∀ z ∈ K, ∀ w, 0 < (S.experiment k n).weight w →
        ∀ x ∈ (S.experiment k n).compatible w, (x.val,z) ∈ M.productTile side s i →
        ∀ y ∈ (S.experiment k n).compatible w, y.val ∈ D := by
  intro side K g
  let c := S.endpoint k
  let D := W.filter fun r =>
    M.gaugeDist (M.matrixPoint side (r,c)) g ≤ M.fitEnlargement S.m₀*s
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hdist (r : M.IncidenceRow) (z : ℤ) (hz : z ∈ K) :
      M.gaugeDist (M.matrixPoint side (r,c)) (M.matrixPoint side (r,z)) ≤ s :=
    (M.fitColumn_shift S.first r c z).trans_le (testColumn_dist hz)
  refine ⟨D,?_,?_⟩
  · rintro ⟨r,z⟩ hp
    obtain ⟨hr,hz⟩ := mem_product.mp hp
    refine (M.gaugeDist_triangle _ (M.matrixPoint side (r,c)) g).trans ?_
    rw [M.gaugeDist_symm _ (M.matrixPoint side (r,c))]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hdist r z hz) (mem_filter.mp hr).2)
      hG.le).trans_eq ?_
    unfold fitRadius
    ring
  intro z hz w hw x hx hx' y hy
  have hxy := S.compatible_diameter w hw hy hx
  rw [hrow,hrow,M.historyPoint_integral,M.historyPoint_integral,HistoryScheme.radius,ht] at hxy
  have hp : (2 : ℝ)^(-((n : ℤ)-S.m₀)) ≤ 2^S.m₀ := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have ha := (M.gaugeDist_triangle _ (M.matrixPoint side (x.val,z)) g).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hdist x.val z hz)
      (M.productTile_point_bound side hs i hx')) hG.le)
  refine mem_filter.mpr ⟨y.property,?_⟩
  refine (M.gaugeDist_triangle _ (M.matrixPoint side (x.val,c)) g).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hxy.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity))
      (by positivity))) ha) hG.le).trans_eq ?_
  unfold fitEnlargement
  ring

end GradedModel
end NilpotentActions

namespace NilpotentActions.GradedModel


variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Counting norm on any subset of a ball, even for a one-point
column intersection. Only whole tiles receive probability measure. -/
theorem fit_counting_norm (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (F : M.EntryKernel) {σ A : ℝ} (hσ : 0 ≤ σ) (hA : 0 ≤ A)
    (g : M.Point ℝ) (B : Finset M.IncidenceRow) (K : Finset ℤ)
    (hW : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*s)
    (hF : ∀ i, tileProbabilityNorm (M.tileMatrix side s i F) ≤ σ) :
    tileCountingNorm (entryMatrix B K F) ≤
      M.windowPackingConstant M.productTileDiameter A * (σ * Real.sqrt ((s:ℝ)^M.homogeneousDimension)) := by
  have hc := M.meetingTiles_card side hs hA g (B ×ˢ K) hW
  rw [M.entryMatrix_sum_meeting side hs]
  refine (tileCountingNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ M.meetingTiles side hs (B ×ˢ K),
          σ * Real.sqrt ((s:ℝ)^M.homogeneousDimension) := by
      refine sum_le_sum fun i _ => (overlapMatrix_countingNorm_le _ _ _ _ _).trans ?_
      have h := hF i
      rw [M.tileProbabilityNorm_tileMatrix,M.productTile_card,Nat.cast_pow] at h
      exact (div_le_iff₀ (by positivity)).mp h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

def kernelFitCost (A : ℝ) (L : ℕ) :=
  M.windowPackingConstant M.productTileDiameter A * Real.sqrt ((L:ℝ)^M.homogeneousDimension)

omit [M.AxisLaws] in
theorem kernelFitCost_nonneg {A : ℝ} (hA : 0 ≤ A) (L : ℕ) : 0 ≤ M.kernelFitCost A L :=
  mul_nonneg (M.windowPackingConstant_nonneg M.productTileDiameter_nonneg hA) (Real.sqrt_nonneg _)

theorem fit_counting_both (side : ProductTileSide) {L N k : ℕ} (hL : 2 ≤ L) (hk : k ≤ N)
    (F : M.EntryKernel) {σ A : ℝ} (hσ : 0 ≤ σ) (hA : 0 ≤ A)
    (g : M.Point ℝ) (B : Finset M.IncidenceRow) (K : Finset ℤ)
    (hW : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*scale L N (k+1)) :
    let P := M.truncateLevels side hL N F σ
    let H := M.kernelFitCost A L * (σ * Real.sqrt ((scale L N (k+1):ℝ)^M.homogeneousDimension))
    tileCountingNorm (entryMatrix B K (P (k+1))) ≤ H ∧
    tileCountingNorm (entryMatrix B K (P (k+2))) ≤ H := by
  intro P H
  have he : scale L N k = L*scale L N (k+1) := by
    unfold scale
    rw [show N+1-k = N+1-(k+1)+1 by omega,pow_succ']
  have hW' : ∀ p ∈ B ×ˢ K, M.gaugeDist (M.matrixPoint side p) g ≤ A*scale L N k := by
    intro p hp
    refine (hW p hp).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [he]
    exact_mod_cast Nat.le_mul_of_pos_left _ (show 0 < L by omega)
  constructor
  · refine (M.fit_counting_norm side (truncationScale_pos hL N k) (P (k+1)) hσ hA g B K hW'
      (M.truncateLevels_norm side hL N F hσ k)).trans_eq ?_
    unfold H kernelFitCost
    rw [he,Nat.cast_mul,mul_pow,Real.sqrt_mul (by positivity)]
    ring
  · refine (M.fit_counting_norm side (truncationScale_pos hL N (k+1)) (P (k+2)) hσ hA g B K hW
      (M.truncateLevels_norm side hL N F hσ (k+1))).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_right (M.windowPackingConstant_nonneg M.productTileDiameter_nonneg hA)
      (Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem tileCountingNorm_sub {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (A B : Matrix R Z ℂ) : tileCountingNorm (A-B) ≤ tileCountingNorm A + tileCountingNorm B := by
  unfold tileCountingNorm
  rw [map_sub]
  exact norm_sub_le A.toEuclideanLin.toContinuousLinearMap B.toEuclideanLin.toContinuousLinearMap

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def fitUpdate (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (W : Finset M.IncidenceRow) (K : Finset ℤ) (F G : M.EntryKernel) :=
  overlapMatrix W K (M.productTileRows side s i) (tileInterval s i.col) (F-G)

theorem fitUpdate_rank (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L)
    (N k : ℕ) (F : M.EntryKernel) (σ : ℝ)
    (W : Finset M.IncidenceRow) (K : Finset ℤ) (i : M.ProductTileIndex) :
    let P := M.truncateLevels side hL N F σ
    let s := scale L N k
    tileLinearRank (M.fitUpdate side s i W K (P k) (P (k+1))) ≤
      M.deletedTileRank side s i (P k) σ := by
  intro P s
  refine (overlapMatrix_rank_le W K (M.productTileRows side s i)
    (tileInterval s i.col) (P k-P (k+1))).trans_eq ?_
  exact M.truncateLevels_rank side hL N F σ k i

variable [M.AxisLaws]

theorem fitUpdate_norm (side : ProductTileSide) {L N k : ℕ} (hL : 2 ≤ L) (hk : k ≤ N)
    (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (W : Finset M.IncidenceRow) (K : Finset ℤ) (i : M.ProductTileIndex) :
    let P := M.truncateLevels side hL N F σ
    let s := scale L N (k+1)
    tileCountingNorm (M.fitUpdate side s i W K (P (k+1)) (P (k+2))) ≤
      2 * (M.kernelFitCost M.productTileRadius L *
        (σ * Real.sqrt ((s:ℝ)^M.homogeneousDimension))) := by
  intro P s
  let B := M.productTileRows side s i
  let J := tileInterval s i.col
  have h := M.fit_counting_both side hL hk F hσ M.productTileRadius_nonneg
    (M.latticeReal (M.productTileAnchor side s i)) B J
    (fun _ hp => M.productTile_point_bound side (truncationScale_pos hL N (k+1)) i hp)
  rw [two_mul]
  exact (overlapMatrix_countingNorm_le W K B J (P (k+1)-P (k+2))).trans
    ((tileCountingNorm_sub (entryMatrix B J (P (k+1))) (entryMatrix B J (P (k+2)))).trans
      (add_le_add h.1 h.2))

variable {M} {W : Finset M.IncidenceRow} {α V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

namespace HistoryScheme

variable (S : M.HistoryScheme W α)

def fitSide := if S.first then ProductTileSide.P else ProductTileSide.S

def columnFit (k n : ℕ) (F : S.Record k n → V →L[ℂ] EuclideanSpace ℂ W)
    (η : S.Record k n → ℝ) :=
  (S.experiment k n).averagedFit univ F η

set_option maxHeartbeats 1200000 in
omit [M.AxisLaws] in
theorem fitPairing_local (k n : ℕ) (K : Finset ℤ)
    (F : S.Record k n → V →L[ℂ] EuclideanSpace ℂ W) (η : S.Record k n → ℝ)
    (s : ℕ) (i : M.ProductTileIndex) (A B H : M.EntryKernel) (D : Finset M.IncidenceRow)
    (hD : ∀ z ∈ K, ∀ w, 0 < (S.experiment k n).weight w →
      ∀ x ∈ (S.experiment k n).compatible w, (x.val,z) ∈ M.productTile S.fitSide s i →
      ∀ y ∈ (S.experiment k n).compatible w, y.val ∈ D) :
    let U := M.fitUpdate S.fitSide s i W K A B
    fitPairing (S.columnFit k n F η) U (entryMatrix W K H) =
      fitPairing (S.columnFit k n F η) U (overlapMatrix W K D K H) := by
  intro U
  refine sum_congr rfl fun z _ => (S.experiment k n).averagedFit_local univ F η _ _ _ ?_
  intro w hw x hx hx' y hy
  have hx'' : (x.val,z.val) ∈ M.productTile S.fitSide s i := by
    rw [fitColumn_apply] at hx'
    by_contra h
    exact hx' (ite_eq_right h)
  have hy' := hD z.val z.property w hw x hx hx'' y hy
  rw [fitColumn_apply,fitColumn_apply]
  exact (ite_eq_left (mem_product.mpr ⟨hy',z.property⟩)).symm

end HistoryScheme

variable (M)

def fitPairCost (m₀ L : ℕ) :=
  2 * M.kernelFitCost M.productTileRadius L * M.kernelFitCost (M.fitRadius m₀) L

omit [M.AxisLaws] in
theorem fitPairCost_nonneg (m₀ L : ℕ) : 0 ≤ M.fitPairCost m₀ L :=
  mul_nonneg (mul_nonneg (by norm_num) (M.kernelFitCost_nonneg M.productTileRadius_nonneg _))
    (M.kernelFitCost_nonneg (M.fitRadius_nonneg _) _)

namespace HistoryScheme

variable {M} (S : M.HistoryScheme W α)

set_option maxHeartbeats 1800000 in
theorem fitPairing_update {L N k : ℕ} (hL : 2 ≤ L) (hk : k ≤ N)
    (A : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (n : ℕ) (i : M.ProductTileIndex)
    (hrow : ∀ x, S.rows x = M.historyRealRow x.val)
    (ht : S.time (k+1) = scale L N (k+1))
    (F : S.Record (k+1) n → V →L[ℂ] EuclideanSpace ℂ W) (η : S.Record (k+1) n → ℝ) :
    let s := scale L N (k+1)
    let side := S.fitSide
    let P := M.truncateLevels side hL N A σ
    let K := testColumn (S.endpoint (k+1)) s
    let U := M.fitUpdate side s i W K (P (k+1)) (P (k+2))
    let R := S.columnFit (k+1) n F η
    ∀ H : M.EntryKernel, H = P (k+1) ∨ H = P (k+2) →
      ‖fitPairing R U (entryMatrix W K H)‖ ≤
        (M.fitPairCost S.m₀ L * σ^2) *
          (((M.productTile side s i).card : ℝ)*M.deletedTileRank side s i (P (k+1)) σ) := by
  intro s side P K U R H hH
  obtain ⟨D,hD,hloc⟩ := S.fit_enlargement hrow (truncationScale_pos hL N (k+1)) (k+1) n ht i
  have hm := M.fit_counting_both side hL hk A hσ (M.fitRadius_nonneg S.m₀)
    (M.latticeReal (M.productTileAnchor side s i)) D K hD
  have hB : tileCountingNorm (overlapMatrix W K D K H) ≤
      M.kernelFitCost (M.fitRadius S.m₀) L * (σ * Real.sqrt ((s:ℝ)^M.homogeneousDimension)) := by
    refine (overlapMatrix_countingNorm_le W K D K H).trans ?_
    rcases hH with rfl | rfl
    · exact hm.1
    · exact hm.2
  rw [S.fitPairing_local _ _ _ _ _ _ _ _ _ _ D hloc]
  refine (fitPairing_bound R ((S.experiment (k+1) n).averagedFit_norm _ _ _) U _).trans ?_
  have hU := M.fitUpdate_norm side hL hk A hσ W K i
  have hr := M.fitUpdate_rank side hL N (k+1) A σ W K i
  refine (mul_le_mul (mul_le_mul (Nat.cast_le.mpr hr) hU (norm_nonneg _) (by positivity))
    hB (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hU))).trans_eq ?_
  rw [M.productTile_card,Nat.cast_pow,fitPairCost]
  dsimp only [P,s]
  ring_nf
  rw [Real.sq_sqrt (by positivity)]

end HistoryScheme
end GradedModel

namespace GradedModel


variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem fitUpdate_sum (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.IncidenceRow) (K : Finset ℤ)
    (A B : M.EntryKernel) (U : Finset M.MatrixEntry)
    (ha : M.entrySupported U A) (hb : M.entrySupported U B) :
    entryMatrix W K A - entryMatrix W K B =
      ∑ i ∈ M.meetingTiles side hs U, M.fitUpdate side s i W K A B := by
  ext r z
  let p : M.MatrixEntry := (r.val,z.val)
  obtain ⟨i,hp,hu⟩ := M.productTile_partition side hs r.val z.val
  rw [Matrix.sum_apply,sum_eq_single i]
  · change A p-B p = if p ∈ M.productTile side s i then A p-B p else 0
    rw [ite_eq_left hp]
  · intro j _ hji
    change (if p ∈ M.productTile side s j then _ else 0) = 0
    exact ite_eq_right fun h => hji (hu j h)
  · intro hi
    have hp' : p ∉ U := fun h => hi ((M.mem_meetingTiles side hs U i).mpr ⟨p,h,hp⟩)
    have hzA : A p = 0 := Classical.byContradiction fun h => hp' (ha p h)
    have hzB : B p = 0 := Classical.byContradiction fun h => hp' (hb p h)
    change (if p ∈ M.productTile side s i then A p-B p else 0) = 0
    rw [ite_eq_left hp,hzA,hzB,sub_zero]

theorem fitUpdate_disjoint (side : ProductTileSide) (s : ℕ)
    (i : M.ProductTileIndex) (W : Finset M.IncidenceRow) (K : Finset ℤ)
    (A B H : M.EntryKernel) (R : RowOperator W) (h : ¬(K ∩ tileInterval s i.col).Nonempty) :
    fitPairing R (M.fitUpdate side s i W K A B) (entryMatrix W K H) = 0 := by
  have hz : M.fitUpdate side s i W K A B = 0 := by
    ext r z
    change (if (r.val,z.val) ∈ M.productTile side s i then _ else 0) = 0
    exact ite_eq_right fun hp => h ⟨z.val,mem_inter.mpr ⟨z.property,(mem_product.mp hp).2⟩⟩
  simp [hz,fitPairing,fitColumn]


end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable {M} {W : Finset M.IncidenceRow}

/-- A column uses a single averaged fit on the physical rows for
every z in its interval. Designs can vary between intervals. -/
def IsColumnFit (α V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (side : ProductTileSide) (s k n m₀ : ℕ) (c : ℤ) (R : RowOperator W) : Prop :=
  ∃ (S : M.HistoryScheme W α)
    (F : S.Record k n → V →L[ℂ] EuclideanSpace ℂ W) (η : S.Record k n → ℝ),
    (∀ x, S.rows x = M.historyRealRow x.val) ∧ S.fitSide = side ∧
    S.time k = s ∧ S.endpoint k = c ∧ S.m₀ = m₀ ∧ R = S.columnFit k n F η

variable {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {side : ProductTileSide} {s k n m₀ : ℕ} {c : ℤ} {R : RowOperator W}

theorem IsColumnFit.positive (h : IsColumnFit (M := M) (W := W) α V side s k n m₀ c R) : R.IsPositive := by
  obtain ⟨S,F,η,_,_,_,_,_,rfl⟩ := h
  exact (S.experiment k n).averagedFit_positive univ F η

namespace HistoryScheme

variable (S : M.HistoryScheme W α)

def listFit (k n : ℕ) (F : List α → V →L[ℂ] EuclideanSpace ℂ W) (η : List α → ℝ) :=
  S.columnFit k n (fun w => F (S.assignedList w)) (fun w => η (S.assignedList w))

/-- On each test interval the difference of the mixed and updated energies
uses the same row operator on the old and new kernels. -/
theorem mixed_sub_actual (k n : ℕ) (K : Finset ℤ)
    (a : K → ℕ → List α → FrozenFit W V)
    (F : List α → V →L[ℂ] EuclideanSpace ℂ W) (η : List α → ℝ)
    (A B : M.EntryKernel)
    (hF : ∀ z f, (a z (k+1) f).design = F f)
    (hη : ∀ z f, (a z (k+1) f).penalty = η f)
    (hA : ∀ z f, (a z k f).data = fitColumn (entryMatrix W K A) z)
    (hB : ∀ z f, (a z (k+1) f).data = fitColumn (entryMatrix W K B) z) :
    (∑ z, S.mixed (a z) k n) - (∑ z, S.actual (a z) (k+1) n) =
      fitMatrixEnergy (S.listFit (k+1) n F η) (entryMatrix W K A) -
      fitMatrixEnergy (S.listFit (k+1) n F η) (entryMatrix W K B) := by
  simp only [mixed,actual,energy,replaceData,hF,hη,hA,hB,fitMatrixEnergy,listFit,columnFit,
    HistoryExperiment.averagedFit_form]

end HistoryScheme

variable (M)

def fitUpdateCost (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (W : Finset M.IncidenceRow) (K : Finset ℤ)
    (A B : M.EntryKernel) (R : RowOperator W) : ℝ :=
  let U := M.fitUpdate side s i W K A B
  ‖fitPairing R U (entryMatrix W K A)‖ + ‖fitPairing R U (entryMatrix W K B)‖

def fitLayerCost (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.IncidenceRow) (C : Finset ℤ) (U : Finset M.MatrixEntry)
    (A B : M.EntryKernel) (R : ℤ → RowOperator W) : ℝ :=
  ∑ c ∈ C, ∑ i ∈ M.meetingTiles side hs U, M.fitUpdateCost side s i W (testColumn c s) A B (R c)

theorem fitMatrixEnergy_update_bound (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.IncidenceRow) (K : Finset ℤ) (A B : M.EntryKernel) (R : RowOperator W)
    (hR : R.IsPositive) (U : Finset M.MatrixEntry) (ha : M.entrySupported U A)
    (hb : M.entrySupported U B) :
    |fitMatrixEnergy R (entryMatrix W K A)-fitMatrixEnergy R (entryMatrix W K B)| ≤
      ∑ i ∈ M.meetingTiles side hs U, M.fitUpdateCost side s i W K A B R := by
  rw [fitMatrixEnergy_sub hR,M.fitUpdate_sum side hs W K A B U ha hb,
    fitPairing_sum,fitPairing_sum]
  simp only [fitUpdateCost,sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _))
    ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)))

variable [M.AxisLaws]

set_option maxHeartbeats 1500000 in
theorem fitLayerCost_bound {L N : ℕ} (hL : 2 ≤ L) (hk : k ≤ N)
    (A : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ) (C : Finset ℤ) (U : Finset M.MatrixEntry)
    (R : ℤ → RowOperator W)
    (hd : Set.PairwiseDisjoint (↑C : Set ℤ) (fun c => testColumn c (scale L N (k+1))))
    (hfit : ∀ c ∈ C, IsColumnFit (M := M) (W := W) α V side (scale L N (k+1)) (k+1) n m₀ c (R c)) :
    let P := M.truncateLevels side hL N A σ
    let hs := truncationScale_pos hL N (k+1)
    M.fitLayerCost side hs W C U (P (k+1)) (P (k+2)) R ≤
      6 * (M.fitPairCost m₀ L * σ^2) * M.layerRankCost side hs U (P (k+1)) σ := by
  intro P hs
  let t := scale L N (k+1)
  rw [fitLayerCost,sum_comm,layerRankCost,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let b := (M.fitPairCost m₀ L * σ^2) *
    (((M.productTile side t i).card : ℝ) * M.deletedTileRank side t i (P (k+1)) σ)
  have hb : 0 ≤ b := by unfold b; positivity [M.fitPairCost_nonneg m₀ L]
  let T := C.filter fun c => (testColumn c t ∩ tileInterval t i.col).Nonempty
  have hcard : (T.card : ℝ) ≤ 3 := by exact_mod_cast testColumn_meeting_card C hs hd i.col
  have hz (c : ℤ) (hmem : c ∈ C) (hc : c ∉ T) :
      M.fitUpdateCost side t i W (testColumn c t) (P (k+1)) (P (k+2)) (R c) = 0 := by
    have hn : ¬(testColumn c t ∩ tileInterval t i.col).Nonempty :=
      fun h => hc (mem_filter.mpr ⟨hmem,h⟩)
    simp [fitUpdateCost,M.fitUpdate_disjoint side t i W _ _ _ _ _ hn]
  rw [← sum_subset (filter_subset _ _) hz]
  calc
    _ ≤ ∑ _c ∈ T, (b+b) := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨S,F,η,hrow,hside,ht,hc',hm,hr⟩ := hfit c (mem_filter.mp hc).1
      have hh := S.fitPairing_update hL hk A hσ n i hrow ht F η
      dsimp only at hh
      rw [hside,hc',hm] at hh
      rw [hr]
      exact add_le_add (hh _ (Or.inl rfl)) (hh _ (Or.inr rfl))
    _ ≤ 3*(b+b) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (add_nonneg hb hb)
    _ = _ := by unfold b t; ring

set_option maxHeartbeats 1600000 in
/-- The sum of the absolute values of
both pairings, with the absolute value taken separately on every tile
and test interval, is bounded uniformly in the lag, lists and penalties.
State k+1 is the truncated kernel at level k. -/
theorem fit_kernel_change (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ B : ℕ, 1 ≤ B ∧ ∃ H ≥ (0 : ℝ),
    ∀ {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      {D N K : ℕ}, K ≤ N → scale L N 0 ≤ D →
    ∀ (A : M.EntryKernel), M.entrySupported (M.matrixBox D) A → (∀ p, ‖A p‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (side : ProductTileSide) (W : Finset M.IncidenceRow)
      (n : ℕ) (C : ℕ → Finset ℤ) (R : ℕ → ℤ → RowOperator W),
      (∀ k < K, Set.PairwiseDisjoint (↑(C k) : Set ℤ)
        (fun c => testColumn c (scale L N (k+1)))) →
      (∀ k < K, ∀ c ∈ C k, IsColumnFit (M := M) (W := W) α V side (scale L N (k+1)) (k+1) n m₀ c (R k c)) →
      let P := M.truncateLevels side hL N A σ
      let T (k c) := testColumn c (scale L N (k+1))
      let U := M.matrixBox (B*D)
      let V₀ := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
      let cost := ∑ k ∈ range K, M.fitLayerCost side (truncationScale_pos hL N (k+1))
        W (C k) U (P (k+1)) (P (k+2)) (R k)
      (∑ k ∈ range K, ∑ c ∈ C k, |fitMatrixEnergy (R k c) (entryMatrix W (T k c) (P (k+1))) -
        fitMatrixEnergy (R k c) (entryMatrix W (T k c) (P (k+2)))|) ≤ cost ∧ cost ≤ H*V₀ := by
  obtain ⟨B,hB,h⟩ := M.truncate_levels
  let H := 6*M.fitPairCost m₀ L
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (M.fitPairCost_nonneg _ _)
  refine ⟨B,hB,H,hH,?_⟩
  intro α V _ _ _ D N K hK hD A hA ha σ hσ side W n C R hd hfit P T U V₀ cost
  have htr := (h side hL hD A hA ha hσ).1
  constructor
  · refine sum_le_sum fun k hk => sum_le_sum fun c hc => ?_
    have hk' := mem_range.mp hk
    exact M.fitMatrixEnergy_update_bound side (truncationScale_pos hL N (k+1)) W (T k c)
      (P (k+1)) (P (k+2)) (R k c) (hfit k hk' c hc).positive U
      (htr (k+1) (by omega)).1 (htr (k+2) (by omega)).1
  · let g (k) := M.layerRankCost side (truncationScale_pos hL N k) U (P k) σ
    have hg : (∑ k ∈ range K, g (k+1)) ≤ V₀/σ^2 := by
      refine le_trans ?_ (htr (K+1) (by omega)).2.2
      change _ ≤ ∑ k ∈ range (K+1), g k
      rw [sum_range_succ']
      exact le_add_of_nonneg_right (M.layerRankCost_nonneg _ _ _ _ _)
    calc
      cost ≤ ∑ k ∈ range K, 6*(M.fitPairCost m₀ L*σ^2)*g (k+1) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_range.mp hk
        exact M.fitLayerCost_bound (α := α) (V := V) hL (by omega : k ≤ N) A hσ.le (C k) U (R k)
          (hd k hk') (hfit k hk')
      _ ≤ 6*(M.fitPairCost m₀ L*σ^2)*(V₀/σ^2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hg (by positivity [M.fitPairCost_nonneg m₀ L])
      _ = H*V₀ := by unfold H; field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {J : Type*}

theorem changed_cover_sum (side : ProductTileSide) (S : Finset J) (n : J → ℕ)
    (Q : J → Finset M.MatrixEntry) (W : ℕ → Finset (M.Point ℤ))
    (hd : ∀ i ∈ S, ∀ j ∈ S, n i = n j → i ≠ j → Disjoint (Q i) (Q j))
    (hw : ∀ j ∈ S, (Q j).image (M.productTilePoint side) ⊆ W (n j)) :
    ∑ j ∈ S, ((Q j).card : ℝ) ≤ ∑ l ∈ S.image n, ((W l).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (g := n) (t := S.image n) (fun j hj => mem_image_of_mem n hj)]
  refine sum_le_sum fun l _ => ?_
  let T := S.filter (fun j => n j = l)
  have ht : Set.PairwiseDisjoint (↑T : Set J) Q := by
    intro i hi j hj hij
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,he'⟩ := mem_filter.mp hj
    exact hd i hi j hj (he.trans he'.symm) hij
  rw [← Nat.cast_sum,← card_biUnion ht]
  have hsub : (T.biUnion Q).image (M.productTilePoint side) ⊆ W l := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hq'⟩ := mem_biUnion.mp hq
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    rw [← he]
    exact hw j hj' (mem_image_of_mem _ hq')
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (M.productTilePoint side).injective] at hc
  exact Nat.cast_le.mpr hc

/-- Total and local marked-cell budgets use the same density parameter. -/
structure ChangeBudget (T : Finset M.CellLabel) (P : ℝ) (D : ℕ) : Prop where
  nonneg : 0 ≤ P
  total : ∑ q ∈ T, M.cellVolume q ≤ P*(D:ℝ)^M.homogeneousDimension
  localBound : ∀ m p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤
    P*((2:ℝ)^m)^M.homogeneousDimension

set_option maxHeartbeats 1300000 in
/-- At a given scale the exceptional product tiles are disjoint.
Summing the marked covers over all scales gives the packing bound. -/
theorem changed_chart_packing {A : ℝ} (hA : 0 < A) :
    ∃ C ≥ (0 : ℝ), ∀ (side : ProductTileSide) (S : Finset J) (s n : J → ℕ)
      (Q : J → Finset M.MatrixEntry) (U : J → Set (M.Point ℤ))
      {T : Finset M.CellLabel} {P : ℝ} {D : ℕ}, M.ChangeBudget T P D →
      (∀ j ∈ S, s j = 2^n j) →
      (∀ i ∈ S, ∀ j ∈ S, n i = n j → i ≠ j → Disjoint (Q i) (Q j)) →
      (∀ j ∈ S, M.markCrossing T (n j) (U j)) →
      (∀ j ∈ S, ∀ p ∈ Q j, ∀ x ∈ U j,
        M.gaugeDist (M.latticeReal x) (M.matrixPoint side p) < A*s j) →
      M.ChartPacking side s Q S (C*(P+1)) D := by
  obtain ⟨B,hB,hglobal⟩ := M.markCover_total hA
  obtain ⟨E,hE,hlocal⟩ := M.exceptionPacking hA
  let H := M.gaugeConstant*(A+1)
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant
    (le_add_of_nonneg_left hA.le)
  have hH' := zero_lt_one.trans_le hH
  let C := max B (E*H^M.homogeneousDimension)
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro side S s n Q U T P D hP hs hd he hnear
  have hp := hP.nonneg
  have hdist (j) (hj : j ∈ S) (z) (hz : z ∈ (Q j).image (M.productTilePoint side)) :
      ∀ x ∈ U j, M.gaugeDist (M.latticeReal x) (M.latticeReal z) < A*2^n j := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    intro x hx
    simpa only [hs j hj,Nat.cast_pow,Nat.cast_ofNat,matrixPoint] using hnear j hj p hp x hx
  constructor
  · refine (M.changed_cover_sum side S n Q (M.markCover hA T) hd
      (fun j hj => M.markCrossing_cover hA T (n j) (U j) (he j hj) _ (hdist j hj))).trans ?_
    refine (hglobal T (S.image n)).trans ((mul_le_mul_of_nonneg_left hP.total hB).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right zero_le_one) hp hC) (by positivity)
  intro g r hr
  let F := M.chartsMeetingBall side s Q S g r
  have hr' := zero_lt_one.trans_le hr
  have hsub : F ⊆ S := filter_subset _ _
  rcases F.eq_empty_or_nonempty with hem | hne
  · change (∑ j ∈ F, ((Q j).card:ℝ)) ≤ _
    rw [hem,sum_empty]
    positivity
  obtain ⟨a,ha,hmax⟩ := exists_max_image F n hne
  have hscale (j) (hj : j ∈ F) : (s j:ℝ) ≤ r := (mem_filter.mp hj).2.1
  have hm : (2:ℝ)^n a ≤ H*r := by
    have hh := hscale a ha
    rw [hs a (hsub ha),Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh.trans (le_mul_of_one_le_left hr'.le hH)
  obtain ⟨W,hw,hcover⟩ := hlocal (n a) hm hp g T (F.image n) (hP.localBound (n a))
  have hf (j) (hj : j ∈ F) : (Q j).image (M.productTilePoint side) ⊆ W (n j) := by
    refine hcover (n j) (hmax j hj) (U j) (he j (hsub hj)) ?_ _ (hdist j (hsub hj))
    intro x hx
    obtain ⟨p,hp,hpg⟩ := (mem_filter.mp hj).2.2
    refine (M.gaugeDist_triangle _ (M.matrixPoint side p) g).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add
      ((hnear j (hsub hj) p hp x hx).le.trans (mul_le_mul_of_nonneg_left (hscale j hj) hA.le))
      hpg) hG.le).trans_eq ?_
    unfold H
    ring
  refine (M.changed_cover_sum side F n Q W
    (fun i hi j hj => hd i (hsub hi) j (hsub hj)) hf).trans (hw.trans ?_)
  rw [mul_pow,show E*(P+1)*(H^M.homogeneousDimension*r^M.homogeneousDimension) =
    (E*H^M.homogeneousDimension)*(P+1)*r^M.homogeneousDimension by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem HistoryRefines.positive_parent {X Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
    {E : HistoryExperiment X Ω} {B : HistoryExperiment X Ψ} {p : Ψ → Ω}
    (h : HistoryRefines E B p) (w : Ψ) (hw : 0 < B.weight w) {x : X} (hx : x ∈ B.compatible w) :
    0 < E.weight (p w) := by
  have he : E.density (p w) x = E.weight (p w) := ite_eq_left (h.subset w hx)
  rw [← he,← h.push]
  exact lt_of_lt_of_le (show 0 < B.density w x by simpa [HistoryExperiment.density,hx] using hw)
    (single_le_sum (fun v _ => B.density_nonneg v x) (mem_filter.mpr ⟨mem_univ w,rfl⟩))

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Outside marked cells the list is inherited pointwise. The list itself
is shared by the histories for all columns and lags. -/
structure ChangeLists (α : Type*) where
  level : ℕ → ℕ
  anti : Antitone level
  physical : ℕ → M.Point ℤ → List α
  marks : Finset M.CellLabel
  marked : ℕ → M.Point ℤ → Prop
  contains : ∀ j p, marked j p → (level j,p) ∈ marks
  initial : ∀ x, ¬marked 0 (M.digitAddress (level 0) x) →
    physical 0 (M.digitAddress (level 0) x) = []
  step : ∀ j x, ¬marked (j+1) (M.digitAddress (level (j+1)) x) →
    physical (j+1) (M.digitAddress (level (j+1)) x) = physical j (M.digitAddress (level j) x)

def chargeRadius (m₀ L : ℕ) := M.gaugeConstant *
  (M.gaugeConstant*(M.gaugeConstant*(1+2^m₀)+1)*L + M.productTileRadius)

theorem chargeRadius_nonneg (m₀ L : ℕ) : 0 ≤ M.chargeRadius m₀ L := by
  unfold chargeRadius
  positivity [M.productTileRadius_nonneg,M.one_le_gaugeConstant]

def chargeCenter (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :=
  M.latticeReal (M.productTileAnchor side s i)

def chargeRegion (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) (R : ℝ) :=
  {p : M.Point ℤ | M.gaugeDist (M.latticeReal p) (M.chargeCenter side s i) ≤ R*s}

variable {M} {α : Type*}

namespace ChangeLists

variable (Z : M.ChangeLists α)

def exceptional (side : ProductTileSide) (s k : ℕ) (i : M.ProductTileIndex) (R : ℝ) :=
  M.markCrossing Z.marks (Z.level (k+1)) (M.chargeRegion side s i R)

theorem changed (k : ℕ) (U : Set (M.Point ℤ)) (x y : M.Point ℤ) (hx : x ∈ U) (hy : y ∈ U)
    (hne : Z.physical k (M.digitAddress (Z.level k) x) ≠
      Z.physical (k+1) (M.digitAddress (Z.level (k+1)) y)) :
    M.markCrossing Z.marks (Z.level (k+1)) U := by
  refine M.exceptionalListChart_crossing Z.marks Z.level (k+1)
    (fun _ h => Z.anti h.le) Z.marked (fun j _ => Z.contains j) U ?_
  by_contra h
  obtain ⟨v,hv⟩ := commonList _ Z.marked Z.physical [] Z.initial Z.step _ U h
  exact hne (((hv x hx).2 (Nat.succ_pos _)).trans (hv y hy).1.symm)

end ChangeLists

variable (M)

theorem candidate_lists {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ (Z : M.ChangeLists α) (side : ProductTileSide) (t : ℕ → ℕ),
      ∃ B : ℕ → M.ProductTileIndex → Finset (List α), ∀ k i,
        ((B k i).card:ℝ) ≤ C ∧ (t k = 2^Z.level (k+1) →
          ∀ x ∈ M.chargeRegion side (t k) i R, Z.physical k (M.digitAddress (Z.level k) x) ∈ B k i) := by
  obtain ⟨C,hC,h⟩ := M.oldLists_bound (V := List α) hR
  refine ⟨C,hC,?_⟩
  intro Z side t
  choose B hb hmem using fun (k : ℕ) (i : M.ProductTileIndex) =>
    h (Z.anti (Nat.le_succ k)) (M.chargeCenter side (t k) i) (Z.physical k)
  refine ⟨B,fun k i => ⟨hb k i,?_⟩⟩
  intro he x hx
  apply hmem k i x
  change _ ≤ R*(t k:ℝ) at hx
  rw [he]
  rwa [he,Nat.cast_pow,Nat.cast_ofNat] at hx

namespace HistoryScheme

variable {M} [M.AxisLaws] {W : Finset M.IncidenceRow} (S : M.HistoryScheme W α)

theorem selector_in_chargeRegion {s L k n : ℕ}
    (hrow : ∀ x, S.rows x = M.historyRealRow x.val)
    (ht : S.time k ≤ L*(s:ℝ)) (z : ℤ) (hz : |(z:ℝ)-S.endpoint k| ≤ S.time k)
    (w : S.Record k n) (hw : 0 < (S.experiment k n).weight w)
    {x : W} (hx : x ∈ (S.experiment k n).compatible w)
    {i : M.ProductTileIndex} (hs : 0 < s) (hi : (x.val,z) ∈ M.productTile S.fitSide s i) :
    ∃ p ∈ M.chargeRegion S.fitSide s i (M.chargeRadius S.m₀ L),
      S.assignedList w = S.physical k (M.digitAddress (S.level k) p) := by
  obtain ⟨q,hq⟩ := S.last_center w hw
  obtain ⟨_,hlabel,hd⟩ := hq x hx
  refine ⟨_,?_,hlabel⟩
  rw [hrow,M.historyPoint_integral] at hd
  have hshift := (M.fitColumn_shift S.first x.val (S.endpoint k) z).trans_le hz
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  let p := M.centerSelector S.first (S.endpoint k) q
  have hd' : M.gaugeDist (M.latticeReal p) (M.matrixPoint S.fitSide (x.val,z)) ≤
      M.gaugeConstant*(M.gaugeConstant*(1+2^S.m₀)+1)*(L*s) := by
    refine (M.gaugeDist_triangle _ _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add hd hshift) hG.le).trans ?_)
    rw [← add_one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  refine (M.gaugeDist_triangle _ (M.matrixPoint S.fitSide (x.val,z)) _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add hd' (M.productTile_point_bound S.fitSide hs i hi)) hG.le).trans_eq ?_
  unfold chargeRadius
  ring

end HistoryScheme
end GradedModel
end NilpotentActions

namespace NilpotentActions.GradedModel


variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def changeRadius (m₀ : ℕ) :=
  max M.productTileRadius (M.gaugeConstant*(1+M.fitRadius m₀))

theorem changeRadius_nonneg (m₀ : ℕ) : 0 ≤ M.changeRadius m₀ :=
  M.productTileRadius_nonneg.trans (le_max_left _ _)

def fitChangeRows (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (W : Finset M.IncidenceRow) (m₀ : ℕ) :=
  M.productTileRows side s i ∪ W.filter fun x => ∀ z ∈ tileInterval s i.col,
    M.gaugeDist (M.matrixPoint side (x,z)) (M.chargeCenter side s i) ≤ M.changeRadius m₀*s

def changeWindow (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (W : Finset M.IncidenceRow) (m₀ : ℕ) :=
  M.fitChangeRows side s i W m₀ ×ˢ tileInterval s i.col

def subRows (W D : Finset M.IncidenceRow) : Finset W := univ.filter fun x => x.val ∈ D

def changeDiameter (m₀ : ℕ) :=
  max 1 (2*M.gaugeConstant*(M.gaugeConstant*(1+M.changeRadius m₀)))

variable [M.AxisLaws]

theorem change_enlargement (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (W : Finset M.IncidenceRow) (m₀ : ℕ) :
    M.ChartEnlargement side s (M.changeRadius m₀) 1 (M.productTile side s i)
      (M.changeWindow side s i W m₀) (M.chargeCenter side s i) := by
  have h (p) (hp : p ∈ M.productTile side s i) :=
    (M.productTile_point_bound side hs i hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left M.productTileRadius
        (M.gaugeConstant*(1+M.fitRadius m₀))) (by positivity : 0 ≤ (s:ℝ)))
  refine ⟨h,?_,?_⟩
  · rintro ⟨x,z⟩ hp
    obtain ⟨hx,hz⟩ := mem_product.mp hp
    rcases mem_union.mp hx with hx | hx
    · exact h _ (mem_product.mpr ⟨hx,hz⟩)
    · exact (mem_filter.mp hx).2 z hz
  · have hsub : M.productTile side s i ⊆ M.changeWindow side s i W m₀ := by
      intro p hp
      exact mem_product.mpr ⟨mem_union_left _ (mem_product.mp hp).1,(mem_product.mp hp).2⟩
    rw [one_mul,← Nat.cast_pow,← M.productTile_card side s i]
    exact Nat.cast_le.mpr (card_le_card hsub)

namespace HistoryScheme

variable {M} {W : Finset M.IncidenceRow} {α : Type*} (S : M.HistoryScheme W α)

theorem in_changeRows {s k n : ℕ} (hs : 0 < s) (ht : S.time k = s)
    (hrow : ∀ x, S.rows x = M.historyRealRow x.val)
    {z : ℤ} (hz : z ∈ testColumn (S.endpoint k) s)
    (w : S.Record k n) (hw : 0 < (S.experiment k n).weight w)
    {x : W} (hx : x ∈ (S.experiment k n).compatible w)
    {i : M.ProductTileIndex} (hi : (x.val,z) ∈ M.productTile S.fitSide s i)
    {y : W} (hy : y ∈ (S.experiment k n).compatible w) :
    y.val ∈ M.fitChangeRows S.fitSide s i W S.m₀ := by
  obtain ⟨D,hD,hm⟩ := S.fit_enlargement hrow hs k n ht i
  have hd := hD (y.val,z) (mem_product.mpr ⟨hm z hz w hw x hx hi y hy,hz⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨y.property,?_⟩)
  intro z' hz'
  have hlt : |(z:ℝ)-z'| ≤ s := by
    have h := (mem_product.mp hi).2
    rw [← tileInterval_offset,mem_Ico] at h hz'
    exact_mod_cast (show |z-z'| ≤ (s:ℤ) by rw [abs_le]; omega)
  have hshift := (M.fitColumn_shift S.first y.val z' z).trans_le hlt
  refine (M.gaugeDist_triangle _ (M.matrixPoint S.fitSide (y.val,z)) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hshift hd)
    (zero_le_one.trans M.one_le_gaugeConstant)).trans ?_
  rw [← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem small_changeRows {s k : ℕ} (hs : 0 < s) (ht : S.time k = s)
    (hrow : ∀ x, S.rows x = M.historyRealRow x.val)
    {i : M.ProductTileIndex}
    (hmeet : (testColumn (S.endpoint k) s ∩ tileInterval s i.col).Nonempty) :
    S.Small k (M.changeDiameter S.m₀) (M.subRows W (M.fitChangeRows S.fitSide s i W S.m₀)) := by
  obtain ⟨z,hz⟩ := hmeet
  obtain ⟨hk,hj⟩ := mem_inter.mp hz
  let g := M.chargeCenter S.fitSide s i
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have h (x) (hx : x ∈ M.subRows W (M.fitChangeRows S.fitSide s i W S.m₀)) :
      M.gaugeDist (M.historyPoint S.first (S.endpoint k) (S.rows x)) g ≤
        M.gaugeConstant*(1+M.changeRadius S.m₀)*S.time k := by
    rw [ht,hrow,M.historyPoint_integral]
    have h₁ := (M.fitColumn_shift S.first x.val (S.endpoint k) z).trans_le (testColumn_dist hk)
    have h₂ := (M.change_enlargement S.fitSide hs i W S.m₀).enlarged (x.val,z)
      (mem_product.mpr ⟨(mem_filter.mp hx).2,hj⟩)
    refine (M.gaugeDist_triangle _ (M.matrixPoint S.fitSide (x.val,z)) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hG.le).trans_eq ?_
    ring
  intro x hx y hy
  refine (M.gaugeDist_triangle _ g _).trans ?_
  rw [M.gaugeDist_symm g]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h x hx) (h y hy)) hG.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (S.ht k)))
  exact le_of_eq (by ring)

end HistoryScheme
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Ω V : Type*} [Fintype X] [Fintype Ω] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def FrozenFit.clipped (a : FrozenFit X V) (D : Finset X) : FrozenFit X V :=
  {a with data := rowMask D a.data}

set_option maxHeartbeats 1300000 in
theorem historyEnergy_clip (E : HistoryExperiment X Ω) (w : Ω)
    (a : FrozenFit X V) (D : Finset X) (h : E.compatible w ⊆ D) :
    historyEnergy E w a.design a.penalty a.data =
      historyEnergy E w a.design a.penalty (a.clipped D).data := by
  let y := (a.clipped D).data
  have hz : weightedFitCoordinates (E.density w) (a.data-y) = 0 := by
    ext x
    change weightRoot (E.density w) x * (a.data x-rowMask D a.data x) = 0
    rw [rowMask_apply]
    by_cases hx : x ∈ E.compatible w
    · rw [ite_eq_left (h hx),sub_self,mul_zero]
    · simp [weightRoot,HistoryExperiment.density,hx]
  have h₁ := fitEnergy_support _ a.design a.penalty (a.data-y) a.data (Or.inl hz)
  have h₂ := fitEnergy_support _ a.design a.penalty y (a.data-y) (Or.inr hz)
  rw [inner_sub_left,sub_eq_zero] at h₁
  rw [map_sub,inner_sub_right,sub_eq_zero] at h₂
  exact congrArg Complex.re (h₁.trans h₂)

namespace GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {α : Type*} {W : Finset M.IncidenceRow}

/-- All quantities refer to a single physical column z. The tile scale
is the finer scale at k+1. -/
structure ChangePosition (S : M.HistoryScheme W α) (Z : M.ChangeLists α)
    (side : ProductTileSide) (z : ℤ) (s L k m₀ : ℕ) : Prop where
  rows : ∀ x, S.rows x = M.historyRealRow x.val
  first : S.fitSide = side
  depth : S.m₀ = m₀
  labels : S.physical = Z.physical
  levels : S.level = Z.level
  old : S.time k ≤ L*(s:ℝ)
  current : S.time (k+1) = s
  oldColumn : |(z:ℝ)-S.endpoint k| ≤ S.time k
  newColumn : z ∈ testColumn (S.endpoint (k+1)) s

namespace ChangeLists

variable (Z : M.ChangeLists α)

def tiles (side : ProductTileSide) (W : Finset M.IncidenceRow) (U : Finset ℤ)
    (s k L m₀ : ℕ) : Finset M.ProductTileIndex :=
  if hs : 0 < s then
    (M.meetingTiles side hs (W ×ˢ U)).filter fun i =>
      Z.exceptional side s k i (M.chargeRadius m₀ L)
  else ∅

end ChangeLists

namespace HistoryScheme

variable {S : M.HistoryScheme W α} {Z : M.ChangeLists α} {side : ProductTileSide}
  {z : ℤ} {s L k n m₀ : ℕ}

def tileCharge (S : M.HistoryScheme W α) (k n : ℕ) (D : Finset M.IncidenceRow)
    (a : FrozenFit W V) :=
  ∑ v : S.Record (k+1) n, S.energy (k+1) n v (a.clipped (M.subRows W D))

theorem tileCharge_nonneg (k n : ℕ) (D : Finset M.IncidenceRow) (a : FrozenFit W V) :
    0 ≤ S.tileCharge k n D a :=
  sum_nonneg fun v _ => (fitEnergy_bounds _ ((S.experiment (k+1) n).density_nonneg v)
    (a.clipped (M.subRows W D)).design (a.clipped (M.subRows W D)).penalty
    (a.clipped (M.subRows W D)).data).1

variable [M.AxisLaws]

namespace Segment

variable (T : S.Segment)

def previous (k n : ℕ) (hk : k < T.last) := S.lagParent k n ∘ T.spaceParent k n hk

set_option maxHeartbeats 1300000 in
theorem locate_change (hL : 1 ≤ L) (hs : 0 < s) (hk : k < T.last)
    (hp : ChangePosition S Z side z s L k m₀)
    (v : S.Record (k+1) n) (hw : 0 < (S.experiment (k+1) n).weight v)
    (hne : S.assignedList (T.previous k n hk v) ≠ S.assignedList v)
    {x : W} (hx : x ∈ (S.experiment (k+1) n).compatible v)
    {i : M.ProductTileIndex} (hi : (x.val,z) ∈ M.productTile side s i) :
    Z.exceptional side s k i (M.chargeRadius m₀ L) ∧
    (∃ p ∈ M.chargeRegion side s i (M.chargeRadius m₀ L),
      S.assignedList (T.previous k n hk v) = Z.physical k (M.digitAddress (Z.level k) p)) ∧
    (S.experiment (k+1) n).compatible v ⊆ M.subRows W (M.fitChangeRows side s i W m₀) ∧
    z ∈ tileInterval s i.col := by
  have h := (S.lagRefines k n).trans (T.spaceRefines k n hk)
  have ho := h.positive_parent v hw hx
  have hu := h.subset v hx
  have hi' := hi
  rw [← hp.first] at hi'
  obtain ⟨p,hp',h₁⟩ := S.selector_in_chargeRegion hp.rows hp.old z hp.oldColumn
    (T.previous k n hk v) ho hu hs hi'
  have ht : S.time (k+1) ≤ L*(s:ℝ) := hp.current.trans_le
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hL))
  have hz : |(z:ℝ)-S.endpoint (k+1)| ≤ S.time (k+1) :=
    (testColumn_dist hp.newColumn).trans_eq hp.current.symm
  obtain ⟨q,hq',h₂⟩ := S.selector_in_chargeRegion hp.rows ht z hz v hw hx hs hi'
  rw [hp.first,hp.depth] at hp' hq'
  rw [hp.labels,hp.levels] at h₁ h₂
  refine ⟨Z.changed k _ p q hp' hq' ?_,⟨p,hp',h₁⟩,?_,(mem_product.mp hi).2⟩
  · exact fun he => hne (h₁.trans (he.trans h₂.symm))
  · intro y hy
    rw [← hp.first,← hp.depth]
    exact mem_filter.mpr ⟨mem_univ _,S.in_changeRows hs hp.current hp.rows hp.newColumn v hw hx hi' hy⟩

set_option maxHeartbeats 1900000 in
/-- Only the old energy is charged.
On each tile restrict the data before extending to all finer records. -/
theorem changed_history_charge (hL : 1 ≤ L) (hs : 0 < s) (hk : k < T.last)
    (hp : ChangePosition S Z side z s L k m₀) {U : Finset ℤ} (hz : z ∈ U)
    (B : M.ProductTileIndex → Finset (List α))
    (hB : ∀ i, ∀ x ∈ M.chargeRegion side s i (M.chargeRadius m₀ L),
      Z.physical k (M.digitAddress (Z.level k) x) ∈ B i)
    (a : ℕ → List α → FrozenFit W V) (n : ℕ)
    (hf : ∀ f, (a k f).design = (a (k+1) f).design)
    (hη : ∀ f, (a k f).penalty = (a (k+1) f).penalty) :
    T.inherited a k n - S.mixed a k n ≤
      ∑ i ∈ Z.tiles side W U s k L m₀, ∑ f ∈ B i,
        if z ∈ tileInterval s i.col then
          S.tileCharge k n (M.fitChangeRows side s i W m₀) (a k f) else 0 := by
  let I := Z.tiles side W U s k L m₀
  let E := S.experiment (k+1) n
  let u (i : M.ProductTileIndex) (f : List α) :=
    (a k f).clipped (M.subRows W (M.fitChangeRows side s i W m₀))
  let H (v : S.Record (k+1) n) (i : M.ProductTileIndex) (f : List α) :=
    if z ∈ tileInterval s i.col then S.energy (k+1) n v (u i f) else 0
  have hH (v i f) : 0 ≤ H v i f := ite_nonneg
    (fitEnergy_bounds _ (E.density_nonneg v) (u i f).design (u i f).penalty (u i f).data).1 le_rfl
  let p := T.previous k n hk
  refine (T.inherited_sub_mixed a k n hk hf hη).trans ?_
  calc
    _ ≤ ∑ v ∈ univ.filter (fun v => S.assignedList (p v) ≠ S.assignedList v),
          ∑ i ∈ I, ∑ f ∈ B i, H v i f := by
      refine sum_le_sum fun v hv => ?_
      have hpos : 0 ≤ ∑ i ∈ I, ∑ f ∈ B i, H v i f :=
        sum_nonneg fun i _ => sum_nonneg fun f _ => hH v i f
      rcases (E.nonneg v).eq_or_lt with hw | hw
      · unfold energy
        rw [historyEnergy_zero_density E v (fun x => by simp [HistoryExperiment.density,← hw])]
        exact hpos
      rcases (E.compatible v).eq_empty_or_nonempty with he | ⟨x,hx⟩
      · unfold energy
        rw [historyEnergy_empty E v he]
        exact hpos
      obtain ⟨i,hi,_⟩ := M.productTile_partition side hs x.val z
      obtain ⟨he,⟨r,hr,hr'⟩,hsub,hz'⟩ := T.locate_change hL hs hk hp v hw (mem_filter.mp hv).2 hx hi
      have hi' : i ∈ I := by
        rw [show I = Z.tiles side W U s k L m₀ from rfl,ChangeLists.tiles,dite_eq_left hs]
        exact mem_filter.mpr ⟨(M.mem_meetingTiles side hs _ i).mpr
          ⟨_,mem_product.mpr ⟨x.property,hz⟩,hi⟩,he⟩
      have hb : S.assignedList (p v) ∈ B i := hr'.symm ▸ hB i r hr
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ f ∈ B i, H v i f)
        (fun i _ => sum_nonneg fun f _ => hH v i f) hi')
      refine le_trans ?_ (single_le_sum (f := H v i) (fun f _ => hH v i f) hb)
      rw [show H v i (S.assignedList (p v)) = S.energy (k+1) n v (u i (S.assignedList (p v))) from
        ite_eq_left hz']
      exact (historyEnergy_clip E v (a k (S.assignedList (p v))) _ hsub).le
    _ ≤ ∑ v, ∑ i ∈ I, ∑ f ∈ B i, H v i f :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
        sum_nonneg fun i _ => sum_nonneg fun f _ => hH v i f
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      by_cases hi : z ∈ tileInterval s i.col
      · simp only [H,hi,ite_true,tileCharge,u]
      · simp [H,hi]

end Segment
end HistoryScheme
end GradedModel
end NilpotentActions

namespace NilpotentActions.GradedModel


variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev ChangeIndex := Σ _ : ℕ, M.ProductTileIndex

def ChangeLists.tileFamily {α : Type*} {M : GradedModel d} [M.ProductLaws]
    (Z : M.ChangeLists α) (side : ProductTileSide) (W : Finset M.IncidenceRow)
    (U : Finset ℤ) (L N K m₀ : ℕ) : Finset M.ChangeIndex :=
  (range K).sigma fun k => Z.tiles side W U (scale L N (k+1)) k L m₀

variable [M.AxisLaws]

set_option maxHeartbeats 1300000 in
theorem changed_tiles_packed (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {α : Type*} (Z : M.ChangeLists α)
      (side : ProductTileSide) (W : Finset M.IncidenceRow) (U : Finset ℤ)
      {N K D : ℕ} {P : ℝ}, K ≤ N → M.ChangeBudget Z.marks P D →
      (∀ k < K, scale L N (k+1) = 2^Z.level (k+1)) →
      let s := fun j : M.ChangeIndex => scale L N (j.1+1)
      M.ChartPacking side s (fun j => M.productTile side (s j) j.2)
        (Z.tileFamily side W U L N K m₀) (C*(P+1)) D := by
  let R := M.chargeRadius m₀ L
  let A := M.gaugeConstant*(R+M.productTileRadius)+1
  have hR : 0 ≤ R := M.chargeRadius_nonneg _ _
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hA : 0 < A := by unfold A; positivity [M.productTileRadius_nonneg]
  obtain ⟨C,hC,h⟩ := M.changed_chart_packing (J := M.ChangeIndex) hA
  refine ⟨C,hC,?_⟩
  intro α Z side W U N K D P hK hP he s
  let B := Z.tileFamily side W U L N K m₀
  have hk (j : M.ChangeIndex) (hj : j ∈ B) : j.1 < K :=
    mem_range.mp (mem_sigma.mp hj).1
  have hscale (j) (hj : j ∈ B) : s j = 2^Z.level (j.1+1) := he j.1 (hk j hj)
  have hs (j) : 0 < s j := truncationScale_pos hL N (j.1+1)
  refine h side B s (fun j => Z.level (j.1+1)) _
    (fun j => M.chargeRegion side (s j) j.2 R) hP hscale ?_ ?_ ?_
  · intro i hi j hj hij hne
    have ht : s i = s j := (hscale i hi).trans ((congrArg (fun m : ℕ => 2^m) hij).trans
      (hscale j hj).symm)
    have heq : N+1-(i.1+1) = N+1-(j.1+1) :=
      (pow_right_injective₀ (show 0 < L by omega) (by omega)) ht
    have ha := hk i hi
    have hb := hk j hj
    have hij' : i.1 = j.1 := by omega
    rw [ht]
    apply M.productTile_disjoint side (hs j)
    intro he'
    exact hne (Sigma.ext hij' (heq_of_eq he'))
  · intro j hj
    have hj' := (mem_sigma.mp hj).2
    unfold ChangeLists.tiles at hj'
    rw [dite_eq_left (hs j)] at hj'
    exact (mem_filter.mp hj').2
  · intro j _ p hp x hx
    have hd := M.productTile_point_bound side (hs j) j.2 hp
    rw [M.gaugeDist_symm] at hd
    refine (M.gaugeDist_triangle _ (M.chargeCenter side (s j) j.2) _).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hx hd) hG.le) ?_
    rw [← add_mul,← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_add_one _) (by exact_mod_cast hs j)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem min_le_geometric {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hε : 0 < ε) (he : ε < 1) :
    min p q ≤ p^(1-ε)*q^ε := by
  have h := le_min hp hq
  have ha := sub_nonneg.mpr he.le
  refine le_trans ?_ (mul_le_mul
    (Real.rpow_le_rpow h (min_le_left p q) ha)
    (Real.rpow_le_rpow h (min_le_right p q) hε.le)
    (Real.rpow_nonneg h _) (Real.rpow_nonneg hp _))
  rw [← Real.rpow_add_of_nonneg h ha hε.le,sub_add_cancel,Real.rpow_one]

def traceLag (b n m₀ : ℕ) (ε : ℝ) :=
  (2:ℝ)^((b:ℝ)*ε*((n:ℝ)-m₀))

def traceScale (b n m₀ : ℕ) (ε r σ : ℝ) :=
  r^ε * traceLag b n m₀ ε * σ^(2*ε)

theorem traceScale_nonneg (b n m₀ : ℕ) (ε : ℝ) {r σ : ℝ} (hr : 0 ≤ r) (hσ : 0 ≤ σ) :
    0 ≤ traceScale b n m₀ ε r σ := by unfold traceScale traceLag; positivity

theorem trace_lag_interpolation (b n m₀ : ℕ) {ε r σ p : ℝ} (hr : 0 ≤ r)
    (hσ : 0 ≤ σ) (hp : 0 ≤ p) (hε : 0 < ε) (he : ε < 1) :
    min p (r * 2^(b*(n-m₀)) * σ^2) ≤
      (2:ℝ)^((b:ℝ)*ε*m₀) * traceScale b n m₀ ε r σ * (1+p^(1-ε)) := by
  have hl : ((2:ℝ)^(b*(n-m₀)))^ε ≤ (2:ℝ)^((b:ℝ)*ε*m₀) * traceLag b n m₀ ε := by
    rw [traceLag,← Real.rpow_add (by norm_num),← Real.rpow_natCast_mul (by norm_num),Nat.cast_mul]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hb : ((n-m₀ : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m₀
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg b)) hε.le) ?_
    exact le_of_eq (by ring)
  refine (min_le_geometric hp (by positivity) hε he).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hr (by positivity)]
  have hσ' : (σ^2)^ε = σ^(2*ε) := by
    simpa using (Real.rpow_natCast_mul hσ 2 ε).symm
  rw [hσ']
  refine (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hr ε))
      (Real.rpow_nonneg hσ _)) (by positivity) (by positivity)).trans_eq ?_
  unfold traceScale
  ring

variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]

theorem fitMatrixEnergy_le_mass (P : RowOperator X) (hp : ‖P.toContinuousLinearMap‖ ≤ 1)
    (A : Matrix X Z ℂ) : fitMatrixEnergy P A ≤ matrixHSsq A := by
  rw [matrixHSsq_eq_sum_column_norms]
  refine sum_le_sum fun z _ => ?_
  have h : ‖P (fitColumn A z)‖ ≤ ‖fitColumn A z‖ :=
    (P.toContinuousLinearMap.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq,← EuclideanSpace.basisFun_apply]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem fitMatrixEnergy_le_trace {P : RowOperator X} (hp : P.IsPositive)
    (A : Matrix X Z ℂ) :
    fitMatrixEnergy P A ≤ (LinearMap.trace ℂ _ P).re * (tileCountingNorm A)^2 := by
  have h := re_trace_positive_comp_gram_le P hp A.toEuclideanLin
  rw [← LinearMap.comp_assoc,LinearMap.trace_comp_comm',
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun Z ℂ),map_sum] at h
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right] at h
  exact h

variable {Y : Type*} {I : Type*}

omit [Fintype X] [Fintype Z] [DecidableEq Z] in
theorem overlapMatrix_energy_le [DecidableEq Y] [DecidableEq I] (W D : Finset Y) (K J : Finset I) (A : Y × I → ℂ) :
    matrixHSsq (overlapMatrix W K D J A) ≤ ∑ p ∈ D ×ˢ J, ‖A p‖^2 := by
  let f (p : Y × I) := if p ∈ D ×ˢ J then ‖A p‖^2 else 0
  calc
    _ = ∑ p ∈ W ×ˢ K, f p := by
      rw [sum_product,sum_subtype W (fun _ => Iff.rfl)]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_subtype K (fun _ => Iff.rfl)]
      refine sum_congr rfl fun z _ => ?_
      simp only [overlapMatrix,Matrix.of_apply,f]
      split <;> simp
    _ ≤ _ := by
      unfold f
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        (fun _ _ _ => sq_nonneg _)


namespace GradedModel

variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def listColumn (A : M.EntryKernel) (W : Finset M.IncidenceRow) (z : ℤ) :
    EuclideanSpace ℂ W := WithLp.toLp 2 (fun x => A (x.val,z))

namespace HistoryScheme

variable (S : M.HistoryScheme W α)

def restrictedCost (k n : ℕ) (D : Finset M.IncidenceRow) (K J : Finset ℤ)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ) (A : M.EntryKernel) :=
  fitMatrixEnergy (S.columnFit (k+1) n (fun _ => F) (fun _ => η)) (overlapMatrix W K D J A)

theorem restrictedCost_disjoint (k n : ℕ) (D : Finset M.IncidenceRow) (K J : Finset ℤ)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ) (A : M.EntryKernel) (h : ¬(K ∩ J).Nonempty) :
    S.restrictedCost k n D K J F η A = 0 := by
  have hz : overlapMatrix W K D J A = 0 := by
    ext x z
    exact ite_eq_right (fun hp => h ⟨z.val,mem_inter.mpr ⟨z.property,(mem_product.mp hp).2⟩⟩)
  simp [restrictedCost,hz,fitMatrixEnergy,fitColumn]

theorem restrictedCost_eq (k n : ℕ) (D : Finset M.IncidenceRow) (K J : Finset ℤ)
    (F : V →L[ℂ] EuclideanSpace ℂ W) {η : ℝ} (hη : 0 ≤ η) (A : M.EntryKernel) :
    S.restrictedCost k n D K J F η A =
      ∑ z ∈ K, if z ∈ J then S.tileCharge k n D
        (FrozenFit.mk F η hη (listColumn A W z)) else 0 := by
  rw [restrictedCost,fitMatrixEnergy,sum_subtype K (fun _ => Iff.rfl)]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z.val ∈ J
  · have he : fitColumn (overlapMatrix W K D J A) z = rowMask (M.subRows W D) (listColumn A W z) := by
      ext x
      rw [fitColumn_apply,rowMask_apply]
      simp [overlapMatrix,subRows,hz,listColumn]
    rw [ite_eq_left hz,he,columnFit,HistoryExperiment.averagedFit_form]
    rfl
  · have he : fitColumn (overlapMatrix W K D J A) z = 0 := by
      ext x
      simp [overlapMatrix,hz]
    simp [hz,he]

set_option maxHeartbeats 1300000 in
theorem restrictedCost_mass (k n : ℕ) (D : Finset M.IncidenceRow) (K J : Finset ℤ)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ) (A : M.EntryKernel) :
    S.restrictedCost k n D K J F η A ≤ M.entryEnergy (D ×ˢ J) A :=
  by
    unfold restrictedCost columnFit entryEnergy
    refine (fitMatrixEnergy_le_mass _ ?_ _).trans (overlapMatrix_energy_le W D K J A)
    exact (S.experiment (k+1) n).averagedFit_norm univ _ _

theorem restrictedCost_trace (k n : ℕ) (D : Finset M.IncidenceRow) (K J : Finset ℤ)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ) (A : M.EntryKernel) :
    S.restrictedCost k n D K J F η A ≤
      ((Module.finrank ℂ V : ℝ) * (S.experiment (k+1) n).hit (M.subRows W D)) *
        (tileCountingNorm (entryMatrix D J A))^2 := by
  let E := S.experiment (k+1) n
  let P := E.averagedFit univ (fun _ => F) (fun _ => η)
  let P' := rowCompression (M.subRows W D) P
  let B := overlapMatrix W K D J A
  have he (z : K) : rowMask (M.subRows W D) (fitColumn B z) = fitColumn B z := by
    ext x
    rw [rowMask_apply,fitColumn_apply]
    by_cases hx : x.val ∈ D <;> simp [B,overlapMatrix,subRows,hx]
  have heq : S.restrictedCost k n D K J F η A = fitMatrixEnergy P' B := by
    refine sum_congr rfl fun z _ => ?_
    rw [show P' = rowCompression (M.subRows W D) P from rfl,rowCompression_inner,he]
    rfl
  rw [heq]
  refine (fitMatrixEnergy_le_trace (rowCompression_positive _
    (E.averagedFit_positive univ (fun _ => F) (fun _ => η))) B).trans ?_
  exact mul_le_mul (E.averagedFit_trace _ _ _ _)
    (pow_le_pow_left₀ (norm_nonneg _) (overlapMatrix_countingNorm_le _ _ _ _ _) 2)
    (sq_nonneg _) (mul_nonneg (by positivity) (E.hit_nonneg _))

end HistoryScheme
end GradedModel
end NilpotentActions

namespace NilpotentActions.GradedModel


variable {d : ℕ} {M : GradedModel d} [M.ProductLaws] {W : Finset M.IncidenceRow}
  {U : Finset ℤ} {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {side : ProductTileSide} {Z : M.ChangeLists α} {L N K m₀ : ℕ}

/-- At level k, the labels and row densities agree up to reindexing.
No condition is imposed on the finer endpoints inside that interval. -/
def HistoryScheme.SameRecords (S T : M.HistoryScheme W α) (k : ℕ) : Prop :=
  ∀ n, ∃ e : S.Record k n ≃ T.Record k n, ∀ v,
    S.assignedList v = T.assignedList (e v) ∧
    (S.experiment k n).density v = (T.experiment k n).density (e v)

theorem HistoryScheme.SameRecords.energy_sum {S T : M.HistoryScheme W α} {k : ℕ}
    (h : S.SameRecords T k) (n : ℕ) (a : List α → FrozenFit W V) :
    ∑ v : S.Record k n, S.energy k n v (a (S.assignedList v)) =
    ∑ v : T.Record k n, T.energy k n v (a (T.assignedList v)) := by
  obtain ⟨e,he⟩ := h n
  refine Fintype.sum_equiv e _ _ fun v => ?_
  simp only [HistoryScheme.energy,historyEnergy,(he v).1,(he v).2]

/-- A finite union of complete test intervals at every retained level. -/
structure FitGrid (Z : M.ChangeLists α) (side : ProductTileSide)
    (W : Finset M.IncidenceRow) (U : Finset ℤ) (L N K m₀ : ℕ) where
  S : ℤ → M.HistoryScheme W α
  T : ∀ z, (S z).Segment
  last : ∀ z ∈ U, (T z).last = K
  C : ℕ → Finset ℤ
  size : ∀ k < K, scale L N (k+1) = 2^Z.level (k+1)
  disjoint : ∀ k < K, Set.PairwiseDisjoint (↑(C k) : Set ℤ)
    (fun c => testColumn c (scale L N (k+1)))
  cover : ∀ k < K, (C k).biUnion (fun c => testColumn c (scale L N (k+1))) = U
  endpoint : ∀ k < K, ∀ c ∈ C k, (S c).endpoint (k+1) = c
  same : ∀ k < K, ∀ c ∈ C k, ∀ z ∈ testColumn c (scale L N (k+1)), (S z).SameRecords (S c) (k+1)
  position : ∀ k < K, ∀ z ∈ U, ChangePosition (S z) Z side z (scale L N (k+1)) L k m₀
  coherent : ∀ k < K, ∀ c ∈ C k, (S c).Coherent L (k+1)

def kernelData (P : ℕ → M.EntryKernel)
    (F : List α → V →L[ℂ] EuclideanSpace ℂ W) {η : List α → ℝ} (hη : ∀ f, 0 ≤ η f)
    (z : ℤ) (k : ℕ) (f : List α) : FrozenFit W V :=
  ⟨F f,η f,hη f,listColumn (P (k+1)) W z⟩

namespace FitGrid

variable (G : FitGrid Z side W U L N K m₀)

theorem endpoint_mem (hL : 2 ≤ L) {k : ℕ} (hk : k < K) {c : ℤ} (hc : c ∈ G.C k) :
    c ∈ U := by
  rw [← G.cover k hk]
  refine mem_biUnion.mpr ⟨c,hc,mem_Ico.mpr ⟨le_rfl,?_⟩⟩
  have hs := truncationScale_pos hL N (k+1)
  omega

theorem sum_columns {k : ℕ} (hk : k < K) (f : ℤ → ℝ) :
    ∑ z ∈ U, f z = ∑ c ∈ G.C k, ∑ z ∈ testColumn c (scale L N (k+1)), f z := by
  rw [← sum_biUnion (G.disjoint k hk),G.cover k hk]

def inheritedChange (P : ℕ → M.EntryKernel)
    (F : List α → V →L[ℂ] EuclideanSpace ℂ W) {η : List α → ℝ} (hη : ∀ f, 0 ≤ η f)
    (k n : ℕ) : ℝ :=
  ∑ z ∈ U, ((G.T z).inherited (kernelData P F hη z) k n -
    (G.S z).mixed (kernelData P F hη z) k n)

def oneListCost (k n : ℕ) (i : M.ProductTileIndex)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ) (A : M.EntryKernel) :=
  let s := scale L N (k+1)
  let D := M.fitChangeRows side s i W m₀
  ∑ c ∈ G.C k, (G.S c).restrictedCost k n D (testColumn c s) (tileInterval s i.col) F η A

theorem oneListCost_eq {k : ℕ} (hk : k < K) (n : ℕ) (i : M.ProductTileIndex)
    (F : V →L[ℂ] EuclideanSpace ℂ W) {η : ℝ} (hη : 0 ≤ η) (A : M.EntryKernel) :
    let s := scale L N (k+1)
    G.oneListCost k n i F η A =
      ∑ z ∈ U, if z ∈ tileInterval s i.col then (G.S z).tileCharge k n
        (M.fitChangeRows side s i W m₀) (FrozenFit.mk F η hη (listColumn A W z)) else 0 := by
  intro s
  rw [G.sum_columns hk]
  refine sum_congr rfl fun c hc => ?_
  rw [HistoryScheme.restrictedCost_eq _ _ _ _ _ _ _ hη]
  refine sum_congr rfl fun z hz => ?_
  unfold s
  by_cases hj : z ∈ tileInterval (scale L N (k+1)) i.col
  · simp only [ite_eq_left hj]
    exact ((G.same k hk c hc z hz).energy_sum n (fun _ =>
      (FrozenFit.mk F η hη (listColumn A W z)).clipped (M.subRows W (M.fitChangeRows side s i W m₀)))).symm
  · simp only [ite_eq_right hj]

variable [M.AxisLaws]

set_option maxHeartbeats 1200000 in
theorem inheritedChange_le (hL : 2 ≤ L) {k : ℕ} (hk : k < K) (n : ℕ)
    (P : ℕ → M.EntryKernel)
    (F : List α → V →L[ℂ] EuclideanSpace ℂ W) {η : List α → ℝ} (hη : ∀ f, 0 ≤ η f)
    (B : M.ProductTileIndex → Finset (List α))
    (hB : ∀ i, ∀ x ∈ M.chargeRegion side (scale L N (k+1)) i (M.chargeRadius m₀ L),
      Z.physical k (M.digitAddress (Z.level k) x) ∈ B i) :
    G.inheritedChange P F hη k n ≤
      ∑ i ∈ Z.tiles side W U (scale L N (k+1)) k L m₀,
      ∑ f ∈ B i, G.oneListCost k n i (F f) (η f) (P (k+1)) := by
  let s := scale L N (k+1)
  let T := Z.tiles side W U s k L m₀
  let H (z : ℤ) (i : M.ProductTileIndex) (f : List α) :=
    if z ∈ tileInterval s i.col then (G.S z).tileCharge k n (M.fitChangeRows side s i W m₀)
      (kernelData P F hη z k f) else 0
  calc
    _ ≤ ∑ z ∈ U, ∑ i ∈ T, ∑ f ∈ B i, H z i f := by
      refine sum_le_sum fun z hz => ?_
      have hlast : k < (G.T z).last := hk.trans_eq (G.last z hz).symm
      exact (G.T z).changed_history_charge (by omega : 1 ≤ L) (truncationScale_pos hL N (k+1))
        hlast (G.position k hk z hz) hz B hB (kernelData P F hη z) n (fun _ => rfl) (fun _ => rfl)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun f _ => (G.oneListCost_eq hk n i (F f) (hη f) _).symm

end FitGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def listFitConstant (L m₀ : ℕ) (T ε : ℝ) : ℝ :=
  max (M.matrixBallConstant (M.changeRadius m₀))
    (T * (M.kernelFitCost (M.changeRadius m₀) L)^2) *
    (2:ℝ)^(((M.rowDimension*d:ℕ):ℝ)*ε*m₀)

theorem listFitConstant_nonneg (L m₀ : ℕ) (T ε : ℝ) : 0 ≤ M.listFitConstant L m₀ T ε :=
  mul_nonneg ((M.matrixBallConstant_nonneg (M.changeRadius_nonneg _)).trans (le_max_left _ _))
    (by positivity)

def listMoment (side : ProductTileSide) (W : Finset M.IncidenceRow)
    (s m₀ : ℕ) (i : M.ProductTileIndex) (A : M.EntryKernel) (ε : ℝ) :=
  ((M.productTile side s i).card:ℝ) *
    (1+(M.entryMeanSquare (M.changeWindow side s i W m₀) A)^(1-ε))

theorem listMoment_nonneg (side : ProductTileSide) (W : Finset M.IncidenceRow)
    (s m₀ : ℕ) (i : M.ProductTileIndex) (A : M.EntryKernel) (ε : ℝ) :
    0 ≤ M.listMoment side W s m₀ i A ε := by
  unfold listMoment
  positivity [M.entryMeanSquare_nonneg (M.changeWindow side s i W m₀) A]

variable [M.AxisLaws]

theorem listCost_mass (side : ProductTileSide) (W : Finset M.IncidenceRow)
    {s : ℕ} (hs : 0 < s) (m₀ : ℕ) (i : M.ProductTileIndex) (A : M.EntryKernel) :
    let E := M.changeWindow side s i W m₀
    M.entryEnergy E A ≤ M.matrixBallConstant (M.changeRadius m₀) *
      ((M.productTile side s i).card:ℝ) * M.entryMeanSquare E A := by
  intro E
  have h := M.change_enlargement side hs i W m₀
  have he : 0 < (E.card:ℝ) := lt_of_lt_of_le (by positivity) h.volume
  have hc := M.matrixWindow_card side (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
    (M.changeRadius_nonneg m₀) (M.chargeCenter side s i) E h.enlarged
  rw [M.productTile_card,Nat.cast_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (M.entryMeanSquare_nonneg E A))
  rw [entryMeanSquare,mul_div_cancel₀ _ he.ne']

variable {M} {W : Finset M.IncidenceRow} {U : Finset ℤ} {α V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {side : ProductTileSide} {Z : M.ChangeLists α} {L N K m₀ : ℕ}

namespace FitGrid

variable (G : FitGrid Z side W U L N K m₀)

set_option maxHeartbeats 2000000 in
theorem interval_interpolation (hL : 2 ≤ L) (hK : K ≤ N) {k : ℕ} (hk : k < K)
    (n : ℕ) (i : M.ProductTileIndex) {c : ℤ} (hc : c ∈ G.C k)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ)
    {σ ε T : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (he : ε < 1) (hT : 0 ≤ T)
    (htr : ∀ c ∈ G.C k, ∀ D : Finset W, (G.S c).Small (k+1) (M.changeDiameter m₀) D →
      ((G.S c).experiment (k+1) n).hit D ≤ T*2^(M.rowDimension*d*(n-m₀)))
    (A : M.EntryKernel) :
    let s := scale L N (k+1)
    let B := M.truncateLevels side hL N A σ (k+1)
    let D := M.fitChangeRows side s i W m₀
    (G.S c).restrictedCost k n D (testColumn c s) (tileInterval s i.col) F η B ≤
      M.listFitConstant L m₀ T ε * traceScale (M.rowDimension*d) n m₀ ε (Module.finrank ℂ V) σ *
        M.listMoment side W s m₀ i B ε := by
  intro s B D
  let I := testColumn c s
  let J := tileInterval s i.col
  let S := G.S c
  let r : ℝ := Module.finrank ℂ V
  let V₀ := ((M.productTile side s i).card:ℝ)
  let E := M.changeWindow side s i W m₀
  let p := M.entryMeanSquare E B
  let b := M.rowDimension*d
  let H := M.kernelFitCost (M.changeRadius m₀) L
  let C := max (M.matrixBallConstant (M.changeRadius m₀)) (T*H^2)
  have hC : 0 ≤ C := (M.matrixBallConstant_nonneg (M.changeRadius_nonneg _)).trans (le_max_left _ _)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hv : 0 ≤ V₀ := Nat.cast_nonneg _
  have hp : 0 ≤ p := M.entryMeanSquare_nonneg _ _
  have hs : 0 < s := truncationScale_pos hL _ _
  by_cases hm : (I ∩ J).Nonempty
  · have hpos := G.position k hk c (G.endpoint_mem hL hk hc)
    have hm' := hm
    unfold I at hm'
    rw [← G.endpoint k hk c hc] at hm'
    have hd := S.small_changeRows hs hpos.current hpos.rows hm'
    rw [hpos.first,hpos.depth] at hd
    have ht := htr c hc (M.subRows W D) hd
    have hmass : S.restrictedCost k n D I J F η B ≤ C * V₀ * p := by
      refine (S.restrictedCost_mass _ _ _ _ _ _ _ _).trans
        ((M.listCost_mass side W hs m₀ i B).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hv) hp
    have hnorm : tileCountingNorm (entryMatrix D J B) ≤ H*(σ*Real.sqrt V₀) := by
      unfold V₀
      rw [M.productTile_card,Nat.cast_pow]
      exact (M.fit_counting_both side hL (hk.le.trans hK) A hσ.le (M.changeRadius_nonneg m₀)
        (M.chargeCenter side s i) D J (M.change_enlargement side hs i W m₀).enlarged).1
    have htrace : S.restrictedCost k n D I J F η B ≤ C * V₀ * (r*2^(b*(n-m₀))*σ^2) := by
      refine (S.restrictedCost_trace _ _ _ _ _ _ _ _).trans ?_
      refine (mul_le_mul (mul_le_mul_of_nonneg_left ht hr)
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (by positivity)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hv) (by positivity))
      rw [mul_pow,mul_pow,Real.sq_sqrt hv]
      unfold b
      exact le_of_eq (by ring)
    refine (le_min hmass htrace).trans ?_
    rw [← mul_min_of_nonneg _ _ (mul_nonneg hC hv)]
    refine (mul_le_mul_of_nonneg_left
      (trace_lag_interpolation b n m₀ hr hσ.le hp hε he) (mul_nonneg hC hv)).trans_eq ?_
    unfold C H V₀ b p E r listFitConstant listMoment
    ring
  · rw [S.restrictedCost_disjoint k n D I J F η B hm]
    exact mul_nonneg (mul_nonneg (M.listFitConstant_nonneg _ _ _ _)
      (traceScale_nonneg _ _ _ _ hr hσ.le)) (M.listMoment_nonneg _ _ _ _ _ _ _)

theorem oneListCost_bound (hL : 2 ≤ L) (hK : K ≤ N) {k : ℕ} (hk : k < K)
    (n : ℕ) (i : M.ProductTileIndex)
    (F : V →L[ℂ] EuclideanSpace ℂ W) (η : ℝ)
    {σ ε T : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (he : ε < 1) (hT : 0 ≤ T)
    (htr : ∀ c ∈ G.C k, ∀ D : Finset W, (G.S c).Small (k+1) (M.changeDiameter m₀) D →
      ((G.S c).experiment (k+1) n).hit D ≤ T*2^(M.rowDimension*d*(n-m₀)))
    (A : M.EntryKernel) :
    let s := scale L N (k+1)
    let B := M.truncateLevels side hL N A σ (k+1)
    G.oneListCost k n i F η B ≤ 3 *
      (M.listFitConstant L m₀ T ε * traceScale (M.rowDimension*d) n m₀ ε (Module.finrank ℂ V) σ *
        M.listMoment side W s m₀ i B ε) := by
  intro s B
  let I := (G.C k).filter fun c => (testColumn c s ∩ tileInterval s i.col).Nonempty
  let D := M.fitChangeRows side s i W m₀
  let b := M.listFitConstant L m₀ T ε * traceScale (M.rowDimension*d) n m₀ ε (Module.finrank ℂ V) σ *
    M.listMoment side W s m₀ i B ε
  have hcard : (I.card:ℝ) ≤ 3 := by
    exact_mod_cast testColumn_meeting_card (G.C k) (truncationScale_pos hL N (k+1))
      (G.disjoint k hk) i.col
  have hz (c : ℤ) (hc : c ∈ G.C k) (hn : c ∉ I) :
      (G.S c).restrictedCost k n D (testColumn c s) (tileInterval s i.col) F η B = 0 :=
    (G.S c).restrictedCost_disjoint _ _ _ _ _ _ _ _ (fun h => hn (mem_filter.mpr ⟨hc,h⟩))
  rw [oneListCost,← sum_subset (filter_subset _ _) hz]
  calc
    _ ≤ ∑ _c ∈ I, b := sum_le_sum fun c hc =>
      G.interval_interpolation hL hK hk n i (mem_filter.mp hc).1 F η hσ hε he hT htr A
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg
        (mul_nonneg (M.listFitConstant_nonneg _ _ _ _)
          (traceScale_nonneg _ _ _ _ (Nat.cast_nonneg _) hσ.le)) (M.listMoment_nonneg _ _ _ _ _ _ _))

end FitGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

omit [M.AxisLaws] in
theorem uniform_candidate_lists {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ {α : Type*} (Z : M.ChangeLists α) (side : ProductTileSide) (t : ℕ → ℕ),
      ∃ B : ℕ → M.ProductTileIndex → Finset (List α), ∀ k i,
        ((B k i).card:ℝ) ≤ C ∧ (t k = 2^Z.level (k+1) →
          ∀ x ∈ M.chargeRegion side (t k) i R, Z.physical k (M.digitAddress (Z.level k) x) ∈ B k i) := by
  obtain ⟨C,hC,h⟩ := M.oldLists_bound (V := M.Point ℤ) hR
  refine ⟨C,hC,?_⟩
  intro α Z side t
  choose B hb hmem using fun (k : ℕ) (i : M.ProductTileIndex) =>
    h (Z.anti (Nat.le_succ k)) (M.chargeCenter side (t k) i) id
  refine ⟨fun k i => (B k i).image (Z.physical k),fun k i =>
    ⟨(Nat.cast_le.mpr card_image_le).trans (hb k i),?_⟩⟩
  intro he x hx
  refine mem_image_of_mem _ (hmem k i x ?_)
  change _ ≤ R*(t k:ℝ) at hx
  rw [he]
  rwa [he,Nat.cast_pow,Nat.cast_ofNat] at hx

set_option maxHeartbeats 1400000 in
theorem listMoment_sum {L N K D m₀ : ℕ} (hL : 2 ≤ L) (hK : K ≤ N)
    (hD : scale L N 0 ≤ D) {α : Type*} (Z : M.ChangeLists α)
    (side : ProductTileSide) (W : Finset M.IncidenceRow) (U : Finset ℤ)
    (A : M.EntryKernel) (hA : M.entrySupported (M.matrixBox D) A) (ha : ∀ p, ‖A p‖ ≤ 1)
    (σ : ℝ) {ε B : ℝ} (hε : 0 < ε) (he : ε < 1) (hB : 0 ≤ B)
    (hpack : M.ChartPacking side (fun j : M.ChangeIndex => scale L N (j.1+1))
      (fun j => M.productTile side (scale L N (j.1+1)) j.2) (Z.tileFamily side W U L N K m₀) B D) :
    let P := M.truncateLevels side hL N A σ
    (∑ k ∈ range K, ∑ i ∈ Z.tiles side W U (scale L N (k+1)) k L m₀,
      M.listMoment side W (scale L N (k+1)) m₀ i (P (k+1)) ε) ≤
        M.packedMassConstant (M.changeRadius m₀) 1 (1-ε) * B * (D:ℝ)^M.homogeneousDimension := by
  intro P
  let S := Z.tileFamily side W U L N K m₀
  let k (j : M.ChangeIndex) := j.1+1
  let s (j : M.ChangeIndex) := scale L N (k j)
  have hk (j) (hj : j ∈ S) : k j ≤ N :=
    (mem_range.mp (mem_sigma.mp hj).1).trans_le hK
  have h := M.packedMass side hL hD A hA ha σ S k (fun _ => false)
    (fun j => M.productTile side (s j) j.2) (fun j => M.changeWindow side (s j) j.2 W m₀)
    (fun j => M.chargeCenter side (s j) j.2) (M.changeRadius_nonneg m₀) hB zero_lt_one
    (sub_pos.mpr he) (sub_lt_self _ hε) hk hpack
    (fun j _ => M.change_enlargement side (truncationScale_pos hL N (k j)) j.2 W m₀)
  dsimp only [S,ChangeLists.tileFamily] at h
  rw [sum_sigma] at h
  exact h

set_option maxHeartbeats 2500000 in
/-- The pre-update mass is packed with
exponent 1−ε. The contribution of the dimension is its ε power. -/
theorem fit_list_change (m₀ : ℕ) {L : ℕ} (hL : 2 ≤ L)
    (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹)) {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    ∃ C ≥ (0 : ℝ), ∀ {α V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] {D N K : ℕ} {Z : M.ChangeLists α}
      {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
      (G : FitGrid Z side W U L N K m₀) {P₀ : ℝ}, K ≤ N → scale L N 0 ≤ D →
      M.ChangeBudget Z.marks P₀ D → ∀ A : M.EntryKernel, M.entrySupported (M.matrixBox D) A →
      (∀ p, ‖A p‖ ≤ 1) → ∀ {σ : ℝ}, 0 < σ → ∀ (F : List α → V →L[ℂ] EuclideanSpace ℂ W)
      {η : List α → ℝ} (hη : ∀ f, 0 ≤ η f) (n : ℕ),
      let P := M.truncateLevels side hL N A σ
      ∑ k ∈ range K, G.inheritedChange P F hη k n ≤
        C * (P₀+1) * traceScale (M.rowDimension*d) n m₀ ε (Module.finrank ℂ V) σ *
          (D:ℝ)^M.homogeneousDimension := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨T,hT,hweight⟩ := M.history_trace_weight (show 1 ≤ M.changeDiameter m₀ from le_max_left _ _) hl hRatio
  obtain ⟨J,hJ,hpack⟩ := M.changed_tiles_packed m₀ hL
  obtain ⟨B,hB,hcand⟩ := M.uniform_candidate_lists (M.chargeRadius_nonneg m₀ L)
  let H := M.listFitConstant L m₀ T ε
  let E := M.packedMassConstant (M.changeRadius m₀) 1 (1-ε)
  have hH : 0 ≤ H := M.listFitConstant_nonneg _ _ _ _
  have hE : 0 ≤ E := (M.packedMassConstant_pos _ _ (sub_lt_self _ hε)).le
  refine ⟨B*3*H*E*J,by positivity,?_⟩
  intro α V _ _ _ D N K Z side W U G P₀ hK hD hp A hA ha σ hσ F η hη n P
  have hp₀ := hp.nonneg
  let s (k : ℕ) := scale L N (k+1)
  let q := traceScale (M.rowDimension*d) n m₀ ε (Module.finrank ℂ V) σ
  have hq : 0 ≤ q := traceScale_nonneg _ _ _ _ (Nat.cast_nonneg _) hσ.le
  obtain ⟨Y,hY⟩ := hcand Z side s
  have hm := M.listMoment_sum hL hK hD Z side W U A hA ha σ hε he
    (mul_nonneg hJ (by positivity)) (hpack Z side W U hK hp G.size)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm
    (show 0 ≤ B*3*H*q by positivity)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    refine (G.inheritedChange_le hL hk' n P F hη (Y k)
      (fun i => (hY k i).2 (G.size k hk'))).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    let p := M.listMoment side W (s k) m₀ i (P (k+1)) ε
    have hp' : 0 ≤ p := M.listMoment_nonneg _ _ _ _ _ _ _
    have ht (c) (hc : c ∈ G.C k) (D : Finset W)
        (hD : (G.S c).Small (k+1) (M.changeDiameter m₀) D) :
        ((G.S c).experiment (k+1) n).hit D ≤ T*2^(M.rowDimension*d*(n-m₀)) := by
      have h := hweight (G.S c) (k+1) n (G.coherent k hk' c hc) D hD
      refine h.trans_eq ?_
      rw [(G.position k hk' c (G.endpoint_mem hL hk' hc)).depth]
    calc
      _ ≤ ∑ _f ∈ Y k i, 3*(H*q*p) := sum_le_sum fun f _ =>
        G.oneListCost_bound hL hK hk' n i (F f) (η f) hσ hε he hT.le ht A
      _ ≤ B*(3*(H*q*p)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hY k i).1 (by positivity)
      _ = _ := by unfold p s; ring
  · unfold E q
    ring

end NilpotentActions.GradedModel
end
