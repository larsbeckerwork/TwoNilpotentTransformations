module

public import Nilpotent.Quartic.NearbyRows

/-!
# Mixed pairings
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace NilpotentActions

variable {R : Type*}

/-- Counting measure on the graph of a row permutation. -/
def rowGraph (e : Equiv.Perm R) (z : R × R) : ℝ :=
  if z.2 = e z.1 then 1 else 0

theorem rowGraph_nonzero {e : Equiv.Perm R} {z : R × R} (h : rowGraph e z ≠ 0) :
    z.2 = e z.1 := by
  by_contra hn
  simp [rowGraph,hn] at h

theorem rowGraph_left (e : Equiv.Perm R) (r : R) : HasSum (fun s => rowGraph e (r,s)) 1 := by
  exact hasSum_ite_eq (e r) 1

theorem rowGraph_right (e : Equiv.Perm R) (s : R) : HasSum (fun r => rowGraph e (r,s)) 1 := by
  apply e.symm.hasSum_iff.mp
  simp only [Function.comp_def,rowGraph,Equiv.apply_symm_apply]
  exact hasSum_ite_eq' s 1

theorem rowGraph_marginals (e : Equiv.Perm R) : PairMarginals (rowGraph e) 1 := by
  refine ⟨fun z => ?_,fun r => ⟨(rowGraph_left e r).summable,(rowGraph_left e r).tsum_eq.le⟩,
    fun r => ⟨(rowGraph_right e r).summable,(rowGraph_right e r).tsum_eq.le⟩⟩
  unfold rowGraph
  split <;> simp

theorem rowGraph_integral (e : Equiv.Perm R) (f : R × R → ℝ)
    (hs : Summable (fun z => rowGraph e z * f z)) :
    HasSum (fun r => f (r,e r)) (∑' z, rowGraph e z * f z) := by
  have he (r) : (∑' s, rowGraph e (r,s) * f (r,s)) = f (r,e r) := by
    rw [tsum_eq_single (e r)]
    · simp [rowGraph]
    · intro s hn
      simp [rowGraph,hn]
  have hu := hs.prod.hasSum
  rw [← hs.tsum_prod] at hu
  simp only [he] at hu
  exact hu

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- The displacement of an iterate is bounded by the sum of the step
lengths up to the constant in the graded product bound. This works
for an arbitrary chart and avoids any formula for logarithmic coordinates. -/
theorem gaugeDistance_iterates :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : R → M.Point ℝ) (e : Equiv.Perm R) {t : ℝ},
    (∀ r, M.gaugeDist (p (e r)) (p r) ≤ t) →
    ∀ n : ℕ, ∀ r, M.gaugeDist (p ((e^n) r)) (p r) ≤ C*n*t := by
  obtain ⟨C,hC,hprod⟩ := M.gauge_product_sum
  refine ⟨C,hC,?_⟩
  intro p e t ht n r
  have hpath : ∃ l : List (M.Point ℝ), l.prod = p ((e^n) r) * (p r)⁻¹ ∧
      M.gaugeSum l ≤ n * t := by
    induction n with
    | zero =>
      refine ⟨[],?_,?_⟩
      · simp
      · simp [gaugeSum]
    | succ n ih =>
      obtain ⟨l,he,hu⟩ := ih
      refine ⟨(p (e ((e^n) r)) * (p ((e^n) r))⁻¹) :: l,?_,?_⟩
      · rw [List.prod_cons,he,pow_succ',Equiv.Perm.mul_apply]
        group
      · rw [M.gaugeSum_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * t)]
        exact add_le_add (ht _) hu
  obtain ⟨l,he,hu⟩ := hpath
  rw [gaugeDist,← he,mul_assoc]
  exact (hprod l).trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hC))

theorem gaugeDistance_powers :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : R → M.Point ℝ) (e : Equiv.Perm R) {t : ℝ},
    (∀ r, M.gaugeDist (p (e r)) (p r) ≤ t) →
    ∀ n : ℕ, ∀ r, M.gaugeDist (p r) (p ((e^n) r)) ≤ C*n*t ∧
      M.gaugeDist (p r) (p ((e^n).symm r)) ≤ C*n*t := by
  obtain ⟨C,hC,h⟩ := M.gaugeDistance_iterates (R := R)
  refine ⟨C,hC,?_⟩
  intro p e t ht n r
  constructor
  · rw [M.gaugeDist_symm]
    exact h p e ht n r
  · have hu := h p e ht n ((e^n).symm r)
    rw [Equiv.apply_symm_apply] at hu
    exact hu

end GradedModel
end NilpotentActions
end

noncomputable section
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K k : ℕ}

def rowShift (K : ℕ) (e : M.GridRelabel) (i : ChildOffset L) (k : ℕ) (j : ℤ) :
    Equiv.Perm M.IncidenceRow :=
  (e k j).symm.trans (M.childRowMap K e i k j)

theorem rowShift_apply (hk : k < K) (e : M.GridRelabel) (i : ChildOffset L) (j : ℤ)
    (s : M.IncidenceRow) :
    M.rowShift K e i k j s = e (k+1) (childColumnIndex j i) ((e k j).symm s) := by
  rw [rowShift,Equiv.trans_apply,M.childRowMap_apply hk]

def rowShiftRadius (C : ℝ) :=
  max 1 (M.gaugeConstant*(M.rowMultiplierRadius C + M.rowMultiplierRadius C))

/-- Support and both marginal bounds in the second chart and after
pullback by the first row identification. -/
def RowShiftBounds (c : ℤ) (e τ : Equiv.Perm M.IncidenceRow) (D : ℝ) : Prop :=
  PairMarginals (rowGraph τ) 1 ∧
  PairMarginals (rowGraph ((e.trans τ).trans e.symm)) 1 ∧
  ∀ s, M.observationDistance .S c s (τ s) ≤ D ∧
    M.observationDistance .P c (e.symm s) (e.symm (τ s)) ≤ D

variable [M.AxisLaws] {C : ℝ} {h : M.GridShift}

/-- In the second chart the row shift is left multiplication by the
child multiplier followed on its right by the inverse parent multiplier. -/
theorem rowShift_translation (hk : k < K) (h : M.GridShift) (i : ChildOffset L) (j : ℤ) :
    let c := j * (scale L K k:ℤ)
    let b := childColumnIndex j i * (scale L K (k+1):ℤ)
    let a := M.rowMultiplier c b (h (k+1) (childColumnIndex j i)) * (h k j).val⁻¹
    let τ := M.rowShift K (M.gridRowMap L K h) i k j
    M.horizontalSum a = 0 ∧ ∀ s, (M.sliceXY c (τ s)).val = a * (M.sliceXY c s).val := by
  intro c b a τ
  have hu (s) : (M.sliceXY c (τ s)).val = a * (M.sliceXY c s).val := by
    let r := (M.rowIdentification c (h k j)).symm s
    have he : τ s = M.rowIdentification b (h (k+1) (childColumnIndex j i)) r :=
      M.rowShift_apply hk _ i j s
    have hv := M.rowIdentification_apply c (h k j) r
    rw [show M.rowIdentification c (h k j) r = s from Equiv.apply_symm_apply _ _] at hv
    rw [he,M.rowIdentification_change,hv]
    unfold a
    group
  refine ⟨?_,hu⟩
  let s : M.IncidenceRow := (0,1)
  have hx := congrArg M.horizontalSum (hu s)
  rw [M.horizontalSum_mul,(M.sliceXY c (τ s)).property,(M.sliceXY c s).property] at hx
  omega

theorem rowShift_step (hL : 2 ≤ L) (hC : 0 ≤ C) (hh : M.ShiftBound L K C h)
    (i : ChildOffset L) (hk : k ≤ K) (j : ℤ) (s : M.IncidenceRow) :
    let τ := M.rowShift K (M.gridRowMap L K h) i k j
    M.observationDistance .S (j * scale L K k) (τ s) s ≤ M.rowShiftRadius C * scale L K k := by
  intro τ
  let c := j * (scale L K k:ℤ)
  let e := M.gridRowMap L K h
  let r := (e k j).symm s
  by_cases ht : k < K
  · have hs : (scale L K (k+1):ℝ) ≤ scale L K k := by
      rw [scale_succ_mul ht,Nat.cast_mul]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (by omega))
    have hchild := (hh (k+1) ht (childColumnIndex j i)).trans (mul_le_mul_of_nonneg_left hs hC)
    have h₁ := M.rowIdentification_displacement (childEndpoint_le hL ht j i) hchild r
    have h₂ := M.rowIdentification_displacement (c := c) (b := c) (by simp) (hh k hk j) r
    change M.gaugeDist (M.matrixPoint .S (e k j r,c)) _ ≤ _ at h₂
    rw [show e k j r = s from Equiv.apply_symm_apply _ _,M.gaugeDist_symm] at h₂
    have he : τ s = e (k+1) (childColumnIndex j i) r := M.rowShift_apply ht e i j s
    rw [he]
    refine (M.gaugeDist_triangle _ (M.matrixPoint .P (r,c)) _).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (zero_le_one.trans M.one_le_gaugeConstant)).trans ?_
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · have he : τ s = s := by
      simp only [τ,rowShift,Equiv.trans_apply,childRowMap,ite_eq_right ht,Equiv.apply_symm_apply]
    rw [he,observationDistance,gaugeDist,mul_inv_cancel,(M.gauge_eq_zero_iff _).mpr rfl]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Nat.cast_nonneg _)

/-- Both signs of every power preserve counting measure. The
distance bound is linear in the power, uniformly over all child offsets. -/
theorem rowShiftPowers (hC : 0 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {L : ℕ}, 2 ≤ L → ∀ {K : ℕ} {h : M.GridShift},
    M.ShiftBound L K C h → ∀ i : ChildOffset L, ∀ k ≤ K, ∀ j, ∀ n : ℕ, 1 ≤ n →
    let e := M.gridRowMap L K h
    let τ := M.rowShift K e i k j
    let c := j * (scale L K k:ℤ)
    let D := B*n*scale L K k
    M.RowShiftBounds c (e k j) (τ^n) D ∧ M.RowShiftBounds c (e k j) (τ^n).symm D := by
  obtain ⟨A,hA,ha⟩ := M.gaugeDistance_powers (R := M.IncidenceRow)
  have hR : 1 ≤ M.rowShiftRadius C := le_max_left _ _
  have hB := M.one_le_rowDistortion hC
  refine ⟨M.rowDistortion C * (A*M.rowShiftRadius C),
    one_le_mul_of_one_le_of_one_le hB (one_le_mul_of_one_le_of_one_le hA hR),?_⟩
  intro L hL K h hh i k hk j n hn e τ c D
  let R := A*M.rowShiftRadius C*n
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hR) (Nat.one_le_cast.mpr hn)
  have ht (s) := ha (fun r => M.matrixPoint .S (r,c)) τ (M.rowShift_step hL hC hh i hk j) n s
  have hu (f : Equiv.Perm M.IncidenceRow)
      (hf : ∀ s, M.observationDistance .S c s (f s) ≤ A*n*(M.rowShiftRadius C*scale L K k)) :
      M.RowShiftBounds c (e k j) f D := by
    refine ⟨rowGraph_marginals _,rowGraph_marginals _,?_⟩
    intro s
    have hd : M.observationDistance .S c s (f s) ≤ R * scale L K k :=
      (hf s).trans_eq (by unfold R; ring)
    have he : M.rowDistortion C * R * scale L K k = D := by unfold D R; ring
    refine ⟨hd.trans ?_,((M.gridRowMap_bound hh).2 k hk j s (f s) R hr hd).trans_eq he⟩
    rw [← he,mul_assoc (M.rowDistortion C) R (scale L K k:ℝ)]
    exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hr) (Nat.cast_nonneg _)) hB
  exact ⟨hu _ (fun s => (ht s).1),hu _ (fun s => (ht s).2)⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R Z : Type*} [Fintype Z] {k n N : ℕ}

/-- Fix the physical row. A function of the parent labels has the same
average on the child history as on the parent history. -/
theorem RowObservation.rowLabelMean_pullback {P Q : ℕ → RowObservation R}
    (hc : ∀ i < n, P i = Q i) (p : n ≤ N) (f : (Fin n → R) → Matrix Z Z ℂ)
    {D : ℝ} (hb : ∀ x, ‖f x‖ ≤ D) (r : R) :
    HasSum (fun y => historyWeight P N r y • f (takeLabels p y)) (rowLabelMean Q f r) := by
  let g := fun y => historyWeight P N r y • f (takeLabels p y)
  have hs : Summable g := by
    apply Summable.of_norm
    refine ((historyWeight_labels P N r).summable.mul_right D).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    intro y
    have hm := (historyWeight_pos P N r y).le
    rw [show g y = historyWeight P N r y • f (takeLabels p y) from rfl,norm_smul,
      Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (hb _) hm
  refine hs.hasSum_iff.mpr ((hs.hasSum.tsum_fiberwise (takeLabels p)).tsum_eq.symm.trans ?_)
  refine tsum_congr fun x => ?_
  have he : historyWeight P n r x = historyWeight Q n r x :=
    prod_congr rfl (fun i _ => by rw [hc i i.isLt])
  rw [← he]
  have hx (y : suffixFiber p x) : takeLabels p y.val = x := y.property
  simp only [g,hx]
  exact ((historyWeight_fiber P p x r).smul_const (f x)).tsum_eq

theorem childDifference_mean {U J : Finset ℤ} (hU : U ⊆ J) (L : ℝ)
    {P Q : ℕ → RowObservation R} (hc : ∀ i < k+1, P i = Q i)
    (F G : R × ℤ → ℂ) {D : ℝ}
    (hF : ∀ y : Fin (k+1+1) → R, ‖gramLag P y (columnData F U) 0‖ ≤ D)
    (hG : ∀ x : Fin (k+1) → R, ‖gramLag Q x (columnData G J) 0‖ ≤ D) (r : R) :
    let e := columnInclusion hU
    let A := childMultiplier e L
    HasSum (fun y => historyWeight P (k+1+1) r y • childDifference hU L P Q F G k 0 y)
      (childEmbed e (physicalGram P U F (k+1) r) - A * physicalGram Q J G k r * A) := by
  intro e A
  simp only [gramLag_current] at hF hG
  have hf := (physicalGram_norm P U F (k+1) hF r).1.hasSum
  have hg := rowLabelMean_pullback hc (Nat.le_succ (k+1)) _ hG r
  have hu := (hf.map (childEmbedMap e) (childEmbedMap e).continuous).sub
    (hg.map (sandwichMap A A) (sandwichMap A A).continuous)
  simp only [Function.comp_def,map_smul,← smul_sub] at hu
  simp only [childDifference,compressedParent,gramLag_current]
  exact hu

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {L K : ℕ} {hL : 2 ≤ L} {F : ℕ → M.EntryKernel} {σ V C E : ℝ} {side : ProductTileSide}

def physicalChildDifference (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (u : ℤ × ChildOffset L) :=
  rowLabelMean (M.childObservations side hL K k u.1 u.2) (M.gridChildDifference side hL hk F 0 u.1 u.2)

theorem physicalChildDifference_mean (hb : M.GramGridEstimates side hL K F σ V C E)
    (hk : k < K) (j : ℤ) (i : ChildOffset L) (r : M.IncidenceRow) :
    let e := columnInclusion (childColumn_subset hL hk j i)
    childEmbed e (M.gridPhysicalGram side hL K F (k+1) (childColumnIndex j i) r) =
      M.gridPhysicalCompression side hL hk F (j,i) r +
      M.physicalChildDifference side hL hk F (j,i) r := by
  intro e
  have hu := childDifference_mean (childColumn_subset hL hk j i) L
    (M.childObservations_agree side hL hk j i) (F (k+1)) (F k)
    (hb.norm (k+1) hk 0 (childColumnIndex j i)) (hb.norm k hk.le 0 j) r
  exact (sub_eq_iff_eq_add'.mp hu.tsum_eq.symm)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions
open RowObservation

theorem childEmbed_pair_expand {X Z : Type*} [Fintype X] [Fintype Z]
    (e : X ↪ Z) {A B : Matrix X X ℂ} {a b u v : Matrix Z Z ℂ}
    (ha : childEmbed e A = a+u) (hb : childEmbed e B = b+v) :
    (A*B).trace = (a*b).trace + (u*b).trace + (a*v).trace + (u*v).trace := by
  rw [← childEmbed_trace e,← childEmbed_mul,ha,hb,Matrix.mul_add,
    Matrix.add_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add]
  abel

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {side : ProductTileSide} {L K k : ℕ} {hL : 2 ≤ L}
  {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}

theorem physicalChildDifference_square (hb : M.GramGridEstimates side hL K F σ V C E)
    (hk : k < K) :
    let g := physicalSquare (M.physicalChildDifference side hL hk F) (scale L K (k+1))
    Summable g ∧ (∑' z, g z) ≤ ∑' z, M.childSquareLayer side hL K F 0 k z := by
  let P := fun u : ℤ × ChildOffset L => M.childObservations side hL K k u.1 u.2
  let f := fun u : ℤ × ChildOffset L => M.gridChildDifference side hL hk F 0 u.1 u.2
  have hs := (M.childSquareSum hb 0).1 k (mem_Ico.mpr ⟨Nat.zero_le _,hk⟩)
  have he : M.childSquareLayer side hL K F 0 k =
      fun z => historySquare (P z.1) (scale L K (k+1)) (f z.1) z.2 := by
    funext z
    rw [childSquareLayer,dite_eq_left hk]
  rw [he] at hs ⊢
  exact physicalSquare_mean P f (by exact_mod_cast truncationScale_pos hL K (k+1)) hs

/-- The mixed pairing in the child is unchanged by the simultaneous
embedding. Its expansion contains two linear terms and the product of
the two row averages of the differences. -/
theorem mixedEnergy_child_expand (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (e : M.GridRelabel) (hk : k < K)
    (u : ℤ × ChildOffset L) (r : M.IncidenceRow) :
    let φ := M.comparisonPlus L e
    let s := φ k u r
    let a := M.gridPhysicalCompression .P hL hk F u r
    let b := M.gridPhysicalCompression .S hL hk G u s
    let x := M.physicalChildDifference .P hL hk F u r
    let y := M.physicalChildDifference .S hL hk G u s
    let t := (scale L K (k+1):ℝ)
    M.mixedEnergyLayer hL K F G e (k+1) (childColumnIndex u.1 u.2,r) =
      M.comparisonLayer hL K F G φ k (u,r) + t * (x*b).trace.re +
      t * (a*y).trace.re + t * (x*y).trace.re := by
  intro φ s a b x y t
  have hu := childEmbed_pair_expand _
    (M.physicalChildDifference_mean hf hk u.1 u.2 r)
    (M.physicalChildDifference_mean hg hk u.1 u.2 s)
  rw [comparisonLayer,dite_eq_left hk]
  change t * (M.gridPhysicalGram .P hL K F (k+1) (childColumnIndex u.1 u.2) r *
    M.gridPhysicalGram .S hL K G (k+1) (childColumnIndex u.1 u.2) s).trace.re =
    t * (a*b).trace.re + t * (x*b).trace.re + t * (a*y).trace.re + t * (x*y).trace.re
  rw [hu,Complex.add_re,Complex.add_re,Complex.add_re,mul_add,mul_add,mul_add]

def mixedBilinearLayer (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (φ : M.ComparisonRelabel L) (k : ℕ) (z : (ℤ × ChildOffset L) × M.IncidenceRow) : ℝ :=
  if hk : k < K then mixedTraceCost (M.physicalChildDifference .P hL hk F)
    (M.physicalChildDifference .S hL hk G) (φ k) (scale L K (k+1)) z else 0

theorem mixedBilinearLayer_bound (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (φ : M.ComparisonRelabel L) (hk : k < K) :
    Summable (M.mixedBilinearLayer hL K F G φ k) ∧
    (∑' z, M.mixedBilinearLayer hL K F G φ k z) ≤
      (∑' z, M.childSquareLayer .P hL K F 0 k z) + ∑' z, M.childSquareLayer .S hL K G 0 k z := by
  obtain ⟨ha,ha'⟩ := M.physicalChildDifference_square hf hk
  obtain ⟨hb,hb'⟩ := M.physicalChildDifference_square hg hk
  have he : M.mixedBilinearLayer hL K F G φ k =
      mixedTraceCost (M.physicalChildDifference .P hL hk F) (M.physicalChildDifference .S hL hk G)
        (φ k) (scale L K (k+1)) := by
    funext z
    rw [mixedBilinearLayer,dite_eq_left hk]
  rw [he]
  obtain ⟨hs,hu⟩ := mixedTraceCost_sum _ _ (φ k) _ (Nat.cast_nonneg _) ha hb
  exact ⟨hs,hu.trans (add_le_add ha' hb')⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}

/-- Sum the absolute value of the trace of the product of both
differences, with the child length as weight. Only preservation of
counting measure by each row identification is needed. -/
theorem mixedBilinearError (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (φ : M.ComparisonRelabel L) :
    (∀ k < K, Summable (M.mixedBilinearLayer hL K F G φ k)) ∧
    (∑ k ∈ range K, ∑' z, M.mixedBilinearLayer hL K F G φ k z) ≤
      2*(C + 2*L*C*E) * σ^2 * V := by
  have h₁ := (M.childSquareSum hf 0).2
  have h₂ := (M.childSquareSum hg 0).2
  rw [Nat.Ico_zero_eq_range] at h₁ h₂
  refine ⟨fun k hk => (M.mixedBilinearLayer_bound hf hg φ hk).1,?_⟩
  refine (sum_le_sum fun k hk => (M.mixedBilinearLayer_bound hf hg φ (mem_range.mp hk)).2).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

variable [M.AxisLaws]

/-- For the truncation kernels and the identification used at the next
level, this is the quadratic error in the mixed energy expansion. -/
theorem truncateLevels_mixedBilinearError :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ e : M.GridRelabel,
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let g := M.mixedBilinearLayer hL K P S (M.comparisonPlus L e)
    (∀ k < K, Summable (g k)) ∧
    (∑ k ∈ range K, ∑' z, g k z) ≤ H * σ^2 * V := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramEstimates
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h hL hl
  refine ⟨2*(C+2*L*C*E),by positivity,?_⟩
  intro D K hD F G hF hf hG hg σ hσ e
  exact M.mixedBilinearError (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ) (M.comparisonPlus L e)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation
variable {R Z : Type*} [Fintype Z] {k n N : ℕ}

/-- The test matrix is averaged against the posterior on physical rows
given the parent labels of the side being differenced. -/
def posteriorTest (P : ℕ → RowObservation R) (F : R → Matrix Z Z ℂ) (x : Fin n → R) :=
  ∑' r, posterior P x r • F r

theorem posteriorTest_norm (P : ℕ → RowObservation R) {F : R → Matrix Z Z ℂ} {D : ℝ}
    (hF : ∀ r, ‖F r‖ ≤ D) (x : Fin (k+1) → R) :
    Summable (fun r => posterior P x r • F r) ∧ ‖posteriorTest P F x‖ ≤ D := by
  have hb (r) : ‖posterior P x r • F r‖ ≤ posterior P x r * D := by
    have hp := (posterior_pos P x r).le
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hF r) hp
  have ht := (posterior_hasSum P x).mul_right D
  have hs := ht.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb ht.summable).trans_eq ?_)⟩
  rw [ht.tsum_eq,one_mul]

theorem hasSum_rowProduct {I J : Type*} (f : I × J → ℝ) {g : I → ℝ} {b : ℝ}
    (hn : 0 ≤ f) (hr : ∀ i, HasSum (fun j => f (i,j)) (g i)) (hs : HasSum g b) :
    HasSum f b := by
  have ht := (sumCost_product hn hs.summable
    (fun i => ⟨(hr i).summable,(hr i).tsum_eq.le⟩)).1
  exact ht.hasSum_iff.mpr (ht.tsum_prod.trans
    ((tsum_congr fun i => (hr i).tsum_eq).trans hs.tsum_eq))

theorem weightedRowSum (P : ℕ → RowObservation R) (n : ℕ) {f : R → ℝ}
    (hf : 0 ≤ f) (hs : Summable f) :
    HasSum (fun z : R × (Fin n → R) => historyWeight P n z.1 z.2 * f z.1)
      (∑' r, f r) := by
  refine hasSum_rowProduct _ (fun _ => mul_nonneg (historyWeight_pos P _ _ _).le (hf _))
    ?_ hs.hasSum
  intro r
  simpa only [one_mul] using (historyWeight_labels P n r).mul_right (f r)

theorem posteriorTest_square (P : ℕ → RowObservation R) (k : ℕ) {F : R → Matrix Z Z ℂ}
    {t : ℝ} (ht : 0 ≤ t) (hF : Summable (fun r => t * matrixHSsq (F r))) :
    Summable (historySquare P t (fun x : Fin (k+1) → R => posteriorTest P F x)) := by
  by_cases ht' : t = 0
  · unfold historySquare
    simp [ht']
  have he : Summable (fun r => matrixHSsq (F r)) := by
    simpa only [mul_div_cancel_left₀ _ ht'] using hF.div_const t
  have hs := (weightedRowSum P (k+1) (fun r => matrixHSsq_nonneg (F r)) he).summable.prod_symm
  refine (hs.prod.mul_left t).of_nonneg_of_le
    (historySquare_nonneg (Nat.succ_pos _) ht) ?_
  intro x
  have hm (r) : historyMass P x * (posterior P x r * matrixHSsq (F r)) =
      historyWeight P (k+1) r x * matrixHSsq (F r) := by
    rw [← mul_assoc,posterior,mul_div_cancel₀ _ (historyMass_pos P x).ne']
  have hp : Summable (fun r => posterior P x r * matrixHSsq (F r)) := by
    have hq : Summable (fun r => historyMass P x * (posterior P x r * matrixHSsq (F r))) := by
      simp only [hm]
      exact hs.prod_factor x
    simpa only [mul_div_cancel_left₀ _ (historyMass_pos P x).ne'] using hq.div_const (historyMass P x)
  have hu := (matrixHSsq_labelSum (fun r => (posterior_pos P x r).le) (posterior_hasSum P x)
    (b := fun _ => 1) zero_le_one (fun _ => (abs_of_pos zero_lt_one).le) hp).2
  simp only [mul_one,one_pow,one_mul] at hu
  refine mul_le_mul_of_nonneg_left ?_ ht
  refine (mul_le_mul_of_nonneg_left hu (historyMass_pos P x).le).trans_eq ?_
  rw [← tsum_mul_left]
  exact tsum_congr hm

theorem prefixSquare_summable (P : ℕ → RowObservation R) (hn : 0 < n) (p : n ≤ N)
    {f : (Fin n → R) → Matrix Z Z ℂ} {t : ℝ} (ht : 0 ≤ t) (hs : Summable (historySquare P t f)) :
    Summable (historySquare P t (fun y => f (takeLabels p y))) := by
  refine (sumCost_fiber (takeLabels p) (historySquare_nonneg (hn.trans_le p) ht) hs ?_).1
  intro x
  have he (y : suffixFiber p x) : takeLabels p y.val = x := y.property
  simp only [historySquare,he]
  have ha := ((historyMass_fiber P hn p x).mul_right (matrixHSsq (f x))).mul_left t
  exact ⟨ha.summable,ha.tsum_eq.le⟩

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation
variable {R Z : Type*} [Fintype Z] {k n N : ℕ}

def historyPairTest (P : ℕ → RowObservation R) (t : ℝ)
    (f B : (Fin N → R) → Matrix Z Z ℂ) (y : Fin N → R) :=
  t * (historyMass P y * (f y * B y).trace.re)

theorem historyPairTest_summable (P : ℕ → RowObservation R) (hn : 0 < N)
    {t : ℝ} (ht : 0 ≤ t) {f B : (Fin N → R) → Matrix Z Z ℂ}
    (hf : Summable (historySquare P t f)) (hb : Summable (historySquare P t B)) :
    Summable (historyPairTest P t f B) := by
  refine (hf.add hb).of_norm_bounded ?_
  intro y
  have hm := (historyMass_positive P hn y).le
  dsimp only [historySquare,historyPairTest]
  rw [norm_mul,norm_mul,Real.norm_of_nonneg ht,Real.norm_of_nonneg hm,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (mixedTrace_norm _ _)) hm) ht

/-- Integrate only after pairing with the prefix test. Keeping the absolute
value outside the integral permits projection onto the parent history. -/
theorem historyPairTest_mean (P : ℕ → RowObservation R) (hn : 0 < n) (p : n ≤ N)
    {t D : ℝ} (ht : 0 ≤ t) {f : (Fin N → R) → Matrix Z Z ℂ}
    {g B : (Fin n → R) → Matrix Z Z ℂ}
    (hm : IsHistoryMean P p f g) (hD : ∀ x, ‖B x‖ ≤ D)
    (hf : Summable (historySquare P t f)) (hb : Summable (historySquare P t B))
    (hg : Summable (fun x => t * (historyMass P x * matrixNuclear (g x)))) :
    let a := historyPairTest P t f (fun y => B (takeLabels p y))
    Summable a ∧ (∑' y, a y) = (∑' x, historyPairTest P t g B x) ∧
    |∑' y, a y| ≤ D * ∑' x, t * (historyMass P x * matrixNuclear (g x)) := by
  intro a
  have hs : Summable a := historyPairTest_summable P (hn.trans_le p) ht hf
    (prefixSquare_summable P hn p ht hb)
  have hp (x) : HasSum (fun y : suffixFiber p x => a y.val) (historyPairTest P t g B x) := by
    have hx (y : suffixFiber p x) : takeLabels p y.val = x := y.property
    have he (A : Matrix Z Z ℂ) : hsPair (B x)ᴴ A = (A * B x).trace.re := by
      change ((B x)ᴴᴴ * A).trace.re = _
      rw [conjTranspose_conjTranspose,Matrix.trace_mul_comm]
    have h := hm.pair x (B x)ᴴ t
    simp only [he] at h
    simp only [a,historyPairTest,hx]
    exact h
  have he : (∑' y, a y) = ∑' x, historyPairTest P t g B x :=
    (hs.hasSum.tsum_fiberwise (takeLabels p)).tsum_eq.symm.trans (tsum_congr fun x => (hp x).tsum_eq)
  refine ⟨hs,he,?_⟩
  rw [he,← Real.norm_eq_abs,← tsum_mul_left]
  have hu (x) : ‖historyPairTest P t g B x‖ ≤ D * (t * (historyMass P x * matrixNuclear (g x))) := by
    have hm₀ := (historyMass_positive P hn x).le
    have h := hsPair_abs_le (B x)ᴴ (g x)
    change |((B x)ᴴᴴ * g x).trace.re| ≤ _ at h
    rw [conjTranspose_conjTranspose,Matrix.trace_mul_comm,Matrix.l2_opNorm_conjTranspose] at h
    rw [historyPairTest,norm_mul,norm_mul,Real.norm_of_nonneg ht,Real.norm_of_nonneg hm₀,
      mul_left_comm D,mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (hD x) (matrixNuclear_nonneg _))) hm₀) ht
  have ht' := (hg.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _) hu
  exact (norm_tsum_le_tsum_norm ht').trans (ht'.tsum_le_tsum hu (hg.mul_left D))

def mixedMeanColumn (P : ℕ → RowObservation R) (t : ℝ)
    (f : (Fin (k+1+1) → R) → Matrix Z Z ℂ) (F : R → Matrix Z Z ℂ) :=
  ∑' y, historyPairTest P t f
    (fun z => posteriorTest P F (takeLabels (Nat.le_succ (k+1)) z)) y

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}
    {side other : ProductTileSide}

def comparisonTest (other : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (u : ℤ × ChildOffset L)
    (r : M.IncidenceRow) :=
  M.gridPhysicalCompression other hL hk G u (φ k u r)

set_option maxHeartbeats 800000 in
theorem comparisonTest_square (hg : M.GramGridEstimates other hL K G σ V C E)
    (hk : k < K) (φ : M.ComparisonRelabel L) (u : ℤ × ChildOffset L) :
    Summable (fun r => (scale L K (k+1):ℝ) * matrixHSsq (M.comparisonTest other hL hk G φ u r)) :=
  ((φ k u).summable_iff (f := fun r => (scale L K (k+1):ℝ) *
    matrixHSsq (M.gridPhysicalCompression other hL hk G u r))).mpr
      ((M.gridPhysicalCompression_square hg hk).1.prod_factor u)

def mixedMeanLayer (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (k : ℕ) (u : ℤ × ChildOffset L) :=
  if hk : k < K then |mixedMeanColumn (M.childObservations side hL K k u.1 u.2)
    (scale L K (k+1)) (M.gridChildDifference side hL hk F 0 u.1 u.2)
    (M.comparisonTest other hL hk G φ u)| else 0

theorem mixedMeanColumn_bound (hf : M.GramGridEstimates side hL K F σ V C E)
    (hg : M.GramGridEstimates other hL K G σ V C E)
    (φ : M.ComparisonRelabel L) (hk : k < K) (u : ℤ × ChildOffset L) :
    M.mixedMeanLayer side other hL K F G φ k u ≤
      L * (C*σ^2) * ∑' x, M.childMeanLayer side hL K F 0 k (u,x) := by
  let P := M.childObservations side hL K k u.1 u.2
  let t := (scale L K (k+1):ℝ)
  let W := M.comparisonTest other hL hk G φ u
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have htest := posteriorTest_square P k ht (M.comparisonTest_square hg hk φ u)
  have hb (x : Fin (k+1) → M.IncidenceRow) : ‖posteriorTest P W x‖ ≤ L*(C*σ^2) :=
    (posteriorTest_norm P (F := W) (fun _ => M.gridPhysicalCompression_norm hg hk u _) x).2
  have hs := ((M.childSquareSum hf 0).1 k (mem_Ico.mpr ⟨Nat.zero_le _,hk⟩)).prod_factor u
  simp only [childSquareLayer,dite_eq_left hk] at hs
  have hm := ((hf.mean 0).1 k (mem_Ico.mpr ⟨Nat.zero_le _,hk⟩)).prod_factor u
  rw [mixedMeanLayer,dite_eq_left hk]
  simp_rw [M.childMeanLayer_eq side hL hk] at hm ⊢
  exact (historyPairTest_mean P (Nat.succ_pos k) (Nat.le_succ _) ht
    (M.gridChildMean_identity side hL hk F hf.energy (Nat.zero_le k) u.1 u.2).1
    hb hs htest hm).2.2

theorem mixedMeanLayer_bound (hf : M.GramGridEstimates side hL K F σ V C E)
    (hg : M.GramGridEstimates other hL K G σ V C E)
    (φ : M.ComparisonRelabel L) (hk : k < K) :
    Summable (M.mixedMeanLayer side other hL K F G φ k) ∧
    (∑' u, M.mixedMeanLayer side other hL K F G φ k u) ≤
      L * (C*σ^2) * ∑' z, M.childMeanLayer side hL K F 0 k z := by
  have hm := (hf.mean 0).1 k (mem_Ico.mpr ⟨Nat.zero_le _,hk⟩)
  have ht := hm.prod.mul_left (L * (C*σ^2))
  have hn : 0 ≤ M.mixedMeanLayer side other hL K F G φ k := by
    intro u
    rw [mixedMeanLayer,dite_eq_left hk]
    exact abs_nonneg _
  have hs := ht.of_nonneg_of_le hn (M.mixedMeanColumn_bound hf hg φ hk)
  refine ⟨hs,(hs.tsum_le_tsum (M.mixedMeanColumn_bound hf hg φ hk) ht).trans_eq ?_⟩
  rw [tsum_mul_left,hm.tsum_prod]

/-- The weight on each child is its length. The absolute value is
taken after the row and label integrals for the individual child. -/
theorem mixedMeanError (hf : M.GramGridEstimates side hL K F σ V C E)
    (hg : M.GramGridEstimates other hL K G σ V C E) (φ : M.ComparisonRelabel L) :
    (∀ k < K, Summable (M.mixedMeanLayer side other hL K F G φ k)) ∧
    (∑ k ∈ range K, ∑' u, M.mixedMeanLayer side other hL K F G φ k u) ≤
      L*C*E*σ^2*V := by
  have h := (hf.mean 0).2
  have hc := hf.Cpos
  rw [Nat.Ico_zero_eq_range] at h
  refine ⟨fun k hk => (M.mixedMeanLayer_bound hf hg φ hk).1,?_⟩
  refine (sum_le_sum fun k hk => (M.mixedMeanLayer_bound hf hg φ (mem_range.mp hk)).2).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L*(C*σ^2))).trans_eq ?_
  ring

variable [M.AxisLaws]

theorem truncateLevels_mixedMeanError :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ (side other : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ φ : M.ComparisonRelabel L,
    let P := M.gramTileKernel side hL K F σ
    let S := M.gramTileKernel other hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let g := M.mixedMeanLayer side other hL K P S φ
    (∀ k < K, Summable (g k)) ∧ (∑ k ∈ range K, ∑' u, g k u) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramEstimates
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h hL hl
  refine ⟨L*C*E,by positivity,?_⟩
  intro side other D K hD F G hF hf hG hg σ hσ φ
  exact M.mixedMeanError (hu side hD F hF hf hσ) (hu other hD G hG hg hσ) φ

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions
open RowObservation

variable {L K : ℕ}

/-- Sum the bounds for each offset after regrouping the parent and child
index. The comparison costs vanish at the last level. -/
theorem offsetCost_sum {Y : Type*}
    {a : ℕ → ℤ × ChildOffset L → ℝ} {b : ChildOffset L → ℕ → ℤ × Y → ℝ} {B : ℝ}
    (hn : ∀ k < K, 0 ≤ a k)
    (hb : ∀ i, (∀ k ≤ K, Summable (b i k)) ∧
      (∑ k ∈ range (K+1), ∑' z, b i k z) ≤ B)
    (hp : ∀ i k, 0 ≤ b i k)
    (hu : ∀ k < K, ∀ j i, a k (j,i) ≤ L * ∑' y, b i k (j,y)) :
    (∀ k < K, Summable (a k)) ∧ (∑ k ∈ range K, ∑' u, a k u) ≤ (L:ℝ)^2 * B := by
  have hstep (k) (hk : k < K) : Summable (a k) ∧
      (∑' u, a k u) ≤ ∑ i, (L:ℝ) * ∑' z, b i k z := by
    have hs := hasSum_sum (s := univ) (f := fun i j => (L:ℝ) * ∑' y, b i k (j,y))
      (a := fun i => (L:ℝ) * ∑' z, b i k z) (by
        intro i _
        have h := (hb i).1 k hk.le
        rw [h.tsum_prod]
        exact h.prod.hasSum.mul_left _)
    have ht := sumCost_product (hn k hk) hs.summable (by
      intro j
      refine ⟨(hasSum_fintype _).summable,?_⟩
      rw [tsum_fintype]
      exact sum_le_sum fun i _ => hu k hk j i)
    exact ⟨ht.1,ht.2.trans_eq hs.tsum_eq⟩
  refine ⟨fun k hk => (hstep k hk).1,?_⟩
  refine (sum_le_sum fun k hk => (hstep k (mem_range.mp hk)).2).trans ?_
  rw [sum_comm]
  have hcost (i) : (∑ k ∈ range K, (L:ℝ) * ∑' z, b i k z) ≤ L * B := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hb i).2) (Nat.cast_nonneg _)
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (tsum_nonneg (hp i K))
  refine (sum_le_sum (fun i _ => hcost i)).trans_eq ?_
  rw [sum_const,card_univ,childOffset_card,nsmul_eq_mul,sq,mul_assoc]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {k : ℕ} {hL : 2 ≤ L} {other : ProductTileSide} {G : ℕ → M.EntryKernel}

theorem rowPairLayer_nonneg (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) {p : M.GridPair} (e : M.GridRelabel)
    (hp : ∀ k j, 0 ≤ p k j) (k : ℕ) : 0 ≤ M.rowPairLayer side hL K F p e k :=
  fun _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp _ _ _) (matrixHSsq_nonneg _))

theorem comparisonTest_difference (other : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (u : ℤ × ChildOffset L)
    (r s : M.IncidenceRow) :
    (scale L K (k+1):ℝ) *
        matrixHSsq (M.comparisonTest other hL hk G φ u r - M.comparisonTest other hL hk G φ u s) ≤
      L * ((scale L K k:ℝ) *
        matrixHSsq (M.gridPhysicalGram other hL K G k u.1 (φ k u s) -
          M.gridPhysicalGram other hL K G k u.1 (φ k u r))) := by
  let A := M.gridPhysicalGram other hL K G k u.1
  let D := gridChildMask hL hk u.1 u.2
  have he (X Y : Matrix (parentColumn L K k u.1) (parentColumn L K k u.1) ℂ) :
      matrixHSsq (X-Y) = matrixHSsq (Y-X) := by
    rw [matrixHSsq_norm_sq,matrixHSsq_norm_sq,norm_sub_rev]
  rw [he]
  change (scale L K (k+1):ℝ) * matrixHSsq
    (D * A (φ k u s) * D - D * A (φ k u r) * D) ≤ _
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  have hc := compression_HSsq_le (columnInclusion (childColumn_subset hL hk u.1 u.2))
    (Nat.cast_nonneg L) (A (φ k u s) - A (φ k u r))
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq ?_
  rw [scale_succ_mul hk,Nat.cast_mul]
  unfold A
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation
variable {R Z : Type*} [Fintype Z] {k n N : ℕ}

theorem historyWeight_prefix_cost (P : ℕ → RowObservation R) (p : n ≤ N) (r : R)
    {f : (Fin n → R) → ℝ} (hf : 0 ≤ f) (hs : Summable (fun x => historyWeight P n r x * f x)) :
    HasSum (fun y => historyWeight P N r y * f (takeLabels p y))
      (∑' x, historyWeight P n r x * f x) := by
  let g := fun y => historyWeight P N r y * f (takeLabels p y)
  have hn : 0 ≤ g := fun _ => mul_nonneg (historyWeight_pos P _ _ _).le (hf _)
  have he (x) : HasSum (fun y : suffixFiber p x => g y.val) (historyWeight P n r x * f x) := by
    have hx (y : suffixFiber p x) : takeLabels p y.val = x := y.property
    simp only [g,hx]
    exact (historyWeight_fiber P p x r).mul_right _
  have ht := (sumCost_fiber (takeLabels p) hn hs
    (fun x => ⟨(he x).summable,(he x).tsum_eq.le⟩)).1
  exact ht.hasSum_iff.mpr ((ht.hasSum.tsum_fiberwise (takeLabels p)).tsum_eq.symm.trans
    (tsum_congr fun x => (he x).tsum_eq))

theorem posteriorPair_congr {P Q : ℕ → RowObservation R}
    (hc : ∀ i < k+1, P i = Q i) :
    posteriorPair P k = posteriorPair Q k := by
  funext z
  refine tsum_congr fun x => ?_
  have he (r) : historyWeight P (k+1) r x = historyWeight Q (k+1) r x :=
    prod_congr rfl (fun i _ => by rw [hc i i.isLt])
  rw [posterior,posterior,he,he,historyMass_congr hc]

theorem posteriorPair_summable (P : ℕ → RowObservation R) (k : ℕ) (r s : R) :
    Summable (fun x => historyWeight P (k+1) r x * posterior P x s) := by
  refine (historyWeight_labels P (k+1) r).summable.of_nonneg_of_le
    (fun x => mul_nonneg (historyWeight_pos P _ _ _).le (posterior_pos P _ _).le) ?_
  intro x
  have h := posterior_hasSum P x
  exact mul_le_of_le_one_right (historyWeight_pos P _ _ _).le
    ((h.summable.le_tsum s (fun _ _ => (posterior_pos P _ _).le)).trans_eq h.tsum_eq)

theorem posteriorTest_sub_sq (P : ℕ → RowObservation R) {F : R → Matrix Z Z ℂ} {D : ℝ}
    (hF : ∀ r, ‖F r‖ ≤ D) (r : R) (x : Fin (k+1) → R)
    (hs : Summable (fun s => posterior P x s * matrixHSsq (F r - F s))) :
    matrixHSsq (F r - posteriorTest P F x) ≤ ∑' s, posterior P x s * matrixHSsq (F r - F s) := by
  have h := (matrixHSsq_labelSum (fun s => (posterior_pos P x s).le) (posterior_hasSum P x)
    (b := fun _ => 1) zero_le_one (fun _ => (abs_of_pos zero_lt_one).le) hs).2
  have hu := ((posterior_hasSum P x).smul_const (F r)).sub (posteriorTest_norm P hF x).1.hasSum
  simp only [one_smul,← smul_sub] at hu
  simp only [mul_one,one_pow,one_mul,hu.tsum_eq] at h
  exact h

/-- Integrate out the last child label and use Jensen in the posterior
of the remaining parent labels. The resulting pair law has the physical
row fixed in its first coordinate. -/
theorem posteriorVariance_row (P : ℕ → RowObservation R) {F : R → Matrix Z Z ℂ} {D : ℝ}
    (hF : ∀ r, ‖F r‖ ≤ D) (r : R) (p : k+1 ≤ N)
    (hs : Summable (fun s => posteriorPair P k (r,s) * matrixHSsq (F r - F s))) :
    let a := fun y => historyWeight P N r y *
      matrixHSsq (F r - posteriorTest P F (takeLabels p y))
    Summable a ∧ (∑' y, a y) ≤ ∑' s, posteriorPair P k (r,s) * matrixHSsq (F r - F s) := by
  let W := historyWeight P (k+1) r
  let g := fun z : R × (Fin (k+1) → R) =>
    W z.2 * (posterior P z.2 z.1 * matrixHSsq (F r - F z.1))
  have hn : 0 ≤ g := fun _ => mul_nonneg (historyWeight_pos P _ _ _).le
    (mul_nonneg (posterior_pos P _ _).le (matrixHSsq_nonneg _))
  have he (s) : HasSum (fun x => g (s,x))
      (posteriorPair P k (r,s) * matrixHSsq (F r - F s)) := by
    simp only [g,W,← mul_assoc]
    exact (posteriorPair_summable P k r s).hasSum.mul_right _
  have hg := hasSum_rowProduct g hn he hs.hasSum
  have hu (x) : W x * matrixHSsq (F r - posteriorTest P F x) ≤ ∑' s, g (s,x) := by
    have hw : 0 < W x := historyWeight_pos P _ _ _
    have ht : Summable (fun s => W x * (posterior P x s * matrixHSsq (F r - F s))) :=
      hg.summable.prod_symm.prod_factor x
    have ht' : Summable (fun s => posterior P x s * matrixHSsq (F r - F s)) := by
      simpa only [mul_div_cancel_left₀ _ hw.ne'] using ht.div_const (W x)
    dsimp only [g]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (posteriorTest_sub_sq P hF r x ht') hw.le
  have ht := hg.summable.prod_symm.prod
  have hh := ht.of_nonneg_of_le (fun _ => mul_nonneg (historyWeight_pos P _ _ _).le
    (matrixHSsq_nonneg _)) hu
  have hc := historyWeight_prefix_cost P p r (f := fun x => matrixHSsq (F r - posteriorTest P F x))
    (fun _ => matrixHSsq_nonneg _) hh
  refine ⟨hc.summable,hc.tsum_eq.trans_le ((hh.tsum_le_tsum hu ht).trans_eq ?_)⟩
  exact hg.summable.prod_symm.tsum_prod.symm.trans (((Equiv.prodComm _ _).tsum_eq g).trans hg.tsum_eq)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R Z : Type*} [Fintype Z] (P : ℕ → RowObservation R) {k : ℕ}

set_option maxHeartbeats 800000 in
/-- Integrate the physical row of an absolutely integrable history cost. -/
theorem historyWeight_integral {f : (Fin (k+1) → R) → ℝ}
    (hf : Summable (fun y => historyMass P y * f y)) :
    HasSum (fun z : R × (Fin (k+1) → R) => historyWeight P (k+1) z.1 z.2 * f z.2)
      (∑' y, historyMass P y * f y) := by
  let g := fun z : (Fin (k+1) → R) × R => historyWeight P (k+1) z.2 z.1 * f z.1
  have hr (y) : HasSum (fun r => g (y,r)) (historyMass P y * f y) :=
    (historyWeight_summable P y).hasSum.mul_right _
  have hn (y) : HasSum (fun r => ‖g (y,r)‖) ‖historyMass P y * f y‖ := by
    simp only [g,norm_mul,fun r => Real.norm_of_nonneg (historyWeight_pos P _ r y).le,
      Real.norm_of_nonneg (historyMass_pos P y).le]
    exact (historyWeight_summable P y).hasSum.mul_right _
  have hs : Summable g :=
    (hasSum_rowProduct (fun z => ‖g z‖) (fun _ => norm_nonneg _) hn hf.norm.hasSum).summable.of_norm
  have hu : HasSum g (∑' y, historyMass P y * f y) :=
    hs.hasSum_iff.mpr (hs.tsum_prod.trans (tsum_congr fun y => (hr y).tsum_eq))
  exact ((Equiv.prodComm R (Fin (k+1) → R)).hasSum_iff (f := g)).mpr hu

theorem historySquare_joint {f : (Fin (k+1) → R) → Matrix Z Z ℂ}
    {t : ℝ} (hf : Summable (historySquare P t f)) :
    HasSum (fun z : R × (Fin (k+1) → R) =>
      t * (historyWeight P (k+1) z.1 z.2 * matrixHSsq (f z.2)))
      (∑' y, historySquare P t f y) := by
  unfold historySquare at hf ⊢
  simp only [mul_left_comm t] at hf ⊢
  exact historyWeight_integral P (f := fun y => t * matrixHSsq (f y)) hf

theorem historyPairTest_joint {f B : (Fin (k+1) → R) → Matrix Z Z ℂ}
    {t : ℝ} (hf : Summable (historyPairTest P t f B)) :
    HasSum (fun z : R × (Fin (k+1) → R) =>
      t * (historyWeight P (k+1) z.1 z.2 * (f z.2 * B z.2).trace.re))
      (∑' y, historyPairTest P t f B y) := by
  unfold historyPairTest at hf ⊢
  simp only [mul_left_comm t] at hf ⊢
  exact historyWeight_integral P (f := fun y => t * (f y * B y).trace.re) hf

def rowVarianceCost (k : ℕ) (t : ℝ) (F : R → Matrix Z Z ℂ) (z : R × R) :=
  t * (posteriorPair P k z * matrixHSsq (F z.1 - F z.2))

theorem rowVariance_joint {F : R → Matrix Z Z ℂ} {D t : ℝ} (ht : 0 < t)
    (hF : ∀ r, ‖F r‖ ≤ D) (hs : Summable (rowVarianceCost P k t F)) :
    let B := fun y => posteriorTest P F (takeLabels (Nat.le_succ (k+1)) y)
    let g := fun z : R × (Fin (k+1+1) → R) => t * (historyWeight P (k+1+1) z.1 z.2 *
      matrixHSsq (F z.1 - B z.2))
    Summable g ∧ (∑' z, g z) ≤ ∑' z, rowVarianceCost P k t F z := by
  intro B g
  have hn : 0 ≤ g := fun _ => mul_nonneg ht.le
    (mul_nonneg (historyWeight_pos P _ _ _).le (matrixHSsq_nonneg _))
  obtain ⟨h,h'⟩ := sumCost_product hn hs.prod (by
    intro r
    have hr : Summable (fun s => posteriorPair P k (r,s) * matrixHSsq (F r - F s)) := by
      simpa only [rowVarianceCost,mul_div_cancel_left₀ _ ht.ne'] using (hs.prod_factor r).div_const t
    obtain ⟨hs',hu⟩ := posteriorVariance_row P hF r (Nat.le_succ (k+1)) hr
    refine ⟨hs'.mul_left t,?_⟩
    dsimp only [g,rowVarianceCost]
    rw [tsum_mul_left,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hu ht.le)
  exact ⟨h,h'.trans_eq hs.tsum_prod.symm⟩

theorem rowLabelMean_trace {f : (Fin (k+1) → R) → Matrix Z Z ℂ}
    {r : R} (hf : Summable (fun y => historyWeight P (k+1) r y • f y))
    (B : Matrix Z Z ℂ) (t : ℝ) :
    HasSum (fun y => t * (historyWeight P (k+1) r y * (f y * B).trace.re))
      (t * (rowLabelMean P f r * B).trace.re) := by
  have h (A : Matrix Z Z ℂ) : hsPair Bᴴ A = (A * B).trace.re := by
    change (Bᴴᴴ * A).trace.re = _
    rw [conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  have hu := (hf.hasSum.map (hsPair Bᴴ) (hsPair Bᴴ).continuous).mul_left t
  simp only [Function.comp_def,map_smul,smul_eq_mul] at hu
  simp only [h] at hu
  exact hu

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K k : ℕ} {hL : 2 ≤ L} {side other : ProductTileSide} {G : ℕ → M.EntryKernel}

/-- One bijection per child. On the terminal level, extend each family
by any bijection with the same distance bound. -/
def ComparisonExtension (K : ℕ) (φ : M.ComparisonRelabel L) (e : ChildOffset L → M.GridRelabel) :
    Prop := ∀ k < K, ∀ j i, e i k j = φ k (j,i)

def mixedVarianceLayer (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (k : ℕ)
    (u : ℤ × ChildOffset L) (z : M.IncidenceRow × M.IncidenceRow) : ℝ :=
  if hk : k < K then rowVarianceCost (M.childObservations side hL K k u.1 u.2)
    k (scale L K (k+1)) (M.comparisonTest other hL hk G φ u) z else 0

theorem mixedVarianceLayer_nonneg (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (k : ℕ)
    (u : ℤ × ChildOffset L) : 0 ≤ M.mixedVarianceLayer side other hL K G φ k u := by
  intro z
  unfold mixedVarianceLayer
  split
  · exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (posteriorPair_nonneg _ _ _) (matrixHSsq_nonneg _))
  · exact le_rfl

theorem mixedVarianceLayer_bound (side other : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (G : ℕ → M.EntryKernel) {φ : M.ComparisonRelabel L} {e : ChildOffset L → M.GridRelabel}
    (he : M.ComparisonExtension K φ e) (j : ℤ) (i : ChildOffset L)
    (z : M.IncidenceRow × M.IncidenceRow) :
    M.mixedVarianceLayer side other hL K G φ k (j,i) z ≤
      L * M.rowPairLayer other hL K G (M.gridPosteriorPair side hL K) (e i) k (j,z) := by
  have h := M.comparisonTest_difference other hL hk G φ (j,i) z.1 z.2
  simp only [mixedVarianceLayer,rowVarianceCost,rowPairLayer,gridPosteriorPair,dite_eq_left hk]
  rw [posteriorPair_congr (M.childObservations_agree side hL hk j i),he k hk j i,
    mul_left_comm (scale L K (k+1):ℝ),mul_left_comm (scale L K k:ℝ),mul_left_comm (L:ℝ)]
  exact mul_le_mul_of_nonneg_left h (posteriorPair_nonneg _ _ _)

/-- Integrate the variance bound against the parent pair law, separately
for each child offset. The weight in the variance is the child length. -/
theorem mixedVariance_sum (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (G : ℕ → M.EntryKernel) {φ : M.ComparisonRelabel L} {e : ChildOffset L → M.GridRelabel}
    (he : M.ComparisonExtension K φ e) {B : ℝ}
    (h : ∀ i,
      let b := M.rowPairLayer other hL K G (M.gridPosteriorPair side hL K) (e i)
      (∀ k ≤ K, Summable (b k)) ∧ (∑ k ∈ range (K+1), ∑' z, b k z) ≤ B) :
    let a := M.mixedVarianceLayer side other hL K G φ
    (∀ k < K, ∀ u, Summable (a k u)) ∧ (∀ k < K, Summable (fun u => ∑' z, a k u z)) ∧
    (∑ k ∈ range K, ∑' u, ∑' z, a k u z) ≤ (L:ℝ)^2 * B := by
  intro a
  let b := fun i => M.rowPairLayer other hL K G (M.gridPosteriorPair side hL K) (e i)
  have hp (i k) : 0 ≤ b i k := M.rowPairLayer_nonneg other hL K G (e i)
    (fun k j => (M.gridPosteriorPair_marginals side hL K k j).nonneg) k
  have hn (k u) : 0 ≤ a k u := M.mixedVarianceLayer_nonneg side other hL K G φ k u
  have hb (k) (hk : k < K) (j) (i) := M.mixedVarianceLayer_bound side other hL hk G he j i
  have hs (k) (hk : k < K) (u : ℤ × ChildOffset L) : Summable (a k u) :=
    (((h u.2).1 k hk.le).prod_factor u.1).mul_left (L:ℝ) |>.of_nonneg_of_le
      (hn k u) (hb k hk u.1 u.2)
  refine ⟨hs,offsetCost_sum (fun k _ u => tsum_nonneg (hn k u)) h hp ?_⟩
  intro k hk j i
  refine ((hs k hk (j,i)).tsum_le_tsum (hb k hk j i)
    ((((h i).1 k hk.le).prod_factor j).mul_left (L:ℝ))).trans_eq ?_
  rw [tsum_mul_left]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions.GradedModel
open RowObservation
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K k : ℕ} {hL : 2 ≤ L} {side : ProductTileSide} {F : ℕ → M.EntryKernel}
  {σ V C E : ℝ} {φ : M.ComparisonRelabel L}

def rowPowerCost (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (φ δ : M.ComparisonRelabel L)
    (k : ℕ) (u : ℤ × ChildOffset L) (s : M.IncidenceRow) : ℝ :=
  if hk : k < K then (scale L K (k+1):ℝ) * matrixHSsq
    (M.comparisonTest side hL hk F φ u (δ k u s) - M.comparisonTest side hL hk F φ u s)
  else 0

theorem rowPowerCost_nonneg (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (φ δ : M.ComparisonRelabel L)
    (k : ℕ) (u : ℤ × ChildOffset L) : 0 ≤ M.rowPowerCost side hL K F φ δ k u := by
  intro s
  unfold rowPowerCost
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (matrixHSsq_nonneg _)
  · exact le_rfl

def powerGraph (δ : M.ComparisonRelabel L) (i : ChildOffset L) : M.GridPair :=
  fun k j => rowGraph (δ k (j,i))

theorem rowPowerCost_column (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) {φ : M.ComparisonRelabel L} (δ : M.ComparisonRelabel L)
    {e : ChildOffset L → M.GridRelabel} (he : M.ComparisonExtension K φ e)
    (j : ℤ) (i : ChildOffset L)
    (hs : Summable (M.rowPairLayer side hL K F (M.powerGraph δ i) (e i) k)) :
    Summable (M.rowPowerCost side hL K F φ δ k (j,i)) ∧
      (∑' s, M.rowPowerCost side hL K F φ δ k (j,i) s) ≤
        L * ∑' z, M.rowPairLayer side hL K F (M.powerGraph δ i) (e i) k (j,z) := by
  let A := M.gridPhysicalGram side hL K F k j
  let τ := δ k (j,i)
  let b := fun z : M.IncidenceRow × M.IncidenceRow => (scale L K k:ℝ) *
    matrixHSsq (A (φ k (j,i) z.2) - A (φ k (j,i) z.1))
  have hg : (fun z => M.rowPairLayer side hL K F (M.powerGraph δ i) (e i) k (j,z)) =
      fun z => rowGraph τ z * b z := by
    funext z
    simp only [rowPairLayer,powerGraph,he k hk j i,mul_left_comm (scale L K k:ℝ)]
    rfl
  have h := hs.prod_factor j
  rw [hg] at h
  have hr := (rowGraph_integral τ b h).mul_left (L:ℝ)
  have hu (s) : M.rowPowerCost side hL K F φ δ k (j,i) s ≤ L * b (s,τ s) := by
    rw [rowPowerCost,dite_eq_left hk,matrixHSsq_norm_sq,norm_sub_rev,← matrixHSsq_norm_sq]
    exact M.comparisonTest_difference side hL hk F φ (j,i) s (τ s)
  have ha := hr.summable.of_nonneg_of_le
    (M.rowPowerCost_nonneg side hL K F φ δ k (j,i)) hu
  refine ⟨ha,(ha.tsum_le_tsum hu hr.summable).trans_eq ?_⟩
  rw [hg]
  exact hr.tsum_eq

structure RowPowerEstimate (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (φ δ : M.ComparisonRelabel L) (B : ℝ) : Prop where
  rows : ∀ k < K, ∀ u, Summable (M.rowPowerCost side hL K F φ δ k u)
  columns : ∀ k < K, Summable (fun u => ∑' s, M.rowPowerCost side hL K F φ δ k u s)
  bound : (∑ k ∈ range K, ∑' u, ∑' s, M.rowPowerCost side hL K F φ δ k u s) ≤ B

theorem rowPowerCost_sum (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) {φ : M.ComparisonRelabel L} (δ : M.ComparisonRelabel L)
    {e : ChildOffset L → M.GridRelabel} (he : M.ComparisonExtension K φ e) {B : ℝ}
    (h : ∀ i,
      let b := M.rowPairLayer side hL K F (M.powerGraph δ i) (e i)
      (∀ k ≤ K, Summable (b k)) ∧ (∑ k ∈ range (K+1), ∑' z, b k z) ≤ B) :
    M.RowPowerEstimate side hL K F φ δ ((L:ℝ)^2 * B) := by
  have hh (k) (hk : k < K) (j) (i) :=
    M.rowPowerCost_column side hL hk F δ he j i ((h i).1 k hk.le)
  have hp (i k) := M.rowPairLayer_nonneg side hL K F (p := M.powerGraph δ i)
    (e i) (fun _ _ => (rowGraph_marginals _).nonneg) k
  have ha := offsetCost_sum
    (a := fun k u => ∑' s, M.rowPowerCost side hL K F φ δ k u s)
    (fun k _ u => tsum_nonneg (M.rowPowerCost_nonneg side hL K F φ δ k u))
    h hp (fun k hk j i => (hh k hk j i).2)
  exact ⟨fun k hk u => (hh k hk u.1 u.2).1,ha.1,ha.2⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R Z : Type*} [Fintype Z] {k : ℕ}

set_option maxHeartbeats 800000 in
/-- The linear term is tested against the posterior mean on the parent
history. The centered part is bounded by the square of the difference
and the two-row cost of the test, with the child length throughout. -/
theorem mixedLinearColumn (P : ℕ → RowObservation R) {t D : ℝ} (ht : 0 < t)
    {f : (Fin (k+1+1) → R) → Matrix Z Z ℂ} {F : R → Matrix Z Z ℂ}
    (hf : Summable (historySquare P t f))
    (hb : ∀ r, ‖F r‖ ≤ D) (hs : Summable (fun r => t * matrixHSsq (F r)))
    (hv : Summable (rowVarianceCost P k t F)) :
    let g := fun r => t * (rowLabelMean P f r * F r).trace.re
    Summable g ∧ |∑' r, g r| ≤ |mixedMeanColumn P t f F| +
      (∑' y, historySquare P t f y) + ∑' z, rowVarianceCost P k t F z := by
  intro g
  let p := Nat.le_succ (k+1)
  let B := fun y => posteriorTest P F (takeLabels p y)
  let W := fun z : R × (Fin (k+1+1) → R) => historyWeight P (k+1+1) z.1 z.2
  let d := fun z : R × (Fin (k+1+1) → R) =>
    t * (W z * (f z.2 * (F z.1 - B z.2)).trace.re)
  have ha := historySquare_joint P hf
  obtain ⟨hw,hu⟩ := rowVariance_joint P ht hb hv
  let c := fun z : R × (Fin (k+1+1) → R) =>
    t * (W z * matrixHSsq (f z.2)) + t * (W z * matrixHSsq (F z.1 - B z.2))
  have hc : Summable c := ha.summable.add hw
  have hd (z) : ‖d z‖ ≤ c z := by
    have hp : 0 ≤ W z := (historyWeight_pos P _ _ _).le
    unfold d c
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hp,
      ← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (mixedTrace_norm _ _)) hp) ht.le
  have hdn := hc.of_nonneg_of_le (fun _ => norm_nonneg _) hd
  have hsum : |∑' z, d z| ≤ (∑' y, historySquare P t f y) + ∑' z, rowVarianceCost P k t F z := by
    refine (norm_tsum_le_tsum_norm hdn).trans ((hdn.tsum_le_tsum hd hc).trans ?_)
    exact (ha.summable.tsum_add hw).trans_le (add_le_add ha.tsum_eq.le hu)
  have htest := prefixSquare_summable P (Nat.succ_pos k) p ht.le (posteriorTest_square P k ht.le hs)
  have hm := historyPairTest_joint P
    (historyPairTest_summable P (Nat.succ_pos _) ht.le hf htest)
  let a := fun z : R × (Fin (k+1+1) → R) => t * (W z * (f z.2 * F z.1).trace.re)
  have ht' : HasSum a (mixedMeanColumn P t f F + ∑' z, d z) := by
    convert hm.add hdn.of_norm.hasSum using 1
    funext z
    change t * (W z * (f z.2 * F z.1).trace.re) =
      t * (W z * (f z.2 * B z.2).trace.re) + d z
    unfold d
    rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
    ring
    rfl
  have hr (r) : (∑' y, a (r,y)) = g r :=
    (rowLabelMean_trace P (rowLabelMean_sq P ((rowLabelEnergy_sum P ht hf).1 r)).1 (F r) t).tsum_eq
  have he : (fun r => ∑' y, a (r,y)) = g := funext hr
  have hg := ht'.summable.prod
  change Summable (fun r => ∑' y, a (r,y)) at hg
  rw [he] at hg
  refine ⟨hg,?_⟩
  have hval := ht'.summable.tsum_prod.symm.trans ht'.tsum_eq
  rw [he] at hval
  rw [hval,add_assoc |mixedMeanColumn P t f F|]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hsum)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K k : ℕ} {hL : 2 ≤ L} {side other : ProductTileSide} {F G : ℕ → M.EntryKernel}
  {σ V C E : ℝ} {φ : M.ComparisonRelabel L}

def mixedLinearLayer (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (k : ℕ)
    (u : ℤ × ChildOffset L) (r : M.IncidenceRow) : ℝ :=
  if hk : k < K then (scale L K (k+1):ℝ) * (M.physicalChildDifference side hL hk F u r *
    M.comparisonTest other hL hk G φ u r).trace.re else 0

def mixedLinearCost (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (k : ℕ)
    (u : ℤ × ChildOffset L) :=
  |∑' r, M.mixedLinearLayer side other hL K F G φ k u r|

theorem mixedLinearLayer_bound (hf : M.GramGridEstimates side hL K F σ V C E)
    (hg : M.GramGridEstimates other hL K G σ V C E) (hk : k < K) (u : ℤ × ChildOffset L)
    (hv : Summable (M.mixedVarianceLayer side other hL K G φ k u)) :
    Summable (M.mixedLinearLayer side other hL K F G φ k u) ∧
    M.mixedLinearCost side other hL K F G φ k u ≤
      M.mixedMeanLayer side other hL K F G φ k u +
      (∑' y, M.childSquareLayer side hL K F 0 k (u,y)) +
      ∑' z, M.mixedVarianceLayer side other hL K G φ k u z := by
  have ht : 0 < (scale L K (k+1):ℝ) := Nat.cast_pos.mpr (truncationScale_pos hL K _)
  have hs := ((M.childSquareSum hf 0).1 k (mem_Ico.mpr ⟨Nat.zero_le _,hk⟩)).prod_factor u
  have hb (r) : ‖M.comparisonTest other hL hk G φ u r‖ ≤ L*(C*σ^2) :=
    M.gridPhysicalCompression_norm hg hk u _
  unfold mixedVarianceLayer at hv
  unfold mixedLinearCost mixedLinearLayer mixedMeanLayer childSquareLayer mixedVarianceLayer
  simp only [dite_eq_left hk,childSquareLayer] at hv hs ⊢
  exact mixedLinearColumn (M.childObservations side hL K k u.1 u.2) ht hs hb
    (M.comparisonTest_square hg hk φ u) hv

structure MixedLinearEstimate (side other : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F G : ℕ → M.EntryKernel) (φ : M.ComparisonRelabel L) (B : ℝ) : Prop where
  rows : ∀ k < K, ∀ u, Summable (M.mixedLinearLayer side other hL K F G φ k u)
  columns : ∀ k < K, Summable (M.mixedLinearCost side other hL K F G φ k)
  bound : (∑ k ∈ range K, ∑' u, M.mixedLinearCost side other hL K F G φ k u) ≤ B

theorem mixedLinear_sum (hf : M.GramGridEstimates side hL K F σ V C E)
    (hg : M.GramGridEstimates other hL K G σ V C E)
    {e : ChildOffset L → M.GridRelabel} (he : M.ComparisonExtension K φ e) {B : ℝ}
    (h : ∀ i,
      let b := M.rowPairLayer other hL K G (M.gridPosteriorPair side hL K) (e i)
      (∀ k ≤ K, Summable (b k)) ∧ (∑ k ∈ range (K+1), ∑' z, b k z) ≤ B) :
    M.MixedLinearEstimate side other hL K F G φ
      (L*C*E*σ^2*V + (C + 2*L*C*E)*σ^2*V + (L:ℝ)^2*B) := by
  obtain ⟨hv,hv',hvb⟩ := M.mixedVariance_sum side other hL K G he h
  obtain ⟨hm,hmb⟩ := M.mixedMeanError hf hg φ
  obtain ⟨hd,hdb⟩ := M.childSquareSum hf 0
  rw [Nat.Ico_zero_eq_range] at hd hdb
  have hr (k) (hk : k < K) (u) := M.mixedLinearLayer_bound hf hg hk u (hv k hk u)
  have hc (k) (hk : k < K) : Summable (M.mixedLinearCost side other hL K F G φ k) ∧
      (∑' u, M.mixedLinearCost side other hL K F G φ k u) ≤
        (∑' u, M.mixedMeanLayer side other hL K F G φ k u) +
        (∑' z, M.childSquareLayer side hL K F 0 k z) +
        ∑' u, ∑' z, M.mixedVarianceLayer side other hL K G φ k u z := by
    have hs := hd k (mem_range.mpr hk)
    have ha := ((hm k hk).hasSum.add hs.prod.hasSum).add (hv' k hk).hasSum
    have hn : 0 ≤ M.mixedLinearCost side other hL K F G φ k := fun _ => abs_nonneg _
    have ht := ha.summable.of_nonneg_of_le hn (fun u => (hr k hk u).2)
    refine ⟨ht,(ht.tsum_le_tsum (fun u => (hr k hk u).2) ha.summable).trans_eq ?_⟩
    rw [hs.tsum_prod]
    exact ha.tsum_eq
  refine ⟨fun k hk u => (hr k hk u).1,fun k hk => (hc k hk).1,?_⟩
  refine (sum_le_sum (fun k hk => (hc k (mem_range.mp hk)).2)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add hmb hdb) hvb

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem series_abs_bound {I : Type*} {f g : I → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ i, |f i| ≤ g i) : |∑' i, f i| ≤ ∑' i, g i := by
  refine abs_le.mpr ⟨?_,hf.tsum_le_tsum (fun i => (abs_le.mp (h i)).2) hg⟩
  rw [← tsum_neg]
  exact hg.neg.tsum_le_tsum (fun i => (abs_le.mp (h i)).1) hf

theorem sumColumn_abs_sub {I R : Type*} {f g : I × R → ℝ} {b : I → ℝ}
    (hf : Summable f) (hg : Summable g) (hb : Summable b)
    (h : ∀ i, |(∑' r, f (i,r)) - ∑' r, g (i,r)| ≤ b i) :
    |(∑' z, f z) - ∑' z, g z| ≤ ∑' i, b i := by
  rw [hf.tsum_prod,hg.tsum_prod,← hf.prod.tsum_sub hg.prod]
  exact series_abs_bound (hf.prod.sub hg.prod) hb h

theorem sumColumn_linear {R : Type*} {a b f g q : R → ℝ} (e : Equiv.Perm R)
    (ha : Summable a) (hb : Summable b) (hf : Summable f) (hg : Summable g) (hq : Summable q)
    (h : ∀ r, |a r - b r - f r - g (e r)| ≤ q r) :
    |(∑' r, a r) - ∑' r, b r| ≤ |∑' r, f r| + |∑' r, g r| + ∑' r, q r := by
  have hg' : Summable (fun r => g (e r)) := (e.summable_iff (f := g)).mpr hg
  have hu : |∑' r, (a r - b r - f r - g (e r))| ≤ ∑' r, q r :=
    series_abs_bound (((ha.sub hb).sub hf).sub hg') hq h
  rw [((ha.sub hb).sub hf).tsum_sub hg',(ha.sub hb).tsum_sub hf,ha.tsum_sub hb,e.tsum_eq] at hu
  have hsub (x y u v t : ℝ) (hxy : |x-y-u-v| ≤ t) : |x-y| ≤ |u| + |v| + t := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [(abs_le.mp hxy).1,neg_le_abs u,neg_le_abs v]
    · linarith only [(abs_le.mp hxy).2,le_abs_self u,le_abs_self v]
  exact hsub _ _ _ _ _ hu

theorem sumColumn_compare {I J R : Type*} (T : I ≃ J) (e : I → Equiv.Perm R)
    {a : J × R → ℝ} {b q : I × R → ℝ} {f g : I → R → ℝ}
    (ha : Summable a) (hb : Summable b) (hq : Summable q)
    (hf : ∀ i, Summable (f i)) (hg : ∀ i, Summable (g i))
    (hf' : Summable (fun i => |∑' r, f i r|)) (hg' : Summable (fun i => |∑' r, g i r|))
    (h : ∀ i r, |a (T i,r) - b (i,r) - f i r - g i (e i r)| ≤ q (i,r)) :
    |(∑' z, a z) - ∑' z, b z| ≤ (∑' i, |∑' r, f i r|) + (∑' i, |∑' r, g i r|) +
      ∑' z, q z := by
  let E := T.prodCongr (Equiv.refl R)
  have hs : Summable (fun z : I × R => a (T z.1,z.2)) := (E.summable_iff (f := a)).mpr ha
  have hd := (hf'.hasSum.add hg'.hasSum).add hq.prod.hasSum
  have hu := sumColumn_abs_sub hs hb hd.summable (fun i =>
    sumColumn_linear (e i) (ha.prod_factor (T i)) (hb.prod_factor i)
      (hf i) (hg i) (hq.prod_factor i) (h i))
  rw [← E.tsum_eq a,hq.tsum_prod]
  exact hu.trans_eq hd.tsum_eq

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}
  {e : M.GridRelabel} {A B : ℝ}

def inverseComparison (φ : M.ComparisonRelabel L) : M.ComparisonRelabel L :=
  fun k u => (φ k u).symm

theorem mixedExpansion_abs (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (e : M.GridRelabel) (hk : k < K)
    (u : ℤ × ChildOffset L) (r : M.IncidenceRow) :
    let φ := M.comparisonPlus L e
    |M.mixedEnergyLayer hL K F G e (k+1) (childColumnIndex u.1 u.2,r) -
      M.comparisonLayer hL K F G φ k (u,r) -
      M.mixedLinearLayer .P .S hL K F G φ k u r -
      M.mixedLinearLayer .S .P hL K G F (M.inverseComparison φ) k u (φ k u r)| ≤
      M.mixedBilinearLayer hL K F G φ k (u,r) := by
  intro φ
  let s := φ k u r
  let a := M.gridPhysicalCompression .P hL hk F u r
  let y := M.physicalChildDifference .S hL hk G u s
  let x := M.physicalChildDifference .P hL hk F u r
  let t := (scale L K (k+1):ℝ)
  have he := M.mixedEnergy_child_expand hf hg e hk u r
  have hp : M.mixedLinearLayer .S .P hL K G F (M.inverseComparison φ) k u (φ k u r) =
      t * (a*y).trace.re := by
    rw [mixedLinearLayer,dite_eq_left hk,comparisonTest,inverseComparison,Equiv.symm_apply_apply,
      Matrix.trace_mul_comm]
  rw [he,hp,mixedLinearLayer,dite_eq_left hk,comparisonTest]
  change |M.comparisonLayer hL K F G φ k (u,r) +
      t * (x * M.gridPhysicalCompression .S hL hk G u s).trace.re +
      t * (a*y).trace.re + t * (x*y).trace.re -
      M.comparisonLayer hL K F G φ k (u,r) -
      t * (x * M.gridPhysicalCompression .S hL hk G u s).trace.re - t * (a*y).trace.re| ≤ _
  rw [show ∀ b c d z : ℝ, b+c+d+z-b-c-d = z by intros; ring,
    mixedBilinearLayer,dite_eq_left hk,abs_mul,abs_of_nonneg (show 0 ≤ t from Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)

set_option maxHeartbeats 800000 in
theorem mixedGramChange_layer (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E)
    (ha : M.MixedLinearEstimate .P .S hL K F G (M.comparisonPlus L e) A)
    (hb : M.MixedLinearEstimate .S .P hL K G F (M.inverseComparison (M.comparisonPlus L e)) B)
    (hk : k < K) :
    let φ := M.comparisonPlus L e
    |M.mixedEnergy hL K F G e (k+1) - M.mixedComparison hL K F G φ k| ≤
      (∑' u, M.mixedLinearCost .P .S hL K F G φ k u) +
      (∑' u, M.mixedLinearCost .S .P hL K G F (M.inverseComparison φ) k u) +
      ∑' z, M.mixedBilinearLayer hL K F G φ k z := by
  intro φ
  refine sumColumn_compare (childColumnEquiv hL) (φ k) (M.mixedEnergy_bound hf hg e hk).2.1
    (M.mixedComparison_bound hf hg φ hk).2.1 ((M.mixedBilinearError hf hg φ).1 k hk)
    (ha.rows k hk) (hb.rows k hk) (ha.columns k hk) (hb.columns k hk) ?_
  intro u r
  rw [childColumnEquiv_apply]
  exact M.mixedExpansion_abs hf hg e hk u r

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}

def shiftIteration (K : ℕ) (e : M.GridRelabel) (n : ℕ) : M.ComparisonRelabel L :=
  fun k u => M.rowShift K e u.2 k u.1 ^ n

def firstShiftTest (L : ℕ) (e : M.GridRelabel) : M.ComparisonRelabel L :=
  M.inverseComparison (M.comparisonMinus L e)

def secondShiftTest (L : ℕ) : M.ComparisonRelabel L := fun _ _ => Equiv.refl _

def shiftCost (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel) (e : M.GridRelabel)
    (j k : ℕ) (u : ℤ × ChildOffset L) (s : M.IncidenceRow) :=
  let τ := M.shiftIteration (L := L) K e (2^j)
  M.rowPowerCost .P hL K F (M.firstShiftTest L e) (M.inverseComparison τ) k u s +
    M.rowPowerCost .S hL K G (M.secondShiftTest L) τ k u s

theorem shiftCost_nonneg (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel) (e : M.GridRelabel)
    (j k : ℕ) (u : ℤ × ChildOffset L) : 0 ≤ M.shiftCost hL K F G e j k u :=
  fun _ => add_nonneg (M.rowPowerCost_nonneg _ _ _ _ _ _ _ _ _)
    (M.rowPowerCost_nonneg _ _ _ _ _ _ _ _ _)

/-- Separate the two fields in the translation error. The inverse power
acts on the transported first field and the forward power on the second. -/
theorem shiftCost_sum {e : M.GridRelabel} (j : ℕ) {B : ℝ}
    (ha : M.RowPowerEstimate .P hL K F (M.firstShiftTest L e)
      (M.inverseComparison (M.shiftIteration K e (2^j))) B)
    (hb : M.RowPowerEstimate .S hL K G (M.secondShiftTest L) (M.shiftIteration K e (2^j)) B) :
    let a := M.shiftCost hL K F G e j
    (∀ k < K, ∀ u, Summable (a k u)) ∧
    (∀ k < K, Summable (fun u => ∑' s, a k u s)) ∧
    (∑ k ∈ range K, ∑' u, ∑' s, a k u s) ≤ 2*B := by
  intro a
  have he (k) (hk : k < K) (u) := (ha.rows k hk u).tsum_add (hb.rows k hk u)
  refine ⟨fun k hk u => (ha.rows k hk u).add (hb.rows k hk u),?_,?_⟩
  · intro k hk
    unfold a shiftCost
    simp only [he k hk]
    exact (ha.columns k hk).add (hb.columns k hk)
  · rw [two_mul]
    refine le_trans ?_ (add_le_add ha.bound hb.bound)
    rw [← sum_add_distrib]
    refine sum_le_sum fun k hk => le_of_eq ?_
    have hk' := mem_range.mp hk
    unfold a shiftCost
    simp only [he k hk']
    exact (ha.columns k hk').tsum_add (hb.columns k hk')

variable [M.AxisLaws]

theorem shiftCost_bound {D : ℝ} (hD : 0 ≤ D) (hL : 2 ≤ L) {C E : ℝ}
    (hC : 0 < C) (hE : 0 < E) :
    ∃ B A : ℝ, 0 < B ∧ 1 ≤ A ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h → ∀ j,
    let a := M.shiftCost hL K F G (M.gridRowMap L K h) j
    (∀ k < K, ∀ u, Summable (a k u)) ∧
    (∀ k < K, Summable (fun u => ∑' s, a k u s)) ∧
    (∑ k ∈ range K, ∑' u, ∑' s, a k u s) ≤
      B * (1 + Real.log (A*(2:ℝ)^j))^2 * σ^2 * V := by
  obtain ⟨A,hA,h⟩ := M.rowShiftPowers hD
  obtain ⟨T,hT,ht⟩ := M.weightedRowSquare hL hC hE
  refine ⟨2*(L:ℝ)^2*T,A,by positivity,hA,?_⟩
  intro K F G σ V hf hg h₀ hh j a
  let e := M.gridRowMap L K h₀
  let τ := M.shiftIteration (L := L) K e (2^j)
  let δ := M.inverseComparison τ
  let R := A*(2:ℝ)^j
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
  have hu (i : ChildOffset L) (k) (hk : k ≤ K) (l : ℤ) :=
    h hL hh i k hk l (2^j) (one_le_pow₀ (by decide))
  have h₁ (i : ChildOffset L) : M.WeightedRowMeasure .P L K R 1 (M.powerGraph δ i)
      (fun _ _ _ => 1) (M.inverseRowMap e) := by
    refine ⟨fun _ _ _ => (rowGraph_marginals _).nonneg,?_,fun _ _ _ _ => le_rfl,?_⟩
    · intro k _ l
      simp only [one_pow,mul_one]
      exact rowGraph_marginals _
    · intro k hk l z hz
      rw [rowGraph_nonzero hz,mul_one]
      have hv := ((hu i k hk l).2.2.2 z.1).2
      push_cast at hv
      exact hv
  have h₂ (i : ChildOffset L) : M.WeightedRowMeasure .S L K R 1 (M.powerGraph τ i)
      (fun _ _ _ => 1) (fun _ _ => Equiv.refl _) := by
    refine ⟨fun _ _ _ => (rowGraph_marginals _).nonneg,?_,fun _ _ _ _ => le_rfl,?_⟩
    · intro k _ l
      simp only [one_pow,mul_one]
      exact rowGraph_marginals _
    · intro k hk l z hz
      rw [rowGraph_nonzero hz,mul_one]
      have hv := ((hu i k hk l).1.2.2 z.1).1
      push_cast at hv
      exact hv
  have hp := M.rowPowerCost_sum .P hL K F (φ := M.firstShiftTest L e) δ
    (e := fun _ => M.inverseRowMap e) (fun _ _ _ _ => rfl)
    (fun i => ht .P hf hr zero_lt_one (h₁ i))
  have hs := M.rowPowerCost_sum .S hL K G (φ := M.secondShiftTest L) τ
    (e := fun _ _ _ => Equiv.refl _) (fun _ _ _ _ => rfl)
    (fun i => ht .S hg hr zero_lt_one (h₂ i))
  obtain ⟨ha,hb,hc⟩ := M.shiftCost_sum j hp hs
  refine ⟨ha,hb,hc.trans_eq ?_⟩
  unfold R
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {Z R : Type*} [Fintype Z]

theorem trace_mul_norm_le_HS (A B : Matrix Z Z ℂ) :
    ‖(A*B).trace‖ ≤ Real.sqrt (matrixHSsq A) * Real.sqrt (matrixHSsq B) := by
  rw [Matrix.trace,matrixHSsq,matrixHSsq,sum_comm (f := fun i j => ‖B i j‖^2)]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le univ
    (f := fun i => ∑ j, ‖A i j‖^2) (g := fun i => ∑ j, ‖B j i‖^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun j => ‖A i j‖) (fun j => ‖B j i‖)

def translationPairing (f g : R → Matrix Z Z ℂ) (τ : Equiv.Perm R) :=
  ∑' s, (f s * g (τ s)).trace

variable {f g : R → Matrix Z Z ℂ}

theorem translationPairing_bound
    (hf : Summable (fun s => matrixHSsq (f s))) (hg : Summable (fun s => matrixHSsq (g s)))
    (τ : Equiv.Perm R) :
    Summable (fun s => ‖(f s * g (τ s)).trace‖) ∧
    ‖translationPairing f g τ‖ ≤
      Real.sqrt (∑' s, matrixHSsq (f s)) * Real.sqrt (∑' s, matrixHSsq (g s)) := by
  have hg' : Summable (fun s => matrixHSsq (g (τ s))) := τ.summable_iff.mpr hg
  have h (S : Finset R) : (∑ s ∈ S, ‖(f s * g (τ s)).trace‖) ≤
      Real.sqrt (∑' s, matrixHSsq (f s)) * Real.sqrt (∑' s, matrixHSsq (g s)) := by
    refine (sum_le_sum fun s _ => trace_mul_norm_le_HS (f s) (g (τ s))).trans ?_
    refine (Real.sum_sqrt_mul_sqrt_le S (fun s => matrixHSsq_nonneg (f s))
      (fun s => matrixHSsq_nonneg (g (τ s)))).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (hf.sum_le_tsum S (fun _ _ => matrixHSsq_nonneg _)))
      (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (hg'.sum_le_tsum S (fun _ _ => matrixHSsq_nonneg _)).trans_eq
      (τ.tsum_eq (fun s => matrixHSsq (g s)))
  have hs := summable_of_sum_le (fun _ => norm_nonneg _) h
  exact ⟨hs,(norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le h)⟩

def translationIncrement (f g : R → Matrix Z Z ℂ) (τ : Equiv.Perm R) :=
  ∑' s, (f s * (g (τ s) - g s)).trace

def translationError (f g : R → Matrix Z Z ℂ) (τ : Equiv.Perm R) :=
  ∑' s, ((f (τ.symm s) - f s) * (g (τ s) - g s)).trace

theorem translationIncrement_hasSum
    (hf : Summable (fun s => matrixHSsq (f s))) (hg : Summable (fun s => matrixHSsq (g s)))
    (τ : Equiv.Perm R) :
    HasSum (fun s => (f s * (g (τ s) - g s)).trace)
      (translationPairing f g τ - translationPairing f g 1) := by
  simp only [Matrix.mul_sub,Matrix.trace_sub]
  exact (translationPairing_bound hf hg τ).1.of_norm.hasSum.sub
    (translationPairing_bound hf hg 1).1.of_norm.hasSum

theorem translationIncrement_bound
    (hf : Summable (fun s => matrixHSsq (f s))) (hg : Summable (fun s => matrixHSsq (g s)))
    (τ : Equiv.Perm R) :
    ‖translationIncrement f g τ‖ ≤
      2 * (Real.sqrt (∑' s, matrixHSsq (f s)) * Real.sqrt (∑' s, matrixHSsq (g s))) := by
  rw [translationIncrement,(translationIncrement_hasSum hf hg τ).tsum_eq,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (translationPairing_bound hf hg τ).2
    (translationPairing_bound hf hg 1).2)

end NilpotentActions
end

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace NilpotentActions

variable {R Z : Type*} [Fintype Z] {f g : R → Matrix Z Z ℂ}
  (hf : Summable (fun s => matrixHSsq (f s))) (hg : Summable (fun s => matrixHSsq (g s)))
  (τ : Equiv.Perm R)

include hf hg

theorem translationError_hasSum :
    HasSum (fun s => ((f (τ.symm s) - f s) * (g (τ s) - g s)).trace)
      ((translationPairing f g (τ^2) - translationPairing f g τ) - translationIncrement f g τ) := by
  have h₁ : HasSum (fun s => (f (τ.symm s) * (g (τ s) - g s)).trace)
      (translationPairing f g (τ^2) - translationPairing f g τ) := by
    apply τ.hasSum_iff.mp
    simp only [Function.comp_def,Equiv.symm_apply_apply,Matrix.mul_sub,Matrix.trace_sub]
    have h := (translationPairing_bound hf hg (τ^2)).1.of_norm.hasSum.sub
      (translationPairing_bound hf hg τ).1.of_norm.hasSum
    simp only [sq,Equiv.Perm.mul_apply] at h
    exact h
  have h₂ := (translationIncrement_hasSum hf hg τ).summable.hasSum
  simp only [Matrix.sub_mul,Matrix.trace_sub]
  exact h₁.sub h₂

/-- Reindex the terms containing the backward translate of `f`.
The difference in `g` is then taken at the next two powers of `τ`. -/
theorem translationDoubling :
    2 * translationIncrement f g τ =
      translationIncrement f g (τ^2) - translationError f g τ := by
  rw [translationError,(translationError_hasSum hf hg τ).tsum_eq,translationIncrement,
    (translationIncrement_hasSum hf hg τ).tsum_eq,translationIncrement,
    (translationIncrement_hasSum hf hg (τ^2)).tsum_eq]
  ring

theorem translationDoubling_iterate (m : ℕ) :
    (1/2:ℂ)^m * translationIncrement f g (τ^(2^m:ℕ)) =
      translationIncrement f g τ +
        ∑ j ∈ range m, (1/2:ℂ)^(j+1) * translationError f g (τ^(2^j:ℕ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← add_assoc,← ih,pow_succ (2:ℕ),pow_mul]
    have h := translationDoubling hf hg (τ^(2^m:ℕ))
    rw [show translationIncrement f g ((τ^(2^m:ℕ))^2) = 2*translationIncrement f g (τ^(2^m:ℕ)) +
      translationError f g (τ^(2^m:ℕ)) from (eq_sub_iff_add_eq.mp h).symm,pow_succ]
    ring

theorem translationDoubling_remainder :
    Tendsto (fun m : ℕ => (1/2:ℂ)^m * translationIncrement f g (τ^(2^m:ℕ))) atTop (𝓝 0) := by
  let B := 2 * (Real.sqrt (∑' s, matrixHSsq (f s)) * Real.sqrt (∑' s, matrixHSsq (g s)))
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const B
  rw [zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _) ?_
  intro n
  simp only [norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (translationIncrement_bound hf hg _) (by positivity)

/-- The signed series converges absolutely. The theorem is applied one
column at a time before summing the nonnegative bounds over columns. -/
theorem translationDoubling_series :
    HasSum (fun j : ℕ => (1/2:ℂ)^(j+1) * translationError f g (τ^(2^j:ℕ)))
      (-translationIncrement f g τ) := by
  let B := 2 * (Real.sqrt (∑' s, matrixHSsq (f s)) * Real.sqrt (∑' s, matrixHSsq (g s)))
  have he (u : Equiv.Perm R) : ‖translationError f g u‖ ≤ 3*B := by
    rw [show translationError f g u = translationIncrement f g (u^2) - 2*translationIncrement f g u by
      rw [translationDoubling hf hg u]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    have h₁ : ‖translationIncrement f g u‖ ≤ B := translationIncrement_bound hf hg u
    have h₂ : ‖translationIncrement f g (u^2)‖ ≤ B := translationIncrement_bound hf hg (u^2)
    linarith
  have hs : Summable (fun j : ℕ => (1/2:ℂ)^(j+1) * translationError f g (τ^(2^j:ℕ))) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right ((1/2:ℝ)*(3*B))).of_norm_bounded ?_
    intro j
    simp only [norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat,pow_succ]
    rw [← mul_assoc ((1/2:ℝ)^j) (1/2) (3*B)]
    exact mul_le_mul_of_nonneg_left (he _) (by positivity : 0 ≤ (1/2:ℝ)^j*(1/2))
  have h := (translationDoubling_remainder hf hg τ).sub_const (translationIncrement f g τ)
  simp only [translationDoubling_iterate hf hg τ,add_sub_cancel_left,zero_sub] at h
  exact hs.hasSum_iff.mpr (tendsto_nhds_unique hs.hasSum.tendsto_sum_nat h)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def doublingWeight (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)

theorem doublingWeight_nonneg (j : ℕ) : 0 ≤ doublingWeight j := by
  unfold doublingWeight
  positivity

def doublingRadiusCost (A : ℝ) (j : ℕ) :=
  doublingWeight j * (1 + Real.log (A * (2:ℝ)^j))^2

theorem doublingRadiusCost_summable {A : ℝ} (hA : 1 ≤ A) :
    Summable (doublingRadiusCost A) := by
  let a := 1 + Real.log A
  let b := Real.log 2
  have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have he : doublingRadiusCost A = fun j : ℕ =>
      a^2/2 * ((j:ℝ)^0 * (1/2:ℝ)^j) + a*b * ((j:ℝ)^1 * (1/2:ℝ)^j) +
      b^2/2 * ((j:ℝ)^2 * (1/2:ℝ)^j) := by
    funext j
    unfold doublingRadiusCost doublingWeight a b
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,pow_succ]
    ring
  rw [he]
  exact (((h 0).mul_left _).add ((h 1).mul_left _)).add ((h 2).mul_left _)

variable {R Z : Type*} [Fintype Z] {f g : R → Matrix Z Z ℂ}

def doubleDifferenceCost (f g : R → Matrix Z Z ℂ) (τ : Equiv.Perm R) (t : ℝ)
    (j : ℕ) (s : R) :=
  t * matrixHSsq (f ((τ^(2^j:ℕ)).symm s) - f s) +
    t * matrixHSsq (g ((τ^(2^j:ℕ)) s) - g s)

/-- The sum of the two squared differences at each power bounds the
translation error. Both fields are tested at the same physical row. -/
theorem translationIncrement_cost
    (hf : Summable (fun s => matrixHSsq (f s))) (hg : Summable (fun s => matrixHSsq (g s)))
    (τ : Equiv.Perm R) {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ j, Summable (doubleDifferenceCost f g τ t j))
    (hu : Summable (fun j => doublingWeight j * ∑' s, doubleDifferenceCost f g τ t j s)) :
    t * ‖translationIncrement f g τ‖ ≤
      ∑' j, doublingWeight j * ∑' s, doubleDifferenceCost f g τ t j s := by
  let a := fun j : ℕ => (1/2:ℂ)^(j+1) * translationError f g (τ^(2^j:ℕ))
  have hb (j) : t * ‖translationError f g (τ^(2^j:ℕ))‖ ≤
      ∑' s, doubleDifferenceCost f g τ t j s := by
    let e := τ^(2^j:ℕ)
    let q := fun s => ((f (e.symm s) - f s) * (g (e s) - g s)).trace
    have hq : Summable q := (translationError_hasSum hf hg e).summable
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hq.norm) ht).trans ?_
    rw [← tsum_mul_left]
    refine (hq.norm.mul_left t).tsum_le_tsum ?_ (hs j)
    intro s
    rw [doubleDifferenceCost,← mul_add]
    exact mul_le_mul_of_nonneg_left (mixedTrace_norm _ _) ht
  have he : t * ‖translationIncrement f g τ‖ = t * ‖∑' j, a j‖ := by
    rw [show (∑' j, a j) = -translationIncrement f g τ from
      (translationDoubling_series hf hg τ).tsum_eq,norm_neg]
  have ha : Summable a := (translationDoubling_series hf hg τ).summable
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ha.norm) ht).trans ?_
  rw [← tsum_mul_left]
  refine (ha.norm.mul_left t).tsum_le_tsum ?_ hu
  intro j
  simp only [a,norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (hb j) (doublingWeight_nonneg _)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Sum first over dyadic powers at a fixed column. The global
nonnegative bound justifies summing the resulting column estimates. -/
theorem sumColumn_series {I R : Type*} {K : ℕ} {f g : ℕ → I × R → ℝ}
    {a : ℕ → ℕ → I → ℝ} {b : ℕ → ℝ}
    (hf : ∀ k < K, Summable (f k)) (hg : ∀ k < K, Summable (g k))
    (ha : ∀ j, ∀ k < K, Summable (a j k)) (hn : ∀ j, ∀ k < K, 0 ≤ a j k)
    (hu : ∀ j, (∑ k ∈ range K, ∑' u, a j k u) ≤ b j)
    (hb : Summable (fun j => doublingWeight j * b j))
    (h : ∀ k < K, ∀ u, Summable (fun j => doublingWeight j * a j k u) →
      |(∑' r, f k (u,r)) - ∑' r, g k (u,r)| ≤ ∑' j, doublingWeight j * a j k u) :
    (∑ k ∈ range K, |(∑' z, f k z) - ∑' z, g k z|) ≤ ∑' j, doublingWeight j * b j := by
  let c := fun k j => doublingWeight j * ∑' u, a j k u
  have hs (k) (hk : k < K) : Summable (c k) := by
    refine hb.of_nonneg_of_le (fun j => mul_nonneg (doublingWeight_nonneg _)
      (tsum_nonneg (hn j k hk))) ?_
    intro j
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hu j)) (doublingWeight_nonneg j)
    exact single_le_sum (fun i hi => tsum_nonneg (hn j i (mem_range.mp hi))) (mem_range.mpr hk)
  have hstep (k) (hk : k < K) : |(∑' z, f k z) - ∑' z, g k z| ≤ ∑' j, c k j := by
    let q := fun z : ℕ × I => doublingWeight z.1 * a z.1 k z.2
    have hp : 0 ≤ q := fun _ => mul_nonneg (doublingWeight_nonneg _) (hn _ k hk _)
    have ht := hasSum_rowProduct q hp
      (fun j => (ha j k hk).hasSum.mul_left (doublingWeight j)) (hs k hk).hasSum
    have hi := ht.summable.prod_symm
    refine (sumColumn_abs_sub (hf k hk) (hg k hk) hi.prod
      (fun i => h k hk i (hi.prod_factor i))).trans_eq ?_
    exact hi.tsum_prod.symm.trans (((Equiv.prodComm _ _).tsum_eq q).trans ht.tsum_eq)
  have ht := hasSum_sum (s := range K) (f := c) (a := fun k => ∑' j, c k j)
    (fun k hk => (hs k (mem_range.mp hk)).hasSum)
  refine (sum_le_sum fun k hk => hstep k (mem_range.mp hk)).trans ?_
  rw [← ht.tsum_eq]
  refine ht.summable.tsum_le_tsum ?_ hb
  intro j
  unfold c
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hu j) (doublingWeight_nonneg _)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem translationComparison {R Z : Type*} [Fintype Z] {f g : R → Matrix Z Z ℂ}
    (hf : Summable (fun s => matrixHSsq (f s))) (hg : Summable (fun s => matrixHSsq (g s)))
    (e τ : Equiv.Perm R) {a b : R → ℝ} (ha : Summable a) (hb : Summable b) {t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ s, a (e.symm s) - b (e.symm s) = t * (f s * (g (τ s) - g s)).trace.re) :
    |(∑' r, a r) - ∑' r, b r| ≤ t * ‖translationIncrement f g τ‖ := by
  have hs := (translationIncrement_hasSum hf hg τ).summable.hasSum
  have hu := (hs.map Complex.reCLM Complex.reCLM.continuous).mul_left t
  have he : HasSum (fun s => a (e.symm s) - b (e.symm s))
      (t * (translationIncrement f g τ).re) := by
    simp only [h]
    exact hu
  have h₁ := (e.symm.hasSum_iff (f := a)).mpr ha.hasSum
  have h₂ := (e.symm.hasSum_iff (f := b)).mpr hb.hasSum
  rw [(h₁.sub h₂).unique he,abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) ht

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ}

theorem comparisonTest_summable {side : ProductTileSide}
    (hf : M.GramGridEstimates side hL K F σ V C E)
    (hk : k < K) (φ : M.ComparisonRelabel L) (u : ℤ × ChildOffset L) :
    Summable (fun r => matrixHSsq (M.comparisonTest side hL hk F φ u r)) := by
  have ht : 0 < (scale L K (k+1):ℝ) := Nat.cast_pos.mpr (truncationScale_pos hL K _)
  simpa only [mul_div_cancel_left₀ _ ht.ne'] using
    (M.comparisonTest_square hf hk φ u).div_const (scale L K (k+1):ℝ)

theorem shiftComparison_column (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (e : M.GridRelabel) (hk : k < K)
    (u : ℤ × ChildOffset L)
    (hs : ∀ j, Summable (M.shiftCost hL K F G e j k u))
    (hu : Summable (fun j => doublingWeight j * ∑' s, M.shiftCost hL K F G e j k u s)) :
    |(∑' r, M.comparisonLayer hL K F G (M.comparisonPlus L e) k (u,r)) -
      ∑' r, M.comparisonLayer hL K F G (M.comparisonMinus L e) k (u,r)| ≤
      ∑' j, doublingWeight j * ∑' s, M.shiftCost hL K F G e j k u s := by
  let τ := M.rowShift K e u.2 k u.1
  let t := (scale L K (k+1):ℝ)
  let f := M.comparisonTest .P hL hk F (M.firstShiftTest L e) u
  let g := M.comparisonTest .S hL hk G (M.secondShiftTest L) u
  have ha := M.comparisonTest_summable hf hk (M.firstShiftTest L e) u
  have hb := M.comparisonTest_summable hg hk (M.secondShiftTest L) u
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hm (j) : M.shiftCost hL K F G e j k u = doubleDifferenceCost f g τ t j := by
    funext s
    simp only [shiftCost,rowPowerCost,dite_eq_left hk]
    rfl
  have h₁ := (M.mixedComparison_bound hf hg (M.comparisonPlus L e) hk).2.1.prod_factor u
  have h₂ := (M.mixedComparison_bound hf hg (M.comparisonMinus L e) hk).2.1.prod_factor u
  refine (translationComparison ha hb (e k u.1) τ h₁ h₂ ht ?_).trans ?_
  · intro s
    simp only [comparisonLayer,dite_eq_left hk,mixedTrace,comparisonPlus,comparisonMinus,
      comparisonTest,firstShiftTest,inverseComparison,secondShiftTest,Equiv.refl_apply,
      Equiv.apply_symm_apply,τ,M.rowShift_apply hk,Matrix.trace_sub,Complex.sub_re,
      mul_sub,t]
  · simp only [hm] at hs hu ⊢
    exact translationIncrement_cost ha hb τ ht hs hu

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Keep the child row map fixed while passing from the compressed
parent Grams to the new Grams. For the second linear term the child map
is inverted and the posterior is taken in the second row space. -/
theorem mixedGramChange_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ D : ℝ, 0 ≤ D → ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, |M.mixedEnergy hL K F G e (k+1) -
      M.mixedComparison hL K F G (M.comparisonPlus L e) k|) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.posteriorPairSquare
  refine ⟨L₀,hL₀,?_⟩
  intro D hD
  obtain ⟨A,hA,ha⟩ := M.rowIdentification_bounds hD
  intro L hL hl C E hC hE
  obtain ⟨T,hT,ht⟩ := h hL hl hC hE
  let B := T*(1+Real.log A)^2
  let Q := C + 2*L*C*E
  have hB : 0 ≤ B := by unfold B; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨2*(L*C*E + Q + (L:ℝ)^2*B) + 2*Q,by positivity,?_⟩
  intro K F G σ V hf hg h hh e
  let φ := M.comparisonPlus L e
  let ψ := M.inverseComparison φ
  let f := fun i : ChildOffset L => M.childRowMap K e i
  let g := fun i => M.inverseRowMap (f i)
  have hu := (ha hL hh).2
  have he : M.ComparisonExtension K φ f := fun _ hk j i => M.childRowMap_apply hk e j i
  have hi : M.ComparisonExtension K ψ g := by
    intro k hk j i
    exact congrArg Equiv.symm (he k hk j i)
  have h₁ := M.mixedLinear_sum hf hg he (fun i => ht .P .S hg hA (hu i).1)
  have h₂ := M.mixedLinear_sum hg hf hi (fun i => ht .S .P hf hA (hu i).2)
  have h₃ := (M.mixedBilinearError hf hg φ).2
  refine (sum_le_sum fun k hk => M.mixedGramChange_layer hf hg h₁ h₂ (mem_range.mp hk)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  refine (add_le_add (add_le_add h₁.bound h₂.bound) h₃).trans_eq ?_
  unfold B Q
  ring

theorem mixedGramChange {D : ℝ} (hD : 0 ≤ D) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, |M.mixedEnergy hL K F G e (k+1) -
      M.mixedComparison hL K F G (M.comparisonPlus L e) k|) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.mixedGramChange_uniform
  exact ⟨L₀,hL₀,h D hD⟩

theorem truncateLevels_mixedGramChange {A : ℝ} (hA : 0 ≤ A) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {h : M.GridShift}, M.ShiftBound L K A h →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, |M.mixedEnergy hL K P S e (k+1) -
      M.mixedComparison hL K P S (M.comparisonPlus L e) k|) ≤ H*σ^2*V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.truncateLevels_gramEstimates
  obtain ⟨L₂,_,h₂⟩ := M.mixedGramChange hA
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hb⟩ := h₂ hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro D K hD F G hF hf hG hg σ hσ h hh
  exact hb (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ) hh

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- At fixed parent Grams the sum of changes under replacement of the
parent row map by the child row map costs at most a constant times σ²V. -/
theorem mixedIdentificationChange {D : ℝ} (hD : 0 ≤ D) {L : ℕ} (hL : 2 ≤ L)
    {C E : ℝ} (hC : 0 < C) (hE : 0 < E) :
    ∃ H : ℝ, 0 < H ∧ ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, |M.mixedComparison hL K F G (M.comparisonPlus L e) k -
      M.mixedComparison hL K F G (M.comparisonMinus L e) k|) ≤ H*σ^2*V := by
  obtain ⟨B,A,hB,hA,hu⟩ := M.shiftCost_bound hD hL hC hE
  have hs := doublingRadiusCost_summable hA
  let W := ∑' j, doublingRadiusCost A j
  have hw : 0 ≤ W := tsum_nonneg fun j => mul_nonneg (doublingWeight_nonneg _) (sq_nonneg _)
  refine ⟨B*(1+W),by positivity,?_⟩
  intro K F G σ V hf hg h hh e
  let a := fun j k u => ∑' s, M.shiftCost hL K F G e j k u s
  let b := fun j : ℕ => B*(1+Real.log (A*(2:ℝ)^j))^2*σ^2*V
  have hb : HasSum (fun j => doublingWeight j * b j) (W * (B*σ^2*V)) := by
    convert hs.hasSum.mul_right (B*σ^2*V) using 1
    funext j
    unfold b doublingRadiusCost
    ring
  have ht (j) := hu hf hg hh j
  have hv := sumColumn_series (K := K) (a := a) (b := b)
    (f := M.comparisonLayer hL K F G (M.comparisonPlus L e))
    (g := M.comparisonLayer hL K F G (M.comparisonMinus L e))
    (fun _ hk => (M.mixedComparison_bound hf hg _ hk).2.1)
    (fun _ hk => (M.mixedComparison_bound hf hg _ hk).2.1)
    (fun j => (ht j).2.1)
    (fun j k _ u => tsum_nonneg (M.shiftCost_nonneg hL K F G e j k u))
    (fun j => (ht j).2.2) hb.summable
    (fun k hk u => M.shiftComparison_column hf hg e hk u (fun j => (ht j).1 k hk u))
  refine hv.trans (hb.tsum_eq.trans_le ?_)
  have hV := hf.positive
  linarith only [show 0 ≤ B*σ^2*V by positivity]

/-- The two comparison errors for the mixed pairing.
The constant is uniform in the number of levels and the row shifts. -/
theorem mixedPairingChange_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ D : ℝ, 0 ≤ D → ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, (|M.mixedEnergy hL K F G e (k+1) -
      M.mixedComparison hL K F G (M.comparisonPlus L e) k| +
      |M.mixedComparison hL K F G (M.comparisonPlus L e) k -
      M.mixedComparison hL K F G (M.comparisonMinus L e) k|)) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.mixedGramChange_uniform
  refine ⟨L₀,hL₀,?_⟩
  intro D hD L hL hl C E hC hE
  obtain ⟨A,hA,ha⟩ := h D hD hL hl hC hE
  obtain ⟨B,hB,hb⟩ := M.mixedIdentificationChange hD hL hC hE
  refine ⟨A+B,by positivity,?_⟩
  intro K F G σ V hf hg h hh e
  rw [sum_add_distrib]
  refine (add_le_add (ha hf hg hh) (hb hf hg hh)).trans_eq ?_
  ring

theorem mixedPairingChange {D : ℝ} (hD : 0 ≤ D) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, (|M.mixedEnergy hL K F G e (k+1) -
      M.mixedComparison hL K F G (M.comparisonPlus L e) k| +
      |M.mixedComparison hL K F G (M.comparisonPlus L e) k -
      M.mixedComparison hL K F G (M.comparisonMinus L e) k|)) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.mixedPairingChange_uniform
  exact ⟨L₀,hL₀,h D hD⟩

theorem truncateLevels_mixedPairingChange {A : ℝ} (hA : 0 ≤ A) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {h : M.GridShift}, M.ShiftBound L K A h →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let e := M.gridRowMap L K h
    (∑ k ∈ range K, (|M.mixedEnergy hL K P S e (k+1) -
      M.mixedComparison hL K P S (M.comparisonPlus L e) k| +
      |M.mixedComparison hL K P S (M.comparisonPlus L e) k -
      M.mixedComparison hL K P S (M.comparisonMinus L e) k|)) ≤ H*σ^2*V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.truncateLevels_gramEstimates
  obtain ⟨L₂,_,h₂⟩ := M.mixedPairingChange hA
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hb⟩ := h₂ hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro D K hD F G hF hf hG hg σ hσ h hh
  exact hb (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ) hh

end NilpotentActions.GradedModel
end
