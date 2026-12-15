module

public import Nilpotent.Matrix.AffectedWindows

/-!
# Exceptional lines
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The old sample u is fixed through the whole line. -/
def lineInnerMean (t : ℕ) (u : ℕ → E) (i : ℕ) :=
  (t:ℝ)⁻¹ * ∑ j ∈ range t, ‖inner ℂ (u i) (u j)‖

def linePairCost (t : ℕ) (h : ℕ → ℝ) (u : ℕ → E) :=
  ∑ i ∈ range t, h i * lineInnerMean t u i

theorem lineInnerMean_nonneg (t : ℕ) (u : ℕ → E) (i : ℕ) : 0 ≤ lineInnerMean t u i :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)

theorem linePair_single (t : ℕ) (f : ℕ → ℂ) (u : ℕ → E) {A : ℝ}
    (hf : ∀ j < t, ‖f j‖ ≤ A) (i : ℕ) :
    ‖inner ℂ (u i) (sampleMean t f u)‖ ≤ A*lineInnerMean t u i := by
  rw [sampleMean,inner_smul_right,norm_mul,norm_inv,Complex.norm_natCast,
    inner_sum,lineInnerMean,mul_left_comm A,mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
    (by positivity)
  rw [inner_smul_right,norm_mul]
  exact mul_le_mul_of_nonneg_right (hf j (mem_range.mp hj)) (norm_nonneg _)

theorem linePair_bound {t : ℕ} (ht : 0 < t) (f g : ℕ → ℂ) (u : ℕ → E) {A : ℝ}
    (hg : ∀ j < t, ‖g j‖ ≤ A) :
    (t:ℝ)*‖inner ℂ (sampleMean t f u) (sampleMean t g u)‖ ≤
      A*linePairCost t (fun i => ‖f i‖) u := by
  rw [sampleMean,inner_smul_left,norm_mul,RCLike.norm_conj,norm_inv,Complex.norm_natCast,
    ← mul_assoc,mul_inv_cancel₀ (by positivity : (t:ℝ) ≠ 0),one_mul,sum_inner,linePairCost,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [inner_smul_left,norm_mul,RCLike.norm_conj,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (linePair_single t g u hg i) (norm_nonneg _)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem innerChange_le (x y : E) :
    |‖x‖^2-‖y‖^2| ≤ ‖inner ℂ (x-y) x‖ + ‖inner ℂ (x-y) y‖ := by
  have he : ‖x‖^2-‖y‖^2 = (inner ℂ (x-y) x).re + (inner ℂ (x-y) y).re := by
    rw [inner_sub_left,inner_sub_left,Complex.sub_re,Complex.sub_re]
    have hc : (inner ℂ y x).re = (inner ℂ x y).re := by
      rw [← inner_conj_symm (𝕜 := ℂ) y x]
      rfl
    rw [hc]
    simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))

theorem linePair_change {t : ℕ} (ht : 0 < t) (f g : ℕ → ℂ) (u : ℕ → E) {A : ℝ}
    (hf : ∀ j < t, ‖f j‖ ≤ A) (hg : ∀ j < t, ‖g j‖ ≤ A) :
    |(t:ℝ)*‖sampleMean t f u‖^2 - (t:ℝ)*‖sampleMean t g u‖^2| ≤
      2*A*linePairCost t (fun i => ‖f i-g i‖) u := by
  have he : sampleMean t f u - sampleMean t g u = sampleMean t (fun i => f i-g i) u := by
    simp only [sampleMean,sub_smul,smul_sub,sum_sub_distrib]
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ))]
  refine (mul_le_mul_of_nonneg_left (innerChange_le _ _) (by positivity : 0 ≤ (t:ℝ))).trans ?_
  rw [he,mul_add,two_mul,add_mul]
  exact add_le_add (linePair_bound ht _ f u hf) (linePair_bound ht _ g u hg)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {J : Type*} [Fintype J]

def frozenSampleRow (a : ℤ) (U : M.IncidenceRow → J → ℂ) (r : M.IncidenceRow) (i : ℕ) :
    EuclideanSpace ℂ J :=
  WithLp.toLp 2 (U (M.referenceRow (a+i) r))

theorem leftInputAt_mean (t : ℕ) (a : ℤ) (F : M.TestEntry)
    (U : M.IncidenceRow → J → ℂ) (r : M.IncidenceRow) :
    simpleMean t (M.leftInputAt a F U r) =
      sampleMean t (fun i => star (F (a+i) r)) (M.frozenSampleRow a U r) := by
  simp only [simpleMean,sampleMean,leftInputAt,frozenSampleRow,one_smul]

theorem lineRow_change {t : ℕ} (ht : 0 < t) (a : ℤ) (F G C : M.TestEntry)
    (U : M.IncidenceRow → J → ℂ) (r : M.IncidenceRow) {A : ℝ}
    (h : ∀ x ∈ Ico a (a+t), ‖(F-C) x r‖ ≤ A ∧ ‖(G-C) x r‖ ≤ A) :
    |(t:ℝ)*‖simpleMean t (M.leftInputAt a (F-C) U r)‖^2 -
      (t:ℝ)*‖simpleMean t (M.leftInputAt a (G-C) U r)‖^2| ≤
    2*A*linePairCost t (fun i => ‖G (a+i) r-F (a+i) r‖) (M.frozenSampleRow a U r) := by
  have hi (i : ℕ) (hi : i < t) := h (a+i) (mem_Ico.mpr (by omega))
  rw [M.leftInputAt_mean,M.leftInputAt_mean,abs_sub_comm]
  refine (linePair_change ht _ _ (M.frozenSampleRow a U r) (A := A) ?_ ?_).trans_eq ?_
  · intro i h'
    rw [norm_star]
    exact (hi i h').2
  · intro i h'
    rw [norm_star]
    exact (hi i h').1
  · simp only [← star_sub,norm_star,Pi.sub_apply,sub_sub_sub_cancel_right]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def testDelta (k : ℕ) (x : ℤ) (r : M.IncidenceRow) :=
  ‖H (k+1) x r - H k x r‖

def frozenLine (k : ℕ) (b : M.OriginChartIndex) :=
  M.frozenSampleRow (γ.1+b.1.1*scale L K k) (M.listAtU hL K B.data k (c₀ k b))

def rawLineWindow (k : ℕ) (b : M.OriginChartIndex) :=
  let t := scale L K k
  let a := γ.1+b.1.1*t
  ∑ r ∈ M.gridColumnRows γ L K k b, linePairCost t
    (fun i => M.testDelta H k (a+i) r) (M.frozenLine γ hL B c₀ k b r)

def RawWindowBound (L K : ℕ) (i : M.AffectedIndex) (A : ℝ) :=
  M.chartHolds γ L K i (fun x r =>
    ‖(H i.1-C i.1) x r‖ ≤ A ∧ ‖M.middleTest H C i.1 x r‖ ≤ A)

theorem rawLineWindow_bound (k : ℕ) (b : M.OriginChartIndex) {A : ℝ}
    (hh : M.RawWindowBound γ H C L K (k,b) A) :
    M.windowWeight L K (k,b) *
      |M.leftReading γ hL B H C c c₀ true k b -
        M.frozenReading γ hL B c₀ (M.middleTest H C) k b| ≤
      2*A*M.rawLineWindow γ hL B H c₀ k b := by
  let t := scale L K k
  let a := γ.1+b.1.1*t
  let y := γ.2+b.1.2*t
  let U := M.listAtU hL K B.data k (c₀ k b)
  have ht : 0 < t := truncationScale_pos hL K k
  change (t:ℝ)^M.homogeneousDimension *
    |M.leftEnergyAt t a y b.2 (H k-C k) U - M.leftEnergyAt t a y b.2 (H (k+1)-C k) U| ≤ _
  conv_lhs =>
    lhs
    rw [← abs_of_nonneg (show 0 ≤ (t:ℝ)^M.homogeneousDimension by positivity)]
  rw [← abs_mul,mul_sub,M.leftEnergyAt_eq ht,M.leftEnergyAt_eq ht,← sum_sub_distrib,
    rawLineWindow,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  exact M.lineRow_change ht a (H k) (H (k+1)) (C k) U r (fun x hx => hh x hx r hr)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

/-- Counting in the physical coordinates (x,y,v) by the disjoint charts
on each level. The outer point and every point in the inner x average
use the same old column c₀. -/
def rawLineTotal :=
  ∑ j ∈ range K, ∑ b ∈ V (j+1), M.rawLineWindow γ hL B H c₀ (j+1) b

theorem rawChangeLine {A : ℝ}
    (hh : ∀ i ∈ M.windowIndices K V, M.RawWindowBound γ H C L K i A) :
    M.rawLeftChange γ hL B H C V c c₀ ≤ 2*A*M.rawLineTotal γ hL B H V c₀ := by
  rw [rawLeftChange,windowVariation,rawLineTotal,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [windowEnergy,mul_sum]
  refine sum_le_sum fun b hb => ?_
  exact M.rawLineWindow_bound γ hL B H C c c₀ (j+1) b (hh (j+1,b)
    ((M.mem_windowIndices K V _).mpr ⟨Nat.succ_pos _,mem_range.mp hj,hb⟩))

theorem rawChangeLine_empty (hg : ∀ k, C k = 0)
    (hh : ∀ k x r, ‖H k x r‖ ≤ 1) :
    M.rawLeftChange γ hL B H C V c c₀ ≤ 2*M.rawLineTotal γ hL B H V c₀ := by
  refine (M.rawChangeLine γ hL B H C V c c₀ (A := 1) ?_).trans_eq (by rw [mul_one])
  intro i _ x _ r _
  simp only [middleTest,hg,sub_zero]
  exact ⟨hh _ _ _,hh _ _ _⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Set MeasureTheory
open scoped Classical NNReal ENNReal
namespace NilpotentActions

def gridCellAverage {Ω : Type*} (f : Ω → ℝ≥0) (I : Finset Ω) : ℝ≥0 :=
  (∑ x ∈ I, f x)/I.card

def intervalGridMax {Ω : Type*} (cells : Finset (Finset Ω)) (f : Ω → ℝ≥0) (x : Ω) : ℝ≥0 :=
  (cells.filter (fun I => x ∈ I)).sup (gridCellAverage f)

theorem gridCellAverage_le_intervalGridMax {Ω : Type*} {cells : Finset (Finset Ω)}
    (f : Ω → ℝ≥0) {I : Finset Ω} (hI : I ∈ cells) {x : Ω} (hx : x ∈ I) :
    gridCellAverage f I ≤ intervalGridMax cells f x :=
  Finset.le_sup (f := gridCellAverage f) (mem_filter.mpr ⟨hI,hx⟩)

def maximalGridCells {Ω : Type*} (cells : Finset (Finset Ω)) : Finset (Finset Ω) :=
  cells.filter fun I => ∀ J ∈ cells, I ⊆ J → I = J

private theorem subset_maximalGridCells {Ω : Type*} (cells : Finset (Finset Ω))
    {I : Finset Ω} (hI : I ∈ cells) : ∃ J ∈ maximalGridCells cells, I ⊆ J := by
  let S := cells.filter (fun J => I ⊆ J)
  have hS : S.Nonempty := ⟨I,mem_filter.mpr ⟨hI,fun _ h => h⟩⟩
  obtain ⟨J,hJ,hMax⟩ := Finset.exists_max_image S Finset.card hS
  have hJ₁ := (mem_filter.mp hJ).1
  have hIJ := (mem_filter.mp hJ).2
  refine ⟨J,mem_filter.mpr ⟨hJ₁,?_⟩,hIJ⟩
  intro K hK hJK
  by_contra hNe
  exact (not_lt_of_ge (hMax K (mem_filter.mpr ⟨hK,hIJ.trans hJK⟩)))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJK,hNe⟩))

private theorem mem_of_mem_maximalGridCells {Ω : Type*} {cells : Finset (Finset Ω)}
    {I : Finset Ω} (hI : I ∈ maximalGridCells cells) : I ∈ cells := (mem_filter.mp hI).1

theorem maximalGridCells_pairwiseDisjoint {Ω : Type*} (cells : Finset (Finset Ω))
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I) :
    (↑(maximalGridCells cells) : Set (Finset Ω)).PairwiseDisjoint id := by
  intro I hI J hJ hNe
  obtain ⟨hi,hmaxI⟩ := mem_filter.mp hI
  obtain ⟨hj,hmaxJ⟩ := mem_filter.mp hJ
  rcases hLaminar I hi J hj with h | h | h
  · exact h
  · exact False.elim (hNe (hmaxI J hj h))
  · exact False.elim (hNe (hmaxJ I hi h).symm)

theorem intervalGridMax_superlevel {Ω : Type*} (cells : Finset (Finset Ω)) (f : Ω → ℝ≥0) (threshold : ℝ≥0) :
    let Q := cells.filter (fun I => threshold < gridCellAverage f I)
    ∀ x, threshold < intervalGridMax cells f x ↔ x ∈ (maximalGridCells Q).biUnion id := by
  intro Q x
  rw [intervalGridMax,Finset.lt_sup_iff]
  constructor
  · rintro ⟨I,hI,hAvg⟩
    have hIQ : I ∈ Q := mem_filter.mpr ⟨(mem_filter.mp hI).1,hAvg⟩
    obtain ⟨J,hJ,hIJ⟩ := subset_maximalGridCells Q hIQ
    exact mem_biUnion.mpr ⟨J,hJ,hIJ (mem_filter.mp hI).2⟩
  · intro hx
    obtain ⟨J,hJ,hxJ⟩ := mem_biUnion.mp hx
    obtain ⟨hJQ,_⟩ := mem_filter.mp hJ
    exact ⟨J,mem_filter.mpr ⟨(mem_filter.mp hJQ).1,hxJ⟩,(mem_filter.mp hJQ).2⟩

/-- The superlevel set is a disjoint union of maximal qualifying intervals.
The right side uses only the values inside that superlevel set. -/
theorem intervalGridMax_weak_window {Ω : Type*} (W : Finset Ω) (cells : Finset (Finset Ω))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I)
    (f : Ω → ℝ≥0) (threshold : ℝ≥0) :
    let E := W.filter (fun x => threshold < intervalGridMax cells f x)
    threshold*(E.card : ℝ≥0) ≤ ∑ x ∈ E, f x := by
  intro E
  let Q := cells.filter (fun I => threshold < gridCellAverage f I)
  let D := maximalGridCells Q
  have hDis : (↑D : Set (Finset Ω)).PairwiseDisjoint id :=
    maximalGridCells_pairwiseDisjoint Q fun I hI J hJ =>
      hLaminar I (mem_filter.mp hI).1 J (mem_filter.mp hJ).1
  have hE : E = D.biUnion id := by
    ext x
    rw [mem_filter, and_iff_right_of_imp]
    · exact intervalGridMax_superlevel cells f threshold x
    · intro hx
      obtain ⟨J,hJ,hxJ⟩ := mem_biUnion.mp ((intervalGridMax_superlevel cells f threshold x).mp hx)
      exact hW J (mem_filter.mp (mem_of_mem_maximalGridCells hJ)).1 hxJ
  have hLocal (I : Finset Ω) (hI : I ∈ D) : threshold*(I.card : ℝ≥0) ≤ ∑ x ∈ I, f x := by
    have h := (mem_filter.mp (mem_of_mem_maximalGridCells hI)).2
    by_cases hI₀ : I.card = 0
    · simp [Finset.card_eq_zero.mp hI₀]
    · have hn : (0 : ℝ≥0) < I.card := by exact_mod_cast Nat.pos_of_ne_zero hI₀
      exact ((lt_div_iff₀ hn).mp h).le
  rw [hE,Finset.card_biUnion hDis,Nat.cast_sum,mul_sum,sum_biUnion hDis]
  exact sum_le_sum hLocal

theorem intervalGridMax_weak {Ω : Type*} [Fintype Ω] (cells : Finset (Finset Ω))
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I)
    (f : Ω → ℝ≥0) (threshold : ℝ≥0) :
    let E := univ.filter (fun x => threshold < intervalGridMax cells f x)
    threshold*(E.card : ℝ≥0) ≤ ∑ x ∈ E, f x :=
  intervalGridMax_weak_window univ cells (fun _ _ => Finset.subset_univ _) hLaminar f threshold

/-- Integrate the localized weak estimate in the threshold with respect to
counting measure and the measure of density `f` on a finite window. -/
theorem intervalGridMax_square_window {Ω : Type*} (W : Finset Ω) (cells : Finset (Finset Ω))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I)
    (f : Ω → ℝ≥0) :
    (∑ x ∈ W, (intervalGridMax cells f x : ℝ)^2) ≤
      2*∑ x ∈ W, (f x : ℝ)*intervalGridMax cells f x := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ : Measure Ω := Measure.count.restrict (W : Set Ω)
  let ν := μ.withDensity fun x => (f x : ℝ≥0∞)
  let H (x : Ω) : ℝ := intervalGridMax cells f x
  have hH₀ (x) : 0 ≤ H x := (intervalGridMax cells f x).property
  have hHm : Measurable H := measurable_from_top
  have hTail (t : ℝ) (ht : 0 < t) : μ {x | t < H x} * ENNReal.ofReal t ≤ ν {x | t < H x} := by
    let τ := t.toNNReal
    have hτ : (τ : ℝ) = t := Real.coe_toNNReal _ ht.le
    let E := W.filter (fun x => τ < intervalGridMax cells f x)
    have hSet : {x | t < H x} ∩ (W : Set Ω) = (E : Set Ω) := by
      ext x
      simp only [E,H,Set.mem_inter_iff,Set.mem_ofPred_eq,Finset.mem_coe,mem_filter]
      rw [← hτ,NNReal.coe_lt_coe,and_comm]
    have hWeak := intervalGridMax_weak_window W cells hW hLaminar f τ
    have hMeasure : MeasurableSet {x | t < H x} := measurableSet_lt measurable_const hHm
    dsimp only [ν,μ]
    rw [Measure.restrict_apply hMeasure, withDensity_apply _ hMeasure,
      Measure.restrict_restrict hMeasure, hSet, Measure.count_apply_finset,lintegral_finset,
      ← hτ,ENNReal.ofReal_coe_nnreal,mul_comm]
    simp only [Measure.count_singleton,mul_one]
    exact_mod_cast hWeak
  have hLeft := lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t : ℝ => t) μ
    (Filter.Eventually.of_forall hH₀) hHm.aemeasurable
    (fun _ _ => continuous_id.intervalIntegrable _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h)
  have hRight := lintegral_eq_lintegral_meas_lt ν (Filter.Eventually.of_forall hH₀) hHm.aemeasurable
  have hDom : (∫⁻ t in Ioi (0 : ℝ), μ {x | t < H x} * ENNReal.ofReal t) ≤
      ∫⁻ t in Ioi (0 : ℝ), ν {x | t < H x} := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hTail t ht
  rw [← hLeft,← hRight] at hDom
  simp only [integral_id,show (0:ℝ)^2 = 0 by norm_num,sub_zero] at hDom
  dsimp only [ν,μ] at hDom
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_from_top measurable_from_top,
    lintegral_finset,lintegral_finset] at hDom
  simp only [Pi.mul_apply, Measure.count_singleton, mul_one] at hDom
  have hF (x : Ω) : (f x : ℝ≥0∞)*ENNReal.ofReal (H x) = ENNReal.ofReal ((f x : ℝ)*H x) := by
    simp only [ENNReal.ofReal_mul' (hH₀ x),ENNReal.ofReal_coe_nnreal]
  have hprod : ∀ x ∈ W, 0 ≤ (f x : ℝ)*H x :=
    fun x _ => mul_nonneg (f x).property (hH₀ x)
  have hhalf : ∀ x ∈ W, 0 ≤ H x ^ 2 / 2 :=
    fun x _ => div_nonneg (sq_nonneg (H x)) (by norm_num)
  simp_rw [hF] at hDom
  rw [← ENNReal.ofReal_sum_of_nonneg hprod,← ENNReal.ofReal_sum_of_nonneg hhalf] at hDom
  have hI := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg hprod)).mp hDom
  rw [← sum_div,div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hI
  dsimp only [H] at hI ⊢
  linarith

theorem intervalGridMax_square {Ω : Type*} [Fintype Ω] (cells : Finset (Finset Ω))
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I)
    (f : Ω → ℝ≥0) :
    (∑ x, (intervalGridMax cells f x : ℝ)^2) ≤ 2*∑ x, (f x : ℝ)*intervalGridMax cells f x :=
  intervalGridMax_square_window univ cells (fun _ _ => Finset.subset_univ _) hLaminar f

theorem intervalGridMax_l2_window {Ω : Type*} (W : Finset Ω) (cells : Finset (Finset Ω))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I) (f : Ω → ℝ≥0) :
    Real.sqrt (∑ x ∈ W, (intervalGridMax cells f x : ℝ)^2) ≤
      2*Real.sqrt (∑ x ∈ W, (f x : ℝ)^2) := by
  let g (x : Ω) : ℝ := intervalGridMax cells f x
  let A : ℝ := ∑ x ∈ W, (f x : ℝ)^2
  let B : ℝ := ∑ x ∈ W, (g x)^2
  change Real.sqrt B ≤ 2*Real.sqrt A
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hb : B = 0
  · rw [hb,Real.sqrt_zero]
    positivity
  have hB' : 0 < Real.sqrt B := Real.sqrt_pos_of_pos (lt_of_le_of_ne hB (Ne.symm hb))
  have hCS : (∑ x ∈ W, (f x : ℝ)*g x) ≤ Real.sqrt A*Real.sqrt B := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    exact sum_mul_sq_le_sq_mul_sq W (fun x => (f x : ℝ)) g
  have hSq : (Real.sqrt B)^2 ≤ 2*Real.sqrt A*Real.sqrt B := by
    rw [Real.sq_sqrt hB,mul_assoc]
    exact (intervalGridMax_square_window W cells hW hLaminar f).trans
      (mul_le_mul_of_nonneg_left hCS (by norm_num))
  rw [pow_two] at hSq
  exact le_of_mul_le_mul_right hSq hB'

theorem intervalGridMax_l2 {Ω : Type*} [Fintype Ω] (cells : Finset (Finset Ω))
    (hLaminar : ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I) (f : Ω → ℝ≥0) :
    Real.sqrt (∑ x, (intervalGridMax cells f x : ℝ)^2) ≤ 2*Real.sqrt (∑ x, (f x : ℝ)^2) :=
  intervalGridMax_l2_window univ cells (fun _ _ => Finset.subset_univ _) hLaminar f

/-- A full grid interval, with the same origin at every scale. -/
def intGridInterval (γ : ℤ) (s : ℕ) (i : ℤ) : Finset ℤ :=
  Finset.Ico (γ + i * s) (γ + (i + 1) * s)

@[simp] theorem intGridInterval_card (γ : ℤ) (s : ℕ) (i : ℤ) :
    (intGridInterval γ s i).card = s := by
  rw [intGridInterval, Int.card_Ico, show γ + (i + 1) * (s : ℤ) - (γ + i * s) = s by ring]
  simp

theorem intGridInterval_subset_of_meet {γ x i j : ℤ} {s t : ℕ} (hdiv : s ∣ t)
    (hxi : x ∈ intGridInterval γ s i) (hxj : x ∈ intGridInterval γ t j) :
    intGridInterval γ s i ⊆ intGridInterval γ t j := by
  obtain ⟨m,rfl⟩ := hdiv
  intro y hy
  simp only [intGridInterval, Finset.mem_Ico, Nat.cast_mul] at hxi hxj hy ⊢
  have hs : 0 ≤ (s : ℤ) := by positivity
  have hlo : j * m ≤ i := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show i + 1 ≤ j * m by omega) hs
    linarith only [hxi.2,hxj.1,h']
  have hhi : i + 1 ≤ (j + 1) * m := by
    by_contra! h
    have h' := mul_le_mul_of_nonneg_right (show (j + 1) * m ≤ i by omega) hs
    linarith only [hxi.1,hxj.2,h']
  constructor
  · linarith only [hy.1,mul_le_mul_of_nonneg_right hlo hs]
  · linarith only [hy.2,mul_le_mul_of_nonneg_right hhi hs]

theorem intGridInterval_laminar (γ : ℤ) (L K : ℕ) (cells : Finset (Finset ℤ))
    (hGrid : ∀ I ∈ cells, ∃ k i, I = intGridInterval γ (scale L K k) i) :
    ∀ I ∈ cells, ∀ J ∈ cells, Disjoint I J ∨ I ⊆ J ∨ J ⊆ I := by
  intro I hI J hJ
  obtain ⟨k,i,rfl⟩ := hGrid I hI
  obtain ⟨l,j,rfl⟩ := hGrid J hJ
  refine or_iff_not_imp_left.mpr ?_
  intro h
  obtain ⟨x,hxi,hxj⟩ := Finset.not_disjoint_iff.mp h
  rcases le_total (K+1-k) (K+1-l) with h | h
  · exact Or.inl (intGridInterval_subset_of_meet (pow_dvd_pow L h) hxi hxj)
  · exact Or.inr (intGridInterval_subset_of_meet (pow_dvd_pow L h) hxj hxi)

/-- The finite collection of test intervals in the line estimate, at fixed
`y,v`. All sums are over a window containing the full selected intervals. -/
theorem intervalGridMax_grid (γ : ℤ) (L K : ℕ) (W : Finset ℤ) (cells : Finset (Finset ℤ))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hGrid : ∀ I ∈ cells, ∃ k i, I = intGridInterval γ (scale L K k) i)
    (f : ℤ → ℝ≥0) :
    (∀ threshold : ℝ≥0,
      let E := W.filter (fun x => threshold < intervalGridMax cells f x)
      threshold*(E.card : ℝ≥0) ≤ ∑ x ∈ E, f x) ∧
    Real.sqrt (∑ x ∈ W, (intervalGridMax cells f x : ℝ)^2) ≤
      2*Real.sqrt (∑ x ∈ W, (f x : ℝ)^2) := by
  have hLaminar := intGridInterval_laminar γ L K cells hGrid
  exact ⟨intervalGridMax_weak_window W cells hW hLaminar f,
    intervalGridMax_l2_window W cells hW hLaminar f⟩

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

def rawIntervals (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex) :=
  (M.windowIndices K V).image (fun i => intGridInterval γ.1 (scale L K i.1) i.2.1.1)

def rawRows (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex) :=
  (M.windowIndices K V).biUnion (fun i => M.gridColumnRows γ L K i.1 i.2)

def linePoints (L K k : ℕ) (b : M.OriginChartIndex) :=
  M.gridColumnRows γ L K k b ×ˢ intGridInterval γ.1 (scale L K k) b.1.1

theorem linePoints_mem {k : ℕ} {b : M.OriginChartIndex} {p : M.IncidenceRow × ℤ}
    (hp : p ∈ M.linePoints γ L K k b) :
    M.sampleMap (p.2,p.1) ∈ M.sampleGrid (scale L K k) γ b := by
  obtain ⟨hr,hx⟩ := mem_product.mp hp
  rw [M.mem_sampleGrid]
  refine ⟨?_,hr⟩
  rw [tileInterval,mem_Ico]
  rw [intGridInterval,mem_Ico] at hx
  omega

theorem rawIntervals_grid (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex) :
    ∀ I ∈ M.rawIntervals γ L K V, ∃ k i, I = intGridInterval γ.1 (scale L K k) i := by
  intro I hI
  obtain ⟨i,_,rfl⟩ := mem_image.mp hI
  exact ⟨_,_,rfl⟩

theorem linePoints_sum (hL : 2 ≤ L) (K : ℕ) (V : ℕ → Finset M.OriginChartIndex)
    {j : ℕ} (hj : j < K) (f : M.IncidenceRow → ℤ → ℝ) (hf : ∀ r x, 0 ≤ f r x) :
    (∑ b ∈ V (j+1), ∑ p ∈ M.linePoints γ L K (j+1) b, f p.1 p.2) ≤
      ∑ r ∈ M.rawRows γ L K V, ∑ x ∈ (M.rawIntervals γ L K V).biUnion id, f r x := by
  have hd : Set.PairwiseDisjoint (↑(V (j+1)) : Set M.OriginChartIndex)
      (M.linePoints γ L K (j+1)) := by
    intro b _ b' _ hne
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact disjoint_left.mp (M.sampleGrid_disjoint γ (truncationScale_pos hL K _) hne)
      (M.linePoints_mem γ hp) (M.linePoints_mem γ hp')
  rw [← sum_biUnion hd,← sum_product' _ _ f]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hf p.1 p.2)
  intro p hp
  obtain ⟨b,hb,hp⟩ := mem_biUnion.mp hp
  have hi := (M.mem_windowIndices K V (j+1,b)).mpr ⟨Nat.succ_pos _,hj,hb⟩
  obtain ⟨hr,hx⟩ := mem_product.mp hp
  exact mem_product.mpr ⟨mem_biUnion.mpr ⟨_,hi,hr⟩,mem_biUnion.mpr
    ⟨_,mem_image.mpr ⟨_,hi,rfl⟩,hx⟩⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The variation is charged once at each physical point and level. -/
theorem rawOuter_sum (γ : ℤ × ℤ) {L K : ℕ} (hL : 2 ≤ L)
    (H : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
    (f : M.IncidenceRow → ℤ → ℝ) (hf : ∀ r x, 0 ≤ f r x)
    {A : ℝ} (hA : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ A) :
    (∑ j ∈ range K, ∑ b ∈ V (j+1), ∑ p ∈ M.linePoints γ L K (j+1) b,
        M.testDelta H (j+1) p.2 p.1*f p.1 p.2) ≤
      A*∑ r ∈ M.rawRows γ L K V, ∑ x ∈ (M.rawIntervals γ L K V).biUnion id, f r x := by
  refine (sum_le_sum (s := range K) (fun j hj => M.linePoints_sum γ hL K V (mem_range.mp hj)
    (fun r x => M.testDelta H (j+1) x r * f r x)
      (fun r x => mul_nonneg (norm_nonneg _) (hf r x)))).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hA x r) (hf r x)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The physical (y,v,x) and the coordinates ((x,u),y) used for the
displaced row maximum differ by a vertical translation. -/
def lineCoordinates : (M.IncidenceRow × ℤ) ≃ M.MatrixEntry where
  toFun p := (M.referenceRow p.2 p.1,p.1.1)
  invFun p := ((p.2,M.verticalShift (p.1.1,p.2) p.1.2),p.1.1)
  left_inv p := by simp [referenceRow]
  right_inv p := by simp [referenceRow]

variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def lineEnvelope (C : ℝ) (r : M.IncidenceRow) (x : ℤ) : ℝ≥0 :=
  (Real.sqrt (M.displacedRowMax .P hL K B.data C (M.lineCoordinates (r,x)))).toNNReal

theorem lineEnvelope_sq (C : ℝ) (r : M.IncidenceRow) (x : ℤ) :
    (M.lineEnvelope hL B C r x:ℝ)^2 =
      M.displacedRowMax .P hL K B.data C (M.lineCoordinates (r,x)) := by
  rw [lineEnvelope,Real.coe_toNNReal _ (Real.sqrt_nonneg _),Real.sq_sqrt]
  exact le_csSup ⟨_,M.sampleValues_bound .P hL K _ B.data B.run C _⟩ (Set.mem_insert _ _)

theorem lineEnvelope_sum (hσ : 0 < σ) (C : ℝ) (R : Finset M.IncidenceRow) (W : Finset ℤ) :
    (∑ r ∈ R, ∑ x ∈ W, (M.lineEnvelope hL B C r x:ℝ)^2) ≤
      (1+2*(⌈C⌉₊:ℝ))*((5/2)*M.variationConstant L*M.bandVolume N/σ) := by
  obtain ⟨hs,hh⟩ := M.displacedRowMax_bound .P hL K B hσ C
  refine le_trans ?_ hh
  refine le_trans ?_ (hs.sum_le_tsum ((R ×ˢ W).image M.lineCoordinates) ?_)
  · rw [sum_image M.lineCoordinates.injective.injOn,sum_product]
    simp only [M.lineEnvelope_sq]
    exact le_rfl
  · intro p _
    exact le_csSup ⟨_,M.sampleValues_bound .P hL K _ B.data B.run C _⟩ (Set.mem_insert _ _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def LineOffset (L K : ℕ) (C : ℝ) (i : M.AffectedIndex) :=
  M.chartHolds γ L K i (fun x r =>
    |(c₀ i.1 i.2:ℝ)+x+r.1| ≤ C*scale L K (i.1-1))

theorem lineOffset_of_window (hL : 2 ≤ L) {P : ℕ} {i : M.AffectedIndex}
    (hw : M.WindowOffsets γ L K P c c₀ i) :
    M.LineOffset γ c₀ L K (2*P+2) i := by
  let t := scale L K i.1
  let a := γ.1+i.2.1.1*t
  let y := γ.2+i.2.1.2*t
  intro x hx r hr
  have hy := mem_Ico.mp ((M.mem_sampleWindow t a y i.2.2 r).mp hr).1
  have hz : |a+y+c i.1 i.2| ≤ (P:ℤ)*t := hw.1
  have hc : |c₀ i.1 i.2-c i.1 i.2| ≤ (P:ℤ)*t := hw.2
  have hx' : x ∈ Ico a (a+t) := hx
  rw [mem_Ico] at hx'
  have ht : |c₀ i.1 i.2+x+r.1| ≤ (2*(P:ℤ)+2)*t := by
    rw [abs_le] at hz hc ⊢
    rw [add_mul,mul_assoc]
    omega
  have hs : t ≤ scale L K (i.1-1) := Nat.pow_le_pow_right (by omega : 0 < L) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ scale L K (i.1-1)
    by exact_mod_cast hs) (show (0:ℝ) ≤ 2*P+2 by positivity))
  exact_mod_cast ht

theorem frozenLine_le {i : M.AffectedIndex} (hi : 0 < i.1) (hk : i.1 ≤ K)
    {D : ℝ} (h : M.LineOffset γ c₀ L K D i)
    (r : M.IncidenceRow) (hr : r ∈ M.gridColumnRows γ L K i.1 i.2)
    (n : ℕ) (hn : n < scale L K i.1) :
    ‖M.frozenLine γ hL B c₀ i.1 i.2 r n‖ ≤
      (M.lineEnvelope hL B D r (γ.1+i.2.1.1*scale L K i.1+n):ℝ) := by
  let a := γ.1+i.2.1.1*scale L K i.1
  have hx := h (a+n) (mem_Ico.mpr (by unfold a; omega)) r hr
  have hm := M.rowEnergy_le_displaced .P hL K _ B.data B.run (C := D)
    (M.lineCoordinates (r,a+n)) (show i.1-1 ≤ K by omega) (z := c₀ i.1 i.2) hx
  rw [Nat.sub_add_cancel hi] at hm
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),M.lineEnvelope_sq,EuclideanSpace.norm_sq_eq]
  exact hm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical NNReal
namespace NilpotentActions

theorem intervalGridMax_pair (γ : ℤ) (L K : ℕ) (W : Finset ℤ) (cells : Finset (Finset ℤ))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hGrid : ∀ I ∈ cells, ∃ k i, I = intGridInterval γ (scale L K k) i)
    (f : ℤ → ℝ≥0) :
    (∑ x ∈ W, (f x:ℝ)*(intervalGridMax cells f x:ℝ)) ≤
      2*∑ x ∈ W, (f x:ℝ)^2 := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt W (fun x => (f x:ℝ))
    (fun x => (intervalGridMax cells f x:ℝ))).trans ?_
  refine (mul_le_mul_of_nonneg_left (intervalGridMax_grid γ L K W cells hW hGrid f).2
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← sq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem linePairCost_grid {t : ℕ} (a : ℤ) (u : ℕ → E) (h : ℤ → ℝ) (hh : ∀ x, 0 ≤ h x)
    (f : ℤ → ℝ≥0) (hu : ∀ i < t, ‖u i‖ ≤ (f (a+i):ℝ))
    {cells : Finset (Finset ℤ)} (hc : Ico a (a+t) ∈ cells) :
    linePairCost t (fun i => h (a+i)) u ≤
      ∑ x ∈ Ico a (a+t), h x*((f x:ℝ)*(intervalGridMax cells f x:ℝ)) := by
  rw [sum_sample_interval,linePairCost]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hh _)
  have hi' := mem_range.mp hi
  have hx : a+i ∈ Ico a (a+t) := mem_Ico.mpr (by omega)
  have hm : (gridCellAverage f (Ico a (a+t)):ℝ) ≤ (intervalGridMax cells f (a+i):ℝ) :=
    gridCellAverage_le_intervalGridMax f hc hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (show 0 ≤ (f (a+i):ℝ) by positivity))
  rw [gridCellAverage,NNReal.coe_div,NNReal.coe_sum,NNReal.coe_natCast,Int.card_Ico,
    add_sub_cancel_left,Int.toNat_natCast,div_eq_inv_mul,sum_sample_interval,
    lineInnerMean,mul_left_comm (f (a+i):ℝ),mul_sum _ _ (f (a+i):ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hu i hi') (hu j (mem_range.mp hj)) (norm_nonneg _) (by positivity))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def lineMajorant (D : ℝ) (r : M.IncidenceRow) (x : ℤ) : ℝ :=
  let f := M.lineEnvelope hL B D r
  (f x:ℝ) * (intervalGridMax (M.rawIntervals γ L K V) f x:ℝ)

theorem rawLineWindow_grid {D : ℝ} {k : ℕ} {b : M.OriginChartIndex}
    (hi : (k,b) ∈ M.windowIndices K V) (h : M.LineOffset γ c₀ L K D (k,b)) :
    M.rawLineWindow γ hL B H c₀ k b ≤
      ∑ p ∈ M.linePoints γ L K k b, M.testDelta H k p.2 p.1 * M.lineMajorant γ hL B V D p.1 p.2 := by
  let t := scale L K k
  let a := γ.1+b.1.1*t
  have he : intGridInterval γ.1 t b.1.1 = Ico a (a+t) := by
    unfold intGridInterval a
    rw [add_mul,one_mul,add_assoc]
  have hm : Ico a (a+t) ∈ M.rawIntervals γ L K V := mem_image.mpr ⟨_,hi,he⟩
  obtain ⟨hp,hk,_⟩ := (M.mem_windowIndices K V _).mp hi
  rw [rawLineWindow,linePoints,sum_product,he]
  refine sum_le_sum fun r hr => ?_
  exact linePairCost_grid a (M.frozenLine γ hL B c₀ k b r) (fun x => M.testDelta H k x r)
    (fun x => norm_nonneg _) (M.lineEnvelope hL B D r)
    (M.frozenLine_le γ hL B c₀ hp hk h r hr) hm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

/-- The unmasked line bound. J controls the variation at each fixed
point and D controls displacement in units of the preceding length.
The constant is independent of the band and number of levels. -/
theorem lineRawCoarse {D J : ℝ} (hσ : 0 < σ) (hJ : 0 ≤ J)
    (h : ∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) :
    M.rawLineTotal γ hL B H V c₀ ≤
      10*(1+2*(⌈D⌉₊:ℝ))*M.variationConstant L*J*M.bandVolume N/σ := by
  let W := (M.rawIntervals γ L K V).biUnion id
  let R := M.rawRows γ L K V
  have hw : ∀ I ∈ M.rawIntervals γ L K V, I ⊆ W :=
    fun I hi x hx => mem_biUnion.mpr ⟨I,hi,hx⟩
  have hf (r x) : 0 ≤ M.lineMajorant γ hL B V D r x := by
    unfold lineMajorant
    dsimp only
    positivity
  have hu := M.rawOuter_sum γ hL H V _ hf hv
  refine le_trans ?_ (hu.trans ?_)
  · refine sum_le_sum fun j hj => sum_le_sum fun b hb => ?_
    have hi := (M.mem_windowIndices K V (j+1,b)).mpr ⟨Nat.succ_pos _,mem_range.mp hj,hb⟩
    exact M.rawLineWindow_grid γ hL B H V c₀ hi (h _ hi)
  · have hs : (∑ r ∈ R, ∑ x ∈ W, M.lineMajorant γ hL B V D r x) ≤
        2*∑ r ∈ R, ∑ x ∈ W, (M.lineEnvelope hL B D r x:ℝ)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => intervalGridMax_pair γ.1 L K W _ hw
        (M.rawIntervals_grid γ L K V) (M.lineEnvelope hL B D r)
    have hmax := hs.trans (mul_le_mul_of_nonneg_left (M.lineEnvelope_sum hL B hσ D R W)
      (by norm_num))
    exact (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2*J)).trans_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- A finite observation set admits a finite choice of witnessing levels,
even though the mask is defined by a union over all positive bands. -/
theorem mask_count {X : Type*} (Q : Finset X) (bad : ℕ → X → Prop)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n (U : Finset X), (∀ x ∈ U, bad n x) → (U.card:ℝ) ≤ A*r^n) :
    ((Q.filter fun x => ∃ n, bad n x).card:ℝ) ≤ A*(1-r)⁻¹ := by
  let E := Q.filter fun x => ∃ n, bad n x
  choose! f hf using (show ∀ x ∈ E, ∃ n, bad n x from fun x hx => (mem_filter.mp hx).2)
  let S := E.image f
  have hs : ∀ x ∈ E, f x ∈ S := fun _ hx => mem_image_of_mem _ hx
  have hg := summable_geometric_of_lt_one hr hr'
  calc
    _ = ∑ _x ∈ E, (1:ℝ) := by simp [E]
    _ = ∑ n ∈ S, ∑ _x ∈ E.filter (fun x => f x = n), (1:ℝ) :=
      (sum_fiberwise_of_maps_to hs _).symm
    _ ≤ ∑ n ∈ S, A*r^n := by
      refine sum_le_sum fun n _ => ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      refine h n _ fun x hx => ?_
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      rw [← he]
      exact hf x hx
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hA
      exact (hg.sum_le_tsum S (fun _ _ => by positivity)).trans_eq (tsum_geometric_of_lt_one hr hr')

def maskBand (n : ℕ) := ((2:ℝ)^(n+1))⁻¹
def maskRatio (β : ℝ) := ((2:ℝ)^(β/4))⁻¹
def firstCut (J β σ : ℝ) := J*σ^(-1-β/4)
def secondCut (J β σ : ℝ) := J^2*σ^(-1-β)

theorem maskBand_pos (n : ℕ) : 0 < maskBand n := by unfold maskBand; positivity

theorem maskRatio_pos (β : ℝ) : 0 < maskRatio β := by unfold maskRatio; positivity

theorem maskRatio_lt_one {β : ℝ} (hβ : 0 < β) : maskRatio β < 1 :=
  inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))

theorem maskBand_rpow (n : ℕ) (β : ℝ) :
    (maskBand n)^(β/4) = (maskRatio β)^(n+1) := by
  unfold maskBand maskRatio
  rw [Real.inv_rpow (by positivity),inv_pow,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm ((n+1:ℕ):ℝ)]

theorem maskBand_cost {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (A/maskBand n)/firstCut J β (maskBand n) ≤ A/J*(maskRatio β)^n := by
  have hs := maskBand_pos n
  rw [firstCut,Real.rpow_sub hs,Real.rpow_neg_one]
  refine le_trans (le_of_eq ?_) (show A/J*(maskBand n)^(β/4) ≤ _ from ?_)
  · have hp := Real.rpow_pos_of_pos hs (β/4)
    field_simp
  · rw [maskBand_rpow,pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg (maskRatio_pos _).le _)
      (maskRatio_lt_one hβ).le) (by positivity)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F G : M.EntryKernel}
variable (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
variable (S : ∀ n, M.BandFactorization .S hL K N G (maskBand n))

def maskCost (L : ℕ) (C : ℝ) :=
  (1+2*(⌈C⌉₊:ℝ))*((5/2)*M.variationConstant L)

theorem maskCost_nonneg (L : ℕ) (C : ℝ) : 0 ≤ M.maskCost L C := by
  have hv := M.variationConstant_nonneg L
  unfold maskCost
  positivity

/-- The physical point p = ((y,v),x) is already in S coordinates.
To use the P row bound, pull it back to ((x,u),y). -/
def maskEnergy (C : ℝ) (n : ℕ) (p : M.MatrixEntry) :=
  max (M.displacedRowMax .P hL K (P n).data C (M.lineCoordinates p))
    (M.displacedRowMax .S hL K (S n).data C p)

theorem mask_oneSide (side : ProductTileSide) {H : M.EntryKernel} {σ : ℝ}
    (B : M.BandFactorization side hL K N H σ) (hσ : 0 < σ) (C : ℝ)
    (U : Finset M.MatrixEntry) :
    (∀ p, 0 ≤ M.displacedRowMax side hL K B.data C p) ∧
    (∑ p ∈ U, M.displacedRowMax side hL K B.data C p) ≤ M.maskCost L C*M.bandVolume N/σ := by
  have hn (p) : 0 ≤ M.displacedRowMax side hL K B.data C p :=
    le_csSup ⟨_,M.sampleValues_bound side hL K _ B.data B.run C p⟩ (Set.mem_insert _ _)
  obtain ⟨hs,h⟩ := M.displacedRowMax_bound side hL K B hσ C
  exact ⟨hn,(hs.sum_le_tsum U (fun p _ => hn p)).trans
    (h.trans_eq (by unfold maskCost; ring))⟩

theorem maskEnergy_sum (C : ℝ) (n : ℕ) (U : Finset M.MatrixEntry) :
    (∑ p ∈ U, M.maskEnergy hL P S C n p) ≤ 2*M.maskCost L C*M.bandVolume N/maskBand n := by
  obtain ⟨hp,hp'⟩ := M.mask_oneSide hL .P (P n) (maskBand_pos n) C (U.image M.lineCoordinates)
  obtain ⟨hs,hs'⟩ := M.mask_oneSide hL .S (S n) (maskBand_pos n) C U
  rw [sum_image M.lineCoordinates.injective.injOn] at hp'
  refine le_trans ?_ ((add_le_add hp' hs').trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  exact max_le (le_add_of_nonneg_right (hs _)) (le_add_of_nonneg_left (hp _))

def bandException (J β C : ℝ) (n : ℕ) (p : M.MatrixEntry) :=
  firstCut J β (maskBand n) < M.maskEnergy hL P S C n p

theorem bandException_card {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (C : ℝ)
    (n : ℕ) (U : Finset M.MatrixEntry) (hu : ∀ p ∈ U, M.bandException hL P S J β C n p) :
    (U.card:ℝ) ≤ 2*M.maskCost L C*M.bandVolume N/J*(maskRatio β)^n := by
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hc := M.maskCost_nonneg L C
  have ht := maskBand_pos n
  refine le_trans ?_ (maskBand_cost hJ hβ n (by positivity))
  rw [le_div_iff₀ (by unfold firstCut; positivity),← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun p hp => (hu p hp).le).trans (M.maskEnergy_sum hL P S C n U)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F G : M.EntryKernel}
variable (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
variable (S : ∀ n, M.BandFactorization .S hL K N G (maskBand n))

def maskTest (E : Finset M.MatrixEntry) (H : ℕ → M.TestEntry) (k : ℕ) : M.TestEntry :=
  fun x r => if (r,x) ∈ E then 0 else H k x r

theorem maskTest_delta (E : Finset M.MatrixEntry) (H : ℕ → M.TestEntry)
    (k : ℕ) (x : ℤ) (r : M.IncidenceRow) :
    M.maskTest E H (k+1) x r - M.maskTest E H k x r =
      if (r,x) ∈ E then 0 else H (k+1) x r - H k x r := by
  unfold maskTest
  split <;> simp

theorem maskTest_variation (E : Finset M.MatrixEntry) (H : ℕ → M.TestEntry)
    (I : Finset ℕ) (x : ℤ) (r : M.IncidenceRow) :
    (∑ k ∈ I, ‖M.maskTest E H (k+1) x r - M.maskTest E H k x r‖) ≤
      ∑ k ∈ I, ‖H (k+1) x r - H k x r‖ := by
  refine sum_le_sum fun k _ => ?_
  rw [M.maskTest_delta]
  split <;> simp

def commonException (J β C : ℝ) (Q : Finset M.MatrixEntry) :=
  Q.filter fun p => ∃ n, M.bandException hL P S J β C n p

theorem commonException_card {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β)
    (C : ℝ) (Q : Finset M.MatrixEntry) :
    ((M.commonException hL P S J β C Q).card:ℝ) ≤
      2*M.maskCost L C*(1-maskRatio β)⁻¹*M.bandVolume N/J := by
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hc := M.maskCost_nonneg L C
  refine (mask_count Q (M.bandException hL P S J β C)
    (show 0 ≤ 2*M.maskCost L C*M.bandVolume N/J by positivity)
    (maskRatio_pos _).le (maskRatio_lt_one hβ) (M.bandException_card hL P S hJ hβ C)).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions

/-- A single loss exponent works with both fixed-input maximal estimates.
The small exponent may be decreased and the polynomial exponent increased. -/
theorem commonMask_exponents {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (A₁ A₂ : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ A₁ ≤ A ∧ A₂ ≤ A ∧ ∃ c : ℝ,
      0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ 0 < c/A ∧ c/A ≤ 1/2 := by
  let A := max 1 (max A₁ A₂)
  let c := min (1/2) (min c₁ c₂)
  have hc : 0 < c := by unfold c; positivity
  have ha : 1 ≤ A := le_max_left _ _
  have ha' : 1 ≤ (A:ℝ) := by exact_mod_cast ha
  refine ⟨A,ha,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),c,hc,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),
    by positivity,?_⟩
  exact (div_le_self hc.le ha').trans (min_le_left _ _)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F G : M.EntryKernel}
variable (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
variable (S : ∀ n, M.BandFactorization .S hL K N G (maskBand n))

/-- At every point where a masked test changes, the displaced row maxima
in both orders are bounded simultaneously. The set depends only on the
fixed band factorizations, the observation set and the scalar cutoffs. -/
theorem commonMask {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (C : ℝ) (Q : Finset M.MatrixEntry) :
    ∃ E ⊆ Q, (E.card:ℝ) ≤ 2*M.maskCost L C*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, (r,x) ∉ Q → H (k+1) x r = H k x r) →
      ∀ k x r, 0 < ‖M.maskTest E H (k+1) x r - M.maskTest E H k x r‖ →
      ∀ n : ℕ, M.displacedRowMax .P hL K (P n).data C (M.lineCoordinates (r,x)) ≤
          firstCut J β (maskBand n) ∧
        M.displacedRowMax .S hL K (S n).data C (r,x) ≤ firstCut J β (maskBand n) := by
  refine ⟨M.commonException hL P S J β C Q,filter_subset _ _,
    M.commonException_card hL P S hJ hβ C Q,?_⟩
  intro H hH k x r h n
  rw [M.maskTest_delta] at h
  split at h
  · simp at h
  next he =>
    have hq : (r,x) ∈ Q := by
      by_contra hn
      rw [hH k x r hn,sub_self,norm_zero] at h
      exact lt_irrefl _ h
    apply max_le_iff.mp
    exact le_of_not_gt fun hb => he (mem_filter.mpr ⟨hq,n,hb⟩)

theorem bothBandRows {n k : ℕ} (hk : k ≤ K) {x z : ℤ} {r : M.IncidenceRow} {C R : ℝ}
    (hz : |(z:ℝ)+x+r.1| ≤ C*scale L K k)
    (h : M.displacedRowMax .P hL K (P n).data C (M.lineCoordinates (r,x)) ≤ R ∧
      M.displacedRowMax .S hL K (S n).data C (r,x) ≤ R) :
    M.rowEnergy .P hL K (P n).data true (k+1) (M.referenceRow x r,z) ≤ R ∧
      M.rowEnergy .S hL K (S n).data true (k+1) (r,z) ≤ R := by
  have hz' : |(z:ℝ)+r.1+x| ≤ C*scale L K k := by rw [add_right_comm]; exact hz
  exact ⟨(M.rowEnergy_le_displaced .P hL K _ _ (P n).run (M.lineCoordinates (r,x))
    hk (z := z) hz).trans h.1,
    (M.rowEnergy_le_displaced .S hL K _ _ (S n).run (r,x) hk (z := z) hz').trans h.2⟩

theorem maskTest_constant (T : M.TestEntry) (k : ℕ) (x : ℤ) (r : M.IncidenceRow) :
    M.maskTest ∅ (fun _ => T) (k+1) x r - M.maskTest ∅ (fun _ => T) k x r = 0 := sub_self _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

variable {J : Type*} [Fintype J]

theorem lineWeak_one (γ : ℤ) (L K : ℕ) (W : Finset ℤ) (cells : Finset (Finset ℤ))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hGrid : ∀ I ∈ cells, ∃ k i, I = intGridInterval γ (scale L K k) i)
    (f : ℤ → ℝ≥0) {ν : ℝ} (hν : 0 < ν) :
    (∑ x ∈ W, if ν < (intervalGridMax cells f x:ℝ) then ν else 0) ≤ ∑ x ∈ W, (f x:ℝ) := by
  let E := W.filter (fun x => ν.toNNReal < intervalGridMax cells f x)
  have h := (intervalGridMax_grid γ L K W cells hW hGrid f).1 ν.toNNReal
  have h' : ν.toNNReal*(E.card:ℝ≥0) ≤ ∑ x ∈ W, f x :=
    h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => zero_le))
  have he : W.filter (fun x => ν < (intervalGridMax cells f x:ℝ)) = E := by
    ext x
    simp only [E,mem_filter,← NNReal.coe_lt_coe,Real.coe_toNNReal _ hν.le]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
  simpa only [NNReal.coe_mul,Real.coe_toNNReal _ hν.le,NNReal.coe_natCast,NNReal.coe_sum]
    using (NNReal.coe_le_coe.mpr h')

theorem lineWeak_moment {Y : Type*} (γ : ℤ) (L K : ℕ) (W : Finset ℤ) (cells : Finset (Finset ℤ))
    (hW : ∀ I ∈ cells, I ⊆ W)
    (hGrid : ∀ I ∈ cells, ∃ k i, I = intGridInterval γ (scale L K k) i)
    (R : Finset Y) (Q : Finset (Y × ℤ)) (f : Y → ℤ → ℝ≥0) {A σ : ℝ}
    (hσ : 0 < σ) (hq : (Q.card:ℝ) ≤ A)
    (hf : (∑ r ∈ R, ∑ x ∈ W, (f r x:ℝ)) ≤ A/σ) :
    (∑ p ∈ (R ×ˢ W) ∩ Q, (intervalGridMax cells (f p.1) p.2:ℝ)^((3:ℝ)/4)) ≤
      dyadicMomentConstant (3/4) 1*A/σ^((3:ℝ)/4) := by
  let U := (R ×ˢ W) ∩ Q
  let v := fun p : Y × ℤ => (intervalGridMax cells (f p.1) p.2:ℝ)
  have hA := (Nat.cast_nonneg Q.card).trans hq
  have hb (ν : ℝ) (hν : 0 < ν) :
      (∑ _p ∈ U.filter (fun p => ν < v p), (1:ℝ)) ≤ A*min 1 (σ*ν)⁻¹ := by
    rw [mul_min_of_nonneg _ _ hA,mul_one]
    refine le_min ?_ ?_
    · rw [sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans inter_subset_right))).trans hq
    · rw [show A*(σ*ν)⁻¹ = A/σ/ν by ring,le_div_iff₀ hν,sum_mul]
      simp only [one_mul]
      refine le_trans ?_ hf
      refine le_trans ?_ (sum_le_sum (s := R) fun r _ => lineWeak_one γ L K W cells hW hGrid (f r) hν)
      rw [← sum_product' R W (fun r x => if ν < (intervalGridMax cells (f r) x:ℝ) then ν else 0),
        ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hν.le)
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_inter.mp hp).1,hp'⟩
  have h := scaledWeakMoment U (fun _ => 1) v (by norm_num : (0:ℝ) < 3/4)
    (by norm_num) hA hσ (fun _ _ => zero_le_one) (fun _ _ => by unfold v; positivity) hb
  simpa only [one_mul,U,v] using h

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def lineSquareMax (D : ℝ) (r : M.IncidenceRow) (x : ℤ) :=
  (intervalGridMax (M.rawIntervals γ L K V) (fun z => M.lineEnvelope hL B D r z ^ 2) x:ℝ)

def supportMoment (D : ℝ) (Q : Finset M.MatrixEntry) (r : M.IncidenceRow) (x : ℤ) :=
  if (r,x) ∈ Q then (M.lineSquareMax γ hL B V D r x)^((3:ℝ)/4) else 0

theorem supportMoment_nonneg (D : ℝ) (Q : Finset M.MatrixEntry) (r : M.IncidenceRow) (x : ℤ) :
    0 ≤ M.supportMoment γ hL B V D Q r x := by
  unfold supportMoment lineSquareMax
  split <;> positivity

theorem supportMoment_sum {A : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (D : ℝ)
    (Q : Finset M.MatrixEntry) (hq : (Q.card:ℝ) ≤ A*M.bandVolume N) :
    (∑ r ∈ M.rawRows γ L K V, ∑ x ∈ (M.rawIntervals γ L K V).biUnion id,
      M.supportMoment γ hL B V D Q r x) ≤
    dyadicMomentConstant (3/4) 1*((M.maskCost L D+A)*M.bandVolume N)/σ^((3:ℝ)/4) := by
  let U := M.rawIntervals γ L K V
  let W := U.biUnion id
  let R := M.rawRows γ L K V
  have hw : ∀ I ∈ U, I ⊆ W := fun I hi x hx => mem_biUnion.mpr ⟨I,hi,hx⟩
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hq' := hq.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (M.maskCost_nonneg L D)) hV)
  have hp : (∑ r ∈ R, ∑ x ∈ W, ((M.lineEnvelope hL B D r x ^ 2 : ℝ≥0):ℝ)) ≤
      (M.maskCost L D+A)*M.bandVolume N/σ := by
    simp only [NNReal.coe_pow]
    refine (M.lineEnvelope_sum hL B hσ D R W).trans ?_
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) hV) hσ.le)
    unfold maskCost
    ring
  have hm := lineWeak_moment γ.1 L K W U hw (M.rawIntervals_grid γ L K V) R Q
    (fun r x => M.lineEnvelope hL B D r x^2) hσ hq' hp
  refine le_trans (le_of_eq ?_) hm
  rw [← sum_product' R W (M.supportMoment γ hL B V D Q)]
  unfold supportMoment
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

theorem clip_interpolate {R W a : ℝ} (hR : 0 < R) (hw : 0 ≤ W)
    (ha : 0 ≤ a) (h₁ : a^2 ≤ W) (h₂ : a*Real.sqrt R ≤ W) :
    a ≤ R^(-(1:ℝ)/4)*W^((3:ℝ)/4) := by
  have h := Real.le_sqrt_of_sq_le h₁
  have h' := (le_div_iff₀ (Real.sqrt_pos.mpr hR)).mpr h₂
  refine (sq_le_sq₀ ha (by positivity : 0 ≤ R^(-(1:ℝ)/4)*W^((3:ℝ)/4))).mp ?_
  rw [sq]
  refine (mul_le_mul h h' ha (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hR.le,← Real.rpow_mul_natCast hw,
    show -(1:ℝ)/4*(↑(2:ℕ)) = -(1/2) by norm_num,
    show (3:ℝ)/4*(↑(2:ℕ)) = 1/2+1 by norm_num,Real.rpow_neg hR.le,
    Real.rpow_add_of_nonneg hw (by norm_num) (by norm_num),
    Real.rpow_one,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  ring

theorem clip_scalars {J σ : ℝ} (hJ : 0 < J) (hσ : 0 < σ) (β : ℝ) :
    Real.sqrt (firstCut J β σ)*(secondCut J β σ)^(-(1:ℝ)/4)/σ^((3:ℝ)/4) =
      σ^(-1+β/8) := by
  rw [Real.sqrt_eq_rpow,firstCut,secondCut,Real.mul_rpow hJ.le (by positivity),
    Real.mul_rpow (sq_nonneg _) (by positivity),← Real.rpow_natCast_mul hJ.le,
    ← Real.rpow_mul hσ.le,← Real.rpow_mul hσ.le]
  rw [mul_mul_mul_comm,← Real.rpow_add hJ]
  push_cast
  rw [show (1:ℝ)/2+2*(-1/4) = 0 by norm_num,Real.rpow_zero,one_mul,
    ← Real.rpow_add hσ,← Real.rpow_sub hσ]
  congr 1
  ring

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions

variable {J : Type*}

def rowCovariance (u : J → ℂ) : Matrix J J ℂ := Matrix.vecMulVec (star u) u

theorem rowCovariance_apply (u : J → ℂ) (i j : J) :
    rowCovariance u i j = star (u i) * u j := rfl

theorem rowCovariance_pos (u : J → ℂ) : (rowCovariance u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_star_self u

variable [Fintype J]

/-- Radial clipping at squared norm R, with the zero vector fixed. -/
def clipCoeff (R : ℝ) (u : J → ℂ) : J → ℂ :=
  (min 1 (Real.sqrt R / Real.sqrt (coeffEnergy u))) • u

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L : ℕ}

/-- State n reads the left list after n updates. Its initial covariance
is zero, and the update on level k produces state k+1. -/
def covarianceField (hL : 2 ≤ L) (K : ℕ) (D : ℕ → M.FactorData J)
    (R : ℝ) (n : ℕ) (p : M.MatrixEntry) : Matrix J J ℂ :=
  rowCovariance (clipCoeff R (M.listAtU hL K D n p.2 p.1))

theorem covarianceField_pos (hL : 2 ≤ L) (K : ℕ) (D : ℕ → M.FactorData J)
    (R : ℝ) (n : ℕ) (p : M.MatrixEntry) : (M.covarianceField hL K D R n p).PosSemidef :=
  rowCovariance_pos _

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

variable {J : Type*} [Fintype J]

def clippedRow (R : ℝ) (u : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (clipCoeff R (WithLp.ofLp u))

theorem clippedRow_smul (R : ℝ) (u : EuclideanSpace ℂ J) :
    clippedRow R u = (min 1 (Real.sqrt R / ‖u‖)) • u := by
  have hu : coeffEnergy (WithLp.ofLp u) = ‖u‖^2 := (EuclideanSpace.norm_sq_eq u).symm
  rw [clippedRow,clipCoeff,hu,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem clippedRow_remove {R : ℝ} (hR : 0 < R) (u : EuclideanSpace ℂ J) :
    ‖u-clippedRow R u‖ ≤ ‖u‖ ∧ ‖u-clippedRow R u‖*Real.sqrt R ≤ ‖u‖^2 := by
  let a := min 1 (Real.sqrt R / ‖u‖)
  have ha : 0 ≤ a := le_min zero_le_one (by positivity)
  have he : ‖u-clippedRow R u‖ = (1-a)*‖u‖ := by
    rw [clippedRow_smul,show u-a • u = (1-a) • u by rw [sub_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (show a ≤ 1 from min_le_left _ _))]
  have h := he.le.trans (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 ha))
  refine ⟨h,?_⟩
  by_cases hu : ‖u‖ ≤ Real.sqrt R
  · rcases (norm_nonneg u).eq_or_lt with hz|hz
    · rw [he,← hz]
      simp
    · have ha' : a = 1 := min_eq_left ((one_le_div hz).mpr hu)
      rw [he,ha',sub_self,zero_mul,zero_mul]
      exact sq_nonneg _
  · exact (mul_le_mul h (le_of_not_ge hu) (Real.sqrt_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

variable {J : Type*} [Fintype J]

theorem removedMean_le {t : ℕ} (ht : 0 < t) {R W : ℝ} (hR : 0 < R) (hW : 0 ≤ W)
    (u : ℕ → EuclideanSpace ℂ J)
    (hu : (t:ℝ)⁻¹ * (∑ i ∈ range t, ‖u i‖^2) ≤ W) :
    (t:ℝ)⁻¹ * (∑ i ∈ range t, ‖u i-clippedRow R (u i)‖) ≤
      R^(-(1:ℝ)/4)*W^((3:ℝ)/4) := by
  let a := fun i => ‖u i-clippedRow R (u i)‖
  have h0 (i) : 0 ≤ a i := norm_nonneg _
  refine clip_interpolate hR hW (by positivity) ?_ ?_
  · have hcs := sq_sum_le_card_mul_sum_sq (s := range t) (f := a)
    rw [card_range] at hcs
    have ha : (∑ i ∈ range t, a i^2) ≤ ∑ i ∈ range t, ‖u i‖^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (clippedRow_remove hR _).1 _
    refine le_trans ?_ hu
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (t:ℝ)⁻¹^2)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (t:ℝ)⁻¹))
    field_simp
  · refine le_trans ?_ hu
    rw [mul_assoc,sum_mul]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => (clippedRow_remove hR (u i)).2) (by positivity)

def clippedInnerMean (R : ℝ) (t : ℕ) (u : ℕ → EuclideanSpace ℂ J) (i : ℕ) :=
  (t:ℝ)⁻¹ * ∑ j ∈ range t, ‖inner ℂ (u i) (clippedRow R (u j))‖

theorem clippedInnerMean_error {t : ℕ} (ht : 0 < t) {R W : ℝ} (hR : 0 < R) (hW : 0 ≤ W)
    (u : ℕ → EuclideanSpace ℂ J)
    (hu : (t:ℝ)⁻¹ * (∑ j ∈ range t, ‖u j‖^2) ≤ W) (i : ℕ) :
    |lineInnerMean t u i-clippedInnerMean R t u i| ≤
      ‖u i‖ * (R^(-(1:ℝ)/4)*W^((3:ℝ)/4)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (removedMean_le ht hR hW u hu) (norm_nonneg _))
  rw [lineInnerMean,clippedInnerMean,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)⁻¹),
    ← sum_sub_distrib,mul_left_comm ‖u i‖,mul_sum _ _ ‖u i‖]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)) (by positivity)
  exact (abs_norm_sub_norm_le _ _).trans (by rw [← inner_sub_right]; exact norm_inner_le_norm _ _)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

variable {J : Type*} [Fintype J]

theorem lineGrid_square {t : ℕ} (a : ℤ) (u : ℕ → EuclideanSpace ℂ J)
    (f : ℤ → ℝ≥0) (hu : ∀ i < t, ‖u i‖ ≤ (f (a+i):ℝ))
    {cells : Finset (Finset ℤ)} (hc : Ico a (a+t) ∈ cells)
    (x : ℤ) (hx : x ∈ Ico a (a+t)) :
    (t:ℝ)⁻¹ * (∑ j ∈ range t, ‖u j‖^2) ≤
      (intervalGridMax cells (fun z => f z ^ 2) x:ℝ) := by
  have hm : (gridCellAverage (fun z => f z^2) (Ico a (a+t)):ℝ) ≤
      (intervalGridMax cells (fun z => f z^2) x:ℝ) :=
    gridCellAverage_le_intervalGridMax _ hc hx
  refine le_trans ?_ hm
  rw [gridCellAverage,NNReal.coe_div,NNReal.coe_sum,NNReal.coe_natCast,Int.card_Ico,
    add_sub_cancel_left,Int.toNat_natCast,div_eq_inv_mul,sum_sample_interval]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [NNReal.coe_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu i (mem_range.mp hi)) 2

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

/-- The indicator on the outer point is arbitrary. Both means still
use every point of the original interval. -/
def clipWindowLoss (R : ℝ) (Ω : ℕ → ℤ → M.IncidenceRow → Prop)
    (k : ℕ) (b : M.OriginChartIndex) :=
  let t := scale L K k
  let a := γ.1+b.1.1*t
  ∑ r ∈ M.gridColumnRows γ L K k b, ∑ j ∈ range t,
    if Ω k (a+j) r then M.testDelta H k (a+j) r *
      |lineInnerMean t (M.frozenLine γ hL B c₀ k b r) j -
       clippedInnerMean R t (M.frozenLine γ hL B c₀ k b r) j| else 0

def clipLoss (R : ℝ) (Ω : ℕ → ℤ → M.IncidenceRow → Prop) :=
  ∑ j ∈ range K, ∑ b ∈ V (j+1), M.clipWindowLoss γ hL B H c₀ R Ω (j+1) b

def ActiveRowBound (D R : ℝ) (Q : Finset M.MatrixEntry) : Prop :=
  ∀ k x r, 0 < M.testDelta H k x r →
    (r,x) ∈ Q ∧ (M.lineEnvelope hL B D r x:ℝ) ≤ Real.sqrt R

set_option maxHeartbeats 900000 in
theorem clipWindowLoss_bound {D R₁ R₂ : ℝ} (hR : 0 < R₂)
    {Q : Finset M.MatrixEntry} (ha : M.ActiveRowBound hL B H D R₁ Q)
    (Ω : ℕ → ℤ → M.IncidenceRow → Prop) {k : ℕ} {b : M.OriginChartIndex}
    (hi : (k,b) ∈ M.windowIndices K V) (h : M.LineOffset γ c₀ L K D (k,b)) :
    M.clipWindowLoss γ hL B H c₀ R₂ Ω k b ≤
      (Real.sqrt R₁*R₂^(-(1:ℝ)/4)) *
      ∑ p ∈ M.linePoints γ L K k b,
        M.testDelta H k p.2 p.1*M.supportMoment γ hL B V D Q p.1 p.2 := by
  let t := scale L K k
  let a := γ.1+b.1.1*t
  have ht : 0 < t := truncationScale_pos hL K k
  have he : intGridInterval γ.1 t b.1.1 = Ico a (a+t) := by
    unfold intGridInterval a
    rw [add_mul,one_mul,add_assoc]
  have hm : Ico a (a+t) ∈ M.rawIntervals γ L K V := mem_image.mpr ⟨_,hi,he⟩
  obtain ⟨hp,hk,_⟩ := (M.mem_windowIndices K V _).mp hi
  rw [clipWindowLoss,linePoints,sum_product,he,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [sum_sample_interval,mul_sum]
  refine sum_le_sum fun j hj => ?_
  let x := a+j
  let u := M.frozenLine γ hL B c₀ k b r
  have hj' : j < t := mem_range.mp hj
  have hd : 0 ≤ M.testDelta H k x r := norm_nonneg _
  have hw := M.supportMoment_nonneg γ hL B V D Q r x
  split
  · rcases hd.eq_or_lt with hz|hz
    · change M.testDelta H k x r * _ ≤ _ * (M.testDelta H k x r * _)
      rw [← hz,zero_mul,zero_mul,mul_zero]
    · obtain ⟨hq,hu⟩ := ha k x r hz
      have hf := M.frozenLine_le γ hL B c₀ hp hk h r hr
      have hsq : (t:ℝ)⁻¹ * (∑ l ∈ range t, ‖u l‖^2) ≤ M.lineSquareMax γ hL B V D r x :=
        lineGrid_square (t := t) a u (M.lineEnvelope hL B D r) hf hm x
          (mem_Ico.mpr (by unfold x; omega))
      have hm0 : 0 ≤ M.lineSquareMax γ hL B V D r x := by unfold lineSquareMax; positivity
      have he' := clippedInnerMean_error ht hR hm0 u hsq j
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (he'.trans ?_) hd
      change ‖u j‖ * _ ≤ _ * M.supportMoment γ hL B V D Q r x
      rw [supportMoment,if_pos hq,mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hf j hj').trans hu) (by positivity)
  · exact mul_nonneg (by positivity) (mul_nonneg hd hw)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F G : M.EntryKernel}
variable (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
variable (S : ∀ n, M.BandFactorization .S hL K N G (maskBand n))

include S in
theorem maskedRows_active {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β) (C : ℝ)
    (Q : Finset M.MatrixEntry) :
    ∃ E ⊆ Q, (E.card:ℝ) ≤ 2*M.maskCost L C*(1-maskRatio β)⁻¹*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, (r,x) ∉ Q → H (k+1) x r = H k x r) →
      ∀ n, M.ActiveRowBound hL (P n) (M.maskTest E H) C (firstCut J β (maskBand n)) Q := by
  obtain ⟨E,he,hc,hm⟩ := M.commonMask hL P S hJ hβ C Q
  refine ⟨E,he,hc,?_⟩
  intro H hH n k x r hd
  have hr := (hm H hH k x r hd n).1
  constructor
  · by_contra h
    rw [testDelta,M.maskTest_delta,hH k x r h,sub_self,ite_self,norm_zero] at hd
    exact lt_irrefl _ hd
  · rw [lineEnvelope,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hr

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

/-- The total absolute cost of clipping the second row, for every
restriction of the outer points. The first row still uses the original
factorization. The mask supplying ha is given by maskedRows_active. -/
theorem clipTail {D A J β : ℝ} (hσ : 0 < σ) (hJ : 0 < J) (hA : 0 ≤ A)
    (Q : Finset M.MatrixEntry) (hq : (Q.card:ℝ) ≤ A*M.bandVolume N)
    (ha : M.ActiveRowBound hL B H D (firstCut J β σ) Q)
    (h : ∀ i ∈ M.windowIndices K V, M.LineOffset γ c₀ L K D i)
    (hv : ∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J)
    (Ω : ℕ → ℤ → M.IncidenceRow → Prop) :
    M.clipLoss γ hL B H V c₀ (secondCut J β σ) Ω ≤
      2*dyadicMomentConstant (3/4) 1*(M.maskCost L D+A)*J*M.bandVolume N*σ^(-1+β/8) := by
  let a := Real.sqrt (firstCut J β σ)*(secondCut J β σ)^(-(1:ℝ)/4)
  have hr : 0 < secondCut J β σ := by unfold secondCut; positivity
  have ha' : 0 ≤ a := by unfold a; positivity
  have hu := M.rawOuter_sum γ hL H V _ (M.supportMoment_nonneg γ hL B V D Q) hv
  have hm := M.supportMoment_sum γ hL B V hA hσ D Q hq
  have hb := mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*J))) ha'
  refine le_trans ?_ (hb.trans_eq ?_)
  · rw [clipLoss,mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_sum]
    refine sum_le_sum fun b hb' => ?_
    have hi := (M.mem_windowIndices K V (j+1,b)).mpr ⟨Nat.succ_pos _,mem_range.mp hj,hb'⟩
    exact M.clipWindowLoss_bound γ hL B H V c₀ hr ha Ω hi (h _ hi)
  · unfold a
    rw [← clip_scalars hJ hσ β]
    ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {J : Type*} [Fintype J]

theorem rowCovariance_trace (u : J → ℂ) : (rowCovariance u).trace = (coeffEnergy u:ℂ) := by
  rw [Matrix.trace,coeffEnergy,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,rowCovariance_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem rowCovariance_square (u : J → ℂ) : matrixHSsq (rowCovariance u) = coeffEnergy u ^ 2 := by
  rw [coeffEnergy,sq,Finset.sum_mul]
  simp only [matrixHSsq,rowCovariance_apply,norm_mul,norm_star,mul_pow,Finset.mul_sum]

omit [Fintype J] in
theorem rowCovariance_smul (u : J → ℂ) (a : ℝ) :
    rowCovariance (a • u) = a^2 • rowCovariance u := by
  ext i j
  rw [rowCovariance_apply,Matrix.smul_apply,rowCovariance_apply]
  simp only [Pi.smul_apply,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

theorem clipCoeff_factor (R : ℝ) (u : J → ℂ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ clipCoeff R u = a • u :=
  ⟨_,le_min zero_le_one (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),min_le_left _ _,rfl⟩

theorem coeffEnergy_real_smul (u : J → ℂ) (a : ℝ) :
    coeffEnergy (a • u) = a^2 * coeffEnergy u := by
  simp only [coeffEnergy,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem coeffEnergy_clipCoeff {R : ℝ} (hR : 0 ≤ R) (u : J → ℂ) :
    coeffEnergy (clipCoeff R u) ≤ R ∧ coeffEnergy (clipCoeff R u) ≤ coeffEnergy u := by
  have hu : 0 ≤ coeffEnergy u := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · let a := min 1 (Real.sqrt R / Real.sqrt (coeffEnergy u))
    have ha : 0 ≤ a := le_min zero_le_one (by positivity)
    have hb : a * Real.sqrt (coeffEnergy u) ≤ Real.sqrt R := by
      rcases hu.eq_or_lt with h | h
      · rw [← h,Real.sqrt_zero,mul_zero]
        exact Real.sqrt_nonneg _
      exact (le_div_iff₀ (Real.sqrt_pos.mpr h)).mp (min_le_right _ _)
    have ht := pow_le_pow_left₀ (mul_nonneg ha (Real.sqrt_nonneg _)) hb 2
    rw [mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hR] at ht
    rw [clipCoeff,coeffEnergy_real_smul]
    exact ht
  · obtain ⟨a,ha,hb,he⟩ := clipCoeff_factor R u
    rw [he,coeffEnergy_real_smul]
    exact mul_le_of_le_one_left hu (pow_le_one₀ ha hb)

/-- Pointwise covariance and Hilbert–Schmidt estimates for the clipped list. -/
theorem covarianceClip {R : ℝ} (hR : 0 ≤ R) (u : J → ℂ) :
    let A := rowCovariance (clipCoeff R u)
    0 ≤ A ∧ A ≤ rowCovariance u ∧ A.trace.re ≤ R ∧
      matrixHSsq A = A.trace.re ^ 2 ∧ matrixHSsq A ≤ R * coeffEnergy u := by
  intro A
  obtain ⟨hu,hv⟩ := coeffEnergy_clipCoeff hR u
  refine ⟨(rowCovariance_pos _).nonneg,?_,?_,?_,?_⟩
  · obtain ⟨a,ha,hb,he⟩ := clipCoeff_factor R u
    unfold A
    rw [Matrix.le_iff,he,rowCovariance_smul,
      ← one_smul ℝ (rowCovariance u),smul_smul,mul_one,← sub_smul]
    exact (rowCovariance_pos u).smul (sub_nonneg.mpr (pow_le_one₀ ha hb))
  · simpa only [A,rowCovariance_trace,Complex.ofReal_re] using hu
  · unfold A
    rw [rowCovariance_trace,Complex.ofReal_re,rowCovariance_square]
  · unfold A
    rw [rowCovariance_square,sq]
    exact mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) hR

theorem rowCovariance_project (u : J → ℂ) (P : Matrix J J ℂ) :
    (Pᴴ * rowCovariance u * P).trace.re = coeffEnergy (u ᵥ* P) := by
  have he : Pᴴ * rowCovariance u * P = rowCovariance (u ᵥ* P) := by
    rw [rowCovariance,rowCovariance,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_vecMul]
  rw [he,rowCovariance_trace,Complex.ofReal_re]

theorem projectedCovariance_le (R : ℝ) (u : J → ℂ) (P : Matrix J J ℂ) :
    (Pᴴ * rowCovariance (clipCoeff R u) * P).trace.re ≤ coeffEnergy (u ᵥ* P) := by
  obtain ⟨a,ha,hb,he⟩ := clipCoeff_factor R u
  rw [rowCovariance_project,he,Matrix.smul_vecMul,coeffEnergy_real_smul]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (pow_le_one₀ ha hb)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- For a coefficient projection the squared Hilbert–Schmidt norm is
at most the rank. The counting normalization is on the rows only. -/
theorem projectionHSsq_le (P : Matrix J J ℂ) (hp : Pᴴ = P) (hi : P * P = P) :
    matrixHSsq P ≤ (P.rank:ℝ) := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hp,hi] at he
  have hn : tileCountingNorm P ^ 2 ≤ 1 := by
    change ‖P‖^2 ≤ 1
    nlinarith [sq_nonneg (‖P‖-1)]
  have h := matrixRowVariation P 0
  have hz : tileCountingNorm (0 : Matrix J J ℂ) = 0 := by
    change ‖(0 : Matrix J J ℂ)‖ = 0
    exact norm_zero
  simp only [sub_zero,hz,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  have h₀ : coeffEnergy (0 : J → ℂ) = 0 := by simp [coeffEnergy]
  have h₁ (i : J) : |coeffEnergy (P i) - coeffEnergy ((0 : Matrix J J ℂ) i)| = coeffEnergy (P i) :=
    by rw [show (0 : Matrix J J ℂ) i = 0 from rfl,h₀,sub_zero,
      abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [h₁] at h
  exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hn)

theorem projectionEnergy_le {X : Type*} [Fintype X] (U : Matrix X J ℂ)
    (P : Matrix J J ℂ) (hp : Pᴴ = P) (hi : P*P = P) :
    (∑ r, coeffEnergy (U r ᵥ* P)) ≤ tileCountingNorm U^2 * (P.rank:ℝ) := by
  change matrixHSsq (U*P) ≤ _
  exact (matrixHSsq_mul_le U P).trans
    (mul_le_mul_of_nonneg_left (projectionHSsq_le P hp hi) (sq_nonneg _))

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] {L K : ℕ}
    {hL : 2 ≤ L} {W : Finset M.MatrixEntry} {height : J → ℕ} {F : ℕ → M.EntryKernel}
    {σ : ℝ} {D : ℕ → M.FactorData J}

theorem covarianceProjectionCap (h : M.FactorRun .P hL K W height F σ D)
    (hσ : 0 ≤ σ) (R : ℝ) {k : ℕ} (hk : k ≤ K) (i : M.ProductTileIndex)
    (P : Matrix J J ℂ) (hp : Pᴴ = P) (hi : P*P = P) :
    let Q := M.productTile .P (scale L K k) i
    let f := fun p : M.MatrixEntry => coeffEnergy (M.listAtU hL K D (k+1) p.2 p.1 ᵥ* P)
    (∑ p ∈ Q, (P * M.covarianceField hL K D R (k+1) p * P).trace.re) ≤
      (∑ p ∈ Q, f p) ∧ (∑ p ∈ Q, f p) ≤ (Q.card:ℝ)*(126*σ)*P.rank := by
  intro Q f
  constructor
  · refine sum_le_sum fun p _ => ?_
    have h₁ := projectedCovariance_le R (M.listAtU hL K D (k+1) p.2 p.1) P
    rw [hp] at h₁
    exact h₁
  let s := scale L K k
  let X := M.productTileRows .P s i
  let U := M.tileListU .P L K k i (D (k+1))
  let Z := tileInterval s i.col
  have he : (∑ p ∈ Q, f p) = (Z.card:ℝ) * ∑ x : X, coeffEnergy (U x ᵥ* P) := by
    rw [show Q = X ×ˢ Z from rfl,sum_product,Finset.univ_eq_attach,Finset.mul_sum]
    rw [← sum_attach X]
    refine sum_congr rfl fun x _ => ?_
    have hh (z) (hz : z ∈ Z) : f (x.val,z) = coeffEnergy (U x ᵥ* P) := by
      have hx : M.levelAddress .P hL K k (x.val,z) = i :=
        (M.mem_productTile_iff_address .P (truncationScale_pos hL K k) i _ _).mp
          (mem_product.mpr ⟨x.property,hz⟩)
      simp only [f,listAtU,Nat.add_sub_cancel,hx]
      rfl
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  have hu : tileCountingNorm U^2 ≤ (s:ℝ)^M.rowDimension*(126*σ) :=
    (M.run_countingNorm .P hL K W D h hσ (Nat.succ_le_succ hk) i).1
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((projectionEnergy_le U P hp hi).trans
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))) (Nat.cast_nonneg _)).trans_eq ?_
  rw [show Q = X ×ˢ Z from rfl,card_product,Nat.cast_mul,show X.card = s^M.rowDimension from
    M.productTileRows_card .P s i,Nat.cast_pow]
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {J : Type*} [Fintype J] [DecidableEq J] {L K : ℕ} {hL : 2 ≤ L}
    {W : Finset M.MatrixEntry} {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ}
    {X : ℕ → M.FactorData J}

theorem covarianceField_off (h : M.FactorRun .P hL K W height P σ X) (R : ℝ)
    {n : ℕ} {p : M.MatrixEntry} (hp : p ∉ M.activePoints .P hL K W n) :
    M.covarianceField hL K X R n p = 0 := by
  have hu : M.listAtU hL K X n p.2 p.1 = 0 := (M.factorRun_zero_at .P hL K W X h hp).1
  ext i j
  simp [covarianceField,hu,clipCoeff,rowCovariance_apply]

theorem covarianceField_square (h : M.FactorRun .P hL K W height P σ X)
    {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    let f := fun p => matrixHSsq (M.covarianceField hL K X R n p)
    Summable f ∧ (∑' p, f p) ≤ R * M.fieldTotal .P hL K W X n := by
  intro f
  let S := M.activePoints .P hL K W n
  have he (p) (hp : p ∉ S) : f p = 0 := by
    unfold f
    rw [M.covarianceField_off h R hp]
    simp [matrixHSsq]
  refine ⟨summable_of_ne_finset_zero he,?_⟩
  rw [tsum_eq_sum he,fieldTotal,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hv := (covarianceClip hR (M.listAtU hL K X n p.2 p.1)).2.2.2.2
  exact hv.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) hR)

variable {N : ℕ} {F : M.EntryKernel}

/-- The squared Hilbert–Schmidt norm costs at most 30 R V₀/σ
on every state. At each tile, the covariance in a coefficient subspace
of rank m has average trace at most 126 σ m. -/
theorem covarianceCap (A : M.BandFactorization .P hL K N F σ) (hσ : 0 ≤ σ)
    {R : ℝ} (hR : 0 ≤ R) :
    let D := M.covarianceField hL K A.data R
    let U := fun n (p : M.MatrixEntry) => M.listAtU hL K A.data n p.2 p.1
    (∀ n p, 0 ≤ D n p ∧ D n p ≤ rowCovariance (U n p) ∧ (D n p).trace.re ≤ R ∧
      matrixHSsq (D n p) = (D n p).trace.re^2) ∧
    (∀ n ≤ K+1, Summable (fun p => matrixHSsq (D n p)) ∧
      (∑' p, matrixHSsq (D n p)) ≤ 30*R*M.bandVolume N/σ) ∧
    (∀ k ≤ K, ∀ i, ∀ B : Matrix (M.FactorSlot .P hL K (M.matrixBox N))
      (M.FactorSlot .P hL K (M.matrixBox N)) ℂ, Bᴴ = B → B*B = B →
      let Q := M.productTile .P (scale L K k) i
      let f := fun p => coeffEnergy (U (k+1) p ᵥ* B)
      (∑ p ∈ Q, (B * D (k+1) p * B).trace.re) ≤ (∑ p ∈ Q, f p) ∧
        (∑ p ∈ Q, f p) ≤ (Q.card:ℝ)*(126*σ)*B.rank) := by
  intro D U
  refine ⟨?_,?_,fun _ hk => M.covarianceProjectionCap A.run hσ R hk⟩
  · intro n p
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := covarianceClip hR (U n p)
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro n hn
    obtain ⟨hs,hu⟩ := M.covarianceField_square A.run hR n
    refine ⟨hs,(hu.trans (mul_le_mul_of_nonneg_left (A.massBudget n hn) hR)).trans_eq ?_⟩
    ring

end NilpotentActions.GradedModel
end
