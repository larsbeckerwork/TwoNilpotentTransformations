module

public import Nilpotent.Fitting.GramMatrices

/-!
# Line estimates
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem band_trace_basis {ι : Type*} [Fintype ι] (A : E →ₗ[ℂ] F)
    (b : OrthonormalBasis ι ℂ E) :
    (LinearMap.trace ℂ E (A.adjoint ∘ₗ A)).re = ∑ i, ‖A (b i)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner _ b,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((↑‖A (b i)‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem band_hs_basis {ι : Type*} [Fintype ι] (A : E →ₗ[ℂ] F) (b : OrthonormalBasis ι ℂ E) :
    hilbertSchmidtNorm A ^ 2 = ∑ i, ‖A (b i)‖^2 := by
  rw [hilbertSchmidtNorm,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    ← band_trace_basis A (stdOrthonormalBasis ℂ E),band_trace_basis A b]

def bandTraceFactor (p C K σ : ℝ) := K*(C^2)^p⁻¹*σ^(2/p)

theorem bandTraceFactor_nonneg {p C K σ : ℝ} (hK : 0 ≤ K) (hσ : 0 ≤ σ) :
    0 ≤ bandTraceFactor p C K σ := by
  unfold bandTraceFactor
  positivity

theorem band_trace_bound {p C K σ : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (P : H →ₗ[ℂ] F) (T : E →ₗ[ℂ] F) (S : H →ₗ[ℂ] E) (D : H →ₗ[ℂ] H)
    (hD : ‖D.toContinuousLinearMap‖ ≤ 1) (hT : singularPower p T ≤ K)
    (hPS : ‖P.toContinuousLinearMap‖ + ‖S.toContinuousLinearMap‖ ≤ C*σ) :
    ‖LinearMap.trace ℂ H (P.adjoint ∘ₗ T ∘ₗ S ∘ₗ D)‖ ≤
      bandTraceFactor p C K σ *
        ((hilbertSchmidtNorm P^2)^(1-p⁻¹) + (hilbertSchmidtNorm S^2)^(1-p⁻¹)) := by
  have hp' := zero_lt_one.trans hp
  have hα := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  have hP := (le_add_of_nonneg_right (norm_nonneg _)).trans hPS
  have hS := (le_add_of_nonneg_left (norm_nonneg _)).trans hPS
  have ha : 0 ≤ hilbertSchmidtNorm P := Real.sqrt_nonneg _
  have hb : 0 ≤ hilbertSchmidtNorm S := Real.sqrt_nonneg _
  refine (schatten_trace_interpolation hp P T S D hD).trans
    (mul_le_mul ?_ ?_ (by positivity) (bandTraceFactor_nonneg hK hσ))
  · have hu := mul_le_mul hP hS (norm_nonneg _) ((norm_nonneg _).trans hP)
    refine (mul_le_mul hT (Real.rpow_le_rpow (by positivity) hu (by positivity))
      (by positivity) hK).trans_eq ?_
    rw [← sq,mul_pow,Real.mul_rpow (sq_nonneg _) (sq_nonneg _),bandTraceFactor,
      ← Real.rpow_natCast_mul hσ]
    push_cast
    rw [div_eq_mul_inv,mul_assoc]
  · rcases le_total (hilbertSchmidtNorm P) (hilbertSchmidtNorm S) with h|h
    · refine (Real.rpow_le_rpow (mul_nonneg ha hb) ?_ hα).trans
        (le_add_of_nonneg_left (by positivity))
      rw [sq]
      exact mul_le_mul_of_nonneg_right h hb
    · refine (Real.rpow_le_rpow (mul_nonneg ha hb) ?_ hα).trans
        (le_add_of_nonneg_right (by positivity))
      rw [sq]
      exact mul_le_mul_of_nonneg_left h ha

def bandProbabilityMap {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z] (A : Matrix X Z ℂ) :=
  (weightedKernelMatrix (fun _ => (Fintype.card X:ℝ)⁻¹) (fun _ => (Fintype.card Z:ℝ)⁻¹)
    A).toEuclideanLin

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem band_hs_mass (X : Finset M.IncidenceRow) (Z : Finset ℤ) (P : M.EntryKernel) :
    hilbertSchmidtNorm (bandProbabilityMap (entryMatrix X Z P))^2 =
      M.entryMeanSquare (X ×ˢ Z) P := by
  rw [band_hs_basis _ (EuclideanSpace.basisFun Z ℂ)]
  simp only [bandProbabilityMap,EuclideanSpace.basisFun_apply]
  rw [← matrixHSsq_eq_sum_column_norms,matrixHSsq_weighted
    (fun _ => by positivity) (fun _ => by positivity),entryMeanSquare,entryEnergy,sum_product,
    card_product,Nat.cast_mul,Fintype.card_coe,Fintype.card_coe,div_eq_inv_mul,mul_inv]
  simp only [← mul_sum]
  congr 1
  rw [sum_subtype X (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => (sum_subtype Z (fun _ => Iff.rfl)
    (fun z => ‖P (i.val,z)‖^2)).symm

/-- A window contained in the fixed enlargement pays just their volume ratio. -/
theorem band_mass_le (X W : Finset M.MatrixEntry) (P : M.EntryKernel)
    (hx : X ⊆ W) {J : ℝ} (hJ : 0 ≤ J) (hv : (W.card:ℝ) ≤ J*X.card) :
    M.entryMeanSquare X P ≤ J*M.entryMeanSquare W P := by
  rcases X.eq_empty_or_nonempty with h|h
  · subst X
    have hu := mul_nonneg hJ (M.entryMeanSquare_nonneg W P)
    simpa [entryMeanSquare,entryEnergy] using hu
  have hw := h.mono hx
  have hx' : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr h
  have hw' : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have he : M.entryEnergy X P ≤ M.entryEnergy W P :=
    sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  rw [entryMeanSquare,entryMeanSquare,← mul_div_assoc,div_le_div_iff₀ hx' hw']
  exact (mul_le_mul he hv hw'.le (M.entryEnergy_nonneg W P)).trans_eq (by ring)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

omit [M.ProductLaws] in
theorem band_marks_union {T T' : Finset M.CellLabel} {P P' : ℝ} {D : ℕ}
    (h : M.ChangeBudget T P D) (h' : M.ChangeBudget T' P' D) :
    M.ChangeBudget (T ∪ T') (P+P') D := by
  have hu (A B : Finset M.CellLabel) : ∑ q ∈ A ∪ B, M.cellVolume q ≤
      (∑ q ∈ A, M.cellVolume q) + ∑ q ∈ B, M.cellVolume q := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => M.cellVolume_nonneg q)
  refine ⟨add_nonneg h.nonneg h'.nonneg,?_,?_⟩
  · rw [add_mul]
    exact (hu T T').trans (add_le_add h.total h'.total)
  · intro m p
    rw [add_mul,marksUnder,filter_union]
    exact (hu _ _).trans (add_le_add (h.localBound m p) (h'.localBound m p))

omit [M.ProductLaws] in
theorem band_mark_crossing {T T' : Finset M.CellLabel} {n : ℕ} {U : Set (M.Point ℤ)}
    (h : M.markCrossing T n U ∨ M.markCrossing T' n U) :
    M.markCrossing (T ∪ T') n U := by
  rcases h with ⟨q,hq,h⟩|⟨q,hq,h⟩
  · exact ⟨q,mem_union_left _ hq,h⟩
  · exact ⟨q,mem_union_right _ hq,h⟩

abbrev BandKey := ℕ × M.OriginChartIndex

def bandRepresentative (side : ProductTileSide) (s : ℕ) (i : M.OriginChartIndex) :=
  (M.originChart s i).map (M.productTilePoint side).symm.toEmbedding

theorem bandRepresentative_card (side : ProductTileSide) (s : ℕ) (i : M.OriginChartIndex) :
    (M.bandRepresentative side s i).card = s^M.homogeneousDimension := by
  rw [bandRepresentative,card_map,originChart_card]

theorem bandRepresentative_mem (side : ProductTileSide) (s : ℕ) (i : M.OriginChartIndex)
    {p : M.MatrixEntry} (hp : p ∈ M.bandRepresentative side s i) :
    M.productTilePoint side p ∈ M.originChart s i := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hx

def bandNeighborhood (A : ℝ) (s n : ℕ) (i : M.OriginChartIndex) :=
  M.representativeNeighborhood A n (M.originChartAnchor s i)

structure ExceptionalCharts (A : ℝ) (L N D : ℕ) (P : ℝ) where
  T : Finset M.CellLabel
  marks : M.ChangeBudget T P D
  J : Finset M.BandKey
  n : ℕ → ℕ
  level : ∀ j ∈ J, j.1 ≤ N
  size : ∀ j ∈ J, scale L N j.1 = 2^n j.1
  exceptional : ∀ j ∈ J, M.markCrossing T (n j.1)
    (M.bandNeighborhood A (scale L N j.1) (n j.1) j.2)

theorem band_packing {A : ℝ} (hA : M.productTileRadius ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ (side : ProductTileSide) {L N D : ℕ} {P : ℝ}, 2 ≤ L →
      ∀ E : M.ExceptionalCharts A L N D P,
      let s (j : M.BandKey) := scale L N j.1
      M.ChartPacking side s (fun j => M.bandRepresentative side (s j) j.2) E.J (C*(P+1)) D := by
  have ha := M.productTileRadius_nonneg.trans hA
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hr : 0 < 2*M.gaugeConstant^2*(A+1) := by positivity
  obtain ⟨C,hC,h⟩ := M.changed_chart_packing (J := M.BandKey) hr
  refine ⟨C,hC,?_⟩
  intro side L N D P hL E s
  have hs (j) : 0 < s j := truncationScale_pos hL N j.1
  refine h side E.J s (fun j => E.n j.1) _
    (fun j => M.bandNeighborhood A (s j) (E.n j.1) j.2) E.marks E.size ?_ E.exceptional ?_
  · intro i hi j hj hEq hne
    have ht : s i = s j := (E.size i hi).trans ((congrArg (fun m : ℕ => 2^m) hEq).trans
      (E.size j hj).symm)
    have he : N+1-i.1 = N+1-j.1 :=
      (pow_right_injective₀ (show 0 < L by omega) (by omega)) ht
    have hi' := E.level i hi
    have hj' := E.level j hj
    have h₁ : i.1 = j.1 := by omega
    have h₂ : i.2 ≠ j.2 := fun e => hne (Prod.ext h₁ e)
    rw [ht]
    exact disjoint_left.mpr fun p hp hq => disjoint_left.mp (M.originChart_disjoint (hs j) h₂)
      (M.bandRepresentative_mem side _ _ hp) (M.bandRepresentative_mem side _ _ hq)
  · intro j hj p hp x hx
    have he : (s j:ℝ) = 2^E.n j.1 := by exact_mod_cast E.size j hj
    rw [he]
    exact M.representativeNeighborhood_diameter _ _ hx (M.originChart_subset hA (hs j) he.le _
      (M.bandRepresentative_mem side _ _ hp))

def bandRadius (A : ℝ) := M.gaugeConstant*(A+1)

theorem bandRadius_nonneg {A : ℝ} (hA : M.productTileRadius ≤ A) : 0 ≤ M.bandRadius A :=
  mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant)
    (add_nonneg (M.productTileRadius_nonneg.trans hA) zero_le_one)

/-- One fixed set of matrix entries contains every product window in the origin cube. -/
theorem band_enlargement {A : ℝ} (hA : M.productTileRadius ≤ A) (side : ProductTileSide)
    {s n : ℕ} (hs : 0 < s) (he : s = 2^n) (i : M.OriginChartIndex) :
    ∃ W : Finset M.MatrixEntry, M.ChartEnlargement side s (M.bandRadius A) 1
      (M.bandRepresentative side s i) W (M.latticeReal (M.originChartAnchor s i)) ∧
      (W.card:ℝ) ≤ M.matrixBallConstant (M.bandRadius A)*(s:ℝ)^M.homogeneousDimension ∧
      ∀ p, M.productTilePoint side p ∈ M.bandNeighborhood A s n i → p ∈ W := by
  have ht : (1:ℝ) ≤ s := by exact_mod_cast Nat.succ_le_of_lt hs
  have ht' : (s:ℝ) = 2^n := by exact_mod_cast he
  let g := M.latticeReal (M.originChartAnchor s i)
  obtain ⟨W,hW,hc⟩ := M.matrixBall_window side ht (M.bandRadius_nonneg hA) g
  have hw (p) (hp : M.productTilePoint side p ∈ M.bandNeighborhood A s n i) : p ∈ W := by
    apply (hW p).mpr
    rw [ht']
    exact le_of_lt hp
  have hq : M.bandRepresentative side s i ⊆ W := fun p hp =>
    hw p (M.originChart_subset hA hs ht'.le i (M.bandRepresentative_mem side s i hp))
  refine ⟨W,⟨fun p hp => (hW p).mp (hq hp),fun p hp => (hW p).mp hp,?_⟩,hc,hw⟩
  have hc' := card_le_card hq
  rw [bandRepresentative_card] at hc'
  rw [one_mul]
  exact_mod_cast hc'

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- Integrating a varying family over an origin cube costs the constant
majorant for its representative. The family can vanish on part of the cube. -/
theorem band_cube_sum (J : Finset M.BandKey) (u : M.BandKey → ℝ)
    (hu : ∀ j ∈ J, 0 ≤ u j) (f : M.BandKey → (M.verticalIndices → ℝ) → ℝ)
    (hf : ∀ j ∈ J, ∀ ξ ∈ M.verticalOriginCube j.2.2, f j ξ ≤ u j) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ ξ, ∑ j ∈ J.filter (fun j => j.2.2 = M.originCubeIndex ξ), ENNReal.ofReal (f j ξ)) ≤
      ENNReal.ofReal (∑ j ∈ J, u j) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let w (m : M.Vertical (R := ℤ)) :=
    ∑ j ∈ J.filter (fun j => j.2.2 = m), ENNReal.ofReal (u j)
  refine (M.verticalOriginCube_bound _ w ?_).trans_eq ?_
  · intro m ξ hξ
    rw [M.originCubeIndex_eq ξ m hξ]
    refine sum_le_sum fun j hj => ENNReal.ofReal_le_ofReal (hf j (mem_filter.mp hj).1 ξ ?_)
    rwa [(mem_filter.mp hj).2]
  · rw [tsum_eq_sum (s := J.image (fun j => j.2.2)),ENNReal.ofReal_sum_of_nonneg hu]
    · exact sum_fiberwise_of_maps_to (s := J) (t := J.image fun j => j.2.2)
        (g := fun j => j.2.2) (fun j hj => mem_image_of_mem _ hj) (fun j => ENNReal.ofReal (u j))
    · intro m hm
      refine sum_eq_zero fun j hj => ?_
      exact (hm (mem_image.mpr ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2⟩)).elim

variable [M.AxisLaws]

set_option maxHeartbeats 1700000 in
theorem exceptional_moment {A α c : ℝ} (hA : M.productTileRadius ≤ A)
    (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) :
    ∃ C ≥ (0:ℝ), ∀ (side : ProductTileSide) {L N D : ℕ} {P : ℝ} (hL : 2 ≤ L),
    scale L N 0 ≤ D → ∀ (E : M.ExceptionalCharts A L N D P) (F : M.EntryKernel),
    M.entrySupported (M.matrixBox D) F → (∀ p, ‖F p‖ ≤ 1) → ∀ σ : ℝ,
    let t (j : M.BandKey) := scale L N j.1
    let U (j : M.BandKey) := M.bandNeighborhood A (t j) (E.n j.1) j.2
    ∃ w : M.BandKey → ℝ, (∀ j ∈ E.J, 0 ≤ w j) ∧
      (∀ j ∈ E.J, ∀ X : Finset M.MatrixEntry,
        (∀ p ∈ X, M.productTilePoint side p ∈ U j) →
        c*(t j:ℝ)^M.homogeneousDimension ≤ X.card →
        (M.entryMeanSquare X (M.truncateLevels side hL N F σ (j.1+1)))^α ≤ w j) ∧
      (∑ j ∈ E.J, (t j:ℝ)^M.homogeneousDimension * w j) ≤
        C*(P+1)*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨B,hB,hpack⟩ := M.band_packing hA
  let R := M.bandRadius A
  have hR := M.bandRadius_nonneg hA
  let K := M.matrixBallConstant R / c
  have hK : 0 ≤ K := div_nonneg (M.matrixBallConstant_nonneg hR) hc.le
  have hC := M.packedMassConstant_pos R 1 hα'
  refine ⟨K^α*M.packedMassConstant R 1 α*B,by positivity,?_⟩
  intro side L N D P hL hD E F hF hf σ t U
  have hs (j) : 0 < t j := truncationScale_pos hL N j.1
  choose! W hW hcard hmem using fun j hj => M.band_enlargement hA side (hs j)
    (E.size j hj) j.2
  let Q (j : M.BandKey) := M.bandRepresentative side (t j) j.2
  let g (j : M.BandKey) := M.latticeReal (M.originChartAnchor (t j) j.2)
  let V (j : M.BandKey) := M.truncateLevels side hL N F σ (j.1+1)
  let p (j) := M.entryMeanSquare (W j) (V j)
  have hp (j) : 0 ≤ p j := M.entryMeanSquare_nonneg _ _
  have hw (j) : 0 ≤ 1 + (p j)^α := add_nonneg zero_le_one (Real.rpow_nonneg (hp _) _)
  refine ⟨fun j => K^α*(1+(p j)^α),fun j _ => mul_nonneg (by positivity) (hw j),?_,?_⟩
  · intro j hj X hX hx
    have hvol : (↑(W j).card:ℝ) ≤ K*X.card := by
      refine (hcard j hj).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx hK))
      dsimp [K,R]
      field_simp
    have he := M.band_mass_le X (W j) (V j) (fun q hq => hmem j hj q (hX q hq)) hK hvol
    refine (Real.rpow_le_rpow (M.entryMeanSquare_nonneg _ _) he hα.le).trans ?_
    rw [Real.mul_rpow hK (hp j)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have h := M.packedMass side hL hD F hF hf σ E.J Prod.fst (fun _ => true) Q W g hR
      (mul_nonneg hB (add_nonneg E.marks.nonneg zero_le_one)) zero_lt_one hα hα'
      E.level (hpack side hL E) hW
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show 0 ≤ K^α by positivity)).trans_eq (by ring))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    change (t j:ℝ)^M.homogeneousDimension * (K^α*(1+(p j)^α)) ≤ K^α*((Q j).card*(1+(p j)^α))
    rw [show (Q j).card = (t j)^M.homogeneousDimension from M.bandRepresentative_card _ _ _,
      Nat.cast_pow]
    exact le_of_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- The three finite sets may depend on the origin within its cube. -/
structure BandTraceWindow where
  X : Finset M.IncidenceRow
  Y : Finset M.IncidenceRow
  Z : Finset ℤ
  T : Matrix X Y ℂ
  D : EuclideanSpace ℂ Z →ₗ[ℂ] EuclideanSpace ℂ Z

namespace BandTraceWindow

variable {M} (W : M.BandTraceWindow)

def cost (P S : M.EntryKernel) : ℝ :=
  let L := bandProbabilityMap (entryMatrix W.X W.Z P)
  let R := bandProbabilityMap (entryMatrix W.Y W.Z S)
  ‖LinearMap.trace ℂ (EuclideanSpace ℂ W.Z) (L.adjoint ∘ₗ W.T.toEuclideanLin ∘ₗ R ∘ₗ W.D)‖

structure Bounds (P S : M.EntryKernel) (p C K σ : ℝ) : Prop where
  contraction : ‖W.D.toContinuousLinearMap‖ ≤ 1
  schatten : singularPower p W.T.toEuclideanLin ≤ K
  op : tileProbabilityNorm (entryMatrix W.X W.Z P) +
    tileProbabilityNorm (entryMatrix W.Y W.Z S) ≤ C*σ

structure Near (U : Set (M.Point ℤ)) (v : ℝ) : Prop where
  left : ∀ q ∈ W.X ×ˢ W.Z, M.productTilePoint .P q ∈ U
  right : ∀ q ∈ W.Y ×ˢ W.Z, M.productTilePoint .S q ∈ U
  volP : v ≤ ((W.X ×ˢ W.Z).card:ℝ)
  volS : v ≤ ((W.Y ×ˢ W.Z).card:ℝ)

theorem cost_le {p C K σ : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    {P S : M.EntryKernel} (h : W.Bounds P S p C K σ) :
    W.cost P S ≤ bandTraceFactor p C K σ *
      ((M.entryMeanSquare (W.X ×ˢ W.Z) P)^(1-p⁻¹) +
        (M.entryMeanSquare (W.Y ×ˢ W.Z) S)^(1-p⁻¹)) := by
  rw [← M.band_hs_mass,← M.band_hs_mass]
  exact band_trace_bound hp hK hσ _ _ _ _ h.contraction h.schatten h.op

end BandTraceWindow

variable [M.AxisLaws]

set_option maxHeartbeats 2500000 in
/-- The union of the exceptional families is handled with their combined
mark budget. The coefficient is independent of the threshold, the lists and
the number of levels. -/
theorem exceptional_trace {A c p : ℝ} (hA : M.productTileRadius ≤ A) (hc : 0 < c) (hp : 1 < p) :
    ∃ B ≥ (0:ℝ), ∀ {L N D : ℕ} {P C K σ : ℝ} (hL : 2 ≤ L),
      scale L N 0 ≤ D → 0 ≤ K → 0 ≤ σ →
      ∀ (E : M.ExceptionalCharts A L N D P) (F G : M.EntryKernel),
      M.entrySupported (M.matrixBox D) F → (∀ q, ‖F q‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ q, ‖G q‖ ≤ 1) →
      let t (j : M.BandKey) := scale L N j.1
      let U (j : M.BandKey) := M.bandNeighborhood A (t j) (E.n j.1) j.2
      let L₁ (j : M.BandKey) := M.truncateLevels .P hL N F σ (j.1+1)
      let L₂ (j : M.BandKey) := M.truncateLevels .S hL N G σ (j.1+1)
      ∀ W : M.BandKey → (M.verticalIndices → ℝ) → M.BandTraceWindow,
      (∀ j ∈ E.J, ∀ ξ ∈ M.verticalOriginCube j.2.2,
        (W j ξ).Near (U j) (c*(t j:ℝ)^M.homogeneousDimension) ∧
        (W j ξ).Bounds (L₁ j) (L₂ j) p C K σ) →
      letI := M.finiteIndex
      letI : Fintype M.verticalIndices := Fintype.ofFinite _
      (∫⁻ ξ, ∑ j ∈ E.J.filter (fun j => j.2.2 = M.originCubeIndex ξ),
        ENNReal.ofReal ((t j:ℝ)^M.homogeneousDimension * (W j ξ).cost (L₁ j) (L₂ j))) ≤
      ENNReal.ofReal (B * (P+1) * bandTraceFactor p C K σ * (D:ℝ)^M.homogeneousDimension) := by
  have hp' := zero_lt_one.trans hp
  have hα : 0 < 1-p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hα' : 1-p⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr hp')
  obtain ⟨B,hB,h⟩ := M.exceptional_moment hA hα hα' hc
  refine ⟨2*B,by positivity,?_⟩
  intro L N D P C K σ hL hD hK hσ E F G hF hf hG hg t U L₁ L₂ W hw
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  obtain ⟨u,hu,hu',hs⟩ := h .P hL hD E F hF hf σ
  obtain ⟨v,hv,hv',ht⟩ := h .S hL hD E G hG hg σ
  let R := bandTraceFactor p C K σ
  have hR : 0 ≤ R := bandTraceFactor_nonneg hK hσ
  let w (j : M.BandKey) := (t j:ℝ)^M.homogeneousDimension * (R * (u j + v j))
  have hw' (j) (hj : j ∈ E.J) : 0 ≤ w j :=
    mul_nonneg (by positivity) (mul_nonneg hR (add_nonneg (hu j hj) (hv j hj)))
  refine (M.band_cube_sum E.J w hw' _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro j hj ξ hξ
    obtain ⟨hz,hb⟩ := hw j hj ξ hξ
    exact mul_le_mul_of_nonneg_left (((W j ξ).cost_le hp hK hσ hb).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hu' j hj _ hz.left hz.volP)
        (hv' j hj _ hz.right hz.volS)) hR)) (by positivity)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add hs ht) hR).trans_eq ?_)
    · rw [← sum_add_distrib,mul_sum]
      exact sum_le_sum fun j _ => le_of_eq (by dsimp [w,t]; ring)
    · unfold R
      ring

end NilpotentActions.GradedModel
end

section
open Finset
namespace NilpotentActions

def shortLevels (L N K C Q e : ℕ) : Finset ℕ :=
  (range K).filter fun k => scale L N k < C*Q^e

def shortLevelCount (C Q e : ℕ) := Nat.log 2 C + 1 + (Nat.log 2 Q + 1)*e

theorem shortLevels_card {L N K : ℕ} (hL : 2 ≤ L) (hK : K ≤ N+1) (C Q e : ℕ) :
    (shortLevels L N K C Q e).card ≤ shortLevelCount C Q e := by
  have hpow : C*Q^e ≤ 2^shortLevelCount C Q e := by
    unfold shortLevelCount
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C).le
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q).le e)
  rw [← card_range (shortLevelCount C Q e)]
  refine card_le_card_of_injOn (fun k => N+1-k) ?_ ?_
  · intro k hk
    have h := (mem_filter.mp hk).2
    have ht := (Nat.pow_le_pow_left hL (N+1-k)).trans_lt (h.trans_le hpow)
    exact mem_range.mpr (lt_of_not_ge fun hc =>
      ht.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hc))
  · intro i hi j hj he
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change N+1-i = N+1-j at he
    omega

theorem shortLevelCount_poly (C Q e : ℕ) :
    shortLevelCount C Q e ≤ Nat.log 2 C + 1 + (Q+1)*e :=
  Nat.add_le_add_left (Nat.mul_le_mul_right e (Nat.succ_le_succ (Nat.log_le_self _ _))) _

/-- The retained levels form a prefix, including the cases of no short
levels or no retained levels. -/
theorem longLevels_prefix {L : ℕ} (hL : 2 ≤ L) (N K C Q e : ℕ) :
    ∃ b ≤ K, (range K).filter (fun k => C*Q^e ≤ scale L N k) = range b ∧
      shortLevels L N K C Q e = Ico b K := by
  let S := shortLevels L N K C Q e
  have hs (k) : k ∈ S ↔ k < K ∧ scale L N k < C*Q^e := by simp [S,shortLevels]
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨K,le_rfl,?_,by rw [show shortLevels L N K C Q e = ∅ from h,Ico_self]⟩
    ext k
    rw [mem_filter]
    exact and_iff_left_of_imp fun hk => le_of_not_gt fun hlt =>
      notMem_empty k (h ▸ (hs k).mpr ⟨mem_range.mp hk,hlt⟩)
  · let b := S.min' h
    have hb : b ∈ S := S.min'_mem h
    have hbk := ((hs b).mp hb).1
    have hlt := ((hs b).mp hb).2
    have hu (k) (hk : k < K) : scale L N k < C*Q^e ↔ b ≤ k := by
      refine ⟨fun he => S.min'_le k ((hs k).mpr ⟨hk,he⟩),fun he => ?_⟩
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (show 0 < L by omega)
        (show N+1-k ≤ N+1-b by omega)) hlt
    refine ⟨b,hbk.le,?_,?_⟩
    · ext k
      rw [mem_filter,mem_range,mem_range]
      by_cases hk : k < K
      · rw [← not_lt,hu k hk,not_le,and_iff_right hk]
      · omega
    · ext k
      rw [hs,mem_Ico]
      by_cases hk : k < K
      · rw [hu k hk,and_comm]
      · omega

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

theorem short_mass_power {x p : ℝ} (hx : 0 ≤ x) (hp : 1 < p) :
    x^(1-p⁻¹) ≤ 1+x := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le))).trans
      (le_add_of_nonneg_right hx)
  · have hp' := zero_lt_one.trans hp
    exact (Real.rpow_le_rpow_of_exponent_le h (sub_le_self 1 (inv_pos.mpr hp').le)).trans
      (by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)

theorem short_matrix_hs {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
    (P : Matrix X Z ℂ) : hilbertSchmidtNorm P.toEuclideanLin ^ 2 = matrixHSsq P := by
  rw [band_hs_basis _ (EuclideanSpace.basisFun Z ℂ),matrixHSsq_eq_sum_column_norms]
  simp only [EuclideanSpace.basisFun_apply]

theorem short_sum_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f w g : Ω → ℝ) {R V U : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hw : ∀ ξ, 0 ≤ w ξ) (hg : ∀ ξ, 0 ≤ g ξ)
    (h : ∀ ξ, f ξ ≤ R*(2*w ξ + g ξ)) (hi : Integrable g μ)
    (hv : (∫⁻ ξ, ENNReal.ofReal (w ξ) ∂μ) ≤ ENNReal.ofReal V)
    (hu : (∫ ξ, g ξ ∂μ) ≤ U) :
    (∫⁻ ξ, ENNReal.ofReal (f ξ) ∂μ) ≤ ENNReal.ofReal (R*(2*V+U)) := by
  have hU := (integral_nonneg hg).trans hu
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have hb (ξ) : ENNReal.ofReal (f ξ) ≤ ENNReal.ofReal R *
      (ENNReal.ofReal 2 * ENNReal.ofReal (w ξ) + ENNReal.ofReal (g ξ)) := by
    rw [← ENNReal.ofReal_mul h₂,← ENNReal.ofReal_add (mul_nonneg h₂ (hw ξ)) (hg ξ),
      ← ENNReal.ofReal_mul hR]
    exact ENNReal.ofReal_le_ofReal (h ξ)
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right' _ hi.aemeasurable.ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hg),
    ENNReal.ofReal_mul hR,ENNReal.ofReal_add (mul_nonneg h₂ hV) hU,ENNReal.ofReal_mul h₂]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv bot_le)
    (ENNReal.ofReal_le_ofReal hu)) bot_le

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

structure ShortLevel (B t : ℕ) where
  γ : Origins
  H : Finset Triple
  k : ℕ
  q : ℤ
  fixed : ∀ h ∈ H, h.1 = k
  plane : ∀ h ∈ H, h.2.1+h.2.2.1+h.2.2.2 = q
  V : Triple → Finset M.SampleVertical
  W : Triple → Finset M.SampleVertical
  P : M.SampleKernel
  S : M.SampleKernel
  active : M.CutoffVertical → Finset Triple
  sub : ∀ ξ, active ξ ⊆ H
  reps : Finset M.OriginChartIndex
  rep : ∀ ξ, ∀ h ∈ active ξ, ((h.2.1,h.2.2.1),M.originCubeIndex ξ) ∈ reps
  T : ∀ h : Triple, M.CutoffVertical → Matrix (Fin t × ↥(V h)) (Fin t × ↥(W h)) ℂ
  E : Triple → M.CutoffVertical → EuclideanSpace ℂ (Fin t) →ₗ[ℂ] EuclideanSpace ℂ (Fin t)
  center : M.Point ℝ

namespace ShortLevel

variable {M} {B t : ℕ} (G : M.ShortLevel B t)

def left (j : Triple) (ξ : M.CutoffVertical) :=
  M.windowMatrix true B (grid G.γ t j) t ξ G.P (G.V j)

def right (j : Triple) (ξ : M.CutoffVertical) :=
  M.windowMatrix false B (grid G.γ t j) t ξ G.S (G.W j)

def energy (j : Triple) (ξ : M.CutoffVertical) :=
  matrixHSsq (G.left j ξ) + matrixHSsq (G.right j ξ)

theorem energy_nonneg (j : Triple) (ξ : M.CutoffVertical) : 0 ≤ G.energy j ξ :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

def cost (j : Triple) (ξ : M.CutoffVertical) :=
  ‖LinearMap.trace ℂ (EuclideanSpace ℂ (Fin t))
    ((G.left j ξ).toEuclideanLin.adjoint ∘ₗ (G.T j ξ).toEuclideanLin ∘ₗ
      (G.right j ξ).toEuclideanLin ∘ₗ (G.E j ξ))‖

def total (ξ : M.CutoffVertical) : ℝ := ∑ j ∈ G.active ξ, (t:ℝ)^M.homogeneousDimension * G.cost j ξ

def mass (ξ : M.CutoffVertical) : ℝ := ∑ j ∈ G.H, (t:ℝ)^M.homogeneousDimension * G.energy j ξ

def weight (ξ : M.CutoffVertical) : ℝ :=
  ∑ _i ∈ G.reps.filter (fun i => i.2 = M.originCubeIndex ξ), (t:ℝ)^M.homogeneousDimension

theorem mass_nonneg (ξ) : 0 ≤ G.mass ξ :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (G.energy_nonneg j ξ)

theorem weight_nonneg (ξ) : 0 ≤ G.weight ξ :=
  sum_nonneg fun _ _ => by positivity

theorem active_le (ξ) :
    ∑ _j ∈ G.active ξ, (t:ℝ)^M.homogeneousDimension ≤ G.weight ξ := by
  let f (h : Triple) : M.OriginChartIndex := ((h.2.1,h.2.2.1),M.originCubeIndex ξ)
  have hc : (G.active ξ).card ≤ (G.reps.filter (fun i => i.2 = M.originCubeIndex ξ)).card := by
    refine card_le_card_of_injOn f (fun h hh => mem_filter.mpr ⟨G.rep ξ h hh,rfl⟩) ?_
    intro i hi j hj he
    have hi' := G.sub ξ hi
    have hj' := G.sub ξ hj
    have hk := (G.fixed i hi').trans (G.fixed j hj').symm
    have h := (G.plane i hi').trans (G.plane j hj').symm
    have hx : i.2.1 = j.2.1 := congrArg (fun x => x.1.1) he
    have hy : i.2.2.1 = j.2.2.1 := congrArg (fun x => x.1.2) he
    exact Prod.ext hk (Prod.ext hx (Prod.ext hy (by omega)))
  rw [weight,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

structure Bounds (p C K σ A D U : ℝ) : Prop where
  support : ∀ i ∈ G.reps, ∃ y, M.gaugeDist y G.center ≤ A*D ∧
    ∀ z ∈ M.originChart t i, M.gaugeDist (M.latticeReal z) y ≤ A*D
  kernelP : ∀ X, M.physicalWindowEnergy G.P X ≤ U
  kernelS : ∀ X, M.physicalWindowEnergy G.S X ≤ U
  contraction : ∀ ξ, ∀ j ∈ G.active ξ, ‖(G.E j ξ).toContinuousLinearMap‖ ≤ 1
  schatten : ∀ ξ, ∀ j ∈ G.active ξ, singularPower p (G.T j ξ).toEuclideanLin ≤ K
  op : ∀ ξ, ∀ j ∈ G.active ξ,
    tileCountingNorm (G.left j ξ) + tileCountingNorm (G.right j ξ) ≤ C*σ

variable {p C K σ A D U : ℝ}

set_option maxHeartbeats 1200000 in
theorem total_le (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (h : G.Bounds p C K σ A D U) (ξ : M.CutoffVertical) :
    G.total ξ ≤ bandTraceFactor p C K σ * (2*G.weight ξ + G.mass ξ) := by
  let R := bandTraceFactor p C K σ
  have hR := bandTraceFactor_nonneg (p := p) (C := C) hK hσ
  have hu (j) (hj : j ∈ G.active ξ) : G.cost j ξ ≤ R * (2 + G.energy j ξ) := by
    have ht := band_trace_bound hp hK hσ (G.left j ξ).toEuclideanLin
      (G.T j ξ).toEuclideanLin (G.right j ξ).toEuclideanLin (G.E j ξ)
      (h.contraction ξ j hj) (h.schatten ξ j hj) (C := C) (h.op ξ j hj)
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hR)
    refine (add_le_add (short_mass_power (sq_nonneg _) hp)
      (short_mass_power (sq_nonneg _) hp)).trans_eq ?_
    rw [short_matrix_hs,short_matrix_hs,energy]
    ring
  let v := (t:ℝ)^M.homogeneousDimension
  have hv : 0 ≤ v := by positivity
  have hm : ∑ j ∈ G.active ξ, v*G.energy j ξ ≤ G.mass ξ :=
    sum_le_sum_of_subset_of_nonneg (G.sub ξ) (fun j _ _ => mul_nonneg hv (G.energy_nonneg j ξ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (G.active_le ξ) (by norm_num : (0:ℝ) ≤ 2)) hm) hR)
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact (mul_le_mul_of_nonneg_left (hu j hj) hv).trans_eq (by dsimp [R,v]; ring)

variable [M.AxisLaws]

theorem mass_integral (hB : 0 < B) (ht : 0 < t) (h : G.Bounds p C K σ A D U) :
    letI := M.finiteIndex
    Integrable G.mass volume ∧ (∫ ξ, G.mass ξ) ≤ U+U := by
  let _ := M.finiteIndex
  have hi (j) : Integrable (fun ξ => (t:ℝ)^M.homogeneousDimension * G.energy j ξ) volume :=
    (((M.windowMass_integral hB true (grid G.γ t j) t G.P (G.V j)).1.add
      (M.windowMass_integral hB false (grid G.γ t j) t G.S (G.W j)).1)).const_mul _
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  unfold mass
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_const_mul]
  exact M.window_level hB G.γ ht G.H G.fixed G.plane G.V G.W G.P G.S h.kernelP h.kernelS

def costIntegral : ℝ≥0∞ :=
  letI := M.finiteIndex
  ∫⁻ ξ, ENNReal.ofReal (G.total ξ)

set_option maxHeartbeats 1300000 in
theorem costIntegral_le (hB : 0 < B) (ht : 0 < t) (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hA : 0 ≤ A) (hD : 1 ≤ D) (h : G.Bounds p C K σ A D U) :
    G.costIntegral ≤ ENNReal.ofReal (bandTraceFactor p C K σ *
      (2*(M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension) + (U+U))) := by
  let _ := M.finiteIndex
  let f : Fintype M.verticalIndices := inferInstance
  let μ (i : Fintype M.verticalIndices) : Measure M.CutoffVertical :=
    letI := i
    volume
  obtain ⟨hi,hm⟩ := G.mass_integral hB ht h
  have hR := bandTraceFactor_nonneg (p := p) (C := C) hK hσ
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hc := M.matrixBallConstant_nonneg (mul_nonneg hG (add_nonneg hA hA))
  let V := M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have hw : (∫⁻ ξ, M.originFamilyWeight t G.reps ξ ∂μ (Fintype.ofFinite _)) ≤
      ENNReal.ofReal V := M.originFamily_level ht G.reps hA hD G.center h.support
  rw [show Fintype.ofFinite M.verticalIndices = f by exact Subsingleton.elim _ _] at hw
  have he (ξ) : ENNReal.ofReal (G.weight ξ) = M.originFamilyWeight t G.reps ξ := by
    unfold weight originFamilyWeight
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp only [ENNReal.ofReal_pow (by positivity : 0 ≤ (t:ℝ)),ENNReal.ofReal_natCast]
  refine short_sum_integral volume G.total G.weight G.mass hR hv G.weight_nonneg
    G.mass_nonneg (G.total_le hp hK hσ h) hi ?_ hm
  simp_rw [he]
  exact hw

end ShortLevel
end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- Only levels strictly below the integer cutoff contribute. On each level
the two physical energy budgets may use the same upper bound U Dᵠ. -/
theorem short_trace {L N n B : ℕ} (hL : 2 ≤ L) (hn : n ≤ N+1) (hB : 0 < B)
    (C₀ Q e : ℕ) {p C K σ A D U : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hA : 0 ≤ A) (hD : 1 ≤ D) (hU : 0 ≤ U)
    (G : ∀ k, M.ShortLevel B (scale L N k))
    (h : ∀ k ∈ shortLevels L N n C₀ Q e,
      (G k).Bounds p C K σ A D (U*D^M.homogeneousDimension)) :
    ∑ k ∈ shortLevels L N n C₀ Q e, (G k).costIntegral ≤
      ENNReal.ofReal ((shortLevelCount C₀ Q e:ℝ) *
        (2*(M.matrixBallConstant (M.gaugeConstant*(A+A))+U)) *
        bandTraceFactor p C K σ * D^M.homogeneousDimension) := by
  let R := bandTraceFactor p C K σ
  let H := M.matrixBallConstant (M.gaugeConstant*(A+A))
  let V := D^M.homogeneousDimension
  have hR : 0 ≤ R := bandTraceFactor_nonneg hK hσ
  have hH : 0 ≤ H := M.matrixBallConstant_nonneg
    (mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant) (add_nonneg hA hA))
  have hV : 0 ≤ V := by positivity
  let J := shortLevels L N n C₀ Q e
  have hc : (J.card:ℝ) ≤ shortLevelCount C₀ Q e :=
    Nat.cast_le.mpr (shortLevels_card hL hn C₀ Q e)
  refine (sum_le_sum fun k hk => (G k).costIntegral_le hB (truncationScale_pos hL N k)
    hp hK hσ hA hD (h k hk)).trans ?_
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change (J.card:ℝ)*(R*(2*(H*V)+(U*V+U*V))) ≤ (shortLevelCount C₀ Q e:ℝ)*(2*(H+U))*R*V
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ R*(2*(H*V)+(U*V+U*V)))).trans_eq
    (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Y Ω : Type*}

theorem lineFactor_first (A : List ((X → ℂ) × (Y → ℂ))) (i : ℕ) (x : X) (y : Y) :
    reportedFieldFactor ⟨i,false,false⟩ A x y = (bandPair A i).1 x ∧
    reportedFieldFactor ⟨i,false,true⟩ A x y = star ((bandPair A i).1 x) := by
  unfold reportedFieldFactor bandPair
  cases A[i]? <;> simp

theorem lineFactor_second (A : List ((X → ℂ) × (Y → ℂ))) (i : ℕ) (x : X) (y : Y) :
    reportedFieldFactor ⟨i,true,false⟩ A x y = (bandPair A i).2 y ∧
    reportedFieldFactor ⟨i,true,true⟩ A x y = star ((bandPair A i).2 y) := by
  unfold reportedFieldFactor bandPair
  cases A[i]? <;> simp

/-- The true branch evaluates H gᵢ χ on y-lines, the false branch evaluates
the conjugate of H times fᵢ χ on x-lines. A single character is used at all levels. -/
def lineTerms (first : Bool) (r i : ℕ) (χ : Ω → ℂ) : List (ReportedFieldTerm Ω) :=
  List.ofFn fun l : Fin r => (χ,[⟨l,false,!first⟩,⟨l,true,!first⟩,⟨i,first,first⟩])

theorem lineTerms_eq {r : ℕ} (first : Bool) (i : ℕ) (χ : Ω → ℂ)
    (A : List ((X → ℂ) × (Y → ℂ))) (ha : A.length ≤ r) (x : X) (y : Y) (e : Ω) :
    let H := (A.map fun f => f.1 x * f.2 y).sum
    reportedField (lineTerms first r i χ) A x y e =
      if first then H * star ((bandPair A i).2 y) * χ e else
        star H * (bandPair A i).1 x * χ e := by
  intro H
  dsimp only [H]
  rw [bandPair_sum ha,reportedField,lineTerms]
  erw [List.map_ofFn,List.sum_ofFn]
  cases first
  · simp only [Bool.false_eq_true,ite_false,Bool.not_false,Function.comp,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,lineFactor_first,lineFactor_second,star_sum,sum_mul]
    exact sum_congr rfl fun j _ => by rw [star_mul]; ring
  · simp only [ite_true,Bool.not_true,Function.comp,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,lineFactor_first,lineFactor_second,sum_mul]
    exact sum_congr rfl fun j _ => by ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def lineRow (first : Bool) (e : M.Point ℤ) : M.IncidenceRow :=
  if first then M.incidenceRowY e else M.incidenceRowX e

def lineField (first : Bool) (i : ℕ) (χ : M.IncidenceRow → ℂ)
    (L : M.Point ℤ → M.BandList) (e : M.Point ℤ) : ℂ :=
  if first then M.bandKernel L e * star ((bandPair (L e) i).2 (M.incidenceRowY e)) *
    χ (M.incidenceRowY e) else star (M.bandKernel L e) * (bandPair (L e) i).1 (M.incidenceRowX e) *
      χ (M.incidenceRowX e)

theorem lineField_eq {r : ℕ} (first : Bool) (i : ℕ) (χ : M.IncidenceRow → ℂ)
    (L : M.Point ℤ → M.BandList) (e : M.Point ℤ) (hl : (L e).length ≤ r) :
    reportedField (lineTerms first r i (χ ∘ M.lineRow first)) (L e)
      (M.incidenceRowX e) (M.incidenceRowY e) e = M.lineField first i χ L e := by
  rw [lineTerms_eq _ _ _ _ hl]
  cases first <;> rfl

set_option maxHeartbeats 1150000 in
theorem line_fields (first : Bool) (i : ℕ) (χ : M.IncidenceRow → ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (points : Finset (M.Point ℤ)) (roots : Bool → Finset (M.Point ℤ))
    (hRoots : ∀ b, roots b ⊆ points)
    (mark : Bool → ℕ → Finset (M.Point ℤ)) (hMark : ∀ b k, mark b k ⊆ points)
    (L : Bool → ℕ → M.Point ℤ → M.BandList) (n : ℕ) (r : Bool → ℕ)
    (hL : ∀ b k e, bandListBound (r b) (L b k e))
    (hOutside : ∀ b k e, e ∉ roots b → L b k e = [])
    (hChange : ∀ b k e, e ∉ mark b k → L b (k+1) e = L b k e)
    (V W : Bool → ℝ) (hV : ∀ b, ((roots b).card : ℝ) ≤ V b)
    (hW : ∀ b, (∑ k ∈ range n, ((mark b k).card:ℝ)) ≤ W b) :
    let R := r false + r true
    let H k e := subtractReportedLists (L false k e) (L true k e)
    let h k := M.lineField first i χ (H k)
    (∀ k e, ‖h k e‖ ≤ R) ∧ (∀ k e, e ∉ points → h k e = 0) ∧
      ∀ j, (∑ e ∈ points, ‖h j e‖^2) +
        (∑ k ∈ range n, ∑ e ∈ points, ‖h (k+1) e - h k e‖) ≤
      (R:ℝ)^2*(V false+V true)+2*R*(W false+W true) := by
  intro R H h
  let D := lineTerms first R i (χ ∘ M.lineRow first)
  have hd : D.length = R := List.length_ofFn
  have hu (e) (p) (hp : p ∈ D) : ‖p.1 e‖ ≤ 1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact (hχ _).le
  have hz (e) : reportedField D [] (M.incidenceRowX e) (M.incidenceRowY e) e = 0 := by
    rw [lineTerms_eq first i _ _ (by simp : ([] : M.BandList).length ≤ R)]
    simp
  have hh (k e) : bandListBound R (H k e) := bandList_sub (hL false k e) (hL true k e)
  have he (k e) := M.lineField_eq first i χ (H k) e (hh k e).1
  refine ⟨?_,?_,?_⟩
  · intro k e
    change ‖M.lineField first i χ (H k) e‖ ≤ _
    rw [← he]
    exact (reportedField_norm D _ _ _ e (hh k e).2 (hu e)).trans_eq (by rw [hd,mul_one])
  · intro k e he'
    have h₀ : H k e = [] := by
      unfold H
      rw [hOutside false k e (fun hr => he' (hRoots _ hr)),
        hOutside true k e (fun hr => he' (hRoots _ hr))]
      rfl
    change M.lineField first i χ (H k) e = 0
    rw [← he,h₀]
    exact hz e
  · intro j
    have hc (S : Finset (M.Point ℤ)) : finiteMass (fun _ => 1) S = S.card := by
      simp [finiteMass]
    have ht := differenceListFieldVariation (fun _ => 1) (fun _ => zero_le_one) points roots hRoots
      mark hMark M.incidenceRowX M.incidenceRowY D L n zero_le_one
      (fun e _ => hu e) (fun b k e => (hL b k e).2) hOutside hChange hz V W
      (fun b => (hc _).trans_le (hV b)) (fun b => by simpa only [hc] using hW b) j
    have he' (k e) : reportedField D (H k e) (M.incidenceRowX e) (M.incidenceRowY e) e =
        h k e := he k e
    simp only [hd,mul_one,one_mul] at ht
    simp_rw [← he']
    exact ht

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

theorem line_adjoint_entries {X Y U I : Type*} [Fintype X] {V W : Finset U}
    (κ : X → Y → Equiv.Perm U) (k : X → Y → ↥V → ↥W)
    (hk : ∀ x y u, (k x y u).val = κ x y u.val) (t : ℝ) (J : X → Y → U → ℂ)
    (F : X → U → I → ℂ) (hs : ∀ x y u, J x y u ≠ 0 → u ∈ V) (y : Y) (v : W) (i : I) :
    ((finiteIncidenceEntries k t (fun x y u => J x y u.val))ᴴ *
      (Matrix.of fun (p : X × V) i => F p.1 p.2.val i)) (y,v) i =
      ∑ x, star (J x y ((κ x y).symm v.val)/(t:ℂ)) * F x ((κ x y).symm v.val) i := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  let a := (κ x y).symm v.val
  have he (u : V) : k x y u = v ↔ u.val = a := by
    rw [← Subtype.val_inj,hk]
    exact (κ x y).eq_symm_apply.symm
  simp only [Matrix.conjTranspose_apply,finiteIncidenceEntries,he,Matrix.of_apply]
  by_cases ha : a ∈ V
  · rw [sum_eq_single_of_mem (⟨a,ha⟩ : V) (mem_univ _)]
    · simp [a]
    · intro z _ hz
      have hn : z.val ≠ a := fun h => hz (Subtype.ext h)
      simp [hn]
  · have hz : J x y a = 0 := by_contra fun hn => ha (hs x y a hn)
    change _ = star (J x y a/(t:ℂ)) * F x a i
    rw [hz,zero_div,star_zero,zero_mul]
    refine sum_eq_zero fun u _ => ?_
    have hn : u.val ≠ a := fun h => ha (h ▸ u.property)
    simp [hn]

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The change between the two systems of physical edge coordinates is
a permutation in the vertical variable for each pair (x,y). -/
def lineChange : (ℤ × ℤ) × M.SampleVertical ≃ (ℤ × ℤ) × M.SampleVertical where
  toFun e := (e.1,(M.verticalShift e.1).symm e.2)
  invFun e := (e.1,M.verticalShift e.1 e.2)
  left_inv e := by simp
  right_inv e := by simp

omit [M.AxisLaws] in
theorem lineChange_sum {A : Type*} [AddCommMonoid A]
    (E : Finset ((ℤ × ℤ) × M.SampleVertical)) (h : M.Point ℤ → A) :
    ∑ e ∈ E, h (M.rowXY e) = ∑ p ∈ E.map M.lineChange.toEmbedding, h (M.rowYX p) := by
  rw [sum_map]
  refine sum_congr rfl ?_
  rintro ⟨⟨x,y⟩,v⟩ _
  change h (M.rowXY ((x,y),v)) = h (M.rowYX ((x,y),(M.verticalShift (x,y)).symm v))
  rw [← M.edge_switch_integer,Equiv.apply_symm_apply]

variable {I : Type*}

def lineDesign (b : ℤ) (t : ℕ) (V : Finset M.SampleVertical)
    (F : M.IncidenceRow → I → ℂ) : Matrix (Fin t × V) I ℂ :=
  Matrix.of fun p i => F (b+p.1.val,p.2.val) i

set_option maxHeartbeats 1000000 in
theorem line_adjoint_apply {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    (t : ℕ) (ξ : M.CutoffVertical) (H : M.SampleKernel) (V : Finset M.SampleVertical)
    (F : M.IncidenceRow → I → ℂ) (i : I)
    (hs : ∀ x y : Fin t, ∀ u, M.windowEdgeWeight a t ξ x y u ≠ 0 → u ∈ V)
    (j : Fin t) (v : M.geometry.incidenceOutputWindow V t a) :
    ((M.windowEntries a t ξ H V)ᴴ * M.lineDesign a.1 t V F) (j,v) i =
      (t:ℂ)⁻¹ * ∑ l : Fin t,
        let x := a.1+l.val
        let y := a.2.1+j.val
        let u := (M.verticalShift (x,y)).symm v.val
        (M.incidenceLine false ((j.val:ℝ)/t) (M.windowVertical false a t ξ (y,v.val))
          ((l.val:ℝ)/t):ℂ) * (star (H x y u) * F (x,u) i) := by
  let J (x y : Fin t) (u) := H (a.1+x.val) (a.2.1+y.val) u * (M.windowEdgeWeight a t ξ x y u:ℂ)
  let k (x y : Fin t) := M.verticalShift (a.1+x.val,a.2.1+y.val)
  have h := line_adjoint_entries k (M.geometry.incidenceWindowMap V t a) (fun _ _ _ => rfl)
    t J (fun x u => F (a.1+x.val,u)) (fun x y u h => hs x y u
      (fun he => h (by simp [J,he]))) j v i
  refine h.trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  dsimp only [J,k]
  rw [← M.restrictedEdgeWeight_inverse hB, M.restrictedEdgeWeight_eq hB]
  simp only [div_eq_mul_inv,star_mul,star_inv₀,
    show ∀ r : ℝ, star (r:ℂ) = (r:ℂ) from Complex.conj_ofReal,Complex.ofReal_natCast,star_natCast]
  ring

omit [M.AxisLaws] in
theorem line_apply [Fintype I] (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (H : M.SampleKernel)
    (V : Finset M.SampleVertical) (G : M.IncidenceRow → I → ℂ) (i : I) (l : Fin t) (u : V) :
    (M.windowEntries a t ξ H V * M.lineDesign a.2.1 t (M.geometry.incidenceOutputWindow V t a) G)
      (l,u) i =
      (t:ℂ)⁻¹ * ∑ j : Fin t,
        let x := a.1+l.val
        let y := a.2.1+j.val
        let v := M.verticalShift (x,y) u.val
        (M.incidenceLine true ((l.val:ℝ)/t) (M.windowVertical true a t ξ (x,u.val))
          ((j.val:ℝ)/t):ℂ) * (H x y u.val * G (y,v) i) := by
  rw [windowEntries,finiteIncidenceEntries_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change (H _ _ u.val * (M.windowEdgeWeight a t ξ l j u.val:ℂ) / ((t:ℝ):ℂ)) *
    G (a.2.1+j.val,M.verticalShift (a.1+l.val,a.2.1+j.val) u.val) i = _
  simp only [incidenceLine,ite_true,windowEdgeWeight,Complex.ofReal_natCast]
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def lineKernel (L : M.Point ℤ → M.BandList) : M.SampleKernel :=
  fun x y u => M.bandKernel L (M.rowYX ((x,y),u))

def lineGood (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (L : M.Point ℤ → M.BandList)
    (D : M.BandList) : Prop :=
  ∀ x y : Fin t, ∀ u, M.windowEdgeWeight a t ξ x y u ≠ 0 →
    L (M.rowYX ((a.1+x.val,a.2.1+y.val),u)) = D

theorem lineRow_first (x y : ℤ) (u : M.SampleVertical) :
    M.incidenceRowX (M.rowYX ((x,y),u)) = (x,u) := by
  change ((M.rowYX.symm (M.rowYX ((x,y),u))).1.1,(M.rowYX.symm (M.rowYX ((x,y),u))).2) = _
  rw [Equiv.symm_apply_apply]

theorem lineRow_second (x y : ℤ) (u : M.SampleVertical) :
    M.incidenceRowY (M.rowYX ((x,y),u)) = (y,M.verticalShift (x,y) u) := by
  rw [← M.edge_switch_integer]
  let v := M.verticalShift (x,y) u
  change ((M.rowXY.symm (M.rowXY ((x,y),v))).1.2,(M.rowXY.symm (M.rowXY ((x,y),v))).2) = _
  rw [Equiv.symm_apply_apply]

variable [M.AxisLaws]

set_option maxHeartbeats 1400000 in
/-- For each exposed second row a column of T* L_F is an x-average of
the global field in XY coordinates. The common row normalization is ρ. -/
theorem line_fields_adjoint {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    (t : ℕ) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical)
    (L : M.Point ℤ → M.BandList) (D : M.BandList) (hg : M.lineGood a t ξ L D)
    (hs : ∀ x y : Fin t, ∀ u, M.windowEdgeWeight a t ξ x y u ≠ 0 → u ∈ V)
    {n : ℕ} (i : Fin n) (χ : M.IncidenceRow → ℂ) (ρ : ℂ)
    (j : Fin t) (v : M.geometry.incidenceOutputWindow V t a) :
    let F (r : M.IncidenceRow) (m : Fin n) := ρ * ((bandPair D m).1 r * χ r)
    let y := a.2.1+j.val
    let w := M.incidenceLine false ((j.val:ℝ)/t) (M.windowVertical false a t ξ (y,v.val))
    ((M.windowEntries a t ξ (M.lineKernel L) V)ᴴ * M.lineDesign a.1 t V F) (j,v) i =
      ρ * ((t:ℂ)⁻¹ * ∑ l : Fin t, (w ((l.val:ℝ)/t):ℂ) *
        M.lineField false i χ L (M.rowXY ((a.1+l.val,y),v.val))) := by
  intro F y w
  rw [M.line_adjoint_apply hB _ _ _ _ _ _ _ hs,mul_left_comm ρ,mul_sum (a := ρ)]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  let x := a.1+l.val
  let u := (M.verticalShift (x,y)).symm v.val
  have he : M.rowXY ((x,y),v.val) = M.rowYX ((x,y),u) := by
    rw [← M.edge_switch_integer]
    simp only [u,Equiv.apply_symm_apply]
  have hw : M.windowEdgeWeight a t ξ l j u = w ((l.val:ℝ)/t) :=
    (M.restrictedEdgeWeight_eq hB a t ξ l j u).symm.trans
      (M.restrictedEdgeWeight_inverse hB a t ξ l j v.val)
  change (w ((l.val:ℝ)/t):ℂ) * (star (M.lineKernel L x y u)*F (x,u) i) =
    ρ*((w ((l.val:ℝ)/t):ℂ) * M.lineField false i χ L (M.rowXY ((x,y),v.val)))
  by_cases hz : w ((l.val:ℝ)/t) = 0
  · simp [hz]
  have hd : L (M.rowYX ((x,y),u)) = D := hg l j u (by rwa [hw])
  rw [he,lineField,ite_eq_right (by decide),M.lineRow_first,hd]
  dsimp only [F,lineKernel]
  ring

set_option maxHeartbeats 1100000 in
omit [M.AxisLaws] in
/-- A column of T L_G at a first row is the y-average of the global field
in YX coordinates. -/
theorem line_fields_direct (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (V : Finset M.SampleVertical) (L : M.Point ℤ → M.BandList) (D : M.BandList)
    (hg : M.lineGood a t ξ L D) {n : ℕ} (i : Fin n) (χ : M.IncidenceRow → ℂ) (ρ : ℂ)
    (l : Fin t) (u : V) :
    let G (r : M.IncidenceRow) (m : Fin n) := ρ * (star ((bandPair D m).2 r) * χ r)
    let x := a.1+l.val
    let w := M.incidenceLine true ((l.val:ℝ)/t) (M.windowVertical true a t ξ (x,u.val))
    (M.windowEntries a t ξ (M.lineKernel L) V *
      M.lineDesign a.2.1 t (M.geometry.incidenceOutputWindow V t a) G) (l,u) i =
      ρ * ((t:ℂ)⁻¹ * ∑ j : Fin t, (w ((j.val:ℝ)/t):ℂ) *
        M.lineField true i χ L (M.rowYX ((x,a.2.1+j.val),u.val))) := by
  intro G x w
  rw [M.line_apply,mul_left_comm ρ,mul_sum (a := ρ)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  let y := a.2.1+j.val
  let v := M.verticalShift (x,y) u.val
  change (w ((j.val:ℝ)/t):ℂ) * (M.lineKernel L x y u.val * G (y,v) i) =
    ρ*((w ((j.val:ℝ)/t):ℂ) * M.lineField true i χ L (M.rowYX ((x,y),u.val)))
  by_cases hz : w ((j.val:ℝ)/t) = 0
  · simp [hz]
  have hd : L (M.rowYX ((x,y),u.val)) = D := hg l j u.val hz
  rw [lineField,ite_eq_left rfl,M.lineRow_second,hd]
  dsimp only [G,v,lineKernel]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

section Cell

variable {X : Type*} [Fintype X]

def lineCellAverage (a : X → ℕ) (h : X → ℂ) (x : X) : ℂ :=
  let C := univ.filter fun y => a y = a x
  (C.card:ℂ)⁻¹ * ∑ y ∈ C, h y

theorem lineCellAverage_test (a : X → ℕ) (h w : X → ℂ)
    (hw : ∀ x y, a x = a y → w x = w y) :
    ∑ x, w x * lineCellAverage a h x = ∑ x, w x * h x := by
  let J := univ.image a
  have hm : ∀ x ∈ univ, a x ∈ J := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to (g := a) hm,← sum_fiberwise_of_maps_to (g := a) hm (fun x => w x*h x)]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨z,_,rfl⟩ := mem_image.mp hj
  let C := univ.filter fun x => a x = a z
  have hc : (C.card:ℂ) ≠ 0 := by
    have h : C.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    exact_mod_cast (card_pos.mpr h).ne'
  calc
    _ = ∑ _x ∈ C, w z*((C.card:ℂ)⁻¹ * ∑ y ∈ C, h y) := by
      refine sum_congr rfl fun x hx => ?_
      have he := (mem_filter.mp hx).2
      rw [hw x z he,lineCellAverage,he]
    _ = ∑ x ∈ C, w z*h x := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm (C.card:ℂ),mul_inv_cancel_left₀ hc,mul_sum]
    _ = _ := sum_congr rfl fun x hx => by rw [hw x z (mem_filter.mp hx).2]

end Cell

def lineAddress (m j : ℕ) (i : Fin (2^m)) := i.val/2^(m-j)

def lineAverage (m j : ℕ) (h : Fin (2^m) → ℂ) := lineCellAverage (lineAddress m j) h

def lineDiff (m j : ℕ) (h : Fin (2^m) → ℂ) := lineAverage m (j+1) h - lineAverage m j h

theorem lineAverage_zero (m : ℕ) (h : Fin (2^m) → ℂ) (i) :
    lineAverage m 0 h i = ((2^m:ℕ):ℂ)⁻¹ * ∑ l, h l := by
  have hz (l : Fin (2^m)) : lineAddress m 0 l = 0 := Nat.div_eq_of_lt l.isLt
  simp [lineAverage,lineCellAverage,hz]

theorem lineAverage_last {m j : ℕ} (hj : m ≤ j) (h : Fin (2^m) → ℂ) :
    lineAverage m j h = h := by
  have h₁ (x : Fin (2^m)) : lineAddress m j x = x.val := by
    rw [lineAddress,Nat.sub_eq_zero_of_le hj,pow_zero,Nat.div_one]
  funext i
  have he : univ.filter (fun x => lineAddress m j x = lineAddress m j i) = {i} := by
    ext x
    simp [h₁,Fin.val_inj]
  simp only [lineAverage,lineCellAverage,he,card_singleton,Nat.cast_one,inv_one,
    sum_singleton,one_mul]

theorem lineDiff_zero {m j : ℕ} (hj : m ≤ j) (h : Fin (2^m) → ℂ) :
    lineDiff m j h = 0 := by
  rw [lineDiff,lineAverage_last (hj.trans (Nat.le_succ _)),lineAverage_last hj,sub_self]

theorem lineAddress_parent {m j : ℕ} (hj : j < m) (l : Fin (2^m)) :
    lineAddress m j l = lineAddress m (j+1) l / 2 := by
  rw [lineAddress,lineAddress,Nat.div_div_eq_div_mul,
    show m-j=m-(j+1)+1 by omega,pow_succ]

theorem lineDiff_test {m j : ℕ} (hj : j < m) (h w : Fin (2^m) → ℂ)
    (hw : ∀ x y, lineAddress m j x = lineAddress m j y → w x = w y) :
    ∑ x, w x*lineDiff m j h x = 0 := by
  have hw' (x y) (he : lineAddress m (j+1) x = lineAddress m (j+1) y) : w x = w y := by
    apply hw
    rw [lineAddress_parent hj x,lineAddress_parent hj y,he]
  simp only [lineDiff,Pi.sub_apply,mul_sub,sum_sub_distrib,lineAverage,
    lineCellAverage_test _ _ _ hw',lineCellAverage_test _ _ _ hw,sub_self]

theorem lineAverage_pairing (m : ℕ) (h w : Fin (2^m) → ℂ)
    (v : ℕ → Fin (2^m) → ℂ)
    (hv : ∀ j < m, ∀ x y, lineAddress m j x = lineAddress m j y → v j x = v j y) :
    (∑ i, w i*h i) =
      (((2^m:ℕ):ℂ)⁻¹ * ∑ i, w i) * (∑ i, h i) +
      ∑ j ∈ range m, ∑ i, (w i-v j i) * lineDiff m j h i := by
  have he (j) (hj : j ∈ range m) :
      (∑ i, (w i-v j i) * lineDiff m j h i) =
      (∑ i, w i * lineAverage m (j+1) h i) - ∑ i, w i * lineAverage m j h i := by
    simp only [sub_mul,sum_sub_distrib,lineDiff_test (mem_range.mp hj) h _ (hv j (mem_range.mp hj)),
      sub_zero]
    simp only [lineDiff,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sum_congr rfl he,sum_range_sub (fun j => ∑ i, w i*lineAverage m j h i),
    lineAverage_last le_rfl]
  simp only [lineAverage_zero,← sum_mul]
  ring

theorem lineAverage_constant (m j : ℕ) (c : ℂ) :
    lineAverage m j (fun _ => c) = fun _ => c := by
  funext i
  let C := univ.filter fun x => lineAddress m j x = lineAddress m j i
  have hn : C.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hc : (C.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  change (C.card:ℂ)⁻¹ * (∑ _x ∈ C, c) = c
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hc]

def lineEnergy {t : ℕ} (h : Fin t → ℂ) := ∑ i, ‖h i‖^2

theorem lineEnergy_nonneg {t : ℕ} (h : Fin t → ℂ) : 0 ≤ lineEnergy h :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem line_pair_sq {t : ℕ} (w h : Fin t → ℂ) {A : ℝ} (hw : ∀ i, ‖w i‖ ≤ A) :
    ‖∑ i, w i*h i‖^2 ≤ t*A^2*lineEnergy h := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖w i‖) (fun i => ‖h i‖)).trans
    (mul_le_mul_of_nonneg_right ?_ (lineEnergy_nonneg h))
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i) 2).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem line_sum_sq {t : ℕ} (h : Fin t → ℂ) : ‖∑ i, h i‖^2 ≤ t * lineEnergy h := by
  simpa using line_pair_sq (fun _ => 1) h (A := 1) (by simp)

def lineHaarEnergy (m : ℕ) (h : Fin (2^m) → ℂ) :=
  ∑ j ∈ range m, (1/2:ℝ)^j * lineEnergy (lineDiff m j h)

theorem lineHaarEnergy_nonneg (m : ℕ) (h : Fin (2^m) → ℂ) :
    0 ≤ lineHaarEnergy m h :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (lineEnergy_nonneg _)

theorem lineHaarEnergy_constant (m : ℕ) (c : ℂ) :
    lineHaarEnergy m (fun _ => c) = 0 := by
  simp [lineHaarEnergy,lineEnergy,lineDiff,lineAverage_constant]

theorem line_oscillation_sq (m : ℕ) (h w : Fin (2^m) → ℂ) (v : ℕ → Fin (2^m) → ℂ)
    {L : ℝ} (hL : ∀ j < m, ∀ i, ‖w i-v j i‖ ≤ L*(1/2:ℝ)^j) :
    ‖∑ j ∈ range m, ∑ i, (w i-v j i)*lineDiff m j h i‖^2 ≤
      2 * (((2^m:ℕ):ℝ)*L^2*lineHaarEnergy m h) := by
  let δ := fun j : ℕ => (1/2:ℝ)^j
  let c := ((2^m:ℕ):ℝ) * L^2
  have hc : 0 ≤ c := by positivity
  have hd : ∑ j ∈ range m, δ j ≤ 2 :=
    (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (mul_nonneg hc (lineHaarEnergy_nonneg m h)))
  rw [lineHaarEnergy,mul_sum (a := c)]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => by dsimp [δ]; positivity)
    (fun j _ => mul_nonneg hc (mul_nonneg (by positivity) (lineEnergy_nonneg _))) ?_
  intro j hj
  exact (line_pair_sq _ (lineDiff m j h) (hL j (mem_range.mp hj))).trans_eq (by dsimp [δ,c]; ring)

set_option maxHeartbeats 800000 in
theorem line_haar_estimate (m : ℕ) (h w : Fin (2^m) → ℂ) (v : ℕ → Fin (2^m) → ℂ)
    {L : ℝ} (hmean : ‖((2^m:ℕ):ℂ)⁻¹ * ∑ i, w i‖ ≤ L / ((2^m:ℕ):ℝ))
    (hv : ∀ j < m, ∀ x y, lineAddress m j x = lineAddress m j y → v j x = v j y)
    (hL : ∀ j < m, ∀ i, ‖w i-v j i‖ ≤ L*(1/2:ℝ)^j) :
    ((2^m:ℕ):ℝ) * ‖((2^m:ℕ):ℂ)⁻¹ * ∑ i, w i*h i‖^2 ≤
      4*L^2 * ((((2^m:ℕ):ℝ)⁻¹)^2 * lineEnergy h + lineHaarEnergy m h) := by
  let t : ℝ := (2^m:ℕ)
  let z := ((2^m:ℕ):ℂ)⁻¹ * ∑ i, w i
  let a := z * (∑ i, h i)
  let b := ∑ j ∈ range m, ∑ i, (w i-v j i)*lineDiff m j h i
  have ht : 0 < t := by positivity
  have ha : ‖a‖^2 ≤ (L/t)^2*(t*lineEnergy h) := by
    rw [show a = z * (∑ i, h i) from rfl,norm_mul,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hmean _) (line_sum_sq h)
      (sq_nonneg _) (sq_nonneg _)
  have hb : ‖b‖^2 ≤ 2 * (t*L^2*lineHaarEnergy m h) := line_oscillation_sq m h w v hL
  have hab : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  rw [lineAverage_pairing _ _ _ _ hv,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  change t*(t⁻¹^2*‖a+b‖^2) ≤ 4*L^2*(t⁻¹^2 * lineEnergy h + lineHaarEnergy m h)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hab.trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num))) (sq_nonneg _)) ht.le).trans ?_
  have he : 0 ≤ L^2 * lineEnergy h := mul_nonneg (sq_nonneg _) (lineEnergy_nonneg _)
  field_simp
  linarith

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem lineAddress_mem {m j : ℕ} (hj : j ≤ m) (i : Fin (2^m)) :
    lineAddress m j i < 2^j ∧ horizontalKnot (2^m) i ∈ signCell (2^j) (lineAddress m j i) := by
  let s := 2^(m-j)
  let b := lineAddress m j i
  have hs : 0 < s := by positivity
  have he : (2:ℕ)^m = 2^j*s := by
    unfold s
    rw [← pow_add,Nat.add_sub_of_le hj]
  have hb : b < 2^j := (Nat.div_lt_iff_lt_mul hs).mpr (i.isLt.trans_eq he)
  have hl : b*s ≤ i.val := Nat.div_mul_le_self _ _
  have hu : i.val < (b+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self b)
  have hl' : (b:ℝ)*s ≤ i.val := by exact_mod_cast hl
  have hu' : (i.val:ℝ) < ((b+1:ℕ):ℝ)*s := by exact_mod_cast hu
  have he' : ((2^m:ℕ):ℝ) = ((2^j:ℕ):ℝ)*s := by exact_mod_cast he
  refine ⟨hb,?_⟩
  change horizontalKnot (2^m) i.val ∈ signCell (2^j) b
  rw [signCell,Set.mem_Ico]
  unfold horizontalKnot
  rw [he']
  constructor
  · field_simp
    exact hl'
  · field_simp
    simpa only [mul_comm (s:ℝ)] using hu'

def lineSample (m : ℕ) (w : ℝ → ℝ) (i : Fin (2^m)) : ℂ := w (horizontalKnot (2^m) i)

def lineStep (m d : ℕ) (w : ℝ → ℝ) (j : ℕ) (i : Fin (2^m)) : ℂ :=
  if d ≤ j then w (horizontalKnot (2^j) (lineAddress m j i)) else 0

theorem lineStep_test (m d : ℕ) (w : ℝ → ℝ) (j : ℕ) (x y : Fin (2^m))
    (h : lineAddress m j x = lineAddress m j y) :
    lineStep m d w j x = lineStep m d w j y := by rw [lineStep,lineStep,h]

set_option maxHeartbeats 900000 in
theorem lineStep_error {m d : ℕ} {w : ℝ → ℝ} {K L : ℝ} (hk : 0 ≤ K)
    (hL : K*2^d ≤ L) (hb : ∀ r, ‖w r‖ ≤ K)
    (hw : ∀ l < 2^d, ∀ x ∈ signCell (2^d) l, ∀ y ∈ signCell (2^d) l,
      ‖w x-w y‖ ≤ L*‖x-y‖) (j : ℕ) (hj : j < m) (i : Fin (2^m)) :
    ‖lineSample m w i - lineStep m d w j i‖ ≤ L*(1/2:ℝ)^j := by
  rw [lineSample,lineStep,one_div,inv_pow,← div_eq_mul_inv]
  by_cases hd : d ≤ j
  · rw [ite_eq_left hd,← Complex.ofReal_sub,Complex.norm_real]
    obtain ⟨hb',hi⟩ := lineAddress_mem hj.le i
    obtain ⟨l,hl,hsub⟩ := signCell_nested (by positivity : 0 < (2:ℕ)^d)
      (by positivity : 0 < (2:ℕ)^j) (pow_dvd_pow 2 hd) hb'
    have hs : horizontalKnot (2^j) (lineAddress m j i) ∈ signCell (2^j) (lineAddress m j i) :=
      ⟨le_rfl,horizontalKnot_lt (by positivity) _⟩
    refine (hw l hl _ (hsub hi) _ (hsub hs)).trans ?_
    have hv : horizontalKnot (2^j) (lineAddress m j i+1) -
        horizontalKnot (2^j) (lineAddress m j i) = 1/(2:ℝ)^j := by
      unfold horizontalKnot
      push_cast
      ring
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi.1)]
    exact (mul_le_mul_of_nonneg_left ((sub_le_sub hi.2.le le_rfl).trans_eq hv)
      ((mul_nonneg hk (by positivity)).trans hL)).trans_eq (by ring)
  · rw [ite_eq_right hd,sub_zero,Complex.norm_real]
    apply (hb _).trans
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hd)) hk).trans hL

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

theorem incidenceLine_bound :
    ∃ K ≥ (0:ℝ), ∀ first p u x, ‖M.incidenceLine first p u x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := M.band_cutoff_bounds
  have hb (x y : ℝ) (u : M.CutoffVertical) : ‖M.incidenceCutoff x y u‖ ≤ K := by
    simpa only [bandCutoff,Complex.norm_real] using
      (h (fun _ => (x,u)) (fun _ => y)).1 (1:M.Point ℤ)
  refine ⟨K,hK,?_⟩
  intro first p u x
  cases first <;> simp only [incidenceLine,Bool.false_eq_true,ite_false,ite_true] <;> exact hb _ _ _

theorem incidenceLine_weights :
    ∃ L ≥ (0:ℝ), ∀ m first p u,
      let w := M.incidenceLine first p u
      ‖((2^m:ℕ):ℂ)⁻¹ * ∑ i, lineSample m w i‖ ≤ L / ((2^m:ℕ):ℝ) ∧
      ∀ j < m, ∀ i, ‖lineSample m w i - lineStep m d w j i‖ ≤ L*(1/2:ℝ)^j := by
  obtain ⟨K,hK,hb⟩ := M.incidenceLine_bound
  obtain ⟨U,hU,hu⟩ := M.incidenceLine_means
  obtain ⟨V,hV,hv⟩ := M.incidenceLine_lipschitz
  let L := max (K*2^d) (max U V)
  have h₁ : K*2^d ≤ L := le_max_left _ _
  have h₂ : U ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : V ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hU.trans h₂,?_⟩
  intro m first p u w
  constructor
  · let t := (2:ℕ)^m
    have ht : 0 < t := by positivity
    by_cases hd : d ≤ m
    · have h := (hu t ht (pow_dvd_pow _ hd) first p u).trans
        (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg _))
      rw [← Fin.sum_univ_eq_sum_range] at h
      rw [← Complex.norm_real] at h
      simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum] at h
      exact h
    · have hw : ‖∑ i, lineSample m w i‖ ≤ (t:ℝ)*K := by
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum fun i _ => (show ‖lineSample m w i‖ ≤ K by
          rw [lineSample,Complex.norm_real]; exact hb _ _ _ _)).trans_eq ?_
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      have ht' : 0 < (t:ℝ) := by positivity
      refine (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr ht'.le)).trans ?_
      rw [inv_mul_cancel_left₀ ht'.ne',le_div_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hd)) hK).trans h₁
  · refine lineStep_error hK h₁ (hb first p u) ?_
    intro l hl x hx y hy
    exact (hv first p u l hl x hx y hy).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))

/-- In counting measure, cancellation gains two powers of the length on
the constant component. Haar differences vanish from the singleton depth on. -/
theorem weighted_line :
    ∃ C ≥ (0:ℝ), ∀ (m : ℕ) (first : Bool) (p : ℝ) (u : M.CutoffVertical)
      (h : Fin (2^m) → ℂ),
      let t := (2:ℕ)^m
      let w := M.incidenceLine first p u
      (t:ℝ) * ‖(t:ℂ)⁻¹ * ∑ i : Fin (2^m), (w ((i.val:ℝ)/t):ℂ)*h i‖^2 ≤
        C * (((t:ℝ)⁻¹)^2 * lineEnergy h + lineHaarEnergy m h) := by
  obtain ⟨L,_,h⟩ := M.incidenceLine_weights
  refine ⟨4*L^2,by positivity,?_⟩
  intro m first p u f t w
  obtain ⟨hm,hd⟩ := h m first p u
  exact line_haar_estimate m f (lineSample m w) (lineStep m d w) hm
    (fun j _ => lineStep_test m d w j) hd

theorem weighted_line_constant :
    ∃ C ≥ (0:ℝ), ∀ (m : ℕ) (first : Bool) (p : ℝ) (u : M.CutoffVertical) (c : ℂ),
      let t := (2:ℕ)^m
      let w := M.incidenceLine first p u
      (t:ℝ) * ‖(t:ℂ)⁻¹ * ∑ i : Fin (2^m), (w ((i.val:ℝ)/t):ℂ)*c‖^2 ≤
        C * ((t:ℝ)⁻¹ * ‖c‖^2) := by
  obtain ⟨C,hC,h⟩ := M.weighted_line
  refine ⟨C,hC,?_⟩
  intro m first p u c t w
  refine (h m first p u (fun _ => c)).trans_eq ?_
  rw [lineHaarEnergy_constant,add_zero,lineEnergy,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have ht : 0 < (t:ℝ) := by positivity
  change C*((t:ℝ)⁻¹^2 * (t*‖c‖^2)) = _
  field_simp

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X : Type*} [Fintype X]

def lineCellEnergy (a : X → ℕ) (h : X → ℂ) :=
  ∑ x, ‖lineCellAverage a h x‖^2

theorem lineCellEnergy_nonneg (a : X → ℕ) (h : X → ℂ) : 0 ≤ lineCellEnergy a h :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem lineCellAverage_same (a : X → ℕ) (h : X → ℂ) {x y : X} (he : a x = a y) :
    lineCellAverage a h x = lineCellAverage a h y := by
  simp only [lineCellAverage,he]

theorem lineCellAverage_le (a : X → ℕ) {h : X → ℂ} {B : ℝ} (hb : ∀ x, ‖h x‖ ≤ B) (x : X) :
    ‖lineCellAverage a h x‖ ≤ B := by
  let S := univ.filter fun y => a y = a x
  have hn : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  change ‖(S.card:ℂ)⁻¹ * ∑ y ∈ S, h y‖ ≤ B
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hc]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun y _ => hb y).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem lineCellAverage_pairing (a : X → ℕ) (w h : X → ℂ)
    (hw : ∀ x y, a x = a y → w x = w y) :
    (∑ x, (star (w x)*lineCellAverage a h x).re) = ∑ x, (star (w x)*h x).re := by
  rw [← Complex.re_sum,← Complex.re_sum]
  exact congrArg Complex.re (lineCellAverage_test a h _ (fun x y he =>
    congrArg star (hw x y he)))

theorem lineCellAverage_energy (a : X → ℕ) (h : X → ℂ) :
    ∑ x, (star (lineCellAverage a h x)*h x).re = lineCellEnergy a h := by
  rw [← lineCellAverage_pairing a _ h (fun _ _ => lineCellAverage_same a h)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem line_sub_sq (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(star y*x).re := by
  rw [norm_sub_rev,@norm_sub_sq ℂ ℂ,RCLike.inner_apply']
  change ‖y‖^2 - 2*(star y*x).re + ‖x‖^2 = _
  ring

theorem line_variance (h g : X → ℂ) :
    ∑ x, ‖h x-g x‖^2 = (∑ x, ‖h x‖^2)+(∑ x, ‖g x‖^2) - 2*∑ x, (star (g x)*h x).re := by
  simp only [line_sub_sq,sum_sub_distrib,sum_add_distrib,← mul_sum]

theorem lineCellEnergy_le (a : X → ℕ) (h : X → ℂ) :
    lineCellEnergy a h ≤ ∑ x, ‖h x‖^2 := by
  have ht := (sum_nonneg fun x _ => sq_nonneg _).trans_eq (line_variance h (lineCellAverage a h))
  rw [lineCellAverage_energy] at ht
  unfold lineCellEnergy at *
  linarith

theorem lineCellEnergy_jump (a b : X → ℕ) (hab : ∀ x y, b x = b y → a x = a y)
    (h : X → ℂ) :
    ∑ x, ‖lineCellAverage b h x - lineCellAverage a h x‖^2 = lineCellEnergy b h-lineCellEnergy a h := by
  rw [line_variance,lineCellAverage_pairing b _ h (fun x y he => lineCellAverage_same a h (hab x y he)),
    lineCellAverage_energy]
  unfold lineCellEnergy
  ring

theorem lineCellEnergy_mono (a b : X → ℕ) (hab : ∀ x y, b x = b y → a x = a y)
    (h : X → ℂ) : lineCellEnergy a h ≤ lineCellEnergy b h := by
  rw [← sub_nonneg,← lineCellEnergy_jump a b hab]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem lineCellEnergy_change (a : X → ℕ) (h g : X → ℂ)
    {B : ℝ} (hb : ∀ x, ‖h x‖ ≤ B) :
    lineCellEnergy a h ≤ lineCellEnergy a g + 2*B*∑ x, ‖h x-g x‖ := by
  let w := lineCellAverage a h
  have ht := (sum_nonneg fun x _ => sq_nonneg _).trans_eq (line_variance (lineCellAverage a g) w)
  rw [lineCellAverage_pairing a _ g (fun _ _ => lineCellAverage_same a h)] at ht
  have ht' : 0 ≤ lineCellEnergy a g + lineCellEnergy a h - 2*∑ x, (star (w x)*g x).re := ht
  have hu : lineCellEnergy a h - (∑ x, (star (w x)*g x).re) ≤ B * ∑ x, ‖h x-g x‖ := by
    rw [← lineCellAverage_energy,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    change (star (w x)*h x).re - (star (w x)*g x).re ≤ _
    rw [← Complex.sub_re,← mul_sub]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_right (lineCellAverage_le a hb x) (norm_nonneg _)
  linarith

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- The slots at one level partition a finite physical domain into lines of
equal dyadic length. A line slot records both its interval and the fixed row. -/
structure LineGrid (Ω : Type*) (m : ℕ) where
  r : ℕ
  map : Fin r × Fin (2^m) ≃ Ω

namespace LineGrid

variable {Ω : Type*} {m : ℕ} (G : LineGrid Ω m)

def read (h : Ω → ℂ) (i : Fin G.r) (x : Fin (2^m)) := h (G.map (i,x))

def addr (j : ℕ) (z : Ω) :=
  Nat.pair (G.map.symm z).1.val (lineAddress m j (G.map.symm z).2)

theorem addr_apply (j : ℕ) (i : Fin G.r) (x : Fin (2^m)) :
    G.addr j (G.map (i,x)) = Nat.pair i.val (lineAddress m j x) := by
  rw [addr,Equiv.symm_apply_apply]

theorem addr_refine {j : ℕ} (hj : j < m) (x y : Ω) (he : G.addr (j+1) x = G.addr (j+1) y) :
    G.addr j x = G.addr j y := by
  rw [addr,addr,Nat.pair_eq_pair] at he ⊢
  rw [lineAddress_parent hj,lineAddress_parent hj,he.2,he.1]
  exact ⟨rfl,rfl⟩

variable [Fintype Ω]

theorem avg_apply (j : ℕ) (h : Ω → ℂ) (i : Fin G.r) (x : Fin (2^m)) :
    lineCellAverage (G.addr j) h (G.map (i,x)) = lineAverage m j (G.read h i) x := by
  let f : Fin (2^m) ↪ Ω :=
    ⟨fun y => G.map (i,y),fun _ _ he => congrArg Prod.snd (G.map.injective he)⟩
  have he : univ.filter (fun z => G.addr j z = G.addr j (G.map (i,x))) =
      (univ.filter fun y => lineAddress m j y = lineAddress m j x).map f := by
    ext z
    obtain ⟨⟨a,y⟩,rfl⟩ := G.map.surjective z
    rw [mem_filter,G.addr_apply,G.addr_apply,Nat.pair_eq_pair,mem_map]
    constructor
    · rintro ⟨_,ha,hy⟩
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,congrArg G.map (Prod.ext (Fin.ext ha.symm) rfl)⟩
    · rintro ⟨b,hb,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,b) = (a,y) from G.map.injective he)
      exact ⟨mem_univ _,rfl,(mem_filter.mp hb).2⟩
  rw [lineCellAverage,he]
  simp only [card_map,sum_map]
  rfl

theorem energy (h : Ω → ℂ) : ∑ i, lineEnergy (G.read h i) = ∑ z, ‖h z‖^2 := by
  rw [← Equiv.sum_comp G.map (fun z => ‖h z‖^2),Fintype.sum_prod_type]
  rfl

theorem diff_energy {j : ℕ} (hj : j < m) (h : Ω → ℂ) :
    ∑ i, lineEnergy (lineDiff m j (G.read h i)) =
      lineCellEnergy (G.addr (j+1)) h - lineCellEnergy (G.addr j) h := by
  rw [← lineCellEnergy_jump _ _ (G.addr_refine hj)]
  rw [← Equiv.sum_comp G.map (fun z =>
    ‖lineCellAverage (G.addr (j+1)) h z - lineCellAverage (G.addr j) h z‖^2),Fintype.sum_prod_type]
  simp only [G.avg_apply,lineDiff,lineEnergy,Pi.sub_apply]

def budget (h : Ω → ℂ) (i : Fin G.r) :=
  (((2^m:ℕ):ℝ)⁻¹)^2 * lineEnergy (G.read h i) + lineHaarEnergy m (G.read h i)

omit [Fintype Ω] in
theorem budget_nonneg (h : Ω → ℂ) (i) : 0 ≤ G.budget h i :=
  add_nonneg (mul_nonneg (sq_nonneg _) (lineEnergy_nonneg _)) (lineHaarEnergy_nonneg _ _)

theorem budget_sum {D : ℕ} (hm : m ≤ D) (h : Ω → ℂ) :
    ∑ i, G.budget h i = (((2^m:ℕ):ℝ)⁻¹)^2 * (∑ z, ‖h z‖^2) +
      ∑ j ∈ range D, (1/2:ℝ)^j * ∑ i, lineEnergy (lineDiff m j (G.read h i)) := by
  unfold budget lineHaarEnergy
  rw [sum_add_distrib,← mul_sum,G.energy,sum_comm]
  congr 1
  simp_rw [← mul_sum]
  refine sum_subset (range_mono hm) fun j _ hj => ?_
  have he : m ≤ j := le_of_not_gt (mt mem_range.mpr hj)
  simp [lineDiff_zero he,lineEnergy]

end LineGrid
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- At a fixed depth, each line cell on the next grid lies in one of the
two children of a cell on the preceding grid. -/
structure LineTower (Ω : Type*) (N : ℕ) where
  m : ℕ → ℕ
  G : ∀ k, LineGrid Ω (m k)
  distinct : Set.InjOn m ↑(range N)
  refineNext : ∀ k, k+1 < N → ∀ j, ∀ x y,
    (G (k+1)).addr j x = (G (k+1)).addr j y → (G k).addr (j+1) x = (G k).addr (j+1) y

namespace LineTower

variable {Ω : Type*} [Fintype Ω] {N : ℕ} (T : LineTower Ω N)

def projected (h : ℕ → Ω → ℂ) (j k : ℕ) :=
  if k < N then lineCellEnergy ((T.G k).addr j) (h k) else ∑ x, ‖h k x‖^2

theorem projected_nonneg (h : ℕ → Ω → ℂ) (j k : ℕ) : 0 ≤ T.projected h j k :=
  ite_nonneg (lineCellEnergy_nonneg _ _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem projected_step (h : ℕ → Ω → ℂ) {B : ℝ} (hh : ∀ k x, ‖h k x‖ ≤ B)
    (j k : ℕ) (hk : k < N) :
    ∑ i, lineEnergy (lineDiff (T.m k) j ((T.G k).read (h k) i)) ≤
      T.projected h j (k+1) - T.projected h j k + 2*B*∑ x, ‖h (k+1) x-h k x‖ := by
  have hstep : lineCellEnergy ((T.G k).addr (j+1)) (h k) ≤
      T.projected h j (k+1) + 2*B*∑ x, ‖h (k+1) x-h k x‖ := by
    refine (lineCellEnergy_change _ (h k) (h (k+1)) (hh k)).trans ?_
    rw [projected]
    refine add_le_add ?_ (le_of_eq (congrArg (fun v => 2*B*v) (sum_congr rfl fun x _ => norm_sub_rev _ _)))
    split
    · rename_i hk'
      exact lineCellEnergy_mono _ _ (T.refineNext k hk' j) _
    · exact lineCellEnergy_le _ _
  rw [show T.projected h j k = lineCellEnergy ((T.G k).addr j) (h k) from ite_eq_left hk]
  have he : ∑ i, lineEnergy (lineDiff (T.m k) j ((T.G k).read (h k) i)) =
      lineCellEnergy ((T.G k).addr (j+1)) (h k) - lineCellEnergy ((T.G k).addr j) (h k) := by
    by_cases hj : j < T.m k
    · exact (T.G k).diff_energy hj _
    have eq : (T.G k).addr j = (T.G k).addr (j+1) := by
      funext x
      simp only [LineGrid.addr,lineAddress,Nat.sub_eq_zero_of_le (le_of_not_gt hj),
        Nat.sub_eq_zero_of_le ((le_of_not_gt hj).trans (Nat.le_succ _))]
    simp [lineDiff_zero (le_of_not_gt hj),lineEnergy,eq]
  rw [he]
  linarith

theorem diff_series (h : ℕ → Ω → ℂ) {B U V : ℝ} (hb : 0 ≤ B)
    (hh : ∀ k x, ‖h k x‖ ≤ B) (hu : ∀ k, ∑ x, ‖h k x‖^2 ≤ U)
    (hv : (∑ k ∈ range N, ∑ x, ‖h (k+1) x-h k x‖) ≤ V) (j : ℕ) :
    (∑ k ∈ range N, ∑ i, lineEnergy (lineDiff (T.m k) j ((T.G k).read (h k) i))) ≤
      U + 2*B*V := by
  refine (sum_le_sum (s := range N) fun k hk =>
    T.projected_step h hh j k (mem_range.mp hk)).trans ?_
  rw [sum_add_distrib,sum_range_sub (T.projected h j),← mul_sum]
  refine add_le_add ((sub_le_self _ (T.projected_nonneg h j 0)).trans ?_)
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [projected,ite_eq_right (lt_irrefl _)]
  exact hu N

omit [Fintype Ω] in
theorem inverse_sq_sum :
    (∑ k ∈ range N, (((2^T.m k:ℕ):ℝ)⁻¹)^2) ≤ 2 := by
  calc
    _ ≤ ∑ k ∈ range N, (1/2:ℝ)^T.m k := by
      refine sum_le_sum fun k _ => ?_
      rw [Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow (2:ℝ),sq]
      have hx : 1 ≤ (2:ℝ)^T.m k := one_le_pow₀ (by norm_num)
      exact mul_le_of_le_one_left (inv_nonneg.mpr (zero_le_one.trans hx)) (inv_le_one_of_one_le₀ hx)
    _ = ∑ j ∈ (range N).image T.m, (1/2:ℝ)^j := (sum_image T.distinct).symm
    _ ≤ 2 := (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      tsum_geometric_two

set_option maxHeartbeats 800000 in
theorem budget_sum (h : ℕ → Ω → ℂ) {B U V : ℝ} (hb : 0 ≤ B) (hu₀ : 0 ≤ U) (hv₀ : 0 ≤ V)
    (hh : ∀ k x, ‖h k x‖ ≤ B) (hu : ∀ k, ∑ x, ‖h k x‖^2 ≤ U)
    (hv : (∑ k ∈ range N, ∑ x, ‖h (k+1) x-h k x‖) ≤ V) :
    (∑ k ∈ range N, ∑ i, (T.G k).budget (h k) i) ≤ 2*U + 2*(U + 2*B*V) := by
  let D := (range N).sup T.m
  have hd (k) (hk : k ∈ range N) : T.m k ≤ D := le_sup hk
  rw [sum_congr rfl (fun k hk => (T.G k).budget_sum (hd k hk) (h k)),sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right T.inverse_sq_sum hu₀)
    rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hu k) (by positivity)
  · rw [sum_comm]
    have hD : ∑ j ∈ range D, (1/2:ℝ)^j ≤ 2 :=
      (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq tsum_geometric_two
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (T.diff_series h hb hh hu hv j) (by positivity)

end LineTower
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem line_quotient (b : ℤ) (m j : ℕ) (i : Fin (2^m)) :
    (b*((2^m:ℕ):ℤ)+i.val)/((2^(m-j):ℕ):ℤ) =
      b*((2^min j m:ℕ):ℤ) + lineAddress m j i := by
  have he : (2:ℕ)^m = 2^min j m * 2^(m-j) := by rw [← pow_add,show min j m+(m-j)=m by omega]
  have hc : ((2^m:ℕ):ℤ) = ((2^min j m:ℕ):ℤ)*((2^(m-j):ℕ):ℤ) := by exact_mod_cast he
  rw [hc,← mul_assoc,add_comm,Int.add_mul_ediv_right _ _ (by positivity),
    lineAddress,Int.natCast_ediv,add_comm]

theorem lineAddress_lt (m j : ℕ) (i : Fin (2^m)) : lineAddress m j i < 2^min j m := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^(m-j))).mpr
  rw [← pow_add,show min j m+(m-j)=m by omega]
  exact i.isLt

namespace LineGrid

variable {Ω Z : Type*} {m : ℕ} (G : LineGrid Ω m)

/-- b records the interval in the grid based at γ and z the fixed physical row. -/
structure Physical (γ : ℤ) (x : Ω → ℤ) (row : Ω → Z) where
  b : Fin G.r → ℤ
  z : Fin G.r → Z
  coordinate : ∀ i l, x (G.map (i,l)) = γ + b i * ((2^m:ℕ):ℤ) + l.val
  fixed : ∀ i l, row (G.map (i,l)) = z i
  injective : Function.Injective (fun i => (b i,z i))

theorem addr_iff {γ : ℤ} {x : Ω → ℤ} {row : Ω → Z} (P : G.Physical γ x row)
    (j : ℕ) (a b : Ω) :
    G.addr j a = G.addr j b ↔ row a = row b ∧
      (x a-γ)/((2^(m-j):ℕ):ℤ) = (x b-γ)/((2^(m-j):ℕ):ℤ) := by
  obtain ⟨⟨i,l⟩,rfl⟩ := G.map.surjective a
  obtain ⟨⟨k,r⟩,rfl⟩ := G.map.surjective b
  have hc (i) (l) : (x (G.map (i,l))-γ)/((2^(m-j):ℕ):ℤ) =
      P.b i*((2^min j m:ℕ):ℤ) + lineAddress m j l := by
    rw [P.coordinate,show ∀ u v : ℤ, γ+u+v-γ=u+v by intros; ring,line_quotient]
  rw [G.addr_apply,G.addr_apply,Nat.pair_eq_pair,P.fixed,P.fixed,hc,hc]
  constructor
  · rintro ⟨hi,he⟩
    rw [Fin.ext hi,he]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hz,he⟩
    have hb : P.b i = P.b k := windowIndex_eq 0 (by positivity : 0 < (2:ℕ)^min j m)
      (P.b i) (P.b k) ⟨_,lineAddress_lt m j l⟩ ⟨_,lineAddress_lt m j r⟩
      (by simpa only [zero_add] using he)
    rw [hb,add_right_inj,Int.natCast_inj] at he
    exact ⟨congrArg Fin.val (P.injective (Prod.ext hb hz)),he⟩

end LineGrid

/-- The child containment used in the telescope follows from alignment and
strictly decreasing dyadic lengths, including depths past the singleton level. -/
def physicalLineTower {Ω Z : Type*} {N : ℕ} (m : ℕ → ℕ) (hm : StrictAntiOn m ↑(range N))
    (G : ∀ k, LineGrid Ω (m k)) (γ : ℤ) (x : Ω → ℤ) (row : Ω → Z)
    (P : ∀ k, (G k).Physical γ x row) : LineTower Ω N where
  m := m
  G := G
  distinct := hm.injOn
  refineNext := by
    intro k hk j a b he
    obtain ⟨hz,hd⟩ := ((G (k+1)).addr_iff (P (k+1)) j a b).mp he
    refine ((G k).addr_iff (P k) (j+1) a b).mpr ⟨hz,?_⟩
    have hl := hm (mem_range.mpr (show k < N by omega)) (mem_range.mpr hk) (Nat.lt_succ_self _)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show m (k+1)-j ≤ m k-(j+1) by omega)
    rw [hu,pow_add,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (by positivity),
      ← Int.ediv_ediv_of_nonneg (by positivity),hd]

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

def lineCharge (m : ℕ) (h : Fin (2^m) → ℂ) :=
  (((2^m:ℕ):ℝ)⁻¹)^2 * lineEnergy h + lineHaarEnergy m h

theorem lineCharge_nonneg (m : ℕ) (h : Fin (2^m) → ℂ) : 0 ≤ lineCharge m h :=
  add_nonneg (mul_nonneg (sq_nonneg _) (lineEnergy_nonneg _)) (lineHaarEnergy_nonneg _ _)

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

theorem line_in_cube {B : ℕ} (hb : M.IsIncidenceRadius B) {first : Bool} {p u s}
    (h : M.incidenceLine first p u s ≠ 0) : u ∈ M.incidenceCube B := by
  cases first
  · change M.incidenceCutoff s p (M.cutoffU (M.cutoffXY s p u)) ≠ 0 at h
    have hv := (hb.2 _ _ _ h).2
    rw [M.cutoffYX_U_XY,M.cutoffV_XY] at hv
    exact hv.2
  · exact (hb.2 _ _ _ h).1.2

def lineValue (B m : ℕ) (first : Bool) (p : ℝ) (u : M.CutoffVertical)
    (h : Fin (2^m) → ℂ) : ℂ :=
  let t := (2:ℕ)^m
  (Real.sqrt (M.windowRowWeight B t):ℂ) * ((t:ℂ)⁻¹ *
    ∑ i : Fin (2^m), (M.incidenceLine first p u ((i.val:ℝ)/t):ℂ)*h i)

def lineMask (B : ℕ) (u : M.CutoffVertical) :=
  (M.incidenceCube B).indicator (fun _ => (1:ℝ)) u

omit [M.ProductLaws] in
theorem lineMask_nonneg (B : ℕ) (u : M.CutoffVertical) : 0 ≤ M.lineMask B u :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

variable [M.AxisLaws]

set_option maxHeartbeats 1300000 in
theorem lineValue_bound :
    ∃ C ≥ (0:ℝ), ∀ {B}, M.IsIncidenceRadius B → ∀ (m : ℕ) first p u (h : Fin (2^m) → ℂ),
      ((2^m:ℕ):ℝ)^M.homogeneousDimension * ‖M.lineValue B m first p u h‖^2 ≤
      (C*lineCharge m h / M.incidenceCubeMass B) * M.lineMask B u := by
  obtain ⟨C,hC,hbound⟩ := M.weighted_line
  refine ⟨C,hC,?_⟩
  intro B hb m first p u h
  let t := (2:ℕ)^m
  have ht : 0 < (t:ℝ) := by positivity
  have hB := M.incidenceCubeMass_pos hb.1
  by_cases hu : u ∈ M.incidenceCube B
  · have hν : (t:ℝ)^M.homogeneousDimension * M.windowRowWeight B t =
        t / M.incidenceCubeMass B := by
      have he := M.windowRowWeight_mul B t
      rw [mul_inv_eq_iff_eq_mul₀ ht.ne'] at he
      rw [he]
      field_simp
    rw [lineMask,Set.indicator_of_mem hu,mul_one,lineValue]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (M.windowRowWeight_nonneg _ _),← mul_assoc,hν,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound m first p u h) hB.le
  · have hz (s) : M.incidenceLine first p u s = 0 := by_contra fun hn =>
      hu (M.line_in_cube hb hn)
    simp [lineMask,hu,lineValue,hz]

/-- A finite matrix of columns at a chart. The rows, including unused ones,
are fixed while the vertical origin varies. -/
structure LineBlock (I : Type) (m : ℕ) where
  R : Type
  finite : Fintype R
  first : Bool
  a : Origins
  row : R → M.IncidenceRow
  p : R → ℝ
  good : M.CutoffVertical → Prop
  matrix : M.CutoffVertical → Matrix R I ℂ

namespace LineBlock

variable {M} {I : Type} [Fintype I] {m : ℕ} (G : M.LineBlock I m)

def Represents (B : ℕ) (h : I → G.R → Fin (2^m) → ℂ) : Prop :=
  ∀ ξ, G.good ξ → ∀ r i, G.matrix ξ r i = M.lineValue B m G.first (G.p r)
    (M.windowVertical G.first G.a (2^m) ξ (G.row r)) (h i r)

def cost (ξ : M.CutoffVertical) :=
  letI := G.finite
  if G.good ξ then ((2^m:ℕ):ℝ)^M.homogeneousDimension * matrixHSsq (G.matrix ξ) else 0

def integral : ℝ≥0∞ :=
  letI := M.finiteIndex
  ∫⁻ ξ, ENNReal.ofReal (G.cost ξ)

end LineBlock

set_option maxHeartbeats 1500000 in
theorem line_block_integral :
    ∃ C ≥ (0:ℝ), ∀ {B}, M.IsIncidenceRadius B → ∀ {I : Type} [Fintype I] {m}
      (G : M.LineBlock I m) {h : I → G.R → Fin (2^m) → ℂ}, G.Represents B h →
      letI := G.finite
      G.integral ≤ ENNReal.ofReal (C * ∑ i, ∑ r, lineCharge m (h i r)) := by
  obtain ⟨C,hC,hval⟩ := M.lineValue_bound
  refine ⟨C,hC,?_⟩
  intro B hb I _ m G h hg
  let _ := G.finite
  let _ := M.finiteIndex
  let μ := M.incidenceCubeMass B
  have hμ : 0 < μ := M.incidenceCubeMass_pos hb.1
  let u (r : G.R) (ξ) := M.windowVertical G.first G.a (2^m) ξ (G.row r)
  let f i r ξ := (C*lineCharge m (h i r) / μ) * M.lineMask B (u r ξ)
  have hf (i r ξ) : 0 ≤ f i r ξ :=
    mul_nonneg (div_nonneg (mul_nonneg hC (lineCharge_nonneg _ _)) hμ.le) (M.lineMask_nonneg _ _)
  have h₁ (i r) : OriginIntegral volume (f i r) (C*lineCharge m (h i r)) := by
    have ht := (M.windowMask_integral hb.1 G.first G.a (2^m) (G.row r)).const_mul
      (C*lineCharge m (h i r) / μ)
    rw [show C*lineCharge m (h i r) / μ * M.incidenceCubeMass B = C*lineCharge m (h i r)
      from div_mul_cancel₀ _ hμ.ne'] at ht
    exact ht
  have hi : OriginIntegral volume (fun ξ => ∑ i, ∑ r, f i r ξ)
      (∑ i, ∑ r, C*lineCharge m (h i r)) :=
    OriginIntegral.sum fun i _ => OriginIntegral.sum fun r _ => h₁ i r
  have hnn (ξ) : 0 ≤ ∑ i, ∑ r, f i r ξ := sum_nonneg fun i _ => sum_nonneg fun r _ => hf i r ξ
  simp_rw [← mul_sum] at hi
  rw [← hi.2,ofReal_integral_eq_lintegral_ofReal hi.1 (Filter.Eventually.of_forall hnn)]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  by_cases hx : G.good ξ
  · rw [LineBlock.cost,ite_eq_left hx,matrixHSsq,sum_comm,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [hg ξ hx r i]
    exact hval hb m _ _ _ _
  · rw [LineBlock.cost,ite_eq_right hx]
    exact hnn ξ

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- On good origins, the reported list D agrees with the physical edge lists
where the cutoff is nonzero. V contains the exposed first-row vertical values. -/
structure LineWindow (B m : ℕ) where
  a : Origins
  V : Finset M.SampleVertical
  L : M.Point ℤ → M.BandList
  D : M.CutoffVertical → M.BandList
  good : M.CutoffVertical → Prop
  matchList : ∀ ξ, good ξ → M.lineGood a (2^m) ξ L (D ξ)
  cover : ∀ ξ, good ξ → ∀ i j : Fin (2^m), ∀ u, M.windowEdgeWeight a (2^m) ξ i j u ≠ 0 → u ∈ V

namespace LineWindow

variable {M} {B m : ℕ} (W : M.LineWindow B m) (n : ℕ)
  {J : Type} (χ : J → M.IncidenceRow → ℂ)

def adjointBlock : M.LineBlock (Fin n × J) m where
  R := Fin (2^m) × M.geometry.incidenceOutputWindow W.V (2^m) W.a
  finite := inferInstance
  first := false
  a := W.a
  row r := (W.a.2.1+r.1.val,r.2.val)
  p r := (r.1.val:ℝ)/((2^m:ℕ):ℝ)
  good := W.good
  matrix ξ :=
    (M.windowEntries W.a (2^m) ξ (M.lineKernel W.L) W.V)ᴴ *
      M.lineDesign W.a.1 (2^m) W.V (fun r (z : Fin n × J) => (Real.sqrt (M.windowRowWeight B (2^m)):ℂ) *
        ((bandPair (W.D ξ) z.1).1 r * χ z.2 r))

def directBlock : M.LineBlock (Fin n × J) m where
  R := Fin (2^m) × W.V
  finite := inferInstance
  first := true
  a := W.a
  row r := (W.a.1+r.1.val,r.2.val)
  p r := (r.1.val:ℝ)/((2^m:ℕ):ℝ)
  good := W.good
  matrix ξ :=
    M.windowEntries W.a (2^m) ξ (M.lineKernel W.L) W.V *
      M.lineDesign W.a.2.1 (2^m) (M.geometry.incidenceOutputWindow W.V (2^m) W.a)
        (fun r (z : Fin n × J) => (Real.sqrt (M.windowRowWeight B (2^m)):ℂ) *
          (star ((bandPair (W.D ξ) z.1).2 r) * χ z.2 r))

theorem adjointBlock_represents (hb : M.IsIncidenceRadius B) :
    (W.adjointBlock n χ).Represents B (fun z r i =>
      M.lineField false z.1 (χ z.2) W.L
        (M.rowXY ((W.a.1+i.val,W.a.2.1+r.1.val),r.2.val))) := by
  intro ξ hξ r z
  exact M.line_fields_adjoint hb W.a (2^m) ξ W.V W.L (W.D ξ) (W.matchList ξ hξ)
    (W.cover ξ hξ) z.1 (χ z.2) (Real.sqrt (M.windowRowWeight B (2^m)):ℂ) r.1 r.2

omit [M.AxisLaws] in
theorem directBlock_represents :
    (W.directBlock n χ).Represents B (fun z r j =>
      M.lineField true z.1 (χ z.2) W.L
        (M.rowYX ((W.a.1+r.1.val,W.a.2.1+j.val),r.2.val))) := by
  intro ξ hξ r z
  exact M.line_fields_direct W.a (2^m) ξ W.V W.L (W.D ξ) (W.matchList ξ hξ)
    z.1 (χ z.2) (Real.sqrt (M.windowRowWeight B (2^m)):ℂ) r.1 r.2

end LineWindow

omit [M.AxisLaws] in
/-- Within one family of triples, level and plane are fixed. A line index
and one physical row recover the chart, the horizontal sample and the vertical label. -/
theorem line_slot_injective {t : ℕ} (ht : 0 < t) (first : Bool) (γ : Origins)
    (S : Finset Triple) {k : ℕ} {q : ℤ} (hk : ∀ j ∈ S, j.1 = k)
    (hq : ∀ j ∈ S, j.2.1+j.2.2.1+j.2.2.2 = q)
    (V : ↥S → Finset M.SampleVertical) :
    Function.Injective (fun u : Σ j : S, Fin t × ↥(V j) =>
      let a := grid γ t u.1.val
      let b := if first then u.1.val.2.2.1 else u.1.val.2.1
      (b,windowStart first a + u.2.1.val,u.2.2.val)) := by
  rintro ⟨j,i,u⟩ ⟨l,r,v⟩ h
  have hl := (hk j.val j.property).trans (hk l.val l.property).symm
  have hh := (hq j.val j.property).trans (hq l.val l.property).symm
  have he : j = l ∧ i = r ∧ u.val = v.val := by
    cases first
    · simp only [Bool.false_eq_true,ite_false,windowStart,grid,Prod.mk.injEq] at h
      have hy := windowIndex_eq γ.2.1 ht j.val.2.2.1 l.val.2.2.1 i r h.2.1
      exact ⟨Subtype.ext (Prod.ext hl (Prod.ext h.1 (Prod.ext hy (by omega)))),
        Fin.ext (by have h' := h.2.1; rw [hy] at h'; omega),h.2.2⟩
    · simp only [ite_true,windowStart,grid,Prod.mk.injEq] at h
      have hx := windowIndex_eq γ.1 ht j.val.2.1 l.val.2.1 i r h.2.1
      exact ⟨Subtype.ext (Prod.ext hl (Prod.ext hx (Prod.ext h.1 (by omega)))),
        Fin.ext (by have h' := h.2.1; rw [hx] at h'; omega),h.2.2⟩
  obtain ⟨rfl,rfl,he⟩ := he
  rw [Subtype.ext he]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions

theorem lineSlot_sum {A : Type} [Fintype A] (R : A → Type) [∀ a, Fintype (R a)]
    {n : ℕ} (f : (Σ a, R a) → Fin n) (hf : Function.Injective f)
    (g : Fin n → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ a, ∑ r, g (f ⟨a,r⟩)) ≤ ∑ x, g x := by
  rw [← Fintype.sum_sigma (fun p => g (f p)),← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hg x)

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- The slot records a physical line independently of the vertical origin.
Its injectivity is the disjointness used in the line sum. -/
structure LineFamily (I Ω : Type) (N : ℕ) where
  levels : LineTower Ω N
  h : I → ℕ → Ω → ℂ
  size : ℕ → ℕ
  block : ∀ k, Fin (size k) → M.LineBlock I (levels.m k)
  slot : ∀ k, (Σ a, (block k a).R) → Fin (levels.G k).r
  unique : ∀ k, Function.Injective (slot k)

namespace LineFamily

variable {M} {I Ω : Type} [Fintype I] [Fintype Ω] {N : ℕ} (G : M.LineFamily I Ω N)

structure Bounds (B : ℕ) (H U V : ℝ) : Prop where
  uniform : ∀ i k x, ‖G.h i k x‖ ≤ H
  energy : ∀ i k, ∑ x, ‖G.h i k x‖^2 ≤ U
  variation : ∀ i, (∑ k ∈ range N, ∑ x, ‖G.h i (k+1) x - G.h i k x‖) ≤ V
  represents : ∀ k ∈ range N, ∀ a, (G.block k a).Represents B
    (fun i r => (G.levels.G k).read (G.h i k) (G.slot k ⟨a,r⟩))

def cost := ∑ k ∈ range N, ∑ a, (G.block k a).integral

def total (k : ℕ) := ∑ i, ∑ x, (G.levels.G k).budget (G.h i k) x

omit [Fintype Ω] in
theorem total_nonneg (k : ℕ) : 0 ≤ G.total k :=
  sum_nonneg fun i _ => sum_nonneg fun x _ => (G.levels.G k).budget_nonneg (G.h i k) x

theorem total_le {B : ℕ} {H U V : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : G.Bounds B H U V) :
    ∑ k ∈ range N, G.total k ≤ Fintype.card I * (2*U + 2*(U+2*H*V)) := by
  unfold total
  rw [sum_comm]
  refine (sum_le_sum fun i _ => G.levels.budget_sum _ hH hU hV (h.uniform i)
    (h.energy i) (h.variation i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end LineFamily

variable [M.AxisLaws]

set_option maxHeartbeats 1700000 in
theorem line_family_bound :
    ∃ C ≥ (0:ℝ), ∀ {B}, M.IsIncidenceRadius B → ∀ {I Ω : Type} [Fintype I] [Fintype Ω]
      {N : ℕ} (G : M.LineFamily I Ω N) {H U V : ℝ},
      0 ≤ H → 0 ≤ U → 0 ≤ V → G.Bounds B H U V →
      G.cost ≤ ENNReal.ofReal (C * (Fintype.card I * (2*U + 2*(U+2*H*V)))) := by
  obtain ⟨C,hC,hi⟩ := M.line_block_integral
  refine ⟨C,hC,?_⟩
  intro B hb I Ω _ _ N G H U V hH hU hV h
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (G.total_le hH hU hV h) hC))
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hC (G.total_nonneg k))]
  refine sum_le_sum fun k hk => ?_
  let R (a) := (G.block k a).R
  let _ : ∀ a, Fintype (R a) := fun a => (G.block k a).finite
  let f (i : I) (a : Fin (G.size k)) (r : R a) :=
    (G.levels.G k).budget (G.h i k) (G.slot k ⟨a,r⟩)
  have hf (i a r) : 0 ≤ f i a r := (G.levels.G k).budget_nonneg _ _
  have ht (a) : (G.block k a).integral ≤ ENNReal.ofReal (C * ∑ i, ∑ r : R a, f i a r) :=
    hi hb (G.block k a) (h.represents k hk a)
  refine (sum_le_sum (s := univ) fun a _ => ht a).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg hC (sum_nonneg fun i _ =>
    sum_nonneg fun r _ => hf i a r)),← mul_sum,sum_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => lineSlot_sum R (G.slot k) (G.unique k) _
      ((G.levels.G k).budget_nonneg (G.h i k))) hC)

set_option maxHeartbeats 1500000 in
/-- Summing the two Hilbert–Schmidt energies incurs one factor for the
number of retained columns, with no factor for the number of levels. -/
theorem line_square :
    ∃ C ≥ (0:ℝ), ∀ {B}, M.IsIncidenceRadius B → ∀ {ι κ X Y : Type}
      [Fintype ι] [Fintype κ] [Fintype X] [Fintype Y] {N r Q : ℕ}
      (F : M.LineFamily (Fin r × RetainedLabel ι Q) X N)
      (G : M.LineFamily (Fin r × RetainedLabel κ Q) Y N) {H U V A : ℝ},
      0 ≤ H → 0 ≤ U → 0 ≤ V → 0 ≤ A →
      F.Bounds B H (U*A) (V*A) → G.Bounds B H (U*A) (V*A) →
      F.cost + G.cost ≤ ENNReal.ofReal (C *
        ((r*(Q^(Fintype.card ι+1)+Q^(Fintype.card κ+1)):ℕ):ℝ) *
        (2*U+2*(U+2*H*V)) * A) := by
  obtain ⟨C,hC,h⟩ := M.line_family_bound
  refine ⟨C,hC,?_⟩
  intro B hB ι κ X Y _ _ _ _ N r Q F G H U V A hH hU hV hA hf hg
  have hu := mul_nonneg hU hA
  have hv := mul_nonneg hV hA
  refine (add_le_add (h hB F hH hu hv hf) (h hB G hH hu hv hg)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← mul_add,← add_mul,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,← Nat.cast_add,← Nat.mul_add]
  have hc := Nat.mul_le_mul_left r (Nat.add_le_add (retainedLabel_card ι Q) (retainedLabel_card κ Q))
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (by positivity)) hC).trans_eq ?_
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def fittedTotal (R : Finset Triple) (f : Triple → Ω → ℝ) :=
  ∑ p ∈ R, ∫⁻ ξ, ENNReal.ofReal (f p ξ) ∂μ

theorem fittedTotal_le (R : Finset Triple) (g x y z : Triple → Ω → ℝ)
    {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ p ξ, 0 ≤ x p ξ) (hy : ∀ p ξ, 0 ≤ y p ξ) (hz : ∀ p ξ, 0 ≤ z p ξ)
    (mx : ∀ p ∈ R, Measurable (x p)) (mz : ∀ p ∈ R, Measurable (z p))
    (h : ∀ p ∈ R, ∀ ξ, g p ξ ≤ c*(a*(x p ξ+y p ξ)+b*z p ξ)) :
    fittedTotal μ R g ≤ ENNReal.ofReal c *
      (ENNReal.ofReal a * (fittedTotal μ R x + fittedTotal μ R y) +
        ENNReal.ofReal b * fittedTotal μ R z) := by
  unfold fittedTotal
  rw [← sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← lintegral_add_left (mx p hp).ennreal_ofReal,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal b) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ (g := fun ξ => ENNReal.ofReal b * ENNReal.ofReal (z p ξ))
      (measurable_const.mul (mz p hp).ennreal_ofReal),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.ofReal_add (hx p ξ) (hy p ξ),← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha (add_nonneg (hx p ξ) (hy p ξ))) (mul_nonneg hb (hz p ξ)),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h p hp ξ)

theorem fittedTotal_bound {R : Finset Triple} {g x y z : Triple → Ω → ℝ}
    {c σ A H V : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hA : 0 ≤ A) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hx : ∀ p ξ, 0 ≤ x p ξ) (hy : ∀ p ξ, 0 ≤ y p ξ) (hz : ∀ p ξ, 0 ≤ z p ξ)
    (mx : ∀ p ∈ R, Measurable (x p)) (mz : ∀ p ∈ R, Measurable (z p))
    (h : ∀ p ∈ R, ∀ ξ, g p ξ ≤ c*(σ*(x p ξ+y p ξ)+(2*σ⁻¹)*z p ξ))
    (hxy : fittedTotal μ R x + fittedTotal μ R y ≤ ENNReal.ofReal (A*V))
    (hq : fittedTotal μ R z ≤ ENNReal.ofReal (H*σ^2*V)) :
    fittedTotal μ R g ≤ ENNReal.ofReal (c*(A+2*H)*σ*V) := by
  refine (fittedTotal_le μ R g x y z hc hσ.le (by positivity) hx hy hz mx mz h).trans ?_
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right hxy _) (mul_le_mul_right hq _)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hσ.le,← ENNReal.ofReal_mul (show 0 ≤ 2*σ⁻¹ by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hc]
  congr 1
  field_simp

namespace GradedModel.LineFamily

variable {d : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
  {I X : Type} [Fintype I] {N : ℕ} (F : M.LineFamily I X N)

/-- Each contributing triple uses one block, and distinct triples use
distinct blocks. The first component of the block index is its level. -/
def Covers (R : Finset Triple) (x : Triple → M.CutoffVertical → ℝ) : Prop :=
  ∃ f : ↥R → Σ k, Fin (F.size k), Function.Injective f ∧ ∀ p,
    (f p).1 < N ∧ ∀ ξ, x p.val ξ ≤ (F.block (f p).1 (f p).2).cost ξ

theorem covers_bound {R : Finset Triple} {x : Triple → M.CutoffVertical → ℝ} (h : F.Covers R x) :
    letI := M.finiteIndex
    fittedTotal volume R x ≤ F.cost := by
  let := M.finiteIndex
  obtain ⟨f,hf,h⟩ := h
  let T := (range N).sigma (fun k => (univ : Finset (Fin (F.size k))))
  let b (i : Σ k, Fin (F.size k)) := (F.block i.1 i.2).integral
  have hh : F.cost = ∑ i ∈ T, b i := by
    unfold T
    rw [Finset.sum_sigma]
    rfl
  have hs : R.attach.image f ⊆ T := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact mem_sigma.mpr ⟨mem_range.mpr (h p).1,mem_univ _⟩
  rw [hh]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => bot_le))
  rw [sum_image hf.injOn,fittedTotal,← sum_attach R]
  exact sum_le_sum fun p _ => lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ((h p).2 ξ)

end GradedModel.LineFamily
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X Y I Z : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype Z]

theorem rectangular_trace_hs (A : Matrix X Y ℂ) (B : Matrix Y X ℂ) :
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

variable [DecidableEq X] [DecidableEq I] [DecidableEq Y] [DecidableEq Z]
  (L : Matrix X I ℂ) {η : ℝ} (hη : 0 < η)

def fittedSolver : Matrix I X ℂ :=
  Matrix.toEuclideanLin.symm (wholeSolver L.toEuclideanLin.toContinuousLinearMap hη).toLinearMap

def fittedLeft : Matrix X X ℂ := 1-L*fittedSolver L hη

def fittedResidual (P : Matrix X Z ℂ) := fittedLeft L hη * P

def fittedPart (P : Matrix X Z ℂ) := L*fittedSolver L hη*P

omit [Fintype Z] [DecidableEq Z] in
theorem fitted_decomposition (P : Matrix X Z ℂ) :
    P = fittedPart L hη P + fittedResidual L hη P := by
  rw [fittedPart,fittedResidual,fittedLeft,Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]

theorem fittedSolver_eq :
    (fittedSolver L hη).toEuclideanLin.toContinuousLinearMap =
      wholeSolver L.toEuclideanLin.toContinuousLinearMap hη := by
  rw [fittedSolver,LinearEquiv.apply_symm_apply]
  rfl

theorem fittedLeft_eq :
    (fittedLeft L hη).toEuclideanLin.toContinuousLinearMap =
      wholeLeft L.toEuclideanLin.toContinuousLinearMap hη := by
  rw [fittedLeft,map_sub,Matrix.toLpLin_one,toEuclideanLin_mul,fittedSolver,
    LinearEquiv.apply_symm_apply]
  rfl

theorem fittedResidual_eq (P : Matrix X Z ℂ) :
    (fittedResidual L hη P).toEuclideanLin.toContinuousLinearMap =
      wholeResidual L.toEuclideanLin.toContinuousLinearMap hη
        P.toEuclideanLin.toContinuousLinearMap := by
  rw [fittedResidual,toEuclideanLin_mul,wholeResidual_eq,← fittedLeft_eq]
  rfl

theorem fittedSolver_hs (T : Matrix Y I ℂ) :
    Real.sqrt (matrixHSsq (T*fittedSolver L hη)) ≤
      (2*Real.sqrt η)⁻¹ * Real.sqrt (matrixHSsq T) := by
  refine (Real.sqrt_le_sqrt (matrixHSsq_mul_le_right T (fittedSolver L hη))).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),fittedSolver_eq]
  exact mul_le_mul_of_nonneg_right (wholeSolver_norm _ hη) (by positivity)

theorem fittedLeft_hs (T : Matrix X Y ℂ) :
    Real.sqrt (matrixHSsq ((fittedLeft L hη)ᴴ*T)) ≤ Real.sqrt (matrixHSsq T) := by
  apply Real.sqrt_le_sqrt
  refine (matrixHSsq_mul_le _ _).trans ?_
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_toContinuousLinearMap,
    LinearIsometryEquiv.norm_map,fittedLeft_eq]
  exact mul_le_of_le_one_left (matrixHSsq_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (wholeLeft_norm _ hη))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X Y Z I J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
  (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ) (D : Matrix Z Z ℂ)
  (L : Matrix X I ℂ) (R : Matrix Y J ℂ) {η : ℝ} (hη : 0 < η)

def firstFittedTrace := ((fittedPart L hη P)ᴴ*T*S*D).trace

def secondFittedTrace := ((fittedResidual L hη P)ᴴ*T*fittedPart R hη S*D).trace

def fittedTraceError :=
  ‖firstFittedTrace P T S D L hη‖ + ‖secondFittedTrace P T S D L R hη‖

theorem fitted_trace_split :
    (Pᴴ*T*S*D).trace = firstFittedTrace P T S D L hη + secondFittedTrace P T S D L R hη +
      ((fittedResidual L hη P)ᴴ*T*fittedResidual R hη S*D).trace := by
  unfold firstFittedTrace secondFittedTrace
  rw [add_assoc,← trace_add,← Matrix.add_mul,← Matrix.mul_add,← fitted_decomposition,
    ← trace_add,← Matrix.add_mul,← Matrix.add_mul,← Matrix.add_mul,
    ← Matrix.conjTranspose_add,← fitted_decomposition]

omit [DecidableEq Y] in
theorem firstFittedTrace_eq :
    firstFittedTrace P T S D L hη = ((Tᴴ*L*fittedSolver L hη)ᴴ*(S*D*Pᴴ)).trace := by
  simp only [firstFittedTrace,fittedPart,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Pᴴ]
  simp only [Matrix.mul_assoc]

/-- Cycling moves the left contraction next to the second line factor.
The diagonal need not be real for this identity. -/
theorem secondFittedTrace_eq :
    secondFittedTrace P T S D L R hη =
      ((fittedLeft L hη)ᴴ*(T*R*fittedSolver R hη)*(S*D*Pᴴ)).trace := by
  simp only [secondFittedTrace,fittedPart,fittedResidual,conjTranspose_mul,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Pᴴ]
  simp only [Matrix.mul_assoc]

theorem fitted_trace_pointwise :
    fittedTraceError P T S D L R hη ≤
      (2*Real.sqrt η)⁻¹ * (Real.sqrt (matrixHSsq (Tᴴ*L))+Real.sqrt (matrixHSsq (T*R))) *
        Real.sqrt (matrixHSsq (S*D*Pᴴ)) := by
  rw [fittedTraceError,firstFittedTrace_eq,secondFittedTrace_eq,mul_add,add_mul]
  refine add_le_add ((rectangular_trace_hs _ _).trans ?_) ((rectangular_trace_hs _ _).trans ?_)
  · rw [matrixHSsq_conjTranspose]
    exact mul_le_mul_of_nonneg_right (fittedSolver_hs L hη _) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      ((fittedLeft_hs L hη _).trans (fittedSolver_hs R hη _)) (by positivity)

theorem fittedTraceError_nonneg :
    0 ≤ fittedTraceError P T S D L R hη := add_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem fitted_young {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ σ*a + σ⁻¹*b := by
  have hs := sq_nonneg (σ*Real.sqrt a - Real.sqrt b)
  rw [sub_sq,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] at hs
  apply le_of_mul_le_mul_left _ hσ
  rw [mul_add,← mul_assoc σ σ⁻¹,mul_inv_cancel₀ hσ.ne']
  linarith [mul_nonneg (sq_nonneg σ) ha]

theorem fitted_trace_young {σ : ℝ} (hσ : 0 < σ) :
    fittedTraceError P T S D L R hη ≤
      (2*Real.sqrt η)⁻¹ * (σ*(matrixHSsq (Tᴴ*L)+matrixHSsq (T*R)) +
        (2*σ⁻¹)*matrixHSsq (S*D*Pᴴ)) := by
  refine (fitted_trace_pointwise P T S D L R hη).trans ?_
  rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (fitted_young hσ (matrixHSsq_nonneg _) (matrixHSsq_nonneg _))
    (fitted_young hσ (matrixHSsq_nonneg _) (matrixHSsq_nonneg _))).trans_eq ?_
  ring

end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

/-- The two regularized fits use design matrices on the full translated rows. -/
structure FittedTest {X : Type} (U W : Finset X) (I J : Type) where
  good : Prop
  T : Matrix U W ℂ
  L : Matrix U I ℂ
  R : Matrix W J ℂ

namespace FittedTest

variable {X I J : Type} {U W : Finset X} [Fintype I] [Fintype J]
  (D : FittedTest U W I J) (m : ℝ)

def leftCost := if D.good then m * matrixHSsq (D.Tᴴ*D.L) else 0

def rightCost := if D.good then m * matrixHSsq (D.T*D.R) else 0

omit [Fintype J] in
theorem leftCost_nonneg (hm : 0 ≤ m) : 0 ≤ D.leftCost m := by
  unfold leftCost
  split
  · exact mul_nonneg hm (matrixHSsq_nonneg _)
  · exact le_rfl

omit [Fintype I] in
theorem rightCost_nonneg (hm : 0 ≤ m) : 0 ≤ D.rightCost m := by
  unfold rightCost
  split
  · exact mul_nonneg hm (matrixHSsq_nonneg _)
  · exact le_rfl

variable {η : ℝ} (hη : 0 < η) (Z : Finset ℤ) (P S : X × ℤ → ℂ) (w : ℤ → ℂ)

def error :=
  if D.good then m * fittedTraceError (rowOperator U Z U.card P) D.T (rowOperator W Z W.card S)
    (Matrix.diagonal fun z => w z.val) D.L D.R hη else 0

theorem error_le (hm : 0 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    D.error m hη Z P S w ≤ (2*Real.sqrt η)⁻¹ *
      (σ*(D.leftCost m+D.rightCost m)+(2*σ⁻¹)*(m*productHSCost U W Z U.card W.card P S w)) := by
  unfold error leftCost rightCost
  by_cases h : D.good
  · simp only [h,ite_true]
    unfold productHSCost
    refine (mul_le_mul_of_nonneg_left (fitted_trace_young _ _ _ _ _ _ _ hσ) hm).trans_eq ?_
    ring
  · simp only [h,ite_false]
    have hQ := productHSCost_nonneg U W Z U.card W.card P S w
    positivity

end FittedTest

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] {B L K : ℕ} {γ : Origins}
  {I J : Type} [Fintype I] [Fintype J]

def fittedRows (B L K : ℕ) (γ : Origins) (first : Bool) (p : Triple) (ξ : M.CutoffVertical) :=
  M.quarticRows B γ L K first p.1 p.2.2.2 (p,ξ)

def fittedMass (L K : ℕ) (p : Triple) : ℝ := (scale L K p.1:ℝ)^M.homogeneousDimension

omit [M.ProductLaws] in
theorem fittedMass_nonneg (p : Triple) : 0 ≤ M.fittedMass L K p := by
  unfold fittedMass
  positivity

abbrev FitFamily (B L K : ℕ) (γ : Origins) (I J : Type) :=
  ∀ (p : Triple) (ξ : M.CutoffVertical), FittedTest (M.fittedRows B L K γ true p ξ)
    (M.fittedRows B L K γ false p ξ) I J

variable (D : M.FitFamily B L K γ I J) (P S : ℕ → M.EntryKernel)

def fitLeftCost (p : Triple) (ξ : M.CutoffVertical) :=
  (D p ξ).leftCost (M.fittedMass L K p)

def fitRightCost (p : Triple) (ξ : M.CutoffVertical) :=
  (D p ξ).rightCost (M.fittedMass L K p)

def fitError {η : ℝ} (hη : 0 < η) (p : Triple) (ξ : M.CutoffVertical) :=
  (D p ξ).error (M.fittedMass L K p) hη (shiftedTestColumn L K γ.2.2 p.1 p.2.2.2)
    (P p.1) (S p.1) (translatedSign 1 L K γ.2.2 p.1 p.2.2.2)

theorem translatedProductCost_nonneg (p : Triple) (ξ : M.CutoffVertical) :
    0 ≤ M.translatedProductCost B L K γ P S p ξ :=
  mul_nonneg (M.fittedMass_nonneg p) (productHSCost_nonneg _ _ _ _ _ _ _ _)

theorem translatedProductCost_measurable (hL : 2 ≤ L) (p : Triple) :
    Measurable (M.translatedProductCost B L K γ P S p) := by
  let := M.finiteIndex
  let := M.countable_incidenceRow
  let a := grid γ (scale L K p.1) p
  have ht := truncationScale_pos hL K p.1
  exact measurable_of_finite_windows (M.fittedRows B L K γ true p) (M.fittedRows B L K γ false p)
    (M.translatedRows_measurable B true a ht) (M.translatedRows_measurable B false a ht)
    (fun U W _ => M.testingCost L K γ.2.2 P S (translatedSign 1 L K γ.2.2)
      p.1 p.2.2.2 U W) (fun _ _ => measurable_const)

theorem fitError_le {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (p : Triple) (ξ : M.CutoffVertical) :
    M.fitError D P S hη p ξ ≤ (2*Real.sqrt η)⁻¹ *
      (σ*(M.fitLeftCost D p ξ + M.fitRightCost D p ξ) +
        (2*σ⁻¹)*M.translatedProductCost B L K γ P S p ξ) :=
  (D p ξ).error_le _ hη _ _ _ _ (M.fittedMass_nonneg p) hσ

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 1500000 in
/-- Sum the absolute values of the two fitted traces. The constant
multiplying σ is independent of the test depth, the finite family of
triples, the kernels and σ. The remaining trace is given by fitted_trace_split. -/
theorem fitted_trace {B : ℕ} (hB : M.IsIncidenceRadius B) (C₀ : ℕ) :
    letI := M.finiteIndex
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → 2 ∣ L →
    ∃ C H : ℝ, 0 ≤ C ∧ 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ η : ℝ}, 0 < σ → ∀ hη : 0 < η, ∀ (γ : Origins) (R : Finset Triple),
    (∀ p ∈ R, Allowed L K C₀ γ p) →
    ∀ {ι κ X Y : Type} [Fintype ι] [Fintype κ] [Fintype X] [Fintype Y] {N r Q : ℕ}
      (W : M.FitFamily B L K γ (Fin r × RetainedLabel ι Q) (Fin r × RetainedLabel κ Q))
      (A : M.LineFamily (Fin r × RetainedLabel ι Q) X N)
      (E : M.LineFamily (Fin r × RetainedLabel κ Q) Y N) {M₀ U V : ℝ},
      0 ≤ M₀ → 0 ≤ U → 0 ≤ V →
      A.Bounds B M₀ (U*M.bandVolume D) (V*M.bandVolume D) →
      E.Bounds B M₀ (U*M.bandVolume D) (V*M.bandVolume D) →
      A.Covers R (M.fitLeftCost W) → E.Covers R (M.fitRightCost W) →
      (∀ p ∈ R, Measurable (M.fitLeftCost W p)) →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let n := r*(Q^(Fintype.card ι+1)+Q^(Fintype.card κ+1))
    let b := C*(n:ℝ)*(2*U+2*(U+2*M₀*V))
    fittedTotal volume R (M.fitError W P S hη) ≤
      ENNReal.ofReal ((2*Real.sqrt η)⁻¹*(b+2*H)*σ*M.bandVolume D) := by
  let := M.finiteIndex
  obtain ⟨L₀,hl,hq⟩ := M.window_quartic hB.1 C₀
  obtain ⟨C,hC,hs⟩ := M.line_square
  refine ⟨L₀,hl,?_⟩
  intro L hL h₀ hd
  obtain ⟨H,hH,hq⟩ := hq hL h₀ hd
  refine ⟨C,H,hC,hH,?_⟩
  intro D K hD F G hF hf hG hg σ η hσ hη γ R hR ι κ X Y _ _ _ _ N r Q W A E M₀ U V
    hM₀ hU hV ha he hA hE hm P S n b
  have hv : 0 ≤ M.bandVolume D :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hb : 0 ≤ b := by unfold b; positivity
  have hxy := (add_le_add (A.covers_bound hA) (E.covers_bound hE)).trans
    (hs hB A E hM₀ hU hV hv ha he)
  exact fittedTotal_bound volume (by positivity) hσ hb hH.le hv
    (fun p ξ => (W p ξ).leftCost_nonneg _ (M.fittedMass_nonneg p))
    (fun p ξ => (W p ξ).rightCost_nonneg _ (M.fittedMass_nonneg p))
    (M.translatedProductCost_nonneg P S) hm
    (fun p _ => M.translatedProductCost_measurable P S hL p)
    (fun p _ => M.fitError_le W P S hη hσ p) hxy (hq hD F G hF hf hG hg hσ γ R hR)

end NilpotentActions.GradedModel
end
