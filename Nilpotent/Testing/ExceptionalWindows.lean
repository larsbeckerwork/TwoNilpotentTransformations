module

public import Nilpotent.Testing.GridCoordinates
public import Nilpotent.Testing.ThreeBands

/-!
# Short scales and windows meeting a changed cell

When a list changes, mark the corresponding physical cell. The packing
estimate for these marks controls the number of nearby windows. The direct
bounds here account for both short scales and the exceptional windows at
longer scales.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def shiftedBase (γ : Origins) (t : ℕ) (i : ℤ × ℤ) :=
  M.testAnchor (γ.1+i.1*t,γ.2.1+i.2*t,0)

def shiftedAnchor (γ : Origins) (t : ℕ) (i : M.OriginChartIndex) :=
  (M.verticalLatticeDilate t i.2).val * M.shiftedBase γ t i.1

def shiftedOriginChart (γ : Origins) (t : ℕ) (i : M.OriginChartIndex) :=
  (M.originChart t ((0,0),i.2)).map (Equiv.mulRight (M.shiftedBase γ t i.1)).toEmbedding

theorem shiftedOriginChart_card (γ : Origins) (t : ℕ) (i : M.OriginChartIndex) :
    (M.shiftedOriginChart γ t i).card = t^M.homogeneousDimension := by
  rw [shiftedOriginChart,card_map,originChart_card]

theorem shiftedOriginChart_indices (γ : Origins) {t : ℕ} (ht : 0 < t)
    (i : M.OriginChartIndex) (g : M.Point ℤ) (hg : g ∈ M.shiftedOriginChart γ t i) :
    (((M.horizontalHom g).toAdd.1-γ.1)/(t:ℤ),((M.horizontalHom g).toAdd.2-γ.2.1)/(t:ℤ)) =
      i.1 := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hg
  obtain ⟨⟨hx,hy⟩,_⟩ := (M.mem_originChart _ _ _ x).mp hx
  simp only [tileInterval,zero_mul,zero_add,one_mul] at hx hy
  rw [show (Equiv.mulRight (M.shiftedBase γ t i.1)).toEmbedding x = x * M.shiftedBase γ t i.1 from rfl,
    map_mul,toAdd_mul,
    shiftedBase,M.testAnchor_horizontal]
  refine Prod.ext ((mem_tileInterval_iff ht _ _).mp ((tileInterval_offset _ _ _).mp ?_))
    ((mem_tileInterval_iff ht _ _).mp ((tileInterval_offset _ _ _).mp ?_))
  · simp only [Prod.fst_add,mem_Ico] at hx ⊢
    omega
  · simp only [Prod.snd_add,mem_Ico] at hy ⊢
    omega

theorem shiftedOriginChart_disjoint (γ : Origins) {t : ℕ} (ht : 0 < t)
    {i j : M.OriginChartIndex} (hne : i ≠ j) :
    Disjoint (M.shiftedOriginChart γ t i) (M.shiftedOriginChart γ t j) := by
  refine disjoint_left.mpr fun g hi hj => hne ?_
  have h := (M.shiftedOriginChart_indices γ ht i g hi).symm.trans
    (M.shiftedOriginChart_indices γ ht j g hj)
  rw [shiftedOriginChart,mem_map_equiv,h] at hi
  rw [shiftedOriginChart,mem_map_equiv] at hj
  have hm := (M.originChart_partition ht _).unique hi hj
  have hs := congrArg Prod.snd hm
  exact Prod.ext h hs

theorem shiftedOriginChart_subset {A : ℝ} (hA : M.productTileRadius ≤ A) (γ : Origins)
    {t n : ℕ} (ht : 0 < t) (htn : (t:ℝ) ≤ 2^n) (i : M.OriginChartIndex)
    {z : M.Point ℤ} (hz : z ∈ M.shiftedOriginChart γ t i) :
    z ∈ M.representativeNeighborhood A n (M.shiftedAnchor γ t i) := by
  obtain ⟨g,hg,rfl⟩ := mem_map.mp hz
  have hb : M.originChartBase t (0,0) = 1 := by
    have ha (j : M.Index) : M.coordinateAxis j (0:ℤ) = 1 := by
      change M.coordinateAxis j (0:ℤ) = M.origin
      ext k
      simp [coordinateAxis,origin]
    simp only [originChartBase,zero_mul,yAxis,xAxis,ha,mul_one]
  have h := M.originChart_subset hA ht htn ((0,0),i.2) hg
  rw [originChartAnchor] at h
  dsimp only at h
  rw [hb,mul_one] at h
  change M.gaugeDist (M.latticeReal (g * M.shiftedBase γ t i.1))
    (M.latticeReal (M.shiftedAnchor γ t i)) < _
  rw [shiftedAnchor,M.latticeReal_mul,M.latticeReal_mul,M.gaugeDist_mul_right]
  exact h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

variable (γ : Origins)

def gridRepresentative (side : ProductTileSide) (s : ℕ) (i : M.OriginChartIndex) :=
  (M.shiftedOriginChart γ s i).map (M.productTilePoint side).symm.toEmbedding

theorem gridRepresentative_card (side : ProductTileSide) (s : ℕ) (i : M.OriginChartIndex) :
    (M.gridRepresentative γ side s i).card = s^M.homogeneousDimension := by
  rw [gridRepresentative,card_map,shiftedOriginChart_card]

theorem gridRepresentative_mem (side : ProductTileSide) (s : ℕ) (i : M.OriginChartIndex)
    {p : M.MatrixEntry} (hp : p ∈ M.gridRepresentative γ side s i) :
    M.productTilePoint side p ∈ M.shiftedOriginChart γ s i := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
  simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hx

def gridNeighborhood (A : ℝ) (s n : ℕ) (i : M.OriginChartIndex) :=
  M.representativeNeighborhood A n (M.shiftedAnchor γ s i)

structure GridCharts (A : ℝ) (L N D : ℕ) (P : ℝ) where
  T : Finset M.CellLabel
  marks : M.ChangeBudget T P D
  J : Finset M.BandKey
  n : ℕ → ℕ
  level : ∀ j ∈ J, j.1 ≤ N
  size : ∀ j ∈ J, scale L N j.1 = 2^n j.1
  exceptional : ∀ j ∈ J, M.markCrossing T (n j.1)
    (M.gridNeighborhood γ A (scale L N j.1) (n j.1) j.2)

omit γ in
theorem grid_packing {A : ℝ} (hA : M.productTileRadius ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ (side : ProductTileSide) {L N D : ℕ} {P : ℝ}, 2 ≤ L →
      ∀ (γ : Origins) (E : M.GridCharts γ A L N D P),
      let s (j : M.BandKey) := scale L N j.1
      M.ChartPacking side s (fun j => M.gridRepresentative γ side (s j) j.2) E.J (C*(P+1)) D := by
  have ha := M.productTileRadius_nonneg.trans hA
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hr : 0 < 2*M.gaugeConstant^2*(A+1) := by positivity
  obtain ⟨C,hC,h⟩ := M.changed_chart_packing (J := M.BandKey) hr
  refine ⟨C,hC,?_⟩
  intro side L N D P hL γ E s
  have hs (j) : 0 < s j := truncationScale_pos hL N j.1
  refine h side E.J s (fun j => E.n j.1) _
    (fun j => M.gridNeighborhood γ A (s j) (E.n j.1) j.2) E.marks E.size ?_ E.exceptional ?_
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
    exact disjoint_left.mpr fun p hp hq => disjoint_left.mp (M.shiftedOriginChart_disjoint γ (hs j) h₂)
      (M.gridRepresentative_mem γ side _ _ hp) (M.gridRepresentative_mem γ side _ _ hq)
  · intro j hj p hp x hx
    have he : (s j:ℝ) = 2^E.n j.1 := by exact_mod_cast E.size j hj
    rw [he]
    exact M.representativeNeighborhood_diameter _ _ hx (M.shiftedOriginChart_subset hA γ (hs j) he.le _
      (M.gridRepresentative_mem γ side _ _ hp))

/-- One fixed set of matrix entries contains every product window in the origin cube. -/
theorem grid_enlargement {A : ℝ} (hA : M.productTileRadius ≤ A) (side : ProductTileSide)
    {s n : ℕ} (hs : 0 < s) (he : s = 2^n) (i : M.OriginChartIndex) :
    ∃ W : Finset M.MatrixEntry, M.ChartEnlargement side s (M.bandRadius A) 1
      (M.gridRepresentative γ side s i) W (M.latticeReal (M.shiftedAnchor γ s i)) ∧
      (W.card:ℝ) ≤ M.matrixBallConstant (M.bandRadius A)*(s:ℝ)^M.homogeneousDimension ∧
      ∀ p, M.productTilePoint side p ∈ M.gridNeighborhood γ A s n i → p ∈ W := by
  have ht : (1:ℝ) ≤ s := by exact_mod_cast Nat.succ_le_of_lt hs
  have ht' : (s:ℝ) = 2^n := by exact_mod_cast he
  let g := M.latticeReal (M.shiftedAnchor γ s i)
  obtain ⟨W,hW,hc⟩ := M.matrixBall_window side ht (M.bandRadius_nonneg hA) g
  have hw (p) (hp : M.productTilePoint side p ∈ M.gridNeighborhood γ A s n i) : p ∈ W := by
    apply (hW p).mpr
    rw [ht']
    exact le_of_lt hp
  have hq : M.gridRepresentative γ side s i ⊆ W := fun p hp =>
    hw p (M.shiftedOriginChart_subset hA γ hs ht'.le i (M.gridRepresentative_mem γ side s i hp))
  refine ⟨W,⟨fun p hp => (hW p).mp (hq hp),fun p hp => (hW p).mp hp,?_⟩,hc,hw⟩
  have hc' := card_le_card hq
  rw [gridRepresentative_card] at hc'
  rw [one_mul]
  exact_mod_cast hc'

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

variable [M.AxisLaws]

set_option maxHeartbeats 1700000 in
theorem grid_exceptional_moment {A α c : ℝ} (hA : M.productTileRadius ≤ A)
    (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) :
    ∃ C ≥ (0:ℝ), ∀ (side : ProductTileSide) {L N D : ℕ} {P : ℝ} (hL : 2 ≤ L),
    scale L N 0 ≤ D → ∀ (γ : Origins) (E : M.GridCharts γ A L N D P) (F : M.EntryKernel),
    M.entrySupported (M.matrixBox D) F → (∀ p, ‖F p‖ ≤ 1) → ∀ σ : ℝ,
    let t (j : M.BandKey) := scale L N j.1
    let U (j : M.BandKey) := M.gridNeighborhood γ A (t j) (E.n j.1) j.2
    ∃ w : M.BandKey → ℝ, (∀ j ∈ E.J, 0 ≤ w j) ∧
      (∀ j ∈ E.J, ∀ X : Finset M.MatrixEntry,
        (∀ p ∈ X, M.productTilePoint side p ∈ U j) →
        c*(t j:ℝ)^M.homogeneousDimension ≤ X.card →
        (M.entryMeanSquare X (M.truncateLevels side hL N F σ (j.1+1)))^α ≤ w j) ∧
      (∑ j ∈ E.J, (t j:ℝ)^M.homogeneousDimension * w j) ≤
        C*(P+1)*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨B,hB,hpack⟩ := M.grid_packing hA
  let R := M.bandRadius A
  have hR := M.bandRadius_nonneg hA
  let K := M.matrixBallConstant R / c
  have hK : 0 ≤ K := div_nonneg (M.matrixBallConstant_nonneg hR) hc.le
  have hC := M.packedMassConstant_pos R 1 hα'
  refine ⟨K^α*M.packedMassConstant R 1 α*B,by positivity,?_⟩
  intro side L N D P hL hD γ E F hF hf σ t U
  have hs (j) : 0 < t j := truncationScale_pos hL N j.1
  choose! W hW hcard hmem using fun j hj => M.grid_enlargement γ hA side (hs j)
    (E.size j hj) j.2
  let Q (j : M.BandKey) := M.gridRepresentative γ side (t j) j.2
  let g (j : M.BandKey) := M.latticeReal (M.shiftedAnchor γ (t j) j.2)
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
      E.level (hpack side hL γ E) hW
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show 0 ≤ K^α by positivity)).trans_eq (by ring))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    change (t j:ℝ)^M.homogeneousDimension * (K^α*(1+(p j)^α)) ≤ K^α*((Q j).card*(1+(p j)^α))
    rw [show (Q j).card = (t j)^M.homogeneousDimension from M.gridRepresentative_card γ _ _ _,
      Nat.cast_pow]
    exact le_of_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def physicalProduct (B : ℕ) (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) :=
  (M.translatedRows B first a t ξ) ×ˢ univ.map (physicalWindowCols a t)

theorem nonzero_matrix_row (B : ℕ) (first : Bool) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (F : M.EntryKernel) (V : Finset M.SampleVertical)
    (hm : M.windowMatrix first B a t ξ (fun x z u => F ((x,u),z)) V ≠ 0) :
    ∃ p ∈ M.physicalProduct B first a t ξ, F p ≠ 0 := by
  by_contra! hn
  apply hm
  ext i j
  let r : M.IncidenceRow := (windowStart first a + i.1.val,i.2.val)
  simp only [windowMatrix,weightedKernelMatrix,windowKernelMatrix,Matrix.of_apply,
    windowKernelValue,Matrix.zero_apply]
  split
  · rename_i hr
    have ha : r ∈ M.translatedRows B first a t ξ := by
      rw [M.mem_translatedRows B first a ht]
      refine ⟨?_,hr⟩
      simp only [r,add_sub_cancel_left,mem_Ico]
      exact ⟨by positivity,by exact_mod_cast i.1.isLt⟩
    have he := hn (r,physicalWindowCols a t j)
      (mem_product.mpr ⟨ha,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩)
    change F ((windowStart first a+i.1.val,i.2.val),a.2.2+j.val) = 0 at he
    rw [he,mul_zero,zero_mul]
  · rw [mul_zero,zero_mul]

variable [M.AxisLaws]

theorem physical_product_box (hB : 0 < B) {C : ℝ} (hc : 0 ≤ C) (D : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {t N : ℕ}, 0 < t → t ≤ N → ∀ a : Origins,
      |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ C*t → ∀ ξ : M.CutoffVertical, ∀ first : Bool,
      ∀ p ∈ M.physicalProduct B first a t ξ, p ∈ M.matrixBox (D*N) →
      M.physicalProduct B first a t ξ ⊆ M.matrixBox (E*N) := by
  let G := M.gaugeConstant
  let R := M.physicalWindowRadius B C
  let H := G*(G*(R+R)+M.productTileRadius*D)
  let Z := max 2 (G*(2*G+1))
  have hg : 0 ≤ G := zero_le_one.trans M.one_le_gaugeConstant
  have hr : 0 ≤ R := M.physicalWindowRadius_nonneg hc
  have ha := M.productTileRadius_nonneg
  have hh : 0 ≤ H := by unfold H; positivity
  obtain ⟨E,he⟩ := exists_nat_ge (Z*H)
  refine ⟨E+1,by omega,?_⟩
  intro t N ht hN a hsum ξ first p hp hd q hq
  let s := if first then ProductTileSide.P else ProductTileSide.S
  obtain ⟨g,hs⟩ := M.translated_product_radius hB a ht ξ hsum first
  have hdist : M.gaugeDist (M.matrixPoint s q) (M.matrixPoint s p) ≤ G*(R+R)*N := by
    refine (M.gaugeDist_triangle _ g _).trans ?_
    rw [M.gaugeDist_symm g]
    refine (mul_le_mul_of_nonneg_left (add_le_add (hs q hq) (hs p hp)) hg).trans ?_
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) (by positivity)
  have hb := M.matrixBox_point_bound s hd
  rw [Nat.cast_mul] at hb
  have hx : M.gauge (M.matrixPoint s q) ≤ H*N := by
    have h := M.gaugeDist_triangle (M.matrixPoint s q) (M.matrixPoint s p) 1
    simp only [gaugeDist,inv_one,mul_one] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hdist hb) hg).trans_eq ?_)
    unfold H
    ring
  refine M.matrixPoint_mem_box s q (by positivity) hx ?_
  rw [← mul_assoc,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (he.trans (Nat.cast_le.mpr (Nat.le_succ _))) (Nat.cast_nonneg _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

theorem chart_entry (S : Finset (M.Point ℤ)) (H : M.Point ℤ → ℂ)
    (t : ℝ) (x y : M.IncidenceRow) (g : M.Point ℤ)
    (hx : M.incidenceRowX g = x) (hy : (M.incidenceRowY g).1 = y.1) (hg : H g ≠ 0 → g ∈ S) :
    (if (M.incidenceRowY g).2 = y.2 then H g/(t:ℂ) else 0) = M.incidenceEntry S H t x y := by
  unfold incidenceEntry
  rw [sum_eq_single g]
  · simp only [hx,true_and]
    exact if_congr ⟨fun h => Prod.ext hy h, fun h => congrArg Prod.snd h⟩ rfl rfl
  · intro e _ hn
    refine ite_eq_right ?_
    rintro ⟨ha,hb⟩
    exact hn (M.incidenceRowX_opp_injective (ha.trans hx.symm)
      ((congrArg Prod.fst hb).trans hy.symm))
  · intro hn
    rw [not_not.mp (mt hg hn)]
    simp

def incidenceSupport (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (V : Finset M.SampleVertical) :=
  (univ.image (fun i : (Fin t × ↥V) × Fin t =>
    M.windowSample a i.1.1 i.2 i.1.2.val)).filter fun e => M.residualEdge a t ξ R e ≠ 0

theorem windowEntries_support (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (V : Finset M.SampleVertical) :
    M.windowEntries a t ξ (M.fromTest R) V =
      M.incidenceWindow (M.incidenceSupport a t ξ R V) (M.residualEdge a t ξ R) t
        (M.windowLabel a.1 t V)
        (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow V t a)) := by
  ext i j
  simp only [incidenceWindow,windowEntries,finiteIncidenceEntries]
  obtain ⟨hx,hy⟩ := M.windowSample_rows a i.1 j.1 i.2.val
  have hy' := congrArg Prod.fst hy
  have he := M.chart_entry (M.incidenceSupport a t ξ R V) (M.residualEdge a t ξ R)
    t (M.windowLabel a.1 t V i) (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow V t a) j)
    _ hx hy' (fun h => mem_filter.mpr
      ⟨mem_image.mpr ⟨(i,j.1),mem_univ _,rfl⟩,h⟩)
  rw [← he,M.residualEdge_apply,hy]
  exact if_congr Subtype.ext_iff rfl rfl

variable [M.AxisLaws] [M.BracketLaws]

theorem windowEntries_schatten (hB : M.IsIncidenceRadius B) :
    ∃ m : ℕ, 4 ≤ m ∧ ∃ C ≥ (0:ℝ), ∀ {t : ℕ}, 0 < t →
      ∀ (R : M.TestEntry) {U : ℝ}, 0 ≤ U → (∀ x y, ‖R x y‖ ≤ U) →
      ∀ (a : Origins) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical),
      singularPower (2*m) (M.windowEntries a t ξ (M.fromTest R) V).toEuclideanLin ≤ C*U := by
  obtain ⟨m,hm,K,hK,h⟩ := M.band_schatten (le_max_left 1 (M.originWindowRadius B))
  obtain ⟨A,ha,hc⟩ := M.band_cutoff_bounds
  refine ⟨m,hm,K*A,by positivity,?_⟩
  intro t ht R U hu hr a ξ V
  rw [M.windowEntries_support,mul_assoc]
  refine h (by exact_mod_cast ht) _ (M.windowAnchor a t ξ) _ _ _
    ?_ (M.windowLabel_injective _ _ _) (M.windowLabel_injective _ _ _) (by positivity) ?_
  · intro e he
    obtain ⟨hs,hne⟩ := mem_filter.mp he
    obtain ⟨⟨⟨i,u⟩,j⟩,_,rfl⟩ := mem_image.mp hs
    rw [M.residualEdge_apply] at hne
    exact (M.windowSample_bound hB a ht ξ _ _ _ (fun hw => hne (by simp [hw]))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro e _
    rw [residualEdge,norm_mul]
    exact mul_le_mul ((hc _ _).1 e) (hr _ _) (norm_nonneg _) ha

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

def edgeNeighborhood (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) :=
  {e : M.Point ℤ | M.gaugeDist (M.latticeReal e) (M.windowAnchor a t ξ) ≤
    M.originWindowRadius B*t}

theorem incidenceSupport_sub (hB : M.IsIncidenceRadius B) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (V : Finset M.SampleVertical) :
    ∀ e ∈ M.incidenceSupport a t ξ 1 V, e ∈ M.edgeNeighborhood B a t ξ := by
  intro e he
  obtain ⟨hs,hne⟩ := mem_filter.mp he
  obtain ⟨⟨⟨i,u⟩,j⟩,_,rfl⟩ := mem_image.mp hs
  rw [M.residualEdge_apply] at hne
  exact M.windowSample_bound hB a ht ξ _ _ _ (fun hw => hne (by simp [hw]))

omit [M.AxisLaws] in
theorem windowEntries_universal (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (V : Finset M.SampleVertical) :
    M.windowEntries a t ξ (M.fromTest R) V =
      M.incidenceWindow (M.incidenceSupport a t ξ 1 V) (M.residualEdge a t ξ R) t
        (M.windowLabel a.1 t V)
        (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow V t a)) := by
  have h (g : M.Point ℤ) (hg : M.residualEdge a t ξ R g ≠ 0) :
      M.residualEdge a t ξ 1 g ≠ 0 := by
    have h₀ := left_ne_zero_of_mul (show M.bandCutoff (M.windowBandX a t ξ) (M.windowBandY a t) g * M.chartTest R g ≠ 0 from hg)
    change M.bandCutoff (M.windowBandX a t ξ) (M.windowBandY a t) g * (1:ℂ) ≠ 0
    rw [mul_one]
    exact h₀
  rw [M.windowEntries_support]
  ext i j
  unfold incidenceWindow incidenceEntry
  refine sum_subset ?_ ?_
  · exact fun g hg => mem_filter.mpr ⟨(mem_filter.mp hg).1,h g (mem_filter.mp hg).2⟩
  · intro g hg hn
    have hz : M.residualEdge a t ξ R g = 0 := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨(mem_filter.mp hg).1,hh⟩)
    simp [hz]

namespace ListResult

variable {M} {ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A D A' D' : ℝ}
  (W : M.ListResult ℓ K N H A D) (V : M.ListResult ℓ K N H A' D')

omit [M.AxisLaws] in
theorem bounded_common (k : ℕ) (hk : k ≤ K) (U : Set (M.Point ℤ))
    (h : ¬ M.markCrossing W.T (markDepth ℓ K k) U) :
    ∃ L, bandListBound ⌈D⌉₊ L ∧ ∀ e ∈ U, W.L (k+1) e = L ∧ W.L k e = L := by
  obtain ⟨L,hL⟩ := W.common k hk U h
  by_cases hu : U.Nonempty
  · obtain ⟨e,he⟩ := hu
    refine ⟨L,?_,hL⟩
    rw [← (hL e he).1]
    refine ⟨(Nat.cast_le (α := ℝ)).mp ?_,W.factors _ _⟩
    exact (le_trans (le_add_of_nonneg_left zero_le_one) (W.length _ _)).trans (Nat.le_ceil _)
  · exact ⟨[],⟨Nat.zero_le _,fun _ hp => by simp at hp⟩,fun e he => (hu ⟨e,he⟩).elim⟩

theorem window_products (hB : M.IsIncidenceRadius B) (k : ℕ) (hk : k ≤ K)
    (a : Origins) (ht : 0 < t) (ξ : M.CutoffVertical) (S : Finset M.SampleVertical)
    (h : ¬ M.markCrossing (W.T ∪ V.T) (markDepth ℓ K k) (M.edgeNeighborhood B a t ξ)) :
    ∃ f g : Fin (⌈D⌉₊ + ⌈D'⌉₊) → M.IncidenceRow → ℂ,
      (∀ i r, ‖f i r‖ ≤ 1) ∧ (∀ i r, ‖g i r‖ ≤ 1) ∧
      M.windowEntries a t ξ (M.fromTest (W.C (k+1) - V.C (k+1))) S =
        ∑ i, vertexWeighted (f i ∘ M.windowLabel a.1 t S)
          (fun j => star (g i (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow S t a) j)))
          (M.windowEntries a t ξ (M.fromTest 1) S) := by
  obtain ⟨L,hl,hL⟩ := W.bounded_common k hk _ fun hw =>
    h (M.band_mark_crossing (Or.inl hw))
  obtain ⟨L',hl',hL'⟩ := V.bounded_common k hk _ fun hv =>
    h (M.band_mark_crossing (Or.inr hv))
  let c := M.bandCutoff (M.windowBandX a t ξ) (M.windowBandY a t)
  let R := M.incidenceSupport a t ξ 1 S
  have hs := M.incidenceSupport_sub hB a ht ξ S
  obtain ⟨f,g,hf,hg,he⟩ := M.window_band_products (A := W.L (k+1)) (B := V.L (k+1))
    (S := R) hl hl' (fun e h => (hL e (hs e h)).1) (fun e h => (hL' e (hs e h)).1) t
    (M.windowLabel a.1 t S) (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow S t a)) c
  refine ⟨f,g,hf,hg,?_⟩
  have hc : M.residualEdge a t ξ 1 = c := by
    funext e
    change c e * 1 = c e
    rw [mul_one]
  have hw : M.residualEdge a t ξ (W.C (k+1)-V.C (k+1)) =
      fun e => c e * (M.bandKernel (W.L (k+1)) e - M.bandKernel (V.L (k+1)) e) := by
    funext e
    change c e * (M.chartTest (W.C (k+1)) e - M.chartTest (V.C (k+1)) e) = _
    rw [C,C,M.chart_listKernel,M.chart_listKernel]
    rfl
  rw [M.windowEntries_universal,hw,M.windowEntries_support,hc]
  exact he

end ListResult
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B t n : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def chartIndex (h : Triple) (m : M.SampleVertical) : M.OriginChartIndex :=
  ((h.2.1,h.2.2.1),m)

def chartAddress (h : Triple) (m : M.SampleVertical) : M.BandKey :=
  (h.1,M.chartIndex h m)

def chartVicinity (A : ℝ) (γ : Origins) (t n : ℕ) (h : Triple) (m : M.SampleVertical) :=
  M.gridNeighborhood γ A t n (M.chartIndex h m)

theorem chartVicinity_near {A R : ℝ} (hA : R ≤ A) (γ : Origins) (ht : 0 < t)
    (htn : t = 2^n) (h : Triple) {m : M.SampleVertical} {ξ : M.CutoffVertical}
    (hξ : ξ ∈ M.verticalOriginCube m) (e : M.Point ℤ)
    (he : M.gaugeDist (M.latticeReal e) (M.translatedCenter (grid γ t h) t ξ) ≤ R*t) :
    e ∈ M.chartVicinity A γ t n h m := by
  have ht' : (t:ℝ) = 2^n := by exact_mod_cast htn
  apply M.shiftedNeighborhood m (M.testAnchor (grid γ t h)) ht ht'.le ξ hξ e
  rw [← ht']
  exact he.trans (mul_le_mul_of_nonneg_right hA (by positivity))

variable [M.AxisLaws]

theorem physicalProduct_center {C : ℝ} (hB : 0 < B) (a : Origins)
    (ht : 0 < t) (ξ : M.CutoffVertical) (hc : |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ C*t)
    (first : Bool) :
    ∀ p ∈ M.physicalProduct B first a t ξ, M.gaugeDist
      (M.matrixPoint (if first then .P else .S) p) (M.translatedCenter a t ξ) ≤
        M.physicalWindowRadius B C*t := by
  let g := M.translatedCenter a t ξ
  rintro ⟨r,z⟩ hp
  obtain ⟨hh,hz⟩ := mem_product.mp hp
  obtain ⟨l,_,rfl⟩ := mem_map.mp hz
  have h₀ : M.gaugeDist (M.matrixPoint (if first then .P else .S) (r,a.2.2)) g ≤
      M.translatedRadius B C*t := by
    obtain ⟨hx,hu⟩ := (M.mem_translatedRows B first a ht ξ r).mp hh
    have hG := zero_le_one.trans M.one_le_gaugeConstant
    rw [gaugeDist,M.translatedBranch a ht]
    refine (M.gauge_mul _ _).trans ?_
    rw [M.gauge_dilate (by positivity : 0 < (t:ℝ))]
    refine (mul_le_mul_of_nonneg_left (add_le_add (M.quarticBase_bound hx hc _)
      (mul_le_mul_of_nonneg_left (M.quarticCube_gauge hB hu) (by positivity))) hG).trans_eq ?_
    unfold translatedRadius
    ring
  have h₁ : |(a.2.2:ℝ)-((physicalWindowCols a t l:ℤ):ℝ)| ≤ t := by
    change |(a.2.2:ℝ)-((a.2.2+(l.val:ℤ):ℤ):ℝ)| ≤ t
    rw [Int.cast_add,Int.cast_natCast,show (a.2.2:ℝ)-(a.2.2+l.val) = -(l.val:ℝ) by ring,
      abs_neg,abs_of_nonneg (by positivity)]
    exact_mod_cast l.isLt.le
  refine (M.gaugeDist_triangle _ (M.matrixPoint (if first then .P else .S) (r,a.2.2)) g).trans ?_
  rw [M.fitColumn_shift first r]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₀)
    (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq ?_
  unfold physicalWindowRadius
  ring

theorem physicalProduct_near {A C : ℝ} (hA : M.physicalWindowRadius B C ≤ A)
    (hB : 0 < B) (γ : Origins) (ht : 0 < t) (htn : t = 2^n) (h : Triple)
    {m : M.SampleVertical} {ξ : M.CutoffVertical} (hξ : ξ ∈ M.verticalOriginCube m)
    (hc : let a := grid γ t h; |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ C*t) (first : Bool) :
    ∀ p ∈ M.physicalProduct B first (grid γ t h) t ξ,
      M.productTilePoint (if first then .P else .S) p ∈ M.chartVicinity A γ t n h m :=
  fun p hp => M.chartVicinity_near hA γ ht htn h hξ _
    (M.physicalProduct_center hB _ ht ξ hc first p hp)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B E t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def boxOnes (E : ℕ) : M.SampleKernel :=
  fun x z u => if ((x,u),z) ∈ M.matrixBox E then 1 else 0

theorem physicalProduct_cover (B : ℕ) (first : Bool) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (hs : M.physicalProduct B first a t ξ ⊆ M.matrixBox E) :
    ∃ e : ↥(M.physicalProduct B first a t ξ) ↪
        ((Fin t × ↥(M.integerVerticalBox E)) × Fin t),
      ∀ p, M.windowKernelMatrix first B a t ξ (M.boxOnes E) (M.integerVerticalBox E)
        (e p).1 (e p).2 = 1 := by
  let U := M.physicalProduct B first a t ξ
  let V := M.integerVerticalBox E
  let f (q : (Fin t × ↥V) × Fin t) :=
    (M.physicalWindowRows first a t V q.1,physicalWindowCols a t q.2)
  have he (p : U) : ∃ q, f q = p.val ∧
      M.windowKernelMatrix first B a t ξ (M.boxOnes E) V q.1 q.2 = 1 := by
    obtain ⟨⟨⟨x,u⟩,z⟩,hp⟩ := p
    have hb := hs hp
    have hu : u ∈ V := ((M.mem_matrixBox E _).mp hb).2.2
    obtain ⟨hr,hz⟩ := mem_product.mp hp
    obtain ⟨l,_,rfl⟩ := mem_map.mp hz
    obtain ⟨hx,hw⟩ := (M.mem_translatedRows B first a ht ξ _).mp hr
    obtain ⟨hl,ht'⟩ := mem_Ico.mp hx
    change 0 ≤ x-windowStart first a at hl
    change x-windowStart first a < (t:ℤ) at ht'
    let i : Fin t := ⟨(x-windowStart first a).toNat,by omega⟩
    have hi : windowStart first a + i.val = x := by unfold i; simp [Int.toNat_of_nonneg hl]
    refine ⟨((i,⟨u,hu⟩),l),?_,?_⟩
    · change ((windowStart first a + i.val,u),physicalWindowCols a t l) = _
      rw [hi]
    · change (if M.windowVertical first a t ξ (windowStart first a + i.val,u) ∈ M.incidenceCube B
        then M.boxOnes E (windowStart first a + i.val) (physicalWindowCols a t l) u else 0) = 1
      rw [hi,ite_eq_left hw,boxOnes,ite_eq_left hb]
  choose e h₁ h₂ using he
  exact ⟨⟨e,fun p q h => Subtype.ext ((h₁ p).symm.trans ((congrArg f h).trans (h₁ q)))⟩,h₂⟩

theorem physicalProduct_mass (hB : 0 < B) (first : Bool) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (hs : M.physicalProduct B first a t ξ ⊆ M.matrixBox E) :
    1 ≤ matrixHSsq (M.windowMatrix first B a t ξ (M.boxOnes E) (M.integerVerticalBox E)) := by
  obtain ⟨e,he⟩ := M.physicalProduct_cover B first a ht ξ hs
  let A := M.windowKernelMatrix first B a t ξ (M.boxOnes E) (M.integerVerticalBox E)
  let w := M.windowRowWeight B t * (t:ℝ)⁻¹
  let f (q : (Fin t × ↥(M.integerVerticalBox E)) × Fin t) := w*‖A q.1 q.2‖^2
  have hw : 0 ≤ w := mul_nonneg (M.windowRowWeight_nonneg _ _) (by positivity)
  have hq : 0 < M.incidenceCubeMass B := M.incidenceCubeMass_pos hB
  have hc : ((M.physicalProduct B first a t ξ).card:ℝ) = M.incidenceCubeMass B*(t:ℝ)^M.homogeneousDimension :=
    M.translated_product_card _ _ _ _ _
  calc
    1 = ∑ p, f (e p) := by
      simp only [f,A,he,norm_one,one_pow,mul_one,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      rw [hc,show w = _ from M.windowRowWeight_mul B t,mul_inv_cancel₀ (by positivity)]
    _ = ∑ q ∈ univ.map e, f q := (sum_map _ _ _).symm
    _ ≤ ∑ q, f q := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg hw (sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type,windowMatrix,matrixHSsq_weighted
        (fun _ => M.windowRowWeight_nonneg _ _) (fun _ => by positivity)]

variable [M.AxisLaws]

theorem boxOnes_energy (hE : 1 ≤ E) (D : Finset (ℤ × ℤ × M.SampleVertical)) :
    M.physicalWindowEnergy (M.boxOnes E) D ≤ M.bandVolume E := by
  let f (p : ℤ × ℤ × M.SampleVertical) := ((p.1,p.2.2),p.2.1)
  have hf : Function.Injective f := by
    rintro ⟨x,z,u⟩ ⟨y,w,v⟩ h
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  let R := D.filter (fun p => f p ∈ M.matrixBox E)
  have hn : R.card ≤ (M.matrixBox E).card :=
    card_le_card_of_injOn f (fun _ hp => (mem_filter.mp hp).2) hf.injOn
  refine le_trans ?_ ((Nat.cast_le.mpr hn).trans (M.matrixBox_card_le hE))
  unfold physicalWindowEnergy boxOnes
  have h (p : Prop) [Decidable p] : ‖if p then (1:ℂ) else 0‖^2 = if p then (1:ℝ) else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [R,f,h,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_refl]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

theorem chart_matrix_trace {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ) (D : Matrix Z Z ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ Z)
      (P.toEuclideanLin.adjoint ∘ₗ T.toEuclideanLin ∘ₗ S.toEuclideanLin ∘ₗ D.toEuclideanLin) =
      (Pᴴ*T*S*D).trace := by
  have h : LinearMap.trace ℂ (EuclideanSpace ℂ Z) ((Pᴴ*T*S*D).toEuclideanLin) =
      (Pᴴ*T*S*D).trace := Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun Z ℂ).toBasis
  rw [← h,Matrix.mul_assoc,Matrix.mul_assoc,toEuclideanLin_mul,toEuclideanLin_mul,
    toEuclideanLin_mul,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]


theorem short_trace_pointwise {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ) (D : Matrix Z Z ℂ)
    {p C K σ H : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hD : ‖D‖ ≤ 1) (hT : singularPower p T.toEuclideanLin ≤ K)
    (hPS : tileCountingNorm P + tileCountingNorm S ≤ C*σ)
    (hH : 0 ≤ H) (hP : P ≠ 0 → 1 ≤ H) :
    ‖(Pᴴ*T*S*D).trace‖ ≤
      bandTraceFactor p C K σ * (2*H + (matrixHSsq P+matrixHSsq S)) := by
  have hr := bandTraceFactor_nonneg (p := p) (C := C) hK hσ
  have he := add_nonneg (matrixHSsq_nonneg P) (matrixHSsq_nonneg S)
  by_cases hz : P = 0
  · rw [hz] at he ⊢
    simp only [conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero,norm_zero]
    positivity
  rw [← chart_matrix_trace]
  refine (band_trace_bound hp hK hσ P.toEuclideanLin T.toEuclideanLin S.toEuclideanLin
    D.toEuclideanLin hD hT hPS).trans (mul_le_mul_of_nonneg_left ?_ hr)
  refine (add_le_add (short_mass_power (sq_nonneg _) hp)
    (short_mass_power (sq_nonneg _) hp)).trans ?_
  rw [short_matrix_hs,short_matrix_hs]
  linarith [hP hz]

namespace GradedModel.IncidenceFamily

variable {d L K B E : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {F : M.IncidenceFamily L K} {I J : Type} (A : F.Design I J)

def boxMass (F : M.IncidenceFamily L K) (B E k : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  matrixHSsq (M.windowMatrix true B (grid F.γ (scale L K k) h) (scale L K k) ξ
    (M.boxOnes E) (M.integerVerticalBox E))

theorem short_level_integral {k : ℕ} (hB : 0 < B) (ht : 0 < scale L K k)
    (hE : 1 ≤ E) {p C H σ V : ℝ} (hp : 1 < p) (hH : 0 ≤ H) (hs : 0 ≤ σ)
    (hP : ∀ D, M.physicalWindowEnergy (F.P k) D ≤ V)
    (hS : ∀ D, M.physicalWindowEnergy (F.S k) D ≤ V)
    (hT : ∀ h ∈ F.tests k, ∀ ξ, singularPower p (F.T k h ξ).toEuclideanLin ≤ H)
    (hop : ∀ h ∈ F.tests k, ∀ ξ, tileCountingNorm ((A.chart B k).leftData h ξ) +
      tileCountingNorm ((A.chart B k).rightData h ξ) ≤ C*σ)
    (hc : ∀ h ∈ F.tests k, ∀ ξ, (A.chart B k).leftData h ξ ≠ 0 → 1 ≤ F.boxMass B E k h ξ) :
    (A.chart B k).testTotal (A.chart B k).traceNorm ≤
      ENNReal.ofReal (bandTraceFactor p C H σ * (2*M.bandVolume E + (V+V))) := by
  let := M.finiteIndex
  let t := scale L K k
  let G := A.chart B k
  let c := bandTraceFactor p C H σ
  let X (h : Triple) (ξ : M.CutoffVertical) := F.boxMass B E k h ξ
  let Y (h : Triple) (ξ : M.CutoffVertical) :=
    matrixHSsq (G.leftData h ξ)+matrixHSsq (G.rightData h ξ)
  let Z (h : Triple) (ξ : M.CutoffVertical) := 2*X h ξ+Y h ξ
  have hX (h ξ) : 0 ≤ X h ξ := matrixHSsq_nonneg _
  have hY (h ξ) : 0 ≤ Y h ξ := add_nonneg (matrixHSsq_nonneg _) (matrixHSsq_nonneg _)
  have hZ (h ξ) : 0 ≤ Z h ξ := add_nonneg (mul_nonneg (by norm_num) (hX _ _)) (hY _ _)
  have hi (h) : Integrable (X h) volume :=
    (M.windowMass_integral hB true (grid F.γ t h) t (M.boxOnes E) (M.integerVerticalBox E)).1
  have hj (h) : Integrable (Y h) volume :=
    (M.windowMass_integral hB true (grid F.γ t h) t (F.P k) (G.V h)).1.add
      (M.windowMass_integral hB false (grid F.γ t h) t (F.S k) (G.W h)).1
  have hz (h) : Integrable (Z h) volume := ((hi h).const_mul 2).add (hj h)
  have hl : (∑ h ∈ G.H, (t:ℝ)^M.homogeneousDimension * ∫ ξ, X h ξ) ≤ M.bandVolume E :=
    (M.window_level_one hB true G.γ ht G.H G.fixed G.plane
      (fun _ => M.integerVerticalBox E) (M.boxOnes E)).trans_le (M.boxOnes_energy hE _)
  have hr : (∑ h ∈ G.H, (t:ℝ)^M.homogeneousDimension * ∫ ξ, Y h ξ) ≤ V+V :=
    M.window_level hB G.γ ht G.H G.fixed G.plane G.V G.W G.P G.S hP hS
  have hb : (∑ h ∈ G.H, (t:ℝ)^M.homogeneousDimension * ∫ ξ, Z h ξ) ≤
      2*M.bandVolume E+(V+V) := by
    have he (h) : (∫ ξ, Z h ξ) = 2*(∫ ξ, X h ξ) + ∫ ξ, Y h ξ := by
      unfold Z
      rw [integral_add ((hi h).const_mul 2) (hj h), integral_const_mul]
    simp_rw [he,mul_add,mul_left_comm ((t:ℝ)^M.homogeneousDimension) (2:ℝ)]
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) hr
  have h₀ : 0 ≤ c := bandTraceFactor_nonneg hH hs
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb h₀))
  have hn (h) : 0 ≤ ∫ ξ, Z h ξ := integral_nonneg (hZ h)
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun h _ =>
    mul_nonneg h₀ (mul_nonneg (by positivity) (hn h)))]
  refine sum_le_sum fun h hh => ?_
  rw [mul_left_comm c,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((hz h).const_mul c)
    (Filter.Eventually.of_forall fun ξ => mul_nonneg h₀ (hZ h ξ))]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  exact short_trace_pointwise (G.leftData h ξ) (F.T k h ξ) (G.rightData h ξ)
    (resolutionSign t) hp hH hs (resolutionSign_norm t) (hT h hh ξ) (hop h hh ξ)
    (hX _ _) (hc h hh ξ)

end GradedModel.IncidenceFamily
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d L K N B k : ℕ} {n : BandLevel} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]

namespace IncidenceGrid

structure Inputs (D : M.IncidenceGrid L K) (C₀ N : ℕ) : Prop where
  scale_le : scale L K 0 ≤ N
  P : M.entrySupported (M.matrixBox N) D.P
  p : ∀ x, ‖D.P x‖ ≤ 1
  S : M.entrySupported (M.matrixBox N) D.S
  s : ∀ x, ‖D.S x‖ ≤ 1
  allowed : ∀ p ∈ D.R, Allowed L K C₀ D.γ p

variable {C₀ : ℕ} (D : M.IncidenceGrid L K) (hD : D.Inputs C₀ N)

omit [M.AxisLaws] in
include hD in
theorem test_position (k _n : ℕ) (h : Triple) (hh : h ∈ D.R.filter (fun h => h.1 = k)) :
    let a := grid D.γ (scale L K k) h
    |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ (C₀:ℝ)*scale L K k := by
  obtain ⟨hh,he⟩ := mem_filter.mp hh
  have ht := (hD.allowed h hh).2
  rw [he] at ht
  exact_mod_cast ht

def opLoss (M : GradedModel.{0} d) (B C₀ : ℕ) :=
  2*M.productWindowNormConstant (M.physicalWindowRadius B C₀) (M.incidenceCubeMass B)

include hD in
theorem truncated_pair_bound (hB : 0 < B) (k : ℕ) (n : BandLevel)
    {I J : Type} (T : (D.levelFamily n).Design I J)
    (h : Triple) (hh : h ∈ (D.levelFamily n).tests k) (ξ : M.CutoffVertical) :
    tileCountingNorm ((T.chart B k).leftData h ξ) +
      tileCountingNorm ((T.chart B k).rightData h ξ) ≤ opLoss M B C₀ * n.σ := by
  let a := grid D.γ (scale L K k) h
  have ha := D.test_position hD k n.i h hh
  have hb := M.truncated_window_bound D.hL (Nat.cast_nonneg C₀)
    (n.pos).le hB a ξ ha
  refine (add_le_add (hb true D.P D.V)
    (hb false D.S (M.geometry.incidenceOutputWindow D.V (scale L K k) a))).trans_eq ?_
  unfold opLoss
  ring

variable (M) in
theorem short_enlargement (hB : 0 < B) (C₀ : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {L K N : ℕ} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ n k, k ≤ K → ∀ {I J : Type} (T : (D.levelFamily n).Design I J),
    ∀ h ∈ (D.levelFamily n).tests k, ∀ ξ, (T.chart B k).leftData h ξ ≠ 0 →
      1 ≤ (D.levelFamily n).boxMass B (E*N) k h ξ := by
  obtain ⟨D₀,_,hu⟩ := M.truncateLevels_support
  obtain ⟨E,he,h⟩ := M.physical_product_box hB (Nat.cast_nonneg C₀) D₀
  refine ⟨E,he,?_⟩
  intro L K N D hd n k hk I J T p hp ξ hm
  let a := grid D.γ (scale L K k) p
  have ht := truncationScale_pos D.hL K k
  have hL := D.hL
  have ht' : scale L K k ≤ N := le_trans (b := scale L K 0)
    (Nat.pow_le_pow_right (by omega) (by omega)) hd.scale_le
  obtain ⟨q,hq,hne⟩ := M.nonzero_matrix_row B true a ht ξ
    (M.gramTileKernel .P D.hL K D.P (n.σ) k) D.V hm
  have hq' := hu .P D.hL hd.scale_le D.P hd.P (n.σ) (k+1) (by omega) q hne
  exact M.physicalProduct_mass hB true a ht ξ (h ht ht' a (D.test_position hd k n.i p hp) ξ true q hq hq')

end IncidenceGrid

variable [M.BracketLaws]

/-- A bounded difference of lists is enough for the short lengths. Its
single L∞ bound enters linearly. The support estimate follows from
the first truncated kernel, independently of the list support. -/
theorem short_grid_cost (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
    (hB : M.IsIncidenceRadius B) :
    ∃ m : ℕ, 4 ≤ m ∧ ∀ C₀ : ℕ, ∃ A ≥ (0:ℝ), ∀ {L K N : ℕ} (D : M.IncidenceGrid L K),
      D.Inputs C₀ N → ∀ (n : BandLevel) (C p u : ℕ) {U : ℝ}, 0 ≤ U →
      (∀ k ≤ K, ∀ x y, ‖(D.C (n.i+1) (k+1)-D.C n.i (k+1)) x y‖ ≤ U) →
      ∀ {I J : Type} (T : (D.levelFamily n).Design I J),
      T.shortCost B C p u ≤ ENNReal.ofReal
        ((shortLevelCount C (2^u) p:ℝ)*A*U*(n.σ)^(2/(2*(m:ℝ)))*M.bandVolume N) := by
  obtain ⟨m,hm,K₀,hK,hs⟩ := M.windowEntries_schatten hB
  refine ⟨m,hm,?_⟩
  intro C₀
  obtain ⟨E,he,h⟩ := IncidenceGrid.short_enlargement M hB.1 C₀
  let X := IncidenceGrid.opLoss M B C₀
  let q := M.homogeneousDimension
  let P := 2*(m:ℝ)
  let A := K₀*(X^2)^P⁻¹*(2*(E:ℝ)^q+2)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  intro L K N D hd n C p u U hu hsup I J T
  let R := shortLevels L K (K+1) C (2^u) p
  have hp : 1 < P := by
    unfold P
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hN := (truncationScale_pos D.hL K 0).trans_le hd.scale_le
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hσ := n.pos
  have h₀ (k) (hk : k ∈ R) : (T.chart B k).testTotal (T.chart B k).traceNorm ≤
      ENNReal.ofReal (A*U*(n.σ)^(2/P)*M.bandVolume N) := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
    have ht := truncationScale_pos D.hL K k
    have ht' (p) (_ : p ∈ (D.levelFamily n).tests k) (ξ) :
        singularPower P ((D.levelFamily n).T k p ξ).toEuclideanLin ≤ K₀*U :=
      hs ht (D.C (n.i+1) (k+1)-D.C n.i (k+1)) hu (hsup k hk')
        (grid D.γ (scale L K k) p) ξ D.V
    refine (IncidenceFamily.short_level_integral T hB.1 ht (Nat.mul_pos he hN)
      hp (mul_nonneg hK hu) hσ.le
      (M.gramWindowEnergy .P D.hL hd.scale_le D.P hd.P hd.p hσ hk')
      (M.gramWindowEnergy .S D.hL hd.scale_le D.S hd.S hd.s hσ hk')
      ht' (D.truncated_pair_bound hd hB.1 k n T) (h D hd n k hk' T)).trans_eq ?_
    congr 1
    unfold A X q bandTraceFactor bandVolume
    rw [Nat.cast_mul,mul_pow]
    ring
  refine (sum_le_sum h₀).trans ?_
  have hn : (R.card:ℝ) ≤ shortLevelCount C (2^u) p :=
    Nat.cast_le.mpr (shortLevels_card D.hL le_rfl _ _ _)
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  unfold P
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
variable {d L K N B C₀ : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def chartRoom (B L K : ℕ) (γ : Origins) (W : Finset M.MatrixEntry) (h : Triple)
    (m : M.SampleVertical) : Prop :=
  ∀ ξ ∈ M.verticalOriginCube m, ∀ first,
    M.physicalProduct B first (grid γ (scale L K h.1) h) (scale L K h.1) ξ ⊆ W

variable [M.AxisLaws]

theorem chartRoom_radius {A : ℝ} (hA : M.productTileRadius ≤ A) (D : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {t n N : ℕ}, t ≤ N → t = 2^n → ∀ γ h m,
    ∀ p ∈ M.matrixBox (D*N),
    M.productTilePoint .P p ∈ M.chartVicinity A γ t n h m →
    ∀ s q, M.productTilePoint s q ∈ M.chartVicinity A γ t n h m →
      q ∈ M.matrixBox (E*N) := by
  let G := M.gaugeConstant
  let R := 2*G^2*(A+1)
  let H := G*(R+M.productTileRadius*D)
  let Z := max 2 (G*(2*G+1))
  have hg : 0 ≤ G := zero_le_one.trans M.one_le_gaugeConstant
  have ha := M.productTileRadius_nonneg
  have ha' := ha.trans hA
  have hr : 0 ≤ R := by unfold R; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  obtain ⟨E,he⟩ := exists_nat_ge (Z*H)
  refine ⟨E+1,by omega,?_⟩
  intro t n N hN htn γ h m p hd hp s q hq
  have hdist : M.gaugeDist (M.matrixPoint s q) (M.matrixPoint .P p) ≤ R*N := by
    have ht : (t:ℝ) = 2^n := by exact_mod_cast htn
    refine (M.representativeNeighborhood_diameter n _ hq hp).le.trans ?_
    rw [← ht]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hr
  have hb := M.matrixBox_point_bound .P hd
  rw [Nat.cast_mul] at hb
  have hx : M.gauge (M.matrixPoint s q) ≤ H*N := by
    have hu := M.gaugeDist_triangle (M.matrixPoint s q) (M.matrixPoint .P p) 1
    simp only [gaugeDist,inv_one,mul_one] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_left (add_le_add hdist hb) hg).trans_eq ?_)
    unfold H
    ring
  refine M.matrixPoint_mem_box s q (by positivity) hx ?_
  rw [← mul_assoc,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (he.trans (Nat.cast_le.mpr (Nat.le_succ _))) (Nat.cast_nonneg _)

theorem chartRoom_exists {ℓ : ℕ} (hbase : L = 2^ℓ) (hB : 0 < B) (C₀ : ℕ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ {N K : ℕ} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
      ∀ n k, k ≤ K → ∀ {I J : Type} (T : (D.levelFamily n).Design I J),
      ∀ h ∈ (D.levelFamily n).tests k, ∀ ξ, (T.chart B k).leftData h ξ ≠ 0 →
        M.chartRoom B L K D.γ (M.matrixBox (E*N)) h (M.originCubeIndex ξ) := by
  let A := max M.productTileRadius (M.physicalWindowRadius B C₀)
  obtain ⟨D₀,_,hu⟩ := M.truncateLevels_support
  obtain ⟨E,he',he⟩ := M.chartRoom_radius (le_max_left _ (M.physicalWindowRadius B C₀)) D₀
  refine ⟨E,he',?_⟩
  intro N K D hd n k hk I J T h hh ξ hm
  let a := grid D.γ (scale L K k) h
  let t := scale L K k
  have ht := truncationScale_pos D.hL K k
  have hL := D.hL
  have ht' : scale L K k ≤ N := le_trans (b := scale L K 0)
    (Nat.pow_le_pow_right (by omega) (by omega)) hd.scale_le
  obtain ⟨p,hp,hne⟩ := M.nonzero_matrix_row B true a ht ξ
    (M.gramTileKernel .P D.hL K D.P (n.σ) k) D.V hm
  have hp' := hu .P D.hL hd.scale_le D.P hd.P (n.σ) (k+1) (by omega) p hne
  have hc := D.test_position hd k n.i h hh
  have hξ : ξ ∈ M.verticalOriginCube (M.originCubeIndex ξ) := (M.verticalOriginCube_partition ξ).choose_spec.1
  intro ζ hζ first
  rw [(mem_filter.mp hh).2]
  intro q hq
  have ha : M.physicalWindowRadius B (C₀:ℝ) ≤ A := le_max_right _ _
  have hn := (markDepth_scale hbase K k).symm
  exact he ht' hn D.γ h _ p hp'
    (M.physicalProduct_near ha hB D.γ ht hn h hξ hc true p hp) _ q
    (M.physicalProduct_near ha hB D.γ ht hn h hζ hc first q hq)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel.ListResult

variable {d ℓ L K N r B : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] {γ : Origins}
  {H : ℕ → M.TestEntry} {a b a' b' : ℝ}
  (U : M.ListResult ℓ K N H a b) (V : M.ListResult ℓ K N H a' b')
  (hr : b+b' ≤ r) (W : Finset M.MatrixEntry) (A : ℝ)

def selectionNeighborhood (M : GradedModel.{0} d) [M.ProductLaws] (ℓ L K : ℕ) (γ : Origins)
    (A : ℝ) (h : Triple) (m : M.SampleVertical) :=
  M.chartVicinity A γ (scale L K h.1) (markDepth ℓ K h.1) h m

def selectedList (k : ℕ) (S : Set (M.Point ℤ)) : M.BandList :=
  if h : S.Nonempty then U.difference V (k+1) h.choose else []

def selection (B L : ℕ) (γ : Origins) (hr : b+b' ≤ r) : M.GridSelection L K r γ where
  good h ξ := M.chartRoom B L K γ W h (M.originCubeIndex ξ) ∧
    ¬ M.markCrossing (U.T ∪ V.T) (markDepth ℓ K h.1)
      (selectionNeighborhood M ℓ L K γ A h (M.originCubeIndex ξ))
  A h ξ := U.selectedList V h.1 (selectionNeighborhood M ℓ L K γ A h (M.originCubeIndex ξ))
  bound h ξ := by
    unfold selectedList
    split
    · refine ⟨?_,U.difference_factors V _ _⟩
      exact Nat.cast_le.mp ((U.difference_length V _ _).trans hr)
    · simp [bandListBound]

theorem selection_fixed (h : Triple) (ξ ξ' : M.CutoffVertical)
    (he : M.originCubeIndex ξ = M.originCubeIndex ξ') :
    let G := U.selection V W A B L γ hr
    (G.good h ξ ↔ G.good h ξ') ∧ G.A h ξ = G.A h ξ' := by
  simp only [selection,he,iff_self,eq_self,and_self]

theorem selection_rows (hL : 2 ≤ L) (h : Triple) (ξ : M.CutoffVertical)
    (hg : (U.selection V W A B L γ hr).good h ξ) (first : Bool) :
    M.fittedRows B L K γ first h ξ ⊆ W.image Prod.fst := by
  intro x hx
  let t := scale L K h.1
  let i : Fin t := ⟨0,truncationScale_pos hL K h.1⟩
  let z := physicalWindowCols (grid γ t h) t i
  refine mem_image.mpr ⟨(x,z),?_,rfl⟩
  exact hg.1 ξ (M.verticalOriginCube_partition ξ).choose_spec.1 first
    (mem_product.mpr ⟨hx,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)

theorem selection_agrees (hbase : L = 2^ℓ) (hL : 2 ≤ L) {R : ℝ} (hA : R ≤ A)
    (h : Triple) (hk : h.1 ≤ K) (ξ : M.CutoffVertical)
    (hg : (U.selection V W A B L γ hr).good h ξ) :
    let t := scale L K h.1
    let c := M.translatedCenter (grid γ t h) t ξ
    ∀ e : M.Point ℤ, M.gaugeDist (M.latticeReal e) c ≤ R*t →
      U.difference V (h.1+1) e = (U.selection V W A B L γ hr).A h ξ ∧
      U.difference V h.1 e = (U.selection V W A B L γ hr).A h ξ := by
  intro t c e he
  let S := selectionNeighborhood M ℓ L K γ A h (M.originCubeIndex ξ)
  have hξ : ξ ∈ M.verticalOriginCube (M.originCubeIndex ξ) := (M.verticalOriginCube_partition ξ).choose_spec.1
  have he' : e ∈ S := M.chartVicinity_near hA γ (truncationScale_pos hL K h.1)
    (markDepth_scale hbase K h.1).symm h hξ e he
  have hs : S.Nonempty := ⟨e,he'⟩
  obtain ⟨Z,hZ⟩ := U.difference_common V h.1 hk S hg.2
  change U.difference V (h.1+1) e = U.selectedList V h.1 S ∧ U.difference V h.1 e = U.selectedList V h.1 S
  rw [selectedList,dite_eq_left hs,(hZ hs.choose hs.choose_spec).1]
  exact hZ e he'

end NilpotentActions.GradedModel.ListResult
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel.IncidenceGrid
variable {d ℓ L K N : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
    (D : M.IncidenceGrid L K) {P : ℝ} {T : Finset M.CellLabel}
local instance chartSumFinite : Fintype M.Index := M.finiteIndex

def gridCross (ℓ : ℕ) (T : Finset M.CellLabel) (A : ℝ) (x : Triple × M.SampleVertical) :=
  M.markCrossing T (markDepth ℓ K x.1.1) (ListResult.selectionNeighborhood M ℓ L K D.γ A x.1 x.2)

def markedCharts (hbase : L = 2^ℓ) (hT : M.ChangeBudget T P N) (A : ℝ)
    (S : Finset M.SampleVertical) : M.GridCharts D.γ A L K N P where
  T := T
  marks := hT
  J := ((D.R ×ˢ S).filter (D.gridCross ℓ T A)).image (fun x => M.chartAddress x.1 x.2)
  n := markDepth ℓ K
  level := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact D.level x.1 (mem_product.mp (mem_filter.mp hx).1).1
  size := fun j _ => (markDepth_scale hbase K j.1).symm
  exceptional := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hx).2

theorem chartAddress_inj (S : Finset M.SampleVertical) :
    Set.InjOn (fun x => M.chartAddress x.1 x.2) (↑(D.R ×ˢ S) : Set (Triple × M.SampleVertical)) := by
  rintro ⟨⟨k,i,j,z⟩,m⟩ hx ⟨⟨k',i',j',z'⟩,m'⟩ hy he
  have hx' := D.plane _ (mem_product.mp hx).1
  have hy' := D.plane _ (mem_product.mp hy).1
  simp only [chartAddress,chartIndex,Prod.mk.injEq] at he
  rcases he with ⟨rfl,⟨rfl,rfl⟩,rfl⟩
  have : z = z' := add_left_cancel (hx'.trans hy'.symm)
  rw [this]

set_option maxHeartbeats 1000000 in
theorem marked_sum (hbase : L = 2^ℓ) (hT : M.ChangeBudget T P N) (A : ℝ)
    (f : Triple → M.CutoffVertical → ℝ) (Y : ℝ)
    (h : ∀ S, let E := D.markedCharts hbase hT A S
      ∃ u : M.BandKey → ℝ, (∀ j ∈ E.J, 0 ≤ u j) ∧
        (∀ x ∈ D.R, ∀ m ∈ S, ∀ ξ ∈ M.verticalOriginCube m,
          f x ξ ≤ if D.gridCross ℓ T A (x,m) then u (M.chartAddress x m) else 0) ∧
        (∑ j ∈ E.J, (scale L K j.1:ℝ)^M.homogeneousDimension * u j) ≤ Y) :
    (∑ x ∈ D.R, (scale L K x.1:ℝ≥0∞)^M.homogeneousDimension *
      ∫⁻ ξ, ENNReal.ofReal (f x ξ)) ≤ ENNReal.ofReal Y := by
  let v : Fintype M.verticalIndices := inferInstance
  let μ (i : Fintype M.verticalIndices) : Measure M.CutoffVertical :=
    letI := i
    volume
  suffices z : (∑ x ∈ D.R, (scale L K x.1:ℝ≥0∞)^M.homogeneousDimension *
      ∫⁻ ξ, ENNReal.ofReal (f x ξ) ∂μ (Fintype.ofFinite _)) ≤ ENNReal.ofReal Y by
    rw [show Fintype.ofFinite M.verticalIndices = v from Subsingleton.elim _ _] at z
    exact z
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let I (x : Triple) (m : M.SampleVertical) :=
    (scale L K x.1:ℝ≥0∞)^M.homogeneousDimension *
      ∫⁻ ξ in M.verticalOriginCube m, ENNReal.ofReal (f x ξ)
  have he (x : Triple) :
      (scale L K x.1:ℝ≥0∞)^M.homogeneousDimension * (∫⁻ ξ, ENNReal.ofReal (f x ξ)) =
        ∑' m, I x m := by
    rw [M.lintegral_verticalOriginCubes,← ENNReal.tsum_mul_left]
  change (∑ x ∈ D.R, (scale L K x.1:ℝ≥0∞)^M.homogeneousDimension *
      ∫⁻ ξ, ENNReal.ofReal (f x ξ)) ≤ ENNReal.ofReal Y
  simp_rw [he]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  obtain ⟨u,hu,hf,hY⟩ := h S
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hY)
  rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => mul_nonneg (by positivity) (hu _ hj))]
  change _ ≤ ∑ j ∈ ((D.R ×ˢ S).filter (D.gridCross ℓ T A)).image (fun x => M.chartAddress x.1 x.2),
    ENNReal.ofReal ((scale L K j.1:ℝ)^M.homogeneousDimension * u j)
  rw [sum_image ((D.chartAddress_inj S).mono (filter_subset _ _)),sum_filter,
    sum_product,sum_comm (s := S)]
  refine sum_le_sum fun x hx => sum_le_sum fun m hm => ?_
  let y := if D.gridCross ℓ T A (x,m) then u (M.chartAddress x m) else 0
  have hi : (∫⁻ ξ in M.verticalOriginCube m, ENNReal.ofReal (f x ξ)) ≤ ENNReal.ofReal y := by
    have hb : (∫⁻ ξ in M.verticalOriginCube m, ENNReal.ofReal (f x ξ)) ≤
        ∫⁻ _ξ in M.verticalOriginCube m, ENNReal.ofReal y :=
      lintegral_mono_ae ((ae_restrict_mem (M.measurableSet_verticalOriginCube m)).mono
        fun ξ hξ => ENNReal.ofReal_le_ofReal (hf x hx m hm ξ hξ))
    rwa [setLIntegral_const,M.verticalOriginCube_volume,mul_one] at hb
  refine (mul_le_mul_of_nonneg_left hi (show 0 ≤ (scale L K x.1:ℝ≥0∞)^M.homogeneousDimension from bot_le)).trans_eq ?_
  unfold y
  split
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    rfl
  · rw [ENNReal.ofReal_zero,mul_zero]

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
namespace NilpotentActions.IncidenceRates

/-- Polynomial losses from a short length include at most one additional
power of the resolution. -/
theorem short_rate (r : IncidenceRates) (C p u : ℕ) {J θ A P q : ℝ}
    (hj : 1 ≤ J) (ht : 0 < θ) (ht' : θ ≤ 1)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (hq : q ≤ r.B) (hb : 1 ≤ r.B)
    (hc : ((Nat.log 2 C:ℝ)+1+2*p)*A*(2*P) ≤ r.C) :
    (shortLevelCount C (2^u) p:ℝ) * A * (2*P*(J/θ)^q) ≤ r.R (2*J/θ) (2^u) := by
  let Q := (2:ℝ)^u
  let X := J/θ
  let H := (Nat.log 2 C:ℝ)+1+2*p
  have hX : 1 ≤ X := (le_div_iff₀ ht).mpr (by linarith)
  have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have h₁ : (shortLevelCount C (2^u) p:ℝ) ≤ H*Q := by
    refine (Nat.cast_le.mpr (shortLevelCount_poly C (2^u) p)).trans ?_
    push_cast
    have h := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) p)
    have h' := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 C))
    unfold H
    change (Nat.log 2 C:ℝ) + 1 + (Q+1)*p ≤ _
    linarith
  have h₂ : (J/θ)^q ≤ (2*J/θ)^r.B := by
    refine (Real.rpow_le_rpow_of_exponent_le hX hq).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hX)
      (div_le_div_of_nonneg_right (by linarith) ht.le) _
  have h₃ : Q ≤ Q^r.B := le_self_pow₀ hQ (show r.B ≠ 0 by omega)
  have hj₀ := zero_lt_one.trans_le hj
  calc
    _ ≤ H*Q*A*(2*P*(J/θ)^q) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ ha) (by positivity)
    _ = (H*A*(2*P))*(J/θ)^q * Q := by ring
    _ ≤ r.C * (2*J/θ)^r.B * Q^r.B :=
      mul_le_mul (mul_le_mul hc h₂ (by positivity) r.hc.le) h₃
        (zero_le_one.trans hQ) (mul_nonneg r.hc.le (by positivity))
    _ = _ := rfl

end NilpotentActions.IncidenceRates
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d B : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

theorem short_list_bound (hB : M.IsIncidenceRadius B) :
    ∃ m : ℕ, 4 ≤ m ∧ ∀ C₀ : ℕ, ∃ A ≥ (0:ℝ),
    ∀ {ℓ L K N : ℕ} {n : BandLevel} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ {J θ θ' P E X Y : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 → θ ≤ θ' → 0 ≤ P → 0 ≤ E →
    ∀ (W : M.ListResult ℓ K N D.H X (P*(J/θ)^E)) (V : M.ListResult ℓ K N D.H Y (P*(J/θ')^E)),
    D.C (n.i+1) = W.C → D.C n.i = V.C →
    ∀ (r : IncidenceRates) {C p u : ℕ}, r.p = 2*(m:ℝ) → E ≤ r.B → 1 ≤ r.B →
      ((Nat.log 2 C:ℝ)+1+2*p)*A*(2*P) ≤ r.C →
    ∀ {I I' : Type} (T : (D.levelFamily n).Design I I'),
    T.shortCost B C p u ≤ ENNReal.ofReal
      (r.R (2*J/θ) (2^u)*n.σ^(2/r.p)*M.bandVolume N) := by
  obtain ⟨m,hm,hgrid⟩ := M.short_grid_cost hB
  refine ⟨m,hm,?_⟩
  intro C₀
  obtain ⟨A,ha,h⟩ := hgrid C₀
  refine ⟨A,ha,?_⟩
  intro ℓ L K N n D hd J θ θ' P E X Y hj ht ht' hpair hp he W V hw hv r C p u hr hb hb' hc I I' T
  have hj₀ := zero_lt_one.trans_le hj
  have hu : 0 ≤ 2*P*(J/θ)^E := by positivity
  have hsup (k : ℕ) (_ : k ≤ K) (x y) :
      ‖(D.C (n.i+1) (k+1)-D.C n.i (k+1)) x y‖ ≤ 2*P*(J/θ)^E := by
    rw [hw,hv]
    exact W.difference_polynomial V hj ht hpair hp he rfl rfl _ _ _
  have hσ := n.pos
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  rw [hr]
  refine (h D hd n C p u hu hsup T).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (r.short_rate C p u hj ht ht' ha hp hb hb' hc) (by positivity)) hV

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d L K N B u n : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (D : M.IncidenceGrid L K)

/-- The chart data on long lengths. The short bound and the physical
energy estimates will be supplied separately by the truncation and
the pointwise bound on the two lists. -/
structure LongData (B N n : ℕ) (r : IncidenceRates) (X θ C₀ : ℝ) (hθ : 0 < θ) (u : ℕ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  T : (D.family n).Design I J
  C : ℕ
  p : ℕ
  hc : 1 ≤ C
  hp : 0 < p
  η : ℝ
  hη : 0 < η
  regular : ∀ k ∈ IncidenceFamily.long L K C p u, (T.chart B k).Regular hη u p C
  exceptional : T.badCost B C p u ≤ ENNReal.ofReal (r.R X (2^u)*(maskBand n)^(2/r.p)*M.bandVolume N)
  fitted : T.fittedCost B C p u hη ≤ ENNReal.ofReal (r.R X (2^u)*maskBand n*M.bandVolume N)
  principal : (D.family n).PrincipalControl r X (M.bandVolume N) θ (maskBand n) C₀ u hθ
    (T.principalCost B C p u hη)
  E : ℝ
  he : 0 ≤ E
  loss : E*(p:ℝ)*resolutionConstant r.δ*2 ≤ r.P X
  models : ∀ k ∈ IncidenceFamily.long L K C p u, ∀ h ∈ (T.chart B k).H,
    ∀ ξ, T.good h ξ → ∀ j, ResolutionAllowed C p (scale L K k) j →
      (T.chart B k).ModeledAt h ξ j (E,r.δ)
  fine : FineControl r X (M.bandVolume N) (maskBand n) u (T.fineCost B C p u hη)

attribute [instance] LongData.fi LongData.fj

variable {D} {C₀ : ℕ} {r : IncidenceRates} {X θ C : ℝ} {hθ : 0 < θ}

def LongData.supply (G : D.LongData B N n r X θ C hθ u) (hd : D.Inputs C₀ N)
    (hs : G.T.shortCost B G.C G.p u ≤
      ENNReal.ofReal (r.R X (2^u)*(maskBand n)^(2/r.p)*M.bandVolume N)) :
    (D.family n).ChartBounds B r X (M.bandVolume N) θ (maskBand n) C hθ u where
  I := G.I
  J := G.J
  A := G.T
  C := G.C
  p := G.p
  hc := G.hc
  hp := G.hp
  η := G.η
  hη := G.hη
  regular := G.regular
  short := hs
  exceptional := G.exceptional
  fitted := G.fitted
  principal := G.principal
  E := G.E
  U := M.bandVolume N
  W := M.bandVolume N
  he := G.he
  hu := mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  hw := mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  loss := by
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right G.loss
      (mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity))
  approx := fun k hk => (G.T.chart B k).approximates_of_models (G.models k hk)
  left := fun k hk => M.gramWindowEnergy .P D.hL hd.scale_le D.P hd.P hd.p (maskBand_pos n)
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
  right := fun k hk => M.gramWindowEnergy .S D.hL hd.scale_le D.S hd.S hd.s (maskBand_pos n)
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))

  fine := G.fine

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

/-- The reports and marked sets are selected at the two adjacent
thresholds. All levels use the same rate parameters. -/
theorem incidenceStep_lists (hB : M.IsIncidenceRadius B) (C₀ : ℕ) :
    ∃ s : ℕ, 4 ≤ s ∧ ∃ R ≥ (0:ℝ), ∀ (r : IncidenceRates), r.p = 2*(s:ℝ) → 1 ≤ r.B →
    ∃ b U W : ℝ, 0 ≤ b ∧ 0 < U ∧ 0 ≤ W ∧
    ∀ {L K ℓ m l₀ N : ℕ}, L = 2^ℓ → 0 < m →
    ∀ {J A P E : ℝ}, 1 ≤ J → 0 ≤ A → 0 ≤ P → 0 ≤ E → E ≤ r.B →
    ∀ (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ H : ∀ i : ℕ, M.ListResult ℓ K N D.H (A*thresholdSchedule m l₀ i)
      (P*(J/thresholdSchedule m l₀ i)^E),
    (∀ i, D.C i = (H i).C) →
    (∀ i ≤ l₀, ∀ k ≤ K, D.C i (k+1) = 0) →
    ∀ n : ℕ, l₀ < n+1 → let θ := thresholdSchedule m l₀ (n+1)
    (∀ u : ℕ, 0 < u →
      ∃ G : D.LongData B N n r (2*J/θ) θ (W*A) (incidence_schedule_pos m l₀ (n+1)) u,
        ((Nat.log 2 G.C:ℝ)+1+2*G.p)*R*(2*P) ≤ r.C) →
    D.cost n ≤ U*M.bandVolume N*(θ*Real.log (2*J/θ)+(J/θ)^b*(maskBand n)^r.omega) := by
  obtain ⟨s,hs,hlist⟩ := M.short_list_bound hB
  obtain ⟨R,hR,hshort⟩ := hlist C₀
  refine ⟨s,hs,R,hR,?_⟩
  intro r hr hb
  obtain ⟨b,U,W,hb',hu,hw,h⟩ := M.incidenceStep_real hB r
  refine ⟨b,U,W,hb',hu,hw,?_⟩
  intro L K ℓ m l₀ N hl hm J A P E hj ha hp he hE D hd H hc hi n hn θ hlong
  have hx (i : ℕ) (k : ℕ) (hk : k ≤ K) :
      M.CellResidual (markDepth ℓ K k) (D.residual i (k+1)) (A*thresholdSchedule m l₀ i) := by
    rw [IncidenceGrid.residual,hc]
    exact (H i).residual k hk
  refine h hl hm hj ha D hi hx n hn ?_
  intro u hU
  obtain ⟨G,hg⟩ := hlong u hU
  have hs₀ := hshort (n := .dyadic n) (u := u) D hd hj (incidence_schedule_pos m l₀ (n+1)) (incidence_schedule_le _ _ _)
    (thresholdSchedule_succ hm).1 hp he (H (n+1)) (H n) (hc (n+1)) (hc n) r hr hE hb hg G.T
  exact ⟨G.supply hd hs₀⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem chart_moment_pointwise {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ) (D : Matrix Z Z ℂ)
    {p C K σ α A B : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hD : ‖D‖ ≤ 1) (hT : singularPower p T.toEuclideanLin ≤ K)
    (hPS : tileCountingNorm P + tileCountingNorm S ≤ C*σ)
    (ha : α = 1-p⁻¹) (hP : (matrixHSsq P)^α ≤ A) (hS : (matrixHSsq S)^α ≤ B) :
    ‖(Pᴴ*T*S*D).trace‖ ≤ bandTraceFactor p C K σ * (A+B) := by
  subst α
  rw [← chart_matrix_trace]
  refine (band_trace_bound hp hK hσ P.toEuclideanLin T.toEuclideanLin S.toEuclideanLin
    D.toEuclideanLin hD hT hPS).trans (mul_le_mul_of_nonneg_left ?_ (bandTraceFactor_nonneg hK hσ))
  rw [short_matrix_hs,short_matrix_hs]
  exact add_le_add hP hS

namespace GradedModel
variable {d t B : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

theorem chartMass_upper (first : Bool) (B : ℕ) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (F : M.EntryKernel) (V : Finset M.SampleVertical) :
    matrixHSsq (M.windowMatrix first B a t ξ (M.fromEntry F) V) ≤
      M.entryMeanSquare (M.physicalProduct B first a t ξ) F := by
  let A := M.windowKernelMatrix first B a t ξ (M.fromEntry F) V
  let U := M.physicalProduct B first a t ξ
  let e (x : (Fin t × ↥V) × Fin t) :=
    (M.physicalWindowRows first a t V x.1,physicalWindowCols a t x.2)
  have he : Function.Injective e := fun x y h => Prod.ext
    ((M.physicalWindowRows first a t V).injective (congrArg Prod.fst h))
    ((physicalWindowCols a t).injective (congrArg Prod.snd h))
  let R := univ.filter fun x => e x ∈ U
  have hr : R.image e ⊆ U := image_subset_iff.mpr fun _ hx => (mem_filter.mp hx).2
  have hu (x : (Fin t × ↥V) × Fin t) : A x.1 x.2 = if e x ∈ U then F (e x) else 0 := by
    let r := M.physicalWindowRows first a t V x.1
    have hh : r.1 - windowStart first a ∈ Ico (0:ℤ) t := by
      change windowStart first a + x.1.1.val - windowStart first a ∈ Ico (0:ℤ) t
      rw [mem_Ico]
      omega
    change (if M.windowVertical first a t ξ r ∈ M.incidenceCube B then F (e x) else 0) = _
    refine if_congr ?_ rfl rfl
    have hz : physicalWindowCols a t x.2 ∈ univ.map (physicalWindowCols a t) :=
      mem_map.mpr ⟨_,mem_univ _,rfl⟩
    change _ ↔ (r,physicalWindowCols a t x.2) ∈ M.physicalProduct B first a t ξ
    rw [physicalProduct,mem_product,and_iff_left hz,M.mem_translatedRows B first a ht,
      and_iff_right hh]
  have hm : ∑ x : (Fin t × ↥V) × Fin t, ‖A x.1 x.2‖^2 ≤ M.entryEnergy U F := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hr (fun p _ _ => sq_nonneg ‖F p‖))
    rw [sum_image he.injOn]
    unfold R
    rw [sum_filter]
    exact le_of_eq (sum_congr rfl fun x _ => by rw [hu]; split <;> simp)
  have hc : (U.card:ℝ) = M.incidenceCubeMass B*(t:ℝ)^M.homogeneousDimension :=
    M.translated_product_card _ _ _ _ _
  rw [windowMatrix,matrixHSsq_weighted (fun _ => M.windowRowWeight_nonneg _ _)
    (fun _ => by positivity),entryMeanSquare,div_eq_inv_mul,hc,← M.windowRowWeight_mul]
  rw [Fintype.sum_prod_type] at hm
  simp_rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg (M.windowRowWeight_nonneg _ _) (by positivity))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d L K B N C₀ : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance weightFinite : Fintype M.Index := M.finiteIndex

theorem chartPower_weights (hB : 0 < B) (C₀ : ℕ) {A α : ℝ}
    (hA : M.productTileRadius ≤ A) (ha : M.physicalWindowRadius B C₀ ≤ A)
    (hα : 0 < α) (hα' : α < 1) :
    ∃ C ≥ (0:ℝ), ∀ {L K N : ℕ} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ {P : ℝ} (E : M.GridCharts D.γ A L K N P) (first : Bool) (F : M.EntryKernel),
    M.entrySupported (M.matrixBox N) F → (∀ p, ‖F p‖ ≤ 1) → ∀ σ : ℝ,
    let side := if first then ProductTileSide.P else ProductTileSide.S
    let t (h : Triple) := scale L K h.1
    ∃ w : M.BandKey → ℝ, (∀ j ∈ E.J, 0 ≤ w j) ∧
      (∀ h ∈ D.R, ∀ m, M.chartAddress h m ∈ E.J → ∀ ξ ∈ M.verticalOriginCube m, ∀ V,
        (matrixHSsq (M.windowMatrix first B (grid D.γ (t h) h) (t h) ξ
          (M.fromEntry (M.gramTileKernel side D.hL K F σ h.1)) V))^α ≤ w (M.chartAddress h m)) ∧
      (∑ j ∈ E.J, (scale L K j.1:ℝ)^M.homogeneousDimension * w j) ≤
        C*(P+1)*(N:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.grid_exceptional_moment hA hα hα' (M.incidenceCubeMass_pos hB)
  refine ⟨C,hC,?_⟩
  intro L K N D hd P E first F hF hf σ side t
  obtain ⟨w,hw,he,hc⟩ := h side D.hL hd.scale_le D.γ E F hF hf σ
  refine ⟨w,hw,?_,hc⟩
  intro x hx m hm ξ hξ V
  have ht := truncationScale_pos D.hL K x.1
  have htn := E.size _ hm
  have hpos := D.test_position hd x.1 0 x (mem_filter.mpr ⟨hx,rfl⟩)
  refine (Real.rpow_le_rpow (matrixHSsq_nonneg _) (M.chartMass_upper first B _ ht ξ _ V)
    hα.le).trans (he _ hm _ ?_ ?_)
  · exact M.physicalProduct_near ha hB D.γ ht htn x hξ hpos first
  · exact (M.translated_product_card first B _ _ _).ge

namespace IncidenceGrid
variable {M} (D : M.IncidenceGrid L K)

omit [M.AxisLaws] in
theorem bad_chart_sum {I J : Type} {n : BandLevel} (T : (D.levelFamily n).Design I J) (B C p u : ℕ) :
    T.badCost B C p u ≤
      ∑ h ∈ D.R, (scale L K h.1:ℝ≥0∞)^M.homogeneousDimension *
        ∫⁻ ξ, ENNReal.ofReal ((T.chart B h.1).badNorm h ξ) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => bot_le) ?_
  exact le_of_eq ((D.levelFamily n).tests_sum fun k h => (scale L K k:ℝ≥0∞)^M.homogeneousDimension *
    ∫⁻ ξ, ENNReal.ofReal ((T.chart B k).badNorm h ξ))

end IncidenceGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

def roomSufficient (B L C₀ N : ℕ) (W : Finset M.MatrixEntry) :=
  ∀ {K : ℕ} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ n k, k ≤ K → ∀ {I J : Type} (T : (D.levelFamily n).Design I J),
    ∀ h ∈ (D.levelFamily n).tests k, ∀ ξ, (T.chart B k).leftData h ξ ≠ 0 →
      M.chartRoom B L K D.γ W h (M.originCubeIndex ξ)

theorem grid_marked_scalar {ι : Type} (R : Finset ι) (w x y : ι → ℝ)
    {D Z H p σ P N V : ℝ} (hu : 0 ≤ bandTraceFactor p Z H σ)
    (hx : (∑ j ∈ R, w j * x j) ≤ D*(P+1)*N) (hy : (∑ j ∈ R, w j * y j) ≤ D*(P+1)*N)
    (hv : N ≤ V) (hD : 0 ≤ D) (hp : 0 ≤ P) :
    (∑ j ∈ R, w j * (bandTraceFactor p Z H σ * (x j+y j))) ≤
      2*D*(Z^2)^p⁻¹*H*(P+1)*σ^(2/p)*V := by
  let U := bandTraceFactor p Z H σ
  have he (j : ι) : w j * (U * (x j+y j)) = U*(w j * x j + w j * y j) := by ring
  change (∑ j ∈ R, w j * (U * (x j+y j))) ≤ _
  simp_rw [he]
  rw [← mul_sum,sum_add_distrib]
  have hn := mul_le_mul_of_nonneg_left hv (show 0 ≤ D*(P+1) by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hx.trans hn) (hy.trans hn)) hu).trans_eq ?_
  unfold bandTraceFactor
  ring

theorem IncidenceGrid.marked_zero {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {n : BandLevel} {C₀ : ℕ} (D : M.IncidenceGrid L K) (hd : D.Inputs C₀ N)
    {W : Finset M.MatrixEntry} (hw : M.roomSufficient B L C₀ N W)
    {I J : Type} (T : (D.levelFamily n).Design I J)
    (h : Triple) (hh : h ∈ D.R) (ξ : M.CutoffVertical)
    (hg : M.chartRoom B L K D.γ W h (M.originCubeIndex ξ) → T.good h ξ) :
    (T.chart B h.1).badNorm h ξ ≤ 0 := by
  have ht : h ∈ (D.levelFamily n).tests h.1 := mem_filter.mpr ⟨hh,rfl⟩
  unfold ResolutionLevel.badNorm
  split
  · exact le_rfl
  · rename_i hn
    have hz : (T.chart B h.1).leftData h ξ = 0 :=
      of_not_not fun hn' => hn (hg (hw D hd n h.1 (D.level h hh) T h ht ξ hn'))
    simp [ResolutionLevel.traceNorm,hz]

theorem IncidenceGrid.marked_trace {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {n : BandLevel} {C₀ : ℕ} (D : M.IncidenceGrid L K) (hd : D.Inputs C₀ N)
    {I J : Type} (T : (D.levelFamily n).Design I J) {p H x y : ℝ}
    (hB : 0 < B) (hp : 1 < p) (hH : 0 ≤ H)
    (h : Triple) (hh : h ∈ D.R) (ξ : M.CutoffVertical)
    (hT : singularPower p ((D.levelFamily n).T h.1 h ξ).toEuclideanLin ≤ H)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : (matrixHSsq ((T.chart B h.1).leftData h ξ))^(1-p⁻¹) ≤ x)
    (hy' : (matrixHSsq ((T.chart B h.1).rightData h ξ))^(1-p⁻¹) ≤ y) :
    (T.chart B h.1).badNorm h ξ ≤
      bandTraceFactor p (IncidenceGrid.opLoss M B C₀) H (n.σ)*(x+y) := by
  have ht : h ∈ (D.levelFamily n).tests h.1 := mem_filter.mpr ⟨hh,rfl⟩
  let G := T.chart B h.1
  let t := scale L K h.1
  unfold ResolutionLevel.badNorm
  split
  · exact mul_nonneg (bandTraceFactor_nonneg hH (n.pos).le) (add_nonneg hx hy)
  · exact chart_moment_pointwise (G.leftData h ξ) (G.T h ξ) (G.rightData h ξ)
      (resolutionSign t) hp hH (n.pos).le (resolutionSign_norm t) hT
      (D.truncated_pair_bound hd hB h.1 n T h ht ξ) rfl hx' hy'

set_option maxHeartbeats 550000 in
theorem grid_marked_bound (hB : 0 < B) (C₀ : ℕ) {A p : ℝ}
    (hA : M.productTileRadius ≤ A) (ha : M.physicalWindowRadius B C₀ ≤ A) (hp : 1 < p) :
    ∃ C ≥ (0:ℝ), ∀ {L ℓ K N : ℕ} {n : BandLevel}, L = 2^ℓ →
    ∀ (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ (W : Finset M.MatrixEntry), M.roomSufficient B L C₀ N W →
    ∀ {P : ℝ} {S : Finset M.CellLabel}, M.ChangeBudget S P N →
    ∀ {H : ℝ}, 0 ≤ H →
      (∀ h ∈ D.R, ∀ ξ, singularPower p ((D.levelFamily n).T h.1 h ξ).toEuclideanLin ≤ H) →
    ∀ {I J : Type} (T : (D.levelFamily n).Design I J),
      (∀ h ∈ D.R, ∀ ξ, M.chartRoom B L K D.γ W h (M.originCubeIndex ξ) →
        ¬ D.gridCross ℓ S A (h,M.originCubeIndex ξ) → T.good h ξ) →
    ∀ c q u, T.badCost B c q u ≤ ENNReal.ofReal
      (C*H*(P+1)*(n.σ)^(2/p)*M.bandVolume N) := by
  let α := 1-p⁻¹
  have hp' := zero_lt_one.trans hp
  have hα : 0 < α := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hα' : α < 1 := sub_lt_self _ (by positivity)
  obtain ⟨D₀,hD₀,h⟩ := M.chartPower_weights hB C₀ hA ha hα hα'
  let Z := IncidenceGrid.opLoss M B C₀
  refine ⟨2*D₀*(Z^2)^p⁻¹,by positivity,?_⟩
  intro L ℓ K N n hl D hd W hw P S hs H hH hT I J T hg c q u
  let σ := n.σ
  let U := bandTraceFactor p Z H σ
  have hσ : 0 < σ := n.pos
  have hU : 0 ≤ U := bandTraceFactor_nonneg hH hσ.le
  refine (D.bad_chart_sum T B c q u).trans (D.marked_sum hl hs A
    (fun a => (T.chart B a.1).badNorm a) _ ?_)
  intro R E
  obtain ⟨x,hx,hx',hx''⟩ := h D hd E true D.P hd.P hd.p σ
  obtain ⟨y,hy,hy',hy''⟩ := h D hd E false D.S hd.S hd.s σ
  refine ⟨fun j => U*(x j+y j),fun j hj => mul_nonneg hU (add_nonneg (hx _ hj) (hy _ hj)),?_,?_⟩
  · intro a ha' m hm ξ hξ
    let t := scale L K a.1
    by_cases hc : D.gridCross ℓ S A (a,m)
    · rw [ite_eq_left hc]
      have hj : M.chartAddress a m ∈ E.J := mem_image.mpr
        ⟨(a,m),mem_filter.mpr ⟨mem_product.mpr ⟨ha',hm⟩,hc⟩,rfl⟩
      refine D.marked_trace hd T hB hp hH a ha' ξ (hT a ha' ξ) (hx _ hj) (hy _ hj) ?_ ?_
      · exact hx' a ha' m hj ξ hξ D.V
      · exact hy' a ha' m hj ξ hξ (M.geometry.incidenceOutputWindow D.V t (grid D.γ t a))
    · rw [ite_eq_right hc]
      exact D.marked_zero hd hw T a ha' ξ fun hr => hg a ha' ξ hr
        (by rw [M.originCubeIndex_eq ξ m hξ]; exact hc)
  · have hv : (N:ℝ)^M.homogeneousDimension ≤ M.bandVolume N :=
      le_mul_of_one_le_left (by positivity) M.one_le_band_constant
    exact grid_marked_scalar E.J (fun j => (scale L K j.1:ℝ)^M.homogeneousDimension)
      x y hU hx'' hy'' hv hD₀ hs.nonneg

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions.IncidenceRates

theorem marked_rate (r : IncidenceRates) (u : ℕ) {J θ θ' A P E V : ℝ}
    (hj : 1 ≤ J) (ht : 0 < θ) (ht' : θ ≤ 1) (hts : θ ≤ θ')
    (ha : 0 ≤ A) (hp : 0 ≤ P) (he : 0 ≤ E) (hv : 0 ≤ V)
    (hb : E+E ≤ r.B) (hc : A*(2*P)*(2*P*V+1) ≤ r.C) :
    A * (2*P*(J/θ)^E) * (P*(J/θ)^E*V + P*(J/θ')^E*V + 1) ≤ r.R (2*J/θ) (2^u) := by
  have hJ := zero_lt_one.trans_le hj
  have hX : 1 ≤ J/θ := (le_div_iff₀ ht).mpr (by linarith)
  have hθ' := ht.trans_le hts
  have h : (J/θ')^E ≤ (J/θ)^E :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hJ.le ht hts) he
  have hk : P*(J/θ)^E*V + P*(J/θ')^E*V + 1 ≤ (2*P*V+1)*(J/θ)^E := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp) hv
    linarith only [h₁,Real.one_le_rpow hX he]
  have h₂ : (J/θ)^(E+E) ≤ (2*J/θ)^r.B := by
    refine (Real.rpow_le_rpow_of_exponent_le hX hb).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) ht.le) _
  calc
    _ ≤ A * (2*P*(J/θ)^E) * ((2*P*V+1)*(J/θ)^E) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (A*(2*P)*(2*P*V+1)) * (J/θ)^(E+E) := by rw [Real.rpow_add (by positivity)]; ring
    _ ≤ r.P (2*J/θ) := mul_le_mul hc h₂ (by positivity) r.hc.le
    _ ≤ _ := le_mul_of_one_le_right (r.P_nonneg (by positivity)) (one_le_pow₀
      (one_le_pow₀ (by norm_num)))

theorem bandExponent_mono (r : IncidenceRates) {X Q σ V p : ℝ}
    (hx : 0 ≤ X) (hq : 0 ≤ Q) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hv : 0 ≤ V) (hp : 0 < p) (he : p ≤ r.p) :
    r.R X Q * σ^(2/p) * V ≤ r.R X Q * σ^(2/r.p) * V :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hs hs'
      (div_le_div_of_nonneg_left (by norm_num) hp he)) (r.R_nonneg hx hq)) hv

end NilpotentActions.IncidenceRates
end

noncomputable section
open Finset Matrix
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
variable {d B : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 1300000 in
theorem grid_direct_cost (hB : M.IsIncidenceRadius B) :
    ∃ q > (1:ℝ), ∀ (C₀ C p : ℕ) {A P E : ℝ},
    M.productTileRadius ≤ A → M.physicalWindowRadius B C₀ ≤ A →
    0 ≤ P → 0 ≤ E → ∃ Z ≥ (0:ℝ),
    ∀ {L ℓ K N : ℕ} {n : BandLevel}, L = 2^ℓ → ∀ (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ (W : Finset M.MatrixEntry), M.roomSufficient B L C₀ N W →
    ∀ {J θ θ' X Y : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 → θ ≤ θ' →
    ∀ (U : M.ListResult ℓ K N D.H X (P*(J/θ)^E)) (V : M.ListResult ℓ K N D.H Y (P*(J/θ')^E)),
    D.C (n.i+1) = U.C → D.C n.i = V.C →
    ∀ (r : IncidenceRates) {u : ℕ}, q ≤ r.p → E+E ≤ r.B → 1 ≤ r.B → Z ≤ r.C →
    ∀ {I J' : Type} (T : (D.levelFamily n).Design I J'),
      (∀ h ∈ D.R, ∀ ξ, M.chartRoom B L K D.γ W h (M.originCubeIndex ξ) →
        ¬ D.gridCross ℓ (U.T ∪ V.T) A (h,M.originCubeIndex ξ) → T.good h ξ) →
    let R := ENNReal.ofReal (r.R (2*J/θ) (2^u)*(n.σ)^(2/r.p)*M.bandVolume N)
    T.shortCost B C p u ≤ R ∧ T.badCost B C p u ≤ R := by
  obtain ⟨m₁,h₁,hlist⟩ := M.short_list_bound hB
  obtain ⟨m₂,h₂,H,hH,hs⟩ := M.windowEntries_schatten hB
  have hm (m : ℕ) (h : 4 ≤ m) : 1 < (2:ℝ)*m := by
    have : (4:ℝ) ≤ m := by exact_mod_cast h
    linarith
  refine ⟨max (2*m₁) (2*m₂),lt_max_of_lt_left (hm _ h₁),?_⟩
  intro C₀ C p A P E hA ha hp he
  obtain ⟨D₁,hd₁,hshort⟩ := hlist C₀
  obtain ⟨D₂,hd₂,hbad⟩ := M.grid_marked_bound hB.1 C₀ hA ha (hm _ h₂)
  let V₀ := M.matrixBallConstant M.productTileRadius
  have hv₀ : 0 ≤ V₀ := zero_le_one.trans M.one_le_band_constant
  let Z₁ := ((Nat.log 2 C:ℝ)+1+2*p)*D₁*(2*P)
  let Z₂ := (D₂*H)*(2*P)*(2*P*V₀+1)
  refine ⟨max Z₁ Z₂,?_,?_⟩
  · unfold Z₁ Z₂
    positivity
  intro L ℓ K N n hl D hd W hw J θ θ' X Y hj ht ht' hpair U V hu hv r u hq hb hb' hc I J' T hg R
  have hj₀ := zero_lt_one.trans_le hj
  have hvol : 0 ≤ M.bandVolume N := mul_nonneg hv₀ (by positivity)
  have hx : 0 ≤ 2*J/θ := by positivity
  have hσ := n.pos
  have hmono (m : ℕ) (h : 4 ≤ m) (h' : 2*(m:ℝ) ≤ r.p) :
      ENNReal.ofReal (r.R (2*J/θ) (2^u)*(n.σ)^(2/(2*(m:ℝ)))*M.bandVolume N) ≤ R :=
    ENNReal.ofReal_le_ofReal (r.bandExponent_mono hx (by positivity) (n.pos)
      (n.le) hvol (zero_lt_one.trans (hm _ h)) h')
  constructor
  · let r₁ : IncidenceRates := {r with p := 2*m₁, hp := hm _ h₁}
    refine le_trans ?_ (hmono m₁ h₁ ((le_max_left _ _).trans hq))
    exact hshort (n := n) D hd hj ht ht' hpair hp he U V hu hv r₁ rfl
      ((le_add_of_nonneg_right he).trans hb) hb' ((le_max_left _ _).trans hc) T
  · have hbudget := M.band_marks_union U.changeBudget V.changeBudget
    let L₀ := 2*P*(J/θ)^E
    have hl₀ : 0 ≤ L₀ := by unfold L₀; positivity
    have hf (h : Triple) (_ : h ∈ D.R) (ξ) :
        singularPower (2*m₂) ((D.levelFamily n).T h.1 h ξ).toEuclideanLin ≤ H*L₀ := by
      refine hs (truncationScale_pos D.hL K h.1) (D.C (n.i+1) (h.1+1)-D.C n.i (h.1+1)) hl₀
        ?_ (grid D.γ (scale L K h.1) h) ξ D.V
      rw [hu,hv]
      exact U.difference_polynomial V hj ht hpair hp he rfl rfl _
    refine (hbad hl D hd W hw hbudget (mul_nonneg hH hl₀) hf T hg C p u).trans
      (le_trans (ENNReal.ofReal_le_ofReal ?_) (hmono m₂ h₂ ((le_max_right _ _).trans hq)))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hvol
    rw [← mul_assoc D₂ H]
    exact r.marked_rate u hj ht ht' hpair (mul_nonneg hd₂ hH) hp he hv₀ hb
      ((le_max_right _ _).trans hc)

end NilpotentActions.GradedModel
end
