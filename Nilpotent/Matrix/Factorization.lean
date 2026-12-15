module

public import Nilpotent.Operators.Truncation

/-!
# Factorization
-/

@[expose] public section

noncomputable section
open Finset Module
open scoped Classical
namespace NilpotentActions

section Matrix
variable {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]

theorem tileProbabilityNorm_sub (A B : Matrix R Z ℂ) :
    tileProbabilityNorm (A-B) ≤ tileProbabilityNorm A + tileProbabilityNorm B := by
  rw [tileProbabilityNorm_eq,tileProbabilityNorm_eq,tileProbabilityNorm_eq,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [tileCountingNorm,map_sub]
  exact norm_sub_le A.toEuclideanLin.toContinuousLinearMap B.toEuclideanLin.toContinuousLinearMap

omit [Fintype R] in
theorem tileLinearRank_neg (A : Matrix R Z ℂ) :
    tileLinearRank (-A) = tileLinearRank A := by
  rw [tileLinearRank,map_neg,LinearMap.range_neg]
  rfl

omit [Fintype R] in
theorem tileLinearRank_sub (A B : Matrix R Z ℂ) :
    tileLinearRank (A-B) ≤ tileLinearRank A + tileLinearRank B := by
  have h := LinearMap.rank_add_le A.toEuclideanLin (-B).toEuclideanLin
  simp only [LinearMap.rank,← finrank_eq_rank,← Nat.cast_add,Nat.cast_le] at h
  rw [sub_eq_add_neg,← tileLinearRank_neg B,tileLinearRank,map_add]
  exact h

end Matrix

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- State zero is the common input for both thresholds. The band vanishes
there, so the first update needs no additional initial term. -/
def tileBand (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) (σ : ℝ) (k : ℕ) : M.EntryKernel :=
  M.truncateLevels side hL K F (2*σ) k - M.truncateLevels side hL K F σ k

theorem tileBand_zero (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) (σ : ℝ) : M.tileBand side hL K F σ 0 = 0 := by
  rw [tileBand,M.truncateLevels_zero,M.truncateLevels_zero,sub_self]

theorem tileMatrix_sub (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (F G : M.EntryKernel) :
    M.tileMatrix side s i (F-G) = M.tileMatrix side s i F-M.tileMatrix side s i G := by
  ext
  rfl

theorem tileBand_norm (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) (i : M.ProductTileIndex) :
    tileProbabilityNorm (M.tileMatrix side (scale L K k) i (M.tileBand side hL K F σ (k+1))) ≤
      3*σ := by
  rw [tileBand,M.tileMatrix_sub]
  refine (tileProbabilityNorm_sub _ _).trans ((add_le_add
    (M.truncateLevels_norm side hL K F (σ := 2*σ) (by positivity) k i)
    (M.truncateLevels_norm side hL K F hσ k i)).trans_eq ?_)
  ring

def updateRank (side : ProductTileSide) (L K : ℕ) (P : ℕ → M.EntryKernel) (k : ℕ)
    (i : M.ProductTileIndex) : ℕ :=
  tileLinearRank (M.tileMatrix side (scale L K k) i (P (k+1)-P k))

theorem updateRank_truncate (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (i : M.ProductTileIndex) :
    let P := M.truncateLevels side hL K F σ
    M.updateRank side L K P k i = M.deletedTileRank side (scale L K k) i (P k) σ := by
  intro P
  rw [updateRank,M.tileMatrix_sub,← tileLinearRank_neg,neg_sub]
  exact M.truncateLevels_rank side hL K F σ k i

theorem updateRank_band (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (i : M.ProductTileIndex) :
    let P := M.truncateLevels side hL K F
    M.updateRank side L K (M.tileBand side hL K F σ) k i ≤
      M.updateRank side L K (P (2*σ)) k i + M.updateRank side L K (P σ) k i := by
  intro P
  have he : M.tileBand side hL K F σ (k+1)-M.tileBand side hL K F σ k =
      (P (2*σ) (k+1)-P (2*σ) k)-(P σ (k+1)-P σ k) := by
    dsimp only [tileBand,P]
    abel
  rw [updateRank,he,M.tileMatrix_sub]
  exact tileLinearRank_sub _ _

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def updateWeight (side : ProductTileSide) (L K : ℕ) (P : ℕ → M.EntryKernel) (k : ℕ)
    (i : M.ProductTileIndex) : ℝ :=
  ((M.productTile side (scale L K k) i).card : ℝ)*M.updateRank side L K P k i

theorem updateWeight_nonneg (side : ProductTileSide) (L K : ℕ) (P : ℕ → M.EntryKernel)
    (k : ℕ) (i : M.ProductTileIndex) : 0 ≤ M.updateWeight side L K P k i := by
  unfold updateWeight
  positivity

theorem updateWeight_band (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) (σ : ℝ) (k : ℕ) (i : M.ProductTileIndex) :
    let P := M.truncateLevels side hL K F
    M.updateWeight side L K (M.tileBand side hL K F σ) k i ≤
      M.updateWeight side L K (P (2*σ)) k i + M.updateWeight side L K (P σ) k i := by
  intro P
  unfold updateWeight
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (M.updateRank_band side hL K F σ k i))
    (Nat.cast_nonneg _)

variable [M.AxisLaws] {D L K : ℕ}

theorem updateWeight_total (side : ProductTileSide) (hL : 2 ≤ L) (hD : scale L K 0 ≤ D)
    (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F) (hmax : ∀ p, ‖F p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) :
    let P := M.truncateLevels side hL K F σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ k ≤ K, Summable (M.updateWeight side L K P k)) ∧
    (∑ k ∈ range (K+1), ∑' i, M.updateWeight side L K P k i) ≤ V/σ^2 := by
  intro P V
  obtain ⟨B,_,h⟩ := M.truncate_levels
  obtain ⟨hb,hz,_⟩ := h side hL hD F hF hmax hσ
  constructor
  · intro k hk
    apply summable_of_ne_finset_zero
      (s := M.meetingTiles side (truncationScale_pos hL K k) (M.matrixBox (B*D)))
    intro i hi
    dsimp only [updateWeight,P]
    rw [M.updateRank_truncate,hz k hk i hi,Nat.cast_zero,mul_zero]
  · refine le_trans (le_of_eq ?_) (hb (K+1) le_rfl).2.2
    refine sum_congr rfl fun k hk => ?_
    dsimp only [updateWeight,P]
    simp_rw [M.updateRank_truncate]
    exact M.layerRankCost_tsum side (truncationScale_pos hL K k)
      (hb k (mem_range.mp hk).le).1 σ

/-- On the band, summing the two deletion budgets costs at most 5/4.
The level zero contribution is included. -/
theorem bandUpdateRank (side : ProductTileSide) (hL : 2 ≤ L) (hD : scale L K 0 ≤ D)
    (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F) (hmax : ∀ p, ‖F p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) :
    let A := M.tileBand side hL K F σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    A 0 = 0 ∧
    (∀ k i, tileProbabilityNorm (M.tileMatrix side (scale L K k) i (A (k+1))) ≤ 3*σ) ∧
    (∀ k ≤ K, Summable (M.updateWeight side L K A k)) ∧
    (∑ k ∈ range (K+1), ∑' i, M.updateWeight side L K A k i) ≤ (5/4)*V/σ^2 := by
  intro A V
  let P := M.truncateLevels side hL K F
  obtain ⟨hs,hlo⟩ := M.updateWeight_total side hL hD F hF hmax hσ
  obtain ⟨hs',hhi⟩ := M.updateWeight_total side hL hD F hF hmax (σ := 2*σ) (by positivity)
  have hsA (k) (hk : k ≤ K) : Summable (M.updateWeight side L K A k) :=
    Summable.of_nonneg_of_le (M.updateWeight_nonneg side L K A k)
      (M.updateWeight_band side hL K F σ k) ((hs' k hk).add (hs k hk))
  refine ⟨M.tileBand_zero side hL K F σ,M.tileBand_norm side hL K F hσ.le,hsA,?_⟩
  calc
    _ ≤ ∑ k ∈ range (K+1), ((∑' i, M.updateWeight side L K (P (2*σ)) k i) +
        ∑' i, M.updateWeight side L K (P σ) k i) := by
      refine sum_le_sum fun k hk => ?_
      have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [← (hs' k hk').tsum_add (hs k hk')]
      exact (hsA k hk').tsum_le_tsum (M.updateWeight_band side hL K F σ k)
        ((hs' k hk').add (hs k hk'))
    _ ≤ V/(2*σ)^2 + V/σ^2 := by rw [sum_add_distrib]; exact add_le_add hhi hlo
    _ = _ := by ring


theorem companionUpdateRank (side : ProductTileSide) (hL : 2 ≤ L) (hD : scale L K 0 ≤ D)
    (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F) (hmax : ∀ p, ‖F p‖ ≤ 1)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : σ ≤ τ) (ht : τ ≤ 2*σ) :
    let P := M.truncateLevels side hL K F τ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ k i, tileProbabilityNorm (M.tileMatrix side (scale L K k) i (P (k+1))) ≤ 2*σ) ∧
    (∑ k ∈ Icc 1 K, ∑' i, M.updateWeight side L K P k i) ≤ V/σ^2 := by
  intro P V
  have ht' := hσ.trans_le hτ
  refine ⟨fun k i => (M.truncateLevels_norm side hL K F ht'.le k i).trans ht,?_⟩
  have hV : 0 ≤ V := mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  refine le_trans ?_ ((M.updateWeight_total side hL hD F hF hmax ht').2.trans
    (div_le_div_of_nonneg_left hV (by positivity) (pow_le_pow_left₀ hσ.le hτ _)))
  exact sum_le_sum_of_subset_of_nonneg
    (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
    (fun k _ _ => tsum_nonneg (M.updateWeight_nonneg side L K P k))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def patchRows (side : ProductTileSide) (s t : ℕ) (i j : M.ProductTileIndex) :=
  M.productTileRows side t i ∩ M.productTileRows side s j

theorem patchColumns (side : ProductTileSide) {s t : ℕ} (hs : 0 < s) (hd : t ∣ s)
    (i j : M.ProductTileIndex) (hj : j ∈ M.meetingTiles side hs (M.productTile side t i)) :
    tileInterval t i.col ⊆ tileInterval s j.col ∧
    (M.patchRows side s t i j).Nonempty ∧
    M.productTile side t i ∩ M.productTile side s j =
      M.patchRows side s t i j ×ˢ tileInterval t i.col := by
  obtain ⟨⟨r,z⟩,hi,hj⟩ := (M.mem_meetingTiles side hs _ _).mp hj
  obtain ⟨hr,hz⟩ := mem_product.mp hi
  obtain ⟨hr',hz'⟩ := mem_product.mp hj
  have hc := tileInterval_nested hd hz hz'
  refine ⟨hc,⟨r,mem_inter.mpr ⟨hr,hr'⟩⟩,?_⟩
  ext ⟨x,y⟩
  simp only [productTile,patchRows,mem_inter,mem_product]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2,hc h.2⟩⟩

def patchAddress (side : ProductTileSide) {s : ℕ} (hs : 0 < s) (t : ℕ)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) : M.ProductTileIndex :=
  M.productTileAddress side hs r (i.col*t)

theorem patchAddress_mem (side : ProductTileSide) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (i : M.ProductTileIndex) {r : M.IncidenceRow} (hr : r ∈ M.productTileRows side t i) :
    let j := M.patchAddress side hs t i r
    j ∈ M.meetingTiles side hs (M.productTile side t i) ∧ r ∈ M.patchRows side s t i j := by
  intro j
  have hz : i.col*t ∈ tileInterval t i.col := by
    rw [tileInterval,mem_Ico,add_mul,one_mul]
    exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
  have h : (r,i.col*t) ∈ M.productTile side s j :=
    (M.mem_productTile_iff_address side hs j r _).mpr rfl
  exact ⟨(M.mem_meetingTiles side hs _ j).mpr ⟨_,mem_product.mpr ⟨hr,hz⟩,h⟩,
    mem_inter.mpr ⟨hr,(mem_product.mp h).1⟩⟩

theorem mem_patchRows_iff (side : ProductTileSide) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hd : t ∣ s) (i j : M.ProductTileIndex)
    (hj : j ∈ M.meetingTiles side hs (M.productTile side t i)) (r : M.IncidenceRow) :
    r ∈ M.patchRows side s t i j ↔
      r ∈ M.productTileRows side t i ∧ M.patchAddress side hs t i r = j := by
  constructor
  · intro hr
    have hz : i.col*t ∈ tileInterval t i.col := by
      rw [tileInterval,mem_Ico,add_mul,one_mul]
      exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
    obtain ⟨hr,hr'⟩ := mem_inter.mp hr
    exact ⟨hr,(M.mem_productTile_iff_address side hs j r _).mp
      (mem_product.mpr ⟨hr',(M.patchColumns side hs hd i j hj).1 hz⟩)⟩
  · rintro ⟨hr,rfl⟩
    exact (M.patchAddress_mem side hs ht i hr).2

theorem patchRows_partition [M.AxisLaws] (side : ProductTileSide)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hd : t ∣ s) (i : M.ProductTileIndex) :
    let J := M.meetingTiles side hs (M.productTile side t i)
    let B := M.patchRows side s t i
    (J.card : ℝ) ≤ M.windowPackingConstant M.productTileDiameter M.productTileRadius ∧
      J.biUnion B = M.productTileRows side t i ∧ (J : Set M.ProductTileIndex).PairwiseDisjoint B := by
  intro J B
  refine ⟨M.finer_tile_meeting side ht (Nat.le_of_dvd hs hd) i,?_,?_⟩
  · ext r
    constructor
    · intro h
      obtain ⟨j,_,hr⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hr).1
    · intro hr
      obtain ⟨hj,h⟩ := M.patchAddress_mem side hs ht i hr
      exact mem_biUnion.mpr ⟨_,hj,h⟩
  · intro j hj l hl hne
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    exact hne (((M.mem_patchRows_iff side hs ht hd i j hj r).mp hr).2.symm.trans
      ((M.mem_patchRows_iff side hs ht hd i l hl r).mp hr').2)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {R Z J E : Type*} [Fintype R] [Fintype Z] [Fintype E]

/-- Rows on different patches use the same coefficient indices. -/
def joinPatchRows (a : R → J) (U : J → Matrix R E ℂ) : Matrix R E ℂ :=
  Matrix.of fun x k => U (a x) x k

def listEnergy (U : Matrix R E ℂ) : ℝ :=
  (∑ x, ∑ k, ‖U x k‖^2) / Fintype.card R

theorem listEnergy_nonneg (U : Matrix R E ℂ) : 0 ≤ listEnergy U := by
  unfold listEnergy
  positivity

theorem patchMinimum [Nonempty R] (S : Finset J) (a : R → J) (ha : ∀ x, a x ∈ S)
    (cost : J → ℝ) :
    ∃ j ∈ S, (∀ i ∈ S, cost j ≤ cost i) ∧
      cost j ≤ (∑ i ∈ S, ((univ.filter fun x => a x = i).card : ℝ)*cost i)/Fintype.card R := by
  obtain ⟨x⟩ := (inferInstance : Nonempty R)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S cost ⟨_,ha x⟩
  refine ⟨j,hj,hmin,?_⟩
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card R : ℝ))]
  calc
    _ = ∑ _x : R, cost j := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ = ∑ i ∈ S, ((univ.filter fun x => a x = i).card : ℝ)*cost j := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := a)
        (fun y _ => ha y) (fun _ => cost j)]
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (Nat.cast_nonneg _)

/-- The comparison uses the new column probability measure even when
the preceding tile was larger. Restriction preserves the kernel entries. -/
theorem oldListsOnPatches [Nonempty R] (S : Finset J) (a : R → J) (ha : ∀ x, a x ∈ S)
    (U : J → Matrix R E ℂ) (V : J → Matrix Z E ℂ) (P : Matrix R Z ℂ)
    (hP : ∀ i ∈ S, ∀ x, a x = i → ∀ z, P x z = (U i * (V i)ᴴ) x z) :
    let W := joinPatchRows a U
    (∀ x z, P x z = (W * (V (a x))ᴴ) x z) ∧
    ∃ j ∈ S, (∀ i ∈ S, listEnergy (V j) ≤ listEnergy (V i)) ∧
      listEnergy (V j) ≤ (∑ i ∈ S, ((univ.filter fun x => a x = i).card : ℝ)*listEnergy (V i))/
        Fintype.card R := by
  intro W
  refine ⟨?_,patchMinimum S a ha (fun i => listEnergy (V i))⟩
  intro x z
  rw [hP _ (ha x) x rfl z,Matrix.mul_apply,Matrix.mul_apply]
  rfl

/-- A list declared on its old row type may be extended by zero at all
indices not yet assigned to that tile. This preserves each inner product. -/
def padList (e : E ↪ J) (U : Matrix R E ℂ) : Matrix R J ℂ :=
  Matrix.of fun x j => if h : ∃ k, e k = j then U x h.choose else 0

omit [Fintype R] in
theorem padList_apply (e : E ↪ J) (U : Matrix R E ℂ) (x : R) (k : E) :
    padList e U x (e k) = U x k := by
  have h : ∃ l, e l = e k := ⟨k,rfl⟩
  simp only [padList,Matrix.of_apply,dite_eq_left h,e.injective h.choose_spec]

omit [Fintype R] [Fintype Z] in
theorem padList_product [Fintype J] (e : E ↪ J) (U : Matrix R E ℂ) (V : Matrix Z E ℂ) :
    padList e U * (padList e V)ᴴ = U * Vᴴ := by
  ext x z
  rw [Matrix.mul_apply,Matrix.mul_apply,← sum_subset (subset_univ (univ.map e)),sum_map]
  · simp only [conjTranspose_apply,padList_apply]
  · intro j _ hj
    have hn : ¬ ∃ k, e k = j := by
      rintro ⟨k,hk⟩
      exact hj (mem_map.mpr ⟨k,mem_univ _,hk⟩)
    simp [padList,hn]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Take W to be the common box supplied by entryChain_support. There is
one slot per column for each meeting tile at each construction level. -/
abbrev PatchSlot (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) :=
  Σ k : Fin (K+1), (↥(M.meetingTiles side (truncationScale_pos hL K k.val) W)) × Fin (scale L K k.val)

def freshPatchSlot (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (k : Fin (K+1))
    (i : M.meetingTiles side (truncationScale_pos hL K k.val) W) :
    Fin (scale L K k.val) ↪ M.PatchSlot side hL K W where
  toFun j := ⟨k,i,j⟩
  inj' := by intro x y h; simpa using h

theorem freshPatchSlot_disjoint (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (k l : Fin (K+1))
    (i : M.meetingTiles side (truncationScale_pos hL K k.val) W)
    (j : M.meetingTiles side (truncationScale_pos hL K l.val) W)
    (hne : k ≠ l ∨ i.val ≠ j.val) :
    Disjoint (Set.range (M.freshPatchSlot side hL K W k i))
      (Set.range (M.freshPatchSlot side hL K W l j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  rcases hne with hk | hi
  · exact hk (congrArg Sigma.fst he.symm)
  · exact hi (congrArg (fun z : M.PatchSlot side hL K W => z.2.1.val) he.symm)

theorem patchAddress_card (side : ProductTileSide) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hd : t ∣ s) (i j : M.ProductTileIndex)
    (hj : j ∈ M.meetingTiles side hs (M.productTile side t i)) :
    (univ.filter fun r : M.productTileRows side t i => M.patchAddress side hs t i r.val = j).card =
      (M.patchRows side s t i j).card := by
  refine card_bij (fun r _ => r.val) ?_ ?_ ?_
  · intro r hr
    exact (M.mem_patchRows_iff side hs ht hd i j hj r.val).mpr ⟨r.property,(mem_filter.mp hr).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro r hr
    obtain ⟨h,hj⟩ := (M.mem_patchRows_iff side hs ht hd i j hj r).mp hr
    exact ⟨⟨r,h⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

theorem slotBlock_covers (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (k : Fin (K+1)) (i : M.ProductTileIndex)
    (F : M.EntryKernel) (hF : M.entrySupported W F)
    (hn : M.tileMatrix side (scale L K k.val) i F ≠ 0) :
    i ∈ M.meetingTiles side (truncationScale_pos hL K k.val) W := by
  by_contra h
  apply hn
  ext r z
  change F (r.val,z.val) = 0
  by_contra hne
  exact h ((M.mem_meetingTiles side _ _ _).mpr
    ⟨_,hF _ hne,mem_product.mpr ⟨r.property,z.property⟩⟩)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder
namespace NilpotentActions

variable {R Z J E : Type*} [Fintype R] [Fintype Z] [Fintype E]

def patchMaskRows (a : R → J) (i : J) (U : Matrix R E ℂ) : Matrix R E ℂ :=
  Matrix.of fun x k => if a x = i then U x k else 0

omit [Fintype R] [Fintype Z] in
theorem patchMaskRows_product (a : R → J) (i : J) (U : Matrix R E ℂ)
    (V : Matrix Z E ℂ) (x : R) (z : Z) :
    (patchMaskRows a i U * Vᴴ) x z = if a x = i then (U * Vᴴ) x z else 0 := by
  by_cases h : a x = i <;> simp [Matrix.mul_apply,patchMaskRows,h]

omit [Fintype R] [Fintype Z] in
theorem oldProductDefect_expansion (S : Finset J) (a : R → J) (ha : ∀ x, a x ∈ S)
    (U : Matrix R E ℂ) (V : J → Matrix Z E ℂ) (W : Matrix Z E ℂ) (A P : Matrix R Z ℂ)
    (hP : ∀ x z, P x z = (U * (V (a x))ᴴ) x z) :
    A-U*Wᴴ = (A-P)+∑ i ∈ S, patchMaskRows a i U * (V i-W)ᴴ := by
  ext x z
  rw [Matrix.sub_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply]
  simp_rw [patchMaskRows_product]
  rw [sum_ite_eq_of_mem S (a x) _ (ha x),conjTranspose_sub,Matrix.mul_sub,Matrix.sub_apply,hP]
  abel

theorem tileLinearRank_eq_rank (A : Matrix R Z ℂ) : tileLinearRank A = A.rank := by
  rw [tileLinearRank,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin]

omit [Fintype R] in
theorem tileLinearRank_add (A B : Matrix R Z ℂ) :
    tileLinearRank (A+B) ≤ tileLinearRank A+tileLinearRank B := by
  simpa only [sub_neg_eq_add,tileLinearRank_neg] using tileLinearRank_sub A (-B)

theorem tileLinearRank_product_le (U : Matrix R E ℂ) (V : Matrix Z E ℂ) :
    tileLinearRank (U * Vᴴ) ≤ tileLinearRank V := by
  simp only [tileLinearRank_eq_rank]
  exact (Matrix.rank_mul_le_right _ _).trans_eq (Matrix.rank_conjTranspose V)

def defectProjection (E : Matrix R Z ℂ) :=
  E.toEuclideanLin.range.starProjection

theorem oldProductDefect (S : Finset J) (a : R → J) (ha : ∀ x, a x ∈ S)
    (U : Matrix R E ℂ) (V : J → Matrix Z E ℂ) (W : Matrix Z E ℂ) (A P : Matrix R Z ℂ)
    (hP : ∀ x z, P x z = (U * (V (a x))ᴴ) x z) :
    let D := A-U*Wᴴ
    tileLinearRank D ≤ tileLinearRank (A-P) + ∑ i ∈ S, tileLinearRank (V i-W) ∧
    ∀ v, (1-defectProjection D) ((U*Wᴴ).toEuclideanLin v) =
      (1-defectProjection D) (A.toEuclideanLin v) := by
  intro D
  constructor
  · dsimp only [D]
    rw [oldProductDefect_expansion S a ha U V W A P hP]
    refine (tileLinearRank_add _ _).trans (add_le_add le_rfl ?_)
    refine (tileLinearRank_sum_le S (fun i => patchMaskRows a i U * (V i-W)ᴴ)).trans ?_
    exact sum_le_sum fun i _ => tileLinearRank_product_le _ _
  · intro v
    have he : (1-defectProjection D) (D.toEuclideanLin v) = 0 := by
      rw [_root_.sub_apply,one_apply_eq_self,defectProjection,
        Submodule.starProjection_eq_self_iff.mpr (show D.toEuclideanLin v ∈ D.toEuclideanLin.range from ⟨v,rfl⟩),
        sub_self]
    have hd : D.toEuclideanLin v = A.toEuclideanLin v-(U*Wᴴ).toEuclideanLin v := by
      dsimp only [D]
      rw [map_sub,LinearMap.sub_apply]
    rw [hd,map_sub] at he
    exact (sub_eq_zero.mp he).symm

end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def keptListIndices (A : E →L[ℂ] F) (c : ℝ) : Finset (PositiveSingularIndex A.toLinearMap) :=
  univ.filter fun i => A.toLinearMap.singularValues i.val ^ 2 ≤ c

/-- The removed left singular vectors span the part of the Gram matrix
above the threshold. Singular values with square c are retained. -/
def gramCutSpace (A : E →L[ℂ] F) (c : ℝ) : Submodule ℂ F :=
  (singularPart A.toLinearMap (keptListIndices A c)ᶜ).toLinearMap.range

theorem gramCutSpace_rank (A : E →L[ℂ] F) (c : ℝ) :
    finrank ℂ (gramCutSpace A c) = ((keptListIndices A c)ᶜ).card :=
  singularPart_rank _ _

theorem complementProjection_norm (V : Submodule ℂ F) : ‖1-V.starProjection‖ ≤ 1 := by
  rw [← Submodule.starProjection_orthogonal']
  exact Vᗮ.starProjection_norm_le

theorem gramCutSpace_removed (A : E →L[ℂ] F) (c : ℝ) (x : E) :
    A x - singularPart A.toLinearMap (keptListIndices A c) x ∈ gramCutSpace A c := by
  refine ⟨x,?_⟩
  change singularPart A.toLinearMap (keptListIndices A c)ᶜ x = _
  rw [← singularPart_compl]
  rfl

theorem gramCutSpace_norm (A : E →L[ℂ] F) {c : ℝ} (hc : 0 ≤ c) :
    ‖(1-(gramCutSpace A c).starProjection).comp A‖^2 ≤ c := by
  let V := gramCutSpace A c
  let B := singularPart A.toLinearMap (keptListIndices A c)
  have hB : ‖B‖ ≤ Real.sqrt c := by
    apply singularPart_norm _ _ (Real.sqrt_nonneg _)
    intro i hi
    exact (Real.le_sqrt (A.toLinearMap.singularValues_nonneg i.val) hc).mpr
      (mem_filter.mp hi).2
  have h : (1-V.starProjection).comp A = (1-V.starProjection).comp B := by
    ext x
    have hx : (1-V.starProjection) (A x-B x) = 0 := by
      rw [sub_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr
        (gramCutSpace_removed A c x),sub_self]
    rw [map_sub] at hx
    exact sub_eq_zero.mp hx
  rw [h]
  apply (Real.le_sqrt (norm_nonneg _) hc).mp
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (complementProjection_norm V)).trans hB)

end NilpotentActions
end

noncomputable section
open Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

def factorRank (A : E →L[ℂ] F) := finrank ℂ A.toLinearMap.range

omit [FiniteDimensional ℂ F] in
theorem factorRank_add (A B : E →L[ℂ] F) :
    factorRank (A+B) ≤ factorRank A+factorRank B := by
  have h := LinearMap.rank_add_le A.toLinearMap B.toLinearMap
  simp only [LinearMap.rank,← finrank_eq_rank,← Nat.cast_add,Nat.cast_le] at h
  exact h

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem factorRank_comp_left (A : F →L[ℂ] G) (B : E →L[ℂ] F) :
    factorRank (A.comp B) ≤ factorRank A := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨B x,rfl⟩

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem factorRank_comp_right (A : F →L[ℂ] G) (B : E →L[ℂ] F) :
    factorRank (A.comp B) ≤ factorRank B := by
  change finrank ℂ (A.toLinearMap.comp B.toLinearMap).range ≤ _
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem factorRank_starProjection (V : Submodule ℂ F) : factorRank V.starProjection = finrank ℂ V := by
  have h : V.starProjection.toLinearMap.range = V := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact V.starProjection_apply_mem x
    · intro x hx
      exact ⟨x,Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [factorRank,h]

def cutResidual (A : E →L[ℂ] F) (R S : Submodule ℂ F) (T : Submodule ℂ E) : E →L[ℂ] F :=
  let B := (1-R.starProjection).comp A
  let C := (1-S.starProjection).comp B
  A-C.comp (1-T.starProjection)

theorem cutResidual_rank (A : E →L[ℂ] F) (R S : Submodule ℂ F) (T : Submodule ℂ E) :
    factorRank (cutResidual A R S T) ≤ finrank ℂ R + finrank ℂ S + finrank ℂ T := by
  let B := (1-R.starProjection).comp A
  let C := (1-S.starProjection).comp B
  have he : cutResidual A R S T = R.starProjection.comp A + S.starProjection.comp B +
      C.comp T.starProjection := by
    ext x
    simp only [cutResidual,B,C,sub_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      _root_.add_apply,map_sub]
    abel
  rw [he]
  refine (factorRank_add _ _).trans (add_le_add ((factorRank_add _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · exact (factorRank_comp_left _ _).trans_eq (factorRank_starProjection R)
  · exact (factorRank_comp_left _ _).trans_eq (factorRank_starProjection S)
  · exact (factorRank_comp_right _ _).trans_eq (factorRank_starProjection T)

theorem cutResidual_norm (A : E →L[ℂ] F) (R S : Submodule ℂ F) (T : Submodule ℂ E) :
    ‖cutResidual A R S T‖ ≤ 2*‖A‖ := by
  let B := (1-R.starProjection).comp A
  let C := (1-S.starProjection).comp B
  have hB : ‖B‖ ≤ ‖A‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (complementProjection_norm R))
  have hC : ‖C‖ ≤ ‖B‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (complementProjection_norm S))
  have hT : ‖C.comp (1-T.starProjection)‖ ≤ ‖C‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (complementProjection_norm T))
  rw [two_mul]
  exact (norm_sub_le A (C.comp (1-T.starProjection))).trans
    (add_le_add le_rfl (hT.trans (hC.trans hB)))

end NilpotentActions
end

noncomputable section
open Finset Module InnerProductSpace
open scoped Classical
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {ι : Type*} [Fintype ι]

def freshList (e : ι → G) (v : ι → F) (a : ι → ℝ) : G →L[ℂ] F :=
  ∑ i, (a i : ℂ) • rankOne ℂ (v i) (e i)

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] in
theorem freshList_apply (e : ι → G) (v : ι → F) (a : ι → ℝ) (x : G) :
    freshList e v a x = ∑ i, ((a i : ℂ) * inner ℂ (e i) x) • v i := by
  simp only [freshList,_root_.sum_apply,smul_apply,rankOne_apply,smul_smul]

theorem freshList_adjoint (e : ι → G) (v : ι → F) (a : ι → ℝ) :
    (freshList e v a).adjoint = freshList v e a := by
  simp only [freshList,map_sum,map_smulₛₗ,Complex.conj_ofReal,adjoint_rankOne]

theorem freshList_input {e : ι → G} (he : Orthonormal ℂ e) (v : ι → F) (a : ι → ℝ) (i : ι) :
    freshList e v a (e i) = (a i : ℂ) • v i := by
  rw [freshList_apply,sum_eq_single i]
  · rw [orthonormal_iff_ite.mp he i i,ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [he.inner_eq_zero hj,mul_zero,zero_smul]
  · simp

theorem freshList_rank (e : ι → G) {v : ι → F} (hv : Orthonormal ℂ v) (a : ι → ℝ) :
    factorRank (freshList e v a) ≤ Fintype.card ι := by
  rw [← finrank_span_eq_card hv.linearIndependent]
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  change freshList e v a x ∈ _
  rw [freshList_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem freshList_norm {e : ι → G} (he : Orthonormal ℂ e)
    {v : ι → F} (hv : Orthonormal ℂ v) (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, (a i)^2 ≤ c) : ‖freshList e v a‖^2 ≤ c := by
  apply (Real.le_sqrt (norm_nonneg _) hc).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),freshList_apply,norm_sq_orthonormal_sum hv,
    mul_pow,Real.sq_sqrt hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.sum_inner_products_le (s := univ) x) hc)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

omit [FiniteDimensional ℂ F] in
theorem freshList_mixed (e : ι → G) (v : ι → E) (a : ι → ℝ)
    (U : G →L[ℂ] F) (hU : ∀ i, U (e i) = 0) :
    U.comp (freshList e v a).adjoint = 0 := by
  ext x
  rw [ContinuousLinearMap.comp_apply,freshList_adjoint,freshList_apply,map_sum]
  simp only [map_smul,hU,smul_zero,sum_const_zero]
  rfl

theorem freshList_append (e : ι → G) (v : ι → F) (w : ι → E) (a : ι → ℝ)
    (U : G →L[ℂ] F) (V : G →L[ℂ] E)
    (hU : ∀ i, U (e i) = 0) (hV : ∀ i, V (e i) = 0) :
    (U+freshList e v a).comp (V+freshList e w a).adjoint =
    U.comp V.adjoint+(freshList e v a).comp (freshList e w a).adjoint := by
  have hm := congrArg ContinuousLinearMap.adjoint (freshList_mixed e v a V hV)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,map_zero] at hm
  rw [map_add,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add,freshList_mixed e w a U hU,hm,add_zero,zero_add]


theorem adjoint_gram_norm (U : G →L[ℂ] F) : ‖U.comp U.adjoint‖ = ‖U‖^2 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self U.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint.norm_map,← sq] at h
  exact h

theorem freshList_append_norm (e : ι → G) (v : ι → F) (a : ι → ℝ)
    (U : G →L[ℂ] F) (hU : ∀ i, U (e i) = 0) :
    ‖U+freshList e v a‖^2 ≤ ‖U‖^2+‖freshList e v a‖^2 := by
  rw [← adjoint_gram_norm,← adjoint_gram_norm U,← adjoint_gram_norm (freshList e v a),
    freshList_append e v v a U U hU hU]
  exact norm_add_le _ _

end NilpotentActions
end

noncomputable section
open Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

def cutList (U : G →L[ℂ] F) (σ : ℝ) :=
  (1-(gramCutSpace U (120*σ)).starProjection).comp U

omit [FiniteDimensional ℂ F] in
theorem complement_range_product (A B : E →L[ℂ] F) :
    let R := (A-B).toLinearMap.range
    (1-R.starProjection).comp A = (1-R.starProjection).comp B := by
  intro R
  ext x
  have he : (1-R.starProjection) (A x-B x) = 0 := by
    have hmem : A x-B x ∈ R := ⟨x,rfl⟩
    rw [sub_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr hmem,sub_self]
  rw [map_sub] at he
  exact sub_eq_zero.mp he

/-- Remove the old product defect first. Then remove the two high Gram
spaces. The missing matrix has norm at most six times the threshold. -/
theorem factorCutDefect (A : E →L[ℂ] F) (U : G →L[ℂ] F) (V : G →L[ℂ] E)
    {σ : ℝ} (hσ : 0 ≤ σ) (hA : ‖A‖ ≤ 3*σ) {n : ℕ}
    (hn : factorRank (A-U.comp V.adjoint) ≤ n) :
    let R := (A-U.comp V.adjoint).toLinearMap.range
    let U' := (1-R.starProjection).comp U
    let S := gramCutSpace U' (120*σ)
    let T := gramCutSpace V (120*σ)
    let D := A-(cutList U' σ).comp (cutList V σ).adjoint
    D = cutResidual A R S T ∧
    factorRank D ≤ n + (finrank ℂ S + finrank ℂ T) ∧
    ‖D‖ ≤ 6*σ ∧ ‖cutList U' σ‖^2 ≤ 120*σ ∧ ‖cutList V σ‖^2 ≤ 120*σ := by
  intro R U' S T D
  have he : D = cutResidual A R S T := by
    have hT : T.starProjection.adjoint = T.starProjection := isSelfAdjoint_starProjection T
    change A-((1-S.starProjection).comp U').comp ((1-T.starProjection).comp V).adjoint = _
    rw [ContinuousLinearMap.adjoint_comp,map_sub,ContinuousLinearMap.adjoint_one,hT]
    dsimp only [cutResidual]
    rw [complement_range_product A (U.comp V.adjoint)]
    rfl
  have hR : finrank ℂ R ≤ n := hn
  refine ⟨he,?_,?_,gramCutSpace_norm U' (by positivity),gramCutSpace_norm V (by positivity)⟩
  · rw [he,← add_assoc]
    exact (cutResidual_rank A R S T).trans (by gcongr)
  · rw [he]
    exact (cutResidual_norm A R S T).trans (by linarith)

end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

def columnMass (U : E →L[ℂ] F) : ℝ :=
  (LinearMap.trace ℂ F (U.comp U.adjoint).toLinearMap).re

theorem columnMass_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (U : E →L[ℂ] F) :
    columnMass U = ∑ i, ‖U (b i)‖^2 := by
  change (LinearMap.trace ℂ F (U.toLinearMap.comp U.adjoint.toLinearMap)).re = _
  rw [LinearMap.trace_comp_comm',LinearMap.trace_eq_sum_inner _ b,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (inner ℂ (b i) (U.adjoint (U (b i)))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change ((‖U (b i)‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem columnMass_append {ι : Type*} [Fintype ι] (e : ι → E) (v : ι → F) (a : ι → ℝ)
    (U : E →L[ℂ] F) (hU : ∀ i, U (e i) = 0) :
    columnMass (U+freshList e v a) = columnMass U + columnMass (freshList e v a) := by
  unfold columnMass
  rw [freshList_append e v v a U U hU hU,ContinuousLinearMap.toLinearMap_add,map_add,Complex.add_re]

theorem columnMass_complement_le (V : Submodule ℂ F) (U : E →L[ℂ] F) :
    columnMass ((1-V.starProjection).comp U) ≤ columnMass U := by
  let b := singularInputBasis U.toLinearMap
  rw [columnMass_basis b,columnMass_basis b]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact ((1-V.starProjection : F →L[ℂ] F).le_opNorm (U (b i))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (complementProjection_norm V))

theorem columnMass_singular (U : E →L[ℂ] F) :
    columnMass U = ∑ i : PositiveSingularIndex U.toLinearMap, U.toLinearMap.singularValues i.val ^ 2 := by
  let T := U.toLinearMap
  let S := univ.filter fun i : SingularIndex E => 0 < T.singularValues i.val
  rw [columnMass_basis (singularInputBasis T)]
  change (∑ i : SingularIndex E, ‖T (singularInputBasis T i)‖^2) = _
  simp_rw [norm_apply_singularInput]
  rw [← sum_subset (s₁ := S) (s₂ := univ) (filter_subset _ _)]
  · unfold S
    rw [← sum_subtype_eq_sum_filter,subtype_univ]
  · intro i _ hi
    have h := le_of_not_gt fun hp : 0 < T.singularValues i.val => hi (mem_filter.mpr ⟨mem_univ _,hp⟩)
    rw [le_antisymm h (T.singularValues_nonneg _)]
    norm_num

theorem columnMass_le_rank (U : E →L[ℂ] F) :
    columnMass U ≤ factorRank U * ‖U‖^2 := by
  rw [columnMass_singular,factorRank,← card_positiveSingularIndex]
  calc
    _ ≤ ∑ _i : PositiveSingularIndex U.toLinearMap, ‖U‖^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← norm_apply_singularInput U.toLinearMap i.val]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact (U.le_opNorm _).trans_eq (by
        rw [(singularInputBasis U.toLinearMap).orthonormal.norm_eq_one,mul_one])
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]

theorem gramCutSpace_kills (U : E →L[ℂ] F) (c : ℝ)
    (i : PositiveSingularIndex U.toLinearMap) (hi : i ∈ (keptListIndices U c)ᶜ) :
    (1-(gramCutSpace U c).starProjection) (U (singularInputBasis U.toLinearMap i.val)) = 0 := by
  have h : U (singularInputBasis U.toLinearMap i.val) ∈ gramCutSpace U c := by
    refine ⟨singularInputBasis U.toLinearMap i.val,?_⟩
    exact (singularPart_input _ _ _ hi).trans (singularOutput_scaled _ i)
  rw [sub_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr h,sub_self]


theorem columnMass_cut (U : E →L[ℂ] F) (c : ℝ) :
    columnMass ((1-(gramCutSpace U c).starProjection).comp U) +
      c*finrank ℂ (gramCutSpace U c) ≤ columnMass U := by
  let b := singularInputBasis U.toLinearMap
  let P := 1-(gramCutSpace U c).starProjection
  let lost (i : SingularIndex E) := ‖U (b i)‖^2 - ‖P (U (b i))‖^2
  let H := (keptListIndices U c)ᶜ
  have hn (i : SingularIndex E) : 0 ≤ lost i := by
    refine sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    exact (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (complementProjection_norm _))
  have hl (i : PositiveSingularIndex U.toLinearMap) (hi : i ∈ H) : c ≤ lost i.val := by
    have hh := (not_le.mp (fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)) :
      c < U.toLinearMap.singularValues i.val ^ 2)
    have hz : P (U (b i.val)) = 0 := gramCutSpace_kills U c i hi
    have he : ‖U (b i.val)‖ = U.toLinearMap.singularValues i.val :=
      norm_apply_singularInput U.toLinearMap i.val
    dsimp only [lost]
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,he]
    exact hh.le
  rw [columnMass_basis b,columnMass_basis b,gramCutSpace_rank,add_comm,← le_sub_iff_add_le,
    ← sum_sub_distrib]
  change c*(H.card : ℝ) ≤ ∑ i, lost i
  calc
    _ = ∑ _i ∈ H, c := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ H, lost i.val := sum_le_sum hl
    _ = ∑ i ∈ H.image Subtype.val, lost i := (sum_image
      (fun _ _ _ _ he => Subtype.ext he)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)

end NilpotentActions
end

noncomputable section
open Finset Module InnerProductSpace
open scoped Classical
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

abbrev singularRoot (D : E →L[ℂ] F) (i : PositiveSingularIndex D.toLinearMap) : ℝ :=
  Real.sqrt (D.toLinearMap.singularValues i.val)

def appendLeft (D : E →L[ℂ] F) (e : PositiveSingularIndex D.toLinearMap → G) :=
  freshList e (singularOutput D.toLinearMap) (singularRoot D)

def appendRight (D : E →L[ℂ] F) (e : PositiveSingularIndex D.toLinearMap → G) :=
  freshList e (fun i => singularInputBasis D.toLinearMap i.val) (singularRoot D)

theorem singularRoot_sq (D : E →L[ℂ] F) (i : PositiveSingularIndex D.toLinearMap) :
    (singularRoot D i)^2 ≤ ‖D‖ := by
  rw [singularRoot,Real.sq_sqrt (D.toLinearMap.singularValues_nonneg _),← norm_apply_singularInput]
  exact (D.le_opNorm _).trans_eq (by rw [(singularInputBasis D.toLinearMap).orthonormal.norm_eq_one,mul_one])

theorem appendBalanced_product (D : E →L[ℂ] F)
    {e : PositiveSingularIndex D.toLinearMap → G} (he : Orthonormal ℂ e) :
    (appendLeft D e).comp (appendRight D e).adjoint = D := by
  ext x
  rw [ContinuousLinearMap.comp_apply,appendRight,freshList_adjoint,freshList_apply,map_sum]
  refine Eq.trans ?_ (singular_expansion D.toLinearMap x).symm
  apply sum_congr rfl
  intro i _
  rw [map_smul,appendLeft,freshList_input he,smul_smul]
  have hx : (singularRoot D i : ℂ)^2 = D.toLinearMap.singularValues i.val := by
    rw [← Complex.ofReal_pow,singularRoot,Real.sq_sqrt i.property.le]
  rw [← hx]
  congr 1
  ring


theorem appended_norm_budget {ι : Type*} [Fintype ι] (e : ι → G) (v : ι → F) (a : ι → ℝ)
    (U : G →L[ℂ] F) (hU : ∀ i, U (e i) = 0) {σ : ℝ}
    (hu : ‖U‖^2 ≤ 120*σ) (ha : ‖freshList e v a‖^2 ≤ 6*σ) :
    ‖U+freshList e v a‖^2 ≤ 126*σ :=
  (freshList_append_norm e v a U hU).trans ((add_le_add hu ha).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem appendBalancedSvd (D : E →L[ℂ] F)
    {e : PositiveSingularIndex D.toLinearMap → G} (he : Orthonormal ℂ e)
    (U : G →L[ℂ] F) (V : G →L[ℂ] E)
    (hU : ∀ i, U (e i) = 0) (hV : ∀ i, V (e i) = 0)
    {σ : ℝ} (hu : ‖U‖^2 ≤ 120*σ) (hv : ‖V‖^2 ≤ 120*σ) (hD : ‖D‖ ≤ 6*σ) :
    let A := appendLeft D e
    let B := appendRight D e
    (U+A).comp (V+B).adjoint = U.comp V.adjoint+D ∧
    ‖U+A‖^2 ≤ 126*σ ∧ ‖V+B‖^2 ≤ 126*σ ∧
    factorRank A ≤ factorRank D ∧ factorRank B ≤ factorRank D := by
  intro A B
  let f := D.toLinearMap
  let v (i : PositiveSingularIndex f) := singularInputBasis f i.val
  have hv' : Orthonormal ℂ v := (singularInputBasis f).orthonormal.comp _ Subtype.val_injective
  have hu' := orthonormal_singularOutput f
  have hA : ‖A‖^2 ≤ ‖D‖ := freshList_norm he hu' (singularRoot D) (norm_nonneg D) (singularRoot_sq D)
  have hB : ‖B‖^2 ≤ ‖D‖ := freshList_norm he hv' (singularRoot D) (norm_nonneg D) (singularRoot_sq D)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (freshList_append e (singularOutput f) v (singularRoot D) U V hU hV).trans
      (congrArg (U.comp V.adjoint + ·) (appendBalanced_product D he))
  · exact appended_norm_budget e (singularOutput f) (singularRoot D) U hU hu (hA.trans hD)
  · exact appended_norm_budget e v (singularRoot D) V hV hv (hB.trans hD)
  · exact (freshList_rank e hu' (singularRoot D)).trans_eq (card_positiveSingularIndex f)
  · exact (freshList_rank e hv' (singularRoot D)).trans_eq (card_positiveSingularIndex f)

end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem factorRank_triangle (A B C : G →L[ℂ] F) :
    factorRank (A-C) ≤ factorRank (A-B)+factorRank (B-C) := by
  rw [show A-C = (A-B)+(B-C) by abel]
  exact factorRank_add _ _

theorem factorRank_proj_change (U : G →L[ℂ] F) (R : Submodule ℂ F) :
    factorRank ((1-R.starProjection).comp U-U) ≤ finrank ℂ R := by
  have he : (1-R.starProjection).comp U-U = -(R.starProjection.comp U) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply,sub_apply,one_apply_eq_self,neg_apply]
    abel
  rw [he]
  have h : factorRank (-(R.starProjection.comp U)) = factorRank (R.starProjection.comp U) := by
    unfold factorRank
    change finrank ℂ (-(R.starProjection.comp U).toLinearMap).range = _
    rw [LinearMap.range_neg]
  exact h.trans_le ((factorRank_comp_left _ _).trans_eq (factorRank_starProjection R))

/-- Each change has three contributions. For the left list these are the
defect projection, the Gram projection and the new columns. On the right
the first term is the discrepancy with the chosen patch. -/
theorem patchChangeRanks (U : G →L[ℂ] F) (V W : G →L[ℂ] E) (R : Submodule ℂ F)
    (S : Submodule ℂ F) (T : Submodule ℂ E) (A : G →L[ℂ] F) (B : G →L[ℂ] E)
    {d : ℕ} (hR : finrank ℂ R ≤ d) (hS : finrank ℂ S ≤ d) (hT : finrank ℂ T ≤ d)
    (hV : factorRank (V-W) ≤ d) (hA : factorRank A ≤ d) (hB : factorRank B ≤ d)
    (P : F →L[ℂ] F) (Q : E →L[ℂ] E) :
    let U' := (1-R.starProjection).comp U
    let U₁ := (1-S.starProjection).comp U'
    let V₁ := (1-T.starProjection).comp V
    factorRank (P.comp (U₁ + A-U)) ≤ 3*d ∧ factorRank (Q.comp (V₁ + B-W)) ≤ 3*d := by
  intro U' U₁ V₁
  constructor
  · refine (factorRank_comp_right _ _).trans ?_
    have h1 : factorRank (U'-U) ≤ d := (factorRank_proj_change U R).trans hR
    have h2 : factorRank (U₁-U') ≤ d := (factorRank_proj_change U' S).trans hS
    have h3 := factorRank_triangle (U₁+A) U₁ U
    rw [add_sub_cancel_left] at h3
    have h4 := factorRank_triangle U₁ U' U
    omega
  · refine (factorRank_comp_right _ _).trans ?_
    have h1 : factorRank (V₁-V) ≤ d := (factorRank_proj_change V T).trans hT
    have h2 := factorRank_triangle (V₁+B) V₁ W
    rw [add_sub_cancel_left] at h2
    have h3 := factorRank_triangle V₁ V W
    omega

end NilpotentActions
end

noncomputable section
open Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Each retained old list gains at most six times the threshold per
new column. This estimate is independent of the coefficient dimension. -/
theorem append_mass_budget {ι : Type*} [Fintype ι] (e : ι → G) (v : ι → F) (a : ι → ℝ)
    (U : G →L[ℂ] F) (hU : ∀ i, U (e i) = 0)
    {σ : ℝ} {d : ℕ} (hD : ‖freshList e v a‖^2 ≤ 6*σ)
    (hr : factorRank (freshList e v a) ≤ d) :
    columnMass (U+freshList e v a) ≤ columnMass U + 6*σ*d := by
  rw [columnMass_append _ _ _ _ hU,mul_comm (6*σ)]
  exact add_le_add le_rfl ((columnMass_le_rank _).trans
    (mul_le_mul (Nat.cast_le.mpr hr) hD (sq_nonneg _) (Nat.cast_nonneg _)))

private theorem mass_step_bound {a b u v s t m σ : ℝ} {r₁ r₂ d : ℕ}
    (hu : u + 120*σ*r₁ ≤ s) (hv : v + 120*σ*r₂ ≤ t) (hm : s+t ≤ m)
    (ha : a ≤ u + 6*σ*d) (hb : b ≤ v + 6*σ*d) :
    a+b ≤ m-120*σ*((r₁+r₂:ℕ):ℝ)+12*σ*d := by
  rw [Nat.cast_add]
  linarith

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem listMassStep (U : G →L[ℂ] F) (V : G →L[ℂ] E) (R : Submodule ℂ F)
    (D : E →L[ℂ] F) {e : PositiveSingularIndex D.toLinearMap → G} (he : Orthonormal ℂ e)
    (hU : ∀ i, U (e i) = 0) (hV : ∀ i, V (e i) = 0)
    {σ m : ℝ} {d : ℕ} (hD : ‖D‖ ≤ 6*σ) (hd : factorRank D ≤ d)
    (hm : columnMass U + columnMass V ≤ m) :
    let U' := (1-R.starProjection).comp U
    let r := finrank ℂ (gramCutSpace U' (120*σ)) + finrank ℂ (gramCutSpace V (120*σ))
    columnMass (cutList U' σ + appendLeft D e) + columnMass (cutList V σ + appendRight D e) ≤
      m-120*σ*r+12*σ*d := by
  intro U' r
  have hu : columnMass (cutList U' σ) + 120*σ*finrank ℂ (gramCutSpace U' (120*σ)) ≤
      columnMass U := (columnMass_cut U' (120*σ)).trans (columnMass_complement_le R U)
  have hv : columnMass (cutList V σ) + 120*σ*finrank ℂ (gramCutSpace V (120*σ)) ≤
      columnMass V := columnMass_cut V (120*σ)

  let f := D.toLinearMap
  let v (i : PositiveSingularIndex f) := singularInputBasis f i.val
  have hv' : Orthonormal ℂ v := (singularInputBasis f).orthonormal.comp _ Subtype.val_injective
  have hu' := orthonormal_singularOutput f
  have hU' (i) : cutList U' σ (e i) = 0 := by simp [cutList,U',hU]
  have hV' (i) : cutList V σ (e i) = 0 := by simp [cutList,hV]
  have hr : Fintype.card (PositiveSingularIndex f) ≤ d :=
    (card_positiveSingularIndex f).trans_le hd
  refine mass_step_bound hu hv hm ?_ ?_
  · exact append_mass_budget e (singularOutput f) (singularRoot D) _ hU'
      ((freshList_norm he hu' (singularRoot D) (norm_nonneg D) (singularRoot_sq D)).trans hD)
      ((freshList_rank e hu' (singularRoot D)).trans hr)
  · exact append_mass_budget e v (singularRoot D) _ hV'
      ((freshList_norm he hv' (singularRoot D) (norm_nonneg D) (singularRoot_sq D)).trans hD)
      ((freshList_rank e hv' (singularRoot D)).trans hr)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- State zero contains the input support. Each subsequent state includes
every point of each new tile meeting the preceding state. -/
def activePoints (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) : ℕ → Finset M.MatrixEntry
  | 0 => W
  | k+1 => (M.meetingTiles side (truncationScale_pos hL K k)
      (activePoints side hL K W k)).biUnion (M.productTile side (scale L K k))

def activeTiles (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (k : ℕ) :=
  M.meetingTiles side (truncationScale_pos hL K k) (M.activePoints side hL K W k)

variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)

theorem activePoints_succ (k : ℕ) :
    M.activePoints side hL K W (k+1) =
      (M.activeTiles side hL K W k).biUnion (M.productTile side (scale L K k)) := by
  rw [activePoints,activeTiles]

theorem activePoints_mono : Monotone (M.activePoints side hL K W) := by
  apply monotone_nat_of_le_succ
  intro k p hp
  rw [M.activePoints_succ]
  obtain ⟨i,hi,_⟩ := M.productTile_partition side (truncationScale_pos hL K k) p.1 p.2
  exact mem_biUnion.mpr ⟨i,(M.mem_meetingTiles side _ _ i).mpr ⟨p,hp,hi⟩,hi⟩

theorem activePoints_iff {k : ℕ} {i : M.ProductTileIndex} {p : M.MatrixEntry}
    (hp : p ∈ M.productTile side (scale L K k) i) :
    p ∈ M.activePoints side hL K W (k+1) ↔ i ∈ M.activeTiles side hL K W k := by
  rw [M.activePoints_succ,mem_biUnion]
  refine ⟨?_,fun hi => ⟨i,hi,hp⟩⟩
  rintro ⟨j,hj,h⟩
  have ha := M.mem_productTile_iff_address side (truncationScale_pos hL K k)
  rwa [← (ha i p.1 p.2).mp hp,(ha j p.1 p.2).mp h]

theorem truncateLevels_active {F : M.EntryKernel} (hF : M.entrySupported W F) (σ : ℝ) (k : ℕ) :
    M.entrySupported (M.activePoints side hL K W k) (M.truncateLevels side hL K F σ k) := by
  induction k with
  | zero => rw [activePoints,M.truncateLevels_zero]; exact hF
  | succ k ih =>
    rw [M.truncateLevels_succ]
    intro p hp
    obtain ⟨i,hi,q,hq,hne⟩ := M.truncateLayer_predecessor side _ _ _ p hp
    exact (M.activePoints_iff side hL K W hi).mpr
      ((M.mem_meetingTiles side _ _ i).mpr ⟨q,ih q hne,hq⟩)

theorem tileBand_active {F : M.EntryKernel} (hF : M.entrySupported W F) (σ : ℝ) (k : ℕ) :
    M.entrySupported (M.activePoints side hL K W k) (M.tileBand side hL K F σ k) := by
  intro p hp
  by_contra h
  have hz (a : ℝ) : M.truncateLevels side hL K F a k p = 0 :=
    by_contra fun hne => h (M.truncateLevels_active side hL K W hF a k p hne)
  exact hp (by rw [tileBand,Pi.sub_apply,hz,hz,sub_self])

theorem inactive_updateRank {F : M.EntryKernel} (hF : M.entrySupported W F) (σ : ℝ)
    {k : ℕ} {i : M.ProductTileIndex} (hi : i ∉ M.activeTiles side hL K W k) :
    M.updateRank side L K (M.tileBand side hL K F σ) k i = 0 := by
  let P := M.tileBand side hL K F σ
  have hz : M.tileMatrix side (scale L K k) i (P (k+1)-P k) = 0 := by
    ext r z
    let p := (r.val,z.val)
    have hp : p ∈ M.productTile side (scale L K k) i := mem_product.mpr ⟨r.property,z.property⟩
    have ha : p ∉ M.activePoints side hL K W (k+1) :=
      fun h => hi ((M.activePoints_iff side hL K W hp).mp h)
    have hv (j : ℕ) (hj : j ≤ k+1) : P j p = 0 := by
      by_contra hn
      exact ha (M.activePoints_mono side hL K W hj (M.tileBand_active side hL K W hF σ j p hn))
    change P (k+1) p-P k p = 0
    rw [hv _ le_rfl,hv _ (Nat.le_succ _),sub_self]
  change tileLinearRank (M.tileMatrix side (scale L K k) i (P (k+1)-P k)) = 0
  rw [hz]
  simp [tileLinearRank]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)

def levelAddress (k : ℕ) (p : M.MatrixEntry) :=
  M.productTileAddress side (truncationScale_pos hL K k) p.1 p.2

/-- At level zero the previous scale is the same and the old lists
are zero. This convention gives a single patch on each initial tile. -/
def patchIndices (k : ℕ) (i : M.ProductTileIndex) :=
  M.meetingTiles side (truncationScale_pos hL K (k-1)) (M.productTile side (scale L K k) i)

def changeRows (L K k : ℕ) (i j : M.ProductTileIndex) :=
  M.patchRows side (scale L K (k-1)) (scale L K k) i j

theorem patch_membership {k : ℕ} {i j : M.ProductTileIndex}
    (hj : j ∈ M.patchIndices side hL K k i) (p : M.MatrixEntry) :
    p.1 ∈ M.changeRows side L K k i j ∧ p.2 ∈ tileInterval (scale L K k) i.col ↔
      M.levelAddress side hL K k p = i ∧ M.levelAddress side hL K (k-1) p = j := by
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  have h := (M.patchColumns side (truncationScale_pos hL K (k-1)) hd i j hj).2.2
  rw [changeRows,← mem_product,← h,mem_inter,
    M.mem_productTile_iff_address side (truncationScale_pos hL K k),
    M.mem_productTile_iff_address side (truncationScale_pos hL K (k-1))]
  rfl

theorem patchIndex_at (k : ℕ) (p : M.MatrixEntry) :
    M.levelAddress side hL K (k-1) p ∈
      M.patchIndices side hL K k (M.levelAddress side hL K k p) :=
  (M.mem_meetingTiles side _ _ _).mpr ⟨p,
    (M.mem_productTile_iff_address side (truncationScale_pos hL K k) _ _ _).mpr rfl,
    (M.mem_productTile_iff_address side (truncationScale_pos hL K (k-1)) _ _ _).mpr rfl⟩

variable {E : Type*} [AddCommGroup E] (W : Finset M.MatrixEntry)

theorem sum_patch_at (k : ℕ) (p : M.MatrixEntry) (D : M.ProductTileIndex → M.ProductTileIndex → E)
    (hz : M.levelAddress side hL K k p ∉ M.activeTiles side hL K W k →
      D (M.levelAddress side hL K k p) (M.levelAddress side hL K (k-1) p) = 0) :
    (∑ i ∈ M.activeTiles side hL K W k, ∑ j ∈ M.patchIndices side hL K k i,
      if p.1 ∈ M.changeRows side L K k i j ∧ p.2 ∈ tileInterval (scale L K k) i.col
      then D i j else 0) =
      D (M.levelAddress side hL K k p) (M.levelAddress side hL K (k-1) p) := by
  have hs (i : M.ProductTileIndex) (hi : i ≠ M.levelAddress side hL K k p) :
      (∑ j ∈ M.patchIndices side hL K k i,
      if p.1 ∈ M.changeRows side L K k i j ∧ p.2 ∈ tileInterval (scale L K k) i.col
      then D i j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact if_neg (fun h => hi ((M.patch_membership side hL K hj p).mp h).1.symm)
  by_cases ha : M.levelAddress side hL K k p ∈ M.activeTiles side hL K W k
  · have hj := M.patchIndex_at side hL K k p
    rw [sum_eq_single_of_mem _ ha (fun i _ hi => hs i hi),sum_eq_single_of_mem _ hj]
    · exact if_pos ((M.patch_membership side hL K hj p).mpr ⟨rfl,rfl⟩)
    · intro j hj' hjn
      exact if_neg (fun h => hjn ((M.patch_membership side hL K hj' p).mp h).2.symm)
  · rw [hz ha]
    exact sum_eq_zero fun i hi => hs i (fun he => ha (he ▸ hi))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable {E : Type*} [AddCommGroup E] (W : Finset M.MatrixEntry)

/-- The values after n updates. At n = 0 the tile maps are identically zero. -/
def readList (f : ℕ → M.ProductTileIndex → M.MatrixEntry → E) (n : ℕ) (p : M.MatrixEntry) :=
  f n (M.levelAddress side hL K (n-1) p) p

theorem listPatchExpansion_aux (f : ℕ → M.ProductTileIndex → M.MatrixEntry → E)
    (h₀ : ∀ i p, f 0 i p = 0)
    (hf : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ p, f (k+1) i p = 0)
    (n : ℕ) (p : M.MatrixEntry) :
    M.readList side hL K f n p =
      ∑ k ∈ range n, ∑ i ∈ M.activeTiles side hL K W k, ∑ j ∈ M.patchIndices side hL K k i,
        if p.1 ∈ M.changeRows side L K k i j ∧ p.2 ∈ tileInterval (scale L K k) i.col
        then f (k+1) i p - f k j p else 0 := by
  have hzero : M.readList side hL K f 0 p = 0 := h₀ _ _
  have hz (k : ℕ) (hp : p ∉ M.activePoints side hL K W k) :
      M.readList side hL K f k p = 0 := by
    cases k with
    | zero => exact hzero
    | succ k =>
      have hmem : p ∈ M.productTile side (scale L K k) (M.levelAddress side hL K k p) :=
        (M.mem_productTile_iff_address side (truncationScale_pos hL K k) _ _ _).mpr rfl
      exact hf k _ (fun hi => hp ((M.activePoints_iff side hL K W hmem).mpr hi)) _
  conv_lhs => rw [← sub_zero (M.readList side hL K f n p),← hzero]
  rw [← sum_range_sub (fun k => M.readList side hL K f k p)]
  refine sum_congr rfl fun k _ => Eq.symm ?_
  apply M.sum_patch_at side hL K W k p (fun i j => f (k+1) i p - f k j p)
  intro h
  have hmem : p ∈ M.productTile side (scale L K k) (M.levelAddress side hL K k p) :=
    (M.mem_productTile_iff_address side (truncationScale_pos hL K k) _ _ _).mpr rfl
  have hp : p ∉ M.activePoints side hL K W (k+1) :=
    fun ht => h ((M.activePoints_iff side hL K W hmem).mp ht)
  change M.readList side hL K f (k+1) p - M.readList side hL K f k p = 0
  rw [hz _ hp,hz k (fun ht => hp (M.activePoints_mono side hL K W (Nat.le_succ _) ht)),sub_self]

variable (U : ℕ → M.ProductTileIndex → M.IncidenceRow → E)
variable (V : ℕ → M.ProductTileIndex → ℤ → E)

def leftChange (L K k : ℕ) (i j : M.ProductTileIndex) (x : M.IncidenceRow) : E :=
  if x ∈ M.changeRows side L K k i j then U (k+1) i x - U k j x else 0

def rightChange (L K k : ℕ) (i j : M.ProductTileIndex) (z : ℤ) : E :=
  if z ∈ tileInterval (scale L K k) i.col then V (k+1) i z - V k j z else 0

theorem listPatchExpansion
    (hU₀ : ∀ i x, U 0 i x = 0) (hV₀ : ∀ i z, V 0 i z = 0)
    (hU : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ x, U (k+1) i x = 0)
    (hV : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0)
    (n : ℕ) (p : M.MatrixEntry) :
    let a := M.levelAddress side hL K (n-1) p
    U n a p.1 = (∑ k ∈ range n, ∑ i ∈ M.activeTiles side hL K W k,
      ∑ j ∈ M.patchIndices side hL K k i, if p.2 ∈ tileInterval (scale L K k) i.col
      then M.leftChange side U L K k i j p.1 else 0) ∧
    V n a p.2 = (∑ k ∈ range n, ∑ i ∈ M.activeTiles side hL K W k,
      ∑ j ∈ M.patchIndices side hL K k i, if p.1 ∈ M.changeRows side L K k i j
      then M.rightChange V L K k i j p.2 else 0) := by
  intro a
  constructor
  · refine (M.listPatchExpansion_aux side hL K W (fun l i q => U l i q.1)
      (fun i q => hU₀ i q.1) (fun k i hi q => hU k i hi q.1) n p).trans ?_
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hz : p.2 ∈ tileInterval (scale L K k) i.col <;> simp [leftChange,hz]
  · refine (M.listPatchExpansion_aux side hL K W (fun l i q => V l i q.2)
      (fun i q => hV₀ i q.2) (fun k i hi q => hV k i hi q.2) n p).trans ?_
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hr : p.1 ∈ M.changeRows side L K k i j <;> simp [rightChange,hr]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Module
open scoped Classical
namespace NilpotentActions

/-- Restrict rows to S and then extend by zero on the original row space X.
The latter may be infinite. -/
theorem maskedRows_rank {X J : Type*} [DecidableEq X] [Fintype J] (S : Finset X) (f : X → J → ℂ) :
    (Matrix.of (fun x => if x ∈ S then f x else 0) : Matrix X J ℂ).rank ≤
      (Matrix.of (fun x : S => f x.val) : Matrix S J ℂ).rank := by
  let A : Matrix X S ℂ := Matrix.of fun x y => if y.val = x then 1 else 0
  let B : Matrix S J ℂ := Matrix.of fun x => f x.val
  have h : (Matrix.of (fun x => if x ∈ S then f x else 0) : Matrix X J ℂ) = A * B := by
    ext x j
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ S
    · rw [sum_eq_single (⟨x,hx⟩ : S)]
      · simp [A,B,hx]
      · intro y _ hy
        have hn : y.val ≠ x := fun h => hy (Subtype.ext h)
        simp [A,hn]
      · simp
    · rw [sum_eq_zero]
      · simp [hx]
      · intro y _
        have hn : y.val ≠ x := fun h => hx (h ▸ y.property)
        simp [A,hn]
  rw [h]
  exact Matrix.rank_mul_le_right A B

variable {F G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem gramCutSpace_zero_dim (c : ℝ) : finrank ℂ (gramCutSpace (0 : G →L[ℂ] F) c) = 0 := by
  rw [gramCutSpace_rank]
  refine Nat.eq_zero_of_le_zero ((card_le_univ _).trans ?_)
  rw [card_positiveSingularIndex]
  simp

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)

/-- On inactive tiles we assign zero to each list independently, even when
the supplied active-tile rule is defined on a larger domain. -/
def storeActive {X : Type*} [Zero X] (f : ℕ → M.ProductTileIndex → X) :
    ℕ → M.ProductTileIndex → X
  | 0, _ => 0
  | k+1, i => if i ∈ M.activeTiles side hL K W k then f k i else 0

theorem storeActive_inactive {X : Type*} [Zero X] (f : ℕ → M.ProductTileIndex → X)
    {k : ℕ} {i : M.ProductTileIndex} (hi : i ∉ M.activeTiles side hL K W k) :
    M.storeActive side hL K W f (k+1) i = 0 ∧
      ∀ j ∈ M.patchIndices side hL K k i, M.storeActive side hL K W f k j = 0 := by
  refine ⟨by simp [storeActive,hi],?_⟩
  intro j hj
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨p,hp,hj'⟩ := (M.mem_meetingTiles side _ _ _).mp hj
    have hn : j ∉ M.activeTiles side hL K W k := by
      intro h
      exact hi ((M.mem_meetingTiles side _ _ _).mpr
        ⟨p,(M.activePoints_iff side hL K W (k := k) hj').mpr h,hp⟩)
    simp [storeActive,hn]

theorem inactive_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {H : M.EntryKernel} (hH : M.entrySupported W H)
    (σ : ℝ) (U : ℕ → M.ProductTileIndex → (G →L[ℂ] F))
    (V : ℕ → M.ProductTileIndex → (G →L[ℂ] E))
    {k : ℕ} {i : M.ProductTileIndex} (hi : i ∉ M.activeTiles side hL K W k)
    {j : M.ProductTileIndex} (hj : j ∈ M.patchIndices side hL K k i) (R : Submodule ℂ F) :
    let u := M.storeActive side hL K W U k j
    let v := M.storeActive side hL K W V k j
    M.updateRank side L K (M.tileBand side hL K H σ) k i +
      (∑ l ∈ M.patchIndices side hL K k i, factorRank (M.storeActive side hL K W V k l-v)) +
      (finrank ℂ (gramCutSpace ((1-R.starProjection).comp u) (120*σ)) +
        finrank ℂ (gramCutSpace v (120*σ))) = 0 := by
  intro u v
  have hu : u = 0 := (M.storeActive_inactive side hL K W U hi).2 _ hj
  have hv := (M.storeActive_inactive side hL K W V hi).2
  have hv' : v = 0 := hv _ hj
  rw [M.inactive_updateRank side hL K W hH σ hi,hu,hv',sum_eq_zero]
  · have hz : (1-R.starProjection).comp (0 : G →L[ℂ] F) = 0 := by
      ext x
      simp
    rw [hz,gramCutSpace_zero_dim,gramCutSpace_zero_dim]
    norm_num
  · intro l hl
    rw [hv l hl]
    simp [factorRank]

set_option maxHeartbeats 900000 in
theorem patchExtensionRanks {J : Type*} [Fintype J] (L K k : ℕ) (i j : M.ProductTileIndex)
    (U : ℕ → M.ProductTileIndex → M.IncidenceRow → J → ℂ)
    (V : ℕ → M.ProductTileIndex → ℤ → J → ℂ) {b : ℕ}
    (hU : (Matrix.of (fun x : M.changeRows side L K k i j =>
      U (k+1) i x.val - U k j x.val) : Matrix _ J ℂ).rank ≤ 3*b)
    (hV : (Matrix.of (fun z : tileInterval (scale L K k) i.col =>
      V (k+1) i z.val - V k j z.val) : Matrix _ J ℂ).rank ≤ 3*b) :
    (Matrix.of (M.leftChange side U L K k i j) : Matrix M.IncidenceRow J ℂ).rank ≤ 3*b ∧
    (Matrix.of (M.rightChange V L K k i j) : Matrix ℤ J ℂ).rank ≤ 3*b :=
  ⟨(maskedRows_rank (M.changeRows side L K k i j) (fun x => U (k+1) i x - U k j x)).trans hU,
    (maskedRows_rank (tileInterval (scale L K k) i.col) (fun z => V (k+1) i z - V k j z)).trans hV⟩

end GradedModel
end NilpotentActions
end
