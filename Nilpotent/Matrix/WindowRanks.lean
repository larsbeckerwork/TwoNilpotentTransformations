module

public import Nilpotent.Matrix.RowSamples

/-!
# Window ranks
-/

@[expose] public section

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable [M.AxisLaws] (side : ProductTileSide) (γ : ℤ × ℤ)

def sampleEntries (t : ℕ) (i : M.OriginChartIndex) : Finset M.MatrixEntry :=
  (M.sampleGrid t γ i).map (M.productTilePoint side).symm.toEmbedding

theorem sampleEntries_card (t : ℕ) (i : M.OriginChartIndex) :
    (M.sampleEntries side γ t i).card = t^M.homogeneousDimension := by
  rw [sampleEntries,card_map,sampleGrid,M.sampleChart_card]

theorem sampleEntries_disjoint {t : ℕ} (ht : 0 < t) (S : Finset M.OriginChartIndex) :
    (S : Set M.OriginChartIndex).PairwiseDisjoint (M.sampleEntries side γ t) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro p hi hj
  rw [sampleEntries,mem_map_equiv,Equiv.symm_symm] at hi hj
  exact disjoint_left.mp (M.sampleGrid_disjoint γ ht hij) hi hj

theorem sampleEntries_radius {t : ℕ} (ht : 0 < t) (i : M.OriginChartIndex)
    {p : M.MatrixEntry} (hp : p ∈ M.sampleEntries side γ t i) :
    M.gaugeDist (M.matrixPoint side p) (M.latticeReal (M.sampleGridAnchor t γ i)) ≤
      M.productTileRadius*t := by
  rw [sampleEntries,mem_map_equiv,Equiv.symm_symm] at hp
  exact M.sampleChart_radius ht hp

theorem sampleEntries_diameter {t : ℕ} (ht : 0 < t) (i : M.OriginChartIndex)
    (p : M.MatrixEntry) (hp : p ∈ M.sampleEntries side γ t i)
    (q : M.MatrixEntry) (hq : q ∈ M.sampleEntries side γ t i) :
    M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ M.productTileDiameter*t := by
  let g := M.latticeReal (M.sampleGridAnchor t γ i)
  refine (M.gaugeDist_triangle _ g _).trans ?_
  rw [M.gaugeDist_symm g,productTileDiameter,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (M.sampleEntries_radius side γ ht i hp)
    (M.sampleEntries_radius side γ ht i hq)) (zero_le_one.trans M.one_le_gaugeConstant)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X I : Type*}

def hitWeight (U : Finset I) (m : I → ℕ) (H : X → I → Prop) (x : X) :=
  ∑ i ∈ U, if H x i then m i else 0

theorem hitWeight_bound (S : Finset X) (U : Finset I) (m : I → ℕ) (H : X → I → Prop)
    {v T : ℝ} (h : ∀ i ∈ U, ((S.filter fun x => H x i).card:ℝ)*v ≤ T) :
    (∑ x ∈ S, v*(hitWeight U m H x:ℝ)) ≤ T*∑ i ∈ U, (m i:ℝ) := by
  simp only [hitWeight,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  simp only [mul_ite,mul_zero,← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i hi) (Nat.cast_nonneg _)

theorem hitWeight_union (S : Finset X) (U : Finset I) (m : I → ℕ) (J : I → Finset I)
    (H : X → I → I → Prop) {v P T : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hJ : ∀ i ∈ U, ((J i).card:ℝ) ≤ P)
    (h : ∀ i ∈ U, ∀ j ∈ J i, ((S.filter fun x => H x i j).card:ℝ)*v ≤ T) :
    (∑ x ∈ S, v*(hitWeight U m (fun y i => ∃ j ∈ J i, H y i j) x:ℝ)) ≤
      P*T*∑ i ∈ U, (m i:ℝ) := by
  let G (x : X) (i : I) := ∃ j ∈ J i, H x i j
  refine hitWeight_bound S U m G ?_
  intro i hi
  let F := fun j => S.filter fun x => H x i j
  refine le_trans (b := (((J i).biUnion F).card:ℝ)*v)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) hv) ?_
  · intro x hx
    obtain ⟨hx,j,hj,hxj⟩ := (@Finset.mem_filter X (fun a => G a i)
      (fun a => Classical.propDecidable (G a i)) S x).mp hx
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,hxj⟩⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hv).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum (h i hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hJ i hi) hT

end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable [M.AxisLaws] (side : ProductTileSide) (γ : ℤ × ℤ)

def windowTileHit (A : ℝ) (t : ℕ) (b : M.OriginChartIndex) (i : M.ProductTileIndex) : Prop :=
  ∃ p ∈ M.productTile side t i, M.gaugeDist (M.matrixPoint side p)
    (M.latticeReal (M.sampleGridAnchor t γ b)) ≤ A*t

def currentOverlap (A : ℝ) := M.sampleOverlap (M.gaugeConstant*(A+M.productTileRadius))

theorem currentOverlap_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ M.currentOverlap A := by
  unfold currentOverlap sampleOverlap
  apply M.matrixBallConstant_nonneg
  positivity [M.one_le_gaugeConstant,M.productTileRadius_nonneg]

theorem windowTileHit_count {A : ℝ} (hA : 0 ≤ A) {t : ℕ} (ht : 0 < t)
    (S : Finset M.OriginChartIndex) (i : M.ProductTileIndex) :
    ((S.filter fun b => M.windowTileHit side γ A t b i).card:ℝ) ≤ M.currentOverlap A := by
  have hc := zero_le_one.trans M.one_le_gaugeConstant
  apply M.sampleGrid_overlap ht γ (mul_nonneg hc (add_nonneg hA M.productTileRadius_nonneg))
    (M.latticeReal (M.productTileAnchor side t i))
  intro b hb
  obtain ⟨p,hp,hq⟩ := (mem_filter.mp hb).2
  refine (M.gaugeDist_triangle _ (M.matrixPoint side p) _).trans ?_
  rw [M.gaugeDist_symm _ (M.matrixPoint side p),mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hq (M.productTile_point_bound side ht i hp)) hc

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable (m : ℕ → M.ProductTileIndex → ℕ)

def windowCurrent (A : ℝ) (k : ℕ) :=
  hitWeight (M.activeTiles side hL K W k) (m k) (M.windowTileHit side γ A (scale L K k))

theorem windowCurrent_sum {A : ℝ} (hA : 0 ≤ A) (S : ℕ → Finset M.OriginChartIndex) :
    (∑ k ∈ range (K+1), ∑ b ∈ S k,
      (scale L K k:ℝ)^M.homogeneousDimension*(M.windowCurrent side γ hL K W m A k b:ℝ)) ≤
      M.currentOverlap A*M.totalCharges side hL K W m := by
  rw [totalCharges,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [patchLevelCost,← mul_assoc]
  apply hitWeight_bound
  intro i _
  exact mul_le_mul_of_nonneg_right
    (M.windowTileHit_count side γ hA (truncationScale_pos hL K k) (S k) i) (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable [M.AxisLaws] (side : ProductTileSide) (γ : ℤ × ℤ)

/-- The current t-window meets the real boundary of the s-patch. The
closed ball also counts contacts exactly at the prescribed radius. -/
def windowPatchHit (A : ℝ) (t s u : ℕ) (b : M.OriginChartIndex)
    (i j : M.ProductTileIndex) : Prop :=
  M.nearPatch side s (M.productTileAnchor side s i) ((s:ℝ)/u)
    (M.patchShift side s u i j) (A*t) (M.sampleGridAnchor t γ b)

theorem windowPatchHit_volume (A : ℝ) :
    ∃ C > (0:ℝ), ∀ (γ : ℤ × ℤ) {t s u : ℕ}, 0 < t → t ≤ s → 0 < u →
      ∀ (i j : M.ProductTileIndex) (S : Finset M.OriginChartIndex),
      ((S.filter fun b => M.windowPatchHit side γ A t s u b i j).card:ℝ) *
        (t:ℝ)^M.homogeneousDimension ≤
          C*((t:ℝ)/s)^(1/(M.faceDegree side:ℝ))*(s:ℝ)^M.homogeneousDimension := by
  let D := M.gaugeConstant*(M.productTileRadius+A)
  obtain ⟨C,hC,h⟩ := M.patchBoundary side M.productTileDiameter D
  refine ⟨C,hC,?_⟩
  intro γ t s u ht hts hu i j S
  let U := S.filter fun b => M.windowPatchHit side γ A t s u b i j
  have hs := ht.trans_le hts
  have hw (b) (hb : b ∈ U) : ∃ p ∈ M.sampleEntries side γ t b,
      M.nearPatch side s (M.productTileAnchor side s i) ((s:ℝ)/u)
        (M.patchShift side s u i j) (D*t) (M.productTilePoint side p) := by
    obtain ⟨y,hy,hd⟩ := (mem_filter.mp hb).2
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (M.sampleEntries side γ t b).card by
      rw [M.sampleEntries_card]; positivity)
    refine ⟨p,hp,y,hy,?_⟩
    refine (M.gaugeDist_triangle _ (M.latticeReal (M.sampleGridAnchor t γ b)) _).trans ?_
    rw [show D*(t:ℝ) = M.gaugeConstant*(M.productTileRadius*t + A*t) by unfold D; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (M.sampleEntries_radius side γ ht b hp) hd)
      (zero_le_one.trans M.one_le_gaugeConstant)
  have he := h (t := (t:ℝ)) (s := s) (by exact_mod_cast ht) (by exact_mod_cast hts)
    (M.productTileAnchor side s i) (r := (s:ℝ)/u) (by positivity)
    (M.patchShift side s u i j) U (M.sampleEntries side γ t) (M.sampleEntries_disjoint side γ ht U)
    (fun b _ => M.sampleEntries_diameter side γ ht b) hw
  simpa only [M.sampleEntries_card,Nat.cast_pow,sum_const,nsmul_eq_mul,U] using he

theorem olderPatchHit_volume (A : ℝ) :
    ∃ C > (0:ℝ), ∀ (γ : ℤ × ℤ) {L : ℕ}, 2 ≤ L → ∀ K n, n ≤ K → ∀ k ∈ range n,
      ∀ (i j : M.ProductTileIndex) (S : Finset M.OriginChartIndex),
      ((S.filter fun b => M.windowPatchHit side γ A (scale L K n) (scale L K k)
        (scale L K (k-1)) b i j).card:ℝ) *
        (scale L K n:ℝ)^M.homogeneousDimension ≤
      C*(((L:ℝ)^(1/(M.faceDegree side:ℝ)))⁻¹)^(n-k)*
        (scale L K k:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.windowPatchHit_volume side A
  refine ⟨C,hC,?_⟩
  intro γ L hL K n hn k hk i j S
  have hkn := (mem_range.mp hk).le
  have hd : scale L K n ∣ scale L K k :=
    pow_dvd_pow L (show K+1-n ≤ K+1-k by omega)
  rw [← chargeScale hL hkn hn]
  exact h γ (truncationScale_pos hL K n) (Nat.le_of_dvd (truncationScale_pos hL K k) hd)
    (truncationScale_pos hL K (k-1)) i j S

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable [M.AxisLaws] (side : ProductTileSide) (γ : ℤ × ℤ)

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable (m : ℕ → M.ProductTileIndex → ℕ)

/-- An older tile is charged once, irrespective of the number of its
patches whose boundaries meet the current ball. -/
def windowOlderAt (A : ℝ) (n k : ℕ) :=
  hitWeight (M.activeTiles side hL K W k) (m k) fun b i =>
    ∃ j ∈ M.patchIndices side hL K k i,
      M.windowPatchHit side γ A (scale L K n) (scale L K k) (scale L K (k-1)) b i j

def windowOlder (A : ℝ) (n : ℕ) (b : M.OriginChartIndex) :=
  ∑ k ∈ range n, M.windowOlderAt side γ hL K W m A n k b

theorem windowOlder_sum (A : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) (K : ℕ) (W : Finset M.MatrixEntry)
        (m : ℕ → M.ProductTileIndex → ℕ) (S : ℕ → Finset M.OriginChartIndex),
      (∑ n ∈ range (K+1), ∑ b ∈ S n,
        (scale L K n:ℝ)^M.homogeneousDimension*(M.windowOlder side γ hL K W m A n b:ℝ)) ≤
        C * M.totalCharges side hL K W m := by
  obtain ⟨C,hC,h⟩ := M.olderPatchHit_volume side A
  let a := 1/(M.faceDegree side:ℝ)
  let B := (L:ℝ)^a
  have ha : 0 < a := one_div_pos.mpr (Nat.cast_pos.mpr (M.faceDegree_pos side))
  have hB : 1 < B := Real.one_lt_rpow (by exact_mod_cast (show 1 < L from hL)) ha
  have hb := sub_pos.mpr hB
  have hP := M.patchCountBound_nonneg
  refine ⟨M.patchCountBound*C/(B-1),by positivity,?_⟩
  intro γ K W m S
  let v (k) := (scale L K k:ℝ)^M.homogeneousDimension
  have hv (k) : 0 ≤ v k := by unfold v; positivity
  refine olderCharges_bound hB (by positivity) _ _
    (M.patchLevelCost_nonneg side hL K W m) (K+1) ?_
  intro n hn
  simp only [windowOlder,Nat.cast_sum,mul_sum,olderCharges]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  have hx := h γ hL K n (Nat.le_of_lt_succ hn) k hk

  have hB₀ := zero_lt_one.trans hB
  have hT : 0 ≤ C*(B⁻¹)^(n-k)*v k := by positivity [hv k]
  refine (hitWeight_union (S n) (M.activeTiles side hL K W k) (m k)
    (M.patchIndices side hL K k)
    (M.windowPatchHit side γ A (scale L K n) (scale L K k) (scale L K (k-1)))
    (hv n) hT (fun i _ => M.patchCountBound_le side hL K k i)
    (fun i _ j _ => hx i j (S n))).trans_eq ?_
  unfold patchLevelCost v
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable [M.AxisLaws] (side : ProductTileSide) (γ : ℤ × ℤ)

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable (m : ℕ → M.ProductTileIndex → ℕ)

def windowFactorRank (A : ℝ) (k : ℕ) (b : M.OriginChartIndex) :=
  M.windowCurrent side γ hL K W m A k b + M.windowOlder side γ hL K W m A k b

def windowChangeRank (A : ℝ) (k : ℕ) (b : M.OriginChartIndex) :=
  if k = 0 then 0 else M.windowCurrent side γ hL K W m A k b

def rankWindowSum (S : ℕ → Finset M.OriginChartIndex) (L K : ℕ)
    (r : ℕ → M.OriginChartIndex → ℕ) : ℝ :=
  ∑ k ∈ range (K+1), ∑ b ∈ S k, (scale L K k:ℝ)^M.homogeneousDimension*(r k b:ℝ)

theorem rankWindowSum_add (S : ℕ → Finset M.OriginChartIndex)
    (L K : ℕ) (f g : ℕ → M.OriginChartIndex → ℕ) :
    M.rankWindowSum S L K (fun k b => f k b + g k b) =
      M.rankWindowSum S L K f + M.rankWindowSum S L K g := by
  simp only [rankWindowSum,Nat.cast_add,mul_add,sum_add_distrib]

theorem windowChangeRank_sum {A : ℝ} (hA : 0 ≤ A) (S : ℕ → Finset M.OriginChartIndex) :
    M.rankWindowSum S L K (M.windowChangeRank side γ hL K W m A) ≤
      M.currentOverlap A * M.totalCharges side hL K W m := by
  refine le_trans ?_ (M.windowCurrent_sum side γ hL K W m hA S)
  refine sum_le_sum fun k _ => sum_le_sum fun b _ => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold windowChangeRank
  split
  · simp
  · exact le_rfl

theorem windowFactorRank_sum {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) (K : ℕ) (W : Finset M.MatrixEntry)
        (m : ℕ → M.ProductTileIndex → ℕ) (S : ℕ → Finset M.OriginChartIndex),
      M.rankWindowSum S L K (M.windowFactorRank side γ hL K W m A) ≤
        C * M.totalCharges side hL K W m := by
  obtain ⟨C,hC,h⟩ := M.windowOlder_sum side hL A
  refine ⟨M.currentOverlap A+C,add_nonneg (M.currentOverlap_nonneg hA) hC,?_⟩
  intro γ K W m S
  unfold windowFactorRank
  rw [M.rankWindowSum_add,add_mul]
  exact add_le_add (M.windowCurrent_sum side γ hL K W m hA S) (h γ K W m S)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable [M.AxisLaws] (side : ProductTileSide) (γ : ℤ × ℤ)

variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}

def factorWindowCost (A : ℝ) (B : M.BandFactorization side hL K N F σ) :=
  M.windowFactorRank side γ hL K (M.matrixBox N)
    (M.factorCharges side hL K B.data (M.tileBand side hL K F σ)) A

def companionWindowCost (A : ℝ) (N K : ℕ) (G : M.EntryKernel) (τ : ℝ) :=
  M.windowChangeRank side γ hL K (M.matrixBox N)
    (M.updateRank side L K (M.truncateLevels side hL K G τ)) A

theorem companionWindowCost_zero (A : ℝ) (N K : ℕ) (G : M.EntryKernel) (τ : ℝ)
    (b : M.OriginChartIndex) : M.companionWindowCost side γ hL A N K G τ 0 b = 0 := by
  simp [companionWindowCost,windowChangeRank]

theorem companionWindowCost_sum {A : ℝ} (hA : 0 ≤ A) (hN : scale L K 0 ≤ N)
    (G : M.EntryKernel) (hG : M.entrySupported (M.matrixBox N) G) (hg : ∀ p, ‖G p‖ ≤ 1)
    {τ : ℝ} (hσ : 0 < σ) (hτ : σ ≤ τ) (S : ℕ → Finset M.OriginChartIndex) :
    M.rankWindowSum S L K (M.companionWindowCost side γ hL A N K G τ) ≤
      M.currentOverlap A*(M.bandVolume N / σ^2) := by
  obtain ⟨hs,ht⟩ := M.updateWeight_total side hL hN G hG hg (hσ.trans_le hτ)
  let P := M.truncateLevels side hL K G τ
  have hb := (M.totalCharges_le side hL K (M.matrixBox N) P hs).trans ht
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  refine (M.windowChangeRank_sum side γ hL K (M.matrixBox N) (M.updateRank side L K P)
    hA S).trans ?_
  exact mul_le_mul_of_nonneg_left (hb.trans
    (div_le_div_of_nonneg_left hv (by positivity) (pow_le_pow_left₀ hσ.le hτ 2)))
    (M.currentOverlap_nonneg hA)

/-- Weighted rank estimate on arbitrary finite subfamilies of the
translated grid. The constant is fixed before the origins, truncation
thresholds, kernels, and number of levels. -/
theorem windowRanks {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) (other : ProductTileSide) {K N : ℕ}, scale L K 0 ≤ N →
      ∀ {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization side hL K N F σ)
        (G : M.EntryKernel), M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
        ∀ {τ : ℝ}, 0 < σ → σ ≤ τ → ∀ S : ℕ → Finset M.OriginChartIndex,
          M.rankWindowSum S L K (fun k b => M.factorWindowCost side γ hL A B k b +
            M.companionWindowCost other γ hL A N K G τ k b) ≤ C*M.bandVolume N/σ^2 := by
  obtain ⟨C,hC,h⟩ := M.windowFactorRank_sum side hL hA
  have hr := M.currentOverlap_nonneg hA
  refine ⟨C*(5/2)+M.currentOverlap A,by positivity,?_⟩
  intro γ other K N hN F σ B G hG hg τ hσ hτ S
  rw [M.rankWindowSum_add]
  have hb := (h γ K (M.matrixBox N)
    (M.factorCharges side hL K B.data (M.tileBand side hL K F σ)) S).trans
    (mul_le_mul_of_nonneg_left B.rankBudget hC)
  refine (add_le_add hb (M.companionWindowCost_sum other γ hL hA hN G hG hg hσ hτ S)).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def sampleEnd (t : ℕ) (c : ℤ) (last : Bool) :=
  if last then c+t-1 else c

def sampleColumnLabels (t : ℕ) (c : ℤ) : Finset ℤ :=
  {c/(t:ℤ), (c+t-1)/(t:ℤ)}

def sampleColumns (t : ℕ) (c j : ℤ) :=
  Ico c (c+t) ∩ tileInterval t j

theorem sampleEnd_mem {t : ℕ} (ht : 0 < t) (c : ℤ) (e : Bool) :
    sampleEnd t c e ∈ Ico c (c+t) := by
  rw [sampleEnd,mem_Ico]
  split <;> omega

theorem sampleColumnLabels_card (t : ℕ) (c : ℤ) :
    (sampleColumnLabels t c).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem sampleColumnLabel_mem {t : ℕ} (ht : 0 < t) {c z : ℤ} (hz : z ∈ Ico c (c+t)) :
    z/(t:ℤ) ∈ sampleColumnLabels t c := by
  have ht' : (0:ℤ) < t := by exact_mod_cast ht
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
  have hm {a b : ℤ} (h : a ≤ b) : a/(t:ℤ) ≤ b/(t:ℤ) :=
    (Int.le_ediv_iff_mul_le ht').mpr (((Int.le_ediv_iff_mul_le ht').mp le_rfl).trans h)
  have hlo := hm h₁
  have hhi := hm (show z ≤ c+t-1 by omega)
  have he : (c+t-1)/(t:ℤ) < c/(t:ℤ)+2 := by
    rw [Int.ediv_lt_iff_lt_mul ht',add_mul]
    have h := Int.emod_add_mul_ediv c (t:ℤ)
    have hm := Int.emod_lt_of_pos c ht'
    rw [mul_comm (t:ℤ)] at h
    omega
  rw [sampleColumnLabels,mem_insert,mem_singleton]
  omega

theorem sampleColumns_end {t : ℕ} (ht : 0 < t) {c j : ℤ} (hj : j ∈ sampleColumnLabels t c) :
    ∃ e : Bool, sampleEnd t c e ∈ sampleColumns t c j := by
  rw [sampleColumnLabels,mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ⟨false,mem_inter.mpr ⟨sampleEnd_mem ht _ _,(mem_tileInterval_iff ht _ _).mpr rfl⟩⟩
  · exact ⟨true,mem_inter.mpr ⟨sampleEnd_mem ht _ _,(mem_tileInterval_iff ht _ _).mpr rfl⟩⟩

theorem sampleColumns_partition {t : ℕ} (ht : 0 < t) (c : ℤ) :
    (sampleColumnLabels t c).biUnion (sampleColumns t c) = Ico c (c+t) ∧
      (sampleColumnLabels t c : Set ℤ).PairwiseDisjoint (sampleColumns t c) := by
  constructor
  · ext z
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,hz⟩ => (mem_inter.mp hz).1,fun hz =>
      ⟨_,sampleColumnLabel_mem ht hz,mem_inter.mpr ⟨hz,(mem_tileInterval_iff ht _ _).mpr rfl⟩⟩⟩
  · intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => hij ?_
    exact ((mem_tileInterval_iff ht _ _).mp (mem_inter.mp hi).2).symm.trans
      ((mem_tileInterval_iff ht _ _).mp (mem_inter.mp hj).2)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem address_mem (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (r : M.IncidenceRow) (z : ℤ) :
    (r,z) ∈ M.productTile side s (M.productTileAddress side hs r z) :=
  (M.mem_productTile_iff_address side hs _ _ _).mpr rfl

theorem address_on_columns (side : ProductTileSide) {t s : ℕ} (hs : 0 < s) (hd : t ∣ s)
    {c j z w : ℤ} (hz : z ∈ sampleColumns t c j) (hw : w ∈ sampleColumns t c j)
    (r : M.IncidenceRow) :
    M.productTileAddress side hs r z = M.productTileAddress side hs r w := by
  obtain ⟨hr,hw'⟩ := mem_product.mp (M.address_mem side hs r w)
  apply (M.mem_productTile_iff_address side hs _ _ _).mp
  exact mem_product.mpr ⟨hr,tileInterval_nested hd (mem_inter.mp hw).2 hw' (mem_inter.mp hz).2⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

abbrev SampleLabel := Bool × Bool

theorem image_sampleLabels {X I : Type*} (S : Finset X) (T : Finset I)
    (f : X → SampleLabel → I) (h : ∀ x ∈ S, ∀ j, f x j ∈ T) :
    (S.image f).card ≤ T.card^4 := by
  have hs : S.image f ⊆ Fintype.piFinset (fun _ : SampleLabel => T) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr (h x hx)
  refine (card_le_card hs).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp [SampleLabel]

def sampleLevel (k : ℕ) (old : Bool) := if old then k-1 else k
def sampleState (k : ℕ) (old : Bool) := if old then k else k+1

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)

def sampleLeftLabels (c c₀ : ℤ) (r : M.IncidenceRow) (p : SampleLabel) :=
  M.levelAddress .P hL K (sampleLevel k p.1)
    (r, if p.1 then c₀ else sampleEnd (scale L K k) c p.2)

def referenceRow (x : ℤ) (r : M.IncidenceRow) : M.IncidenceRow :=
  (x,(M.verticalShift (x,r.1)).symm r.2)

def sampleRightLabels (a a₀ c : ℤ) (r : M.IncidenceRow) (p : SampleLabel) :=
  M.levelAddress .P hL K (sampleLevel k p.1)
    (M.referenceRow (if p.1 then a₀ else a) r,sampleEnd (scale L K k) c p.2)

theorem sampleLevel_dvd (old : Bool) : scale L K k ∣ scale L K (sampleLevel k old) := by
  apply pow_dvd_pow
  unfold sampleLevel
  split <;> omega

theorem sampleLeft_on_columns (c c₀ : ℤ) (r : M.IncidenceRow)
    {j z : ℤ} {e : Bool} (hz : z ∈ sampleColumns (scale L K k) c j)
    (he : sampleEnd (scale L K k) c e ∈ sampleColumns (scale L K k) c j) :
    M.levelAddress .P hL K k (r,z) = M.sampleLeftLabels hL K k c c₀ r (false,e) :=
  M.address_on_columns .P (truncationScale_pos hL K k) (dvd_refl _) hz he r

theorem sampleRight_on_columns (a a₀ c : ℤ) (r : M.IncidenceRow) (old : Bool)
    {j z : ℤ} {e : Bool} (hz : z ∈ sampleColumns (scale L K k) c j)
    (he : sampleEnd (scale L K k) c e ∈ sampleColumns (scale L K k) c j) :
    M.levelAddress .P hL K (sampleLevel k old) (M.referenceRow (if old then a₀ else a) r,z) =
      M.sampleRightLabels hL K k a a₀ c r (old,e) :=
  M.address_on_columns .P (truncationScale_pos hL K (sampleLevel k old))
    (sampleLevel_dvd (L := L) K k old) hz he _

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X J I : Type*} [Fintype J] [DecidableEq J]

def sampleMatrix (S : Finset X) (f : X → J → ℂ) : Matrix S J ℂ :=
  Matrix.of fun x : S => f x.val

theorem sampleMatrix_norm (S : Finset X) (f : X → J → ℂ) (v : EuclideanSpace ℂ J) :
    ‖(sampleMatrix S f).toEuclideanLin v‖^2 =
      ∑ x ∈ S, ‖∑ j, f x j * v j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← sum_attach S (fun x => ‖∑ j, f x j * v j‖^2),univ_eq_attach]
  exact sum_congr rfl fun _ _ => rfl

/-- Combine restricted list bounds using counting measure on S.
The scale normalization can then be applied without using the size of
any of the pieces. -/
theorem sampleMatrix_cap (S : Finset X) (T : Finset I) (P : I → Finset X)
    (F : I → X → J → ℂ) (a : X → I) (f : X → J → ℂ)
    (ha : ∀ x ∈ S, a x ∈ T) (hp : ∀ x ∈ S, x ∈ P (a x))
    (hf : ∀ x ∈ S, f x = F (a x) x) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ i ∈ T, tileCountingNorm (sampleMatrix (P i) (F i))^2 ≤ B) :
    tileCountingNorm (sampleMatrix S f)^2 ≤ (T.card:ℝ)*B := by
  have ht : 0 ≤ (T.card:ℝ)*B := by positivity
  apply (Real.le_sqrt (norm_nonneg _) ht).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  change ‖(sampleMatrix S f).toEuclideanLin v‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt ht,sampleMatrix_norm]

  calc
    _ = ∑ i ∈ T, ∑ x ∈ S.filter (fun x => a x = i), ‖∑ j, f x j * v j‖^2 :=
      (sum_fiberwise_of_maps_to ha _).symm
    _ ≤ ∑ _i ∈ T, B*‖v‖^2 := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ = ∑ x ∈ S.filter (fun x => a x = i), ‖∑ j, F i x j * v j‖^2 := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨hx,he⟩ := mem_filter.mp hx
          rw [hf x hx,he]
        _ ≤ ∑ x ∈ P i, ‖∑ j, F i x j * v j‖^2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro x hx
          obtain ⟨hx,he⟩ := mem_filter.mp hx
          rw [← he]
          exact hp x hx
        _ ≤ _ := by
          rw [← sampleMatrix_norm]
          let A := (sampleMatrix (P i) (F i)).toEuclideanLin.toContinuousLinearMap
          refine (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hF i hi) (sq_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
variable {C : ℕ} {a b c a₀ c₀ : ℤ} {m : M.Vertical (R := ℤ)}

variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}

def listAtU (n : ℕ) (z : ℤ) (r : M.IncidenceRow) :=
  (D n).U (M.levelAddress .P hL K (n-1) (r,z)) r

def listAtV (n : ℕ) (r : M.IncidenceRow) (z : ℤ) :=
  (D n).V (M.levelAddress .P hL K (n-1) (r,z)) z

theorem listAtU_cap (h : M.FactorRun .P hL K W height P σ D) (hσ : 0 ≤ σ)
    {n : ℕ} (hn : n ≤ K+1) (z : ℤ) (S : Finset M.IncidenceRow)
    (T : Finset M.ProductTileIndex)
    (ht : ∀ r ∈ S, M.levelAddress .P hL K (n-1) (r,z) ∈ T) :
    tileCountingNorm (sampleMatrix S (M.listAtU hL K D n z))^2 ≤
      (T.card:ℝ) * ((scale L K (n-1):ℝ)^M.rowDimension*(126*σ)) := by
  refine sampleMatrix_cap S T (M.productTileRows .P (scale L K (n-1))) (D n).U
    (fun r => M.levelAddress .P hL K (n-1) (r,z)) _ ht ?_ (fun _ _ => rfl)
    (by positivity) (fun i _ => (M.run_countingNorm .P hL K W D h hσ hn i).1)
  exact fun r _ => (mem_product.mp (M.address_mem .P (truncationScale_pos hL K (n-1)) r z)).1

theorem listAtV_cap (h : M.FactorRun .P hL K W height P σ D) (hσ : 0 ≤ σ)
    {n : ℕ} (hn : n ≤ K+1) (r : M.IncidenceRow) (S : Finset ℤ)
    (T : Finset M.ProductTileIndex)
    (ht : ∀ z ∈ S, M.levelAddress .P hL K (n-1) (r,z) ∈ T) :
    tileCountingNorm (sampleMatrix S (M.listAtV hL K D n r))^2 ≤
      (T.card:ℝ) * ((scale L K (n-1):ℝ)*(126*σ)) := by
  refine sampleMatrix_cap S T (fun i => tileInterval (scale L K (n-1)) i.col) (D n).V
    (fun z => M.levelAddress .P hL K (n-1) (r,z)) _ ht ?_ (fun _ _ => rfl)
    (by positivity) (fun i _ => (M.run_countingNorm .P hL K W D h hσ hn i).2)
  exact fun z _ => (mem_product.mp (M.address_mem .P (truncationScale_pos hL K (n-1)) r z)).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
variable {C : ℕ} {a b c a₀ c₀ : ℤ} {m : M.Vertical (R := ℤ)}

variable {J : Type*} (D : ℕ → M.FactorData J)

theorem sampleState_level (old : Bool) : sampleState k old - 1 = sampleLevel k old := by
  cases old <;> rfl

theorem sampleActualV_fixed {r r' : M.IncidenceRow}
    (heq : M.sampleLeftLabels hL K k c c₀ r = M.sampleLeftLabels hL K k c c₀ r')
    {z : ℤ} (hz : z ∈ Ico c (c+scale L K k)) :
    M.listAtV hL K D (k+1) r z = M.listAtV hL K D (k+1) r' z := by
  have ht := truncationScale_pos hL K k
  obtain ⟨e,he⟩ := sampleColumns_end ht (sampleColumnLabel_mem ht hz)
  have hz' := mem_inter.mpr ⟨hz,(mem_tileInterval_iff ht z _).mpr rfl⟩
  have h := (M.sampleLeft_on_columns hL K k c c₀ r hz' he).trans
    ((congrFun heq (false,e)).trans (M.sampleLeft_on_columns hL K k c c₀ r' hz' he).symm)
  unfold listAtV
  rw [Nat.add_sub_cancel,h]

theorem sampleReferenceV_fixed {r r' : M.IncidenceRow}
    (heq : M.sampleRightLabels hL K k a a₀ c r = M.sampleRightLabels hL K k a a₀ c r')
    (old : Bool) {z : ℤ} (hz : z ∈ Ico c (c+scale L K k)) :
    M.listAtV hL K D (sampleState k old) (M.referenceRow (if old then a₀ else a) r) z =
    M.listAtV hL K D (sampleState k old) (M.referenceRow (if old then a₀ else a) r') z := by
  have ht := truncationScale_pos hL K k
  obtain ⟨e,he⟩ := sampleColumns_end ht (sampleColumnLabel_mem ht hz)
  have hz' := mem_inter.mpr ⟨hz,(mem_tileInterval_iff ht z _).mpr rfl⟩
  have h := (M.sampleRight_on_columns hL K k a a₀ c r old hz' he).trans
    ((congrFun heq (old,e)).trans (M.sampleRight_on_columns hL K k a a₀ c r' old hz' he).symm)
  unfold listAtV
  rw [sampleState_level,h]

theorem sampleActualU_fixed (r : M.IncidenceRow) {j z w : ℤ}
    (hz : z ∈ sampleColumns (scale L K k) c j) (hw : w ∈ sampleColumns (scale L K k) c j) :
    M.listAtU hL K D (k+1) z r = M.listAtU hL K D (k+1) w r := by
  have h : M.levelAddress .P hL K k (r,z) = M.levelAddress .P hL K k (r,w) :=
    M.address_on_columns .P (truncationScale_pos hL K k) (dvd_refl _) hz hw r
  unfold listAtU
  rw [Nat.add_sub_cancel,h]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
variable {C : ℕ} {a b c a₀ c₀ : ℤ} {m : M.Vertical (R := ℤ)}

def sampleLabelBound (C : ℕ) := M.windowPackingConstant M.productTileDiameter (M.sampleBallRadius C)

def CoversSample (side : ProductTileSide) {s : ℕ} (hs : 0 < s) (t C : ℕ)
    (a b : ℤ) (m : M.Vertical (R := ℤ)) (T : Finset M.ProductTileIndex) : Prop :=
  ∀ p, M.matrixPoint side p ∈ M.sampleBall t C a b m →
    M.productTileAddress side hs p.1 p.2 ∈ T

theorem sampleLabelCount (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {t : ℕ} (ht : t ≤ s) (C : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) :
    ∃ T : Finset M.ProductTileIndex, (T.card:ℝ) ≤ M.sampleLabelBound C ∧ M.CoversSample side hs t C a b m T := by
  have hR := (M.sampleBaseRadius_nonneg C).trans (M.sampleBaseRadius_lt C).le
  obtain ⟨T,he,hT⟩ := M.tile_meeting side hs hR (M.latticeReal (M.sampleAnchor t a b m))
  refine ⟨T,hT,?_⟩
  intro p hp
  refine (he _).mpr ⟨p,M.address_mem side hs p.1 p.2,?_⟩
  exact le_trans (le_of_lt hp) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hR)

def CoversSamplePair (C : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ))
    (T : Finset M.ProductTileIndex) : Prop :=
  ∀ old : Bool, M.CoversSample .P (truncationScale_pos hL K (sampleLevel k old))
    (scale L K k) C a b m T

theorem samplePair_cover (C : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) :
    ∃ T : Finset M.ProductTileIndex, (T.card:ℝ) ≤ 2*M.sampleLabelBound C ∧
      M.CoversSamplePair hL K k C a b m T := by
  have ht := truncationScale_pos hL K k
  have hs := truncationScale_pos hL K (k-1)
  have hts := Nat.le_of_dvd hs (sampleLevel_dvd (L := L) K k true)
  obtain ⟨S,hS,hs'⟩ := M.sampleLabelCount .P ht le_rfl C a b m
  obtain ⟨T,hT,ht'⟩ := M.sampleLabelCount .P hs hts C a b m
  refine ⟨S ∪ T,?_,?_⟩
  · rw [two_mul]
    exact (Nat.cast_le.mpr (card_union_le S T)).trans (by rw [Nat.cast_add]; exact add_le_add hS hT)
  · intro old p hp
    cases old
    · exact mem_union_left _ (hs' p hp)
    · exact mem_union_right _ (ht' p hp)

theorem sampleEnd_bound {t C : ℕ} (ht : 0 < t) (hC : 1 ≤ C) (c : ℤ) (e : Bool) :
    |sampleEnd t c e-c| ≤ (C:ℤ)*t := by
  have he := mem_Ico.mp (sampleEnd_mem ht c e)
  exact sample_offset_le hC (mem_Ico.mpr (by omega))

theorem sampleLeft_mem (hC : 1 ≤ C) (h : M.SampleWindowBounds (scale L K k) C a b c m)
    (hc : |c₀-c| ≤ (C:ℤ)*scale L K k)
    {T : Finset M.ProductTileIndex} (hT : M.CoversSamplePair hL K k C a b m T)
    (r : M.IncidenceRow) (hr : r ∈ M.sampleRectangle (scale L K k) a b m) (p : SampleLabel) :
    M.sampleLeftLabels hL K k c c₀ r p ∈ T := by
  have hz : |(if p.1 then c₀ else sampleEnd (scale L K k) c p.2)-c| ≤ (C:ℤ)*scale L K k := by
    split
    · exact hc
    · exact sampleEnd_bound (truncationScale_pos hL K k) hC c p.2
  exact hT p.1 _ (h.leftPoint r hr _ hz)

theorem sampleRight_mem (hC : 1 ≤ C) (h : M.SampleWindowBounds (scale L K k) C a b c m)
    (ha : |a₀-a| ≤ (C:ℤ)*scale L K k)
    {T : Finset M.ProductTileIndex} (hT : M.CoversSamplePair hL K k C a b m T)
    (r : M.IncidenceRow) (hr : r ∈ M.sampleWindow (scale L K k) a b m) (p : SampleLabel) :
    M.sampleRightLabels hL K k a a₀ c r p ∈ T := by
  have hx : |(if p.1 then a₀ else a)-a| ≤ (C:ℤ)*scale L K k := by
    split
    · exact ha
    · rw [sub_self,abs_zero]; positivity
  exact hT p.1 _ (h.reference r hr _ _ hx
    (sampleEnd_bound (truncationScale_pos hL K k) hC c p.2))

theorem sampleLabels_bound (hC : 1 ≤ C) (h : M.SampleWindowBounds (scale L K k) C a b c m)
    (ha : |a₀-a| ≤ (C:ℤ)*scale L K k) (hc : |c₀-c| ≤ (C:ℤ)*scale L K k) :
    let R := M.sampleRectangle (scale L K k) a b m
    let W := M.sampleWindow (scale L K k) a b m
    ((R.image (M.sampleLeftLabels hL K k c c₀)).card:ℝ) ≤ (2*M.sampleLabelBound C)^4 ∧
    ((W.image (M.sampleRightLabels hL K k a a₀ c)).card:ℝ) ≤ (2*M.sampleLabelBound C)^4 := by
  intro R W
  obtain ⟨T,hT,ht⟩ := M.samplePair_cover hL K k C a b m
  have hb : ((T.card^4:ℕ):ℝ) ≤ (2*M.sampleLabelBound C)^4 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
  exact ⟨(Nat.cast_le.mpr (image_sampleLabels R T _
    (M.sampleLeft_mem hL K k hC h hc ht))).trans hb,
    (Nat.cast_le.mpr (image_sampleLabels W T _
      (M.sampleRight_mem hL K k hC h ha ht))).trans hb⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
variable {C : ℕ} {a b c a₀ c₀ : ℤ} {m : M.Vertical (R := ℤ)}


def sampleCap (L C b : ℕ) := 252*M.sampleLabelBound C*(L:ℝ)^b

include hL in
theorem sampleScale_cap (hk : k ≤ K) (old : Bool) (q b : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hq : (q:ℝ) ≤ 2*M.sampleLabelBound C) :
    (q:ℝ) * ((scale L K (sampleState k old-1):ℝ)^b*(126*σ)) ≤
      M.sampleCap L C b*σ*(scale L K k:ℝ)^b := by
  have hs : scale L K (sampleState k old-1) ≤ L*scale L K k := by
    cases old
    · exact Nat.le_mul_of_pos_left _ (by omega)
    · exact scale_prev_le hL hk
  have hs' : (scale L K (sampleState k old-1):ℝ) ≤ (L:ℝ)*scale L K k := by exact_mod_cast hs
  refine (mul_le_mul hq (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg _) hs' b) (by positivity)) (by positivity)
    ((Nat.cast_nonneg _).trans hq)).trans_eq ?_
  unfold sampleCap
  rw [mul_pow]
  ring

variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


theorem sampleU_cap (hk : k ≤ K) (old : Bool)
    (hrun : M.FactorRun .P hL K W height P σ D) (hσ : 0 ≤ σ)
    (h : M.SampleWindowBounds (scale L K k) C a b c m) {z : ℤ}
    (hz : |z-c| ≤ (C:ℤ)*scale L K k)
    {S : Finset M.IncidenceRow} (hS : S ⊆ M.sampleRectangle (scale L K k) a b m) :
    tileCountingNorm (sampleMatrix S (M.listAtU hL K D (sampleState k old) z))^2 ≤
      M.sampleCap L C M.rowDimension*σ*(scale L K k:ℝ)^M.rowDimension := by
  obtain ⟨T,ht,hT⟩ := M.samplePair_cover hL K k C a b m
  have hn : sampleState k old ≤ K+1 := by unfold sampleState; split <;> omega
  refine (M.listAtU_cap hL K D hrun hσ hn z S T ?_).trans
    (M.sampleScale_cap hL K k hk old _ _ hσ ht)
  intro r hr
  have he : sampleState k old-1 = sampleLevel k old := by cases old <;> rfl
  rw [he]
  exact hT old _ (h.leftPoint r (hS hr) z hz)

theorem sampleV_cap (hk : k ≤ K) (old : Bool)
    (hrun : M.FactorRun .P hL K W height P σ D) (hσ : 0 ≤ σ)
    (hC : 1 ≤ C) (h : M.SampleWindowBounds (scale L K k) C a b c m)
    {r : M.IncidenceRow} (hr : r ∈ M.sampleWindow (scale L K k) a b m)
    {x : ℤ} (hx : |x-a| ≤ (C:ℤ)*scale L K k)
    {S : Finset ℤ} (hS : S ⊆ Ico c (c+scale L K k)) :
    tileCountingNorm (sampleMatrix S (M.listAtV hL K D (sampleState k old) (M.referenceRow x r)))^2 ≤
      M.sampleCap L C 1*σ*(scale L K k:ℝ) := by
  obtain ⟨T,ht,hT⟩ := M.samplePair_cover hL K k C a b m
  have hn : sampleState k old ≤ K+1 := by unfold sampleState; split <;> omega
  have hc := M.sampleScale_cap hL K k hk old T.card 1 hσ ht
  simp only [pow_one] at hc
  refine (M.listAtV_cap hL K D hrun hσ hn _ S T ?_).trans hc
  intro z hz
  have he : sampleState k old-1 = sampleLevel k old := by cases old <;> rfl
  rw [he]
  have hZ := mem_Ico.mp (hS hz)
  exact hT old _ (h.reference r hr x z hx (sample_offset_le hC (mem_Ico.mpr (by omega))))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def sampleFiber {X I : Type*} (S : Finset X) (f : X → I) (i : I) :=
  S.filter (fun x => f x = i)

theorem sampleFiber_partition {X I : Type*} (S : Finset X) (f : X → I) :
    (S.image f).biUnion (sampleFiber S f) = S ∧
    (S.image f : Set I).PairwiseDisjoint (sampleFiber S f) ∧
    ∀ i ∈ S.image f, (sampleFiber S f i).Nonempty := by
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [mem_biUnion,sampleFiber,mem_filter]
    exact ⟨fun ⟨_,_,hx,_⟩ => hx,fun hx => ⟨_,mem_image_of_mem f hx,hx,rfl⟩⟩
  · intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  · rintro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

namespace GradedModel


variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
variable {C : ℕ} {a b c a₀ c₀ : ℤ} {m : M.Vertical (R := ℤ)}

variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


/-- Use the fibers of the four recorded labels. The same partition
works at every column, also for the preceding reference. -/
theorem samplePieces (hC : 1 ≤ C) (h : M.SampleWindowBounds (scale L K k) C a b c m)
    (ha : |a₀-a| ≤ (C:ℤ)*scale L K k) (hc : |c₀-c| ≤ (C:ℤ)*scale L K k) :
    let t := scale L K k
    let R := M.sampleRectangle t a b m
    let W' := M.sampleWindow t a b m
    let f := M.sampleLeftLabels hL K k c c₀
    let g := M.sampleRightLabels hL K k a a₀ c
    (sampleColumnLabels t c).card ≤ 2 ∧
    ((R.image f).card:ℝ) ≤ (2*M.sampleLabelBound C)^4 ∧
    ((W'.image g).card:ℝ) ≤ (2*M.sampleLabelBound C)^4 ∧
    (∀ r j, ∀ z ∈ sampleColumns t c j, ∀ w ∈ sampleColumns t c j,
      M.listAtU hL K D (k+1) z r = M.listAtU hL K D (k+1) w r) ∧
    (∀ r r', f r = f r' → ∀ z ∈ Ico c (c+t),
      M.listAtV hL K D (k+1) r z = M.listAtV hL K D (k+1) r' z) ∧
    (∀ r r', g r = g r' → ∀ old : Bool, ∀ z ∈ Ico c (c+t),
      M.listAtV hL K D (sampleState k old) (M.referenceRow (if old then a₀ else a) r) z =
      M.listAtV hL K D (sampleState k old) (M.referenceRow (if old then a₀ else a) r') z) := by
  intro t R W' f g
  obtain ⟨hl,hr⟩ := M.sampleLabels_bound hL K k hC h ha hc
  exact ⟨sampleColumnLabels_card t c,hl,hr,
    fun r _ _ hz _ hw => M.sampleActualU_fixed hL K k D r hz hw,
    fun _ _ he _ hz => M.sampleActualV_fixed hL K k D he hz,
    fun _ _ he old _ hz => M.sampleReferenceV_fixed hL K k D he old hz⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J X : Type*} [Fintype J] (S : Finset X)
variable (F : ℕ → M.ProductTileIndex → X → J → ℂ) (p : X → M.MatrixEntry)
variable (m : ℕ → M.ProductTileIndex → ℕ)

def sampleRead (n : ℕ) :=
  sampleMatrix S (fun x => F n (M.levelAddress .P hL K (n-1) (p x)) x)

def sampleTerm (L K k : ℕ) (i j : M.ProductTileIndex) :=
  sampleMatrix S (fun x =>
    if p x ∈ M.productTile .P (scale L K k) i ∩ M.productTile .P (scale L K (k-1)) j
    then F (k+1) i x - F k j x else 0)

def sampleLayer (k : ℕ) :=
  ∑ i ∈ M.activeTiles .P hL K W k, ∑ j ∈ M.patchIndices .P hL K k i,
    M.sampleTerm S F p L K k i j

structure SampleData (n : ℕ) : Prop where
  zero : ∀ i x, F 0 i x = 0
  off : ∀ k i, i ∉ M.activeTiles .P hL K W k → ∀ x, F (k+1) i x = 0
  term : ∀ k ≤ n, ∀ i ∈ M.activeTiles .P hL K W k, ∀ j ∈ M.patchIndices .P hL K k i,
    (M.sampleTerm S F p L K k i j).rank ≤ 3*m k i

theorem sampleRead_expand {n : ℕ} (h : M.SampleData hL K W S F p m n) (u : ℕ) :
    M.sampleRead hL K S F p u =
      ∑ k ∈ range u, M.sampleLayer hL K W S F p k := by
  ext x e
  have he := congrFun (M.listPatchExpansion_aux .P hL K W
    (fun k i _ => F k i x.val) (fun i _ => h.zero i x.val)
    (fun k i hi _ => h.off k i hi x.val) u (p x.val)) e
  simp only [Finset.sum_apply] at he
  simp only [sampleRead,sampleLayer,sampleTerm,sampleMatrix,Matrix.sum_apply,Matrix.of_apply]
  refine he.trans ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  have heq := (M.patchColumns .P (truncationScale_pos hL K (k-1)) hd i j hj).2.2
  rw [heq]
  apply congrFun
  apply if_congr
  · exact mem_product.symm
  · rfl
  · rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {I X J : Type*} [Fintype X] [Fintype J]

theorem sampleRank_add (U V : Matrix X J ℂ) : (U+V).rank ≤ U.rank+V.rank := by
  simpa only [tileLinearRank_eq_rank] using tileLinearRank_add U V

theorem sampleRank_sub (U V : Matrix X J ℂ) : (U-V).rank ≤ U.rank+V.rank := by
  simpa only [tileLinearRank_eq_rank] using tileLinearRank_sub U V

theorem sampleRank_layers (T : Finset I) (U : I → Finset I) (m : I → ℕ)
    (H : I → Prop) (F : I → I → Matrix X J ℂ) {P : ℕ}
    (hP : ∀ i ∈ T, (U i).card ≤ P)
    (hr : ∀ i ∈ T, ∀ j ∈ U i, (F i j).rank ≤ 6*m i)
    (hz : ∀ i ∈ T, ¬ H i → ∀ j ∈ U i, F i j = 0) :
    (∑ i ∈ T, ∑ j ∈ U i, F i j).rank ≤ (6*P)*(∑ i ∈ T, if H i then m i else 0) := by
  rw [mul_sum]
  refine (matrixSumRank _ _).trans (sum_le_sum fun i hi => ?_)
  by_cases h : H i
  · rw [if_pos h]
    refine (matrixSumRank _ _).trans ((sum_le_sum (hr i hi)).trans ?_)
    rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm _ 6]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hP i hi))
  · rw [sum_eq_zero (hz i hi h),Matrix.rank_zero]
    exact Nat.zero_le _

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def sampleRankFactor := 6 * ⌈M.patchCountBound⌉₊

theorem samplePatch_card {L : ℕ} (hL : 2 ≤ L) (K k : ℕ) (i : M.ProductTileIndex) :
    (M.patchIndices .P hL K k i).card ≤ ⌈M.patchCountBound⌉₊ :=
  Nat.cast_le (α := ℝ) |>.mp ((M.patchCountBound_le .P hL K k i).trans (Nat.le_ceil _))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {A : ℝ} {b : M.OriginChartIndex}

def inComparisonBall (t : ℕ) (A : ℝ) (b : M.OriginChartIndex) (p : M.MatrixEntry) : Prop :=
  M.gaugeDist (M.matrixPoint .P p) (M.latticeReal (M.sampleGridAnchor t γ b)) ≤ A*t

/-- The preimage of the patch on the relative coordinate box has
nonempty frontier, whose image lies on the patch frontier. -/
theorem samplePatchCrossing {t s u : ℕ} (hs : 0 < s) (hu : 0 < u)
    {i j : M.ProductTileIndex} {p q : M.MatrixEntry}
    (hp : M.inComparisonBall γ t A b p) (hq : M.inComparisonBall γ t A b q)
    (hpin : p ∈ M.productTile .P s i ∩ M.productTile .P u j)
    (hqout : q ∉ M.productTile .P s i ∩ M.productTile .P u j) :
    M.windowPatchHit .P γ A t s u b i j := by
  let c := M.latticeReal (M.sampleGridAnchor t γ b)
  let a := M.realAnchor .P s i
  let Z := {x : M.Index → ℝ | M.gauge ⟨x⟩ ≤ A*t}
  let P := M.patchWindow .P ((s:ℝ)/u) (M.patchShift .P s u i j)
  let f := fun x : Z => M.normalizedAt s a ((⟨x.val⟩ : M.Point ℝ)*c)
  let z (w : M.MatrixEntry) (h : M.inComparisonBall γ t A b w) : Z :=
    ⟨(M.matrixPoint .P w*c⁻¹).coord,h⟩
  have he (w) (h : M.inComparisonBall γ t A b w) :
      f (z w h) ∈ P ↔ w ∈ M.productTile .P s i ∩ M.productTile .P u j := by
    change M.normalizedAt s a ((M.matrixPoint .P w*c⁻¹)*c) ∈ P ↔ _
    rw [inv_mul_cancel_right]
    exact M.mem_patchWindow .P hs hu i j w
  have hR : 0 ≤ A*t := (M.gauge_nonneg _).trans (show M.gauge (M.matrixPoint .P p*c⁻¹) ≤ A*t from hp)
  letI : PreconnectedSpace Z := Subtype.preconnectedSpace (M.gaugeBox_convex hR).isPreconnected
  have hf : Continuous f := (M.continuous_patchRecenter s a c).comp continuous_subtype_val
  have hn : f ⁻¹' P ≠ Set.univ := by
    intro hh
    have hq' : z q hq ∈ f ⁻¹' P := by rw [hh]; exact Set.mem_univ _
    exact hqout ((he q hq).mp hq')
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr
    (show (f ⁻¹' P).Nonempty ∧ f ⁻¹' P ≠ Set.univ from ⟨⟨z p hp,(he p hp).mpr hpin⟩,hn⟩)
  refine ⟨(⟨x.val⟩ : M.Point ℝ)*c,hf.frontier_preimage_subset P hx,?_⟩
  change M.gaugeDist c ((⟨x.val⟩ : M.Point ℝ)*c) ≤ _
  rw [M.gaugeDist_symm,gaugeDist,mul_inv_cancel_right]
  exact x.property

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {A : ℝ} {b : M.OriginChartIndex}

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J X : Type*} [Fintype J] (S : Finset X)
variable (F : ℕ → M.ProductTileIndex → X → J → ℂ) (p q : X → M.MatrixEntry)
variable (m : ℕ → M.ProductTileIndex → ℕ)

variable {n k : ℕ}

include hL in
theorem sampleOlder_eq {i j : M.ProductTileIndex}
    (hp : ∀ x ∈ S, M.inComparisonBall γ (scale L K n) A b (p x))
    (hq : ∀ x ∈ S, M.inComparisonBall γ (scale L K n) A b (q x))
    (h : ¬ M.windowPatchHit .P γ A (scale L K n) (scale L K k) (scale L K (k-1)) b i j) :
    M.sampleTerm S F p L K k i j = M.sampleTerm S F q L K k i j := by
  ext x e
  let T := M.productTile .P (scale L K k) i ∩ M.productTile .P (scale L K (k-1)) j
  have hs := truncationScale_pos hL K k
  have hu := truncationScale_pos hL K (k-1)
  have he : p x.val ∈ T ↔ q x.val ∈ T := by
    constructor
    · intro hi
      by_contra ho
      exact h (M.samplePatchCrossing γ hs hu (hp _ x.property) (hq _ x.property) hi ho)
    · intro hi
      by_contra ho
      exact h (M.samplePatchCrossing γ hs hu (hq _ x.property) (hp _ x.property) hi ho)
  dsimp [T] at he
  simp only [sampleTerm,sampleMatrix,Matrix.of_apply,he]

theorem sampleCurrent_zero {i j : M.ProductTileIndex}
    (hp : ∀ x ∈ S, M.inComparisonBall γ (scale L K n) A b (p x))
    (h : ¬ M.windowTileHit .P γ A (scale L K n) b i) :
    M.sampleTerm S F p L K n i j = 0 := by
  ext x e
  have ht : p x.val ∉ M.productTile .P (scale L K n) i :=
    fun hi => h ⟨_,hi,hp _ x.property⟩
  simp [sampleTerm,sampleMatrix,ht]

theorem sampleLayer_rank
    (u : M.SampleData hL K W S F p m n) (v : M.SampleData hL K W S F q m n) (hk : k ≤ n)
    (H : M.ProductTileIndex → Prop)
    (hz : ∀ i, ¬ H i → ∀ j ∈ M.patchIndices .P hL K k i,
      M.sampleTerm S F p L K k i j = M.sampleTerm S F q L K k i j) :
    (M.sampleLayer hL K W S F p k - M.sampleLayer hL K W S F q k).rank ≤
      M.sampleRankFactor*hitWeight (M.activeTiles .P hL K W k) (m k) (fun _ : Unit => H) () := by
  simp only [sampleLayer,← sum_sub_distrib]
  refine sampleRank_layers (M.activeTiles .P hL K W k) (M.patchIndices .P hL K k) (m k) H
    (fun i j => M.sampleTerm S F p L K k i j - M.sampleTerm S F q L K k i j)
    (fun i _ => M.samplePatch_card hL K k i) ?_ ?_
  · intro i hi j hj
    refine (sampleRank_sub _ _).trans ((Nat.add_le_add (u.term k hk i hi j hj)
      (v.term k hk i hi j hj)).trans_eq ?_)
    omega
  · exact fun i _ hi j hj => sub_eq_zero.mpr (hz i hi j hj)

theorem sampleCurrent_rank (hp : ∀ x ∈ S, M.inComparisonBall γ (scale L K n) A b (p x))
    (u : M.SampleData hL K W S F p m n) :
    (M.sampleLayer hL K W S F p n).rank ≤
      M.sampleRankFactor*M.windowCurrent .P γ hL K W m A n b := by
  refine sampleRank_layers (M.activeTiles .P hL K W n) (M.patchIndices .P hL K n) (m n)
    (M.windowTileHit .P γ A (scale L K n) b) (M.sampleTerm S F p L K n)
    (fun i _ => M.samplePatch_card hL K n i) ?_ ?_
  · intro i hi j hj
    exact (u.term n le_rfl i hi j hj).trans (Nat.mul_le_mul_right _ (by decide))
  · exact fun i _ hi j _ => M.sampleCurrent_zero γ K S F p hp hi

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {A : ℝ} {b : M.OriginChartIndex}

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J X : Type*} [Fintype J] (S : Finset X)
variable (F : ℕ → M.ProductTileIndex → X → J → ℂ) (p q : X → M.MatrixEntry)
variable (m : ℕ → M.ProductTileIndex → ℕ)

variable {n : ℕ}
variable (hp : ∀ x ∈ S, M.inComparisonBall γ (scale L K n) A b (p x))
variable (hq : ∀ x ∈ S, M.inComparisonBall γ (scale L K n) A b (q x))
variable (u : M.SampleData hL K W S F p m n) (v : M.SampleData hL K W S F q m n)

include hp hq u v

theorem sampleOlder_rank :
    (M.sampleRead hL K S F p n - M.sampleRead hL K S F q n).rank ≤
      M.sampleRankFactor*M.windowOlder .P γ hL K W m A n b := by
  rw [M.sampleRead_expand hL K W S F p m u,M.sampleRead_expand hL K W S F q m v,
    ← sum_sub_distrib,windowOlder,mul_sum]
  refine (matrixSumRank _ _).trans (sum_le_sum fun k hk => ?_)
  refine M.sampleLayer_rank hL K W S F p q m u v (mem_range.mp hk).le
    (fun i => ∃ j ∈ M.patchIndices .P hL K k i,
      M.windowPatchHit .P γ A (scale L K n) (scale L K k) (scale L K (k-1)) b i j) ?_
  exact fun i hi j hj => M.sampleOlder_eq γ hL K S F p q hp hq (fun h => hi ⟨j,hj,h⟩)

theorem sampleCurrent_diff_rank :
    (M.sampleLayer hL K W S F p n - M.sampleLayer hL K W S F q n).rank ≤
      M.sampleRankFactor*M.windowCurrent .P γ hL K W m A n b := by
  refine M.sampleLayer_rank hL K W S F p q m u v le_rfl
    (M.windowTileHit .P γ A (scale L K n) b) ?_
  intro i hi j _
  exact (M.sampleCurrent_zero γ K S F p hp hi).trans (M.sampleCurrent_zero γ K S F q hq hi).symm

/-- The second point can read either the current level or the preceding
one. The difference on the older levels vanishes off the patch boundary
events even on a singleton set. -/
theorem sampleRead_comparison (old : Bool) :
    (M.sampleRead hL K S F p (n+1) - M.sampleRead hL K S F q (sampleState n old)).rank ≤
      M.sampleRankFactor*M.windowFactorRank .P γ hL K W m A n b := by
  have ho := M.sampleOlder_rank γ hL K W S F p q m hp hq u v
  have he (r : X → M.MatrixEntry) (h : M.SampleData hL K W S F r m n) :
      M.sampleRead hL K S F r (n+1) =
        M.sampleRead hL K S F r n + M.sampleLayer hL K W S F r n := by
    rw [M.sampleRead_expand hL K W S F r m h,M.sampleRead_expand hL K W S F r m h,
      sum_range_succ]
  rw [he p u,windowFactorRank,mul_add]
  cases old
  · change (_ + _ - M.sampleRead hL K S F q (n+1)).rank ≤ _
    rw [he q v,add_sub_add_comm,add_comm]
    exact (sampleRank_add _ _).trans (Nat.add_le_add
      (M.sampleCurrent_diff_rank γ hL K W S F p q m hp hq u v) ho)
  · change (_ + _ - M.sampleRead hL K S F q n).rank ≤ _
    rw [add_comm,add_sub_assoc]
    exact (sampleRank_add _ _).trans (Nat.add_le_add
      (M.sampleCurrent_rank γ hL K W S F p m hp u) ho)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {n : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


variable (h : M.FactorRun .P hL K W height P σ D) (hn : n ≤ K)

include h hn

theorem sampleDataU (S : Finset M.IncidenceRow) (z : ℤ) :
    M.SampleData hL K W S (fun k => (D k).U) (fun x => (x,z))
      (M.factorCharges .P hL K D P) n := by
  refine ⟨fun i x => by rw [h.initial]; rfl,?_,?_⟩
  · intro k i hi x
    exact congrFun (M.factorRun_off .P hL K W h k i hi).1 x
  intro k hk i hi j hj
  let f := M.leftChange .P (fun k => (D k).U) L K k i j
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  have he := (M.patchColumns .P (truncationScale_pos hL K (k-1)) hd i j hj).2.2
  by_cases hz : z ∈ tileInterval (scale L K k) i.col
  · have ha : M.sampleTerm S (fun k => (D k).U) (fun x => (x,z)) L K k i j =
        sampleMatrix S f := by
      ext x e
      by_cases hx : x.val ∈ M.patchRows .P (scale L K (k-1)) (scale L K k) i j <;>
        simp [sampleTerm,sampleMatrix,f,leftChange,he,hz,changeRows,hx]
    rw [ha]
    exact ((Matrix.of f : Matrix M.IncidenceRow J ℂ).rank_submatrix_le
      (Subtype.val : S → M.IncidenceRow) id).trans
      (M.factorChangeRanks .P hL K D ((h.step k (hk.trans hn)).active i hi) hj).1
  · have ha : M.sampleTerm S (fun k => (D k).U) (fun x => (x,z)) L K k i j = 0 := by
      ext x e
      simp [sampleTerm,sampleMatrix,he,hz]
    rw [ha,Matrix.rank_zero]
    exact Nat.zero_le _

theorem sampleDataV (S : Finset ℤ) (z : M.IncidenceRow) :
    M.SampleData hL K W S (fun k => (D k).V) (fun x => (z,x))
      (M.factorCharges .P hL K D P) n := by
  refine ⟨fun i x => by rw [h.initial]; rfl,?_,?_⟩
  · intro k i hi x
    exact congrFun (M.factorRun_off .P hL K W h k i hi).2.1 x
  intro k hk i hi j hj
  let f := M.rightChange (fun k => (D k).V) L K k i j
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  have he := (M.patchColumns .P (truncationScale_pos hL K (k-1)) hd i j hj).2.2
  by_cases hz : z ∈ M.patchRows .P (scale L K (k-1)) (scale L K k) i j
  · have ha : M.sampleTerm S (fun k => (D k).V) (fun x => (z,x)) L K k i j =
        sampleMatrix S f := by
      ext x e
      by_cases hx : x.val ∈ tileInterval (scale L K k) i.col <;>
        simp [sampleTerm,sampleMatrix,f,rightChange,he,hz,hx]
    rw [ha]
    exact ((Matrix.of f : Matrix ℤ J ℂ).rank_submatrix_le
      (Subtype.val : S → ℤ) id).trans
      (M.factorChangeRanks .P hL K D ((h.step k (hk.trans hn)).active i hi) hj).2
  · have ha : M.sampleTerm S (fun k => (D k).V) (fun x => (z,x)) L K k i j = 0 := by
      ext x e
      simp [sampleTerm,sampleMatrix,he,hz]
    rw [ha,Matrix.rank_zero]
    exact Nat.zero_le _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {A : ℝ} {b : M.OriginChartIndex}

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {n : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


variable (h : M.FactorRun .P hL K W height P σ D) (hn : n ≤ K)

def sampleBudget (P : ℕ → M.EntryKernel) (W : Finset M.MatrixEntry)
    (A : ℝ) (n : ℕ) (b : M.OriginChartIndex) :=
  M.sampleRankFactor*M.windowFactorRank .P γ hL K W (M.factorCharges .P hL K D P) A n b

include h hn

theorem compareSampleU (old : Bool) {S : Finset M.IncidenceRow} {z w : ℤ}
    (hz : ∀ r ∈ S, M.inComparisonBall γ (scale L K n) A b (r,z))
    (hw : ∀ r ∈ S, M.inComparisonBall γ (scale L K n) A b (r,w)) :
    (sampleMatrix S (M.listAtU hL K D (n+1) z) -
      sampleMatrix S (M.listAtU hL K D (sampleState n old) w)).rank ≤
      M.sampleBudget γ hL K D P W A n b :=
  M.sampleRead_comparison γ hL K W S (fun k => (D k).U) (fun r => (r,z)) (fun r => (r,w))
    _ hz hw (M.sampleDataU hL K D h hn S z) (M.sampleDataU hL K D h hn S w) old

theorem compareSampleV (old : Bool) {S : Finset ℤ} {z w : M.IncidenceRow}
    (hz : ∀ r ∈ S, M.inComparisonBall γ (scale L K n) A b (z,r))
    (hw : ∀ r ∈ S, M.inComparisonBall γ (scale L K n) A b (w,r)) :
    (sampleMatrix S (M.listAtV hL K D (n+1) z) -
      sampleMatrix S (M.listAtV hL K D (sampleState n old) w)).rank ≤
      M.sampleBudget γ hL K D P W A n b :=
  M.sampleRead_comparison γ hL K W S (fun k => (D k).V) (fun r => (z,r)) (fun r => (w,r))
    _ hz hw (M.sampleDataV hL K D h hn S z) (M.sampleDataV hL K D h hn S w) old

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
variable {C : ℕ} {a b c a₀ c₀ : ℤ} {m : M.Vertical (R := ℤ)}

def SampledRow (t C : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ))
    (r : M.IncidenceRow) : Prop :=
  r ∈ M.sampleRectangle t a b m ∨
    ∃ w ∈ M.sampleWindow t a b m, ∃ x : ℤ, |x-a| ≤ (C:ℤ)*t ∧ r = M.referenceRow x w

theorem sampledRow_ball {t : ℕ} (h : M.SampleWindowBounds t C a b c m)
    {r : M.IncidenceRow} (hr : M.SampledRow t C a b m r) {z : ℤ} (hz : |z-c| ≤ (C:ℤ)*t) :
    M.matrixPoint .P (r,z) ∈ M.sampleBall t C a b m := by
  rcases hr with hr | ⟨w,hw,x,hx,rfl⟩
  · exact h.leftPoint r hr z hz
  · exact h.reference w hw x z hx hz

variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


theorem sampledRow_cap (hk : k ≤ K) (old : Bool)
    (hrun : M.FactorRun .P hL K W height P σ D) (hσ : 0 ≤ σ)
    (hC : 1 ≤ C) (h : M.SampleWindowBounds (scale L K k) C a b c m)
    {r : M.IncidenceRow} (hr : M.SampledRow (scale L K k) C a b m r)
    {S : Finset ℤ} (hS : S ⊆ Ico c (c+scale L K k)) :
    tileCountingNorm (sampleMatrix S (M.listAtV hL K D (sampleState k old) r))^2 ≤
      M.sampleCap L C 1*σ*(scale L K k:ℝ) := by
  obtain ⟨T,ht,hT⟩ := M.samplePair_cover hL K k C a b m
  have hn : sampleState k old ≤ K+1 := by unfold sampleState; split <;> omega
  have hc := M.sampleScale_cap hL K k hk old T.card 1 hσ ht
  simp only [pow_one] at hc
  refine (M.listAtV_cap hL K D hrun hσ hn _ S T ?_).trans hc
  intro z hz
  have he : sampleState k old-1 = sampleLevel k old := by cases old <;> rfl
  rw [he]
  have hZ := mem_Ico.mp (hS hz)
  exact hT old _ (M.sampledRow_ball h hr (z := z) (sample_offset_le hC (mem_Ico.mpr (by omega))))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {A : ℝ} {b : M.OriginChartIndex}

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {n : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


variable (h : M.FactorRun .P hL K W height P σ D) (hn : n ≤ K)

include h hn

/-- Comparison of samples (ord:compare). The estimates apply to every
subset of the left rectangle and every subset of the column interval.
Use old = false for the actual and current samples, and true for the
current and frozen samples. The partition and caps are in samplePieces,
sampleU_cap and sampledRow_cap. -/
theorem compareSamples {C : ℕ} (hC : 1 ≤ C) (c : ℤ) (old : Bool)
    (H : M.SampleWindowBounds (scale L K n) C
      (γ.1+b.1.1*scale L K n) (γ.2+b.1.2*scale L K n) c b.2) :
    let t := scale L K n
    let a := γ.1+b.1.1*t
    let y := γ.2+b.1.2*t
    let cost := M.sampleBudget γ hL K D P W (M.sampleBallRadius C) n b
    (∀ S ⊆ M.sampleRectangle t a y b.2, ∀ z w : ℤ, |z-c| ≤ (C:ℤ)*t → |w-c| ≤ (C:ℤ)*t →
      (sampleMatrix S (M.listAtU hL K D (n+1) z) -
        sampleMatrix S (M.listAtU hL K D (sampleState n old) w)).rank ≤ cost) ∧
    (∀ Z ⊆ Ico c (c+t), ∀ r s, M.SampledRow t C a y b.2 r → M.SampledRow t C a y b.2 s →
      (sampleMatrix Z (M.listAtV hL K D (n+1) r) -
        sampleMatrix Z (M.listAtV hL K D (sampleState n old) s)).rank ≤ cost) := by
  intro t a y cost
  have inside (p : M.MatrixEntry) (hp : M.matrixPoint .P p ∈ M.sampleBall t C a y b.2) :
      M.inComparisonBall γ t (M.sampleBallRadius C) b p := le_of_lt hp
  constructor
  · intro S hS z w hz hw
    exact M.compareSampleU γ hL K D h hn old
      (fun r hr => inside _ (H.leftPoint r (hS hr) z hz))
      (fun r hr => inside _ (H.leftPoint r (hS hr) w hw))
  · intro Z hZ r s hr hs
    have hz (z : ℤ) (h : z ∈ Z) : |z-c| ≤ (C:ℤ)*t := by
      have hh := mem_Ico.mp (hZ h)
      exact sample_offset_le hC (mem_Ico.mpr (by omega))
    exact M.compareSampleV γ hL K D h hn old
      (fun z h => inside _ (M.sampledRow_ball H hr (hz z h)))
      (fun z h => inside _ (M.sampledRow_ball H hs (hz z h)))

end NilpotentActions.GradedModel
end
