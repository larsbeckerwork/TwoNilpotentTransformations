module

public import Nilpotent.Testing.FittedTrace

/-!
# Principal terms on the compressed windows

The union of the two lists fixes the observations. The compressed trace
can then be estimated by gains of the regularized fits. The accuracy in
the final choice of fits is uniform over the offset bound.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
namespace GradedModel.ListResult

variable {d ℓ K N : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
    {H : ℕ → M.TestEntry} {A B A' B' : ℝ}
    (W : M.ListResult ℓ K N H A B) (V : M.ListResult ℓ K N H A' B')

def physicalDifference (k : ℕ) (p : M.Point ℤ) : M.RowFactors :=
  let n := markDepth ℓ K k
  W.difference V (k+1) (M.cellDivision n (((M.cellDivision n).symm 1).1,p))

theorem physicalDifference_eq (k : ℕ) (x : M.Point ℤ) :
    W.physicalDifference V k (M.digitAddress (markDepth ℓ K k) x) =
      W.difference V (k+1) x := by
  let n := markDepth ℓ K k
  let p := M.cellDivision n (((M.cellDivision n).symm 1).1,M.digitAddress n x)
  have hp : M.digitAddress n p = M.digitAddress n x := by
    unfold p
    rw [digitAddress,Equiv.symm_apply_apply]
  change W.difference V (k+1) p = _
  rw [difference,difference,(W.same k p x hp).2,(V.same k p x hp).2]

theorem physicalDifference_unchanged {k : ℕ} (hk : k ≤ K) (x : M.Point ℤ)
    (hx : (markDepth ℓ K k, M.digitAddress (markDepth ℓ K k) x) ∉ W.T ∪ V.T) :
    W.difference V (k+1) x = W.difference V k x := by
  rw [mem_union,not_or] at hx
  have he := of_not_not fun h => hx.1 (W.change k hk x h)
  have he' := of_not_not fun h => hx.2 (V.change k hk x h)
  rw [difference,difference,he,he']

/-- Continue the final layer unchanged. Each mark pays for a change on
its whole digit cell, with one set of marks for the two lists. -/
def changeLists : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)) where
  level k := markDepth ℓ K (min k K)
  anti := fun i j hij => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (min_le_min hij le_rfl) _)
  physical k := W.physicalDifference V (min k K)
  marks := W.T ∪ V.T
  marked k p := (markDepth ℓ K (min k K),p) ∈ W.T ∪ V.T
  contains := fun _ _ h => h
  initial := by
    intro x hx
    simp only [min_eq_left (Nat.zero_le K)] at hx ⊢
    rw [physicalDifference_eq,physicalDifference_unchanged _ _ (Nat.zero_le K) _ hx,
      difference,W.initial,V.initial]
    rfl
  step := by
    intro j x hx
    by_cases hj : j < K
    · rw [min_eq_left (show j+1 ≤ K by omega)] at hx ⊢
      rw [min_eq_left hj.le,physicalDifference_eq,physicalDifference_eq]
      exact W.physicalDifference_unchanged V hj x hx
    · rw [min_eq_right (show K ≤ j+1 by omega),min_eq_right (show K ≤ j by omega)]

theorem changeLists_apply {k : ℕ} (hk : k ≤ K) (p : M.Point ℤ) :
    (W.changeLists V).physical k (M.digitAddress ((W.changeLists V).level k) p) =
      W.difference V (k+1) p := by
  simp only [changeLists,min_eq_left hk,physicalDifference_eq]

theorem changeLists_scale {L : ℕ} (hbase : L = 2^ℓ) {last : ℕ} (hl : last ≤ K) :
    ∀ k < last, scale L K (k+1) = 2^(W.changeLists V).level (k+1) := by
  intro k hk
  simp only [changeLists,min_eq_left (show k+1 ≤ K by omega),markDepth_scale hbase]

theorem changeLists_budget :
    M.ChangeBudget (W.changeLists V).marks (differenceBudget M B B') N :=
  M.band_marks_union W.changeBudget V.changeBudget

end GradedModel.ListResult

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X α : Type*} [Fintype X] {A B : ℕ × ℕ → Type*}
    [∀ p, Fintype (A p)] [∀ p, Fintype (B p)]

theorem transport_history (E : ∀ p, HistoryExperiment X (A p))
    (F : ∀ p, HistoryExperiment X (B p))
    (x : X → ℝ) (o t : ℝ) (m k n : ℕ)
    (a : ∀ p, A p → List α) (b : ∀ p, B p → List α)
    (e : ∀ i : historyIndices k n, A i.val ≃ B i.val)
    (he : ∀ i v, a i.val v = b i.val (e i v) ∧
      (E i.val).compatible v = (F i.val).compatible (e i v) ∧
      (E i.val).weight v = (F i.val).weight (e i v)) :
    ∃ f : HistoryRecord A x o t m k n ≃ HistoryRecord B x o t m k n, ∀ v,
      a (k,n) (v.2 (historyLast k n)) = b (k,n) ((f v).2 (historyLast k n)) ∧
      (historyExperiment E x o t m k n).density v =
        (historyExperiment F x o t m k n).density (f v) := by
  let f : HistoryRecord A x o t m k n ≃ HistoryRecord B x o t m k n :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight e)
  refine ⟨f, fun v => ⟨(he (historyLast k n) _).1,?_⟩⟩
  have hw : (historyExperiment E x o t m k n).weight v =
      (historyExperiment F x o t m k n).weight (f v) := by
    rw [historyExperiment_weight,historyExperiment_weight]
    exact prod_congr rfl fun i _ => (he i _).2.2
  have hc : (historyExperiment E x o t m k n).compatible v =
      (historyExperiment F x o t m k n).compatible (f v) := by
    ext y
    rw [historyExperiment_mem,historyExperiment_mem]
    exact and_congr Iff.rfl (forall_congr' fun i => by
      rw [(he i (v.2 i)).2.1]
      rfl)
  funext y
  rw [HistoryExperiment.density,HistoryExperiment.density,hw,hc]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {W : Finset M.IncidenceRow}
    {α : Type*}
set_option maxHeartbeats 96000 in
/-- The observations at a single scale depend only on the endpoint at that scale. -/
theorem same_center (rows : W → M.HistoryRow) (first : Bool) (m₀ : ℕ) (origin : ℝ)
    (endpoint endpoint' : ℕ → ℤ) (time : ℕ → ℝ) (ht : ∀ i, 1 ≤ time i) (level : ℕ → ℕ)
    (physical : ℕ → M.Point ℤ → List α) (p : ℕ × ℕ)
    (h : endpoint p.1 = endpoint' p.1) :
    let S := M.buildHistoryScheme rows first m₀ origin endpoint time ht level physical
    let T := M.buildHistoryScheme rows first m₀ origin endpoint' time ht level physical
    ∃ e : S.Atom p ≃ T.Atom p, ∀ v, (e v).1 = v.1 ∧ (e v).2.val = v.2.val ∧
      (S.center p).weight v = (T.center p).weight (e v) := by
  have aux (c c' : ℤ) (h' : c = c') :
      let S := M.buildHistoryScheme rows first m₀ origin (fun _ => c) time ht level physical
      let T := M.buildHistoryScheme rows first m₀ origin (fun _ => c') time ht level physical
      ∃ e : S.Atom p ≃ T.Atom p, ∀ v, (e v).1 = v.1 ∧ (e v).2.val = v.2.val ∧
        (S.center p).weight v = (T.center p).weight (e v) := by
    subst c'
    exact ⟨Equiv.refl _,fun _ => ⟨rfl,rfl,rfl⟩⟩
  exact aux _ _ h

set_option maxHeartbeats 145000 in
/-- Columns in a common time interval have the same histories through that level. -/
theorem same_records (rows : W → M.HistoryRow) (first : Bool) (m₀ : ℕ) (origin : ℝ)
    (endpoint endpoint' : ℕ → ℤ) (time : ℕ → ℝ) (ht : ∀ i, 1 ≤ time i) (level : ℕ → ℕ)
    (physical : ℕ → M.Point ℤ → List α) (k : ℕ)
    (h : ∀ i ≤ k, endpoint i = endpoint' i) :
    let S := M.buildHistoryScheme rows first m₀ origin endpoint time ht level physical
    let T := M.buildHistoryScheme rows first m₀ origin endpoint' time ht level physical
    S.SameRecords T k := by
  intro S T n
  choose e he using fun p : historyIndices k n =>
    M.same_center rows first m₀ origin endpoint endpoint' time ht level physical p.val
      (h p.val.1 (mem_historyIndices.mp p.property).1)
  let a (p : ℕ × ℕ) (w : S.Atom p) := w.2.val
  let b (p : ℕ × ℕ) (w : T.Atom p) := w.2.val
  exact transport_history S.center T.center S.horizontal S.origin (S.time k) S.m₀ k n
    a b e (fun i v => ⟨(he i v).2.1.symm,(he i v).1.symm,(he i v).2.2⟩)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

section Intervals
variable {L K k n : ℕ} {z c a : ℤ}

/-- The test columns use the common time offset a at every level. -/
def fitEndpoint (L K : ℕ) (a z : ℤ) (k : ℕ) :=
  a + observationColumn L K (z-a) k

theorem mem_testColumn_offset {s : ℕ} {j : ℤ} :
    z ∈ testColumn (a+j*s) s ↔ z-a ∈ tileInterval s j := by
  rw [testColumn,mem_Ico,← tileInterval_offset,mem_Ico]
  omega

theorem fitEndpoint_mem (hL : 2 ≤ L) (K : ℕ) (a z : ℤ) (k : ℕ) :
    z ∈ testColumn (fitEndpoint L K a z k) (scale L K k) :=
  mem_testColumn_offset.mpr (observationColumn_mem hL K (z-a) k)

theorem fitEndpoint_nest (hL : 2 ≤ L) (a c : ℤ)
    (hz : z ∈ testColumn (fitEndpoint L K a c k) (scale L K k)) (hn : n ≤ k) :
    fitEndpoint L K a z n = fitEndpoint L K a c n := by
  have ht := mem_testColumn_offset.mp hz
  apply congrArg (a+·)
  exact (observationColumn_of_mem (k := k) (K := K) hL ht n hn).trans
    (observationColumn_of_mem hL (observationColumn_mem hL K (c-a) k) n hn).symm

theorem fitEndpoint_self (hL : 2 ≤ L) (K k : ℕ) (a c : ℤ) :
    fitEndpoint L K a (fitEndpoint L K a c k) k = fitEndpoint L K a c k := by
  unfold fitEndpoint
  rw [add_sub_cancel_left]
  exact congrArg (a+·) (observationColumn_left hL K k _)

theorem fitEndpoint_dist (hL : 2 ≤ L) (K k : ℕ) (a z : ℤ) :
    |(z:ℝ) - fitEndpoint L K a z k| ≤ (scale L K k : ℝ) := by
  have ht := mem_Ico.mp (fitEndpoint_mem hL K a z k)
  rw [← Int.cast_sub]
  exact_mod_cast (show |z-fitEndpoint L K a z k| ≤ (scale L K k : ℤ) by rw [abs_le]; omega)

theorem fitTime_eq (hL : 2 ≤ L) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ K) :
    (scale L K k : ℝ) = (scale L K i : ℝ)/(L:ℝ)^(k-i) := by
  unfold scale
  push_cast
  rw [show K+1-i = K+1-k+(k-i) by omega,pow_add,mul_div_cancel_right₀ _ (by positivity)]

def fitColumns (L K : ℕ) (a : ℤ) (Z : Finset ℤ) :=
  Z.biUnion fun z => testColumn (fitEndpoint L K a z 0) (scale L K 0)

theorem subset_fitColumns (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (Z : Finset ℤ) :
    Z ⊆ fitColumns L K a Z :=
  fun z hz => mem_biUnion.mpr ⟨z,hz,fitEndpoint_mem hL K a z 0⟩

def fitEndpoints (L K : ℕ) (a : ℤ) (Z : Finset ℤ) (k : ℕ) :=
  (fitColumns L K a Z).image fun z => fitEndpoint L K a z k

theorem fitEndpoints_disjoint (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (Z : Finset ℤ) (k : ℕ) :
    Set.PairwiseDisjoint (↑(fitEndpoints L K a Z k) : Set ℤ)
      (fun c => testColumn c (scale L K k)) := by
  intro c hc c' hc' hne
  obtain ⟨v,_,rfl⟩ := mem_image.mp hc
  obtain ⟨w,_,rfl⟩ := mem_image.mp hc'
  exact disjoint_left.mpr fun _ hx hy => hne
    ((fitEndpoint_nest hL a v hx le_rfl).symm.trans (fitEndpoint_nest hL a w hy le_rfl))

theorem fitEndpoints_cover (hL : 2 ≤ L) (K : ℕ) (a : ℤ) (Z : Finset ℤ) (k : ℕ) :
    (fitEndpoints L K a Z k).biUnion (fun c => testColumn c (scale L K k)) = fitColumns L K a Z := by
  ext z
  rw [mem_biUnion]
  constructor
  · rintro ⟨c,hc,hz⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
    refine mem_biUnion.mpr ⟨v,hv,?_⟩
    rw [← fitEndpoint_nest hL a v hw le_rfl,← fitEndpoint_nest hL a w hz (Nat.zero_le _)]
    exact fitEndpoint_mem hL _ _ _ _
  · exact fun hz => ⟨_,mem_image_of_mem _ hz,fitEndpoint_mem hL K a z k⟩

end Intervals
namespace GradedModel

variable {d L : ℕ} (M : GradedModel d) [M.ProductLaws] {α : Type*}
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (hL : 2 ≤ L) (K m₀ : ℕ) (γ : Origins)

def fitScheme (z : ℤ) : M.HistoryScheme W α :=
  M.buildHistoryScheme (fun x => M.historyRealRow x.val) first m₀ (windowStart first γ)
    (fitEndpoint L K γ.2.2 z) (fun k => (scale L K k : ℝ))
    (fun k => Nat.one_le_cast.mpr (truncationScale_pos hL K k)) Z.level Z.physical

theorem fitScheme_coherent (z : ℤ) {k : ℕ} (hk : k ≤ K) :
    (M.fitScheme Z W first hL K m₀ γ z).Coherent L k := by
  refine ⟨fun _ hi => fitTime_eq hL hi hk,fun i hi => ?_⟩
  change |(fitEndpoint L K γ.2.2 z k : ℝ) - fitEndpoint L K γ.2.2 z i| ≤ (scale L K i : ℝ)
  simp only [fitEndpoint,Int.cast_add,add_sub_add_left_eq_sub]
  exact (observationColumnPath hL hk (z-γ.2.2)).2.endpoint _ hi

/-- Close the finite set of observed columns under the time intervals at
the largest retained scale. The resulting grid is valid for either row. -/
def gridForFit (U : Finset ℤ) {last : ℕ} (hl : last ≤ K)
    (he : 2 ∣ L) (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1)) :
    M.FitGrid Z (if first then .P else .S) W
      (fitColumns L K γ.2.2 U) L K last m₀ where
  S := M.fitScheme Z W first hL K m₀ γ
  T := fun _ => ⟨last,L,hL,he,fun k hk => by
    have h := fitTime_eq hL (Nat.le_succ k) (show k+1 ≤ K by omega)
    rw [show k.succ - k = 1 by omega,pow_one] at h
    exact h⟩
  last := fun _ _ => rfl
  C := fun k => fitEndpoints L K γ.2.2 U (k+1)
  size := hs
  disjoint := fun _ _ => fitEndpoints_disjoint hL _ _ _ _
  cover := fun _ _ => fitEndpoints_cover hL _ _ _ _
  endpoint := by
    intro k _ c hc
    obtain ⟨z,_,rfl⟩ := mem_image.mp hc
    exact fitEndpoint_self hL _ _ _ _
  same := by
    intro k _ c hc z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hc
    unfold fitScheme
    apply M.same_records
    intro n hn
    exact (fitEndpoint_nest hL γ.2.2 w hz hn).trans
      (fitEndpoint_nest hL γ.2.2 w (show fitEndpoint L K γ.2.2 w (k+1) ∈ testColumn
          (fitEndpoint L K γ.2.2 w (k+1)) (scale L K (k+1)) by
        simpa only [fitEndpoint_self hL] using fitEndpoint_mem hL K γ.2.2
          (fitEndpoint L K γ.2.2 w (k+1)) (k+1)) hn).symm
  position := by
    intro k hk z _
    refine ⟨fun _ => rfl,rfl,rfl,rfl,rfl,?_,rfl,
      fitEndpoint_dist hL K k γ.2.2 z, fitEndpoint_mem hL K γ.2.2 z (k+1)⟩
    change (scale L K k : ℝ) ≤ (L:ℝ) * scale L K (k+1)
    rw [scale_succ_mul (show k < K by omega),Nat.cast_mul]
  coherent := fun _ hk c _ => M.fitScheme_coherent Z W first hL K m₀ γ c (by omega)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

def fitSlot (first : Bool) (h : Triple) := if first then h.2.1 else h.2.2.1

theorem fitSlot_start (first : Bool) (γ : Origins) (t : ℕ) (h : Triple) :
    windowStart first (grid γ t h) = windowStart first γ + fitSlot first h * t := by
  cases first <;> rfl

theorem fitSlot_iff {t : ℕ} (ht : 0 < t) (x a i : ℤ) :
    ⌊((x:ℝ) - a)/t⌋ = i ↔ x - (a + i*t) ∈ Ico (0:ℤ) t := by
  have ht' : 0 < (t:ℝ) := by positivity
  rw [Int.floor_eq_iff,le_div_iff₀ ht',div_lt_iff₀ ht',mem_Ico]
  rw [add_mul,one_mul]
  have h : (i*(t:ℤ) ≤ x-a ∧ x-a < i*t+t) ↔
      (0 ≤ x-(a+i*t) ∧ x-(a+i*t) < (t:ℤ)) := by omega
  rw [← h]
  norm_cast

namespace GradedModel
variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance principalOriginsIndex : Fintype M.Index := M.finiteIndex

def fitHorizontal (first : Bool) (a : Origins) (t : ℕ) (r : M.IncidenceRow) : ℝ × ℝ :=
  let i := r.1-windowStart first a
  let j := -i-(a.1+a.2.1+a.2.2)
  if first then ((i:ℝ)/t,(j:ℝ)/t) else ((j:ℝ)/t,(i:ℝ)/t)

theorem fit_normalization (first : Bool) (a : Origins) (t : ℕ) (r : M.IncidenceRow) :
    M.dilate (t:ℝ)⁻¹
      (M.matrixPoint (if first then .P else .S) (r,a.2.2) * (M.latticeReal (M.testAnchor a))⁻¹) =
      (if first then M.rowYX else M.rowXY)
        (M.fitHorizontal first a t r,M.scaledRowVertical first a t r) := by
  let side := if first then ProductTileSide.P else ProductTileSide.S
  have he : M.productTilePoint side (r,a.2.2) * (M.testAnchor a)⁻¹ =
      M.tileBaseAnchor side (r.1-windowStart first a) (a.1+a.2.1+a.2.2) *
        (M.localRowVertical first a r).val := by
    cases first
    · change M.rowXY ((-r.1-a.2.2,r.1),r.2) * _ = _
      rw [← M.rowXY_recenter,M.testAnchor_horizontal]
      rw [show -r.1-a.2.2-a.1 = -(r.1-a.2.1)-(a.1+a.2.1+a.2.2) by ring]
      rfl
    · change M.rowYX ((r.1,-r.1-a.2.2),r.2) * _ = _
      rw [← M.rowYX_recenter,M.testAnchor_horizontal]
      rw [show -r.1-a.2.2-a.2.1 = -(r.1-a.1)-(a.1+a.2.1+a.2.2) by ring]
      rfl
  have hi (x : M.Point ℤ) : M.latticeReal x⁻¹ = (M.latticeReal x)⁻¹ :=
    (M.coefficientHom (Int.castRingHom ℝ)).map_inv x
  change M.dilate (t:ℝ)⁻¹ (M.matrixPoint side _ * _) = _
  rw [matrixPoint,← hi,← M.latticeReal_mul,he,M.latticeReal_mul,M.dilate_mul_point]
  let i := r.1-windowStart first a
  let j := -i-(a.1+a.2.1+a.2.2)
  have hx (x : ℤ) : M.dilate (t:ℝ)⁻¹ (M.latticeReal (M.xAxis x)) = M.xAxis ((x:ℝ)/t) := by
    unfold latticeReal
    rw [M.coeffMap_coordinateAxis,M.dilate_coordinateAxis _ _ _ M.xWeight,div_eq_inv_mul]
    rfl
  have hy (x : ℤ) : M.dilate (t:ℝ)⁻¹ (M.latticeReal (M.yAxis x)) = M.yAxis ((x:ℝ)/t) := by
    unfold latticeReal
    rw [M.coeffMap_coordinateAxis,M.dilate_coordinateAxis _ _ _ M.yWeight,div_eq_inv_mul]
    rfl
  cases first
  · change M.dilate (t:ℝ)⁻¹ (M.latticeReal (M.xAxis j * M.yAxis i)) * _ = _
    rw [M.latticeReal_mul,M.dilate_mul_point,hx,hy]
    rfl
  · change M.dilate (t:ℝ)⁻¹ (M.latticeReal (M.yAxis j * M.xAxis i)) * _ = _
    rw [M.latticeReal_mul,M.dilate_mul_point,hy,hx]
    rfl

variable {L : ℕ} {α : Type*}
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (hL : 2 ≤ L) (K m₀ : ℕ) (γ : Origins)

def fitChart (k : ℕ) (z : ℤ) (h : Triple) :
    (M.fitScheme Z W first hL K m₀ γ z).OriginChart k where
  slot := fitSlot first h
  base := M.latticeReal (M.testAnchor (grid γ (scale L K k) h))

omit [M.AxisLaws] in
theorem fitChart_slot (k : ℕ) (z : ℤ) (h : Triple) (x : W) :
    (M.fitScheme Z W first hL K m₀ γ z).cell k 0 x = fitSlot first h ↔
      x.val.1-windowStart first (grid γ (scale L K k) h) ∈ Ico (0:ℤ) (scale L K k) := by
  rw [fitSlot_start,← fitSlot_iff (truncationScale_pos hL K k)]
  change ⌊((x.val.1:ℝ)-windowStart first γ) / (scale L K k:ℝ) * (2:ℝ)^(0-m₀)⌋ = _ ↔ _
  rw [Nat.zero_sub,pow_zero,mul_one]

omit [M.AxisLaws] in
theorem fitChart_endpoint (k : ℕ) (z : ℤ) (h : Triple)
    (hz : z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2) :
    (M.fitScheme Z W first hL K m₀ γ z).endpoint k = (grid γ (scale L K k) h).2.2 := by
  change γ.2.2 + (z-γ.2.2)/(scale L K k:ℤ) * (scale L K k:ℤ) =
    γ.2.2 + h.2.2.2 * (scale L K k:ℤ)
  rw [(mem_tileInterval_iff (truncationScale_pos hL K k) _ _).mp (mem_shiftedTestColumn.mp hz)]

theorem fitChart_normalized (k : ℕ) (z : ℤ) (h : Triple)
    (hz : z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2) (x : W) :
    let a := grid γ (scale L K k) h
    (M.fitChart Z W first hL K m₀ γ k z h).normalized x =
      (if first then M.rowYX else M.rowXY)
        (M.fitHorizontal first a (scale L K k) x.val,M.scaledRowVertical first a (scale L K k) x.val) := by
  intro a
  rw [HistoryScheme.OriginChart.normalized,M.fitChart_endpoint _ _ _ _ _ _ _ _ _ _ hz]
  exact (congrArg (fun p => M.dilate (scale L K k:ℝ)⁻¹
    (p * (M.latticeReal (M.testAnchor a))⁻¹)) (M.historyPoint_integral first a.2.2 x.val)).trans
    (M.fit_normalization _ _ _ _)

theorem fitChart_vertical (k : ℕ) (z : ℤ) (h : Triple)
    (hz : z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2) (x : W) (ξ : M.CutoffVertical) :
    (M.fitChart Z W first hL K m₀ γ k z h).vertical x ξ =
      M.windowVertical first (grid γ (scale L K k) h) (scale L K k) ξ x.val := by
  rw [HistoryScheme.OriginChart.vertical,M.fitChart_normalized _ _ _ _ _ _ _ _ _ _ hz]
  have he : (M.fitScheme Z W first hL K m₀ γ z).first = first := rfl
  rw [he,windowVertical]
  cases first <;> simp [historyVertical]

theorem fitChart_target (B k : ℕ) (z : ℤ) (h : Triple)
    (hz : z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2) (ξ : M.CutoffVertical) :
    (M.fitChart Z W first hL K m₀ γ k z h).target B ξ =
      M.subRows W (M.translatedRows B first (grid γ (scale L K k) h) (scale L K k) ξ) := by
  ext x
  rw [HistoryScheme.OriginChart.mem_target,subRows,mem_filter,
    M.mem_translatedRows _ _ _ (truncationScale_pos hL K k)]
  simp only [mem_univ,true_and]
  change (M.fitScheme Z W first hL K m₀ γ z).cell k 0 x = fitSlot first h ∧
    (∀ i, (M.fitChart Z W first hL K m₀ γ k z h).vertical x ξ i ∈ _) ↔ _
  rw [M.fitChart_slot, M.fitChart_vertical _ _ _ _ _ _ _ _ _ _ hz]
  exact and_congr Iff.rfl ⟨fun h i _ => h i,fun h i => h i (Set.mem_univ _)⟩

theorem fitChart_horizontal (k : ℕ) (z : ℤ) (h : Triple)
    (hz : z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2) {C : ℝ}
    (hc : let a := grid γ (scale L K k) h
          |((a.1+a.2.1+a.2.2 : ℤ):ℝ)| ≤ C * scale L K k) :
    (M.fitChart Z W first hL K m₀ γ k z h).HorizontalBound (1+C) := by
  intro x hx
  let t := scale L K k
  let a := grid γ t h
  let i := x.val.1-windowStart first a
  let c := a.1+a.2.1+a.2.2
  have ht : 0 < (t:ℝ) := by exact_mod_cast truncationScale_pos hL K k
  have hi : i ∈ Ico (0:ℤ) t := (M.fitChart_slot Z W first hL K m₀ γ k z h x).mp hx
  have hi' : |(i:ℝ)| ≤ t := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact_mod_cast (abs_of_nonneg h₁).trans_le h₂.le
  change |(c:ℝ)| ≤ C*t at hc
  have hx' : |(i:ℝ)/t| ≤ 1+C := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith [abs_nonneg (c:ℝ)]
  have hy' : |((-i-c:ℤ):ℝ)/t| ≤ 1+C := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,Int.cast_sub,Int.cast_neg]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  rw [M.fitChart_normalized _ _ _ _ _ _ _ _ _ _ hz]
  let u := M.scaledRowVertical first a t x.val
  have he : (M.horizontalHom ((if first then M.rowYX else M.rowXY)
        (M.fitHorizontal first a t x.val,u))).toAdd = M.fitHorizontal first a t x.val := by
    cases first
    · exact congrArg Prod.fst (M.rowXY.symm_apply_apply _)
    · exact congrArg Prod.fst (M.rowYX.symm_apply_apply _)
  have hb : |(M.fitHorizontal first a t x.val).1| ≤ 1+C ∧
      |(M.fitHorizontal first a t x.val).2| ≤ 1+C := by
    cases first
    · exact ⟨hy',hx'⟩
    · exact ⟨hx',hy'⟩
  rw [← he] at hb
  exact hb

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

theorem fitOriginSlot {B j : ℕ} (hB : 0 < B) (i : Fin (2^j)) {x : ℝ}
    (hx : x ∈ verticalCellInterval B (2^j) i) : originSlot B j x = i := by
  have h := signCellIndex_eq (show 0 < (2:ℕ)^j by positivity)
    ((verticalCellInterval_iff hB i x).mp hx)
  have he : (x + B) / (2 * (B:ℝ) / 2^j) = (x + B) / (2 * B) * ((2^j : ℕ):ℝ) := by
    push_cast
    field_simp
  rw [originSlot,he]
  exact congrArg (Fin.ofNat (2^j)) h |>.trans (by rw [Fin.ofNat_eq_cast,Fin.cast_val_eq_self])

theorem fitHorizontalSlot {t j : ℕ} (ht : 0 < t) (x c u : ℤ) (i : Fin (2^j))
    (hx : ((x-(c+u*t):ℤ):ℝ)/t ∈ signCell (2^j) i) :
    Fin.ofNat (2^j) (⌊((x:ℝ)-c)/t * 2^j⌋ % ((2:ℤ)^j)).toNat = i := by
  let v := ((x-(c+u*t):ℤ):ℝ)/t
  have hv : 0 ≤ v := (signCell_subset i.isLt hx).1
  have he : ((x:ℝ)-c)/t * 2^j = v * ((2^j:ℕ):ℝ) + ((u*(2:ℤ)^j:ℤ):ℝ) := by
    unfold v
    push_cast
    field_simp
    ring
  have h : ⌊v * ((2^j:ℕ):ℝ)⌋₊ = i.val := signCellIndex_eq (by positivity) hx
  have hi : (i.val:ℤ) < (2:ℤ)^j := by exact_mod_cast i.isLt
  rw [he,Int.floor_add_intCast,Int.add_mul_emod_self_right,
    ← Int.natCast_floor_eq_floor (by positivity),h,Int.emod_eq_of_lt (by positivity) hi,
    Int.toNat_natCast,Fin.ofNat_eq_cast,Fin.cast_val_eq_self]

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance principalLabelsIndex : Fintype M.Index := M.finiteIndex
variable {L : ℕ} {α : Type*}
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (hL : 2 ≤ L) (K m₀ : ℕ) (γ : Origins)

omit [M.AxisLaws] in
theorem fitChart_mem_cell {B J t : ℕ} (hB : 0 < B) (hJ : 0 < J) (ht : 0 < t)
    (a : Origins) (ξ : M.CutoffVertical) {x : M.IncidenceRow}
    (hx : x ∈ M.translatedRows B first a t ξ) :
    M.gridPoint first a t ξ x ∈ M.incidenceCell B J (M.gridCell B J hJ first a t ξ x) := by
  obtain ⟨hi,hv⟩ := (M.mem_translatedRows B first a ht ξ x).mp hx
  have h : M.gridPoint first a t ξ x ∈ M.incidenceWindowSet B := by
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    refine ⟨⟨div_nonneg (by exact_mod_cast hi) (by positivity),?_⟩,hv⟩
    change ((x.1-windowStart first a:ℤ):ℝ)/(t:ℝ) < 1
    rw [div_lt_one (by positivity : 0 < (t:ℝ))]
    exact_mod_cast hi'
  have he := (M.incidenceCell_unique hB hJ h).exists
  rw [gridCell,dite_eq_left he]
  exact he.choose_spec

theorem fitChart_code {B : ℕ} (hB : 0 < B) (k j : ℕ) (z : ℤ) (h : Triple)
    (hz : z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2) (ξ : M.CutoffVertical)
    (x : W) (hx : x.val ∈ M.translatedRows B first (grid γ (scale L K k) h)
      (scale L K k) ξ) :
    (M.fitChart Z W first hL K m₀ γ k z h).code B j ξ x =
      M.gridCell B (2^j) (by positivity) first (grid γ (scale L K k) h) (scale L K k) ξ x.val := by
  have ht := truncationScale_pos hL K k
  have hc := M.fitChart_mem_cell first hB (show 0 < (2:ℕ)^j by positivity) ht _ ξ hx
  let i := M.gridCell B (2^j) (by positivity) first (grid γ (scale L K k) h)
    (scale L K k) ξ x.val
  apply Prod.ext
  · have hi : ((x.val.1-windowStart first (grid γ (scale L K k) h):ℤ):ℝ) /
        scale L K k ∈ signCell (2^j) i.1 := hc.1
    rw [fitSlot_start] at hi
    change Fin.ofNat (2^j) (⌊((x.val.1:ℝ)-windowStart first γ)/scale L K k *
      2^(j+m₀-m₀)⌋ % ((2:ℤ)^j)).toNat = i.1
    rw [Nat.add_sub_cancel]
    exact fitHorizontalSlot ht _ _ _ _ hi
  · funext l
    change originSlot B j ((M.fitChart Z W first hL K m₀ γ k z h).vertical x ξ l) = i.2 l
    rw [M.fitChart_vertical _ _ _ _ _ _ _ _ _ _ hz]
    exact fitOriginSlot hB _ (hc.2 l (Set.mem_univ _))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

variable {L K last : ℕ} {γ : Origins} {R : Finset Triple}

def fitTestIndices (L K : ℕ) (γ : Origins) (R : Finset Triple) (k : ℕ) (z : ℤ) :=
  R.filter fun h => h.1 = k ∧ z ∈ shiftedTestColumn L K γ.2.2 k h.2.2.2

theorem fitTestIndices_slot (hL : 2 ≤ L) (q : ℕ → ℤ)
    (hq : ∀ h ∈ R, h.2.1+h.2.2.1+h.2.2.2 = q h.1) (first : Bool) (k : ℕ) (z : ℤ) :
    Function.Injective (fun i : fitTestIndices L K γ R k z => fitSlot first i.val) := by
  rintro ⟨⟨i,x,y,c⟩,hi⟩ ⟨⟨j,u,v,b⟩,hj⟩ he
  obtain ⟨hi,hi',hc⟩ := mem_filter.mp hi
  obtain ⟨hj,hj',hb⟩ := mem_filter.mp hj
  have hh := mem_tileInterval_iff (truncationScale_pos hL K k) (z-γ.2.2)
  have hz : c = b := ((hh _).mp (mem_shiftedTestColumn.mp hc)).symm.trans
    ((hh _).mp (mem_shiftedTestColumn.mp hb))
  have hp := hq _ hi
  have hp' := hq _ hj
  simp only at hi' hj' hp hp'
  subst i j c
  apply Subtype.ext
  cases first <;> simp [fitSlot] at he ⊢ <;> omega

namespace GradedModel
variable {d : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance principalTargetsIndex : Fintype M.Index := M.finiteIndex

/-- Fixed hypotheses for the translated test windows. The horizontal offset
remains bounded and every interval has at most one partner on the plane. -/
structure FitTests (L K : ℕ) (γ : Origins) (R : Finset Triple) (last : ℕ) (C : ℝ) where
  hL : 2 ≤ L
  he : 2 ∣ L
  hl : last ≤ K
  levels : ∀ h ∈ R, h.1 ≤ last
  q : ℕ → ℤ
  plane : ∀ h ∈ R, h.2.1+h.2.2.1+h.2.2.2 = q h.1
  horizontal : ∀ h ∈ R, let a := grid γ (scale L K h.1) h
    |((a.1+a.2.1+a.2.2 : ℤ):ℝ)| ≤ C * scale L K h.1

namespace FitTests
variable {C : ℝ} (T : FitTests L K γ R last C) {α : Type*}
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) {A : ℝ} (hA : 1+C ≤ A) (B : ℕ)

def family (k : ℕ) (z : ℤ) :
    (M.fitScheme Z W first T.hL K m₀ γ z).TargetFamily k A B (fitTestIndices L K γ R k z) :=
  HistoryScheme.allGoodTargets B
    (fun i => M.fitChart Z W first T.hL K m₀ γ k z i.val)
    (fitTestIndices_slot T.hL T.q T.plane first k z) (by
      intro i x hx
      obtain ⟨hi,hk,hz⟩ := mem_filter.mp i.property
      have hc := T.horizontal _ hi
      rw [hk] at hc
      have hb := M.fitChart_horizontal Z W first T.hL K m₀ γ k z i.val hz hc x hx
      exact ⟨hb.1.trans hA,hb.2.trans hA⟩)

def columns (L K : ℕ) (γ : Origins) (R : Finset Triple) :=
  R.biUnion fun h => shiftedTestColumn L K γ.2.2 h.1 h.2.2.2

def ambient (L K : ℕ) (γ : Origins) (R : Finset Triple) :=
  fitColumns L K γ.2.2 (columns L K γ R)

theorem subset_ambient (hL : 2 ≤ L) {h : Triple} (hh : h ∈ R) :
    shiftedTestColumn L K γ.2.2 h.1 h.2.2.2 ⊆ ambient L K γ R :=
  fun _ hz => subset_fitColumns hL K γ.2.2 _ (mem_biUnion.mpr ⟨h,hh,hz⟩)

def targets (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1)) :
    (M.gridForFit Z W first T.hL K m₀ γ (columns L K γ R) T.hl T.he hs).Targets A B
      (fun k (z : ambient L K γ R) => ↥(fitTestIndices L K γ R k z.val)) where
  family k z := T.family Z W first m₀ hA B k z.val
  depth := fun _ _ => rfl
  coherent := fun _ hk z _ => M.fitScheme_coherent Z W first T.hL K m₀ γ z (hk.trans T.hl)
  separated := fun k _ z _ =>
    (M.fitScheme Z W first T.hL K m₀ γ z).separated_integral
      ⟨Subtype.val,Subtype.val_injective⟩ (fun _ => rfl) k

end FitTests

variable (M) in
def fitSelectionRadius (B m₀ : ℕ) (C : ℝ) : ℝ :=
  M.gaugeConstant * (M.gaugeConstant * (M.gaugeConstant*(1+2^m₀) +
    2*M.gaugeConstant*2^m₀) + M.translatedRadius B C)

variable {C : ℝ} (T : FitTests L K γ R last C) {α : Type*}
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) {B : ℕ}

theorem FitTests.common {k : ℕ} {z : ℤ}
    (i : fitTestIndices L K γ R k z) (hB : 0 < B) (ξ : M.CutoffVertical)
    (f : List α)
    (hf : let t := scale L K k
          let a := grid γ t i.val
          ∀ p : M.Point ℤ,
            M.gaugeDist (M.latticeReal p) (M.translatedCenter a t ξ) ≤
              M.fitSelectionRadius B m₀ C * t →
            Z.physical k (M.digitAddress (Z.level k) p) = f) :
    (M.fitScheme Z W first T.hL K m₀ γ z).Good k
      ((M.fitChart Z W first T.hL K m₀ γ k z i.val).target B ξ) f := by
  obtain ⟨hi,hk,hz⟩ := mem_filter.mp i.property
  have hc := T.horizontal _ hi
  rw [hk] at hc
  rw [M.fitChart_target _ _ _ _ _ _ _ _ _ _ _ hz]
  intro x hx p _ hp
  rw [M.fitChart_endpoint _ _ _ _ _ _ _ _ _ _ hz] at hp
  change M.gaugeDist _ (M.historyPoint first _ (M.historyRealRow x.val)) ≤ _ at hp
  rw [M.historyPoint_integral] at hp
  let t := scale L K k
  let a := grid γ t i.val
  let q := M.matrixPoint (if first then ProductTileSide.P else .S) (x.val,a.2.2)
  have ht : 0 < t := truncationScale_pos T.hL K k
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  obtain ⟨hr,hu⟩ := (M.mem_translatedRows B first a ht ξ x.val).mp (mem_filter.mp hx).2
  have hq : M.gaugeDist q (M.translatedCenter a t ξ) ≤ M.translatedRadius B C*t := by
    unfold q
    rw [gaugeDist,M.translatedBranch a ht]
    refine (M.gauge_mul _ _).trans ?_
    rw [M.gauge_dilate (by positivity : 0 < (t:ℝ))]
    refine (mul_le_mul_of_nonneg_left (add_le_add (M.quarticBase_bound hr hc _)
      (mul_le_mul_of_nonneg_left (M.quarticCube_gauge hB hu) (by positivity))) hG).trans_eq ?_
    unfold translatedRadius
    ring
  refine hf p ((M.gaugeDist_triangle _ q _).trans ?_)
  rw [fitSelectionRadius,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hp hq) hG

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

variable {I Ω : Type*} [Fintype I] [MeasureSpace Ω]

theorem normalized_gain_integral {m : ℝ} (hm : 0 < m) (t d : ℕ)
    (f : Ω → ℝ) (g : I → Ω → ℝ) (hg : ∀ i, Measurable (g i))
    (hg' : ∀ i ξ, 0 ≤ g i ξ) (h : ∀ ξ, (m*(t:ℝ)^d)*f ξ ≤ ∑ i, g i ξ) :
    (t:ℝ≥0∞)^d * (∫⁻ ξ, ENNReal.ofReal (f ξ)) ≤
      ENNReal.ofReal m⁻¹ * ∑ i, ∫⁻ ξ, ENNReal.ofReal (g i ξ) := by
  have ht : (t:ℝ≥0∞)^d ≠ ⊤ := by finiteness
  rw [← lintegral_finsetSum _ (fun i _ => (hg i).ennreal_ofReal),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ht]
  refine lintegral_mono fun ξ => ?_
  have he : (t:ℝ)^d * f ξ ≤ m⁻¹ * ∑ i, g i ξ := by
    rw [le_inv_mul_iff₀ hm,← mul_assoc]
    exact h ξ
  have he' := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hg' i ξ)] at he'
  exact he'

theorem sum_restricted_gain {H R : Finset Triple} (hs : H ⊆ R)
    (g : H → Ω → ℝ) :
    (∑ h ∈ R, ∫⁻ ξ, ENNReal.ofReal (if hh : h ∈ H then g ⟨h,hh⟩ ξ else 0)) =
      ∑ i : H, ∫⁻ ξ, ENNReal.ofReal (g i ξ) := by
  let f (h : Triple) := ∫⁻ ξ, ENNReal.ofReal (if hh : h ∈ H then g ⟨h,hh⟩ ξ else 0)
  have h₀ (h) (_ : h ∈ R) (hh : h ∉ H) : f h = 0 := by simp [f,hh]
  change (∑ h ∈ R, f h) = _
  rw [← sum_subset hs h₀]
  refine Eq.trans (sum_subtype (F := inferInstanceAs (Fintype ↥H)) H (fun _ => Iff.rfl) f) ?_
  exact sum_congr rfl fun i _ => by simp [f,i.property]

theorem sum_charge_extend {Y U : Finset ℤ} (hy : Y ⊆ U) (f g : ℤ → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hfg : ∀ z ∈ Y, f z = g z) :
    ∑ z ∈ Y, f z ≤ ∑ z : U, g z.val := by
  refine (sum_congr rfl hfg).trans_le ?_
  refine (sum_le_sum_of_subset_of_nonneg hy (fun z _ _ => hg z)).trans_eq ?_
  exact sum_subtype U (fun _ => Iff.rfl) _

theorem charge_by_level {R : Finset Triple} {last : ℕ} (hr : ∀ h ∈ R, h.1 ≤ last)
    (c : ℝ≥0∞) (f : ℕ → I → Triple → ℝ≥0∞) (g : ℕ → I → ℝ≥0∞)
    (he : ∀ k i, c * ∑ h ∈ R.filter (fun h => h.1 = k), f k i h = g k i) :
    (∑ h ∈ R, c * ∑ i, f h.1 i h) =
      ∑ k ∈ range (last+1), ∑ _ : Unit, ∑ i, g k i := by
  rw [← sum_fiberwise_of_maps_to (s := R) (g := Prod.fst) (t := range (last+1))
    (fun h hh => mem_range.mpr (Nat.lt_succ_of_le (hr h hh)))]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_unique,← mul_sum,sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← he]
  exact congrArg (c * ·) (sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2])

namespace GradedModel
variable {d L K last : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ} {α V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

local instance principalChargeIndex : Fintype M.Index := M.finiteIndex

/-- The chart code does not depend on which column in the interval is used. -/
def referenceCode {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
    (L K : ℕ) (γ : Origins) (first : Bool) (B j : ℕ) (h : Triple) (ξ : M.CutoffVertical)
    (x : M.IncidenceRow) : M.CellIndex (2^j) :=
  let t := scale L K h.1
  (Fin.ofNat (2^j) (⌊((x.1:ℝ)-windowStart first γ)/t * 2^j⌋ % ((2:ℤ)^j)).toNat,
    fun i => originSlot B j (M.windowVertical first (grid γ t h) t ξ x i))

theorem fitChart_ref {α : Type*} (Z : M.ChangeLists α)
    (W : Finset M.IncidenceRow) (first : Bool) (hL : 2 ≤ L) (K m₀ : ℕ) (γ : Origins)
    (B j : ℕ) (z : ℤ) (h : Triple) (hz : z ∈ shiftedTestColumn L K γ.2.2 h.1 h.2.2.2)
    (ξ : M.CutoffVertical) (x : W) :
    (M.fitChart Z W first hL K m₀ γ h.1 z h).code B j ξ x =
      M.referenceCode L K γ first B j h ξ x.val := by
  rw [HistoryScheme.OriginChart.code, M.fitChart_vertical _ _ _ _ _ _ _ _ _ _ hz]
  change (Fin.ofNat (2^j) (⌊((x.val.1:ℝ)-windowStart first γ)/scale L K h.1 *
      2^(j+m₀-m₀)⌋ % ((2:ℤ)^j)).toNat,_) = _
  rw [Nat.add_sub_cancel]
  rfl

namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) (hA : 1+C ≤ A) (B : ℕ)
    (u : ℤ → ℕ → List α → FrozenFit W V) (j : ℕ)

def charge (k : ℕ) (z : ℤ) (h : Triple) (ξ : M.CutoffVertical) :=
  if hi : h ∈ fitTestIndices L K γ R k z then
    (T.family Z W first m₀ hA B k z).gain (u z) j ⟨h,hi⟩ ξ else 0

theorem charge_nonneg (k : ℕ) (z : ℤ) (h : Triple) (ξ : M.CutoffVertical) :
    0 ≤ T.charge Z W first m₀ hA B u j k z h ξ := by
  rw [charge]
  split
  · exact HistoryScheme.TargetFamily.gain_nonneg _ _ _ _ _
  · exact le_rfl

theorem charge_measurable (k : ℕ) (z : ℤ) (h : Triple) :
    Measurable (T.charge Z W first m₀ hA B u j k z h) := by
  unfold charge
  by_cases hh : h ∈ fitTestIndices L K γ R k z
  · simp only [dite_eq_left hh]
    exact HistoryScheme.TargetFamily.measurable_gain _ _ _ _
  · simp only [dite_eq_right hh]
    exact measurable_const

theorem sum_charge (k : ℕ) (z : ℤ) :
    ENNReal.ofReal (((2*(B:ℝ))^Nat.card M.verticalIndices)⁻¹) *
      (∑ h ∈ R.filter (fun h => h.1 = k), ∫⁻ ξ,
        ENNReal.ofReal (T.charge Z W first m₀ hA B u j k z h ξ)) =
      (T.family Z W first m₀ hA B k z).integral (u z) j := by
  let H := fitTestIndices L K γ R k z
  have hs : H ⊆ R.filter (fun h => h.1 = k) := fun _ hh => by
    obtain ⟨hh,hk,_⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hh,hk⟩
  simp only [HistoryScheme.TargetFamily.integral]
  rw [
    Subsingleton.elim (Fintype.ofFinite M.verticalIndices) (inferInstance : Fintype M.verticalIndices)]
  exact congrArg (ENNReal.ofReal (((2*(B:ℝ))^Nat.card M.verticalIndices)⁻¹) * ·)
    (sum_restricted_gain hs ((T.family Z W first m₀ hA B k z).gain (u z) j))

theorem total_charge (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1)) :
    (∑ h ∈ R, ENNReal.ofReal (((2*(B:ℝ))^Nat.card M.verticalIndices)⁻¹) *
      ∑ z : ambient L K γ R, ∫⁻ ξ,
        ENNReal.ofReal (T.charge Z W first m₀ hA B u j h.1 z.val h ξ)) =
      (T.targets Z W first m₀ hA B hs).total (fun (_ : Unit) z => u z.val) j := by
  exact charge_by_level T.levels (ENNReal.ofReal (((2*(B:ℝ))^Nat.card M.verticalIndices)⁻¹))
    (fun k (z : ambient L K γ R) h => ∫⁻ ξ, ENNReal.ofReal
      (T.charge Z W first m₀ hA B u j k z.val h ξ))
    (fun k z => (T.family Z W first m₀ hA B k z.val).integral (u z.val) j)
    (fun k z => T.sum_charge Z W first m₀ hA B u j k z.val)

end FitTests

namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists α) (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) (hA : 1+C ≤ A) {B : ℕ}
    (u : ℤ → ℕ → List α → FrozenFit W V) (j : ℕ)

theorem charge_eq (hB : 0 < B) (h : Triple) (hh : h ∈ R) (ξ : M.CutoffVertical) (f : List α)
    (hx : M.fittedRows B L K γ first h ξ ⊆ W)
    (hf : let t := scale L K h.1
          let a := grid γ t h
          ∀ p : M.Point ℤ,
            M.gaugeDist (M.latticeReal p) (M.translatedCenter a t ξ) ≤
              M.fitSelectionRadius B m₀ C * t →
            Z.physical h.1 (M.digitAddress (Z.level h.1) p) = f)
    (z : shiftedTestColumn L K γ.2.2 h.1 h.2.2.2) :
    T.charge Z W first m₀ hA B u j h.1 z.val h ξ =
      (u z.val h.1 f).targetGain (M.subRows W (M.fittedRows B L K γ first h ξ))
        (fun x : W => M.referenceCode L K γ first B j h ξ x.val) := by
  let i : fitTestIndices L K γ R h.1 z.val := ⟨h,mem_filter.mpr ⟨hh,rfl,z.property⟩⟩
  let F := T.family Z W first m₀ hA B h.1 z.val
  let D := (F.chart i).target B ξ
  have hc : D = M.subRows W (M.fittedRows B L K γ first h ξ) :=
    M.fitChart_target Z W first T.hL K m₀ γ B h.1 z.val h z.property ξ
  have hd : D.Nonempty := by
    have ht := truncationScale_pos T.hL K h.1
    have hX : 0 < (M.fittedRows B L K γ first h ξ).card := by
      apply Nat.cast_pos (α := ℝ) |>.mp
      rw [fittedRows,quarticRows,M.translatedRows_card]
      have hm := M.incidenceCubeMass_pos hB
      positivity
    obtain ⟨x,hx'⟩ := card_pos.mp hX
    rw [hc]
    exact ⟨⟨x,hx hx'⟩,mem_filter.mpr ⟨mem_univ _,hx'⟩⟩
  have hg := T.common Z W first m₀ i hB ξ f hf
  have hr : ξ ∈ F.retain i := ⟨hd,_,hg⟩
  have hs : F.select i D = f := HistoryScheme.Good.unique (F.good i ξ hr) hg hd
  rw [charge,dite_eq_left i.property]
  change F.gain (u z.val) j i ξ = _
  simp only [HistoryScheme.TargetFamily.gain,Set.indicator_of_mem hr]
  rw [
    Subsingleton.elim (Fintype.ofFinite M.verticalIndices) (inferInstance : Fintype M.verticalIndices)]
  have hcode : (F.chart i).code B j ξ = fun x : W =>
      M.referenceCode L K γ first B j h ξ x.val :=
    funext (M.fitChart_ref Z W first T.hL K m₀ γ B j z.val h z.property ξ)
  rw [hs]
  exact congrArg₂ (fun X (a : W → M.CellIndex (2^j)) => (u z.val h.1 f).targetGain X a)
    hc hcode

omit [M.AxisLaws] in
theorem row_mass (h : Triple) (ξ : M.CutoffVertical) (B : ℕ) :
    (2*(B:ℝ))^Nat.card M.verticalIndices * (scale L K h.1:ℝ)^M.homogeneousDimension =
      (Fintype.card (M.fittedRows B L K γ first h ξ):ℝ) *
        Fintype.card (shiftedTestColumn L K γ.2.2 h.1 h.2.2.2) := by
  have hm : M.incidenceCubeMass B = (2*(B:ℝ))^Nat.card M.verticalIndices := by
    simp only [incidenceCubeMass,Measure.real,M.incidenceCube_volume,← Nat.card_eq_fintype_card,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*(B:ℝ))^Nat.card M.verticalIndices)]
  have ht := M.translated_product_card first B (grid γ (scale L K h.1) h) (scale L K h.1) ξ
  rw [card_product,card_map,card_univ,Fintype.card_fin,Nat.cast_mul,hm] at ht
  rw [Fintype.card_coe,Fintype.card_coe,shiftedTestColumn,card_map,parentColumn,tileInterval_card]
  exact ht.symm

theorem charge_window (hB : 0 < B) (h : Triple) (hh : h ∈ R) (ξ : M.CutoffVertical) (f : List α)
    (hx : M.fittedRows B L K γ first h ξ ⊆ W)
    (hf : let t := scale L K h.1
          let a := grid γ t h
          ∀ p : M.Point ℤ,
            M.gaugeDist (M.latticeReal p) (M.translatedCenter a t ξ) ≤
              M.fitSelectionRadius B m₀ C * t →
            Z.physical h.1 (M.digitAddress (Z.level h.1) p) = f)
    (f₀ : ℝ)
    (hf₀ : let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
          let X := M.fittedRows B L K γ first h ξ
          ∀ c : W → M.CellIndex (2^j), (∀ x : X, c ⟨x.val,hx x.property⟩ =
            M.gridCell B (2^j) (by positivity) first (grid γ (scale L K h.1) h)
              (scale L K h.1) ξ x.val) →
          ((Fintype.card X:ℝ)*Fintype.card Y) * f₀ ≤
            ∑ z ∈ Y, (u z h.1 f).targetGain (M.subRows W X) c) :
    ((2*(B:ℝ))^Nat.card M.verticalIndices * (scale L K h.1:ℝ)^M.homogeneousDimension) * f₀ ≤
      ∑ z : ambient L K γ R, T.charge Z W first m₀ hA B u j h.1 z.val h ξ := by
  let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  have ht := truncationScale_pos T.hL K h.1
  have hy : 0 < Y.card := by
    unfold Y
    rw [shiftedTestColumn,card_map,parentColumn,tileInterval_card]
    exact ht
  obtain ⟨y,hy⟩ := card_pos.mp hy
  let c (x : W) := M.referenceCode L K γ first B j h ξ x.val
  rw [row_mass first h ξ B]
  have hc := hf₀ c (fun x =>
    (M.fitChart_ref Z W first T.hL K m₀ γ B j y h hy ξ ⟨x.val,hx x.property⟩).symm.trans
      (M.fitChart_code Z W first T.hL K m₀ γ hB h.1 j y h hy ξ ⟨x.val,hx x.property⟩ x.property))
  refine hc.trans (sum_charge_extend (subset_ambient T.hL hh) _
    (fun z => T.charge Z W first m₀ hA B u j h.1 z h ξ)
    (fun z => T.charge_nonneg Z W first m₀ hA B u j h.1 z h ξ) ?_)
  intro z hz
  exact (T.charge_eq Z W first m₀ hA u j hB h hh ξ f hx hf ⟨z,hz⟩).symm

end FitTests
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

namespace GradedModel
variable {d L K last r : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

local instance principalGainsIndex : Fintype M.Index := M.finiteIndex

namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) {B : ℕ}
    (G : M.GridSelection L K r γ)

/-- The lists are read on whole physical cells in the prescribed enlargement. -/
structure Common (R : Finset Triple) (B : ℕ) (C : ℝ) : Prop where
  rows : ∀ h ∈ R, ∀ ξ, G.good h ξ → M.fittedRows B L K γ first h ξ ⊆ W
  physical : ∀ h ∈ R, ∀ ξ, G.good h ξ →
    let t := scale L K h.1
    let a := grid γ t h
    ∀ p : M.Point ℤ,
      M.gaugeDist (M.latticeReal p) (M.translatedCenter a t ξ) ≤
        M.fitSelectionRadius B m₀ C * t →
      Z.physical h.1 (M.digitAddress (Z.level h.1) p) = G.A h ξ

theorem gridGain_bound (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (u : ℤ → ℕ → M.BandList → FrozenFit W V) (j : ℕ)
    (f : Triple → M.CutoffVertical → ℝ)
    (hf : ∀ h, ∀ hh : h ∈ R, ∀ ξ, ∀ hg : G.good h ξ,
          let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
          let X := M.fittedRows B L K γ first h ξ
          ∀ c : W → M.CellIndex (2^j),
            (∀ x : X, c ⟨x.val,hc.rows h hh ξ hg x.property⟩ =
              M.gridCell B (2^j) (by positivity) first (grid γ (scale L K h.1) h)
                (scale L K h.1) ξ x.val) →
            ((Fintype.card X:ℝ)*Fintype.card Y) * f h ξ ≤
              ∑ z ∈ Y, (u z h.1 (G.A h ξ)).targetGain (M.subRows W X) c) :
    G.fullCost R f ≤
      (T.targets Z W first m₀ hA B hs).total (fun (_ : Unit) z => u z.val) j := by
  rw [GridSelection.fullCost,← T.total_charge Z W first m₀ hA B u j hs]
  refine sum_le_sum fun h hh => normalized_gain_integral (by positivity)
    (scale L K h.1) M.homogeneousDimension _ _
    (fun z => T.charge_measurable Z W first m₀ hA B u j h.1 z.val h)
    (fun z => T.charge_nonneg Z W first m₀ hA B u j h.1 z.val h) ?_
  intro ξ
  split
  · next hg =>
    exact T.charge_window Z W first m₀ hA u j hB h hh ξ (G.A h ξ)
      (hc.rows h hh ξ hg) (hc.physical h hh ξ hg) _ (hf h hh ξ hg)
  · rw [mul_zero]
    exact sum_nonneg fun z _ => T.charge_nonneg Z W first m₀ hA B u j h.1 z.val h ξ

end FitTests
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
attribute [local instance high] rowDecidableEq
namespace GradedModel

variable {d L K N ℓ r B : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    {H : ℕ → M.TestEntry} {A b A' b' : ℝ} {γ : Origins} {R : Finset Triple}

namespace ListResult
variable (U : M.ListResult ℓ K N H A b) (V : M.ListResult ℓ K N H A' b')
    (W : Finset M.IncidenceRow) (m₀ : ℕ) (G : M.GridSelection L K r γ)

omit [M.AxisLaws] in
theorem fit_common {C R₀ : ℝ} (hR : ∀ h ∈ R, h.1 ≤ K)
    (hnear : M.fitSelectionRadius B m₀ C ≤ R₀)
    (hrows : ∀ h ∈ R, ∀ ξ, G.good h ξ → ∀ first, M.fittedRows B L K γ first h ξ ⊆ W)
    (hag : ∀ h ∈ R, ∀ ξ, G.good h ξ →
      let t := scale L K h.1
      let c := M.translatedCenter (grid γ t h) t ξ
      ∀ e : M.Point ℤ, M.gaugeDist (M.latticeReal e) c ≤ R₀*t →
        U.difference V (h.1+1) e = G.A h ξ ∧ U.difference V h.1 e = G.A h ξ) :
    ∀ first, FitTests.Common (U.changeLists V) W first m₀ G R B C := by
  intro first
  refine ⟨fun h hh ξ hg => hrows h hh ξ hg first,?_⟩
  intro h hh ξ hg t a p hp
  rw [U.changeLists_apply V (hR h hh)]
  exact (hag h hh ξ hg p (hp.trans (mul_le_mul_of_nonneg_right hnear (by positivity)))).1

end ListResult
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

theorem principalColumn_row (X : Finset M.IncidenceRow) (Z : Finset ℤ) (P : M.EntryKernel)
    (z : Z) : principalColumn (rowOperator X Z X.card P) z = listColumn P X z.val := by
  ext x
  have hx : 0 < X.card := card_pos.mpr ⟨_,x.property⟩
  have hz : 0 < Z.card := card_pos.mpr ⟨_,z.property⟩
  rw [principalColumn,rowOperator,weightedKernelMatrix_const,Fintype.card_coe,Fintype.card_coe,
    Real.sqrt_inv,Real.sqrt_inv,← mul_inv,← Real.sqrt_mul (by positivity)]
  let s := Real.sqrt ((X.card:ℝ)*Z.card)
  have hs : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < s by unfold s; positivity).ne'
  change (s:ℂ)*(((s⁻¹:ℝ):ℂ) * P (x.val,z.val)) = P (x.val,z.val)
  rw [Complex.ofReal_inv,mul_inv_cancel_left₀ hs]

theorem row_column_lower (hB : 0 < B) (first : Bool) (a : Origins)
    (ξ : M.CutoffVertical) (Z : Finset ℤ) (hz : Z.card = t) :
    (t:ℝ)^M.homogeneousDimension ≤
      (Fintype.card (M.translatedRows B first a t ξ):ℝ)*Fintype.card Z := by
  have he := M.translatedRows_card B first a 1 ξ
  rw [Nat.cast_one,one_pow,mul_one] at he
  have hp : 0 < (M.translatedRows B first a 1 ξ).card :=
    Nat.cast_pos (α := ℝ) |>.mp (he.trans_gt (M.incidenceCubeMass_pos hB))
  have hh : 1 ≤ M.incidenceCubeMass B := by rw [← he]; exact_mod_cast hp
  have hc := M.translated_product_card first B a t ξ
  rw [card_product,card_map,card_univ,Fintype.card_fin,Nat.cast_mul] at hc
  rw [Fintype.card_coe,Fintype.card_coe,hz,hc]
  exact le_mul_of_one_le_left (by positivity) hh

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

namespace FrozenFit

variable {X Y C V : Type} [Fintype X] [Fintype Y] [Fintype C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (e : Y ↪ X) (D : Finset X) (hd : D = univ.map e) (u : FrozenFit X V) (v : FrozenFit Y V)

include hd

set_option maxHeartbeats 1100000 in
/-- Restricting a design, its data and weights to the support of the
weights preserves every penalized objective, hence the optimum. -/
theorem value_embed (hF : ∀ b, ∀ x : Y, u.design b (e x) = v.design b x)
    (hη : u.penalty = v.penalty) (ha : ∀ x : Y, u.data (e x) = v.data x)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hoff : ∀ x ∉ D, μ x = 0)
    (hon : ∀ x : Y, μ (e x) = ν x) :
    u.value μ = v.value ν := by
  have hν (x : Y) : 0 ≤ ν x := by rw [← hon]; exact hμ _
  let P (b : V) (x : X) := μ x * (2*(star (u.data x)*u.design b x).re -
    ‖u.design b x‖^2 - u.penalty*‖b‖^2)
  let Q (b : V) (x : Y) := ν x * (2*(star (v.data x)*v.design b x).re -
    ‖v.design b x‖^2 - v.penalty*‖b‖^2)
  have he (b : V) : (∑ x, P b x) = ∑ x, Q b x := by
    rw [← sum_subset (subset_univ D) (fun x _ hx => show P b x = 0 by simp [P,hoff x hx]),
      hd,sum_map]
    exact sum_congr rfl fun x _ => by simp only [P,Q,hon x,ha x,hF b x,hη]
  obtain ⟨⟨b,hb⟩,h₁⟩ := fit_operator μ hμ u.design u.penalty_nonneg u.data
  obtain ⟨⟨c,hc⟩,h₂⟩ := fit_operator ν hν v.design v.penalty_nonneg v.data
  exact le_antisymm (hb.symm.trans_le ((he b).trans_le (h₂ b)))
    (hc.symm.trans_le ((he c).symm.trans_le (h₁ c)))

set_option maxHeartbeats 1100000 in
theorem targetGain_embed (hF : ∀ b, ∀ x : Y, u.design b (e x) = v.design b x)
    (hη : u.penalty = v.penalty) (ha : ∀ x : Y, u.data (e x) = v.data x)
    (c : X → C) : u.targetGain D c = v.targetGain univ (fun x => c (e x)) := by
  unfold targetGain parts fitPartitionEnergy
  refine congrArg₂ (· - ·) (sum_congr rfl fun l _ => ?_)
    (value_embed e D hd u v hF hη ha _ _ (counting_nonneg D)
      (fun x hx => by simp [counting,hx]) (fun x => by simp [counting,hd]))
  exact value_embed e D hd u v hF hη ha _ _
    (fitCellWeights_nonneg _ (counting_nonneg D) c l)
    (fun x hx => by simp [fitCellWeights,counting,hx])
    (fun x => by simp [fitCellWeights,counting,hd])

end FrozenFit
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {R K C V : Type} [Fintype R] [Fintype K] [Fintype C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem windowGain_times_card (c : R → C) (F : V →L[ℂ] EuclideanSpace ℂ R)
    {η : ℝ} (hη : 0 ≤ η) (a : K → EuclideanSpace ℂ R) {t : ℝ}
    (ht : 0 < t) (hc : t ≤ (Fintype.card R:ℝ)*Fintype.card K) :
    t * fitWindowGain (fun _ => 1) c F η a ≤
      ∑ z, (FrozenFit.mk F η hη (a z)).targetGain univ c := by
  refine (mul_le_mul_of_nonneg_right hc
    (fitWindowGain_nonneg _ (fun _ => zero_le_one) _ _ hη _)).trans_eq ?_
  rw [fitWindowGain,fitWindowEnergy,fitWindowEnergy,← mul_sub,← sum_sub_distrib,
    ← mul_assoc,mul_inv_cancel₀ (ht.trans_le hc).ne',one_mul]
  refine sum_congr rfl fun z _ => ?_
  let u := FrozenFit.mk F η hη (a z)
  have h : FrozenFit.counting (univ : Finset R) = (fun _ => 1) := by
    funext x
    simp [FrozenFit.counting]
  rw [FrozenFit.targetGain,h,← u.parts_single _ (fun _ => ()) () (fun _ _ => rfl)]
  rfl

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
  {W X : Finset M.IncidenceRow}

attribute [local instance high] rowDecidableEq

theorem frozen_window_bound (hx : X ⊆ W) (c : W → C) (b : X → C)
    (u : K → FrozenFit W V) (F : V →L[ℂ] EuclideanSpace ℂ X)
    {η : ℝ} (hη : 0 ≤ η) (a : K → EuclideanSpace ℂ X)
    (hF : ∀ z v, ∀ x : X, (u z).design v ⟨x.val,hx x.property⟩ = F v x)
    (hp : ∀ z, (u z).penalty = η) (ha : ∀ z, ∀ x : X, (u z).data ⟨x.val,hx x.property⟩ = a z x)
    (hb : ∀ x : X, c ⟨x.val,hx x.property⟩ = b x)
    {t : ℝ} (ht : 0 < t) (hc : t ≤ (Fintype.card X:ℝ)*Fintype.card K) :
    t * fitWindowGain (fun _ => 1) b F η a ≤
      ∑ z, (u z).targetGain (M.subRows W X) c := by
  let e : ↥X ↪ ↥W := ⟨fun x => ⟨x.val,hx x.property⟩,fun x y h => Subtype.ext
    (congrArg (fun w : W => w.val) h)⟩
  have hd : M.subRows W X = univ.map e := by
    ext w
    simp only [subRows,mem_filter,mem_univ,true_and,mem_map]
    exact ⟨fun h => ⟨⟨w.val,h⟩,rfl⟩,fun ⟨x,h⟩ => h ▸ (show (e x).val ∈ X from x.property)⟩
  refine (windowGain_times_card b F hη a ht hc).trans_eq (sum_congr rfl fun z _ => ?_)
  rw [FrozenFit.targetGain_embed e _ hd (u z) (FrozenFit.mk F η hη (a z))
    (hF z) (hp z) (ha z),show (fun x => c (e x)) = b from funext hb]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X Z C I : Type} [Fintype X] [Fintype Z] [Fintype C] [Fintype I]

theorem zeroFit_range (α : X → ℝ) (hα : ∀ x, 0 ≤ α x)
    {F G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X}
    (h : ∀ v, ∃ w, G w = F v) (a : EuclideanSpace ℂ X) :
    fitEnergy α F 0 a ≤ fitEnergy α G 0 a := by
  obtain ⟨⟨v,hv⟩,_⟩ := fit_operator α hα F (le_refl 0) a
  obtain ⟨_,hg⟩ := fit_operator α hα G (le_refl 0) a
  obtain ⟨w,hw⟩ := h v
  refine hv.symm.trans_le ?_
  simpa only [hw,zero_mul] using hg w

theorem zeroWindow_range (c : X → C)
    {F G : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X}
    (h : ∀ v, ∃ w, G w = F v) (h' : ∀ v, ∃ w, F w = G v)
    (a : Z → EuclideanSpace ℂ X) :
    fitWindowGain (fun _ => 1) c F 0 a = fitWindowGain (fun _ => 1) c G 0 a := by
  have he {D : Type} [Fintype D] (l : X → D) :
      fitWindowEnergy (fun _ => 1) l F 0 a = fitWindowEnergy (fun _ => 1) l G 0 a := by
    unfold fitWindowEnergy fitPartitionEnergy
    refine congrArg (_ * ·) (sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_)
    have ha := fitCellWeights_nonneg (fun _ => 1) (fun _ => zero_le_one) l d
    exact le_antisymm (zeroFit_range _ ha h _) (zeroFit_range _ ha h' _)
  rw [fitWindowGain,fitWindowGain,he,he]

theorem fitWindow_repeat [Nonempty Z] (c : X → C)
    (F : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X) (η : ℝ) (a : EuclideanSpace ℂ X) :
    fitWindowGain (fun _ => 1) c F η (fun _ : Unit => a) =
      fitWindowGain (fun _ => 1) c F η (fun _ : Z => a) := by
  have hp : (Fintype.card Z:ℝ) ≠ 0 := by positivity
  simp only [fitWindowGain,fitWindowEnergy,sum_const,card_univ,nsmul_eq_mul,Fintype.card_unit,
    Nat.cast_one,mul_one,one_mul,mul_inv,mul_assoc,inv_mul_cancel_left₀ hp]

theorem TailFrame.column_gain (A : TailFrame X C I) [Nonempty C] (hN : 0 < A.N)
    (χ : X → ℂ) (a : Z → EuclideanSpace ℂ X) :
    fitWindowGain (fun _ => 1) A.c (rowModulation χ ∘L A.F) 0 a =
      fitWindowGain (fun _ => 1) A.c (rowModulation χ ∘L rawDesign A.χ) 0 a := by
  let s := (Real.sqrt ((A.N:ℝ)*Fintype.card C):ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he (v) : A.F v = s⁻¹ • rawDesign A.χ v := by
    ext x
    rw [F,L,constant_synthesis_apply]
    rfl
  refine zeroWindow_range _ ?_ ?_ a
  · intro v
    refine ⟨s⁻¹ • v,?_⟩
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,map_smul]
  · intro v
    refine ⟨s • v,?_⟩
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,(rawDesign A.χ).map_smul,
      inv_smul_smul₀ hs]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X C I K : Type} [Fintype X] [Fintype C] [Fintype I] [Fintype K]

theorem TailFrame.raw_gain_eq (A : TailFrame X C I) [Nonempty C] (hN : 0 < A.N)
    (a : K → EuclideanSpace ℂ X) :
    fitWindowGain (fun _ => 1) A.c A.F 0 a =
      fitWindowGain (fun _ => 1) A.c (rawDesign A.χ) 0 a := by
  have h (F : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X) :
      rowModulation (fun _ : X => 1) ∘L F = F := by
    ext v x
    exact one_mul _
  simpa only [h] using A.column_gain hN (fun _ => 1) a

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
  {W U : Finset M.IncidenceRow}

theorem gramRawColumn_row (U : Finset M.IncidenceRow) (Z : Finset ℤ) (P : M.EntryKernel)
    (f : I → U → ℂ) (i : I) (z : Z) :
    gramRawColumn (rowOperator U Z U.card P) f i z =
      rowModulation (fun x => star (f i x)) (listColumn P U z.val) := by
  rw [← M.principalColumn_row U Z P z]
  ext x
  let s := (Real.sqrt ((Fintype.card U:ℝ)*Fintype.card Z):ℂ)
  let p := rowOperator U Z U.card P x z
  change s * star (f i x) * p = star (f i x) * (s * p)
  rw [mul_assoc,mul_left_comm]

attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 700000

theorem one_raw_gain [Nonempty C] (hx : U ⊆ W) (c : W → C)
    (A : TailFrame U C I) (hN : 0 < A.N)
    (Z : Finset ℤ) (P : M.EntryKernel) (f : K → U → ℂ) (i : K)
    (u : ℤ → FrozenFit W (EuclideanSpace ℂ I))
    (hF : ∀ z ∈ Z, ∀ v, ∀ x : U, (u z).design v ⟨x.val,hx x.property⟩ = rawDesign A.χ v x)
    (hp : ∀ z ∈ Z, (u z).penalty = 0)
    (ha : ∀ z ∈ Z, ∀ x : U, (u z).data ⟨x.val,hx x.property⟩ = star (f i x) * P (x.val,z))
    (hb : ∀ x : U, c ⟨x.val,hx x.property⟩ = A.c x)
    {t : ℝ} (ht : 0 < t) (hc : t ≤ (Fintype.card U:ℝ)*Fintype.card Z) :
    t * fitWindowGain (fun _ => 1) A.c A.F 0
      (gramRawColumn (rowOperator U Z U.card P) f i) ≤
      ∑ z ∈ Z, (u z).targetGain (M.subRows W U) c := by
  rw [A.raw_gain_eq hN,← sum_attach Z]
  refine M.frozen_window_bound hx c A.c (fun z : Z => u z.val)
    (rawDesign A.χ) le_rfl _ (fun z => hF z.val z.property)
      (fun z => hp z.val z.property) ?_ hb ht hc
  intro z x
  rw [M.gramRawColumn_row]
  exact ha z.val z.property x

theorem one_product_gain [Nonempty C] (hx : U ⊆ W) (c : W → C)
    (A : TailFrame U C I) (hN : 0 < A.N)
    (Z : Finset ℤ) (f : K → U → ℂ) (χ : U → ℂ) (p : K × K)
    (u : FrozenFit W (EuclideanSpace ℂ I))
    (hF : ∀ v, ∀ x : U, u.design v ⟨x.val,hx x.property⟩ =
      star (χ x)*rawDesign A.χ v x)
    (hp : u.penalty = 0)
    (ha : ∀ x : U, u.data ⟨x.val,hx x.property⟩ = star (f p.1 x)*f p.2 x)
    (hb : ∀ x : U, c ⟨x.val,hx x.property⟩ = A.c x)
    {t : ℝ} (ht : 0 < t) (hc : t ≤ (Fintype.card U:ℝ)*Fintype.card Z) :
    t * fitWindowGain (fun _ => 1) A.c (rowModulation (fun x => star (χ x)) ∘L A.F) 0
      (fun _ : Unit => WithLp.toLp 2 fun x => star (f p.1 x)*f p.2 x) ≤
      ∑ _z ∈ Z, u.targetGain (M.subRows W U) c := by
  have hz : Nonempty ↥Z := Fintype.card_pos_iff.mp (by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,mul_zero] at hc
    exact ht.not_ge hc)
  rw [A.column_gain hN,fitWindow_repeat (Z := ↥Z)]
  have hs := M.frozen_window_bound hx c A.c (fun _ : Z => u)
    (rowModulation (fun x => star (χ x)) ∘L rawDesign A.χ) le_rfl
    (fun _ : Z => WithLp.toLp 2 fun x => star (f p.1 x)*f p.2 x)
    (fun _ => hF) (fun _ => hp) (fun _ => ha) hb ht hc
  simpa only [sum_const,card_univ,Fintype.card_coe] using hs

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions
attribute [local instance high] rowDecidableEq
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance principalSampleIndex : Fintype M.Index := M.finiteIndex

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {r J : ℕ} [NeZero J] {K : Type} [Fintype K] [Nonempty K]

/-- The rows are indexed by physical coordinates and the columns by the time interval.
The same list and character indices occur on both sides. -/
abbrev principalWindow (B Q N : ℕ) (z : M.Point ℤ)
    (a : X → M.CellIndex J) (b : Y → M.CellIndex J)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow)
    (f g : Fin r → M.IncidenceRow → ℂ)
    (P : Matrix X K ℂ) (S : Matrix Y K ℂ) (Z : Matrix K K ℂ)
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    PrincipalSample (Fin r × M.IncidenceLabel Q) where
  X := X
  Y := Y
  D := M.CellIndex J
  K := K
  N := N
  a := a
  b := b
  f := wholeColumns Q (fun i => f i ∘ x) (M.latticeRowSplit.symm ∘ x)
  g := wholeColumns Q (fun i => g i ∘ y) (M.latticeRowSplit.symm ∘ y)
  P := P
  S := S
  Z := Z
  T := T
  middle := jointMiddle (Fin r) (M.physicalModel z B Q J)

set_option maxHeartbeats 900000 in
theorem principalWindow_valid {B Q N : ℕ} (z : M.Point ℤ)
    (a : X → M.CellIndex J) (b : Y → M.CellIndex J)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow)
    (f g : Fin r → M.IncidenceRow → ℂ)
    (P : Matrix X K ℂ) (S : Matrix Y K ℂ) (Z : Matrix K K ℂ)
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    {θ C H E : ℝ} (hB : M.IsIncidenceRadius B)
    (hH : 0 ≤ H) (hw : ∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ H)
    (hN : 0 < N) (ha : ∀ i, (synthesisFiber a i).card = N)
    (hb : ∀ i, (synthesisFiber b i).card = N)
    (hf : ∀ i w, ‖f i w‖ ≤ 1) (hg : ∀ i w, ‖g i w‖ ≤ 1)
    (hz : ‖Z‖ ≤ 1) (hs : ‖T‖ ≤ C*θ)
    (hm : ‖T - (M.principalWindow B Q N z a b x y f g P S Z T).model‖ ≤ E) :
    let c := Fintype.card (Option M.verticalIndices)
    (M.principalWindow B Q N z a b x y f g P S Z T).Valid r Q c c θ C H E := by
  intro c
  have hj := NeZero.pos J
  let R := M.physicalModel z B Q J
  have hc := M.physicalModel_constant (Q := Q) z hB hj
  refine ⟨hN,ha,hb,hz,?_,?_,hs,?_,hm⟩
  · intro v
    change jointMiddle (Fin r) R _ = 0 ∧ (jointMiddle (Fin r) R).adjoint _ = 0
    rw [jointMiddle_adjoint]
    exact ⟨jointMiddle_constant R (fun w => (hc w).1) v,
      jointMiddle_constant R.adjoint (fun w => (hc w).2) v⟩
  · exact (jointMiddle_norm (Fin r) R).trans
      ((M.physicalModel_bound _ _ _ _).trans (M.cellOperator_bound hB hj hH hw))
  · exact add_le_add (add_le_add le_rfl (jointDesign_norm Q a (M.latticeRowSplit.symm ∘ x)
      (fun i => f i ∘ x) hN ha (fun i w => hf i _)))
      (jointDesign_norm Q b (M.latticeRowSplit.symm ∘ y) (fun i => g i ∘ y)
        hN hb (fun i w => hg i _))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d r L K : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance fitSampleFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

omit [M.AxisLaws] in
theorem fittedRows_nonempty {B : ℕ} (hB : 0 < B) (hL : 2 ≤ L) (K : ℕ)
    (γ : Origins) (first : Bool) (h : Triple) (ξ : M.CutoffVertical) :
    Nonempty (M.fittedRows B L K γ first h ξ : Type) := by
  rw [nonempty_coe_sort,← Finset.card_pos,← Nat.cast_pos (α := ℝ)]
  simp only [fittedRows,quarticRows,M.translatedRows_card]
  exact mul_pos (M.incidenceCubeMass_pos hB)
    (pow_pos (Nat.cast_pos.mpr (truncationScale_pos hL K h.1)) _)

omit [M.AxisLaws] in
theorem fittedRows_count (B J L K : ℕ) (γ : Origins) (h : Triple) (ξ : M.CutoffVertical) :
    M.gridCount J (M.fittedRows B L K γ true h ξ) =
      M.gridCount J (M.fittedRows B L K γ false h ξ) := by
  have hh (a : Bool) := M.translatedRows_card B a (grid γ (scale L K h.1) h) (scale L K h.1) ξ
  exact congrArg (fun n => n / Fintype.card (M.CellIndex J))
    (Nat.cast_injective (R := ℝ) ((hh true).trans (hh false).symm))

namespace GridSelection

variable {M} {γ : Origins} (G : M.GridSelection L K r γ)
  (B b u : ℕ) (P S : ℕ → M.EntryKernel) (R : ℕ → M.TestEntry)
  (hB : 0 < B) (hL : 2 ≤ L) (h : Triple) (ξ : M.CutoffVertical)

/-- The principal test retains all physical rows and the translated time column. -/
abbrev fullSample : PrincipalSample (M.GridLabel r (2^u)) :=
  let t := scale L K h.1
  let a := grid γ t h
  let X := M.fittedRows B L K γ true h ξ
  let Y := M.fittedRows B L K γ false h ξ
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  let J : ℕ := (2^u)^b
  let hJ : 0 < J := by unfold J; positivity
  letI : NeZero J := ⟨hJ.ne'⟩
  letI : Nonempty (X : Type) := M.fittedRows_nonempty hB hL K γ true h ξ
  letI : Nonempty (Y : Type) := M.fittedRows_nonempty hB hL K γ false h ξ
  letI : Nonempty (Z : Type) := by
    rw [nonempty_coe_sort,← Finset.card_pos]
    change 0 < (shiftedTestColumn _ _ _ _ _).card
    rw [shiftedTestColumn,card_map,tileInterval_card]
    exact truncationScale_pos hL K h.1
  M.principalWindow B (2^u) (M.gridCount J X) (M.gridAnchor a t ξ)
    (fun x : X => M.gridCell B J hJ true a t ξ x.val)
    (fun y : Y => M.gridCell B J hJ false a t ξ y.val)
    (fun x => x.val) (fun y => y.val)
    (M.gridFactor r (G.A h ξ) true) (M.gridFactor r (G.A h ξ) false)
    (rowOperator X Z X.card (P h.1)) (rowOperator Y Z Y.card (S h.1))
    (Matrix.diagonal (fun z : Z => translatedSign 1 L K γ.2.2 h.1 h.2.2.2 z.val))
    (M.gridMiddle a t ξ (R h.1) X Y).toEuclideanLin.toContinuousLinearMap

set_option maxHeartbeats 600000 in
theorem fullSample_gain (η : ℝ) :
    let t := scale L K h.1
    let a := grid γ t h
    let X := M.fittedRows B L K γ true h ξ
    let Y := M.fittedRows B L K γ false h ξ
    let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    let J : ℕ := (2^u)^b
    let hJ : 0 < J := by unfold J; positivity
    (G.fullSample B b u P S R hB hL h ξ).totalGain η =
      fitWindowGain (fun _ => 1) (fun x : X => M.gridCell B J hJ true a t ξ x.val)
        (rawDesign (M.gridColumns r (2^u) (G.A h ξ) true X)) η
        (principalColumn (rowOperator X Z X.card (P h.1))) +
      fitWindowGain (fun _ => 1) (fun y : Y => M.gridCell B J hJ false a t ξ y.val)
        (rawDesign (M.gridColumns r (2^u) (G.A h ξ) false Y)) η
        (principalColumn (rowOperator Y Z Y.card (S h.1))) := by
  rfl

theorem fullSample_norm :
    ‖(G.fullSample B b u P S R hB hL h ξ).T‖ =
      ‖M.gridMiddle (grid γ (scale L K h.1) h) (scale L K h.1) ξ (R h.1)
        (M.fittedRows B L K γ true h ξ) (M.fittedRows B L K γ false h ξ)‖ := by
  rfl

set_option maxHeartbeats 1000000 in
theorem fullSample_model :
    matrixRep (G.fullSample B b u P S R hB hL h ξ).model = G.fullModel B b u h ξ := by
  let t := scale L K h.1
  let a := grid γ t h
  let X := M.fittedRows B L K γ true h ξ
  let Y := M.fittedRows B L K γ false h ξ
  let J : ℕ := (2^u)^b
  let hJ : 0 < J := by unfold J; positivity
  have hright : (G.fullSample B b u P S R hB hL h ξ).right =
      M.gridSynthesis r (2^u) B J hJ (G.A h ξ) false a t ξ Y := by
    change cellSynthesis (M.gridCount J X) (fun y : Y => M.gridCell B J hJ false a t ξ y.val)
      (M.gridColumns r (2^u) (G.A h ξ) false Y) = _
    have hc : M.gridCount J X = M.gridCount J Y := M.fittedRows_count B J L K γ h ξ
    rw [hc]
    rfl
  rw [PrincipalSample.model,hright]
  rfl

private theorem sample_contribution {I : Type} [Fintype I] (A : PrincipalSample I)
    (di : DecidableEq I) (dx : DecidableEq A.X) (dy : DecidableEq A.Y) {η : ℝ} (hη : 0 < η) :
    letI := di
    letI := dx
    letI := dy
    A.contribution hη =
      ‖((fittedResidual (matrixRep (wholeDesign A.f)) hη A.P)ᴴ * matrixRep A.model *
        fittedResidual (matrixRep (wholeDesign A.g)) hη A.S * A.Z).trace‖ := by
  cases Subsingleton.elim (Classical.typeDecidableEq I) di
  cases Subsingleton.elim (Classical.typeDecidableEq A.X) dx
  cases Subsingleton.elim (Classical.typeDecidableEq A.Y) dy
  rfl

set_option maxHeartbeats 1000000 in
theorem fullSample_contribution {η : ℝ} (hη : 0 < η) :
    (G.fullSample B b u P S R hB hL h ξ).contribution hη = G.fullMain B b u P S hη h ξ := by
  rw [sample_contribution _ (inferInstanceAs (DecidableEq (M.GridLabel r (2^u))))
    (inferInstanceAs (DecidableEq (M.fittedRows B L K γ true h ξ)))
    (inferInstanceAs (DecidableEq (M.fittedRows B L K γ false h ξ))) hη]
  dsimp only
  rw [G.fullSample_model]
  rfl

end GridSelection
namespace GridSelection
variable {M} {γ : Origins} (G : M.GridSelection L K r γ)

set_option maxHeartbeats 1800000 in
theorem fullSample_valid {B : ℕ} (b u : ℕ) (P S : ℕ → M.EntryKernel) (R : ℕ → M.TestEntry)
    (hB : M.IsIncidenceRadius B) (hL : 2 ≤ L) (h : Triple) (ξ : M.CutoffVertical)
    {C H E θ : ℝ} (hH : 0 ≤ H) (hw : ∀ x y v, ‖M.incidenceCutoff x y v‖ ≤ H) :
    let t := scale L K h.1
    let a := grid γ t h
    let X := M.fittedRows B L K γ true h ξ
    let Y := M.fittedRows B L K γ false h ξ
    let J : ℕ := (2^u)^b
    let hJ : 0 < J := by unfold J; positivity
    let N := M.gridCount J X
    let T := M.gridMiddle a t ξ (R h.1) X Y
    let c := Fintype.card (Option M.verticalIndices)
    0 < N →
    (∀ i, (synthesisFiber (fun x : X => M.gridCell B J hJ true a t ξ x.val) i).card = N) →
    (∀ i, (synthesisFiber (fun y : Y => M.gridCell B J hJ false a t ξ y.val) i).card = N) →
    ‖T‖ ≤ C*θ → ‖T - G.fullModel B b u h ξ‖ ≤ E →
    (G.fullSample B b u P S R hB.1 hL h ξ).Valid r (2^u) c c θ C H E := by
  intro t a X Y J hJ N T c hn hx hy hs he
  let A := G.fullSample B b u P S R hB.1 hL h ξ
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  let _ : Nonempty (X : Type) := M.fittedRows_nonempty hB.1 hL K γ true h ξ
  let _ : Nonempty (Y : Type) := M.fittedRows_nonempty hB.1 hL K γ false h ξ
  let _ : Nonempty (Z : Type) := A.k
  let _ : NeZero J := ⟨hJ.ne'⟩
  have hz : ‖Matrix.diagonal (fun z : Z =>
      translatedSign 1 L K γ.2.2 h.1 h.2.2.2 z.val)‖ ≤ 1 :=
    sampleDiagonal_norm _ (fun _ => (horizontalSign_norm _ _ _).le)
  have hm : ‖A.T - A.model‖ ≤ E := by
    have ht : matrixRep A.T = T := Matrix.toEuclideanLin.symm_apply_apply T
    have ha : matrixRep A.model = G.fullModel B b u h ξ :=
      G.fullSample_model B b u P S R hB.1 hL h ξ
    rw [← matrixRep_norm,matrixRep_sub,ht,ha]
    exact he
  exact M.principalWindow_valid (Q := 2^u) (N := N) (θ := θ) (C := C)
    (M.gridAnchor a t ξ)
    (fun x : X => M.gridCell B J hJ true a t ξ x.val)
    (fun y : Y => M.gridCell B J hJ false a t ξ y.val)
    (fun x => x.val) (fun y => y.val)
    (M.gridFactor r (G.A h ξ) true) (M.gridFactor r (G.A h ξ) false)
    (rowOperator X Z X.card (P h.1)) (rowOperator Y Z Y.card (S h.1))
    (Matrix.diagonal (fun z : Z => translatedSign 1 L K γ.2.2 h.1 h.2.2.2 z.val))
    T.toEuclideanLin.toContinuousLinearMap hB hH hw hn hx hy
    (M.gridFactor_bound (G.bound h ξ) true) (M.gridFactor_bound (G.bound h ξ) false) hz hs hm

end GridSelection

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

namespace GradedModel
variable {d L K last r : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ}

local instance principalBoundsIndex : Fintype M.Index := M.finiteIndex

namespace GridSelection
variable (G : M.GridSelection L K r γ)

def principalGain (first : Bool) (B J : ℕ) (hJ : 0 < J) (Q : ℕ) (η : ℝ)
    (P : ℕ → M.EntryKernel) (h : Triple) (ξ : M.CutoffVertical) :=
  let X := M.fittedRows B L K γ first h ξ
  let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  fitWindowGain (fun _ => 1) (fun x : X =>
      M.gridCell B J hJ first (grid γ (scale L K h.1) h) (scale L K h.1) ξ x.val)
    (rawDesign (M.gridColumns r Q (G.A h ξ) first X)) η
    (principalColumn (rowOperator X Y X.card (P h.1)))

end GridSelection

namespace FitTests

variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) {B : ℕ}
    (G : M.GridSelection L K r γ)

set_option maxHeartbeats 750000 in
theorem principalGain_bound (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (P : M.EntryKernel) {D Q u : ℕ} (b : ℕ) {η σ ε H E U : ℝ}
    (hQ : Q = 2^u) (hη : 0 ≤ η) (hσ : 0 < σ)
    (hD : scale L K 0 ≤ D) (hp : M.ChangeBudget Z.marks U D)
    (hsupp : M.entrySupported (M.matrixBox D) P) (hP : ∀ p, ‖P p‖ ≤ 1)
    (hf : M.KernelFitBound.{0,0,0,0} A B ε E H L m₀)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hε : 0 ≤ ε) :
    let Y := M.gramTileKernel (if first then .P else .S) T.hL K P σ
    G.fullCost R (G.principalGain first B (Q^b) (by rw [hQ]; positivity) Q η Y) ≤
      ENNReal.ofReal ((D:ℝ)^M.homogeneousDimension * principalConstant E b *
        (1+Real.log Q + H*((U+1)*(r:ℝ)^ε)*
          (Q:ℝ)^(((Fintype.card M.verticalIndices+2+b*M.rowDimension*d:ℕ):ℝ)*ε)*σ^(2*ε))) := by
  intro Y
  let F (f : M.BandList) := rawDesign (M.gridColumns r Q f first W)
  let Y' := M.truncateLevels (if first then .P else .S) T.hL K P σ
  let a := kernelData Y' F (η := fun _ => η) (fun _ => hη)
  have hf' := hf.principal hE hH hε (T.targets Z W first m₀ hA B hs)
    T.hl T.hL hD hp P hsupp hP hσ F (η := fun _ => η) (fun _ => hη)
    hQ (show b*u = b*u from rfl) (M.incidenceLabel_card Q)
  rw [Fintype.card_fin] at hf'
  refine le_trans ?_ hf'
  have hJ : Q^b = 2^(b*u) := by rw [hQ,← pow_mul,Nat.mul_comm]
  have hg : ∀ J : ℕ, J = 2^(b*u) → ∀ hj : 0 < J,
      G.fullCost R (G.principalGain first B J hj Q η Y) ≤
        (T.targets Z W first m₀ hA B hs).total (fun (_ : Unit) z => a z.val) (b*u) := by
    rintro _ rfl hj
    refine T.gridGain_bound Z W first m₀ G hA hB hs hc a (b*u) _ ?_
    intro h hh ξ hgood Y₀ X c hb
    have ht := truncationScale_pos T.hL K h.1
    have hx : 0 < X.card := by
      apply Nat.cast_pos (α := ℝ) |>.mp
      rw [show X = M.fittedRows B L K γ first h ξ from rfl,fittedRows,quarticRows,
        M.translatedRows_card]
      have hm := M.incidenceCubeMass_pos hB
      positivity
    have hy : 0 < Y₀.card := by
      change 0 < (shiftedTestColumn L K γ.2.2 h.1 h.2.2.2).card
      rw [shiftedTestColumn,card_map,parentColumn,tileInterval_card]
      exact ht
    have ht' : 0 < (Fintype.card X:ℝ)*Fintype.card Y₀ := by
      rw [Fintype.card_coe,Fintype.card_coe]
      positivity
    rw [sum_subtype (F := inferInstanceAs (Fintype ↥Y₀)) Y₀ (fun _ => Iff.rfl)]
    refine M.frozen_window_bound (hc.rows h hh ξ hgood) c _
      (fun z : Y₀ => a z.val h.1 (G.A h ξ))
      (rawDesign (M.gridColumns r Q (G.A h ξ) first X)) hη
      (principalColumn (rowOperator X Y₀ X.card (Y h.1))) ?_ (fun _ => rfl) ?_ hb ht' le_rfl
    · intro z v x
      rfl
    · intro z x
      rw [M.principalColumn_row]
      rfl
  exact hg _ hJ _

end FitTests
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

namespace PrincipalSample
variable (I : Type) [Fintype I]

/-- A chart omitted from the sum has zero cost and zero gain. -/
abbrev inactive : PrincipalSample I where
  X := Unit
  Y := Unit
  D := Unit
  K := Unit
  N := 1
  a := fun _ => ()
  b := fun _ => ()
  f := 0
  g := 0
  P := 0
  S := 0
  Z := 0
  T := 0
  middle := 0

theorem inactive_norm : ‖(inactive I).T‖ = 0 := norm_zero

theorem inactive_valid {n Q b c : ℕ} {θ C H E : ℝ}
    (hh : 0 ≤ H) (he : 0 ≤ E) (hc : ‖(inactive I).T‖ ≤ C*θ) :
    (inactive I).Valid n Q b c θ C H E := by
  have h : (inactive I).left = 0 := by
    ext v x
    simp [left,inactive,cellSynthesis_apply]
  have h' : (inactive I).right = 0 := h
  refine ⟨Nat.one_pos,?_,?_,?_,?_,?_,hc,?_,?_⟩
  · intro d; cases d; simp [synthesisFiber,inactive]
  · intro d; cases d; simp [synthesisFiber,inactive]
  · exact (norm_zero : ‖(0 : Matrix Unit Unit ℂ)‖ = 0).trans_le zero_le_one
  · simp [inactive]
  · simpa only [inactive,norm_zero] using hh
  · rw [h,h',norm_zero,add_zero,add_zero]
    exact one_le_wholeScale n Q b c
  · simpa [model,inactive] using he

theorem inactive_gain (η : ℝ) : (inactive I).totalGain η = 0 := by
  simp [totalGain,inactive,fitWindowGain_trivial]

theorem contribution_nonneg (A : PrincipalSample I) {η : ℝ} (hη : 0 < η) :
    0 ≤ A.contribution hη := norm_nonneg _

end PrincipalSample

namespace GradedModel
variable {d L K r : ℕ} {γ : Origins} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance principalTailIndex : Fintype M.Index := M.finiteIndex

namespace GridSelection
variable (M) in
def principalTail (hL : 2 ≤ L) (R : Finset Triple) (hR : ∀ h ∈ R, h.1 ≤ K) : TailSum (Triple × M.CutoffVertical) where
  S := R.image Prod.fst
  t := scale L K
  μ k := (scale L K k:ℝ≥0∞)^M.homogeneousDimension •
    ∑ p ∈ R.filter (fun p => p.1 = k), (volume : Measure M.CutoffVertical).map (Prod.mk p)
  pos := fun _ _ => truncationScale_pos hL K _
  separated := by
    intro i _ j hj hij
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have hk := hR p hp
    refine (Nat.mul_le_mul_right _ hL).trans ?_
    unfold scale
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)

variable (G : M.GridSelection L K r γ) (hL : 2 ≤ L) (R : Finset Triple)
    (hR : ∀ h ∈ R, h.1 ≤ K)

omit [M.AxisLaws] in
theorem principalTail_total (f : ℕ → Triple × M.CutoffVertical → ℝ) :
    (principalTail M hL R hR).total f =
      ∑ h ∈ R, (scale L K h.1:ℝ≥0∞)^M.homogeneousDimension *
        ∫⁻ ξ, ENNReal.ofReal (f h.1 (h,ξ)) := by
  rw [← sum_fiberwise_of_maps_to (s := R) (g := Prod.fst) (t := R.image Prod.fst)
    (fun p hp => mem_image_of_mem _ hp)]
  unfold TailSum.total
  dsimp only [principalTail]
  refine sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_finsetSum_measure,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2,(measurableEmbedding_prodMk_left p).lintegral_map]

variable {I : Type} [Fintype I] (A : Triple → M.CutoffVertical → PrincipalSample I)

def sampled (k : ℕ) (p : Triple × M.CutoffVertical) :=
  if p.1 ∈ R ∧ p.1.1 = k ∧ G.good p.1 p.2 then A p.1 p.2 else PrincipalSample.inactive I

theorem sampled_gain (η : ℝ) :
    (principalTail M hL R hR).total (fun k ξ => (G.sampled R A k ξ).totalGain η) =
      G.fullCost R (fun h ξ => (A h ξ).totalGain η) := by
  rw [principalTail_total,fullCost]
  refine sum_congr rfl fun h hh => congrArg (_ * ·) ?_
  refine lintegral_congr fun ξ => ?_
  by_cases hg : G.good h ξ <;> simp [sampled,hh,hg,PrincipalSample.inactive_gain]

theorem sampled_covers {η : ℝ} (hη : 0 < η) :
    G.fullCost R (fun h ξ => (A h ξ).contribution hη) ≤
      (principalTail M hL R hR).total (fun k ξ => (G.sampled R A k ξ).contribution hη) := by
  rw [principalTail_total,fullCost]
  refine sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (lintegral_mono fun ξ => ?_) bot_le
  by_cases hg : G.good h ξ <;> simp [sampled,hh,hg]

variable (F : M.IncidenceFamily L K)

def principalSupply (rates : IncidenceRates) (X V θ σ C H G₀ : ℝ) (hθ : 0 < θ)
    (b c u : ℕ) {Z : ℝ≥0∞} (hH : 0 ≤ H) (hG : 0 ≤ G₀)
    (he : 0 ≤ rates.P X * ((2:ℝ)^u)^(-rates.δ))
    (hun : (3*C+H+1)*G₀ ≤ rates.C)
    (hf : ∀ h ∈ R, h ∈ F.tests h.1)
    (hw : ∀ h ∈ R, ∀ ξ, G.good h ξ → ‖(A h ξ).T‖ ≤ ‖F.T h.1 h ξ‖)
    (hv : ∀ h ∈ R, ∀ ξ, G.good h ξ → ‖(A h ξ).T‖ ≤ 3*C*θ →
      (A h ξ).Valid r (2^u) b c θ (3*C) H (rates.P X * ((2:ℝ)^u)^(-rates.δ)))
    (hg : G.fullCost R (fun h ξ => (A h ξ).totalGain (wholeEta θ r (2^u) b c)) ≤
      ENNReal.ofReal (G₀*(1+Real.log ((2:ℝ)^u)+rates.R X (2^u)*σ^(2*rates.ε))*V))
    (hz : Z ≤ G.fullCost R (fun h ξ => (A h ξ).contribution (wholeEta_pos hθ r (2^u) b c))) :
    F.PrincipalControl rates X V θ σ C u hθ Z where
  Ω := Triple × M.CutoffVertical
  I := I
  T := principalTail M hL R hR
  A := G.sampled R A
  n := r
  b := b
  c := c
  H := H
  G := G₀
  hH := hH
  hG := hG
  uniform := hun
  window := by
    intro k hk p
    by_cases h : p.1 ∈ R ∧ p.1.1 = k ∧ G.good p.1 p.2
    · have heq : G.sampled R A k p = A p.1 p.2 := by
        rw [sampled,ite_eq_left h]
      rw [heq]
      rw [← h.2.1]
      exact ⟨_,hf _ h.1,_,hw _ h.1 _ h.2.2⟩
    · have heq : G.sampled R A k p = PrincipalSample.inactive I := by
        rw [sampled,ite_eq_right h]
      rw [heq]
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact ⟨j,hf _ hj,p.2,(PrincipalSample.inactive_norm I).trans_le (norm_nonneg _)⟩
  valid := by
    intro k _ p
    by_cases h : p.1 ∈ R ∧ p.1.1 = k ∧ G.good p.1 p.2
    · have heq : G.sampled R A k p = A p.1 p.2 := by
        rw [sampled,ite_eq_left h]
      rw [heq]
      exact hv _ h.1 _ h.2.2
    · have heq : G.sampled R A k p = PrincipalSample.inactive I := by
        rw [sampled,ite_eq_right h]
      rw [heq]
      exact PrincipalSample.inactive_valid I hH he
  gain := (G.sampled_gain hL R hR A _).trans_le hg
  covers := hz.trans (G.sampled_covers hL R hR A _)

end GridSelection
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d L K N C₀ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    (D : M.IncidenceGrid L K)

/-- Restricting the tests keeps the same plane and horizontal bound. -/
def fitTests (hd : D.Inputs C₀ N) (he : 2 ∣ L) {R : Finset Triple} (hR : R ⊆ D.R) :
    FitTests L K D.γ R K C₀ where
  hL := D.hL
  he := he
  hl := le_rfl
  levels h hh := D.level h (hR hh)
  q := D.q
  plane h hh := D.plane h (hR hh)
  horizontal h hh := D.test_position hd h.1 0 h (mem_filter.mpr ⟨hR hh,rfl⟩)

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance principalRateIndex : Fintype M.Index := M.finiteIndex

/-- A single polynomial degree controls the two lists and their combined
change budget. The exponent of the number of slots is at most one. -/
theorem principalCost_rate (s : IncidenceRates) {r m : ℕ} {D X H b b' : ℝ}
    (hX : 1 ≤ X) (hH : 0 ≤ H) (hr : 1 ≤ (r:ℝ)) (hb : b+b' ≤ r)
    (hslots : (r:ℝ) ≤ D * X^m) (he : s.ε ≤ 1) (hp : m*2 ≤ s.B)
    (hc : H*(M.matrixBallConstant M.productTileRadius + 1)*D^2 ≤ s.C) :
    H*((ListResult.differenceBudget M b b' + 1)*(r:ℝ)^s.ε) ≤ s.P X := by
  let G := M.matrixBallConstant M.productTileRadius
  have hG : 0 ≤ G := zero_le_one.trans M.one_le_band_constant
  have h₁ : ListResult.differenceBudget M b b' + 1 ≤ (G+1)*r := by
    unfold ListResult.differenceBudget
    change b*G + b'*G + 1 ≤ _
    rw [← add_mul,add_mul G 1 (r:ℝ),one_mul,mul_comm G]
    exact add_le_add (mul_le_mul_of_nonneg_right hb hG) hr
  have h₂ : (r:ℝ)^s.ε ≤ (r:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr he
  have h₃ : (r:ℝ)^2 ≤ D^2 * X^(m*2) := by
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hslots _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) hH) ?_
  rw [mul_assoc (G+1),← sq,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ H*(G+1))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hc (pow_le_pow_right₀ hX hp) (by positivity) s.hc.le

omit [M.ProductLaws] in
theorem principalExponent_rate (s : IncidenceRates) (b : ℕ) (he : s.ε ≤ 1)
    (h : Fintype.card (Option M.verticalIndices)+1+b*M.rowDimension*d ≤ s.B) :
    ((Fintype.card M.verticalIndices+2+b*M.rowDimension*d:ℕ):ℝ)*s.ε ≤ s.B := by
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) he).trans ?_
  rw [Fintype.card_option] at h
  exact_mod_cast h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions
attribute [local instance high] rowDecidableEq
namespace GradedModel

variable {d L K r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} {R : Finset Triple}

local instance principalSumIndex : Fintype M.Index := M.finiteIndex

namespace GridSelection

variable (G : M.GridSelection L K r γ)

def FixedOnCubes (R : Finset Triple) :=
  ∀ h ∈ R, ∀ ξ ξ', M.originCubeIndex ξ = M.originCubeIndex ξ' →
    (G.good h ξ ↔ G.good h ξ') ∧ (G.good h ξ → G.A h ξ = G.A h ξ')

omit [M.AxisLaws] in
theorem principalGain_nonneg (first : Bool) (B J : ℕ) (hJ : 0 < J) (Q : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (P : ℕ → M.EntryKernel) (h : Triple) (ξ : M.CutoffVertical) :
    0 ≤ G.principalGain first B J hJ Q η P h ξ :=
  fitWindowGain_nonneg _ (fun _ => zero_le_one) _ _ hη _

omit [M.AxisLaws] in
theorem principalGain_congr (first : Bool) (B J : ℕ) (hJ : 0 < J) (Q : ℕ)
    (η : ℝ) (P : ℕ → M.EntryKernel) (h : Triple) (ξ ξ' : M.CutoffVertical)
    (ha : G.A h ξ = G.A h ξ') (hx : M.fittedRows B L K γ first h ξ =
      M.fittedRows B L K γ first h ξ')
    (hc : ∀ x ∈ M.fittedRows B L K γ first h ξ,
      M.gridCell B J hJ first (grid γ (scale L K h.1) h) (scale L K h.1) ξ x =
      M.gridCell B J hJ first (grid γ (scale L K h.1) h) (scale L K h.1) ξ' x) :
    G.principalGain first B J hJ Q η P h ξ = G.principalGain first B J hJ Q η P h ξ' := by
  let X := M.fittedRows B L K γ first h ξ
  let c (ξ : M.CutoffVertical) (x : X) :=
    M.gridCell B J hJ first (grid γ (scale L K h.1) h) (scale L K h.1) ξ x.val
  have he : c ξ = c ξ' := funext fun x => hc x.val x.property
  unfold principalGain
  rw [ha,← hx]
  dsimp only
  rw [show (fun x : X => M.gridCell B J hJ first (grid γ (scale L K h.1) h)
        (scale L K h.1) ξ x.val) = c ξ' from he]

omit [M.AxisLaws] in
theorem principalGain_measurable {B : ℕ} (hB : 0 < B) (hL : 2 ≤ L)
    (first : Bool) (b u : ℕ) (η : ℝ) (P : ℕ → M.EntryKernel)
    (hf : G.FixedOnCubes R) (h : Triple) (hh : h ∈ R) :
    Measurable (fun ξ => if G.good h ξ then
      G.principalGain first B ((2^u)^b) (by positivity) (2^u) η P h ξ else 0) := by
  refine M.grid_measurable hB (grid γ (scale L K h.1) h)
    (truncationScale_pos hL K h.1) b {u} _ ?_
  intro ξ ξ' he _ hx hc
  obtain ⟨hg,ha⟩ := hf h hh ξ ξ' he
  by_cases hgood : G.good h ξ
  · rw [ite_eq_left hgood,ite_eq_left (hg.mp hgood)]
    exact G.principalGain_congr first _ _ _ _ _ _ _ _ _ (ha hgood)
      (hx first) (fun _ hv => hc first _ hv u (mem_singleton_self _))
  · rw [ite_eq_right hgood,ite_eq_right (mt hg.mpr hgood)]

theorem fullSample_gain_total {B : ℕ} (hB : 0 < B) (hL : 2 ≤ L)
    (b u : ℕ) {η : ℝ} (hη : 0 ≤ η) (P S : ℕ → M.EntryKernel)
    (U : ℕ → M.TestEntry) (hf : G.FixedOnCubes R) :
    G.fullCost R (fun h ξ => (G.fullSample B b u P S U hB hL h ξ).totalGain η) =
      G.fullCost R (G.principalGain true B ((2^u)^b) (by positivity) (2^u) η P) +
      G.fullCost R (G.principalGain false B ((2^u)^b) (by positivity) (2^u) η S) := by
  rw [fullCost,fullCost,fullCost,← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  rw [← mul_add,← lintegral_add_right _
    (G.principalGain_measurable hB hL false b u η S hf h hh).ennreal_ofReal]
  refine congrArg (_ * ·) (lintegral_congr fun ξ => ?_)
  by_cases hg : G.good h ξ
  · rw [ite_eq_left hg,ite_eq_left hg,ite_eq_left hg,
      ← ENNReal.ofReal_add (G.principalGain_nonneg true _ _ _ _ hη _ _ _)
        (G.principalGain_nonneg false _ _ _ _ hη _ _ _)]
    exact congrArg ENNReal.ofReal (G.fullSample_gain B b u P S U hB hL h ξ η)
  · simp [hg]

end GridSelection
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

theorem principalConstant_nonneg {E : ℝ} (b : ℕ) (hE : 0 ≤ E) :
    0 ≤ principalConstant E b := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold principalConstant
  positivity

namespace GradedModel
variable {d L K last r B u b : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} {R : Finset Triple}

local instance principalPairIndex : Fintype M.Index := M.finiteIndex

omit [M.AxisLaws] in

theorem principal_pair_rate {E X J σ : ℝ} {Q n D : ℕ} (s : IncidenceRates)
    (hX : 0 ≤ X) (hQ : 1 ≤ Q) (hσ : 0 ≤ σ) (hE : 0 ≤ E) (_hJ : 0 ≤ J)
    (hcost : J ≤ s.P X) (hexp : n*s.ε ≤ s.B) :
    let Z := ENNReal.ofReal ((D:ℝ)^M.homogeneousDimension * principalConstant E b *
      (1+Real.log Q + J*(Q:ℝ)^((n:ℝ)*s.ε)*σ^(2*s.ε)))
    Z + Z ≤ ENNReal.ofReal ((2*principalConstant E b)*
      (1+Real.log Q + s.R X Q*σ^(2*s.ε))*M.bandVolume D) := by
  intro Z
  have hQ' : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have he : (Q:ℝ)^((n:ℝ)*s.ε) ≤ (Q:ℝ)^s.B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ' hexp
  have hp := s.P_nonneg hX
  have hR : J*(Q:ℝ)^((n:ℝ)*s.ε) ≤ s.R X Q := mul_le_mul hcost he (by positivity) hp
  have hL := Real.log_nonneg hQ'
  have hC := principalConstant_nonneg b hE
  have hd : (D:ℝ)^M.homogeneousDimension ≤ M.bandVolume D :=
    le_mul_of_one_le_left (by positivity) M.one_le_band_constant
  let Y := 1+Real.log Q+s.R X Q*σ^(2*s.ε)
  have hy : 0 ≤ Y := by
    have h := s.R_nonneg hX (Nat.cast_nonneg Q)
    unfold Y
    positivity
  have hz : Z ≤ ENNReal.ofReal (principalConstant E b * Y * M.bandVolume D) := by
    refine ENNReal.ofReal_le_ofReal (le_trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1+Real.log Q))
        (mul_le_mul_of_nonneg_right hR (by positivity))) (by positivity)) ?_)
    change (D:ℝ)^M.homogeneousDimension * principalConstant E b * Y ≤ _
    rw [mul_assoc,mul_comm ((D:ℝ)^M.homogeneousDimension)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  refine (add_le_add hz hz).trans_eq ?_
  have hm := (show 0 ≤ (D:ℝ)^M.homogeneousDimension by positivity).trans hd
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,← mul_assoc,← mul_assoc]

namespace FitTests
variable {C A : ℝ} (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow)
    (m₀ : ℕ) (G : M.GridSelection L K r γ)

set_option maxHeartbeats 900000 in
theorem principalGain_pair (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : ∀ first, Common Z W first m₀ G R B C) (hfixed : G.FixedOnCubes R)
    (P S : M.EntryKernel) (U : ℕ → M.TestEntry)
    {D : ℕ} (b u : ℕ) {η σ H E J X : ℝ}
    (hη : 0 ≤ η) (hσ : 0 < σ)
    (hD : scale L K 0 ≤ D) (hp : M.ChangeBudget Z.marks J D)
    (hP : M.entrySupported (M.matrixBox D) P ∧ ∀ p, ‖P p‖ ≤ 1)
    (hS : M.entrySupported (M.matrixBox D) S ∧ ∀ p, ‖S p‖ ≤ 1)
    (s : IncidenceRates) (hf : M.KernelFitBound.{0,0,0,0} A B s.ε E H L m₀)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hcost : H*((J+1)*(r:ℝ)^s.ε) ≤ s.P X)
    (hexp : ((Fintype.card M.verticalIndices+2+b*M.rowDimension*d:ℕ):ℝ)*s.ε ≤ s.B) :
    let Y := M.gramTileKernel .P T.hL K P σ
    let Y' := M.gramTileKernel .S T.hL K S σ
    G.fullCost R (fun h ξ => (G.fullSample B b u Y Y' U hB T.hL h ξ).totalGain η) ≤
      ENNReal.ofReal ((2*principalConstant E b)*(1+Real.log ((2:ℝ)^u) +
        s.R X (2^u)*σ^(2*s.ε))*M.bandVolume D) := by
  intro Y Y'
  rw [G.fullSample_gain_total hB T.hL b u hη Y Y' U hfixed]
  refine (add_le_add
    (T.principalGain_bound Z W true m₀ G hA hB hs (hc true) P b
      (show (2:ℕ)^u = 2^u from rfl) hη hσ hD hp hP.1 hP.2 hf hE hH s.he.le)
    (T.principalGain_bound Z W false m₀ G hA hB hs (hc false) S b
      (show (2:ℕ)^u = 2^u from rfl) hη hσ hD hp hS.1 hS.2 hf hE hH s.he.le)).trans ?_
  have hJ := hp.nonneg
  have h := principal_pair_rate (M := M) (b := b) (D := D) s hX
    (show 1 ≤ (2:ℕ)^u from one_le_pow₀ (by norm_num)) hσ.le hE (by positivity) hcost hexp
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end FitTests
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

namespace GradedModel
variable {d L K last r B : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} {R : Finset Triple}

local instance principalControlIndex : Fintype M.Index := M.finiteIndex

namespace FitTests
variable {C A : ℝ} (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow)
    (m₀ : ℕ) (G : M.GridSelection L K r γ)

set_option maxHeartbeats 1600000 in
/-- The principal contribution on the compressed windows is controlled
by the two frozen physical gains. All constants are chosen uniformly
over the tests and their vertical origins. -/
def principalControl (hA : 1+C ≤ A) (hB : M.IsIncidenceRadius B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : ∀ first, Common Z W first m₀ G R B C) (hfixed : G.FixedOnCubes R)
    (P S : M.EntryKernel) (U : ℕ → M.TestEntry)
    {D : ℕ} (b u : ℕ) {θ σ H E J X C₀ H₀ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ)
    (hD : scale L K 0 ≤ D) (hp : M.ChangeBudget Z.marks J D)
    (hP : M.entrySupported (M.matrixBox D) P ∧ ∀ p, ‖P p‖ ≤ 1)
    (hS : M.entrySupported (M.matrixBox D) S ∧ ∀ p, ‖S p‖ ≤ 1)
    (s : IncidenceRates) (hf : M.KernelFitBound.{0,0,0,0} A B s.ε E H L m₀)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hcost : H*((J+1)*(r:ℝ)^s.ε) ≤ s.P X)
    (hexp : ((Fintype.card M.verticalIndices+2+b*M.rowDimension*d:ℕ):ℝ)*s.ε ≤ s.B)
    (hH₀ : 0 ≤ H₀) (hw : ∀ x y v, ‖M.incidenceCutoff x y v‖ ≤ H₀)
    (hun : (3*C₀+H₀+1)*(2*principalConstant E b) ≤ s.C)
    (F : M.IncidenceFamily L K) (hR : ∀ h ∈ R, h ∈ F.tests h.1)
    (hphysical : ∀ h ∈ R, ∀ ξ, G.good h ξ →
      let t := scale L K h.1
      let a := grid γ t h
      let X₀ := M.fittedRows B L K γ true h ξ
      let Y₀ := M.fittedRows B L K γ false h ξ
      let n := (2^u)^b
      let hn : 0 < n := by unfold n; positivity
      let N := M.gridCount n X₀
      let T₀ := M.gridMiddle a t ξ (U h.1) X₀ Y₀
      0 < N ∧
      (∀ i, (synthesisFiber (fun x : X₀ => M.gridCell B n hn true a t ξ x.val) i).card = N) ∧
      (∀ i, (synthesisFiber (fun y : Y₀ => M.gridCell B n hn false a t ξ y.val) i).card = N) ∧
      ‖T₀‖ ≤ ‖F.T h.1 h ξ‖ ∧
      ‖T₀ - G.fullModel B b u h ξ‖ ≤ s.P X * ((2:ℝ)^u)^(-s.δ))
    {Z₀ : ℝ≥0∞}
    (hz : let c := Fintype.card (Option M.verticalIndices)
          let Y := M.gramTileKernel .P T.hL K P σ
          let Y' := M.gramTileKernel .S T.hL K S σ
          Z₀ ≤ G.fullCost R (G.fullMain B b u Y Y' (wholeEta_pos hθ r (2^u) c c))) :
    F.PrincipalControl s X (M.bandVolume D) θ σ C₀ u hθ Z₀ := by
  let c := Fintype.card (Option M.verticalIndices)
  let Y := M.gramTileKernel .P T.hL K P σ
  let Y' := M.gramTileKernel .S T.hL K S σ
  let A₀ := G.fullSample B b u Y Y' U hB.1 T.hL
  have hP' := s.P_nonneg hX
  have hη := wholeEta_pos hθ r (2^u) c c
  refine G.principalSupply T.hL R (fun h hh => (T.levels h hh).trans T.hl) A₀ F
    s X (M.bandVolume D) θ σ C₀ H₀ (2*principalConstant E b) hθ c c u hH₀
    (mul_nonneg (by norm_num) (principalConstant_nonneg b hE)) (by positivity) hun hR
    ?_ ?_ ?_ ?_
  · intro h hh ξ hg
    exact (G.fullSample_norm B b u Y Y' U hB.1 T.hL h ξ).trans_le
      (hphysical h hh ξ hg).2.2.2.1
  · intro h hh ξ hg hsmall
    obtain ⟨hn,hx,hy,_,he⟩ := hphysical h hh ξ hg
    exact G.fullSample_valid b u Y Y' U hB T.hL h ξ hH₀ hw hn hx hy
      ((G.fullSample_norm B b u Y Y' U hB.1 T.hL h ξ).symm.trans_le hsmall) he
  · exact T.principalGain_pair Z W m₀ G hA hB.1 hs hc hfixed P S U b u hη.le hσ
      hD hp hP hS s hf hE hH hX hcost hexp
  · refine hz.trans_eq ?_
    exact congrArg (G.fullCost R) (funext fun h => funext fun ξ =>
      (G.fullSample_contribution B b u Y Y' U hB.1 T.hL h ξ hη).symm)

end FitTests
end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B L C₀ : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridFixedIndex : Fintype M.Index := M.finiteIndex

structure GridFits (H : M.GridAccuracy B) (L C₀ : ℕ) where
  A : ℝ
  ha : 1+(C₀:ℝ) ≤ A
  m₀ : ℕ
  ε : ℝ
  hε : 0 < ε
  he : ε ≤ 1
  small : ((Fintype.card M.verticalIndices+2+H.b*M.rowDimension*d:ℕ):ℝ)*ε ≤ H.δ/2
  E : ℝ
  F : ℝ
  U : ℝ
  V : ℝ
  P : ℝ
  hE : 0 ≤ E
  hF : 0 ≤ F
  hU : 0 ≤ U
  hV : 0 ≤ V
  hP : 0 ≤ P
  kernel : M.KernelFitBound.{0,0,0,0} A B ε E F L m₀
  raw : M.RawFitBound.{0,0,0,0} A B ε U V L m₀
  product : M.ProductFitBound.{0,0,0,0} A B P L m₀

def gridCoverRadius (B C₀ m₀ : ℕ) :=
  max (max M.productTileRadius (M.physicalWindowRadius B C₀))
    (max (M.originWindowRadius B) (M.fitSelectionRadius B m₀ C₀))

theorem gridFits [M.BracketLaws] (hd : 0 < d) (hB : 0 < B) (H : M.GridAccuracy B) :
    ∃ ε > (0:ℝ), ∀ {L : ℕ}, 2 ≤ L → 2 < (L:ℝ)^((d:ℝ)⁻¹) →
    ∀ C₀ : ℕ, ∃ F : M.GridFits H L C₀, F.ε = ε := by
  have hrow : 0 < M.rowDimension := by
    have hx := sum_erase_add (univ : Finset M.Index) M.weight (mem_univ M.xIndex)
    have hy := sum_erase_add (univ.erase M.xIndex) M.weight (mem_erase.mpr ⟨M.distinct.symm,mem_univ _⟩)
    rw [M.xWeight] at hx
    rw [M.yWeight] at hy
    change _ + 1 = M.homogeneousDimension at hx
    unfold rowDimension
    omega
  let n : ℕ := Fintype.card M.verticalIndices + 2 + H.b*M.rowDimension*d
  let t := ((M.rowDimension*d:ℕ):ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hδ := H.hd
  let ε := min (1/(2*t)) (min 1 (H.δ/2/n))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε < 1/t := (min_le_left _ _).trans_lt
    (one_div_lt_one_div_of_lt ht (by linarith))
  have he : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs : (n:ℝ)*ε ≤ H.δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hn).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,?_⟩
  intro L hL hRatio C₀
  let A := max (1+(C₀:ℝ)) (B:ℝ)
  obtain ⟨m₀,⟨E,hE,F,hF,hk⟩,⟨U,hU,V,hV,hr⟩,⟨P,hP,hp⟩⟩ :=
    fit_bounds.{0,0,0,0} M
      (show 1 ≤ A from (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _))
      (Nat.cast_pos.mpr hB) (le_max_right _ _) hL hRatio hε hε'
  exact ⟨⟨A,le_max_left _ _,m₀,ε,hε,he,hs,E,F,U,V,P,hE,hF,hU,hV,hP,hk,hr,hp⟩,rfl⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceGrid

attribute [local instance high] rowDecidableEq
variable {d ℓ L K N r B C₀ m₀ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {a b a' b' A : ℝ} {R : Finset Triple}
local instance principalPhysicalIndex : Fintype M.Index := M.finiteIndex

variable (D : M.IncidenceGrid L K)
    (U : M.ListResult ℓ K N D.H a b) (V : M.ListResult ℓ K N D.H a' b')
    (W : Finset M.IncidenceRow) (G : M.GridSelection L K r D.γ)

set_option maxHeartbeats 1100000 in
/-- The two list layers determine the frozen observations. Their union
of marks bounds the change term, and one joint fit controls both sides. -/
def principalFromLists (hd : D.Inputs C₀ N) (n : BandLevel) (p u : ℕ) (hR : R ⊆ D.R) (hbase : L = 2^ℓ) (he : 2 ∣ L)
    (hA : 1+(C₀:ℝ) ≤ A) (hB : M.IsIncidenceRadius B)
    (hc : ∀ first, FitTests.Common (U.changeLists V) W first m₀ G R B C₀)
    (hfixed : G.FixedOnCubes R)
    {θ H E X C H₀ D₀ : ℝ} {m : ℕ} (hθ : 0 < θ) (s : IncidenceRates)
    (hf : M.KernelFitBound.{0,0,0,0} A B s.ε E H L m₀)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hX : 1 ≤ X)
    (hr : 1 ≤ (r:ℝ)) (hb : b+b' ≤ r)
    (hslots : (r:ℝ) ≤ D₀ * X^m) (hε : s.ε ≤ 1) (hp : m*2 ≤ s.B)
    (hcost : H*(M.matrixBallConstant M.productTileRadius + 1)*D₀^2 ≤ s.C)
    (hexp : Fintype.card (Option M.verticalIndices)+1+p*M.rowDimension*d ≤ s.B)
    (hH₀ : 0 ≤ H₀) (hw : ∀ x y v, ‖M.incidenceCutoff x y v‖ ≤ H₀)
    (hun : (3*C+H₀+1)*(2*principalConstant E p) ≤ s.C)
    (hphysical : ∀ h ∈ R, ∀ ξ, G.good h ξ →
      let t := scale L K h.1
      let g := grid D.γ t h
      let X₀ := M.fittedRows B L K D.γ true h ξ
      let Y₀ := M.fittedRows B L K D.γ false h ξ
      let J := (2^u)^p
      let hJ : 0 < J := by unfold J; positivity
      let n₀ := M.gridCount J X₀
      let T₀ := M.gridMiddle g t ξ (U.C (h.1+1)-V.C (h.1+1)) X₀ Y₀
      0 < n₀ ∧
      (∀ i, (synthesisFiber (fun x : X₀ => M.gridCell B J hJ true g t ξ x.val) i).card = n₀) ∧
      (∀ i, (synthesisFiber (fun y : Y₀ => M.gridCell B J hJ false g t ξ y.val) i).card = n₀) ∧
      ‖T₀‖ ≤ ‖(D.levelFamily n).T h.1 h ξ‖ ∧
      ‖T₀ - G.fullModel B p u h ξ‖ ≤ s.P X * ((2:ℝ)^u)^(-s.δ))
    {Z₀ : ℝ≥0∞}
    (hz : let c := Fintype.card (Option M.verticalIndices)
          let Y := M.gramTileKernel .P D.hL K D.P (n.σ)
          let Y' := M.gramTileKernel .S D.hL K D.S (n.σ)
          Z₀ ≤ G.fullCost R (G.fullMain B p u Y Y' (wholeEta_pos hθ r (2^u) c c))) :
    (D.levelFamily n).PrincipalControl s X (M.bandVolume N) θ (n.σ) C u hθ Z₀ := by
  let T := D.fitTests hd he hR
  exact T.principalControl (U.changeLists V) W m₀ G hA hB
    (U.changeLists_scale V hbase le_rfl) hc hfixed D.P D.S
    (fun k => U.C (k+1)-V.C (k+1)) p u hθ (n.pos)
    hd.scale_le (U.changeLists_budget V) ⟨hd.P,hd.p⟩ ⟨hd.S,hd.s⟩ s hf hE hH
    (zero_le_one.trans hX) (M.principalCost_rate s hX hH hr hb hslots hε hp hcost)
    (M.principalExponent_rate s p hε hexp) hH₀ hw hun (D.levelFamily n)
    (fun _ hh => mem_filter.mpr ⟨hR hh,rfl⟩) hphysical hz

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
variable {d ℓ L B C₀ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance fineGoalIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def GridFits.ControlsFine {H : M.GridAccuracy B} (F : M.GridFits H L C₀)
    (ℓ D₀ : ℕ) (P E : ℝ) (s : IncidenceRates) : Prop :=
  ∀ {K N : ℕ} {n : BandLevel} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
  ∀ {J θ θ' Y Z : ℝ}, 1 ≤ J → ∀ hθ : 0 < θ, θ ≤ 1 → θ ≤ θ' →
  ∀ (U : M.ListResult ℓ K N D.H Y (P*(J/θ)^E)) (V : M.ListResult ℓ K N D.H Z (P*(J/θ')^E)),
    let r := ⌈P*(J/θ)^E⌉₊ + ⌈P*(J/θ')^E⌉₊
    let c := Fintype.card (Option M.verticalIndices)
    let W := (M.matrixBox (D₀*N)).image Prod.fst
    ∀ G : M.GridSelection L K r D.γ, G.FixedOnCubes D.R →
    (∀ first, FitTests.Common (U.changeLists V) W first F.m₀ G D.R B C₀) →
    (∀ h ∈ D.R, ∀ ξ, G.good h ξ →
      M.physicalProduct B true (grid D.γ (scale L K h.1) h) (scale L K h.1) ξ ⊆ M.matrixBox (D₀*N)) →
    (∀ h ∈ D.R, ∀ ξ, G.good h ξ → (D.levelFamily n).paddedComplete B h ξ) →
    ∀ u : ℕ, 0 < u →
    let hη := wholeEta_pos hθ r (2^u) c c
    Nonempty (FineControl s (2*J/θ) (M.bandVolume N) (n.σ) u
      (((D.levelFamily n).paddedDesign G B H.b u).fineCost B H.C H.p u hη))

end NilpotentActions.GradedModel
end
