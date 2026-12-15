module

public import Nilpotent.Incidence.RealKernel
public import Nilpotent.Operators.Truncation

/-!
# Window bounds
-/

@[expose] public section

noncomputable section
open Finset Multiplicative
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev OriginChartIndex := (ℤ × ℤ) × M.Vertical (R := ℤ)

def originChartBase (t : ℕ) (a : ℤ × ℤ) : M.Point ℤ :=
  M.yAxis (a.2*t)*M.xAxis (a.1*t)

def originChartAnchor (t : ℕ) (i : M.OriginChartIndex) : M.Point ℤ :=
  (M.verticalLatticeDilate t i.2).val * M.originChartBase t i.1

def originChartMap (t : ℕ) (a : ℤ × ℤ) : M.OriginChartIndex ≃ M.Point ℤ :=
  M.rowYX.trans (Equiv.mulRight (M.originChartBase t a))

def originChart (t : ℕ) (i : M.OriginChartIndex) : Finset (M.Point ℤ) :=
  (((Ico (0 : ℤ) t) ×ˢ (Ico (0 : ℤ) t)) ×ˢ M.translatedVerticalGridBox t i.2).map
    (M.originChartMap t i.1).toEmbedding

theorem originChart_card (t : ℕ) (i : M.OriginChartIndex) :
    (M.originChart t i).card = t^M.homogeneousDimension := by
  let _ := M.finiteIndex
  have hq : 2 ≤ M.homogeneousDimension := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({M.xIndex,M.yIndex} : Finset M.Index))
      (f := M.weight) (fun _ _ _ => Nat.zero_le _)
    simpa [M.distinct,M.xWeight,M.yWeight,homogeneousDimension] using h
  rw [originChart,card_map,card_product,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast,
    M.translatedVerticalGridBox_card,← sq,← pow_add,verticalDimension,Nat.add_sub_of_le hq]

theorem originChartMap_coordinates (t : ℕ) (a : ℤ × ℤ) (g : M.Point ℤ) :
    ((M.originChartMap t a).symm g).1 =
      ((M.horizontalHom g).toAdd.1-a.1*t,(M.horizontalHom g).toAdd.2-a.2*t) := by
  change (M.horizontalHom (g*(M.yAxis (a.2*t)*M.xAxis (a.1*t))⁻¹)).toAdd = _
  rw [map_mul (M.horizontalHom (R := ℤ)),map_inv (M.horizontalHom (R := ℤ)),map_mul (M.horizontalHom (R := ℤ)),
    M.horizontalHom_yAxis,M.horizontalHom_xAxis]
  simp [sub_eq_add_neg]
  rfl

theorem mem_originChart (t : ℕ) (a : ℤ × ℤ) (m : M.Vertical (R := ℤ)) (g : M.Point ℤ) :
    g ∈ M.originChart t (a,m) ↔
      ((M.horizontalHom g).toAdd.1 ∈ tileInterval t a.1 ∧
        (M.horizontalHom g).toAdd.2 ∈ tileInterval t a.2) ∧
      ((M.originChartMap t a).symm g).2 ∈ M.translatedVerticalGridBox t m := by
  rw [originChart,mem_map_equiv,mem_product,mem_product]
  dsimp only
  rw [M.originChartMap_coordinates]
  simp only [tileInterval_offset]

theorem originChart_partition {t : ℕ} (ht : 0 < t) (g : M.Point ℤ) :
    ∃! i, g ∈ M.originChart t i := by
  let a := ((M.horizontalHom g).toAdd.1/(t : ℤ),(M.horizontalHom g).toAdd.2/(t : ℤ))
  obtain ⟨m,hm,huniq⟩ := M.verticalGridBox_partition ht ((M.originChartMap t a).symm g).2
  refine ⟨(a,m),(M.mem_originChart t a m g).mpr
    ⟨⟨(mem_tileInterval_iff ht _ _).mpr rfl,(mem_tileInterval_iff ht _ _).mpr rfl⟩,hm⟩,?_⟩
  rintro ⟨b,p⟩ hp
  obtain ⟨⟨hx,hy⟩,hu⟩ := (M.mem_originChart t b p g).mp hp
  have he : b = a := Prod.ext ((mem_tileInterval_iff ht _ _).mp hx).symm
    ((mem_tileInterval_iff ht _ _).mp hy).symm
  subst b
  rw [huniq p hu]

theorem originChart_disjoint {t : ℕ} (ht : 0 < t) {i j : M.OriginChartIndex} (hne : i ≠ j) :
    Disjoint (M.originChart t i) (M.originChart t j) :=
  Finset.disjoint_left.mpr fun g hi hj => hne ((M.originChart_partition ht g).unique hi hj)

theorem originChart_overlap {t : ℕ} (ht : 0 < t) (S : Finset M.OriginChartIndex) (g : M.Point ℤ) :
    ((S.filter fun i => g ∈ M.originChart t i).card : ℝ) ≤ 1 := by
  have h : (S.filter fun i => g ∈ M.originChart t i).card ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => (M.originChart_partition ht g).unique
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  exact_mod_cast h

theorem originChart_radius {t : ℕ} (ht : 0 < t) (i : M.OriginChartIndex)
    {g : M.Point ℤ} (hg : g ∈ M.originChart t i) :
    M.gaugeDist (M.latticeReal g) (M.latticeReal (M.originChartAnchor t i)) ≤ M.productTileRadius*t := by
  obtain ⟨⟨⟨x,y⟩,u⟩,hp,rfl⟩ := mem_map.mp hg
  obtain ⟨hxy,hu⟩ := mem_product.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hx' := mem_Ico.mp hx
  have hy' := mem_Ico.mp hy
  have hsum : |(y:ℝ)|+|(x:ℝ)| ≤ 3*t := by
    exact_mod_cast (show |y|+|x| ≤ 3*(t : ℤ) by rw [abs_of_nonneg hy'.1,abs_of_nonneg hx'.1]; omega)
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hb := M.latticeGauge_mul (M.yAxis y) (M.xAxis x)
  rw [M.latticeGauge_coordinateAxis _ M.yWeight,M.latticeGauge_coordinateAxis _ M.xWeight] at hb
  have hv : M.latticeGauge (u*(M.verticalLatticeDilate t i.2)⁻¹).val ≤ t := by
    apply (M.gauge_le_iff _ (Nat.cast_nonneg _)).mpr
    intro j
    have hj := (M.mem_verticalGridBox ht _).mp ((M.mem_translatedVerticalGridBox _ _ _).mp hu) j
    change |((u*(M.verticalLatticeDilate t i.2)⁻¹).val.coord j : ℝ)| ≤ (t : ℝ)^M.weight j
    exact_mod_cast (abs_of_nonneg hj.1).trans_le hj.2.le
  rw [M.gaugeDist_latticeReal]
  change M.latticeGauge (M.yAxis y*M.xAxis x*u.val*M.originChartBase t i.1*
    ((M.verticalLatticeDilate t i.2).val*M.originChartBase t i.1)⁻¹) ≤ _
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_assoc (M.yAxis y*M.xAxis x)]
  refine (M.latticeGauge_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hsum hG)) hv) hG).trans_eq ?_
  unfold productTileRadius
  ring

theorem originChart_diameter {t : ℕ} (ht : 0 < t) (i : M.OriginChartIndex)
    {g h : M.Point ℤ} (hg : g ∈ M.originChart t i) (hh : h ∈ M.originChart t i) :
    M.gaugeDist (M.latticeReal g) (M.latticeReal h) ≤ M.productTileDiameter*t := by
  refine (M.gaugeDist_triangle _ (M.latticeReal (M.originChartAnchor t i)) _).trans ?_
  rw [M.gaugeDist_symm _ (M.latticeReal h),productTileDiameter,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (M.originChart_radius ht i hg)
    (M.originChart_radius ht i hh)) (zero_le_one.trans M.one_le_gaugeConstant)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Both vertical coordinates are translated on the right by the same w⁻¹.
The factor w is chosen before the two row coordinates. -/
theorem originChart_shift (m : M.Vertical (R := ℤ)) (ξ : M.verticalIndices → ℝ)
    (hξ : ξ ∈ M.verticalOriginCube m) :
    ∃ w : M.Vertical (R := ℝ), (∀ i, w.val.coord i ∈ Set.Ico (0:ℝ) 1) ∧
      ∀ z : M.Point ℝ, z*(M.verticalRealCoordinates ξ).val⁻¹ =
        z*(M.latticeReal m.val)⁻¹*w.val⁻¹ := by
  obtain ⟨w,hw,he⟩ := (M.mem_verticalOriginCube ξ m).mp hξ
  exact ⟨w,hw,fun z => by rw [← he,mul_inv_rev,mul_assoc]⟩

def originWindowRadius (A : ℝ) : ℝ := M.gaugeConstant*(M.gaugeConstant*(A+A)+A)

theorem originWindow_bound {A : ℝ} {X Y : ℝ} {u : M.Point ℝ}
    (hX : |X| ≤ A) (hY : |Y| ≤ A) (hu : M.gauge u ≤ A) :
    M.gauge (M.yAxis Y*M.xAxis X*u) ≤ M.originWindowRadius A ∧
    M.gauge (M.xAxis X*M.yAxis Y*u) ≤ M.originWindowRadius A := by
  have hx : M.gauge (M.xAxis X) ≤ A := (M.gauge_coordinateAxis _ M.xWeight _).trans_le hX
  have hy : M.gauge (M.yAxis Y) ≤ A := (M.gauge_coordinateAxis _ M.yWeight _).trans_le hY
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have h (x y : M.Point ℝ) (hx : M.gauge x ≤ A) (hy : M.gauge y ≤ A) :
      M.gauge (x*y*u) ≤ M.originWindowRadius A :=
    (M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add ((M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) hG)) hu) hG)
  exact ⟨h _ _ hy hx,h _ _ hx hy⟩

/-- A single enlargement of the chart at the representative works uniformly
over each origin cube. The radius parameter may be enlarged later. -/
theorem window_representatives {t n : ℕ} (ht : 0 < t) (htn : (t : ℝ) ≤ 2^n)
    (i : M.OriginChartIndex) {A : ℝ} (hA : 0 ≤ A)
    (ξ : M.verticalIndices → ℝ) (hξ : ξ ∈ M.verticalOriginCube i.2)
    (g : M.Point ℤ) (u : M.Point ℝ) (hu : M.gauge u ≤ A)
    (hg : M.latticeReal g = M.dilate (t : ℝ) u *
      (M.dilate (t : ℝ) (M.verticalRealCoordinates ξ).val * M.latticeReal (M.originChartBase t i.1))) :
    g ∈ M.representativeNeighborhood A n (M.originChartAnchor t i) := by
  apply M.shiftedNeighborhood i.2 (M.originChartBase t i.1) ht htn ξ hξ g
  rw [hg,gaugeDist,mul_inv_cancel_right,M.gauge_dilate (by positivity : 0 < (t:ℝ)),mul_comm]
  exact mul_le_mul hu htn (by positivity) hA


def originCubeIndex (ξ : M.verticalIndices → ℝ) : M.Vertical (R := ℤ) :=
  (M.verticalOriginCube_partition ξ).choose

theorem originCubeIndex_eq (ξ : M.verticalIndices → ℝ) (m : M.Vertical (R := ℤ))
    (h : ξ ∈ M.verticalOriginCube m) : M.originCubeIndex ξ = m :=
  (M.verticalOriginCube_partition ξ).unique (M.verticalOriginCube_partition ξ).choose_spec.1 h

def originFamilyWeight (t : ℕ) (S : Finset M.OriginChartIndex) (ξ : M.verticalIndices → ℝ) : ℝ≥0∞ :=
  ∑ _i ∈ S.filter (fun i => i.2 = M.originCubeIndex ξ), (t : ℝ≥0∞)^M.homogeneousDimension

theorem originFamilyWeight_integral (t : ℕ) (S : Finset M.OriginChartIndex) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ ξ, M.originFamilyWeight t S ξ) = (S.card : ℝ≥0∞)*t^M.homogeneousDimension := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let w (m : M.Vertical (R := ℤ)) :=
    ∑ i ∈ S.filter (fun i => i.2 = m), (t : ℝ≥0∞)^M.homogeneousDimension
  have h : ∀ m, ∀ ξ ∈ M.verticalOriginCube m, M.originFamilyWeight t S ξ = w m := by
    intro m ξ hξ
    rw [originFamilyWeight,M.originCubeIndex_eq ξ m hξ]
  rw [M.verticalOriginCube_weight _ w h,tsum_eq_sum (s := S.image Prod.snd)]
  · have he := sum_fiberwise_of_maps_to (s := S) (t := S.image Prod.snd) (g := Prod.snd)
      (fun i hi => mem_image_of_mem Prod.snd hi) (fun _ => (t : ℝ≥0∞)^M.homogeneousDimension)
    exact he.trans (by rw [sum_const,nsmul_eq_mul])
  · intro m hm
    apply sum_eq_zero
    intro i hi
    obtain ⟨his,hie⟩ := mem_filter.mp hi
    exact (hm (mem_image.mpr ⟨i,his,hie⟩)).elim

theorem originFamilyWeight_le (t : ℕ) (S : Finset M.OriginChartIndex)
    (m : M.Vertical (R := ℤ)) (ξ : M.verticalIndices → ℝ) (hξ : ξ ∈ M.verticalOriginCube m) :
    M.originFamilyWeight t S ξ ≤
      ∑ i ∈ S.filter (fun i => i.2 = m), ((M.originChart t i).card : ℝ≥0∞) := by
  simp only [originFamilyWeight,M.originCubeIndex_eq ξ m hξ,M.originChart_card,Nat.cast_pow]
  exact le_rfl

theorem originFamily_level {t : ℕ} (ht : 0 < t) (S : Finset M.OriginChartIndex)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (g : M.Point ℝ)
    (hw : ∀ i ∈ S, ∃ y : M.Point ℝ, M.gaugeDist y g ≤ A*D ∧
      ∀ z ∈ M.originChart t i, M.gaugeDist (M.latticeReal z) y ≤ A*D) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ ξ, M.originFamilyWeight t S ξ) ≤ ENNReal.ofReal
      (M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension) := by
  simpa only [mul_one] using M.shiftedList_level S Prod.snd (M.originChart t) (M.originFamilyWeight t S)
    (M.originFamilyWeight_le t S) hA hD zero_le_one (M.originChart_overlap ht S) g hw


/-- The enlarged membership test is common to the full origin cube. -/
theorem originChart_subset {A : ℝ} (hA : M.productTileRadius ≤ A)
    {t n : ℕ} (ht : 0 < t) (htn : (t : ℝ) ≤ 2^n) (i : M.OriginChartIndex)
    {z : M.Point ℤ} (hz : z ∈ M.originChart t i) :
    z ∈ M.representativeNeighborhood A n (M.originChartAnchor t i) := by
  change M.gaugeDist (M.latticeReal z) (M.latticeReal (M.originChartAnchor t i)) <
    M.gaugeConstant*(A+1)*2^n
  have ha := M.productTileRadius_nonneg.trans hA
  refine (M.originChart_radius ht i hz).trans_lt ?_
  refine (mul_le_mul hA htn (Nat.cast_nonneg _) ha).trans_lt ?_
  exact mul_lt_mul_of_pos_right ((lt_add_one A).trans_le
    (le_mul_of_one_le_left (by positivity) M.one_le_gaugeConstant)) (by positivity)

theorem originFamily_packing {A : ℝ} (hA : M.productTileRadius ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) {R P : ℝ}, 2^m ≤ R → 0 ≤ P → ∀ (g : M.Point ℝ)
      (T : Finset M.CellLabel) (I : Finset ℕ), (∀ n ∈ I, n ≤ m) →
      (∀ p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension) →
      ∀ (S : ℕ → Finset M.OriginChartIndex) (t : ℕ → ℕ),
      (∀ n ∈ I, 0 < t n) → (∀ n ∈ I, (t n : ℝ) ≤ 2^n) →
      let U := fun n i => M.representativeNeighborhood A n (M.originChartAnchor (t n) i)
      (∀ n ∈ I, ∀ i ∈ S n, M.markCrossing T n (U n i)) →
      (∀ n ∈ I, ∀ i ∈ S n, ∀ x ∈ U n i, M.gaugeDist (M.latticeReal x) g ≤ R) →
      letI := M.finiteIndex
      letI : Fintype M.verticalIndices := Fintype.ofFinite _
      (∑ n ∈ I, ∫⁻ ξ, M.originFamilyWeight (t n) (S n) ξ) ≤
        ENNReal.ofReal (C*(P+1)*R^M.homogeneousDimension) := by
  have ha := M.productTileRadius_nonneg.trans hA
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have hD : 0 < 2*M.gaugeConstant^2*(A+1) := by positivity
  obtain ⟨C,hC,h⟩ := M.shiftedList_local (ι := M.OriginChartIndex) hD
  refine ⟨C,hC,?_⟩
  intro m R P hR hP g T I hn hmass S t ht ht' U hc hu
  have hd : ∀ n ∈ I, ∀ i ∈ S n, ∀ z ∈ M.originChart (t n) i, ∀ x ∈ U n i,
      M.gaugeDist (M.latticeReal x) (M.latticeReal z) < 2*M.gaugeConstant^2*(A+1)*2^n :=
    fun n hni i _ _ hz _ hx => M.representativeNeighborhood_diameter n _ hx
      (M.originChart_subset hA (ht n hni) (ht' n hni) i hz)
  simpa only [mul_one] using h m hR hP g T I hn hmass S (fun _ => Prod.snd)
    (fun n => M.originChart (t n)) (fun n => M.originFamilyWeight (t n) (S n)) U
    (fun n _ => M.originFamilyWeight_le _ _) hc hu hd 1 zero_le_one
    (fun n hni => M.originChart_overlap (ht n hni) (S n))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type u} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The product factors are pulled back separately from the two normalized row coordinates. -/
def bandCutoff (u : M.IncidenceRow → ℝ × M.CutoffVertical) (v : M.IncidenceRow → ℝ)
    (e : M.Point ℤ) : ℂ :=
  M.incidenceCutoff (u (M.incidenceRowX e)).1 (v (M.incidenceRowY e)) (u (M.incidenceRowX e)).2

omit [M.AxisLaws] [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- Multiplication on incident edges becomes left and right multiplication on the matrix. -/
theorem band_expansion {I : Type*} [Fintype I] (S : Finset (M.Point ℤ))
    (J H : M.Point ℤ → ℂ) (t : ℝ) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow)
    (f g : I → M.IncidenceRow → ℂ)
    (he : ∀ e ∈ S, J e = ∑ i, f i (M.incidenceRowX e) * g i (M.incidenceRowY e)) :
    M.incidenceWindow S (fun e => J e * H e) t x y =
      ∑ i, vertexWeighted (f i ∘ x) (g i ∘ y) (M.incidenceWindow S H t x y) := by
  ext a b
  simp only [Matrix.sum_apply,vertexWeighted,Function.comp_apply,incidenceWindow,incidenceEntry,
    mul_sum,sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun e h => ?_
  by_cases hxy : M.incidenceRowX e = x a ∧ M.incidenceRowY e = y b
  · simp only [he e h,hxy.1,hxy.2,sum_mul,sum_div,true_and,ite_true]
    exact sum_congr rfl fun i _ => by ring
  · simp [hxy]

set_option maxHeartbeats 1000000 in
theorem band_cutoff_bounds :
    ∃ K ≥ (0:ℝ), ∀ u v,
      (∀ e, ‖M.bandCutoff u v e‖ ≤ K) ∧
      ∀ {X Y : Type u} [Fintype X] [Fintype Y] [DecidableEq Y]
        (S : Finset (M.Point ℤ)) (H : M.Point ℤ → ℂ) (t : ℝ)
        (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow),
        tileCountingNorm (M.incidenceWindow S (fun e => M.bandCutoff u v e * H e) t x y) ≤
          K * tileCountingNorm (M.incidenceWindow S H t x y) := by
  let := M.finiteIndex
  obtain ⟨I,fI,a,b,ha,hb,he⟩ := M.cutoff_expansion_scalar
  choose P hP using fun i => (ha i).1
  choose Q hQ using fun i => (hb i).1
  have hp (i) : 0 ≤ P i := (norm_nonneg _).trans (hP i (0,0))
  have hq (i) : 0 ≤ Q i := (norm_nonneg _).trans (hQ i 0)
  refine ⟨∑ i, P i * Q i,sum_nonneg fun i _ => mul_nonneg (hp i) (hq i),?_⟩
  intro u v
  let f (i : I) (r : M.IncidenceRow) : ℂ := a i (u r)
  let g (i : I) (r : M.IncidenceRow) : ℂ := b i (v r)
  have hf (i r) : ‖f i r‖ ≤ P i := by simpa only [f,Complex.norm_real] using hP i (u r)
  have hg (i r) : ‖g i r‖ ≤ Q i := by simpa only [g,Complex.norm_real] using hQ i (v r)
  have hw (e) : M.bandCutoff u v e = ∑ i, f i (M.incidenceRowX e)*g i (M.incidenceRowY e) := by
    simp only [bandCutoff,he,Complex.ofReal_sum,Complex.ofReal_mul,f,g,Prod.mk.eta]
  constructor
  · intro e
    rw [hw]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hf i _) (hg i _) (norm_nonneg _) (hp i)
  · intro X Y _ _ _ S H t x y
    rw [M.band_expansion S _ H t x y f g (fun e _ => hw e),sum_mul]
    refine (tileCountingNorm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    exact vertexWeighted_norm _ _ _ (hp i) (hq i) (fun k => hf i (x k)) (fun k => hg i (y k))

/-- Residual estimate on each cell meeting the chart at center g. -/
def BandResidual (n : ℕ) (g : M.Point ℝ) (A : ℝ) (x : X → M.IncidenceRow)
    (y : Y → M.IncidenceRow) (U F : M.Point ℤ → ℂ) (r : ℝ) : Prop :=
  ∀ p, (∃ e ∈ M.digitCell n p, M.gaugeDist (M.latticeReal e) g ≤ A*(2:ℝ)^n) →
    tileCountingNorm (M.incidenceWindow (M.latticeCellFinset n p) (fun e => U e - F e)
      ((2:ℝ)^n) x y) ≤ r

theorem empty_bandResidual (n : ℕ) (g : M.Point ℝ) (A : ℝ) (x : X → M.IncidenceRow)
    (y : Y → M.IncidenceRow) (hx : Function.Injective x) (hy : Function.Injective y)
    (U : M.Point ℤ → ℂ) (hU : ∀ e, ‖U e‖ ≤ 1) :
    M.BandResidual n g A x y U 0 1 := by
  intro p _
  simpa only [Pi.zero_apply,sub_zero,tileCountingNorm] using
    M.emptyCellResidual n p U x y hx hy (fun e _ => hU e)

omit [M.AxisLaws] in
theorem bandResidual_sub {n : ℕ} {g : M.Point ℝ} {A : ℝ} {x : X → M.IncidenceRow}
    {y : Y → M.IncidenceRow} {U F G : M.Point ℤ → ℂ} {r s : ℝ}
    (hF : M.BandResidual n g A x y U F r) (hG : M.BandResidual n g A x y U G s)
    (p : M.Point ℤ) (hp : ∃ e ∈ M.digitCell n p, M.gaugeDist (M.latticeReal e) g ≤ A*(2:ℝ)^n) :
    tileCountingNorm (M.incidenceWindow (M.latticeCellFinset n p) (fun e => F e - G e)
      ((2:ℝ)^n) x y) ≤ s + r := by
  let T (J : M.Point ℤ → ℂ) := M.incidenceWindow (M.latticeCellFinset n p) J ((2:ℝ)^n) x y
  have he : T (fun e => F e-G e) = T (fun e => U e-G e) - T (fun e => U e-F e) := by
    ext i j
    simp only [T,incidenceWindow,incidenceEntry,Matrix.sub_apply,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    split <;> ring
  change tileCountingNorm (T _) ≤ _
  rw [he,tileCountingNorm,map_sub,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hG p hp) (hF p hp))

set_option maxHeartbeats 1000000 in
/-- Restriction to an arbitrary pair of row sets. The constant is chosen before
the sets, both approximations and their accuracies. -/
theorem window_band_error {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ {X Y : Type u} [Fintype X] [Fintype Y] [DecidableEq Y]
      {n : ℕ} {g : M.Point ℝ} {t : ℝ}, 0 < t → (2:ℝ)^n ≤ L*t →
      ∀ (S : Finset (M.Point ℤ)) {U F G : M.Point ℤ → ℂ}
        {x : X → M.IncidenceRow} {y : Y → M.IncidenceRow} {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      (∀ i j e, M.incidenceRowX e = x i → M.incidenceRowY e = y j →
        e ∈ S ∧ M.gaugeDist (M.latticeReal e) g ≤ A*(2:ℝ)^n) →
      M.BandResidual n g A x y U F r → M.BandResidual n g A x y U G s →
      tileCountingNorm (M.incidenceWindow S (fun e => F e - G e) t x y) ≤ C * (s+r) := by
  obtain ⟨N,hN,hMeet⟩ := M.digitCells_meeting hA
  refine ⟨L*N,mul_nonneg hL hN,?_⟩
  intro X Y _ _ _ n g t ht hscale S U F G x y r s hr hs hwin hf hg
  obtain ⟨T,hT,hmem⟩ := hMeet n g
  let H (e) := F e-G e
  let B (p) := M.incidenceWindow (M.latticeCellFinset n p) H ((2:ℝ)^n) x y
  have he : M.incidenceWindow S H t x y = (((2:ℝ)^n/t : ℝ) : ℂ) • ∑ p ∈ T, B p := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,B,incidenceWindow]
    exact M.incidenceEntry_cellSum n T S H t _ _ (fun e h₁ h₂ =>
      ⟨(hwin i j e h₁ h₂).1,(hmem _).mpr ⟨e,(M.digitAddress_eq_iff n e _).mp rfl,
        (hwin i j e h₁ h₂).2⟩⟩)
  have hb : tileCountingNorm (∑ p ∈ T, B p) ≤ N*(s+r) := by
    refine (tileCountingNorm_sum_le _ _).trans ((sum_le_sum fun p hp =>
      M.bandResidual_sub hf hg p ((hmem p).mp hp)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hT (add_nonneg hs hr)
  change tileCountingNorm (M.incidenceWindow S H t x y) ≤ _
  rw [he,tileCountingNorm,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul ((div_le_iff₀ ht).mpr hscale) hb (norm_nonneg _) hL).trans_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Y : Type*}

/-- A missing slot is filled by a zero pair before the second field is conjugated. -/
def bandPair (A : List ((X → ℂ) × (Y → ℂ))) (i : ℕ) := A[i]?.getD (0,0)

def bandListBound (N : ℕ) (A : List ((X → ℂ) × (Y → ℂ))) : Prop :=
  A.length ≤ N ∧ ∀ p ∈ A, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1

theorem bandPair_norm {A : List ((X → ℂ) × (Y → ℂ))} {N : ℕ} (h : bandListBound N A)
    (i : ℕ) : (∀ x, ‖(bandPair A i).1 x‖ ≤ 1) ∧ ∀ y, ‖(bandPair A i).2 y‖ ≤ 1 := by
  unfold bandPair
  cases e : A[i]? with
  | none => simp
  | some p => exact h.2 p (List.mem_of_getElem? e)

theorem bandPair_sum {A : List ((X → ℂ) × (Y → ℂ))} {N : ℕ} (h : A.length ≤ N)
    (x : X) (y : Y) :
    (A.map fun p => p.1 x * p.2 y).sum =
      ∑ i : Fin N, (bandPair A i).1 x * (bandPair A i).2 y := by
  let f (i : ℕ) := (bandPair A i).1 x * (bandPair A i).2 y
  calc
    _ = ((List.ofFn fun i : Fin A.length => A[i]).map fun p => p.1 x * p.2 y).sum := by
      have h' : (List.ofFn fun i : Fin A.length => A[i]) = A := List.ofFn_getElem
      rw [h']
    _ = ∑ i ∈ range A.length, f i := by
      rw [List.map_ofFn,List.sum_ofFn,← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by simp [f,bandPair,i.isLt]
    _ = ∑ i ∈ range N, f i := by
      apply sum_subset (range_mono h)
      intro i _ hi
      have hi' : A.length ≤ i := le_of_not_gt (mt mem_range.mpr hi)
      simp [f,bandPair,List.getElem?_eq_none hi']
    _ = _ := (Fin.sum_univ_eq_sum_range f N).symm

theorem bandList_sub {A B : List ((X → ℂ) × (Y → ℂ))} {N N' : ℕ}
    (ha : bandListBound N A) (hb : bandListBound N' B) :
    bandListBound (N+N') (subtractReportedLists A B) := by
  refine ⟨?_,subtractReportedLists_bounds A B ha.2 hb.2⟩
  simpa [subtractReportedLists] using Nat.add_le_add ha.1 hb.1

namespace GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

abbrev BandList := List ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ))

def bandKernel (A : M.Point ℤ → M.BandList) (e : M.Point ℤ) : ℂ :=
  ((A e).map fun p => p.1 (M.incidenceRowX e) * p.2 (M.incidenceRowY e)).sum

omit [M.AxisLaws] in
theorem bandKernel_norm {A B : M.Point ℤ → M.BandList} {N N' : ℕ} (e : M.Point ℤ)
    (ha : bandListBound N (A e)) (hb : bandListBound N' (B e)) :
    ‖M.bandKernel A e - M.bandKernel B e‖ ≤ ((N+N' : ℕ):ℝ) := by
  have h := bandList_sub ha hb
  unfold bandKernel
  rw [← subtractReportedLists_sum,bandPair_sum h.1]
  refine (norm_sum_le _ _).trans ?_
  have hv (i : Fin (N+N')) : ‖(bandPair (subtractReportedLists (A e) (B e)) i).1
      (M.incidenceRowX e) * (bandPair (subtractReportedLists (A e) (B e)) i).2
      (M.incidenceRowY e)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul ((bandPair_norm h i).1 _) ((bandPair_norm h i).2 _)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa using sum_le_sum (s := univ) (fun i _ => hv i)

omit [M.AxisLaws] in
/-- On a good chart the list is independent of the incident edge. Both signs
are absorbed on the first row, and the second row uses the conjugate convention. -/
theorem window_band_products {X Y : Type u} {S : Finset (M.Point ℤ)} {A B : M.Point ℤ → M.BandList}
    {N N' : ℕ} {L L' : M.BandList} (hL : bandListBound N L) (hL' : bandListBound N' L')
    (hA : ∀ e ∈ S, A e = L) (hB : ∀ e ∈ S, B e = L')
    (t : ℝ) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) (W : M.Point ℤ → ℂ) :
    ∃ f g : Fin (N+N') → M.IncidenceRow → ℂ,
      (∀ i r, ‖f i r‖ ≤ 1) ∧ (∀ i r, ‖g i r‖ ≤ 1) ∧
      M.incidenceWindow S (fun e => W e*(M.bandKernel A e - M.bandKernel B e)) t x y =
        ∑ i, vertexWeighted (f i ∘ x) (fun j => star (g i (y j))) (M.incidenceWindow S W t x y) := by
  let D := subtractReportedLists L L'
  have hD := bandList_sub hL hL'
  let f (i : Fin (N+N')) := (bandPair D i).1
  let g (i : Fin (N+N')) (r) := star ((bandPair D i).2 r)
  refine ⟨f,g,fun i r => (bandPair_norm hD i).1 r,fun i r => ?_,?_⟩
  · rw [show g i r = star ((bandPair D i).2 r) from rfl,norm_star]
    exact (bandPair_norm hD i).2 r
  · have h : ∀ e ∈ S, M.bandKernel A e - M.bandKernel B e =
        ∑ i : Fin (N+N'), f i (M.incidenceRowX e) * star (g i (M.incidenceRowY e)) := by
      intro e he
      unfold bandKernel
      rw [hA e he,hB e he,← subtractReportedLists_sum,bandPair_sum hD.1]
      simp only [f,g,D,star_star]
    simp_rw [mul_comm (W _)]
    exact M.band_expansion S _ W t x y f (fun i r => star (g i r)) h

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem singularPower_even_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (A : E →ₗ[ℂ] F) {m : ℕ} (hm : 1 ≤ m) :
    (singularPower (2*m) A)^(2*m) = ∑ i : SingularIndex E, A.singularValues i^(2*m) := by
  have h := (trace_adjoint_mul_even A hm).symm.trans (trace_adjoint_mul_pow A m)
  rw [← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

namespace GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- Moving the center to the origin only relabels the physical rows. -/
theorem band_translate {X Y : Type u} (S : Finset (M.Point ℤ))
    (H : M.Point ℤ → ℂ) (t : ℝ) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow)
    (a : M.Point ℤ) :
    M.incidenceWindow S H t x y =
      M.incidenceWindow (S.map (Equiv.mulRight a⁻¹).toEmbedding) (fun e => H (e*a)) t
        (M.incidenceRowX_translate a⁻¹ ∘ x) (M.incidenceRowY_translate a⁻¹ ∘ y) := by
  ext i j
  simp only [incidenceWindow,incidenceEntry,sum_map,Equiv.toEmbedding_apply,show ∀ z, (Equiv.mulRight a⁻¹) z = z*a⁻¹ from fun _ => rfl,
    Function.comp_apply,inv_mul_cancel_right,← M.incidenceRowX_translate_apply,
    ← M.incidenceRowY_translate_apply,Equiv.apply_eq_iff_eq]

omit [M.AxisLaws] in
theorem band_center {B t : ℝ} (hB : 1 ≤ B) (ht : 1 ≤ t)
    (S : Finset (M.Point ℤ)) (g : M.Point ℝ)
    (hS : ∀ e ∈ S, M.gaugeDist (M.latticeReal e) g ≤ B*t) :
    ∃ a : M.Point ℤ, ∀ e ∈ S, ∀ b,
      |(M.cycleCoord b (e*a⁻¹) : ℝ)| ≤ (2*M.gaugeConstant*B)*t := by
  rcases S.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · exact ⟨1,by simp [h]⟩
  refine ⟨a,?_⟩
  intro e he b
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hdist := (M.gaugeDist_triangle (M.latticeReal e) g (M.latticeReal a))
  rw [M.gaugeDist_symm g (M.latticeReal a),M.gaugeDist_latticeReal] at hdist
  have hd : M.latticeGauge (e*a⁻¹) ≤ (2*M.gaugeConstant*B)*t :=
    hdist.trans ((mul_le_mul_of_nonneg_left (add_le_add (hS e he) (hS a ha)) hG).trans_eq (by ring))
  have hc (i) := (M.mem_latticeAxisInterval _ i _).mp ((M.latticeGauge_le_iff _
    (by positivity)).mp hd i)
  cases b
  · simpa only [cycleCoord,Bool.false_eq_true,ite_false,M.xWeight,pow_one] using hc M.xIndex
  · simpa only [cycleCoord,ite_true,M.yWeight,pow_one] using hc M.yIndex

variable [M.BracketLaws]

set_option maxHeartbeats 1300000 in
/-- The Schatten constant on a ball of radius B t is uniform in its real center
and in the two row sets. Only the supremum of the edge weight enters. -/
theorem band_schatten {B : ℝ} (hB : 1 ≤ B) :
    ∃ m : ℕ, m ≥ 4 ∧ ∃ C ≥ (0:ℝ), ∀ {X Y : Type u} [Fintype X] [Fintype Y] {t : ℝ}, 1 ≤ t →
      ∀ (S : Finset (M.Point ℤ)) (g : M.Point ℝ)
        (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) (H : M.Point ℤ → ℂ) {K : ℝ},
      (∀ e ∈ S, M.gaugeDist (M.latticeReal e) g ≤ B*t) →
      Function.Injective x → Function.Injective y → 0 ≤ K → (∀ e ∈ S, ‖H e‖ ≤ K) →
      singularPower (2*m) (M.incidenceWindow S H t x y).toEuclideanLin ≤ C*K := by
  let := M.finiteIndex
  let R := 2*M.gaugeConstant*B
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let W := (3:ℝ)^Fintype.card M.Index * R^M.homogeneousDimension
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨m,hm,C,hC,hSch⟩ := M.incidenceSchatten hR hW
  have hp : (2*m : ℕ) ≠ 0 := by omega
  refine ⟨m,hm,(C*W)^(((2*m:ℕ):ℝ)⁻¹),by positivity,?_⟩
  intro X Y fX fY t ht S g x y H K hS hx hy hK hH
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨a,ha⟩ := M.band_center hB ht S g hS
  let S' := S.map (Equiv.mulRight a⁻¹).toEmbedding
  let H' (e : M.Point ℤ) := H (e*a)
  have hcoord : ∀ e ∈ S', ∀ b, |(M.cycleCoord b e : ℝ)| ≤ R*t := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_map.mp he
    exact ha w hw
  have hmass : (t^M.homogeneousDimension)⁻¹*S'.card ≤ W := by
    have hc := M.lattice_count_real_center (one_le_mul_of_one_le_of_one_le hB ht) g S hS
    rw [show S'.card = S.card from card_map _,inv_mul_le_iff₀ (by positivity)]
    refine hc.trans_eq ?_
    dsimp [W,R]
    rw [← mul_assoc (2*M.gaugeConstant) B t,mul_pow]
    ring
  have hv : ∑ e ∈ S', ‖H' e‖^(2*m) ≤ (S'.card:ℝ)*K^(2*m) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun e he => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    obtain ⟨w,hw,rfl⟩ := mem_map.mp he
    simpa only [H',Equiv.toEmbedding_apply,show ∀ z, (Equiv.mulRight a⁻¹) z = z*a⁻¹ from fun _ => rfl,inv_mul_cancel_right] using hH w hw
  rw [M.band_translate S H t x y a]
  apply le_of_pow_le_pow_left₀ hp (by positivity)
  rw [singularPower_even_eq _ (by omega),mul_pow,Real.rpow_inv_natCast_pow (mul_nonneg hC hW) hp]
  refine (hSch ht S' H' hcoord hmass _ _ ((M.incidenceRowX_translate a⁻¹).injective.comp hx)
    ((M.incidenceRowY_translate a⁻¹).injective.comp hy)).1.trans ?_
  rw [mul_assoc C W]
  apply mul_le_mul_of_nonneg_left _ hC
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (t^M.homogeneousDimension)⁻¹)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmass (by positivity))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] [M.AxisLaws]

/-- Geometric data from the product covers. The represented rows and columns
need not fill the enlargement of the chart. -/
structure BandChart (B c t : ℝ) where
  g : M.Point ℝ
  X : Finset M.IncidenceRow
  Y : Finset M.IncidenceRow
  K : Finset ℤ
  S : Finset (M.Point ℤ)
  edges : ∀ e ∈ S, M.gaugeDist (M.latticeReal e) g ≤ B*t
  full : ∀ i : X, ∀ j : Y, ∀ e, M.incidenceRowX e = i.val → M.incidenceRowY e = j.val → e ∈ S
  left : ∀ p ∈ X ×ˢ K, M.gaugeDist (M.matrixPoint .P p) g ≤ B*t
  right : ∀ p ∈ Y ×ˢ K, M.gaugeDist (M.matrixPoint .S p) g ≤ B*t
  volumeP : c*t^M.homogeneousDimension ≤ ((X ×ˢ K).card : ℝ)
  volumeS : c*t^M.homogeneousDimension ≤ ((Y ×ˢ K).card : ℝ)

variable [M.BracketLaws]

set_option maxHeartbeats 1800000 in
/-- Both errors are estimated before expanding the new and old lists. The
Schatten bound alone pays for the lengths of the lists. -/
theorem window_band_norms {B c J : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (hJ : 0 ≤ J) :
    ∃ m : ℕ, 4 ≤ m ∧ ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ),
    ∀ {L : ℕ} (hL : 2 ≤ L) (N k n : ℕ) (Z : M.BandChart B c (scale L N k))
      (U : M.Point ℤ → ℂ) (A A' : M.Point ℤ → M.BandList)
      (u : M.IncidenceRow → ℝ × M.CutoffVertical) (v : M.IncidenceRow → ℝ)
      (P S : M.EntryKernel) {r r' : ℕ} {θ θ' σ : ℝ},
      0 ≤ θ → θ ≤ θ' → θ' ≤ 2*θ → 0 ≤ σ →
      (scale L N k : ℝ) ≤ J*(2:ℝ)^n → (2:ℝ)^n ≤ J*scale L N k →
      (∀ e ∈ Z.S, bandListBound r (A e)) → (∀ e ∈ Z.S, bandListBound r' (A' e)) →
      M.BandResidual n Z.g (B*J) (fun i : Z.X => i.val) (fun j : Z.Y => j.val)
        U (M.bandKernel A) θ →
      M.BandResidual n Z.g (B*J) (fun i : Z.X => i.val) (fun j : Z.Y => j.val)
        U (M.bandKernel A') θ' →
      let T := M.incidenceWindow Z.S
        (fun e => M.bandCutoff u v e*(M.bandKernel A e - M.bandKernel A' e))
        (scale L N k) (fun i : Z.X => i.val) (fun j : Z.Y => j.val)
      tileCountingNorm T ≤ C*θ ∧ singularPower (2*m) T.toEuclideanLin ≤ D*(r+r':ℕ) ∧
      tileProbabilityNorm (entryMatrix Z.X Z.K (M.truncateLevels .P hL N P σ (k+1))) +
      tileProbabilityNorm (entryMatrix Z.Y Z.K (M.truncateLevels .S hL N S σ (k+1))) ≤
        (2*M.productWindowNormConstant B c)*σ := by
  have hB₀ := zero_le_one.trans hB
  obtain ⟨m,hm,C,hC,hSch⟩ := M.band_schatten hB
  obtain ⟨D,hD,hErr⟩ := M.window_band_error (mul_nonneg hB₀ hJ) hJ
  obtain ⟨K,hK,hCut⟩ := M.band_cutoff_bounds
  refine ⟨m,hm,K*D*3,by positivity,C*K,by positivity,?_⟩
  intro L hL N k n Z U A A' u v P S r r' θ θ' σ hθ hθ₀ hθ₁ hσ hscale hscale' ha hb hf hg T
  have ht : (1:ℝ) ≤ scale L N k := by
    exact_mod_cast (show 1 ≤ scale L N k from Nat.succ_le_of_lt (truncationScale_pos hL N k))
  let x (i : Z.X) := i.val
  let y (j : Z.Y) := j.val
  let H (e) := M.bandKernel A e - M.bandKernel A' e
  have hwin (i : Z.X) (j : Z.Y) (e) (hx : M.incidenceRowX e = x i)
      (hy : M.incidenceRowY e = y j) :
      e ∈ Z.S ∧ M.gaugeDist (M.latticeReal e) Z.g ≤ B*J*(2:ℝ)^n := by
    have he := Z.full i j e hx hy
    exact ⟨he,(Z.edges e he).trans ((mul_le_mul_of_nonneg_left hscale hB₀).trans_eq
      (mul_assoc B J _).symm)⟩
  refine ⟨?_,?_,?_⟩
  · have h := hErr (zero_lt_one.trans_le ht) hscale' Z.S hθ (hθ.trans hθ₀) hwin hf hg
    refine ((hCut u v).2 Z.S H _ x y).trans ((mul_le_mul_of_nonneg_left h hK).trans ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show θ'+θ ≤ 3*θ by linarith) hD) hK).trans_eq (by ring)
  · rw [mul_assoc C K]
    apply hSch ht Z.S Z.g x y _ Z.edges Subtype.val_injective Subtype.val_injective (by positivity)
    intro e he
    rw [norm_mul]
    exact mul_le_mul ((hCut u v).1 e) (M.bandKernel_norm e (ha e he) (hb e he)) (norm_nonneg _) hK
  · exact (add_le_add
      (M.truncateLevels_window_norm .P hL N k P hσ Z.X Z.K hB₀ hc Z.g Z.left Z.volumeP)
      (M.truncateLevels_window_norm .S hL N k S hσ Z.Y Z.K hB₀ hc Z.g Z.right Z.volumeS)).trans_eq
        (by ring)

end NilpotentActions.GradedModel
end
