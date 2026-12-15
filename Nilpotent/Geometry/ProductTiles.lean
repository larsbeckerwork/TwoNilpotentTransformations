module

public import Nilpotent.Incidence.VerticalCoordinates

/-!
# Product tiles
-/

@[expose] public section

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions

inductive ProductTileSide
  | P
  | S

/-- Grid intervals for the fixed partitions. The column grid is shared by both sides. -/
def tileInterval (s : ℕ) (i : ℤ) : Finset ℤ :=
  Ico (i * s) ((i+1) * s)

@[simp] theorem tileInterval_card (s : ℕ) (i : ℤ) : (tileInterval s i).card = s := by
  rw [tileInterval,Int.card_Ico,show (i+1)*(s:ℤ)-i*s = s by ring,Int.toNat_natCast]

theorem mem_tileInterval_iff {s : ℕ} (hs : 0 < s) (x i : ℤ) :
    x ∈ tileInterval s i ↔ x / (s : ℤ) = i := by
  have hp : 0 < (s : ℤ) := by positivity
  rw [tileInterval,mem_Ico,← Int.le_ediv_iff_mul_le hp,← Int.ediv_lt_iff_lt_mul hp]
  omega

theorem tileInterval_offset (s : ℕ) (x i : ℤ) :
    x - i*s ∈ Ico (0 : ℤ) s ↔ x ∈ tileInterval s i := by
  rw [tileInterval,mem_Ico,mem_Ico,add_mul,one_mul]
  omega

theorem tileInterval_nested {s t : ℕ} (h : s ∣ t) {i j z : ℤ}
    (hf : z ∈ tileInterval s i) (hc : z ∈ tileInterval t j) :
    tileInterval s i ⊆ tileInterval t j := by
  obtain ⟨m,rfl⟩ := h
  intro z' hz'
  simp only [tileInterval,mem_Ico,Nat.cast_mul] at hf hc hz' ⊢
  have hs : 0 ≤ (s : ℤ) := by positivity
  have hlo : j * m ≤ i := by
    by_contra! ht
    have h' := mul_le_mul_of_nonneg_right (show i + 1 ≤ j * m by omega) hs
    linarith only [hf.2,hc.1,h']
  have hhi : i + 1 ≤ (j + 1) * m := by
    by_contra! ht
    have h' := mul_le_mul_of_nonneg_right (show (j + 1) * m ≤ i by omega) hs
    linarith only [hf.1,hc.2,h']
  constructor
  · linarith only [hz'.1,mul_le_mul_of_nonneg_right hlo hs]
  · linarith only [hz'.2,mul_le_mul_of_nonneg_right hhi hs]

theorem productTileColumns_nested {L K k l : ℕ} (hkl : k ≤ l) {i j z : ℤ}
    (hf : z ∈ tileInterval (scale L K l) i) (hc : z ∈ tileInterval (scale L K k) j) :
    tileInterval (scale L K l) i ⊆ tileInterval (scale L K k) j :=
  tileInterval_nested (pow_dvd_pow L (show K+1-l ≤ K+1-k by omega)) hf hc

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

structure ProductTileIndex where
  row : ℤ
  col : ℤ
  vertical : M.Vertical (R := ℤ)

/-- The horizontal coordinates are the endpoints `a,c` on the first side and
`b,c` on the second. The third endpoint is determined by `a+b+c = 0`. -/
def tileBaseAnchor (side : ProductTileSide) (a c : ℤ) : M.Point ℤ :=
  match side with
  | .P => M.yAxis (-a-c)*M.xAxis a
  | .S => M.xAxis (-a-c)*M.yAxis a

def productTileAnchor (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) : M.Point ℤ :=
  (M.verticalLatticeDilate s i.vertical).val * M.tileBaseAnchor side (i.row*s) (i.col*s)

def tileRecenter (side : ProductTileSide) (g : M.Point ℤ) : Equiv.Perm M.IncidenceRow :=
  match side with
  | .P => M.recenterRowsX g
  | .S => M.recenterRowsY g

theorem tileRecenter_base_fst (side : ProductTileSide) (a c : ℤ) (r : M.IncidenceRow) :
    (M.tileRecenter side (M.tileBaseAnchor side a c) r).1 = r.1-a := by
  cases side with
  | P =>
    change r.1-(M.horizontalHom (M.yAxis (-a-c)*M.xAxis a)).toAdd.1 = _
    simp [map_mul]
  | S =>
    change r.1-(M.horizontalHom (M.xAxis (-a-c)*M.yAxis a)).toAdd.2 = _
    simp [map_mul]

theorem tileRecenter_vertical (side : ProductTileSide) (g : M.Point ℤ)
    (w : M.Vertical (R := ℤ)) (r : M.IncidenceRow) :
    M.tileRecenter side (w.val*g) r =
      ((M.tileRecenter side g r).1,(M.tileRecenter side g r).2 * w⁻¹) := by
  have hw : M.horizontalHom (w.val*g) = M.horizontalHom g := by
    rw [map_mul,w.property,one_mul]
  obtain ⟨x,u⟩ := r
  cases side with
  | P =>
    apply Prod.ext
    · change x-(M.horizontalHom (w.val*g)).toAdd.1 = x-(M.horizontalHom g).toAdd.1
      rw [hw]
    · apply Subtype.ext
      change (M.xRecenterFactor (w.val*g) x).val * (w.val*g*u.val*(w.val*g)⁻¹) =
        (M.xRecenterFactor g x).val * (g*u.val*g⁻¹) * w.val⁻¹
      simp only [xRecenterFactor,hw]
      group
  | S =>
    apply Prod.ext
    · change x-(M.horizontalHom (w.val*g)).toAdd.2 = x-(M.horizontalHom g).toAdd.2
      rw [hw]
    · apply Subtype.ext
      change (M.yRecenterFactor (w.val*g) x).val * (w.val*g*u.val*(w.val*g)⁻¹) =
        (M.yRecenterFactor g x).val * (g*u.val*g⁻¹) * w.val⁻¹
      simp only [yRecenterFactor,hw]
      group

theorem productTile_normalized_vertical (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) :
    (M.scaledVerticalGrid s (M.tileRecenter side (M.productTileAnchor side s i) r).2).val =
      (M.scaledVerticalGrid s
        (M.tileRecenter side (M.tileBaseAnchor side (i.row*s) (i.col*s)) r).2).val *
          (M.latticeReal i.vertical.val)⁻¹ := by
  rw [productTileAnchor,M.tileRecenter_vertical]
  exact M.scaledVerticalGrid_translate hs _ _

def productTileRows (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :
    Finset M.IncidenceRow :=
  ((Ico (0 : ℤ) s) ×ˢ M.verticalGridBox s).map
    (M.tileRecenter side (M.productTileAnchor side s i)).symm.toEmbedding

def productTile (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :
    Finset (M.IncidenceRow × ℤ) :=
  M.productTileRows side s i ×ˢ tileInterval s i.col

theorem mem_productTileRows (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex)
    (r : M.IncidenceRow) :
    r ∈ M.productTileRows side s i ↔
      r.1 ∈ tileInterval s i.row ∧
      (M.tileRecenter side (M.productTileAnchor side s i) r).2 ∈ M.verticalGridBox s := by
  rw [productTileRows,mem_map_equiv,Equiv.symm_symm,mem_product]
  have hr : (M.tileRecenter side (M.productTileAnchor side s i) r).1 = r.1-i.row*s := by
    rw [productTileAnchor,M.tileRecenter_vertical]
    exact M.tileRecenter_base_fst side _ _ r
  rw [hr,tileInterval_offset]

theorem mem_productTile_iff_cube (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) (z : ℤ) :
    (r,z) ∈ M.productTile side s i ↔
      (r.1 ∈ tileInterval s i.row ∧ ∀ j,
        (M.scaledVerticalGrid s (M.tileRecenter side (M.productTileAnchor side s i) r).2).val.coord j ∈
          Set.Ico (0 : ℝ) 1) ∧ z ∈ tileInterval s i.col := by
  rw [productTile,mem_product,M.mem_productTileRows,M.mem_verticalGridBox_iff_cube hs]

theorem mem_productTile (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) (z : ℤ) :
    (r,z) ∈ M.productTile side s i ↔
      (r.1 / (s : ℤ) = i.row ∧
        (M.tileRecenter side (M.tileBaseAnchor side (i.row*s) (i.col*s)) r).2 ∈
          M.translatedVerticalGridBox s i.vertical) ∧ z / (s : ℤ) = i.col := by
  rw [productTile,mem_product,M.mem_productTileRows,mem_tileInterval_iff hs,mem_tileInterval_iff hs,
    productTileAnchor,M.tileRecenter_vertical,M.mem_translatedVerticalGridBox]

/-- Each physical matrix entry belongs to one tile. The label of the vertical
cube is computed after the two integer interval labels have been fixed. -/
theorem productTile_partition (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (r : M.IncidenceRow) (z : ℤ) : ∃! i, (r,z) ∈ M.productTile side s i := by
  let a := r.1 / (s : ℤ)
  let c := z / (s : ℤ)
  let g := M.tileBaseAnchor side (a*s) (c*s)
  obtain ⟨m,hm,huniq⟩ := M.verticalGridBox_partition hs (M.tileRecenter side g r).2
  refine ⟨⟨a,c,m⟩,(M.mem_productTile side hs _ r z).mpr ⟨⟨rfl,hm⟩,rfl⟩,?_⟩
  rintro ⟨a',c',m'⟩ h
  obtain ⟨⟨ha,hm'⟩,hc⟩ := (M.mem_productTile side hs _ r z).mp h
  change a = a' at ha
  change c = c' at hc
  subst a' c'
  rw [huniq m' hm']

def productTileAddress (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (r : M.IncidenceRow) (z : ℤ) : M.ProductTileIndex :=
  (M.productTile_partition side hs r z).exists.choose

theorem mem_productTile_iff_address (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) (z : ℤ) :
    (r,z) ∈ M.productTile side s i ↔ M.productTileAddress side hs r z = i := by
  have h := M.productTile_partition side hs r z
  have ha : (r,z) ∈ M.productTile side s (M.productTileAddress side hs r z) := h.exists.choose_spec
  exact ⟨h.unique ha, fun he => he ▸ ha⟩

theorem productTile_disjoint (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {i j : M.ProductTileIndex} (hij : i ≠ j) :
    Disjoint (M.productTile side s i) (M.productTile side s j) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨r,z⟩ hi hj
  exact hij ((M.productTile_partition side hs r z).unique hi hj)

theorem productTileRows_card (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :
    (M.productTileRows side s i).card = s^M.rowDimension := by
  let := M.finiteIndex
  have hq : 2 ≤ M.homogeneousDimension := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({M.xIndex,M.yIndex} : Finset M.Index))
      (f := M.weight) (fun _ _ _ => Nat.zero_le _)
    simpa [M.distinct,M.xWeight,M.yWeight,homogeneousDimension] using h
  rw [productTileRows,card_map,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast,
    M.verticalGridBox_card,← pow_succ',show M.verticalDimension+1 = M.rowDimension by
      unfold verticalDimension rowDimension; omega]

theorem productTile_card (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :
    (M.productTile side s i).card = s^M.homogeneousDimension := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  rw [productTile,card_product,M.productTileRows_card,tileInterval_card,← pow_succ,
    rowDimension,Nat.sub_add_cancel hq]

theorem productTile_probability (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) :
    (∑ _r ∈ M.productTileRows side s i, ((s : ℝ)^M.rowDimension)⁻¹) = 1 ∧
    (∑ _z ∈ tileInterval s i.col, (s : ℝ)⁻¹) = 1 := by
  constructor
  · rw [sum_const,nsmul_eq_mul,M.productTileRows_card,Nat.cast_pow,mul_inv_cancel₀]
    positivity
  · rw [sum_const,nsmul_eq_mul,tileInterval_card,mul_inv_cancel₀]
    positivity

theorem product_tiles (side : ProductTileSide) {s : ℕ} (hs : 0 < s) :
    (∀ r z, ∃! i, (r,z) ∈ M.productTile side s i) ∧
    ∀ i : M.ProductTileIndex, (M.productTileRows side s i).card = s^M.rowDimension ∧
      (tileInterval s i.col).card = s ∧ (M.productTile side s i).card = s^M.homogeneousDimension :=
  ⟨M.productTile_partition side hs,fun i =>
    ⟨M.productTileRows_card side s i,tileInterval_card s i.col,M.productTile_card side s i⟩⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev MatrixEntry := M.IncidenceRow × ℤ

/-- The group point represented by a physical row and column. -/
def productTilePoint (side : ProductTileSide) : M.MatrixEntry ≃ M.Point ℤ :=
  (Equiv.prodComm _ _).trans (match side with
    | .P => M.fullSliceYX
    | .S => M.fullSliceXY)

def matrixPoint (side : ProductTileSide) (p : M.MatrixEntry) : M.Point ℝ :=
  M.latticeReal (M.productTilePoint side p)

theorem productTileAnchor_horizontal (side : ProductTileSide) (s : ℕ) (i : M.ProductTileIndex) :
    (M.horizontalHom (M.productTileAnchor side s i)).toAdd =
      match side with
      | .P => (i.row*s,-(i.row*s)-i.col*s)
      | .S => (-(i.row*s)-i.col*s,i.row*s) := by
  rw [productTileAnchor,map_mul,(M.verticalLatticeDilate s i.vertical).property,one_mul]
  cases side <;> simp [tileBaseAnchor,map_mul]

/-- In the coordinates of its anchor the embedded entry has opposite
horizontal coordinate minus the sum of the row and column offsets. -/
theorem productTilePoint_recenter [M.AxisLaws] (side : ProductTileSide) (s : ℕ)
    (i : M.ProductTileIndex) (r : M.IncidenceRow) (z : ℤ) :
    M.productTilePoint side (r,z) * (M.productTileAnchor side s i)⁻¹ =
      M.tileBaseAnchor side (r.1-i.row*s) (z-i.col*s) *
        (M.tileRecenter side (M.productTileAnchor side s i) r).2.val := by
  have he : -r.1-z-(-(i.row*s)-i.col*s) = -(r.1-i.row*s)-(z-i.col*s) := by ring
  cases side with
  | P =>
    change M.rowYX ((r.1,-r.1-z),r.2) * _ = _
    rw [← M.rowYX_recenter, M.productTileAnchor_horizontal]
    simp only [he]
    rfl
  | S =>
    change M.rowXY ((-r.1-z,r.1),r.2) * _ = _
    rw [← M.rowXY_recenter, M.productTileAnchor_horizontal]
    simp only [he]
    rfl

theorem latticeGauge_mul (a b : M.Point ℤ) :
    M.latticeGauge (a*b) ≤ M.gaugeConstant*(M.latticeGauge a+M.latticeGauge b) := by
  change M.gauge (M.latticeReal (a*b)) ≤ _
  rw [M.latticeReal_mul]
  exact M.gauge_mul _ _

omit [M.ProductLaws] in
theorem latticeGauge_coordinateAxis (j : M.Index) (hj : M.weight j = 1) (x : ℤ) :
    M.latticeGauge (M.coordinateAxis j x) = |(x : ℝ)| := by
  rw [latticeGauge,M.coeffMap_coordinateAxis,M.gauge_coordinateAxis j hj]
  rfl

def productTileRadius : ℝ := M.gaugeConstant*(M.gaugeConstant*3+1)

def productTileDiameter : ℝ :=
  M.gaugeConstant*(M.productTileRadius+M.productTileRadius)

theorem productTileRadius_nonneg : 0 ≤ M.productTileRadius := by
  unfold productTileRadius
  positivity [M.one_le_gaugeConstant]

theorem productTileDiameter_nonneg : 0 ≤ M.productTileDiameter := by
  unfold productTileDiameter
  positivity [M.one_le_gaugeConstant, M.productTileRadius_nonneg]

private theorem tileBaseAnchor_bound (side : ProductTileSide) (s : ℕ) (x z : ℤ)
    (hx : x ∈ Ico (0 : ℤ) s) (hz : z ∈ Ico (0 : ℤ) s) :
    M.latticeGauge (M.tileBaseAnchor side x z) ≤ M.gaugeConstant*(3*s) := by
  have h : |((-x-z : ℤ) : ℝ)| + |(x : ℝ)| ≤ 3*s := by
    have hx' := mem_Ico.mp hx
    have hz' := mem_Ico.mp hz
    exact_mod_cast (show |-x-z|+|x| ≤ 3*(s : ℤ) by
      rw [abs_of_nonpos (show -x-z ≤ 0 by omega), abs_of_nonneg hx'.1]
      omega)
  cases side with
  | P =>
    refine (M.latticeGauge_mul (M.yAxis (-x-z)) (M.xAxis x)).trans ?_
    rw [M.latticeGauge_coordinateAxis _ M.yWeight,M.latticeGauge_coordinateAxis _ M.xWeight]
    exact mul_le_mul_of_nonneg_left h (zero_le_one.trans M.one_le_gaugeConstant)
  | S =>
    refine (M.latticeGauge_mul (M.xAxis (-x-z)) (M.yAxis x)).trans ?_
    rw [M.latticeGauge_coordinateAxis _ M.xWeight,M.latticeGauge_coordinateAxis _ M.yWeight]
    exact mul_le_mul_of_nonneg_left h (zero_le_one.trans M.one_le_gaugeConstant)

theorem productTile_point_bound [M.AxisLaws] (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) {p : M.MatrixEntry} (hp : p ∈ M.productTile side s i) :
    M.gaugeDist (M.matrixPoint side p) (M.latticeReal (M.productTileAnchor side s i)) ≤
      M.productTileRadius*s := by
  obtain ⟨r,z⟩ := p
  obtain ⟨hr,hz⟩ := mem_product.mp hp
  obtain ⟨hx,hu⟩ := (M.mem_productTileRows side s i r).mp hr
  have hBase := M.tileBaseAnchor_bound side s _ _ ((tileInterval_offset _ _ _).mpr hx)
    ((tileInterval_offset _ _ _).mpr hz)
  have hU : M.latticeGauge (M.tileRecenter side (M.productTileAnchor side s i) r).2.val ≤ s := by
    apply M.latticeGauge_le_of_verticalBox
    apply (M.mem_integerVerticalBox s _).mpr
    intro j
    have hj := (M.mem_verticalGridBox hs _).mp hu j
    rw [abs_of_nonneg hj.1]
    exact hj.2.le
  rw [matrixPoint,M.gaugeDist_latticeReal,M.productTilePoint_recenter]
  exact (M.latticeGauge_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hBase hU)
      (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq (by unfold productTileRadius; ring))

theorem productTile_diameter [M.AxisLaws] (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) {p q : M.MatrixEntry} (hp : p ∈ M.productTile side s i)
    (hq : q ∈ M.productTile side s i) :
    M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ M.productTileDiameter*s := by
  let g := M.latticeReal (M.productTileAnchor side s i)
  refine (M.gaugeDist_triangle _ g _).trans ?_
  rw [M.gaugeDist_symm g,productTileDiameter,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (M.productTile_point_bound side hs i hp) (M.productTile_point_bound side hs i hq))
    (zero_le_one.trans M.one_le_gaugeConstant)

def matrixBallConstant (A : ℝ) : ℝ :=
  let := M.finiteIndex
  (3 : ℝ)^Fintype.card M.Index * (2*M.gaugeConstant*(1+A))^M.homogeneousDimension

theorem matrixBallConstant_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ M.matrixBallConstant A := by
  unfold matrixBallConstant
  positivity [M.one_le_gaugeConstant]

theorem matrixWindow_card (side : ProductTileSide) {s A : ℝ} (hs : 1 ≤ s) (hA : 0 ≤ A)
    (g : M.Point ℝ) (W : Finset M.MatrixEntry)
    (hW : ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ A*s) :
    (W.card : ℝ) ≤ M.matrixBallConstant A * s^M.homogeneousDimension := by
  have hR : 1 ≤ (1+A)*s := one_le_mul_of_one_le_of_one_le (by linarith) hs
  have h := M.lattice_count_real_center hR g (W.map (M.productTilePoint side).toEmbedding)
    (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
      exact (hW p hp).trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hs)))
  rw [card_map,← mul_assoc (2*M.gaugeConstant),mul_pow,← mul_assoc] at h
  exact h

/-- All lattice entries in a ball with a real center form a finite window. -/
theorem matrixBall_window (side : ProductTileSide) {s A : ℝ} (hs : 1 ≤ s) (hA : 0 ≤ A)
    (g : M.Point ℝ) : ∃ W : Finset M.MatrixEntry,
      (∀ p, p ∈ W ↔ M.gaugeDist (M.matrixPoint side p) g ≤ A*s) ∧
      (W.card : ℝ) ≤ M.matrixBallConstant A * s^M.homogeneousDimension := by
  let S := {p | M.gaugeDist (M.matrixPoint side p) g ≤ A*s}
  have hfin : S.Finite := by
    by_contra h
    obtain ⟨n,hn⟩ := exists_nat_gt (M.matrixBallConstant A * s^M.homogeneousDimension)
    obtain ⟨W,hW,hw⟩ := Set.Infinite.exists_subset_card_eq h n
    rw [← hw] at hn
    exact hn.not_ge (M.matrixWindow_card side hs hA g W (fun _ hp => hW hp))
  refine ⟨hfin.toFinset, fun _ => hfin.mem_toFinset,?_⟩
  exact M.matrixWindow_card side hs hA g _ (fun _ hp => hfin.mem_toFinset.mp hp)

/-- Every window meeting the ball and having diameter at most `D*s` lies
in the enlarged ball, including windows without a distinguished center. -/
theorem matrixWindow_enlargement (side : ProductTileSide) {s A D : ℝ} (g : M.Point ℝ)
    (W : Finset M.MatrixEntry)
    (hD : ∀ p ∈ W, ∀ q ∈ W, M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s)
    (hMeet : ∃ q ∈ W, M.gaugeDist (M.matrixPoint side q) g ≤ A*s) :
    ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ M.gaugeConstant*(D+A)*s := by
  obtain ⟨q,hq,hqg⟩ := hMeet
  intro p hp
  refine (M.gaugeDist_triangle _ (M.matrixPoint side q) g).trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hD p hp q hq) hqg)
    (zero_le_one.trans M.one_le_gaugeConstant)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

variable {α ι : Type*}

def windowMeetingSet (W : Finset α) (F : ι → Finset α) : Set ι :=
  {i | ∃ p ∈ W, p ∈ F i}

theorem measurableSet_windowMeeting [MeasurableSpace ι] (W : Finset α) (F : ι → Finset α)
    (hF : ∀ p, MeasurableSet {i | p ∈ F i}) : MeasurableSet (windowMeetingSet W F) := by
  have he : windowMeetingSet W F = ⋃ p ∈ W, {i | p ∈ F i} := by
    ext i
    simp [windowMeetingSet]
  rw [he]
  exact MeasurableSet.biUnion W.countable_toSet (fun p _ => hF p)

/-- The sum of the window sizes is at most the volume of the containing
region times the overlap bound. -/
theorem boundedOverlap_window_sum [DecidableEq α] (S : Finset ι) (F : ι → Finset α) (U : Finset α)
    (hU : ∀ i ∈ S, F i ⊆ U) {B : ℝ}
    (hB : ∀ p, ((S.filter fun i => p ∈ F i).card : ℝ) ≤ B) :
    (∑ i ∈ S, ((F i).card : ℝ)) ≤ U.card * B := by
  calc
    _ = ∑ i ∈ S, ∑ p ∈ U, if p ∈ F i then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      have he : (U.filter fun p => p ∈ F i) = F i := by
        ext p
        rw [mem_filter,and_iff_right_of_imp]
        exact fun hp => hU i hi hp
      rw [sum_boole,he]
    _ = ∑ p ∈ U, ((S.filter fun i => p ∈ F i).card : ℝ) := by
      rw [sum_comm]
      simp only [sum_boole]
    _ ≤ ∑ _p ∈ U, B := sum_le_sum fun p _ => hB p
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem boundedOverlap_window_integral [MeasurableSpace ι] (μ : Measure ι)
    (E : Set ι) (hE : MeasurableSet E) (F : ι → Finset α) (U : Finset α)
    (hF : ∀ p, MeasurableSet {i | p ∈ F i}) (hU : ∀ i ∈ E, F i ⊆ U)
    {B : ℝ≥0∞} (hB : ∀ p, μ {i | p ∈ F i} ≤ B) :
    (∫⁻ i in E, ((F i).card : ℝ≥0∞) ∂μ) ≤ U.card * B := by
  let f (p : α) := ({i | p ∈ F i} : Set ι).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (p : α) : Measurable (f p) := measurable_const.indicator (hF p)
  have hf (i : ι) (hi : i ∈ E) : ((F i).card : ℝ≥0∞) = ∑ p ∈ U, f p i := by
    have he : (U.filter fun p => p ∈ F i) = F i := by
      ext p
      rw [mem_filter,and_iff_right_of_imp]
      exact fun hp => hU i hi hp
    have hf' (p : α) : f p i = if p ∈ F i then (1 : ℝ≥0∞) else 0 := by
      by_cases hp : p ∈ F i <;> simp [f,hp]
    simp_rw [hf']
    rw [sum_boole,he]
  calc
    _ = ∫⁻ i in E, ∑ p ∈ U, f p i ∂μ := lintegral_congr_ae
      ((ae_restrict_mem hE).mono fun i hi => hf i hi)
    _ ≤ ∫⁻ i, ∑ p ∈ U, f p i ∂μ := setLIntegral_le_lintegral _ _
    _ = ∑ p ∈ U, ∫⁻ i, f p i ∂μ := lintegral_finsetSum _ fun p _ => hm p
    _ ≤ ∑ _p ∈ U, B := by
      apply sum_le_sum
      intro p _
      rw [show f p = ({i | p ∈ F i} : Set ι).indicator 1 by rfl,
        lintegral_indicator_one (hF p)]
      exact hB p
    _ = _ := by rw [sum_const,nsmul_eq_mul]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def windowPackingConstant (D A : ℝ) : ℝ :=
  M.matrixBallConstant (M.gaugeConstant*(D+A))

theorem windowPackingConstant_nonneg {D A : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) :
    0 ≤ M.windowPackingConstant D A :=
  M.matrixBallConstant_nonneg (by positivity [M.one_le_gaugeConstant])

/-- A common finite region for every member of a family meeting a fixed
chart `W`. Its cardinality bound is independent of the number of windows. -/
theorem windowMeeting_cover (side : ProductTileSide) {s D A : ℝ} (hs : 1 ≤ s)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (g : M.Point ℝ)
    (W : Finset M.MatrixEntry) (hW : ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ A*s)
    (F : ι → Finset M.MatrixEntry)
    (hF : ∀ i, ∀ p ∈ F i, ∀ q ∈ F i,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s) :
    ∃ U : Finset M.MatrixEntry, (U.card : ℝ) ≤ M.windowPackingConstant D A*s^M.homogeneousDimension ∧
      ∀ i ∈ windowMeetingSet W F, F i ⊆ U := by
  have hb : 0 ≤ M.gaugeConstant*(D+A) := by positivity [M.one_le_gaugeConstant]
  obtain ⟨U,hU,hcard⟩ := M.matrixBall_window side hs hb g
  refine ⟨U,hcard,?_⟩
  rintro i ⟨q,hq,hqi⟩ p hp
  exact (hU p).mpr (M.matrixWindow_enlargement side g (F i) (hF i) ⟨q,hqi,hW q hq⟩ p hp)

/-- Total volume and number of members of a bounded-overlap family meeting
a given window. A lower bound for their volume is needed only for the count. -/
theorem windowMeeting_finset (side : ProductTileSide) {s D A B : ℝ} (hs : 1 ≤ s)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (g : M.Point ℝ)
    (W : Finset M.MatrixEntry) (hW : ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ A*s)
    (S : Finset ι) (F : ι → Finset M.MatrixEntry)
    (hF : ∀ i, ∀ p ∈ F i, ∀ q ∈ F i,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s)
    (hoverlap : ∀ p, ((S.filter fun i => p ∈ F i).card : ℝ) ≤ B) :
    let T := S.filter fun i => i ∈ windowMeetingSet W F
    (∑ i ∈ T, ((F i).card : ℝ)) ≤ M.windowPackingConstant D A*B*s^M.homogeneousDimension ∧
    ∀ {c : ℝ}, 0 < c → (∀ i ∈ T, c*s^M.homogeneousDimension ≤ ((F i).card : ℝ)) →
      (T.card : ℝ) ≤ M.windowPackingConstant D A*B/c := by
  intro T
  obtain ⟨U,hcard,hU⟩ := M.windowMeeting_cover side hs hD hA g W hW F hF
  have ht (p : M.MatrixEntry) : ((T.filter fun i => p ∈ F i).card : ℝ) ≤ B := by
    refine le_trans ?_ (hoverlap p)
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hvol := (boundedOverlap_window_sum T F U (fun i hi => hU i (mem_filter.mp hi).2) ht).trans
    (mul_le_mul_of_nonneg_right hcard hB)
  rw [mul_right_comm (M.windowPackingConstant D A)] at hvol
  refine ⟨hvol,?_⟩
  intro c hc hlo
  have hsum := (sum_le_sum hlo).trans hvol
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hsum
  exact (le_div_iff₀ hc).mpr (le_of_mul_le_mul_right hsum (by positivity))

theorem windowMeeting_measure [MeasurableSpace ι] (μ : Measure ι)
    (side : ProductTileSide) {s D A B : ℝ} (hs : 1 ≤ s)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (g : M.Point ℝ)
    (W : Finset M.MatrixEntry) (hW : ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ A*s)
    (F : ι → Finset M.MatrixEntry)
    (hF : ∀ i, ∀ p ∈ F i, ∀ q ∈ F i,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s)
    (hm : ∀ p, MeasurableSet {i | p ∈ F i})
    (hoverlap : ∀ p, μ {i | p ∈ F i} ≤ ENNReal.ofReal B) :
    let E := windowMeetingSet W F
    (∫⁻ i in E, ((F i).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (M.windowPackingConstant D A*B*s^M.homogeneousDimension) ∧
    ∀ {c : ℝ}, 0 < c → (∀ i ∈ E, c*s^M.homogeneousDimension ≤ ((F i).card : ℝ)) →
      μ E ≤ ENNReal.ofReal (M.windowPackingConstant D A*B/c) := by
  intro E
  have hE : MeasurableSet E := measurableSet_windowMeeting W F hm
  obtain ⟨U,hcard,hU⟩ := M.windowMeeting_cover side hs hD hA g W hW F hF
  have hvol : (∫⁻ i in E, ((F i).card : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (M.windowPackingConstant D A*B*s^M.homogeneousDimension) := by
    refine (boundedOverlap_window_integral μ E hE F U hm hU hoverlap).trans ?_
    rw [mul_right_comm (M.windowPackingConstant D A), ENNReal.ofReal_mul' hB]
    refine mul_le_mul_left ?_ _
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  refine ⟨hvol,?_⟩
  intro c hc hlo
  have hv : 0 < c*s^M.homogeneousDimension := by positivity
  have hpos := (ENNReal.ofReal_pos.mpr hv).ne'
  rw [← ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hv.le,← setLIntegral_const]
  rw [show c*s^M.homogeneousDimension*(M.windowPackingConstant D A*B/c) =
    M.windowPackingConstant D A*B*s^M.homogeneousDimension by field_simp]
  refine le_trans (lintegral_mono_ae ?_) hvol
  filter_upwards [ae_restrict_mem hE] with i hi
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hlo i hi)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- The complete list of fixed tile labels needed to cover `W`. -/
def meetingTiles (side : ProductTileSide) {s : ℕ} (hs : 0 < s) (W : Finset M.MatrixEntry) :
    Finset M.ProductTileIndex :=
  W.image fun p => M.productTileAddress side hs p.1 p.2

theorem mem_meetingTiles (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (W : Finset M.MatrixEntry) (i : M.ProductTileIndex) :
    i ∈ M.meetingTiles side hs W ↔ ∃ p ∈ W, p ∈ M.productTile side s i := by
  rw [meetingTiles,mem_image]
  exact exists_congr fun p => and_congr_right fun _ =>
    (M.mem_productTile_iff_address side hs i p.1 p.2).symm

theorem productTile_overlap (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (S : Finset M.ProductTileIndex) (p : M.MatrixEntry) :
    ((S.filter fun i => p ∈ M.productTile side s i).card : ℝ) ≤ 1 := by
  norm_cast
  apply card_le_one_iff.mpr
  intro i j hi hj
  exact (M.productTile_partition side hs p.1 p.2).unique (mem_filter.mp hi).2 (mem_filter.mp hj).2

variable [M.AxisLaws]

theorem meetingTiles_card (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {A : ℝ} (hA : 0 ≤ A) (g : M.Point ℝ) (W : Finset M.MatrixEntry)
    (hW : ∀ p ∈ W, M.gaugeDist (M.matrixPoint side p) g ≤ A*s) :
    ((M.meetingTiles side hs W).card : ℝ) ≤ M.windowPackingConstant M.productTileDiameter A := by
  let S := M.meetingTiles side hs W
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hD (i : M.ProductTileIndex) : ∀ p ∈ M.productTile side s i, ∀ q ∈ M.productTile side s i,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ M.productTileDiameter*s :=
    fun _ hp _ hq => M.productTile_diameter side hs i hp hq
  have ht : (S.filter fun i => i ∈ windowMeetingSet W (M.productTile side s)) = S := by
    ext i
    rw [mem_filter,and_iff_left_of_imp]
    exact fun hi => (M.mem_meetingTiles side hs W i).mp hi
  have h := (M.windowMeeting_finset side hs' M.productTileDiameter_nonneg hA zero_le_one
    g W hW S (M.productTile side s) hD (M.productTile_overlap side hs S)).2
    (c := 1) zero_lt_one (fun i _ => by rw [M.productTile_card,one_mul,Nat.cast_pow])
  rw [ht,mul_one,div_one] at h
  exact h

/-- Every ball of radius `A*s` around a real anchor meets a bounded number of
tiles, uniformly over all positive integral scales and both matrix spaces. -/
theorem tile_meeting (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    {A : ℝ} (hA : 0 ≤ A) (g : M.Point ℝ) :
    ∃ T : Finset M.ProductTileIndex,
      (∀ i, i ∈ T ↔ ∃ p ∈ M.productTile side s i,
        M.gaugeDist (M.matrixPoint side p) g ≤ A*s) ∧
      (T.card : ℝ) ≤ M.windowPackingConstant M.productTileDiameter A := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  obtain ⟨W,hW,_⟩ := M.matrixBall_window side hs' hA g
  refine ⟨M.meetingTiles side hs W,?_,
    M.meetingTiles_card side hs hA g W (fun p hp => (hW p).mp hp)⟩
  intro i
  rw [M.mem_meetingTiles]
  exact exists_congr fun p => (and_congr_left fun _ => hW p).trans and_comm

/-- The fine tile may be arbitrarily small compared with the coarse one. -/
theorem finer_tile_meeting (side : ProductTileSide) {s t : ℕ} (ht : 0 < t) (hle : t ≤ s)
    (j : M.ProductTileIndex) :
    ((M.meetingTiles side (ht.trans_le hle) (M.productTile side t j)).card : ℝ) ≤
      M.windowPackingConstant M.productTileDiameter M.productTileRadius := by
  refine M.meetingTiles_card side _ M.productTileRadius_nonneg
    (M.latticeReal (M.productTileAnchor side t j)) _ ?_
  intro p hp
  exact (M.productTile_point_bound side ht j hp).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) M.productTileRadius_nonneg)

/-- In the reverse direction one fixed tile meets windows of total volume
at most a constant times its volume. The count follows for comparable sizes. -/
theorem windows_meeting_tile {ι : Type*} (side : ProductTileSide) {s : ℕ} (hs : 0 < s)
    (j : M.ProductTileIndex) {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (S : Finset ι) (F : ι → Finset M.MatrixEntry)
    (hF : ∀ i, ∀ p ∈ F i, ∀ q ∈ F i,
      M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ D*s)
    (hoverlap : ∀ p, ((S.filter fun i => p ∈ F i).card : ℝ) ≤ B) :
    let T := S.filter fun i => i ∈ windowMeetingSet (M.productTile side s j) F
    (∑ i ∈ T, ((F i).card : ℝ)) ≤ M.windowPackingConstant D M.productTileRadius*B*
      (M.productTile side s j).card ∧
    ∀ {c : ℝ}, 0 < c → (∀ i ∈ T, c*(M.productTile side s j).card ≤ ((F i).card : ℝ)) →
      (T.card : ℝ) ≤ M.windowPackingConstant D M.productTileRadius*B/c := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  rw [M.productTile_card,Nat.cast_pow]
  exact M.windowMeeting_finset side hs' hD M.productTileRadius_nonneg hB
    (M.latticeReal (M.productTileAnchor side s j)) _ (fun _ hp => M.productTile_point_bound side hs j hp)
    S F hF hoverlap

end NilpotentActions.GradedModel
end
