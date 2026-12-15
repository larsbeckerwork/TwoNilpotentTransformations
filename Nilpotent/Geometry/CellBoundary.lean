module

public import Nilpotent.Geometry.Digits

/-!
# Cell boundary
-/

@[expose] public section

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def dropDigit (e : ℕ → M.Digit) : ℕ → M.Digit := fun n => e (n+1)

def prependDigit (a : M.Digit) (e : ℕ → M.Digit) : ℕ → M.Digit
  | 0 => a
  | n+1 => e n

theorem dropDigit_prepend (a : M.Digit) (e : ℕ → M.Digit) :
    M.dropDigit (M.prependDigit a e) = e := rfl

theorem canonical_dropDigit {e : ℕ → M.Digit} (he : e ∈ M.canonicalDigitStream) :
    M.dropDigit e ∈ M.canonicalDigitStream := by
  intro i n
  simpa only [coordinateStream,dropDigit,Nat.add_assoc] using he i (n+1)

theorem canonical_prependDigit (a : M.Digit) {e : ℕ → M.Digit} (he : e ∈ M.canonicalDigitStream) :
    M.prependDigit a e ∈ M.canonicalDigitStream := by
  intro i
  apply (canonicalBaseDigits_iff (M.one_lt_coordinateBase i) _).mpr
  intro n
  obtain ⟨k,hk,hval⟩ := (canonicalBaseDigits_iff (M.one_lt_coordinateBase i) _).mp (he i) n
  exact ⟨k+1,hk.trans (Nat.le_succ k),hval⟩

theorem dilate_mul_point (r : ℝ) (x y : M.Point ℝ) :
    M.dilate r (x*y) = M.dilate r x*M.dilate r y :=
  (M.dilationHom r).map_mul x y

theorem digitPrefix_dropDigit (e : ℕ → M.Digit) (n : ℕ) :
    M.digitPrefix e (n+1) =
      M.dilate (1/2 : ℝ) (M.digitPrefix (M.dropDigit e) n)*M.digitIncrement e 0 := by
  induction n with
  | zero =>
    rw [M.digitPrefix_succ,M.digitPrefix_zero,M.digitPrefix_zero,mul_one,
      show M.dilate (1/2 : ℝ) (1 : M.Point ℝ) = 1 from (M.dilationHom (1/2 : ℝ)).map_one,one_mul]
  | succ n ih =>
    have he : M.dilate (1/2 : ℝ) (M.digitIncrement (M.dropDigit e) n) =
        M.digitIncrement e (n+1) := by
      simp only [digitIncrement,dropDigit,M.dilate_comp,← pow_succ']
    rw [M.digitPrefix_succ,ih,M.digitPrefix_succ,M.dilate_mul_point,he,mul_assoc]

theorem tendsto_product_coords {α : Type*} {l : Filter α} {f g : α → M.Point ℝ} {a b : M.Point ℝ}
    (hf : ∀ i, Tendsto (fun x => (f x).coord i) l (𝓝 (a.coord i)))
    (hg : ∀ i, Tendsto (fun x => (g x).coord i) l (𝓝 (b.coord i))) (i : M.Index) :
    Tendsto (fun x => ((f x)*(g x)).coord i) l (𝓝 ((a*b).coord i)) := by
  change Tendsto (fun x => (M.product (f x) (g x)).coord i) l (𝓝 ((M.product a b).coord i))
  simp only [product,MvPolynomial.eval₂_eq]
  refine ((hf i).add (hg i)).add ?_
  exact tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => by
    cases j with
    | inl j => exact (hf j).pow _
    | inr j => exact (hg j).pow _)

theorem digitLimit_dropDigit (e : ℕ → M.Digit) :
    M.digitLimit e = M.dilate (1/2 : ℝ) (M.digitLimit (M.dropDigit e))*M.digitIncrement e 0 := by
  ext i
  have hL : Tendsto (fun n => (M.digitPrefix e (n+1)).coord i) atTop (𝓝 ((M.digitLimit e).coord i)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (M.tendsto_digitPrefix e i)
  have hR := M.tendsto_product_coords
    (f := fun n => M.dilate (1/2 : ℝ) (M.digitPrefix (M.dropDigit e) n))
    (g := fun _ => M.digitIncrement e 0)
    (a := M.dilate (1/2 : ℝ) (M.digitLimit (M.dropDigit e)))
    (b := M.digitIncrement e 0)
    (fun j => tendsto_const_nhds.mul (M.tendsto_digitPrefix (M.dropDigit e) j))
    (fun _ => tendsto_const_nhds) i
  exact tendsto_nhds_unique hL (hR.congr fun n => congrArg (fun g : M.Point ℝ => g.coord i)
    (M.digitPrefix_dropDigit e n).symm)

theorem mem_realDigitTile_iff_canonical (x : M.Point ℝ) :
    x ∈ M.realDigitTile ↔ ∃ e ∈ M.canonicalDigitStream, M.digitLimit e = x := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨M.digitStreamOf t.val,M.digitStreamOf_canonical _ t.property,rfl⟩
  · rintro ⟨e,he,rfl⟩
    refine ⟨⟨M.digitParameter e,M.digitParameter_mem e he⟩,?_⟩
    change M.digitLimit (M.digitStreamOf (M.digitParameter e)) = M.digitLimit e
    rw [M.digitStreamOf_parameter e he]

theorem tileSubdivision_two (x : M.Point ℝ) :
    x ∈ M.dilate (2 : ℝ) '' M.realDigitTile ↔
      ∃ e : M.Digit, ∃ y ∈ M.realDigitTile, y*M.latticeReal e.val = x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,rfl⟩ := (M.mem_realDigitTile_iff_canonical y).mp hy
    refine ⟨e 0,M.digitLimit (M.dropDigit e),
      (M.mem_realDigitTile_iff_canonical _).mpr ⟨_,M.canonical_dropDigit he,rfl⟩,?_⟩
    nth_rw 2 [M.digitLimit_dropDigit]
    rw [M.dilate_mul_point,M.dilate_comp,digitIncrement,M.dilate_comp]
    norm_num [digitReal,latticeReal,M.dilate_one]
  · rintro ⟨e,y,hy,rfl⟩
    obtain ⟨f,hf,rfl⟩ := (M.mem_realDigitTile_iff_canonical y).mp hy
    let g := M.prependDigit e f
    refine ⟨M.digitLimit g,(M.mem_realDigitTile_iff_canonical _).mpr ⟨g,M.canonical_prependDigit e hf,rfl⟩,?_⟩
    rw [M.digitLimit_dropDigit]
    rw [M.dilate_mul_point,M.dilate_comp,digitIncrement,M.dilate_comp]
    norm_num [g,M.dropDigit_prepend,prependDigit,digitReal,latticeReal,M.dilate_one]

theorem latticeReal_mul (u v : M.Point ℤ) : M.latticeReal (u*v) = M.latticeReal u*M.latticeReal v :=
  (M.coefficientHom (Int.castRingHom ℝ)).map_mul _ _

theorem latticeReal_dilate (r : ℤ) (v : M.Point ℤ) :
    M.latticeReal (M.dilate r v) = M.dilate (r : ℝ) (M.latticeReal v) :=
  M.coeffMap_dilate (Int.castRingHom ℝ) r v

theorem cellPoint_succ_latticeReal (n : ℕ) (c : M.CellDigits n) (e : M.Digit) :
    M.latticeReal (M.cellPoint (n+1) (c,e)) =
      M.latticeReal (M.cellPoint n c)*M.dilate ((2 : ℝ)^n) (M.latticeReal e.val) := by
  change M.latticeReal (M.cellPoint n c*M.dilate ((2 : ℤ)^n) e.val) = _
  rw [M.latticeReal_mul,M.latticeReal_dilate,Int.cast_pow,Int.cast_ofNat]

theorem tileSubdivision (n : ℕ) (x : M.Point ℝ) :
    x ∈ M.dilate ((2 : ℝ)^n) '' M.realDigitTile ↔
      ∃ c : M.CellDigits n, ∃ y ∈ M.realDigitTile, y*M.latticeReal (M.cellPoint n c) = x := by
  induction n generalizing x with
  | zero =>
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨PUnit.unit,y,hy,?_⟩
      change y*M.latticeReal 1 = M.dilate ((2 : ℝ)^0) y
      rw [M.latticeReal_one,mul_one,pow_zero,M.dilate_one]
    · rintro ⟨c,y,hy,rfl⟩
      refine ⟨y,hy,?_⟩
      change M.dilate ((2 : ℝ)^0) y = y*M.latticeReal 1
      rw [M.latticeReal_one,mul_one,pow_zero,M.dilate_one]
  | succ n ih =>
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨e,z,hz,he⟩ := (M.tileSubdivision_two (M.dilate (2 : ℝ) y)).mp ⟨y,hy,rfl⟩
      obtain ⟨c,w,hw,hc⟩ := (ih (M.dilate ((2 : ℝ)^n) z)).mp ⟨z,hz,rfl⟩
      refine ⟨(c,e),w,hw,?_⟩
      rw [M.cellPoint_succ_latticeReal,← mul_assoc,hc,← M.dilate_mul_point,he,M.dilate_comp,pow_succ]
    · rintro ⟨⟨c,e⟩,w,hw,rfl⟩
      obtain ⟨z,hz,hc⟩ := (ih (w*M.latticeReal (M.cellPoint n c))).mpr ⟨c,w,hw,rfl⟩
      obtain ⟨y,hy,he⟩ := (M.tileSubdivision_two (z*M.latticeReal e.val)).mpr ⟨e,z,hz,rfl⟩
      refine ⟨y,hy,?_⟩
      rw [M.cellPoint_succ_latticeReal,← mul_assoc,← hc,← M.dilate_mul_point,← he,M.dilate_comp,pow_succ]

theorem tileSubdivision_disjoint (n : ℕ) : Pairwise (fun c c' : M.CellDigits n =>
    Disjoint ((fun x => x*M.latticeReal (M.cellPoint n c)) '' M.realDigitTile)
      ((fun x => x*M.latticeReal (M.cellPoint n c')) '' M.realDigitTile)) := by
  intro c c' hne
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y,hy,hxy⟩ ⟨z,hz,hxz⟩
  obtain ⟨p,_,hp⟩ := M.realDigitTile_translates x
  exact hne (M.cellPoint_injective n ((hp _ ⟨y,hy,hxy⟩).trans (hp _ ⟨z,hz,hxz⟩).symm))

theorem latticeReal_mem_dilatedTile (n : ℕ) (p : M.Point ℤ) :
    M.latticeReal p ∈ M.dilate ((2 : ℝ)^n) '' M.realDigitTile ↔ p ∈ M.cellRepresentatives n := by
  change _ ↔ p ∈ (M.cellRepresentatives n : Set (M.Point ℤ))
  rw [M.cellRepresentatives_eq_image]
  constructor
  · intro hp
    obtain ⟨c,y,hy,he⟩ := (M.tileSubdivision n _).mp hp
    obtain ⟨q,_,hq⟩ := M.realDigitTile_translates (M.latticeReal p)
    have hp' := hq p ⟨1,M.one_mem_realDigitTile,one_mul _⟩
    exact ⟨c,(hq _ ⟨y,hy,he⟩).trans hp'.symm⟩
  · rintro ⟨c,rfl⟩
    exact (M.tileSubdivision n _).mpr ⟨c,1,M.one_mem_realDigitTile,one_mul _⟩

def rightTranslateTile (s : Set (M.Point ℝ)) (p : M.Point ℝ) : Set (M.Point ℝ) :=
  (fun w => w*p) '' s

def realIncidenceCell (n : ℕ) (p : M.Point ℤ) : Set (M.Point ℝ) :=
  M.rightTranslateTile (M.dilate ((2 : ℝ)^n) '' M.realDigitTile)
    (M.latticeReal (M.dilate ((2 : ℤ)^n) p))

theorem mem_realIncidenceCell (n : ℕ) (p : M.Point ℤ) (x : M.Point ℝ) :
    x ∈ M.realIncidenceCell n p ↔
      ∃ q ∈ M.digitCell n p, x ∈ M.rightTranslateTile M.realDigitTile (M.latticeReal q) := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨c,w,hw,rfl⟩ := (M.tileSubdivision n z).mp hz
    refine ⟨M.cellDivision n (c,p),⟨c,rfl⟩,w,hw,?_⟩
    dsimp only
    rw [M.cellDivision_apply,M.latticeReal_mul,mul_assoc]
  · rintro ⟨q,⟨c,rfl⟩,w,hw,rfl⟩
    refine ⟨w*M.latticeReal (M.cellPoint n c),(M.tileSubdivision n _).mpr ⟨c,w,hw,rfl⟩,?_⟩
    dsimp only
    rw [M.cellDivision_apply,M.latticeReal_mul,mul_assoc]

def realPointVolume (S : Set (M.Point ℝ)) : ℝ≥0∞ :=
  letI := M.finiteIndex
  volume ((fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' S)

def rightTranslateMeasurableEquiv (g : M.Point ℝ) : (M.Index → ℝ) ≃ᵐ (M.Index → ℝ) where
  toFun := M.realRightTranslation g
  invFun := M.realRightTranslation g⁻¹
  left_inv x := congrArg (fun p : M.Point ℝ => p.coord) (mul_inv_cancel_right (⟨x⟩ : M.Point ℝ) g)
  right_inv x := congrArg (fun p : M.Point ℝ => p.coord) (inv_mul_cancel_right (⟨x⟩ : M.Point ℝ) g)
  measurable_toFun := (M.realRightTranslation_preserves g).measurable
  measurable_invFun := (M.realRightTranslation_preserves g⁻¹).measurable

theorem realPointVolume_translate (S : Set (M.Point ℝ)) (g : M.Point ℝ) :
    M.realPointVolume (M.rightTranslateTile S g) = M.realPointVolume S := by
  classical
  letI := M.finiteIndex
  let e := M.rightTranslateMeasurableEquiv g
  let A := (fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' S
  have hA : (fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' M.rightTranslateTile S g = e '' A := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y.coord,hy,congrArg (fun p : M.Point ℝ => p.coord) he⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y⟩,hy,rfl⟩
  have hMP : MeasurePreserving e (volume : Measure (M.Index → ℝ)) volume := M.realRightTranslation_preserves g
  have hvol := congrArg (fun μ : Measure (M.Index → ℝ) => μ (e '' A)) hMP.map_eq
  rw [e.map_apply,e.preimage_image] at hvol
  change volume ((fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' M.rightTranslateTile S g) = volume A
  rw [hA]
  exact hvol.symm

theorem realPointVolume_dilate {t : ℝ} (ht : 0 < t) (S : Set (M.Point ℝ)) :
    M.realPointVolume (M.dilate t '' S) = ENNReal.ofReal (t^M.homogeneousDimension)*M.realPointVolume S := by
  classical
  letI := M.finiteIndex
  let A := (fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' S
  have hA : (fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' (M.dilate t '' S) = M.weightedDilation t '' A := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y.coord,hy,congrArg (fun p : M.Point ℝ => p.coord) he⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y⟩,hy,rfl⟩
  change volume ((fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' (M.dilate t '' S)) = _
  rw [hA]
  exact M.volume_image_weightedDilation ht A

theorem realIncidenceCell_volume (n : ℕ) (p : M.Point ℤ) :
    M.realPointVolume (M.realIncidenceCell n p) = ENNReal.ofReal (((2 : ℝ)^n)^M.homogeneousDimension) := by
  rw [realIncidenceCell,M.realPointVolume_translate,M.realPointVolume_dilate (by positivity)]
  have hvol : M.realPointVolume M.realDigitTile = 1 := M.volume_realDigitTile
  rw [hvol,mul_one]

theorem realIncidenceCell_diameter :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (p : M.Point ℤ) (x y : M.Point ℝ),
      x ∈ M.realIncidenceCell n p → y ∈ M.realIncidenceCell n p → M.gaugeDist x y ≤ C*(2 : ℝ)^n := by
  obtain ⟨R,hR,hTile⟩ := M.realDigitTile_bounded
  let B := max (1 : ℝ) R
  have hB : 1 ≤ B := le_max_left _ _
  have hGauge (x : M.Point ℝ) (hx : x ∈ M.realDigitTile) : M.gauge x ≤ B := by
    apply (M.gauge_le_iff _ (zero_le_one.trans hB)).mpr
    intro i
    exact ((hTile x hx i).trans (le_max_right _ _)).trans (by
      simpa only [pow_one] using (pow_le_pow_right₀ hB (M.positive i) : B^1 ≤ B^M.weight i))
  let C := M.gaugeConstant*(B+B)
  have hGC : 0 ≤ M.gaugeConstant := zero_le_one.trans M.one_le_gaugeConstant
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  rintro n p _ _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  rw [M.gaugeDist_mul_right,gaugeDist]
  rw [show M.dilate ((2 : ℝ)^n) x*(M.dilate ((2 : ℝ)^n) y)⁻¹ =
      M.dilate ((2 : ℝ)^n) (x*y⁻¹) from ((M.dilationHom ((2 : ℝ)^n)).map_mul x y⁻¹).trans
        (congrArg (M.dilate ((2 : ℝ)^n) x * ·) ((M.dilationHom ((2 : ℝ)^n)).map_inv y)) |>.symm,
    M.gauge_dilate (by positivity)]
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (M.gauge_mul x y⁻¹).trans (mul_le_mul_of_nonneg_left (add_le_add (hGauge x hx) ?_) hGC)
  rw [M.gauge_inv]
  exact hGauge y hy

def scaledRealTile (r : ℝ) (p : M.Point ℝ) : Set (M.Point ℝ) :=
  M.rightTranslateTile (M.dilate r '' M.realDigitTile) p

def scaledRealTileChildCenter (r : ℝ) (p : M.Point ℝ) (e : M.Digit) : M.Point ℝ :=
  M.dilate (r/2) (M.latticeReal e.val)*p

theorem scaledRealTile_children (r : ℝ) (p x : M.Point ℝ) :
    x ∈ M.scaledRealTile r p ↔ ∃ e : M.Digit,
      x ∈ M.scaledRealTile (r/2) (M.scaledRealTileChildCenter r p e) := by
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨e,z,hz,he⟩ := (M.tileSubdivision_two (M.dilate (2 : ℝ) w)).mp ⟨w,hw,rfl⟩
    refine ⟨e,_,⟨z,hz,rfl⟩,?_⟩
    change M.dilate (r/2) z*(M.dilate (r/2) (M.latticeReal e.val)*p) = M.dilate r w*p
    rw [← mul_assoc,← M.dilate_mul_point,he,M.dilate_comp]
    congr 2
    ring
  · rintro ⟨e,_,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := (M.tileSubdivision_two (z*M.latticeReal e.val)).mpr ⟨e,z,hz,rfl⟩
    refine ⟨_,⟨w,hw,rfl⟩,?_⟩
    change M.dilate r w*p = M.dilate (r/2) z*(M.dilate (r/2) (M.latticeReal e.val)*p)
    rw [← mul_assoc,← M.dilate_mul_point,← he,M.dilate_comp]
    congr 2
    ring

theorem scaledRealTile_children_disjoint {r : ℝ} (hr : 0 < r) (p : M.Point ℝ) :
    Pairwise (fun e f : M.Digit => Disjoint
      (M.scaledRealTile (r/2) (M.scaledRealTileChildCenter r p e))
      (M.scaledRealTile (r/2) (M.scaledRealTileChildCenter r p f))) := by
  intro e f hne
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨_,⟨w,hw,rfl⟩,he⟩ ⟨_,⟨z,hz,rfl⟩,hf⟩
  have hEq : M.dilate (r/2) w*(M.dilate (r/2) (M.latticeReal e.val)*p) =
      M.dilate (r/2) z*(M.dilate (r/2) (M.latticeReal f.val)*p) := he.trans hf.symm
  simp_rw [← mul_assoc,← M.dilate_mul_point] at hEq
  have hdiv : w*M.latticeReal e.val = z*M.latticeReal f.val :=
    (M.dilationEquiv (r/2) (by positivity)).injective (mul_right_cancel hEq)
  obtain ⟨q,_,hq⟩ := M.realDigitTile_translates (w*M.latticeReal e.val)
  exact hne (Subtype.ext ((hq _ ⟨w,hw,rfl⟩).trans (hq _ ⟨z,hz,hdiv.symm⟩).symm))

theorem scaledRealTile_volume {r : ℝ} (hr : 0 < r) (p : M.Point ℝ) :
    M.realPointVolume (M.scaledRealTile r p) = ENNReal.ofReal (r^M.homogeneousDimension) := by
  rw [scaledRealTile,M.realPointVolume_translate,M.realPointVolume_dilate hr]
  have hvol : M.realPointVolume M.realDigitTile = 1 := M.volume_realDigitTile
  rw [hvol,mul_one]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Filter
open scoped Topology
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

private theorem eventually_natFloor_eq {x : ℝ} (hx : 0 < x) (hxI : Irrational x) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋₊ = ⌊x⌋₊ := by
  have h₀ : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx.le) (Ne.symm (hxI.ne_nat _))
  have h₁ : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one x
  filter_upwards [isOpen_Ioo.mem_nhds ⟨h₀,h₁⟩] with y hy
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy.1.le)).mpr ⟨hy.1.le,hy.2⟩

theorem eventually_digitStreamOf_prefix {s : ℝ} (hs : 0 < s) (hi : Irrational s) (n : ℕ) :
    letI := M.finiteIndex
    ∀ᶠ t : M.Index → ℝ in 𝓝 (fun _ => s),
      ∀ k < n, M.digitStreamOf t k = M.digitStreamOf (fun _ => s) k := by
  letI := M.finiteIndex
  have h (k : ℕ) (j : M.Index) :
      ∀ᶠ t : M.Index → ℝ in 𝓝 (fun _ => s),
        Real.digits (t j) (M.coordinateBase j) k = Real.digits s (M.coordinateBase j) k := by
    let b := M.coordinateBase j ^ (k+1)
    have hb : 0 < b := pow_pos (zero_lt_one.trans (M.one_lt_coordinateBase j)) _
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    have he : ∀ᶠ x in 𝓝 (s*(b : ℝ)), ⌊x⌋₊ = ⌊s*(b : ℝ)⌋₊ :=
      eventually_natFloor_eq (mul_pos hs hbR) (hi.mul_natCast hb.ne')
    have hcont : Tendsto (fun t : M.Index → ℝ => t j*(b : ℝ)) (𝓝 (fun _ => s)) (𝓝 (s*(b : ℝ))) :=
      ((continuous_apply j).mul continuous_const).continuousAt
    filter_upwards [hcont.eventually he] with t ht
    have ht' : ⌊t j*(b : ℝ)⌋₊ = ⌊s*(b : ℝ)⌋₊ := ht
    simpa only [Real.digits,← Nat.cast_pow,b] using congrArg (Fin.ofNat (M.coordinateBase j)) ht'
  have hAll : ∀ᶠ t : M.Index → ℝ in 𝓝 (fun _ => s),
      ∀ k ∈ range n, ∀ j, Real.digits (t j) (M.coordinateBase j) k = Real.digits s (M.coordinateBase j) k :=
    (eventually_all_finset _).mpr fun k _ => eventually_all.mpr (h k)
  filter_upwards [hAll] with t ht k hk
  apply M.digitFinEquiv.injective
  simp only [digitStreamOf,Equiv.apply_symm_apply]
  funext j
  exact ht k (mem_range.mpr hk) j

theorem continuousAt_digitParameterOffset {s : ℝ} (hs : 0 < s) (hi : Irrational s)
    (i : M.Index) :
    letI := M.finiteIndex
    ContinuousAt (fun t : M.Index → ℝ => M.digitParameterOffset t i) (fun _ => s) := by
  letI := M.finiteIndex
  obtain ⟨C,hC,hTail⟩ := M.digitLimit_prefix_distance
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/ε) (by norm_num : (1 : ℝ) < 2)
  have hsmall : C/(2 : ℝ)^n < ε := by
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hn])
  filter_upwards [M.eventually_digitStreamOf_prefix hs hi n] with t ht
  unfold digitParameterOffset digitOffset
  exact (hTail _ _ n (fun k hk => congrArg (M.digitRestrict (M.weight i)) (ht k hk)) i).trans_lt hsmall

private def realTileInverse (s : ℝ) (y : M.Index → ℝ) : M.Index → ℝ :=
  (measure M.weight).wf.fix (fun i lower =>
    y i-M.digitParameterOffset (fun j => if h : M.weight j < M.weight i then lower j h else s) i)

private theorem realTileInverse_apply (s : ℝ) (y : M.Index → ℝ) (i : M.Index) :
    M.realTileInverse s y i = y i-M.digitParameterOffset
      (fun j => if M.weight j < M.weight i then M.realTileInverse s y j else s) i := by
  conv_lhs => unfold realTileInverse; rw [WellFounded.fix_eq]
  congr 2

private theorem realTileInverse_at_center (s : ℝ) (t : M.unitCoordinateCube)
    (ht : t.val = fun _ => s) (i : M.Index) :
    M.realTileInverse s (M.tilePoint t).coord i = s := by
  induction i using (measure M.weight).wf.induction with
  | h i ih =>
    rw [M.realTileInverse_apply,M.tilePoint_coord,ht]
    have he : (fun j => if M.weight j < M.weight i then
        M.realTileInverse s (M.tilePoint t).coord j else s) = fun _ => s := by
      funext j
      split
      · rename_i h
        exact ih j h
      · rfl
    rw [he]
    ring

theorem realDigitTile_hasInterior :
    letI := M.finiteIndex
    ∃ p : M.Point ℝ, ∃ ε > 0, ∀ x : M.Point ℝ, ‖x.coord-p.coord‖ < ε → x ∈ M.realDigitTile := by
  letI := M.finiteIndex
  obtain ⟨s,hsI,hs₀,hs₁⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  let t : M.unitCoordinateCube := ⟨fun _ => s,fun _ => ⟨hs₀.le,hs₁⟩⟩
  let p := M.tilePoint t
  have hInv (i : M.Index) : M.realTileInverse s p.coord i = s :=
    M.realTileInverse_at_center s t rfl i
  have hCont (i : M.Index) :
      ContinuousAt (fun y : M.Index → ℝ => M.realTileInverse s y i) p.coord := by
    induction i using (measure M.weight).wf.induction with
    | h i ih =>
      let g (y : M.Index → ℝ) (j : M.Index) :=
        if M.weight j < M.weight i then M.realTileInverse s y j else s
      have hg : ContinuousAt g p.coord := by
        apply continuousAt_pi.mpr
        intro j
        by_cases hj : M.weight j < M.weight i
        · simpa only [g,hj,ite_eq_left] using ih j hj
        · simpa only [g,if_neg hj] using
            (show ContinuousAt (fun _ : M.Index → ℝ => s) p.coord from continuousAt_const)
      have hgp : g p.coord = fun _ => s := by
        funext j
        simp [g,hInv]
      have hof : ContinuousAt (fun y => M.digitParameterOffset (g y) i) p.coord :=
        (hgp.symm ▸ M.continuousAt_digitParameterOffset hs₀ hsI i).comp hg
      rw [show (fun y : M.Index → ℝ => M.realTileInverse s y i) =
        (fun y => y i-M.digitParameterOffset (g y) i) from funext fun y => M.realTileInverse_apply s y i]
      exact (continuous_apply i).continuousAt.sub hof
  have hNear : ∀ᶠ y in 𝓝 p.coord, M.realTileInverse s y ∈ M.unitCoordinateCube := by
    apply eventually_all.mpr
    intro i
    have he : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (M.realTileInverse s p.coord i) := by
      rw [hInv]
      exact isOpen_Ioo.mem_nhds ⟨hs₀,hs₁⟩
    filter_upwards [(hCont i).eventually he] with y hy
    exact ⟨hy.1.le,hy.2⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨p,ε,hε,fun x hx => ?_⟩
  have hParam := hBall (show x.coord ∈ Metric.ball p.coord ε by simpa [Metric.mem_ball,dist_eq_norm] using hx)
  refine ⟨⟨M.realTileInverse s x.coord,hParam⟩,?_⟩
  ext i
  rw [M.tilePoint_coord]
  change M.realTileInverse s x.coord i+M.digitParameterOffset (M.realTileInverse s x.coord) i = x.coord i
  rw [M.realTileInverse_apply]
  have he := M.digitParameterOffset_congr
    (fun j => if M.weight j < M.weight i then M.realTileInverse s x.coord j else s)
    (M.realTileInverse s x.coord) i (fun j hj => if_pos hj)
  rw [he]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Filter
open scoped Topology ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem gaugeDist_dilate {r : ℝ} (hr : 0 < r) (x y : M.Point ℝ) :
    M.gaugeDist (M.dilate r x) (M.dilate r y) = r*M.gaugeDist x y := by
  unfold gaugeDist
  rw [← show M.dilate r (x*y⁻¹) = M.dilate r x*(M.dilate r y)⁻¹ by
    rw [M.dilate_mul_point,show M.dilate r y⁻¹ = (M.dilate r y)⁻¹ from (M.dilationHom r).map_inv y]]
  exact M.gauge_dilate hr _

theorem realDigitTile_contains_gaugeBall :
    ∃ p : M.Point ℝ, ∃ R > 0, ∀ x : M.Point ℝ, M.gaugeDist x p < R → x ∈ M.realDigitTile := by
  letI := M.finiteIndex
  obtain ⟨p,ε,hε,hBall⟩ := M.realDigitTile_hasInterior
  let f (z : M.Index → ℝ) := (((⟨z⟩ : M.Point ℝ)*p).coord)
  have he : Tendsto f (𝓝 (0 : M.Index → ℝ)) (𝓝 p.coord) := by
    rw [tendsto_pi_nhds]
    intro i
    have ha : (⟨0⟩ : M.Point ℝ) = 1 := rfl
    simpa [f,ha] using (M.tendsto_product_coords (f := fun z : M.Index → ℝ => ⟨z⟩)
      (g := fun _ => p) (a := (⟨0⟩ : M.Point ℝ)) (b := p)
      (fun j => (continuous_apply j).continuousAt) (fun _ => tendsto_const_nhds) i)
  have hEvent : ∀ᶠ z : M.Index → ℝ in 𝓝 0, ‖f z-p.coord‖ < ε := by
    have hmem : Metric.ball p.coord ε ∈ 𝓝 p.coord := Metric.ball_mem_nhds _ hε
    simpa only [Metric.mem_ball,dist_eq_norm] using he.eventually hmem
  obtain ⟨δ,hδ,hδball⟩ := Metric.mem_nhds_iff.mp hEvent
  let R := min 1 (δ/2)
  have hR : 0 < R := lt_min zero_lt_one (by positivity)
  refine ⟨p,R,hR,fun x hx => hBall x ?_⟩
  let u := x*p⁻¹
  have hu : u*p = x := by simp [u]
  have hnorm : ‖u.coord‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    refine ((M.gauge_le_iff u hR.le).mp hx.le i).trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one hR.le (min_le_left _ _)
      (show 1 ≤ M.weight i from M.positive i)
  have hδ' : ‖u.coord‖ < δ := hnorm.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hb := hδball (show u.coord ∈ Metric.ball 0 δ by simpa [Metric.mem_ball,dist_zero_right] using hδ')
  change ‖(u*p).coord-p.coord‖ < ε at hb
  rwa [hu] at hb

def scaledTileDescendantCenter (r : ℝ) (p : M.Point ℝ) (n : ℕ) (c : M.CellDigits n) : M.Point ℝ :=
  M.dilate (r/(2 : ℝ)^n) (M.latticeReal (M.cellPoint n c))*p

theorem scaledTile_descendants (r : ℝ) (p x : M.Point ℝ) (n : ℕ) :
    x ∈ M.scaledRealTile r p ↔ ∃ c : M.CellDigits n,
      x ∈ M.scaledRealTile (r/(2 : ℝ)^n) (M.scaledTileDescendantCenter r p n c) := by
  have he : (r/(2 : ℝ)^n)*(2 : ℝ)^n = r := div_mul_cancel₀ _ (by positivity)
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    obtain ⟨c,v,hv,hcv⟩ := (M.tileSubdivision n (M.dilate ((2 : ℝ)^n) u)).mp ⟨u,hu,rfl⟩
    refine ⟨c,_,⟨v,hv,rfl⟩,?_⟩
    change M.dilate (r/(2 : ℝ)^n) v*(M.dilate (r/(2 : ℝ)^n) (M.latticeReal (M.cellPoint n c))*p) =
      M.dilate r u*p
    rw [← mul_assoc,← M.dilate_mul_point,hcv,M.dilate_comp,he]
  · rintro ⟨c,_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨u,hu,hcv⟩ := (M.tileSubdivision n (v*M.latticeReal (M.cellPoint n c))).mpr ⟨c,v,hv,rfl⟩
    refine ⟨_,⟨u,hu,rfl⟩,?_⟩
    change M.dilate r u*p =
      M.dilate (r/(2 : ℝ)^n) v*(M.dilate (r/(2 : ℝ)^n) (M.latticeReal (M.cellPoint n c))*p)
    rw [← mul_assoc,← M.dilate_mul_point,← hcv,M.dilate_comp,he]

theorem scaledTile_diameter :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ p x y : M.Point ℝ,
      x ∈ M.scaledRealTile r p → y ∈ M.scaledRealTile r p → M.gaugeDist x y ≤ C*r := by
  obtain ⟨C,hC,hDiam⟩ := M.realIncidenceCell_diameter
  refine ⟨C,hC,?_⟩
  rintro r hr p _ _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  rw [M.gaugeDist_mul_right,M.gaugeDist_dilate hr,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have hmem (z : M.Point ℝ) (hz : z ∈ M.realDigitTile) : z ∈ M.realIncidenceCell 0 1 := by
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    simp [M.latticeReal_one,M.dilate_one]
  simpa using hDiam 0 1 x y (hmem x hx) (hmem y hy)

theorem interiorChild :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ {r : ℝ}, 0 < r → ∀ p : M.Point ℝ,
      ∃ e : M.CellDigits n,
        let Q := M.scaledRealTile (r/(2 : ℝ)^n) (M.scaledTileDescendantCenter r p n e)
        (∀ x ∈ Q, ∀ y, M.gaugeDist y x < c*r → y ∈ M.scaledRealTile r p) ∧
        M.realPointVolume Q =
          ENNReal.ofReal (((2 : ℝ)^n)⁻¹^M.homogeneousDimension)*M.realPointVolume (M.scaledRealTile r p) := by
  obtain ⟨p₀,R,hR,hBall⟩ := M.realDigitTile_contains_gaugeBall
  obtain ⟨C,hC,hDiam⟩ := M.scaledTile_diameter
  let D := M.gaugeConstant
  have hD : 1 ≤ D := M.one_le_gaugeConstant
  let c := R/(4*D)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/c) (by norm_num : (1 : ℝ) < 2)
  let n := k+1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hsmall : C/(2 : ℝ)^n ≤ c := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_lt_iff₀ hc).mp hk
    rw [mul_comm] at hh
    exact hh.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) hc.le)
  have hcenter : p₀ ∈ M.realDigitTile := by
    apply hBall
    rw [gaugeDist,mul_inv_cancel]
    exact (M.gauge_lt_iff _ hR.le).mpr (fun i => by
      change |(0 : ℝ)| < R^M.weight i
      simpa using pow_pos hR (M.weight i))
  refine ⟨n,hn,c,hc,?_⟩
  intro r hr p
  let p' := M.dilate r p₀*p
  have hp' : p' ∈ M.scaledRealTile r p := ⟨_,⟨p₀,hcenter,rfl⟩,rfl⟩
  obtain ⟨e,he⟩ := (M.scaledTile_descendants r p p' n).mp hp'
  refine ⟨e,?_,?_⟩
  · intro x hx y hy
    have hxd : M.gaugeDist x p' ≤ c*r := calc
      _ ≤ C*(r/(2 : ℝ)^n) := hDiam (by positivity) _ _ _ hx he
      _ = (C/(2 : ℝ)^n)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hr.le
    have hdist : M.gaugeDist y p' < r*R := calc
      _ ≤ D*(M.gaugeDist y x+M.gaugeDist x p') := M.gaugeDist_triangle y x p'
      _ < D*(c*r+c*r) := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hy hxd) (by positivity)
      _ = r*R/2 := by
        unfold c
        field_simp
        <;> norm_num
      _ < _ := by nlinarith
    let z := M.dilate r⁻¹ (y*p⁻¹)
    have hz : M.dilate r z*p = y := by
      unfold z
      rw [M.dilate_comp,mul_inv_cancel₀ hr.ne',M.dilate_one,inv_mul_cancel_right]
    have hd : M.gaugeDist y p' = r*M.gaugeDist z p₀ := by
      rw [← hz]
      exact (M.gaugeDist_mul_right _ _ _).trans (M.gaugeDist_dilate hr _ _)
    have hzDist : M.gaugeDist z p₀ < R := lt_of_mul_lt_mul_left (hd ▸ hdist) hr.le
    exact ⟨_,⟨z,hBall z hzDist,rfl⟩,hz⟩
  · rw [M.scaledRealTile_volume (by positivity),M.scaledRealTile_volume hr]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_mul_inv,mul_pow,mul_comm]

end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def RealPointMeasurable (S : Set (M.Point ℝ)) : Prop :=
  letI := M.finiteIndex
  MeasurableSet ((fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' S)

theorem measurable_scaledRealTile {r : ℝ} (hr : 0 < r) (p : M.Point ℝ) :
    M.RealPointMeasurable (M.scaledRealTile r p) := by
  letI := M.finiteIndex
  let e := (M.weightedDilationMeasurableEquiv hr.ne').trans (M.rightTranslateMeasurableEquiv p)
  let S := {x : M.Index → ℝ | (⟨x⟩ : M.Point ℝ) ∈ M.realDigitTile}
  have he : (fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)) ⁻¹' M.scaledRealTile r p = e '' S := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
      exact ⟨y.coord,hy,congrArg (fun z : M.Point ℝ => z.coord) hx⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,⟨⟨y⟩,hy,rfl⟩,rfl⟩
  unfold RealPointMeasurable
  rw [he]
  exact e.measurableSet_image.mpr M.measurableSet_realDigitTile

theorem scaledTile_descendants_disjoint {r : ℝ} (hr : 0 < r) (p : M.Point ℝ) (n : ℕ) :
    Pairwise (fun c c' : M.CellDigits n =>
      Disjoint
        (M.scaledRealTile (r/(2 : ℝ)^n) (M.scaledTileDescendantCenter r p n c))
        (M.scaledRealTile (r/(2 : ℝ)^n) (M.scaledTileDescendantCenter r p n c'))) := by
  intro c c' hcc
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨_,⟨y,hy,rfl⟩,hxy⟩ ⟨_,⟨z,hz,rfl⟩,hxz⟩
  have he : M.dilate (r/(2 : ℝ)^n) (y*M.latticeReal (M.cellPoint n c)) =
      M.dilate (r/(2 : ℝ)^n) (z*M.latticeReal (M.cellPoint n c')) := by
    apply mul_right_cancel (b := p)
    simp only [M.dilate_mul_point,mul_assoc]
    exact hxy.trans hxz.symm
  have he' := (M.dilationEquiv (r/(2 : ℝ)^n) (by positivity)).injective he
  exact Set.disjoint_left.mp (M.tileSubdivision_disjoint n hcc)
    ⟨y,hy,rfl⟩ ⟨z,hz,he'.symm⟩

theorem measurable_realPoint_iUnion_finset {ι : Type*} (s : Finset ι)
    (A : ι → Set (M.Point ℝ)) (hA : ∀ i ∈ s, M.RealPointMeasurable (A i)) :
    M.RealPointMeasurable (⋃ i ∈ s, A i) := by
  letI := M.finiteIndex
  unfold RealPointMeasurable at *
  simp only [Set.preimage_iUnion]
  exact s.measurableSet_biUnion hA

theorem realPointVolume_biUnion_finset_le {ι : Type*} (s : Finset ι)
    (A : ι → Set (M.Point ℝ)) :
    M.realPointVolume (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, M.realPointVolume (A i) := by
  letI := M.finiteIndex
  unfold realPointVolume
  simp only [Set.preimage_iUnion]
  exact measure_biUnion_finset_le _ _

theorem sum_realPointVolume_descendants {r : ℝ} (hr : 0 < r) (p : M.Point ℝ) (n : ℕ) :
    letI := M.cellDigitsFintype n
    (∑ c : M.CellDigits n, M.realPointVolume
      (M.scaledRealTile (r/(2 : ℝ)^n) (M.scaledTileDescendantCenter r p n c))) =
      M.realPointVolume (M.scaledRealTile r p) := by
  letI := M.finiteIndex
  letI := M.cellDigitsFintype n
  let A (c : M.CellDigits n) := M.scaledRealTile (r/(2 : ℝ)^n) (M.scaledTileDescendantCenter r p n c)
  let f := fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)
  have he : f ⁻¹' M.scaledRealTile r p = ⋃ c ∈ (univ : Finset (M.CellDigits n)), f ⁻¹' A c := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,mem_univ,exists_prop,true_and]
    exact M.scaledTile_descendants r p (f x) n
  have hdis : Set.PairwiseDisjoint
      (↑(univ : Finset (M.CellDigits n)) : Set (M.CellDigits n)) (fun c => f ⁻¹' A c) := by
    intro c _ c' _ hne
    exact (M.scaledTile_descendants_disjoint hr p n hne).preimage f
  have hm (c : M.CellDigits n) (_ : c ∈ (univ : Finset (M.CellDigits n))) :
      MeasurableSet (f ⁻¹' A c) := M.measurable_scaledRealTile (by positivity) _
  change (∑ c : M.CellDigits n, volume (f ⁻¹' A c)) = volume (f ⁻¹' M.scaledRealTile r p)
  rw [he,measure_biUnion_finset hdis hm]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def insideBoundaryPoints (r ρ : ℝ) (p : M.Point ℝ) : Set (M.Point ℝ) :=
  {x | x ∈ M.scaledRealTile r p ∧
    ∃ y, y ∉ M.scaledRealTile r p ∧ M.gaugeDist y x < ρ}

theorem insideBoundary_volume_blocks :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) {r ρ : ℝ},
      0 < r → (∀ k < m, ρ < c*(r/((2 : ℝ)^n)^k)) → ∀ p : M.Point ℝ,
      ∃ U : Set (M.Point ℝ), M.RealPointMeasurable U ∧ M.insideBoundaryPoints r ρ p ⊆ U ∧
        M.realPointVolume U ≤ (ENNReal.ofReal (1-(((2 : ℝ)^n)⁻¹)^M.homogeneousDimension))^m*
          M.realPointVolume (M.scaledRealTile r p) := by
  classical
  obtain ⟨n,hn,c,hc,hchild⟩ := M.interiorChild
  let S := (2 : ℝ)^n
  let fraction := S⁻¹^M.homogeneousDimension
  let σ := ENNReal.ofReal (1-fraction)
  have hS : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hFrac₀ : 0 ≤ fraction := by unfold fraction; positivity
  have hFrac₁ : fraction ≤ 1 := by unfold fraction; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS)
  have hσ : σ+ENNReal.ofReal fraction = 1 := by
    unfold σ
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hFrac₁) hFrac₀,sub_add_cancel,ENNReal.ofReal_one]
  refine ⟨n,hn,c,hc,?_⟩
  intro m r ρ hr hBlock p
  change ∃ U, M.RealPointMeasurable U ∧ M.insideBoundaryPoints r ρ p ⊆ U ∧
    M.realPointVolume U ≤ σ^m*M.realPointVolume (M.scaledRealTile r p)
  induction m generalizing r p with
  | zero =>
    exact ⟨M.scaledRealTile r p,M.measurable_scaledRealTile hr p,fun _ hx => hx.1,by simp⟩
  | succ k ih =>
    let r' := r/S
    have hr' : 0 < r' := by unfold r'; positivity
    have hBlock' (j : ℕ) (hj : j < k) : ρ < c*(r'/S^j) := by
      have hh := hBlock (j+1) (Nat.succ_lt_succ hj)
      simpa only [r',div_div,pow_succ'] using hh
    have hcρ : ρ < c*r := by simpa only [pow_zero,div_one] using hBlock 0 (Nat.succ_pos _)
    let A (e : M.CellDigits n) := M.scaledRealTile r' (M.scaledTileDescendantCenter r p n e)
    obtain ⟨e₀,hgood,hvol⟩ := hchild hr p
    let I := (univ : Finset (M.CellDigits n)).erase e₀
    have hCov (e : M.CellDigits n) : A e ⊆ M.scaledRealTile r p :=
      fun x hx => (M.scaledTile_descendants r p x n).mpr ⟨e,hx⟩
    choose U hUM hUC hUV using fun e : M.CellDigits n =>
      ih hr' hBlock' (M.scaledTileDescendantCenter r p n e)
    refine ⟨⋃ e ∈ I, U e,M.measurable_realPoint_iUnion_finset I U (fun e _ => hUM e),?_,?_⟩
    · intro x hx
      obtain ⟨e,he⟩ := (M.scaledTile_descendants r p x n).mp hx.1
      obtain ⟨y,hy,hyx⟩ := hx.2
      have hne : e ≠ e₀ := by
        intro heq
        subst e
        exact hy (hgood x he y (hyx.trans hcρ))
      exact Set.mem_iUnion₂.mpr ⟨e,mem_erase.mpr ⟨hne,mem_univ _⟩,hUC e
        ⟨he,y,fun hy' => hy (hCov e hy'),hyx⟩⟩
    · have hAll := M.sum_realPointVolume_descendants hr p n
      have hVfin : M.realPointVolume (A e₀) ≠ ⊤ := by
        unfold A
        rw [M.scaledRealTile_volume hr']
        exact ENNReal.ofReal_ne_top
      have hVsum : (∑ e ∈ I, M.realPointVolume (A e)) =
          σ*M.realPointVolume (M.scaledRealTile r p) := by
        apply (ENNReal.add_right_inj hVfin).mp
        have hE : (∑ e ∈ I, M.realPointVolume (A e))+M.realPointVolume (A e₀) =
            ∑ e : M.CellDigits n, M.realPointVolume (A e) :=
          sum_erase_add _ _ (mem_univ _)
        rw [add_comm (M.realPointVolume (A e₀)),add_comm (M.realPointVolume (A e₀)),
          hE,hAll,show M.realPointVolume (A e₀) =
          ENNReal.ofReal fraction*M.realPointVolume (M.scaledRealTile r p) from hvol,
          ← add_mul,hσ,one_mul]
      calc
        _ ≤ ∑ e ∈ I, M.realPointVolume (U e) := M.realPointVolume_biUnion_finset_le I U
        _ ≤ ∑ e ∈ I, σ^k*M.realPointVolume (A e) := sum_le_sum fun e _ => hUV e
        _ = _ := by rw [← mul_sum,hVsum,pow_succ,mul_assoc]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def tiledScaleCenter (r : ℝ) (p : M.Point ℝ) (z : M.Point ℤ) : M.Point ℝ :=
  M.dilate r (M.latticeReal z)*p

theorem scaledTile_lattice_partition {r : ℝ} (hr : 0 < r) (p x : M.Point ℝ) :
    ∃! z : M.Point ℤ, x ∈ M.scaledRealTile r (M.tiledScaleCenter r p z) := by
  let w := M.dilate r⁻¹ (x*p⁻¹)
  have hw : M.dilate r w*p = x := by
    unfold w
    rw [M.dilate_comp,mul_inv_cancel₀ hr.ne',M.dilate_one,inv_mul_cancel_right]
  have he (z : M.Point ℤ) :
      x ∈ M.scaledRealTile r (M.tiledScaleCenter r p z) ↔
        ∃ u ∈ M.realDigitTile, u*M.latticeReal z = w := by
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,hx⟩
      refine ⟨u,hu,?_⟩
      have he' : M.dilate r (u*M.latticeReal z)*p = M.dilate r w*p := by
        rw [M.dilate_mul_point,mul_assoc]
        exact hx.trans hw.symm
      exact (M.dilationEquiv r hr.ne').injective (mul_right_cancel he')
    · rintro ⟨u,hu,he⟩
      refine ⟨_,⟨u,hu,rfl⟩,?_⟩
      change M.dilate r u*(M.dilate r (M.latticeReal z)*p) = x
      rw [← mul_assoc,← M.dilate_mul_point,he,hw]
  simpa only [he] using M.realDigitTile_translates w

theorem tiledScaleCenter_one (r : ℝ) (p : M.Point ℝ) :
    M.tiledScaleCenter r p 1 = p := by
  rw [tiledScaleCenter,M.latticeReal_one,show M.dilate r 1 = 1 from (M.dilationHom r).map_one,one_mul]

theorem scaledRealTile_center (r : ℝ) (p : M.Point ℝ) : p ∈ M.scaledRealTile r p := by
  refine ⟨_,⟨1,M.one_mem_realDigitTile,rfl⟩,?_⟩
  change M.dilate r 1*p = p
  rw [show M.dilate r 1 = 1 from (M.dilationHom r).map_one,one_mul]

theorem gaugeDist_tiledScaleCenter {r : ℝ} (hr : 0 < r) (p : M.Point ℝ) (z : M.Point ℤ) :
    M.gaugeDist (M.tiledScaleCenter r p z) p = r*M.latticeGauge z := by
  unfold tiledScaleCenter
  have h₁ : M.dilate r (1 : M.Point ℝ) = 1 := (M.dilationHom r).map_one
  calc
    _ = M.gaugeDist (M.dilate r (M.latticeReal z)*p) (M.dilate r 1*p) := by rw [h₁,one_mul]
    _ = _ := by
      rw [M.gaugeDist_mul_right,M.gaugeDist_dilate hr,gaugeDist,inv_one,mul_one]
      rfl

def realBoundaryPoints (r ρ : ℝ) (p : M.Point ℝ) : Set (M.Point ℝ) :=
  {x | (∃ y ∈ M.scaledRealTile r p, M.gaugeDist y x < ρ) ∧
    (∃ y ∉ M.scaledRealTile r p, M.gaugeDist y x < ρ)}

theorem realBoundary_volume_blocks :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 < A →
      ∃ N : ℕ, ∀ (m : ℕ) {r s : ℝ}, 0 < r → s ≤ r →
      (∀ k < m, A*s < c*(r/((2 : ℝ)^n)^k)) → ∀ p : M.Point ℝ,
      ∃ U : Set (M.Point ℝ), M.RealPointMeasurable U ∧ M.realBoundaryPoints r (A*s) p ⊆ U ∧
        M.realPointVolume U ≤ (N : ℝ≥0∞)*(ENNReal.ofReal (1-(((2 : ℝ)^n)⁻¹)^M.homogeneousDimension))^m*
          M.realPointVolume (M.scaledRealTile r p) := by
  classical
  letI := M.finiteIndex
  obtain ⟨n,hn,c,hc,hInside⟩ := M.insideBoundary_volume_blocks
  obtain ⟨C,hC,hDiam⟩ := M.scaledTile_diameter
  let D := M.gaugeConstant
  have hD : 0 ≤ D := zero_le_one.trans M.one_le_gaugeConstant
  refine ⟨n,hn,c,hc,?_⟩
  intro A hA
  let B := D*(C+D*(A+C))
  have hB : 0 ≤ B := by unfold B; positivity
  let I := M.latticeBall B 1
  letI : Fintype I := Fintype.ofEquiv _ (M.latticeBallEquiv hB 1).symm
  refine ⟨Fintype.card I,?_⟩
  intro m r s hr hs hm p
  let a (z : I) := M.tiledScaleCenter r p z.val
  let T := M.scaledRealTile r p
  let β := ENNReal.ofReal (1-(((2 : ℝ)^n)⁻¹)^M.homogeneousDimension)
  choose U hUM hUS hUV using fun z : I => hInside m hr hm (a z)
  refine ⟨⋃ z ∈ (univ : Finset I), U z,M.measurable_realPoint_iUnion_finset _ U (fun z _ => hUM z),?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,hzUnique⟩ := M.scaledTile_lattice_partition hr p x
    obtain ⟨y,hy,hyx⟩ := hx.1
    let pz := M.tiledScaleCenter r p z
    have hpz : M.gaugeDist pz x ≤ C*r := hDiam hr pz pz x (M.scaledRealTile_center r pz) hz
    have hyp : M.gaugeDist y p ≤ C*r := hDiam hr p y p hy (M.scaledRealTile_center r p)
    have hxy : M.gaugeDist x y ≤ A*r := by
      rw [M.gaugeDist_symm]
      exact hyx.le.trans (mul_le_mul_of_nonneg_left hs hA.le)
    have hzBound : M.gaugeDist pz p ≤ r*B := calc
      _ ≤ D*(M.gaugeDist pz x+M.gaugeDist x p) := M.gaugeDist_triangle pz x p
      _ ≤ D*(C*r+D*(A*r+C*r)) := by
        apply mul_le_mul_of_nonneg_left _ hD
        exact add_le_add hpz ((M.gaugeDist_triangle x y p).trans
          (mul_le_mul_of_nonneg_left (add_le_add hxy hyp) hD))
      _ = _ := by unfold B; ring
    have hzg : M.latticeGauge z ≤ B := by
      rw [M.gaugeDist_tiledScaleCenter hr] at hzBound
      exact le_of_mul_le_mul_left hzBound hr
    let i : I := ⟨z,by change M.latticeGauge (z*(1 : M.Point ℤ)⁻¹) ≤ B; simpa using hzg⟩
    have hxInside : x ∈ M.insideBoundaryPoints r (A*s) (a i) := by
      refine ⟨hz,?_⟩
      by_cases hz1 : z = 1
      · have he : a i = p := by
          change M.tiledScaleCenter r p z = p
          rw [hz1,M.tiledScaleCenter_one]
        rw [he]
        exact hx.2
      · refine ⟨y,?_,hyx⟩
        intro hy'
        have h0 : y ∈ M.scaledRealTile r (M.tiledScaleCenter r p 1) := by
          rwa [M.tiledScaleCenter_one]
        obtain ⟨u,_,hu⟩ := M.scaledTile_lattice_partition hr p y
        exact hz1 ((hu z hy').trans ((hu 1 h0).symm))
    exact Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hUS i hxInside⟩
  · have hV (z : I) : M.realPointVolume (M.scaledRealTile r (a z)) = M.realPointVolume T := by
      dsimp only [T]
      rw [M.scaledRealTile_volume hr,M.scaledRealTile_volume hr]
    calc
      _ ≤ ∑ z : I, M.realPointVolume (U z) := M.realPointVolume_biUnion_finset_le _ _
      _ ≤ ∑ _z : I, β^m*M.realPointVolume T := sum_le_sum fun z _ => (hUV z).trans_eq (by rw [hV z])
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,β,T]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

theorem geometric_threshold {S x y : ℝ} (hS : 1 < S) (hx : 0 < x) (hy : 0 < y) :
    ∃ m : ℕ, x/S^m ≤ y ∧ ∀ k < m, y < x/S^k := by
  have h : ∃ m : ℕ, x/S^m ≤ y := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (x/y) hS
    refine ⟨m,(div_le_iff₀ (by positivity)).mpr ?_⟩
    exact (by rw [mul_comm]; exact ((div_lt_iff₀ hy).mp hm).le)
  exact ⟨Nat.find h,Nat.find_spec h,fun k hk => lt_of_not_ge (Nat.find_min h hk)⟩

theorem geometricRate_pow {S b : ℝ} (hS : 1 < S) (hb : 0 < b) (hb₁ : b < 1) (m : ℕ) :
    b^m = (S^m)⁻¹^(-Real.log b/Real.log S) := by
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hSlog : 0 < Real.log S := Real.log_pos hS
  let ε := -Real.log b/Real.log S
  have he : S⁻¹^ε = b := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hS₀),Real.log_inv]
    rw [show -(Real.log S)*ε = Real.log b by
      unfold ε
      field_simp,Real.exp_log hb]
  change b^m = (S^m)⁻¹^ε
  calc
    _ = (S⁻¹^ε)^m := congrArg (fun x : ℝ => x^m) he.symm
    _ = S⁻¹^(ε*(m : ℝ)) := (Real.rpow_mul_natCast (inv_nonneg.mpr hS₀.le) _ _).symm
    _ = _ := by rw [mul_comm ε,Real.rpow_mul (inv_nonneg.mpr hS₀.le),Real.rpow_natCast,inv_pow]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem realCellBoundary :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, 0 < A → ∃ C ≥ 0, ∀ {s r : ℝ}, 0 < s → s ≤ r →
      ∀ p : M.Point ℝ, ∃ U : Set (M.Point ℝ),
      M.RealPointMeasurable U ∧ M.realBoundaryPoints r (A*s) p ⊆ U ∧
      M.realPointVolume U ≤ ENNReal.ofReal (C*(s/r)^ε*r^M.homogeneousDimension) := by
  letI := M.finiteIndex
  obtain ⟨n,hn,c,hc,hBoundary⟩ := M.realBoundary_volume_blocks
  let S := (2 : ℝ)^n
  let b := 1-S⁻¹^M.homogeneousDimension
  have hS : 1 < S := one_lt_pow₀ (by norm_num) (by omega : n ≠ 0)
  have hdim : 0 < M.homogeneousDimension := by
    change 0 < ∑ i : M.Index, M.weight i
    exact (M.positive M.xIndex).trans_le (single_le_sum (fun i _ => Nat.zero_le (M.weight i)) (mem_univ _))
  have hPow0 : 0 < S⁻¹^M.homogeneousDimension := by unfold S; positivity
  have hPow1 : S⁻¹^M.homogeneousDimension < 1 :=
    pow_lt_one₀ (by positivity) ((inv_lt_one₀ (zero_lt_one.trans hS)).mpr hS) hdim.ne'
  have hb : 0 < b := sub_pos.mpr hPow1
  have hb₁ : b < 1 := sub_lt_self _ hPow0
  let ε := -Real.log b/Real.log S
  have hε : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg hb hb₁)) (Real.log_pos hS)
  refine ⟨ε,hε,?_⟩
  intro A hA
  obtain ⟨N,hN⟩ := hBoundary A hA
  let C := (N : ℝ)*(A/c)^ε
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s r hs hsr p
  have hr : 0 < r := hs.trans_le hsr
  obtain ⟨m,hm,hPrev⟩ := geometric_threshold hS (mul_pos hc hr) (mul_pos hA hs)
  have hPrev' (k : ℕ) (hk : k < m) : A*s < c*(r/S^k) := by
    simpa only [mul_div_assoc] using hPrev k hk
  obtain ⟨U,hUM,hUC,hUV⟩ := hN m hr hsr hPrev' p
  refine ⟨U,hUM,hUC,hUV.trans ?_⟩
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hinv : (S^m)⁻¹ ≤ (A/c)*(s/r) := by
    have h := (div_le_iff₀ (pow_pos hS₀ m)).mp hm
    rw [show A/c*(s/r) = (A*s)/(c*r) by ring,inv_eq_one_div,div_le_div_iff₀ (pow_pos hS₀ m) (mul_pos hc hr)]
    simpa only [one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h
  have hpow : b^m ≤ (A/c)^ε*(s/r)^ε := by
    rw [geometricRate_pow hS hb hb₁,← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hinv hε.le
  rw [M.scaledRealTile_volume hr,← ENNReal.ofReal_pow hb.le,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (N : ℝ) * b^m * r^M.homogeneousDimension := by ring
    _ ≤ (N : ℝ) * ((A/c)^ε * (s/r)^ε) * r^M.homogeneousDimension :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (pow_nonneg hr.le _)
    _ = _ := by unfold C; ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem latticeReal_mem_realIncidenceCell (n : ℕ) (p z : M.Point ℤ) :
    M.latticeReal z ∈ M.realIncidenceCell n p ↔ z ∈ M.digitCell n p := by
  rw [M.mem_realIncidenceCell]
  constructor
  · rintro ⟨q,hq,hz⟩
    obtain ⟨z',_,hu⟩ := M.realDigitTile_translates (M.latticeReal z)
    have hz' := hu z ⟨1,M.one_mem_realDigitTile,one_mul _⟩
    have hq' := hu q hz
    exact (hq'.trans hz'.symm) ▸ hq
  · intro hz
    exact ⟨z,hz,1,M.one_mem_realDigitTile,one_mul _⟩

theorem gaugeDist_latticeReal (x y : M.Point ℤ) :
    M.gaugeDist (M.latticeReal x) (M.latticeReal y) = M.latticeGauge (x*y⁻¹) := by
  change M.gauge ((M.coefficientHom (Int.castRingHom ℝ) x)*
    (M.coefficientHom (Int.castRingHom ℝ) y)⁻¹) = M.gauge (M.coefficientHom (Int.castRingHom ℝ) (x*y⁻¹))
  rw [map_mul,map_inv]

def latticeBoundaryPoints (n : ℕ) (ρ : ℝ) (p : M.Point ℤ) : Set (M.Point ℤ) :=
  {x | (∃ y ∈ M.digitCell n p, M.gaugeDist (M.latticeReal y) (M.latticeReal x) < ρ) ∧
    (∃ y ∉ M.digitCell n p, M.gaugeDist (M.latticeReal y) (M.latticeReal x) < ρ)}

theorem latticeBoundaryPoints_finite (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : M.Point ℤ) :
    (M.latticeBoundaryPoints n ρ p).Finite := by
  classical
  letI := M.finiteIndex
  let I := M.digitCell n p
  have hI : I.Finite := Set.finite_range _
  let S (y : M.Point ℤ) := {x : M.Point ℤ | M.latticeGauge (x*y⁻¹) ≤ ρ}
  have hS (y : M.Point ℤ) : (S y).Finite := by
    letI : Fintype (S y) := Fintype.ofEquiv _ (M.latticeBallEquiv hρ y).symm
    exact Set.toFinite _
  apply (hI.biUnion (fun y _ => hS y)).subset
  intro x hx
  obtain ⟨y,hy,hyx⟩ := hx.1
  refine Set.mem_iUnion₂.mpr ⟨y,hy,?_⟩
  rw [M.gaugeDist_symm,M.gaugeDist_latticeReal] at hyx
  exact hyx.le

private theorem unitTile_union_volume (S : Finset (M.Point ℤ)) :
    M.realPointVolume (⋃ x ∈ S, M.rightTranslateTile M.realDigitTile (M.latticeReal x)) = S.card := by
  letI := M.finiteIndex
  let f := fun x : M.Index → ℝ => (⟨x⟩ : M.Point ℝ)
  let W (x : M.Point ℤ) := M.rightTranslateTile M.realDigitTile (M.latticeReal x)
  have hdis : Set.PairwiseDisjoint (↑S : Set (M.Point ℤ)) (fun x => f ⁻¹' W x) := by
    intro x _ y _ hxy
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨u,_,hu⟩ := M.realDigitTile_translates (f z)
    exact hxy ((hu x hzx).trans ((hu y hzy).symm))
  have hm (x) (_ : x ∈ S) : MeasurableSet (f ⁻¹' W x) := by
    have he : W x = M.scaledRealTile 1 (M.latticeReal x) := by
      unfold W scaledRealTile
      simp_rw [M.dilate_one]
      rw [Set.image_id']
    rw [he]
    exact M.measurable_scaledRealTile zero_lt_one _
  have hVol (x : M.Point ℤ) : volume (f ⁻¹' W x) = 1 :=
    (M.realPointVolume_translate _ _).trans M.volume_realDigitTile
  unfold realPointVolume
  change volume (f ⁻¹' ⋃ x ∈ S, W x) = _
  simp only [Set.preimage_iUnion]
  rw [measure_biUnion_finset hdis hm]
  simp [hVol]

theorem incidenceBoundary :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : ℝ, 0 < A → ∃ C ≥ 0, ∀ (n : ℕ) {s : ℝ},
      0 < s → s ≤ (2 : ℝ)^n → ∀ p : M.Point ℤ,
      ((M.latticeBoundaryPoints n (A*s) p).ncard : ℝ) ≤
        C*(s/(2 : ℝ)^n)^ε*((2 : ℝ)^n)^M.homogeneousDimension := by
  classical
  letI := M.finiteIndex
  obtain ⟨ε,hε,hBoundary⟩ := M.realCellBoundary
  obtain ⟨B,hB,hDiam⟩ := M.scaledTile_diameter
  refine ⟨ε,hε,?_⟩
  intro A hA
  let D := M.gaugeConstant
  let A' := D*(A+B*A)+1
  have hD : 0 ≤ D := zero_le_one.trans M.one_le_gaugeConstant
  have hA' : 0 < A' := by unfold A'; positivity
  obtain ⟨C,hC,hCov⟩ := hBoundary A' hA'
  refine ⟨C,hC,?_⟩
  intro n s hs hsR p
  let r := (2 : ℝ)^n
  let ρ := A*s
  let X := M.latticeBoundaryPoints n ρ p
  have hX := M.latticeBoundaryPoints_finite n (by positivity : 0 ≤ ρ) p
  let S := hX.toFinset
  have hcard : X.ncard = S.card := Set.ncard_eq_toFinset_card X hX
  let a := M.latticeReal (M.dilate ((2 : ℤ)^n) p)
  have hAeq : M.realIncidenceCell n p = M.scaledRealTile r a := rfl
  obtain ⟨U,_,hUC,hUV⟩ := hCov hs hsR a
  have hW : (⋃ x ∈ S, M.rightTranslateTile M.realDigitTile (M.latticeReal x)) ⊆ U := by
    intro v hv
    obtain ⟨x,hx,hvx⟩ := Set.mem_iUnion₂.mp hv
    have hxX : x ∈ X := hX.mem_toFinset.mp hx
    obtain ⟨y,hy,hdy⟩ := hxX.1
    obtain ⟨z,hz,hdz⟩ := hxX.2
    have hρ : 1 ≤ ρ := by
      by_contra! h
      have hy' : y = x := by
        by_contra hy'
        exact (not_lt_of_ge (M.one_le_gaugeDist_lattice y x hy')) (hdy.trans h)
      have hz' : z = x := by
        by_contra hz'
        exact (not_lt_of_ge (M.one_le_gaugeDist_lattice z x hz')) (hdz.trans h)
      exact hz (hz'.trans hy'.symm ▸ hy)
    have hSmall : M.gaugeDist (M.latticeReal x) v ≤ B := by
      have he : M.rightTranslateTile M.realDigitTile (M.latticeReal x) =
          M.scaledRealTile 1 (M.latticeReal x) := by
        unfold scaledRealTile; simp_rw [M.dilate_one]; rw [Set.image_id']
      rw [he] at hvx
      simpa only [mul_one] using hDiam zero_lt_one _ _ _ (M.scaledRealTile_center _ _) hvx
    have hmove (u : M.Point ℤ) (hu : M.gaugeDist (M.latticeReal u) (M.latticeReal x) < ρ) :
        M.gaugeDist (M.latticeReal u) v < A'*s := by
      calc
        _ ≤ D*(M.gaugeDist (M.latticeReal u) (M.latticeReal x)+M.gaugeDist (M.latticeReal x) v) :=
          M.gaugeDist_triangle _ _ _
        _ ≤ D*(ρ+B*ρ) := mul_le_mul_of_nonneg_left
          (add_le_add hu.le (hSmall.trans (le_mul_of_one_le_right hB hρ))) hD
        _ < _ := by unfold A' ρ; nlinarith
    apply hUC
    refine ⟨⟨M.latticeReal y,?_,hmove y hdy⟩,⟨M.latticeReal z,?_,hmove z hdz⟩⟩
    · rw [← hAeq,M.latticeReal_mem_realIncidenceCell]
      exact hy
    · rw [← hAeq,M.latticeReal_mem_realIncidenceCell]
      exact hz
  have hCard : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal (C*(s/r)^ε*r^M.homogeneousDimension) := by
    rw [← M.unitTile_union_volume S]
    exact (measure_mono (Set.preimage_mono hW)).trans hUV
  change (X.ncard : ℝ) ≤ C*(s/r)^ε*r^M.homogeneousDimension
  rw [hcard]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  simpa only [ENNReal.ofReal_natCast] using hCard

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev IncidenceRow := ℤ × M.Vertical (R := ℤ)

def incidenceRowX (g : M.Point ℤ) : M.IncidenceRow :=
  (g.coord M.xIndex,(M.rowYX.symm g).2)

def incidenceRowY (g : M.Point ℤ) : M.IncidenceRow :=
  (g.coord M.yIndex,(M.rowXY.symm g).2)

theorem incidenceRowX_opp_injective {g h : M.Point ℤ} (hr : M.incidenceRowX g = M.incidenceRowX h)
    (hy : g.coord M.yIndex = h.coord M.yIndex) : g = h := by
  apply M.rowYX.symm.injective
  have hx : g.coord M.xIndex = h.coord M.xIndex := congrArg (fun x : M.IncidenceRow => x.1) hr
  have hv : (M.rowYX.symm g).2 = (M.rowYX.symm h).2 := congrArg (fun x : M.IncidenceRow => x.2) hr
  exact Prod.ext (Prod.ext hx hy) hv

theorem incidenceRowY_opp_injective {g h : M.Point ℤ} (hr : M.incidenceRowY g = M.incidenceRowY h)
    (hx : g.coord M.xIndex = h.coord M.xIndex) : g = h := by
  apply M.rowXY.symm.injective
  have hy : g.coord M.yIndex = h.coord M.yIndex := congrArg (fun x : M.IncidenceRow => x.1) hr
  have hv : (M.rowXY.symm g).2 = (M.rowXY.symm h).2 := congrArg (fun x : M.IncidenceRow => x.2) hr
  exact Prod.ext (Prod.ext hx hy) hv

theorem mul_coord_weight_one (g h : M.Point ℤ) {i : M.Index} (hi : M.weight i = 1) :
    (g*h).coord i = g.coord i+h.coord i := by
  change (M.product g h).coord i = _
  simp [product,M.correction_eq_zero_at_weight_one i hi]

theorem cellPoint_coord_weight_one (n : ℕ) (c : M.CellDigits n) {i : M.Index} (hi : M.weight i = 1) :
    (M.cellPoint n c).coord i ∈ Set.Ico 0 ((2 : ℤ)^n) := by
  induction n with
  | zero => change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < 1; norm_num
  | succ n ih =>
    rcases c with ⟨a,b⟩
    have ha := ih a
    have hb : 0 ≤ b.val.coord i ∧ b.val.coord i < 2 := by simpa only [digitBase,hi,pow_one] using b.property i
    have hir : 0 < (2 : ℤ)^n := by positivity
    change (M.cellPoint n a * M.dilate ((2 : ℤ)^n) b.val).coord i ∈ Set.Ico 0 ((2 : ℤ)^(n+1))
    rw [M.mul_coord_weight_one _ _ hi]
    simp only [dilate,hi,pow_one,pow_succ,Set.mem_Ico] at ha ⊢
    obtain hb₀ | hb₁ : b.val.coord i = 0 ∨ b.val.coord i = 1 := by omega
    · rw [hb₀,mul_zero,add_zero]
      exact ⟨ha.1,by linarith [ha.2]⟩
    · rw [hb₁,mul_one]
      exact ⟨by positivity [ha.1],by linarith [ha.2]⟩

theorem digitCell_coord_weight_one {n : ℕ} {p g : M.Point ℤ} (hg : g ∈ M.digitCell n p)
    {i : M.Index} (hi : M.weight i = 1) :
    g.coord i - (M.dilate ((2 : ℤ)^n) p).coord i ∈ Set.Ico 0 ((2 : ℤ)^n) := by
  rcases hg with ⟨a,rfl⟩
  change (M.cellDivision n (a,p)).coord i - _ ∈ _
  rw [M.cellDivision_apply,M.mul_coord_weight_one _ _ hi,add_sub_cancel_right]
  exact M.cellPoint_coord_weight_one n a hi

def latticeCellFinset (n : ℕ) (p : M.Point ℤ) : Finset (M.Point ℤ) := by
  classical
  exact univ.image fun c : M.CellDigits n => M.cellDivision n (c,p)

@[simp] theorem mem_latticeCellFinset (n : ℕ) (p g : M.Point ℤ) :
    g ∈ M.latticeCellFinset n p ↔ g ∈ M.digitCell n p := by
  classical
  simp [latticeCellFinset,digitCell]

theorem card_latticeCellFinset (n : ℕ) (p : M.Point ℤ) :
    (M.latticeCellFinset n p).card = (2^n)^M.homogeneousDimension := by
  classical
  rw [latticeCellFinset,card_image_of_injective _ (fun a b h =>
    congrArg Prod.fst ((M.cellDivision n).injective h)),card_univ]
  simpa only [cellRepresentatives,card_image_of_injective _ (M.cellPoint_injective n),card_univ] using
    M.card_cellRepresentatives n

theorem card_cellRow_le {n : ℕ} (p : M.Point ℤ) (π : M.Point ℤ → M.IncidenceRow)
    (i : M.Index) (hi : M.weight i = 1)
    (hinj : ∀ {g h}, π g = π h → g.coord i = h.coord i → g = h) (v : M.IncidenceRow) :
    letI : DecidableEq M.IncidenceRow := Classical.decEq _
    ((M.latticeCellFinset n p).filter (fun g => π g = v)).card ≤ 2^n := by
  classical
  letI : DecidableEq M.IncidenceRow := Classical.decEq _
  let S := (M.latticeCellFinset n p).filter (fun g => π g = v)
  let B := M.dilate ((2 : ℤ)^n) p
  let f (g : M.Point ℤ) := g.coord i-B.coord i
  have hmaps : ∀ g ∈ S, f g ∈ Ico (0 : ℤ) ((2 : ℤ)^n) := by
    intro g hg
    exact mem_Ico.mpr (M.digitCell_coord_weight_one
      ((M.mem_latticeCellFinset n p g).mp (mem_filter.mp hg).1) hi)
  have hInj : Set.InjOn f S := by
    intro g hg h hh he
    apply hinj ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
    exact sub_left_injective he
  have hb : (Ico (0 : ℤ) ((2 : ℤ)^n)).card = 2^n := by
    rw [Int.card_Ico,sub_zero,show (2 : ℤ)^n = ((2^n : ℕ) : ℤ) by norm_cast,Int.toNat_natCast]
  show S.card ≤ _
  rw [← hb]
  exact card_le_card_of_injOn f (fun g hg => hmaps g (mem_coe.mp hg)) hInj

def cellEdgeMass (n : ℕ) : ℝ := (((2 : ℝ)^n)^M.homogeneousDimension)⁻¹

def cellRowMass (n : ℕ) : ℝ := (((2 : ℝ)^n)^(M.homogeneousDimension-1))⁻¹

theorem cellRowMass_div (n : ℕ) : M.cellRowMass n/(2 : ℝ)^n = M.cellEdgeMass n := by
  letI := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  unfold cellRowMass cellEdgeMass
  rw [div_eq_mul_inv,← mul_inv,← pow_succ,Nat.sub_add_cancel hq]

theorem cellMass_probability (n : ℕ) (p : M.Point ℤ) :
    ∑ _g ∈ M.latticeCellFinset n p, M.cellEdgeMass n = 1 := by
  rw [sum_const,nsmul_eq_mul,M.card_latticeCellFinset,cellEdgeMass]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem cellRow_density {n : ℕ} (p : M.Point ℤ) (π : M.Point ℤ → M.IncidenceRow)
    (i : M.Index) (hi : M.weight i = 1)
    (hinj : ∀ {g h}, π g = π h → g.coord i = h.coord i → g = h) (v : M.IncidenceRow) :
    letI : DecidableEq M.IncidenceRow := Classical.decEq _
    (∑ _g ∈ (M.latticeCellFinset n p).filter (fun g => π g = v), M.cellEdgeMass n) ≤ M.cellRowMass n := by
  classical
  have h := M.card_cellRow_le (n := n) p π i hi hinj v
  rw [sum_const,nsmul_eq_mul,← M.cellRowMass_div]
  have hn : (0 : ℝ) < (2 : ℝ)^n := by positivity
  rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm (M.cellRowMass n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by unfold cellRowMass; positivity)

theorem cellRow_marginals (n : ℕ) (p : M.Point ℤ) (v : M.IncidenceRow) :
    letI : DecidableEq M.IncidenceRow := Classical.decEq _
    (∑ _g ∈ (M.latticeCellFinset n p).filter (fun g => M.incidenceRowX g = v), M.cellEdgeMass n) ≤ M.cellRowMass n ∧
    (∑ _g ∈ (M.latticeCellFinset n p).filter (fun g => M.incidenceRowY g = v), M.cellEdgeMass n) ≤ M.cellRowMass n :=
  ⟨M.cellRow_density p _ _ M.yWeight M.incidenceRowX_opp_injective v,
    M.cellRow_density p _ _ M.xWeight M.incidenceRowY_opp_injective v⟩

theorem cellRow_fiber_sum {n : ℕ} (p : M.Point ℤ) (π : M.Point ℤ → M.IncidenceRow)
    (i : M.Index) (hi : M.weight i = 1) (v : M.IncidenceRow)
    (edge : ℤ → M.Point ℤ) (hπ : ∀ z, π (edge z) = v) (he : ∀ z, (edge z).coord i = z)
    (hinj : ∀ {g h}, π g = π h → g.coord i = h.coord i → g = h) (f : M.Point ℤ → ℝ) :
    letI : DecidableEq M.IncidenceRow := Classical.decEq _
    let b := (M.dilate ((2 : ℤ)^n) p).coord i
    ∑ g ∈ (M.latticeCellFinset n p).filter (fun g => π g = v), M.cellEdgeMass n*f g =
      M.cellRowMass n*(∑ j ∈ Ico (0 : ℤ) ((2 : ℤ)^n),
        if edge (b+j) ∈ M.latticeCellFinset n p then f (edge (b+j))/(2 : ℝ)^n else 0) := by
  classical
  letI : DecidableEq M.IncidenceRow := Classical.decEq _
  dsimp only
  let b := (M.dilate ((2 : ℤ)^n) p).coord i
  let S := (M.latticeCellFinset n p).filter (fun g => π g = v)
  let U := Ico (0 : ℤ) ((2 : ℤ)^n)
  let J := U.filter (fun j => edge (b+j) ∈ M.latticeCellFinset n p)
  change (∑ g ∈ S, M.cellEdgeMass n*f g) = M.cellRowMass n*(∑ j ∈ U,
    if edge (b+j) ∈ M.latticeCellFinset n p then f (edge (b+j))/(2 : ℝ)^n else 0)
  rw [← sum_filter,mul_sum]
  simp_rw [← mul_div_assoc,← div_mul_eq_mul_div,M.cellRowMass_div]
  refine sum_bij (fun g _ => g.coord i-b) ?_ ?_ ?_ ?_
  · intro g hg
    have hgC := (mem_filter.mp hg).1
    have hgπ := (mem_filter.mp hg).2
    have hgi := M.digitCell_coord_weight_one ((M.mem_latticeCellFinset n p g).mp hgC) hi
    have heq : edge (b+(g.coord i-b)) = g := by
      apply hinj ((hπ _).trans hgπ.symm)
      rw [he]
      ring
    exact mem_filter.mpr ⟨mem_Ico.mpr hgi,heq.symm ▸ hgC⟩
  · intro g hg h hh hz
    apply hinj ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
    exact sub_left_injective hz
  · intro j hj
    refine ⟨edge (b+j),mem_filter.mpr ⟨(mem_filter.mp hj).2,hπ _⟩,?_⟩
    rw [he]
    ring
  · intro g hg
    congr 2
    apply hinj ((mem_filter.mp hg).2.trans (hπ _).symm)
    rw [he]
    ring

theorem cellRootWeight :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ (n : ℕ) {D : ℝ}, (2 : ℝ)^n ≤ D → ∀ o : M.Point ℝ,
      ∀ S : Finset (M.Point ℤ),
        (∀ p ∈ S, ∃ x ∈ M.digitCell n p, M.gaugeDist (M.latticeReal x) o ≤ D) →
        (S.card : ℝ)*((2 : ℝ)^n)^M.homogeneousDimension ≤ C*D^M.homogeneousDimension := by
  classical
  letI := M.finiteIndex
  obtain ⟨K,hK,hDiam⟩ := M.realIncidenceCell_diameter
  let B := M.gaugeConstant*(K+1)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant (by linarith)
  let C := (3 : ℝ)^Fintype.card M.Index*(2*M.gaugeConstant*B)^M.homogeneousDimension
  refine ⟨C,by unfold C; positivity [M.one_le_gaugeConstant],?_⟩
  intro n D hD o S hS
  have hD₁ : 1 ≤ D := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hD
  let U := S.biUnion (M.latticeCellFinset n)
  have hdis : Set.PairwiseDisjoint (↑S : Set (M.Point ℤ)) (M.latticeCellFinset n) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (M.digitCell_disjoint n hpq)
      ((M.mem_latticeCellFinset n p x).mp hx) ((M.mem_latticeCellFinset n q x).mp hy)
  have hU : (U.card : ℝ) = (S.card : ℝ)*((2 : ℝ)^n)^M.homogeneousDimension := by
    unfold U
    rw [card_biUnion hdis]
    simp [M.card_latticeCellFinset]
  rw [← hU]
  have hClose (y : M.Point ℤ) (hy : y ∈ U) : M.gaugeDist (M.latticeReal y) o ≤ B*D := by
    obtain ⟨p,hp,hy⟩ := mem_biUnion.mp hy
    obtain ⟨x,hxC,hxo⟩ := hS p hp
    have hyC := (M.mem_latticeCellFinset n p y).mp hy
    have hdyx := hDiam n p (M.latticeReal y) (M.latticeReal x)
      ((M.latticeReal_mem_realIncidenceCell n p y).mpr hyC)
      ((M.latticeReal_mem_realIncidenceCell n p x).mpr hxC)
    refine (M.gaugeDist_triangle (M.latticeReal y) (M.latticeReal x) o).trans ?_
    unfold B
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hdyx.trans (mul_le_mul_of_nonneg_left hD hK)) hxo)
      (zero_le_one.trans M.one_le_gaugeConstant)
  have h := M.lattice_count_real_center (one_le_mul_of_one_le_of_one_le hB hD₁) o U hClose
  refine h.trans_eq ?_
  unfold C
  rw [← mul_assoc (2*M.gaugeConstant),mul_pow]
  ring

theorem cellChildren_weight (n : ℕ) :
    ∑ _e : M.Digit, (((2 : ℝ)^n)^M.homogeneousDimension) =
      ((2 : ℝ)^(n+1))^M.homogeneousDimension := by
  rw [sum_const,nsmul_eq_mul,card_univ,M.card_digit,pow_succ,mul_pow]
  push_cast
  ring

end NilpotentActions.GradedModel
end
