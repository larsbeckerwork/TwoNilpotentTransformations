module

public import Nilpotent.Geometry.Digits
public import Nilpotent.Maximal.SampledConvolution

/-!
# Row residues
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def coordinateCube := {u : M.Point ℝ // ∀ i, u.coord i ∈ Set.Ico (0 : ℝ) 1}

theorem cubeWeightOrder : WellFounded (fun i j : M.Index => M.weight i < M.weight j) :=
  (measure M.weight).wf

def divisionCorrection (i : M.Index) (a : M.Index → ℝ) (b : M.Index → ℤ) : ℝ :=
  (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a (fun j => (b j : ℝ)))

def cubeStage (x : M.Point ℝ) (i : M.Index)
    (lower : ∀ j : M.Index, M.weight j < M.weight i → ℝ × ℤ) : ℝ × ℤ :=
  let a j := if h : M.weight j < M.weight i then (lower j h).1 else 0
  let b j := if h : M.weight j < M.weight i then (lower j h).2 else 0
  let u := x.coord i-M.divisionCorrection i a b
  (Int.fract u,⌊u⌋)

def cubeParts (x : M.Point ℝ) : M.Index → ℝ × ℤ := M.cubeWeightOrder.fix (M.cubeStage x)

def cubeReal (x : M.Point ℝ) : M.Point ℝ := ⟨fun i => (M.cubeParts x i).1⟩

def cubeInteger (x : M.Point ℝ) : M.Point ℤ := ⟨fun i => (M.cubeParts x i).2⟩

theorem cubeParts_apply (x : M.Point ℝ) (i : M.Index) :
    let u := x.coord i-M.divisionCorrection i (M.cubeReal x).coord (M.cubeInteger x).coord
    M.cubeParts x i = (Int.fract u,⌊u⌋) := by
  dsimp only
  conv_lhs => unfold cubeParts; rw [WellFounded.fix_eq]
  unfold cubeStage
  have hc : M.divisionCorrection i
      (fun j => if M.weight j < M.weight i then (M.cubeParts x j).1 else 0)
      (fun j => if M.weight j < M.weight i then (M.cubeParts x j).2 else 0) =
      M.divisionCorrection i (M.cubeReal x).coord (M.cubeInteger x).coord := by
    unfold divisionCorrection
    apply M.correction_eval_congr_below
    intro j hj
    cases j with
    | inl j => exact if_pos hj
    | inr j => exact congrArg (fun z : ℤ => (z : ℝ)) (if_pos hj)
  rw [← hc]
  rfl

theorem cubeReal_mem (x : M.Point ℝ) (i : M.Index) : (M.cubeReal x).coord i ∈ Set.Ico (0 : ℝ) 1 := by
  change (M.cubeParts x i).1 ∈ _
  rw [M.cubeParts_apply]
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem cubeDivision (x : M.Point ℝ) : M.cubeReal x*M.latticeReal (M.cubeInteger x) = x := by
  ext i
  change (M.cubeParts x i).1+((M.cubeParts x i).2 : ℝ)+
    M.divisionCorrection i (M.cubeReal x).coord (M.cubeInteger x).coord = x.coord i
  rw [M.cubeParts_apply,Int.fract_add_floor,sub_add_cancel]

theorem cubeParts_join (x : M.coordinateCube) (p : M.Point ℤ) (i : M.Index) :
    M.cubeParts (x.val*M.latticeReal p) i = (x.val.coord i,p.coord i) := by
  let g := x.val*M.latticeReal p
  change M.cubeParts g i = _
  induction i using M.cubeWeightOrder.induction with
  | h i ih =>
    have hc : M.divisionCorrection i (M.cubeReal g).coord (M.cubeInteger g).coord =
        M.divisionCorrection i x.val.coord p.coord := by
      unfold divisionCorrection
      apply M.correction_eval_congr_below
      intro j hj
      cases j with
      | inl j => exact congrArg Prod.fst (ih j hj)
      | inr j => exact congrArg (fun v : ℝ × ℤ => (v.2 : ℝ)) (ih j hj)
    have hg : g.coord i = x.val.coord i+(p.coord i : ℝ)+M.divisionCorrection i x.val.coord p.coord := rfl
    have hF : ⌊x.val.coord i⌋ = 0 := Int.floor_eq_zero_iff.mpr (x.property i)
    have hR : Int.fract (x.val.coord i) = x.val.coord i := by simp [Int.fract,hF]
    rw [M.cubeParts_apply,hg,hc,add_sub_cancel_right,add_comm (x.val.coord i),
      Int.floor_intCast_add,Int.fract_intCast_add,hR,hF,add_zero]

def divideCoordinateCube : M.coordinateCube × M.Point ℤ ≃ M.Point ℝ where
  toFun u := u.1.val*M.latticeReal u.2
  invFun x := (⟨M.cubeReal x,M.cubeReal_mem x⟩,M.cubeInteger x)
  left_inv := by
    rintro ⟨x,p⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i
      exact congrArg Prod.fst (M.cubeParts_join x p i)
    · ext i
      exact congrArg Prod.snd (M.cubeParts_join x p i)
  right_inv := M.cubeDivision

theorem measurable_cubeParts (i : M.Index) :
    Measurable (fun x : M.Index → ℝ => (M.cubeParts ⟨x⟩ i).1) ∧
    Measurable (fun x : M.Index → ℝ => (M.cubeParts ⟨x⟩ i).2) := by
  induction i using M.cubeWeightOrder.induction with
  | h i ih =>
    let w (x : M.Index → ℝ) (j : M.Index) := if M.weight j < M.weight i then (M.cubeParts ⟨x⟩ j).1 else 0
    let p (x : M.Index → ℝ) (j : M.Index) := if M.weight j < M.weight i then (M.cubeParts ⟨x⟩ j).2 else 0
    have hw (j) : Measurable (fun x => w x j) := by
      by_cases hj : M.weight j < M.weight i
      · simpa only [w,if_pos hj] using (ih j hj).1
      · simp only [w,if_neg hj]; exact measurable_const
    have hp (j) : Measurable (fun x => p x j) := by
      by_cases hj : M.weight j < M.weight i
      · simpa only [p,if_pos hj] using (ih j hj).2
      · simp only [p,if_neg hj]; exact measurable_const
    let u (x : M.Index → ℝ) := x i-M.divisionCorrection i (w x) (p x)
    have hc : Measurable (fun x => M.divisionCorrection i (w x) (p x)) := by
      unfold divisionCorrection
      apply M.measurable_eval_correction
      intro j
      cases j with
      | inl j => exact hw j
      | inr j => exact (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp (hp j)
    have hu : Measurable u := (measurable_pi_apply i).sub hc
    have he (x : M.Index → ℝ) : M.cubeParts ⟨x⟩ i = (Int.fract (u x),⌊u x⌋) := by
      conv_lhs => unfold cubeParts; rw [WellFounded.fix_eq]
      rfl
    simp_rw [he]
    exact ⟨hu.sub ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp hu)),
      Int.measurable_floor.comp hu⟩

theorem cubeVertical (x : M.Vertical (R := ℝ)) :
    M.cubeReal x.val ∈ M.Vertical (R := ℝ) ∧ M.cubeInteger x.val ∈ M.Vertical (R := ℤ) := by
  have hx : (x.val.coord M.xIndex,x.val.coord M.yIndex) = (0,0) := congrArg Multiplicative.toAdd x.property
  have he (i) (hi : M.weight i = 1) (hx : x.val.coord i = 0) : M.cubeParts x.val i = (0,0) := by
    rw [M.cubeParts_apply,hx,divisionCorrection,M.correction_eq_zero_at_weight_one i hi]
    simp
  have hX := he M.xIndex M.xWeight (congrArg Prod.fst hx)
  have hY := he M.yIndex M.yWeight (congrArg Prod.snd hx)
  constructor
  · change Multiplicative.ofAdd ((M.cubeParts x.val M.xIndex).1,(M.cubeParts x.val M.yIndex).1) = 1
    rw [hX,hY]; rfl
  · change Multiplicative.ofAdd ((M.cubeParts x.val M.xIndex).2,(M.cubeParts x.val M.yIndex).2) = 1
    rw [hX,hY]; rfl

theorem cubeVerticalDivision (x : M.Vertical (R := ℝ)) :
    ∃! p : M.Vertical (R := ℤ), ∃ ρ : M.Vertical (R := ℝ),
      (∀ i, ρ.val.coord i ∈ Set.Ico (0 : ℝ) 1) ∧ ρ.val*M.latticeReal p.val = x.val := by
  obtain ⟨hρ,hp⟩ := M.cubeVertical x
  refine ⟨⟨M.cubeInteger x.val,hp⟩,⟨⟨M.cubeReal x.val,hρ⟩,M.cubeReal_mem x.val,M.cubeDivision x.val⟩,?_⟩
  rintro p ⟨ρ,hBox,h⟩
  apply Subtype.ext
  have he : M.divideCoordinateCube (⟨ρ.val,hBox⟩,p.val) = x.val := h
  have hh := congrArg M.divideCoordinateCube.symm he
  rw [Equiv.symm_apply_apply] at hh
  exact congrArg Prod.snd hh

theorem scaledVerticalCube_bound {t : ℝ} (ht : 1 ≤ t) (ρ : M.Vertical (R := ℝ))
    (hρ : ∀ i, ρ.val.coord i ∈ Set.Ico (0 : ℝ) 1) :
    letI := M.finiteIndex
    ‖(M.dilate t⁻¹ ρ.val⁻¹).coord‖ ≤ t⁻¹^2 := by
  letI := M.finiteIndex
  have ht₀ : 0 ≤ t⁻¹ := inv_nonneg.mpr (zero_le_one.trans ht)
  have ht₁ : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hh : (ρ.val.coord M.xIndex,ρ.val.coord M.yIndex) = (0,0) := congrArg Multiplicative.toAdd ρ.property
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro i
  change ‖t⁻¹^M.weight i*(-ρ.val.coord i)‖ ≤ _
  rw [norm_mul,norm_neg,Real.norm_of_nonneg (pow_nonneg ht₀ _)]
  by_cases hi : M.weight i = 1
  · have hX : ρ.val.coord M.xIndex = 0 := congrArg Prod.fst hh
    have hY : ρ.val.coord M.yIndex = 0 := congrArg Prod.snd hh
    rcases M.horizontal i hi with rfl | rfl <;> simp [hX,hY,sq_nonneg]
  · have hWeight : 2 ≤ M.weight i := by have := M.positive i; omega
    have hP := pow_le_pow_of_le_one ht₀ ht₁ hWeight
    have hR : ‖ρ.val.coord i‖ ≤ 1 := by rw [Real.norm_of_nonneg (hρ i).1]; exact (hρ i).2.le
    exact (mul_le_mul_of_nonneg_left hR (pow_nonneg ht₀ _)).trans (by simpa only [mul_one] using hP)

theorem normalizedVerticalShift_bound {B : ℝ} (hB : 1 ≤ B) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ {t : ℝ}, 1 ≤ t → ∀ (u : M.Point ℝ) (ρ : M.Vertical (R := ℝ)),
      ‖(M.dilate t⁻¹ u).coord‖ ≤ B → (∀ i, ρ.val.coord i ∈ Set.Ico (0 : ℝ) 1) →
      ‖(M.dilate t⁻¹ (u*ρ.val⁻¹)).coord-(M.dilate t⁻¹ u).coord‖ ≤ (K : ℝ)*t⁻¹^2 := by
  letI := M.finiteIndex
  obtain ⟨K,hK⟩ := M.windowProduct_delta B hB
  refine ⟨K,?_⟩
  intro t ht u ρ hu hρ
  have hR := M.scaledVerticalCube_bound ht ρ hρ
  have hT : t⁻¹^2 ≤ 1 := by
    exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [show M.dilate t⁻¹ (u*ρ.val⁻¹) = M.dilate t⁻¹ u*M.dilate t⁻¹ ρ.val⁻¹ from (M.dilationHom t⁻¹).map_mul _ _]
  exact (hK false (M.dilate t⁻¹ ρ.val⁻¹) (M.dilate t⁻¹ u) hu (hR.trans hT)).trans
    (mul_le_mul_of_nonneg_left hR K.property)

theorem rowSwitchFactor_scaled (t : ℝ) (p : ℝ × ℝ) :
    M.dilate t (M.rowSwitchFactor p).val = (M.rowSwitchFactor (t*p.1,t*p.2)).val := by
  rw [M.rowSwitchFactor_val,M.rowSwitchFactor_val]
  change M.dilationHom t ((M.xAxis p.1*M.yAxis p.2)⁻¹*(M.yAxis p.2*M.xAxis p.1)) = _
  simp only [map_mul,map_inv]
  change ((M.dilate t (M.xAxis p.1))*(M.dilate t (M.yAxis p.2)))⁻¹*
    ((M.dilate t (M.yAxis p.2))*(M.dilate t (M.xAxis p.1))) = _
  rw [M.dilate_coordinateAxis _ _ _ M.xWeight,M.dilate_coordinateAxis _ _ _ M.yWeight]

theorem verticalShift_with_rightShift (t : ℝ) (p : ℝ × ℝ) (u ρ : M.Vertical (R := ℝ)) :
    M.dilate t ((M.verticalShift p u).val*ρ.val⁻¹) =
      (M.rowSwitchFactor (t*p.1,t*p.2)).val*M.dilate t (u.val*ρ.val⁻¹) := by
  change M.dilate t (((M.rowSwitchFactor p).val*u.val)*ρ.val⁻¹) = _
  rw [mul_assoc]
  change M.dilationHom t ((M.rowSwitchFactor p).val*(u.val*ρ.val⁻¹)) = _
  rw [map_mul]
  exact congrArg (fun x => x*M.dilate t (u.val*ρ.val⁻¹)) (M.rowSwitchFactor_scaled t p)

theorem shiftedRows {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) (u ρ : M.Vertical (R := ℝ)) (gstar : M.Point ℝ) :
    let X := p.1/t
    let Y := p.2/t
    let g₀ := ρ.val*gstar
    let g := M.rowYX (p,u)*gstar
    let U := M.dilate t⁻¹ (u.val*ρ.val⁻¹)
    let V := M.dilate t⁻¹ ((M.verticalShift p u).val*ρ.val⁻¹)
    g = M.dilate t (M.yAxis Y*M.xAxis X*U)*g₀ ∧
    g = M.dilate t (M.xAxis X*M.yAxis Y*V)*g₀ ∧ V = (M.rowSwitchFactor (X,Y)).val*U := by
  intro X Y g₀ g U V
  have hX : t*X = p.1 := by dsimp [X]; field_simp
  have hY : t*Y = p.2 := by dsimp [Y]; field_simp
  have hRow : M.rowYX (p,u) = M.rowXY (p,M.verticalShift p u) := by
    apply M.rowXY.symm.injective
    rw [M.rowXY.symm_apply_apply]
    apply Prod.ext
    · have hh : M.horizontalHom (M.yAxis p.2*M.xAxis p.1*u.val) = Multiplicative.ofAdd p := by
        rw [map_mul,map_mul,M.horizontalHom_yAxis,M.horizontalHom_xAxis,u.property,mul_one,← ofAdd_add]
        cases p
        simp
      exact congrArg Multiplicative.toAdd hh
    · exact M.row_switch_eq_verticalShift p u
  have hMul (a b : M.Point ℝ) : M.dilate t (a*b) = M.dilate t a*M.dilate t b := (M.dilationHom t).map_mul a b
  have hLift (a b v : M.Point ℝ) :
      M.dilate t (a*b*M.dilate t⁻¹ (v*ρ.val⁻¹))*(ρ.val*gstar) =
        M.dilate t a*M.dilate t b*v*gstar := by
    rw [hMul,hMul,M.dilate_comp,mul_inv_cancel₀ ht.ne',M.dilate_one]
    simp [mul_assoc]
  refine ⟨?_,?_,?_⟩
  · change M.yAxis p.2*M.xAxis p.1*u.val*gstar = _
    change _ = M.dilate t (M.yAxis Y*M.xAxis X*M.dilate t⁻¹ (u.val*ρ.val⁻¹))*(ρ.val*gstar)
    rw [hLift,M.dilate_coordinateAxis _ _ _ M.xWeight,M.dilate_coordinateAxis _ _ _ M.yWeight,hX,hY]
  · change M.rowYX (p,u)*gstar = _
    rw [hRow]
    change M.xAxis p.1*M.yAxis p.2*(M.verticalShift p u).val*gstar =
      M.dilate t (M.xAxis X*M.yAxis Y*M.dilate t⁻¹ ((M.verticalShift p u).val*ρ.val⁻¹))*(ρ.val*gstar)
    rw [hLift,M.dilate_coordinateAxis _ _ _ M.xWeight,M.dilate_coordinateAxis _ _ _ M.yWeight,hX,hY]
  · have h := M.verticalShift_with_rightShift t⁻¹ p u ρ
    simpa only [X,Y,div_eq_inv_mul] using h

def verticalDilation (t : ℝ) (u : M.Vertical (R := ℝ)) : M.Vertical (R := ℝ) := ⟨M.dilate t u.val,by
  have h : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) := congrArg Multiplicative.toAdd u.property
  change Multiplicative.ofAdd (t^M.weight M.xIndex*u.val.coord M.xIndex,
    t^M.weight M.yIndex*u.val.coord M.yIndex) = 1
  rw [show u.val.coord M.xIndex = 0 from congrArg Prod.fst h,show u.val.coord M.yIndex = 0 from congrArg Prod.snd h]
  simp only [mul_zero]
  rfl⟩

theorem shiftedIntegralOrigin (t : ℝ) (a b : ℤ) (ξ : M.Vertical (R := ℝ)) :
    ∃ ρ : M.Vertical (R := ℝ), ∃ m : M.Vertical (R := ℤ),
      (∀ i, ρ.val.coord i ∈ Set.Ico (0 : ℝ) 1) ∧
      M.dilate t ξ.val = ρ.val*M.latticeReal m.val ∧
      M.dilate t ξ.val*M.yAxis (b : ℝ)*M.xAxis (a : ℝ) =
        ρ.val*M.latticeReal (m.val*M.yAxis b*M.xAxis a) := by
  obtain ⟨m,⟨ρ,hρ,he⟩,_⟩ := M.cubeVerticalDivision (M.verticalDilation t ξ)
  refine ⟨ρ,m,hρ,he.symm,?_⟩
  change M.dilate t ξ.val*M.yAxis (b : ℝ)*M.xAxis (a : ℝ) =
    ρ.val*M.coefficientHom (Int.castRingHom ℝ) (m.val*M.yAxis b*M.xAxis a)
  rw [show M.dilate t ξ.val = ρ.val*M.latticeReal m.val from he.symm,map_mul,map_mul]
  change ρ.val*M.latticeReal m.val*M.yAxis (b : ℝ)*M.xAxis (a : ℝ) =
    ρ.val*(M.latticeReal m.val*M.coeffMap (Int.castRingHom ℝ) (M.yAxis b)*M.coeffMap (Int.castRingHom ℝ) (M.xAxis a))
  rw [M.coeffMap_coordinateAxis,M.coeffMap_coordinateAxis]
  change _ = ρ.val*(M.latticeReal m.val*M.yAxis (b : ℝ)*M.xAxis (a : ℝ))
  simp only [mul_assoc]

theorem rowYX_latticeReal (p : ℤ × ℤ) (u : M.Vertical (R := ℤ)) :
    M.latticeReal (M.rowYX (p,u)) =
      M.rowYX (((p.1 : ℝ),(p.2 : ℝ)),M.verticalCoefficientHom (Int.castRingHom ℝ) u) := by
  change M.coefficientHom (Int.castRingHom ℝ) (M.yAxis p.2*M.xAxis p.1*u.val) =
    M.yAxis (p.2 : ℝ)*M.xAxis (p.1 : ℝ)*M.coeffMap (Int.castRingHom ℝ) u.val
  rw [map_mul,map_mul]
  change M.coeffMap (Int.castRingHom ℝ) (M.yAxis p.2)*M.coeffMap (Int.castRingHom ℝ) (M.xAxis p.1)*_ = _
  rw [M.coeffMap_coordinateAxis,M.coeffMap_coordinateAxis]
  rfl

theorem verticalShift_latticeReal (p : ℤ × ℤ) (u : M.Vertical (R := ℤ)) :
    M.verticalCoefficientHom (Int.castRingHom ℝ) (M.verticalShift p u) =
      M.verticalShift (((p.1 : ℝ),(p.2 : ℝ))) (M.verticalCoefficientHom (Int.castRingHom ℝ) u) := by
  apply Subtype.ext
  change M.coefficientHom (Int.castRingHom ℝ) ((M.rowSwitchFactor p).val*u.val) =
    (M.rowSwitchFactor ((p.1 : ℝ),(p.2 : ℝ))).val*M.coefficientHom (Int.castRingHom ℝ) u.val
  rw [map_mul,M.rowSwitchFactor_val,M.rowSwitchFactor_val,map_mul,map_inv,map_mul,map_mul]
  change (M.coeffMap (Int.castRingHom ℝ) (M.xAxis p.1)*M.coeffMap (Int.castRingHom ℝ) (M.yAxis p.2))⁻¹*
    (M.coeffMap (Int.castRingHom ℝ) (M.yAxis p.2)*M.coeffMap (Int.castRingHom ℝ) (M.xAxis p.1))*_ = _
  rw [M.coeffMap_coordinateAxis,M.coeffMap_coordinateAxis]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem mem_integer_halfOpen {u : ℝ} {z : ℤ} {n : ℕ} :
    u ≤ (z : ℝ) ∧ (z : ℝ) < u+n ↔ ⌈u⌉ ≤ z ∧ z < ⌈u⌉+(n : ℤ) := by
  rw [Int.ceil_le,← Int.ceil_add_intCast,Int.lt_ceil]
  norm_cast

def integerHalfOpenEquiv (u : ℝ) (n : ℕ) :
    {z : ℤ // u ≤ (z : ℝ) ∧ (z : ℝ) < u+n} ≃ Fin n where
  toFun z := by
    have h := mem_integer_halfOpen.mp z.property
    refine ⟨(z.val-⌈u⌉).toNat,?_⟩
    exact (Int.toNat_lt (by omega)).mpr (by omega)
  invFun j := ⟨⌈u⌉+(j.val : ℤ),mem_integer_halfOpen.mpr ⟨by omega,by omega⟩⟩
  left_inv z := by
    have h := mem_integer_halfOpen.mp z.property
    apply Subtype.ext
    change ⌈u⌉+((z.val-⌈u⌉).toNat : ℤ) = z.val
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr h.1)]
    ring
  right_inv j := by
    apply Fin.ext
    change (⌈u⌉+(j.val : ℤ)-⌈u⌉).toNat = j.val
    rw [add_sub_cancel_left,Int.toNat_natCast]

/-- Each vertical coordinate has an integer-width interval once the lower
weight coordinates have been chosen. -/
def triangularIntegerCell {ι : Type*} (w : ι → ℕ) (width : ι → ℕ)
    (offset : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) :=
  {z : ι → ℤ // ∀ i, let a := offset i (fun j _ => z j)
    a ≤ (z i : ℝ) ∧ (z i : ℝ) < a+width i}

def fillTriangularIntegerCell {ι : Type*} (w : ι → ℕ) (width : ι → ℕ)
    (offset : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) (d : ∀ i, Fin (width i)) : ι → ℤ :=
  (measure w).wf.fix fun i lower => ⌈offset i lower⌉+(d i).val

theorem fillTriangularIntegerCell_eq {ι : Type*} (w : ι → ℕ) (width : ι → ℕ)
    (offset : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) (d : ∀ i, Fin (width i)) (i : ι) :
    fillTriangularIntegerCell w width offset d i =
      ⌈offset i (fun j _ => fillTriangularIntegerCell w width offset d j)⌉+(d i).val := by
  conv_lhs => unfold fillTriangularIntegerCell; rw [WellFounded.fix_eq]
  rfl

set_option maxHeartbeats 900000 in
def triangularIntegerCellEquiv {ι : Type*} (w : ι → ℕ) (width : ι → ℕ)
    (offset : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) : triangularIntegerCell w width offset ≃ (∀ i, Fin (width i)) where
  toFun z i := integerHalfOpenEquiv (offset i fun j _ => z.val j) (width i) ⟨z.val i,z.property i⟩
  invFun d := ⟨fillTriangularIntegerCell w width offset d,fun i => by
    apply mem_integer_halfOpen.mpr
    rw [fillTriangularIntegerCell_eq w width offset d i]
    have hd : ((d i).val : ℤ) < (width i : ℤ) := by exact_mod_cast (d i).isLt
    omega⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    let d (i : ι) := integerHalfOpenEquiv (offset i fun j _ => z.val j) (width i) ⟨z.val i,z.property i⟩
    change fillTriangularIntegerCell w width offset d i = z.val i
    induction i using (measure w).wf.induction with
    | h i ih =>
      have hOffset : offset i (fun j _ => fillTriangularIntegerCell w width offset d j) = offset i (fun j _ => z.val j) := by
        congr 1
        funext j hj
        exact ih j hj
      rw [fillTriangularIntegerCell_eq,hOffset]
      exact congrArg Subtype.val ((integerHalfOpenEquiv (offset i fun j _ => z.val j) (width i)).symm_apply_apply
        ⟨z.val i,z.property i⟩)
  right_inv d := by
    funext i
    let z := fillTriangularIntegerCell w width offset d
    apply (integerHalfOpenEquiv (offset i fun j _ => z j) (width i)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    exact fillTriangularIntegerCell_eq w width offset d i

def triangularIntegerCellFintype {ι : Type*} [Fintype ι] (w : ι → ℕ) (width : ι → ℕ)
    (offset : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) : Fintype (triangularIntegerCell w width offset) :=
  Fintype.ofEquiv _ (triangularIntegerCellEquiv w width offset).symm

theorem triangularIntegerCell_card {ι : Type*} [Fintype ι] (w : ι → ℕ) (width : ι → ℕ)
    (offset : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) :
    letI := triangularIntegerCellFintype w width offset
    Fintype.card (triangularIntegerCell w width offset) = ∏ i, width i := by
  letI := triangularIntegerCellFintype w width offset
  rw [Fintype.card_congr (triangularIntegerCellEquiv w width offset),Fintype.card_pi]
  simp only [Fintype.card_fin]

abbrev translatedWindowRows {ι : Type*} (w : ι → ℕ) (J t b : ℕ)
    (offset : Fin (t/J) → (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) :=
  Σ x : Fin (t/J), triangularIntegerCell w (fun i => 2*b*(t^w i/J)) (offset x)

theorem rowCell_card {ι : Type*} [Fintype ι] (w : ι → ℕ) (J t b : ℕ)
    (offset : Fin (t/J) → (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) :
    letI : ∀ x : Fin (t/J), Fintype (triangularIntegerCell w (fun i => 2*b*(t^w i/J)) (offset x)) :=
      fun x => triangularIntegerCellFintype w _ (offset x)
    Fintype.card (translatedWindowRows w J t b offset) = (t/J)*∏ i, 2*b*(t^w i/J) := by
  letI : ∀ x : Fin (t/J), Fintype (triangularIntegerCell w (fun i => 2*b*(t^w i/J)) (offset x)) :=
    fun x => triangularIntegerCellFintype w _ (offset x)
  unfold translatedWindowRows
  rw [Fintype.card_sigma]
  simp only [triangularIntegerCell_card,Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id]

theorem rowCell_card_scaled {ι : Type*} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {J t b : ℕ} (hJ : J ∣ t) (offset : Fin (t/J) → (i : ι) → (∀ j, w j < w i → ℤ) → ℝ) :
    letI : ∀ x : Fin (t/J), Fintype (triangularIntegerCell w (fun i => 2*b*(t^w i/J)) (offset x)) :=
      fun x => triangularIntegerCellFintype w _ (offset x)
    Fintype.card (translatedWindowRows w J t b offset)*J^(Fintype.card ι+1) =
      (2*b)^Fintype.card ι*t^(1+∑ i, w i) := by
  letI : ∀ x : Fin (t/J), Fintype (triangularIntegerCell w (fun i => 2*b*(t^w i/J)) (offset x)) :=
    fun x => triangularIntegerCellFintype w _ (offset x)
  have hProd : (∏ _i : ι, J) = J^Fintype.card ι := by simp
  rw [rowCell_card w J t b offset,pow_succ,← hProd]
  have hi (i : ι) : 2*b*(t^w i/J)*J = 2*b*t^w i := by
    rw [mul_assoc,Nat.div_mul_cancel (hJ.trans (dvd_pow_self _ (hw i).ne'))]
  have he : (t/J)*(∏ i : ι, 2*b*(t^w i/J))*((∏ _i : ι, J)*J) =
      ((t/J)*J)*(∏ i : ι, (2*b*(t^w i/J))*J) := by
    calc
      _ = ((t/J)*J)*((∏ i : ι, 2*b*(t^w i/J))*(∏ _i : ι, J)) := by ac_rfl
      _ = _ := by congr 1; exact (Finset.prod_mul_distrib : _ = _).symm
  rw [he,Nat.div_mul_cancel hJ]
  simp_rw [hi]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,pow_add,pow_one]
  ac_rfl

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def intervalResidueCount (a L : ℝ) (h r : ℤ) : ℕ :=
  (⌈(a+L-r)/(h : ℝ)⌉-⌈(a-r)/(h : ℝ)⌉ : ℤ).toNat

theorem intervalResidueCount_error (a L : ℝ) (h r : ℤ) (hL : 0 ≤ L) (hh : 0 < h) :
    |(intervalResidueCount a L h r : ℝ)-L/(h : ℝ)| ≤ 1 := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  let u := (a-r)/(h : ℝ)
  let v := (a+L-r)/(h : ℝ)
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) hh'.le
  have hC : ⌈u⌉ ≤ ⌈v⌉ := Int.ceil_mono huv
  have hu₀ : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
  have hv₀ : v ≤ (⌈v⌉ : ℝ) := Int.le_ceil v
  have hu₁ : (⌈u⌉ : ℝ) < u+1 := Int.ceil_lt_add_one u
  have hv₁ : (⌈v⌉ : ℝ) < v+1 := Int.ceil_lt_add_one v
  have he : v-u = L/(h : ℝ) := by dsimp [u,v]; ring
  change |(((⌈v⌉-⌈u⌉ : ℤ).toNat : ℕ) : ℝ)-L/(h : ℝ)| ≤ 1
  have hCast : ((⌈v⌉-⌈u⌉ : ℤ).toNat : ℝ) = (⌈v⌉ : ℝ)-(⌈u⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hC)
  rw [hCast,← he,abs_le]
  constructor <;> linarith

def labelledResidueInterval (a L : ℝ) (h r : ℤ) :=
  {z : ℤ // a ≤ (z : ℝ) ∧ (z : ℝ) < a+L ∧ ∃ k : ℤ, z = r+h*k}

theorem residueRepresentative_interval {a L : ℝ} {h r k : ℤ} (hh : 0 < h) :
    a ≤ ((r+h*k : ℤ) : ℝ) ∧ ((r+h*k : ℤ) : ℝ) < a+L ↔
      (a-r)/(h : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) < (a+L-r)/(h : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  push_cast
  rw [div_le_iff₀ hh',lt_div_iff₀ hh']
  constructor <;> intro hv <;> constructor <;> nlinarith only [hv.1,hv.2]

def residueIntervalEquiv (a L : ℝ) (h r : ℤ) (hL : 0 ≤ L) (hh : 0 < h) :
    labelledResidueInterval a L h r ≃ Fin (intervalResidueCount a L h r) := by
  let u := (a-r)/(h : ℝ)
  let v := (a+L-r)/(h : ℝ)
  let len := intervalResidueCount a L h r
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) (by exact_mod_cast hh.le)
  have hC : ⌈u⌉ ≤ ⌈v⌉ := Int.ceil_mono huv
  have hL' : (len : ℤ) = ⌈v⌉-⌈u⌉ := Int.toNat_of_nonneg (sub_nonneg.mpr hC)
  have hInt (k : ℤ) : u ≤ (k : ℝ) ∧ (k : ℝ) < v ↔ u ≤ (k : ℝ) ∧ (k : ℝ) < u+len := by
    rw [← Int.lt_ceil,← Int.lt_ceil,Int.ceil_add_natCast,hL']
    have he : ⌈u⌉+(⌈v⌉-⌈u⌉) = ⌈v⌉ := by omega
    rw [he]
  let E : labelledResidueInterval a L h r ≃ {k : ℤ // u ≤ (k : ℝ) ∧ (k : ℝ) < u+len} := {
    toFun z := by
      let k := Classical.choose z.property.2.2
      have hk : z.val = r+h*k := Classical.choose_spec z.property.2.2
      exact ⟨k,(hInt k).mp ((residueRepresentative_interval hh).mp (hk ▸ ⟨z.property.1,z.property.2.1⟩))⟩
    invFun k := by
      have h' := (residueRepresentative_interval hh).mpr ((hInt k.val).mpr k.property)
      exact ⟨r+h*k.val,h'.1,h'.2,⟨k.val,rfl⟩⟩
    left_inv z := Subtype.ext (Classical.choose_spec z.property.2.2).symm
    right_inv k := by
      apply Subtype.ext
      have he : r+h*k.val = r+h*Classical.choose (show ∃ j : ℤ, r+h*k.val = r+h*j from ⟨k.val,rfl⟩) :=
        Classical.choose_spec (show ∃ j : ℤ, r+h*k.val = r+h*j from ⟨k.val,rfl⟩)
      exact (mul_left_cancel₀ hh.ne' (add_left_cancel he)).symm
  }
  exact E.trans (integerHalfOpenEquiv u len)

theorem residue_product_upper {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (n : ℕ) :
    (1+z)^n-1 ≤ ((2 : ℝ)^n-1)*z := by
  have h (n : ℕ) : (1+z)^n ≤ 1+((2 : ℝ)^n-1)*z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hPow : 0 ≤ (2 : ℝ)^n-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      rw [pow_succ,pow_succ]
      refine (mul_le_mul_of_nonneg_right ih (by linarith)).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hz hz₁) hPow]
  linarith [h n]

theorem residue_product_lower {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) (n : ℕ) :
    1-(1-z)^n ≤ (n : ℝ)*z := by
  have h (n : ℕ) : 1-(n : ℝ)*z ≤ (1-z)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      refine (show _ ≤ (1-(n : ℝ)*z)*(1-z) by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg z)]).trans ?_
      exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hz₁)
  linarith [h n]

theorem intervalResidueCount_relative (a L : ℝ) (h r : ℤ) (hL : 0 ≤ L) (hh : 0 < h) {ε : ℝ}
    (hε : 1 ≤ (L/(h : ℝ))*ε) :
    (L/(h : ℝ))*(1-ε) ≤ (intervalResidueCount a L h r : ℝ) ∧
      (intervalResidueCount a L h r : ℝ) ≤ (L/(h : ℝ))*(1+ε) := by
  obtain ⟨hLo,hHi⟩ := abs_le.mp (intervalResidueCount_error a L h r hL hh)
  constructor <;> nlinarith only [hLo,hHi,hε]

inductive ResidueCountTree where
  | leaf
  | node (n : ℕ) (children : Fin n → ResidueCountTree)

def ResidueCountTree.leaves : ResidueCountTree → ℕ
  | .leaf => 1
  | .node _ children => ∑ i, (children i).leaves

def ResidueCountTree.relativeBranches (ε : ℝ) : List ℝ → ResidueCountTree → Prop
  | [], .leaf => True
  | M :: ms, .node n children => 0 ≤ M ∧ M*(1-ε) ≤ n ∧ (n : ℝ) ≤ M*(1+ε) ∧
    ∀ i, (children i).relativeBranches ε ms
  | _, _ => False

theorem ResidueCountTree.leaves_bounds (T : ResidueCountTree) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (a : List ℝ) (hBases : ∀ v ∈ a, 0 ≤ v) (ha : T.relativeBranches ε a) :
    a.prod*(1-ε)^a.length ≤ (T.leaves : ℝ) ∧ (T.leaves : ℝ) ≤ a.prod*(1+ε)^a.length := by
  induction T generalizing a with
  | leaf => cases a with | nil => simp [ResidueCountTree.leaves] | cons => cases ha
  | node n children ih =>
    cases a with
    | nil => cases ha
    | cons M ms =>
      obtain ⟨hM,hLo,hHi,hChild⟩ := ha
      have hBs (v) (hv : v ∈ ms) : 0 ≤ v := hBases v (List.mem_cons_of_mem _ hv)
      have hProd : 0 ≤ ms.prod := List.prod_nonneg hBs
      have hl (i : Fin n) : ms.prod*(1-ε)^ms.length ≤ ((children i).leaves : ℝ) := (ih i ms hBs (hChild i)).1
      have hv (i : Fin n) : ((children i).leaves : ℝ) ≤ ms.prod*(1+ε)^ms.length := (ih i ms hBs (hChild i)).2
      unfold ResidueCountTree.leaves
      rw [Nat.cast_sum,List.prod_cons,List.length_cons,pow_succ,pow_succ]
      have hSumLo := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hl i
      have hSumHi := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hv i
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hSumLo hSumHi
      constructor
      · refine le_trans ?_ hSumLo
        calc
          _ = (M*(1-ε))*(ms.prod*(1-ε)^ms.length) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hLo (by positivity)
      · refine hSumHi.trans ?_
        calc
          _ ≤ (M*(1+ε))*(ms.prod*(1+ε)^ms.length) := mul_le_mul_of_nonneg_right hHi (by positivity)
          _ = _ := by ring

theorem rowCell_residue (T : ResidueCountTree) {ε total h : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (a : List ℝ) (hBases : ∀ v ∈ a, 0 ≤ v) (ha : T.relativeBranches ε a)
    (hTotal : 0 < total) (hh : 0 < h) (hProd : a.prod = total/h^a.length) :
    ∃ error : ℝ, |error| ≤ max (a.length : ℝ) ((2 : ℝ)^a.length-1)*ε ∧
      (T.leaves : ℝ)/total = (h^a.length)⁻¹*(1+error) := by
  let P := a.prod
  let n := a.length
  have hP : 0 < P := by dsimp only [P]; rw [hProd]; positivity
  have hScale : P/total = (h^n)⁻¹ := by dsimp only [P,n]; rw [hProd]; field_simp
  obtain ⟨hL,hU⟩ := T.leaves_bounds hε hε₁ a hBases ha
  let e := (T.leaves : ℝ)/P-1
  refine ⟨e,?_⟩
  constructor
  · rw [abs_le]
    have hL' : (1-ε)^n ≤ (T.leaves : ℝ)/P := (le_div_iff₀ hP).mpr (by simpa only [mul_comm] using hL)
    have hU' : (T.leaves : ℝ)/P ≤ (1+ε)^n := (div_le_iff₀ hP).mpr (by simpa only [mul_comm] using hU)
    have hll := residue_product_lower hε hε₁ n
    have huu := residue_product_upper hε hε₁ n
    have hml := mul_le_mul_of_nonneg_right (le_max_left (n : ℝ) ((2 : ℝ)^n-1)) hε
    have hmu := mul_le_mul_of_nonneg_right (le_max_right (n : ℝ) ((2 : ℝ)^n-1)) hε
    dsimp only [e]
    constructor <;> linarith only [hL',hU',hll,huu,hml,hmu]
  · rw [← hScale]
    dsimp only [e]
    field_simp <;> ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U]

def restrictedRowWeight (L : X → U → Bool) (R : Y → U → Bool) (κ : X → Y → Equiv.Perm U)
    (W : X → Y → U → ℝ) (x : X) (y : Y) (u : U) : ℝ :=
  if L x u && R y (κ x y u) then W x y u else 0

def rowSample (t : ℝ) (κ : X → Y → Equiv.Perm U) (W : X → Y → U → ℝ)
    (f : Y → U → ℂ) (x : X) (u : U) : ℂ :=
  ((t⁻¹ : ℝ) : ℂ)*∑ y, (W x y u : ℂ)*f y (κ x y u)

def rowSampleTranspose (t : ℝ) (κ : X → Y → Equiv.Perm U) (W : X → Y → U → ℝ)
    (g : X → U → ℂ) (y : Y) (v : U) : ℂ :=
  ((t⁻¹ : ℝ) : ℂ)*∑ x, (W x y ((κ x y).symm v) : ℂ)*g x ((κ x y).symm v)

theorem rowSample_adjoint (t c : ℝ) (κ : X → Y → Equiv.Perm U) (W : X → Y → U → ℝ)
    (f : Y → U → ℂ) (g : X → U → ℂ) :
    (c : ℂ)*(∑ x, ∑ u, star (g x u)*rowSample t κ W f x u) =
      (c : ℂ)*(∑ y, ∑ v, star (rowSampleTranspose t κ W g y v)*f y v) := by
  apply congrArg ((c : ℂ) * ·)
  let a : ℂ := (t⁻¹ : ℝ)
  let F (x : X) (y : Y) (u : U) := a*star (g x u)*(W x y u : ℂ)*f y (κ x y u)
  let G (x : X) (y : Y) (v : U) := a*star (g x ((κ x y).symm v))*
    (W x y ((κ x y).symm v) : ℂ)*f y v
  have hF (x u) : star (g x u)*rowSample t κ W f x u = ∑ y, F x y u := by
    rw [rowSample,← mul_assoc,mul_sum]
    exact sum_congr rfl fun y _ => by dsimp [F,a]; ring
  have hG (y v) : star (rowSampleTranspose t κ W g y v)*f y v = ∑ x, G x y v := by
    simp only [rowSampleTranspose,star_mul,star_sum,Complex.star_def,Complex.conj_ofReal,mul_sum,sum_mul]
    exact sum_congr rfl fun x _ => by dsimp [G,a]; ring
  have hFG (x y) : (∑ u, F x y u) = ∑ v, G x y v := by
    trans ∑ u, G x y (κ x y u)
    · exact sum_congr rfl fun u _ => by simp [F,G]
    · exact Equiv.sum_comp (κ x y) (G x y)
  calc
    _ = ∑ x, ∑ y, ∑ u, F x y u := by
      simp only [hF]
      exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ x, ∑ y, ∑ v, G x y v := sum_congr rfl fun x _ => sum_congr rfl fun y _ => hFG x y
    _ = ∑ y, ∑ v, ∑ x, G x y v := by rw [sum_comm]; exact sum_congr rfl fun y _ => sum_comm
    _ = _ := by simp only [hG]

theorem rowSample_energy (t : ℝ) (ht : 0 < t) (κ : X → Y → Equiv.Perm U) (W : X → Y → U → ℝ)
    (hW : ∀ x y u, |W x y u| ≤ 1) (hX : (Fintype.card X : ℝ) ≤ t) (hY : (Fintype.card Y : ℝ) ≤ t)
    (f : Y → U → ℂ) : (∑ x, ∑ u, ‖rowSample t κ W f x u‖^2) ≤ ∑ y, ∑ v, ‖f y v‖^2 := by
  let a := t⁻¹
  let F (x : X) (u : U) (y : Y) := ‖f y (κ x y u)‖
  have h₀ (x u) : ‖rowSample t κ W f x u‖ ≤ a*(∑ y, F x u y) := by
    rw [rowSample,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)) (inv_nonneg.mpr ht.le)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW x y u)
  have h₁ (x u) : ‖rowSample t κ W f x u‖^2 ≤ a^2*(Fintype.card Y : ℝ)*(∑ y, (F x u y)^2) := by
    have hS := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset Y)) (fun _ => (1 : ℝ)) (F x u)
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hS
    refine (pow_le_pow_left₀ (norm_nonneg _) (h₀ x u) 2).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  have hsum (x : X) (y : Y) : (∑ u, (F x u y)^2) = ∑ v, ‖f y v‖^2 :=
    Equiv.sum_comp (κ x y) (fun v => ‖f y v‖^2)
  have hCoef : a^2*(Fintype.card Y : ℝ)*(Fintype.card X : ℝ) ≤ 1 := by
    calc
      _ ≤ a^2*t*t := by gcongr <;> positivity
      _ = _ := by dsimp [a]; field_simp
  calc
    _ ≤ ∑ x, ∑ u, a^2*(Fintype.card Y : ℝ)*(∑ y, (F x u y)^2) :=
      sum_le_sum fun x _ => sum_le_sum fun u _ => h₁ x u
    _ = a^2*(Fintype.card Y : ℝ)*(Fintype.card X : ℝ)*(∑ y, ∑ v, ‖f y v‖^2) := by
      have hswap (x : X) : (∑ u, ∑ y, (F x u y)^2) = ∑ y, ∑ u, (F x u y)^2 := sum_comm
      simp_rw [← mul_sum,hswap,hsum]
      rw [sum_const,nsmul_eq_mul,card_univ]
      ring
    _ ≤ _ := mul_le_of_le_one_left (sum_nonneg fun y _ => sum_nonneg fun v _ => sq_nonneg _) hCoef

theorem restrictedRowSample_energy (t : ℝ) (ht : 0 < t) (κ : X → Y → Equiv.Perm U)
    (L : X → U → Bool) (R : Y → U → Bool) (hX : (Fintype.card X : ℝ) ≤ t) (hY : (Fintype.card Y : ℝ) ≤ t)
    (f : Y → U → ℂ) :
    (∑ x, ∑ u, ‖rowSample t κ (restrictedRowWeight L R κ (fun _ _ _ => 1)) f x u‖^2) ≤
      ∑ y, ∑ v, ‖f y v‖^2 := by
  refine rowSample_energy t ht κ _ (fun x y u => ?_) hX hY f
  unfold restrictedRowWeight
  split <;> norm_num

theorem restrictedRowSampleTranspose_formula (t : ℝ) (κ : X → Y → Equiv.Perm U)
    (L : X → U → Bool) (R : Y → U → Bool) (W : X → Y → U → ℝ) (g : X → U → ℂ)
    (y : Y) (v : U) :
    rowSampleTranspose t κ (restrictedRowWeight L R κ W) g y v =
      if R y v then ((t⁻¹ : ℝ) : ℂ)*∑ x,
        if L x ((κ x y).symm v) then (W x y ((κ x y).symm v) : ℂ)*g x ((κ x y).symm v) else 0
      else 0 := by
  simp only [rowSampleTranspose,restrictedRowWeight,Equiv.apply_symm_apply]
  by_cases hR : R y v = true
  · simp only [hR,if_true,Bool.and_true]
    congr 1
    exact sum_congr rfl fun x _ => by split <;> simp_all
  · rw [Bool.eq_false_iff.mpr hR]
    simp

theorem rowCell_probability {s : ℕ} {J cell total : ℝ} (hJ : 0 < J) (hTotal : 0 < total)
    (hCount : cell*J^s = total) : cell/total = (J^s)⁻¹ := by
  rw [inv_eq_one_div,div_eq_div_iff (ne_of_gt hTotal) (pow_ne_zero _ hJ.ne'),hCount,one_mul]

end NilpotentActions
end
