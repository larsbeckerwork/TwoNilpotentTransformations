module

public import Nilpotent.Groups.Coordinates

/-!
# Gauge
-/

@[expose] public section

noncomputable section
open Multiplicative
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
  {R : Type*} [CommRing R]

def xRecenterFactor (g : M.Point R) (x : R) : M.Vertical (R := R) :=
  ⟨(M.xAxis (x-(M.horizontalHom g).toAdd.1))⁻¹ * M.yAxis (M.horizontalHom g).toAdd.2 * M.xAxis x * g⁻¹,
    by
      change M.horizontalHom _ = 1
      have he : ∀ z : Multiplicative (R × R), z = Multiplicative.ofAdd z.toAdd := fun _ => rfl
      simp only [map_mul, map_inv, horizontalHom_xAxis, horizontalHom_yAxis, ← ofAdd_neg, ← ofAdd_add]
      rw [he (M.horizontalHom g)]
      simp [← ofAdd_neg, ← ofAdd_add]⟩

def yRecenterFactor (g : M.Point R) (y : R) : M.Vertical (R := R) :=
  ⟨(M.yAxis (y-(M.horizontalHom g).toAdd.2))⁻¹ * M.xAxis (M.horizontalHom g).toAdd.1 * M.yAxis y * g⁻¹,
    by
      change M.horizontalHom _ = 1
      have he : ∀ z : Multiplicative (R × R), z = Multiplicative.ofAdd z.toAdd := fun _ => rfl
      simp only [map_mul, map_inv, horizontalHom_xAxis, horizontalHom_yAxis, ← ofAdd_neg, ← ofAdd_add]
      rw [he (M.horizontalHom g)]
      simp [← ofAdd_neg, ← ofAdd_add]⟩

def recenterRows (h : R) (g : M.Point R) (F : R → M.Vertical (R := R)) :
    (R × M.Vertical (R := R)) ≃ (R × M.Vertical (R := R)) where
  toFun p := (p.1-h, F p.1 * ⟨g*p.2.val*g⁻¹, by
    change M.horizontalHom _ = 1
    rw [map_mul, map_mul, p.2.property, map_inv, mul_one, mul_inv_cancel]⟩)
  invFun p := (p.1+h, ⟨g⁻¹*((F (p.1+h))⁻¹*p.2).val*g, by
    change M.horizontalHom _ = 1
    rw [map_mul, map_mul, ((F (p.1+h))⁻¹*p.2).property, map_inv, mul_one, inv_mul_cancel]⟩)
  left_inv := by
    rintro ⟨x,u⟩
    apply Prod.ext
    · exact sub_add_cancel _ _
    · apply Subtype.ext
      change g⁻¹*((F (x-h+h))⁻¹*(F x*⟨g*u.val*g⁻¹, _⟩)).val*g = u.val
      rw [sub_add_cancel, inv_mul_cancel_left]
      group
  right_inv := by
    rintro ⟨x,u⟩
    apply Prod.ext
    · exact add_sub_cancel_right _ _
    · apply Subtype.ext
      change (F (x+h)).val*(g*(g⁻¹*((F (x+h))⁻¹*u).val*g)*g⁻¹) = u.val
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group

def recenterRowsX (g : M.Point R) : (R × M.Vertical (R := R)) ≃ (R × M.Vertical (R := R)) :=
  M.recenterRows (M.horizontalHom g).toAdd.1 g (M.xRecenterFactor g)

def recenterRowsY (g : M.Point R) : (R × M.Vertical (R := R)) ≃ (R × M.Vertical (R := R)) :=
  M.recenterRows (M.horizontalHom g).toAdd.2 g (M.yRecenterFactor g)

theorem recenterRowsX_apply (g : M.Point R) (x : R) (u : M.Vertical (R := R)) :
    ((M.recenterRowsX g (x,u)).2 : M.Point R) =
      (M.xAxis (x-(M.horizontalHom g).toAdd.1))⁻¹ * M.yAxis (M.horizontalHom g).toAdd.2 * M.xAxis x * u.val * g⁻¹ := by
  change ((M.xAxis (x-(M.horizontalHom g).toAdd.1))⁻¹ * M.yAxis (M.horizontalHom g).toAdd.2 *
    M.xAxis x * g⁻¹) * (g*u.val*g⁻¹) = _
  group

theorem recenterRowsY_apply (g : M.Point R) (y : R) (v : M.Vertical (R := R)) :
    ((M.recenterRowsY g (y,v)).2 : M.Point R) =
      (M.yAxis (y-(M.horizontalHom g).toAdd.2))⁻¹ * M.xAxis (M.horizontalHom g).toAdd.1 * M.yAxis y * v.val * g⁻¹ := by
  change ((M.yAxis (y-(M.horizontalHom g).toAdd.2))⁻¹ * M.xAxis (M.horizontalHom g).toAdd.1 *
    M.yAxis y * g⁻¹) * (g*v.val*g⁻¹) = _
  group

theorem rowYX_recenter (g : M.Point R) (x y : R) (u : M.Vertical (R := R)) :
    M.rowYX ((x-(M.horizontalHom g).toAdd.1, y-(M.horizontalHom g).toAdd.2), (M.recenterRowsX g (x,u)).2) =
      M.rowYX ((x,y),u)*g⁻¹ := by
  change M.yAxis (y-(M.horizontalHom g).toAdd.2)*M.xAxis (x-(M.horizontalHom g).toAdd.1) *
    (M.recenterRowsX g (x,u)).2.val = M.yAxis y*M.xAxis x*u.val*g⁻¹
  rw [M.recenterRowsX_apply]
  have hy := M.yAxis_add (y-(M.horizontalHom g).toAdd.2) (M.horizontalHom g).toAdd.2
  rw [sub_add_cancel] at hy
  rw [hy]
  group

theorem rowXY_recenter (g : M.Point R) (x y : R) (v : M.Vertical (R := R)) :
    M.rowXY ((x-(M.horizontalHom g).toAdd.1, y-(M.horizontalHom g).toAdd.2), (M.recenterRowsY g (y,v)).2) =
      M.rowXY ((x,y),v)*g⁻¹ := by
  change M.xAxis (x-(M.horizontalHom g).toAdd.1)*M.yAxis (y-(M.horizontalHom g).toAdd.2) *
    (M.recenterRowsY g (y,v)).2.val = M.xAxis x*M.yAxis y*v.val*g⁻¹
  rw [M.recenterRowsY_apply]
  have hx := M.xAxis_add (x-(M.horizontalHom g).toAdd.1) (M.horizontalHom g).toAdd.1
  rw [sub_add_cancel] at hx
  rw [hx]
  group

theorem coefficientHom_xAxis {S : Type*} [CommRing S] (φ : R →+* S) (x : R) :
    M.coefficientHom φ (M.xAxis x) = M.xAxis (φ x) := by
  classical
  ext j
  by_cases h : j = M.xIndex <;> simp [coefficientHom, coeffMap, coordinateAxis, h]

theorem coefficientHom_yAxis {S : Type*} [CommRing S] (φ : R →+* S) (y : R) :
    M.coefficientHom φ (M.yAxis y) = M.yAxis (φ y) := by
  classical
  ext j
  by_cases h : j = M.yIndex <;> simp [coefficientHom, coeffMap, coordinateAxis, h]

theorem map_xHorizontal {S : Type*} [CommRing S] (φ : R →+* S) (g : M.Point R) :
    φ (M.horizontalHom g).toAdd.1 = (M.horizontalHom (M.coefficientHom φ g)).toAdd.1 := rfl

theorem map_yHorizontal {S : Type*} [CommRing S] (φ : R →+* S) (g : M.Point R) :
    φ (M.horizontalHom g).toAdd.2 = (M.horizontalHom (M.coefficientHom φ g)).toAdd.2 := rfl

theorem recenterRowsX_natural {S : Type*} [CommRing S] (φ : R →+* S)
    (g : M.Point R) (x : R) (u : M.Vertical (R := R)) :
    (φ (M.recenterRowsX g (x,u)).1, M.verticalCoefficientHom φ (M.recenterRowsX g (x,u)).2) =
      M.recenterRowsX (M.coefficientHom φ g) (φ x, M.verticalCoefficientHom φ u) := by
  apply Prod.ext
  · change φ (x-(M.horizontalHom g).toAdd.1) = φ x - (M.horizontalHom (M.coefficientHom φ g)).toAdd.1
    rw [map_sub, M.map_xHorizontal]
  · apply Subtype.ext
    change M.coefficientHom φ ((M.recenterRowsX g (x,u)).2.val) = _
    rw [M.recenterRowsX_apply, M.recenterRowsX_apply]
    simp only [map_mul, map_inv, M.coefficientHom_xAxis, M.coefficientHom_yAxis, map_sub,
      M.map_xHorizontal, M.map_yHorizontal]
    rfl

theorem recenterRowsY_natural {S : Type*} [CommRing S] (φ : R →+* S)
    (g : M.Point R) (y : R) (v : M.Vertical (R := R)) :
    (φ (M.recenterRowsY g (y,v)).1, M.verticalCoefficientHom φ (M.recenterRowsY g (y,v)).2) =
      M.recenterRowsY (M.coefficientHom φ g) (φ y, M.verticalCoefficientHom φ v) := by
  apply Prod.ext
  · change φ (y-(M.horizontalHom g).toAdd.2) = φ y - (M.horizontalHom (M.coefficientHom φ g)).toAdd.2
    rw [map_sub, M.map_yHorizontal]
  · apply Subtype.ext
    change M.coefficientHom φ ((M.recenterRowsY g (y,v)).2.val) = _
    rw [M.recenterRowsY_apply, M.recenterRowsY_apply]
    simp only [map_mul, map_inv, M.coefficientHom_xAxis, M.coefficientHom_yAxis, map_sub,
      M.map_xHorizontal, M.map_yHorizontal]
    rfl

theorem recenterRows_agree_across_orders (g : M.Point R) (x y : R) (u v : M.Vertical (R := R))
    (h : M.rowYX ((x,y),u) = M.rowXY ((x,y),v)) :
    (M.recenterRowsY g (y,v)).2 =
      M.verticalShift (x-(M.horizontalHom g).toAdd.1, y-(M.horizontalHom g).toAdd.2)
        (M.recenterRowsX g (x,u)).2 := by
  have he := congrArg (fun w => (M.rowXY.symm w).2)
    ((M.rowYX_recenter g x y u).trans
      ((congrArg (· * g⁻¹) h).trans (M.rowXY_recenter g x y v).symm))
  rw [M.row_switch_eq_verticalShift, Equiv.symm_apply_apply] at he
  exact he.symm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

def gaugeIndices : Finset M.Index := @Finset.univ _ M.finiteIndex

theorem mem_gaugeIndices (i : M.Index) : i ∈ M.gaugeIndices := @Finset.mem_univ _ M.finiteIndex i

theorem gaugeIndices_nonempty : M.gaugeIndices.Nonempty := ⟨M.xIndex, M.mem_gaugeIndices _⟩

def gauge (g : M.Point ℝ) : ℝ := M.gaugeIndices.sup' M.gaugeIndices_nonempty
  (fun i => |g.coord i| ^ ((M.weight i : ℝ)⁻¹))

theorem gauge_nonneg (g : M.Point ℝ) : 0 ≤ M.gauge g := by
  exact (Real.rpow_nonneg (abs_nonneg (g.coord M.xIndex)) _).trans
    (le_sup' (fun i => |g.coord i| ^ ((M.weight i : ℝ)⁻¹)) (M.mem_gaugeIndices M.xIndex))

theorem gauge_le_iff (g : M.Point ℝ) {r : ℝ} (hr : 0 ≤ r) :
    M.gauge g ≤ r ↔ ∀ i, |g.coord i| ≤ r ^ M.weight i := by
  unfold gauge
  simp only [sup'_le_iff, M.mem_gaugeIndices, true_implies]
  apply forall_congr'
  intro i
  have h : 0 < (M.weight i : ℝ) := by exact_mod_cast M.positive i
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (abs_nonneg _) _) hr h,
    ← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ h.ne', Real.rpow_one, Real.rpow_natCast]

theorem gauge_lt_iff (g : M.Point ℝ) {r : ℝ} (hr : 0 ≤ r) :
    M.gauge g < r ↔ ∀ i, |g.coord i| < r ^ M.weight i := by
  unfold gauge
  simp only [sup'_lt_iff, M.mem_gaugeIndices, true_implies]
  apply forall_congr'
  intro i
  have h : 0 < (M.weight i : ℝ) := by exact_mod_cast M.positive i
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (abs_nonneg _) _) hr h,
    ← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ h.ne', Real.rpow_one, Real.rpow_natCast]

theorem gauge_coordinateAxis (i : M.Index) (hi : M.weight i = 1) (a : ℝ) :
    M.gauge (M.coordinateAxis i a) = |a| := by
  classical
  apply le_antisymm ((M.gauge_le_iff _ (abs_nonneg a)).mpr ?_) ?_
  · intro j
    by_cases h : j = i
    · subst j
      simp [coordinateAxis, hi]
    · simpa [coordinateAxis,h] using pow_nonneg (abs_nonneg a) (M.weight j)
  · by_contra! h
    have h' := (M.gauge_lt_iff _ (abs_nonneg a)).mp h i
    simp [coordinateAxis, hi] at h'

theorem gauge_dilate {s : ℝ} (hs : 0 < s) (g : M.Point ℝ) : M.gauge (M.dilate s g) = s*M.gauge g := by
  have h₁ : 0 ≤ s*M.gauge g := mul_nonneg hs.le (M.gauge_nonneg g)
  apply le_antisymm
  · apply (M.gauge_le_iff _ h₁).mpr
    intro i
    change |s^M.weight i*g.coord i| ≤ (s*M.gauge g)^M.weight i
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _), mul_pow]
    exact mul_le_mul_of_nonneg_left ((M.gauge_le_iff _ (M.gauge_nonneg g)).mp le_rfl i) (pow_nonneg hs.le _)
  · have h₂ : 0 ≤ M.gauge (M.dilate s g) / s := div_nonneg (M.gauge_nonneg _) hs.le
    have hl : M.gauge g ≤ M.gauge (M.dilate s g)/s := by
      apply (M.gauge_le_iff _ h₂).mpr
      intro i
      have h := (M.gauge_le_iff _ (M.gauge_nonneg (M.dilate s g))).mp le_rfl i
      change |s^M.weight i*g.coord i| ≤ _ at h
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _), mul_comm] at h
      rw [div_pow, le_div_iff₀ (pow_pos hs _)]
      exact h
    rwa [mul_comm, ← le_div_iff₀ hs]

variable [M.ProductLaws]

theorem gauge_eq_zero_iff (g : M.Point ℝ) : M.gauge g = 0 ↔ g = 1 := by
  constructor
  · intro h
    ext i
    have hi := (M.gauge_le_iff g (le_refl 0)).mp h.le i
    rw [zero_pow (M.positive i).ne', abs_nonpos_iff] at hi
    exact hi
  · rintro rfl
    apply le_antisymm ((M.gauge_le_iff 1 (le_refl 0)).mpr ?_) (M.gauge_nonneg _)
    intro i
    change |(0 : ℝ)| ≤ _
    simp

theorem gauge_inv (g : M.Point ℝ) : M.gauge g⁻¹ = M.gauge g := by
  letI := M.finiteIndex
  unfold gauge
  congr 1
  funext i
  change |-(g.coord i)|^_ = _
  rw [abs_neg]

theorem eval_abs_le_sum_coeff (P : MvPolynomial (M.Index ⊕ M.Index) ℤ)
    (z : M.Index ⊕ M.Index → ℝ) (hz : ∀ j, |z j| ≤ 1) :
    |P.eval₂ (Int.castRingHom ℝ) z| ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
  classical
  rw [MvPolynomial.eval₂_eq]
  simp only [← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp only [norm_prod, norm_pow]
  exact prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _) (fun i _ =>
    pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hz i))

def gaugeConstant : ℝ :=
  letI := M.finiteIndex
  2+∑ i : M.Index, ∑ m ∈ (M.correction i).support, |((M.correction i).coeff m : ℝ)|

theorem one_le_gaugeConstant : 1 ≤ M.gaugeConstant := by
  letI := M.finiteIndex
  unfold gaugeConstant
  have h : 0 ≤ ∑ i : M.Index, ∑ m ∈ (M.correction i).support, |((M.correction i).coeff m : ℝ)| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem gauge_mul_of_le_one (g h : M.Point ℝ) (hg : M.gauge g ≤ 1) (hh : M.gauge h ≤ 1) :
    M.gauge (g*h) ≤ M.gaugeConstant := by
  classical
  letI := M.finiteIndex
  have hc := M.one_le_gaugeConstant
  have hg' (i) : |g.coord i| ≤ 1 := by simpa using (M.gauge_le_iff _ zero_le_one).mp hg i
  have hh' (i) : |h.coord i| ≤ 1 := by simpa using (M.gauge_le_iff _ zero_le_one).mp hh i
  apply (M.gauge_le_iff _ (zero_le_one.trans hc)).mpr
  intro i
  change |g.coord i+h.coord i+(M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim g.coord h.coord)| ≤ _
  have he := M.eval_abs_le_sum_coeff (M.correction i) (Sum.elim g.coord h.coord)
    (fun j => by cases j with | inl j => exact hg' j | inr j => exact hh' j)
  have hsum := single_le_sum (f := fun i : M.Index => ∑ m ∈ (M.correction i).support,
    |((M.correction i).coeff m : ℝ)|) (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  calc
    _ ≤ |g.coord i|+|h.coord i|+|(M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim g.coord h.coord)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ M.gaugeConstant := by unfold gaugeConstant; linarith [hg' i, hh' i]
    _ ≤ _ := by simpa using (pow_le_pow_right₀ hc (M.positive i) : M.gaugeConstant^1 ≤ _)

theorem gauge_mul (g h : M.Point ℝ) : M.gauge (g*h) ≤ M.gaugeConstant*(M.gauge g+M.gauge h) := by
  let r := M.gauge g + M.gauge h
  have hr : 0 ≤ r := add_nonneg (M.gauge_nonneg _) (M.gauge_nonneg _)
  rcases hr.eq_or_lt with hz | hp
  · have hg : M.gauge g = 0 := by dsimp [r] at hz; linarith [M.gauge_nonneg g, M.gauge_nonneg h]
    have hh : M.gauge h = 0 := by dsimp [r] at hz; linarith [M.gauge_nonneg g, M.gauge_nonneg h]
    rw [(M.gauge_eq_zero_iff g).mp hg, (M.gauge_eq_zero_iff h).mp hh, mul_one,
      (M.gauge_eq_zero_iff 1).mpr rfl]
    simp
  · have hi := inv_pos.mpr hp
    have h_g : M.gauge (M.dilate r⁻¹ g) ≤ 1 := by
      rw [M.gauge_dilate hi, ← inv_mul_cancel₀ hp.ne']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (M.gauge_nonneg h)) hi.le
    have h_h : M.gauge (M.dilate r⁻¹ h) ≤ 1 := by
      rw [M.gauge_dilate hi, ← inv_mul_cancel₀ hp.ne']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (M.gauge_nonneg g)) hi.le
    have hs := M.gauge_mul_of_le_one _ _ h_g h_h
    change M.gauge (M.dilationHom r⁻¹ g * M.dilationHom r⁻¹ h) ≤ _ at hs
    rw [← map_mul] at hs
    change M.gauge (M.dilate r⁻¹ (g*h)) ≤ _ at hs
    rw [M.gauge_dilate hi, ← div_eq_inv_mul, div_le_iff₀ hp] at hs
    exact hs

def gaugeDist (g h : M.Point ℝ) : ℝ := M.gauge (g*h⁻¹)

theorem gaugeDist_symm (g h : M.Point ℝ) : M.gaugeDist g h = M.gaugeDist h g := by
  unfold gaugeDist
  rw [← M.gauge_inv (g*h⁻¹)]
  group

theorem gaugeDist_mul_right (g h k : M.Point ℝ) : M.gaugeDist (g*k) (h*k) = M.gaugeDist g h := by
  unfold gaugeDist
  congr 1
  group

theorem gaugeDist_triangle (g h k : M.Point ℝ) :
    M.gaugeDist g k ≤ M.gaugeConstant*(M.gaugeDist g h+M.gaugeDist h k) := by
  unfold gaugeDist
  rw [show g*k⁻¹ = (g*h⁻¹)*(h*k⁻¹) by group]
  exact M.gauge_mul _ _

def latticeGauge (g : M.Point ℤ) : ℝ := M.gauge (M.coeffMap (Int.castRingHom ℝ) g)

theorem one_le_latticeGauge_of_ne_one (g : M.Point ℤ) (hg : g ≠ 1) : 1 ≤ M.latticeGauge g := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, g.coord i ≠ 0 := by
    by_contra! h
    exact hg (Point.ext (funext h))
  have h₁ : (1 : ℝ) ≤ |(g.coord i : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |g.coord i| by have h := abs_pos.mpr hi; omega)
  have h₂ := (M.gauge_le_iff _ (M.gauge_nonneg (M.coeffMap (Int.castRingHom ℝ) g))).mp le_rfl i
  change |(g.coord i : ℝ)| ≤ (M.latticeGauge g)^M.weight i at h₂
  by_contra! h
  have hp := pow_lt_one₀ (M.gauge_nonneg (M.coeffMap (Int.castRingHom ℝ) g)) h (M.positive i).ne'
  exact (not_lt_of_ge (h₁.trans h₂)) hp

theorem one_le_gaugeDist_lattice (g h : M.Point ℤ) (hne : g ≠ h) :
    1 ≤ M.gaugeDist (M.coefficientHom (Int.castRingHom ℝ) g) (M.coefficientHom (Int.castRingHom ℝ) h) := by
  unfold gaugeDist
  rw [← map_inv, ← map_mul]
  exact M.one_le_latticeGauge_of_ne_one _ (fun he => hne (mul_inv_eq_one.mp he))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {R : Type*} [CommRing R]

def horizontalSum (g : M.Point R) : R := g.coord M.xIndex+g.coord M.yIndex

theorem horizontalSum_as_hom (g : M.Point R) :
    M.horizontalSum g = (M.horizontalHom g).toAdd.1+(M.horizontalHom g).toAdd.2 := rfl

theorem horizontalSum_mul (g h : M.Point R) : M.horizontalSum (g*h) = M.horizontalSum g+M.horizontalSum h := by
  simp only [horizontalSum_as_hom, map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add]
  ring

theorem horizontalSum_inv (g : M.Point R) : M.horizontalSum g⁻¹ = -M.horizontalSum g := by
  simp only [horizontalSum_as_hom, map_inv, toAdd_inv, Prod.fst_neg, Prod.snd_neg]
  ring

abbrev Slice (z : R) := {g : M.Point R // M.horizontalSum g = -z}

theorem horizontalSum_rowYX (p : R × R) (u : M.Vertical (R := R)) :
    M.horizontalSum (M.rowYX (p,u)) = p.1+p.2 := by
  change M.horizontalSum (M.yAxis p.2*M.xAxis p.1*u.val) = _
  have hu : M.horizontalHom u.val = 1 := u.property
  simp [horizontalSum_as_hom, map_mul, hu, ← ofAdd_add, add_comm]

theorem horizontalSum_rowXY (p : R × R) (u : M.Vertical (R := R)) :
    M.horizontalSum (M.rowXY (p,u)) = p.1+p.2 := by
  change M.horizontalSum (M.xAxis p.1*M.yAxis p.2*u.val) = _
  have hu : M.horizontalHom u.val = 1 := u.property
  simp [horizontalSum_as_hom, map_mul, hu, ← ofAdd_add]

def sliceYX (z : R) : (R × M.Vertical (R := R)) ≃ M.Slice z where
  toFun p := ⟨M.rowYX ((p.1,-p.1-z),p.2), by rw [M.horizontalSum_rowYX]; ring⟩
  invFun g := let p := M.rowYX.symm g.val; (p.1.1,p.2)
  left_inv p := by dsimp; rw [Equiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    let p := M.rowYX.symm g.val
    have hp : p.1.1+p.1.2 = -z := by
      rw [← M.horizontalSum_rowYX p.1 p.2]
      simpa [p] using g.property
    have he : -p.1.1-z = p.1.2 := by linear_combination -hp
    change M.rowYX ((p.1.1,-p.1.1-z),p.2) = g.val
    rw [he]
    exact M.rowYX.apply_symm_apply _

def sliceXY (z : R) : (R × M.Vertical (R := R)) ≃ M.Slice z where
  toFun p := ⟨M.rowXY ((-p.1-z,p.1),p.2), by rw [M.horizontalSum_rowXY]; ring⟩
  invFun g := let p := M.rowXY.symm g.val; (p.1.2,p.2)
  left_inv p := by dsimp; rw [Equiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    let p := M.rowXY.symm g.val
    have hp : p.1.1+p.1.2 = -z := by
      rw [← M.horizontalSum_rowXY p.1 p.2]
      simpa [p] using g.property
    have he : -p.1.2-z = p.1.1 := by linear_combination -hp
    change M.rowXY ((-p.1.2-z,p.1.2),p.2) = g.val
    rw [he]
    exact M.rowXY.apply_symm_apply _

def fullSliceYX : (R × R × M.Vertical (R := R)) ≃ M.Point R where
  toFun p := M.rowYX ((p.2.1,-p.2.1-p.1),p.2.2)
  invFun g := let p := M.rowYX.symm g; (-(p.1.1+p.1.2),p.1.1,p.2)
  left_inv := by
    rintro ⟨z,x,u⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    congr 1
    ring
  right_inv g := by
    let p := M.rowYX.symm g
    change M.rowYX ((p.1.1,-p.1.1-(-(p.1.1+p.1.2))),p.2) = g
    rw [show -p.1.1-(-(p.1.1+p.1.2)) = p.1.2 by ring]
    exact M.rowYX.apply_symm_apply _

def fullSliceXY : (R × R × M.Vertical (R := R)) ≃ M.Point R where
  toFun p := M.rowXY ((-p.2.1-p.1,p.2.1),p.2.2)
  invFun g := let p := M.rowXY.symm g; (-(p.1.1+p.1.2),p.1.2,p.2)
  left_inv := by
    rintro ⟨z,x,u⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    congr 1
    ring
  right_inv g := by
    let p := M.rowXY.symm g
    change M.rowXY ((-p.1.2-(-(p.1.1+p.1.2)),p.1.2),p.2) = g
    rw [show -p.1.2-(-(p.1.1+p.1.2)) = p.1.1 by ring]
    exact M.rowXY.apply_symm_apply _

theorem sliceYX_left_shift [M.AxisLaws] (x y z : R) (u : M.Vertical (R := R)) :
    (M.sliceYX z (x,u)).val = M.yAxis (-(x+y+z))*M.rowYX ((x,y),u) := by
  change M.yAxis (-x-z)*M.xAxis x*u.val = M.yAxis (-(x+y+z))*(M.yAxis y*M.xAxis x*u.val)
  rw [← mul_assoc (M.yAxis (-(x+y+z))) (M.yAxis y*M.xAxis x),
    ← mul_assoc, ← M.yAxis_add, show -(x+y+z)+y = -x-z by ring]

theorem sliceXY_left_shift [M.AxisLaws] (x y z : R) (u : M.Vertical (R := R)) :
    (M.sliceXY z (y,u)).val = M.xAxis (-(x+y+z))*M.rowXY ((x,y),u) := by
  change M.xAxis (-y-z)*M.yAxis y*u.val = M.xAxis (-(x+y+z))*(M.xAxis x*M.yAxis y*u.val)
  rw [← mul_assoc (M.xAxis (-(x+y+z))) (M.xAxis x*M.yAxis y),
    ← mul_assoc, ← M.xAxis_add, show -(x+y+z)+x = -y-z by ring]

theorem gaugeDist_sliceYX [M.AxisLaws] (x y z : ℝ) (u : M.Vertical (R := ℝ)) :
    M.gaugeDist (M.sliceYX z (x,u)).val (M.rowYX ((x,y),u)) = |x+y+z| := by
  rw [M.sliceYX_left_shift x y z u, gaugeDist, mul_inv_cancel_right,
    M.gauge_coordinateAxis _ M.yWeight, abs_neg]

theorem gaugeDist_sliceXY [M.AxisLaws] (x y z : ℝ) (u : M.Vertical (R := ℝ)) :
    M.gaugeDist (M.sliceXY z (y,u)).val (M.rowXY ((x,y),u)) = |x+y+z| := by
  rw [M.sliceXY_left_shift x y z u, gaugeDist, mul_inv_cancel_right,
    M.gauge_coordinateAxis _ M.xWeight, abs_neg]

def latticeBall (r : ℝ) (g : M.Point ℤ) := {h : M.Point ℤ // M.latticeGauge (h*g⁻¹) ≤ r}

def latticeAxisInterval (r : ℝ) (i : M.Index) : Finset ℤ :=
  Icc (-⌊r^M.weight i⌋) ⌊r^M.weight i⌋

theorem mem_latticeAxisInterval (r : ℝ) (i : M.Index) (z : ℤ) :
    z ∈ M.latticeAxisInterval r i ↔ |(z : ℝ)| ≤ r^M.weight i := by
  rw [latticeAxisInterval, mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]

theorem latticeGauge_le_iff (a : M.Point ℤ) {r : ℝ} (hr : 0 ≤ r) :
    M.latticeGauge a ≤ r ↔ ∀ i, a.coord i ∈ M.latticeAxisInterval r i := by
  unfold latticeGauge
  rw [M.gauge_le_iff _ hr]
  exact forall_congr' fun i => (M.mem_latticeAxisInterval r i _).symm

/-- Translating a lattice ball to its center gives independent integer intervals. -/
def latticeBallEquiv {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℤ) :
    M.latticeBall r g ≃ (∀ i : M.Index, M.latticeAxisInterval r i) where
  toFun h i := ⟨(h.val*g⁻¹).coord i, (M.latticeGauge_le_iff _ hr).mp h.property i⟩
  invFun a := ⟨Point.mk (fun i => (a i).val)*g, by
    rw [mul_inv_cancel_right]
    exact (M.latticeGauge_le_iff _ hr).mpr (fun i => (a i).property)⟩
  left_inv h := by
    apply Subtype.ext
    change ({coord := fun i => (h.val*g⁻¹).coord i} : M.Point ℤ)*g = h.val
    rw [show ({coord := fun i => (h.val*g⁻¹).coord i} : M.Point ℤ) = h.val*g⁻¹ by rfl, inv_mul_cancel_right]
  right_inv a := by
    funext i
    apply Subtype.ext
    change ((Point.mk (fun j => (a j).val)*g)*g⁻¹).coord i = (a i).val
    rw [mul_inv_cancel_right]

def latticeSliceBall (r : ℝ) (g : M.Point ℤ) :=
  {h : M.latticeBall r g // M.horizontalSum h.val = M.horizontalSum g}

abbrev sliceIndices := {i : M.Index // i ≠ M.yIndex}

def fillSlice {r : ℝ} (a : ∀ i : M.sliceIndices, M.latticeAxisInterval r i.val) : M.Point ℤ := by
  classical
  exact ⟨fun i => if hi : i ≠ M.yIndex then (a ⟨i,hi⟩).val else -(a ⟨M.xIndex,M.distinct⟩).val⟩

theorem fillSlice_coord_ne {r : ℝ} (a : ∀ i : M.sliceIndices, M.latticeAxisInterval r i.val)
    (i : M.sliceIndices) : (M.fillSlice a).coord i.val = (a i).val := by
  classical
  rcases i with ⟨i,hi⟩
  simp [fillSlice,hi]

theorem fillSlice_coord_y {r : ℝ} (a : ∀ i : M.sliceIndices, M.latticeAxisInterval r i.val) :
    (M.fillSlice a).coord M.yIndex = -(a ⟨M.xIndex,M.distinct⟩).val := by
  classical
  simp [fillSlice]

theorem fillSlice_mem {r : ℝ} (hr : 0 ≤ r) (a : ∀ i : M.sliceIndices, M.latticeAxisInterval r i.val) :
    M.latticeGauge (M.fillSlice a) ≤ r ∧ M.horizontalSum (M.fillSlice a) = 0 := by
  classical
  constructor
  · apply (M.latticeGauge_le_iff _ hr).mpr
    intro i
    by_cases h : i = M.yIndex
    · subst i
      rw [M.fillSlice_coord_y, M.mem_latticeAxisInterval]
      have hh := (M.mem_latticeAxisInterval r M.xIndex _).mp (a ⟨M.xIndex,M.distinct⟩).property
      simpa [M.xWeight, M.yWeight] using hh
    · rw [M.fillSlice_coord_ne a ⟨i,h⟩]
      exact (a ⟨i,h⟩).property
  · change (M.fillSlice a).coord M.xIndex+(M.fillSlice a).coord M.yIndex = 0
    rw [M.fillSlice_coord_ne a ⟨M.xIndex,M.distinct⟩, M.fillSlice_coord_y, add_neg_cancel]

/-- In the center's slice the second horizontal coordinate is determined by the first. -/
def latticeSliceBallEquiv {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℤ) :
    M.latticeSliceBall r g ≃ (∀ i : M.sliceIndices, M.latticeAxisInterval r i.val) where
  toFun h i := M.latticeBallEquiv hr g h.val i.val
  invFun a := ⟨⟨M.fillSlice a*g, by rw [mul_inv_cancel_right]; exact (M.fillSlice_mem hr a).1⟩, by
    change M.horizontalSum (M.fillSlice a*g) = M.horizontalSum g
    rw [M.horizontalSum_mul, (M.fillSlice_mem hr a).2, zero_add]⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    let p := h.val.val*g⁻¹
    let a (i : M.sliceIndices) := M.latticeBallEquiv hr g h.val i.val
    have hs : M.horizontalSum p = 0 := by
      have hz := h.property
      change M.horizontalSum h.val.val = M.horizontalSum g at hz
      simp [p, M.horizontalSum_mul, M.horizontalSum_inv, hz]
    have he : M.fillSlice a = p := by
      classical
      ext i
      by_cases hi : i = M.yIndex
      · subst i
        rw [M.fillSlice_coord_y]
        change -p.coord M.xIndex = p.coord M.yIndex
        change p.coord M.xIndex+p.coord M.yIndex = 0 at hs
        omega
      · exact M.fillSlice_coord_ne a ⟨i,hi⟩
    change M.fillSlice a*g = h.val.val
    rw [he]
    exact inv_mul_cancel_right _ _
  right_inv a := by
    funext i
    apply Subtype.ext
    change ((M.fillSlice a*g)*g⁻¹).coord i.val = (a i).val
    rw [mul_inv_cancel_right, M.fillSlice_coord_ne]

theorem card_latticeAxisInterval (r : ℝ) (i : M.Index) (hr : 0 ≤ r) :
    ((M.latticeAxisInterval r i).card : ℝ) = 2*(⌊r^M.weight i⌋ : ℤ)+1 := by
  rw [latticeAxisInterval, Int.card_Icc]
  have h : (0 : ℤ) ≤ ⌊r^M.weight i⌋ := Int.floor_nonneg.mpr (pow_nonneg hr _)
  have he : (⌊r^M.weight i⌋+1 - -⌊r^M.weight i⌋ : ℤ) ≥ 0 := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
  push_cast
  ring

theorem latticeAxisInterval_card_bounds {r : ℝ} (hr : 1 ≤ r) (i : M.Index) :
    r^M.weight i ≤ ((M.latticeAxisInterval r i).card : ℝ) ∧
    ((M.latticeAxisInterval r i).card : ℝ) ≤ 3*r^M.weight i := by
  rw [M.card_latticeAxisInterval r i (zero_le_one.trans hr)]
  let s := r^M.weight i
  change s ≤ 2*(⌊s⌋ : ℤ)+1 ∧ 2*(⌊s⌋ : ℤ)+1 ≤ 3*s
  have h₁ : 1 ≤ (⌊s⌋ : ℤ) := Int.le_floor.mpr (by simpa [s] using one_le_pow₀ hr (n := M.weight i))
  have h₁' : (1 : ℝ) ≤ (⌊s⌋ : ℤ) := by exact_mod_cast h₁
  have h₂ := Int.floor_le s
  have h₃ := Int.lt_floor_add_one s
  constructor <;> linarith

theorem latticeBall_card {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℤ) :
    letI := M.finiteIndex
    Nat.card (M.latticeBall r g) = ∏ i : M.Index, (M.latticeAxisInterval r i).card := by
  classical
  letI := M.finiteIndex
  rw [Nat.card_congr (M.latticeBallEquiv hr g), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe]

theorem latticeSliceBall_card {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℤ) :
    letI := M.finiteIndex
    letI : Fintype M.sliceIndices := Fintype.ofFinite _
    Nat.card (M.latticeSliceBall r g) = ∏ i : M.sliceIndices, (M.latticeAxisInterval r i.val).card := by
  classical
  letI := M.finiteIndex
  letI : Fintype M.sliceIndices := Fintype.ofFinite _
  rw [Nat.card_congr (M.latticeSliceBallEquiv hr g), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe]

theorem latticeAxisInterval_prod_bounds {ι : Type*} [Fintype ι] (index : ι → M.Index)
    {r : ℝ} (hr : 1 ≤ r) :
    r^(∑ i, M.weight (index i)) ≤ ∏ i, ((M.latticeAxisInterval r (index i)).card : ℝ) ∧
    (∏ i, ((M.latticeAxisInterval r (index i)).card : ℝ)) ≤ 3^(Fintype.card ι)*r^(∑ i, M.weight (index i)) := by
  rw [← prod_pow_eq_pow_sum]
  constructor
  · exact prod_le_prod₀ (fun _ _ => pow_nonneg (zero_le_one.trans hr) _) (fun i _ => (M.latticeAxisInterval_card_bounds hr _).1)
  · rw [← card_univ (α := ι), ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (M.latticeAxisInterval_card_bounds hr _).2)

theorem latticeBall_count {r : ℝ} (hr : 1 ≤ r) (g : M.Point ℤ) :
    letI := M.finiteIndex
    r^M.homogeneousDimension ≤ (Nat.card (M.latticeBall r g) : ℝ) ∧
    (Nat.card (M.latticeBall r g) : ℝ) ≤ 3^(Fintype.card M.Index)*r^M.homogeneousDimension := by
  letI := M.finiteIndex
  rw [M.latticeBall_card (zero_le_one.trans hr), Nat.cast_prod]
  exact M.latticeAxisInterval_prod_bounds id hr

theorem sum_weight_sliceIndices :
    letI := M.finiteIndex
    letI : Fintype M.sliceIndices := Fintype.ofFinite _
    ∑ i : M.sliceIndices, M.weight i.val = M.rowDimension := by
  classical
  letI := M.finiteIndex
  letI : Fintype M.sliceIndices := Fintype.ofFinite _
  change (∑ i : {i : M.Index // i ≠ M.yIndex}, M.weight i.val) = _
  have he : (∑ i : {i : M.Index // i ≠ M.yIndex}, M.weight i.val) =
      ∑ i ∈ (univ : Finset M.Index).erase M.yIndex, M.weight i := by
    rw [← filter_ne', ← sum_subtype_eq_sum_filter, subtype_univ]
  rw [he]
  have h := sum_erase_add (univ : Finset M.Index) M.weight (mem_univ M.yIndex)
  rw [M.yWeight] at h
  change (∑ i ∈ univ.erase M.yIndex, M.weight i) + 1 = M.homogeneousDimension at h
  change (∑ i ∈ univ.erase M.yIndex, M.weight i) = M.homogeneousDimension - 1
  omega

theorem latticeSliceBall_count {r : ℝ} (hr : 1 ≤ r) (g : M.Point ℤ) :
    letI := M.finiteIndex
    letI : Fintype M.sliceIndices := Fintype.ofFinite _
    r^M.rowDimension ≤ (Nat.card (M.latticeSliceBall r g) : ℝ) ∧
    (Nat.card (M.latticeSliceBall r g) : ℝ) ≤ 3^(Fintype.card M.sliceIndices)*r^M.rowDimension := by
  classical
  letI := M.finiteIndex
  letI : Fintype M.sliceIndices := Fintype.ofFinite _
  rw [M.latticeSliceBall_card (zero_le_one.trans hr), Nat.cast_prod, ← M.sum_weight_sliceIndices]
  exact M.latticeAxisInterval_prod_bounds Subtype.val hr

def latticeOpenAxisInterval (r : ℝ) (i : M.Index) : Finset ℤ :=
  Ioo (-⌈r^M.weight i⌉) ⌈r^M.weight i⌉

theorem mem_latticeOpenAxisInterval (r : ℝ) (i : M.Index) (z : ℤ) :
    z ∈ M.latticeOpenAxisInterval r i ↔ |(z : ℝ)| < r^M.weight i := by
  rw [latticeOpenAxisInterval, mem_Ioo, ← abs_lt, Int.lt_ceil, Int.cast_abs]

theorem latticeGauge_lt_iff (a : M.Point ℤ) {r : ℝ} (hr : 0 ≤ r) :
    M.latticeGauge a < r ↔ ∀ i, a.coord i ∈ M.latticeOpenAxisInterval r i := by
  unfold latticeGauge
  rw [M.gauge_lt_iff _ hr]
  exact forall_congr' fun i => (M.mem_latticeOpenAxisInterval r i _).symm

theorem card_latticeOpenAxisInterval (r : ℝ) (i : M.Index) (hr : 1 ≤ r) :
    ((M.latticeOpenAxisInterval r i).card : ℝ) = 2*(⌈r^M.weight i⌉ : ℤ)-1 := by
  rw [latticeOpenAxisInterval, Int.card_Ioo]
  have hn : (1 : ℤ) ≤ ⌈r^M.weight i⌉ := by
    have h := Int.le_ceil (r^M.weight i)
    exact_mod_cast (one_le_pow₀ hr).trans h
  have he : (⌈r^M.weight i⌉ - -⌈r^M.weight i⌉ - 1 : ℤ) ≥ 0 := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg he]
  push_cast
  ring

theorem latticeOpenAxisInterval_card_bounds {r : ℝ} (hr : 1 ≤ r) (i : M.Index) :
    r^M.weight i ≤ ((M.latticeOpenAxisInterval r i).card : ℝ) ∧
    ((M.latticeOpenAxisInterval r i).card : ℝ) ≤ 3*r^M.weight i := by
  rw [M.card_latticeOpenAxisInterval r i hr]
  let s := r^M.weight i
  change s ≤ 2*(⌈s⌉ : ℤ)-1 ∧ 2*(⌈s⌉ : ℤ)-1 ≤ 3*s
  have h₁ : 1 ≤ s := one_le_pow₀ hr
  have h₂ := Int.le_ceil s
  have h₃ := Int.ceil_lt_add_one s
  constructor <;> linarith

def latticeOpenBall (r : ℝ) (g : M.Point ℤ) := {h : M.Point ℤ // M.latticeGauge (h*g⁻¹) < r}

def latticeOpenBallEquiv {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℤ) :
    M.latticeOpenBall r g ≃ (∀ i : M.Index, M.latticeOpenAxisInterval r i) where
  toFun h i := ⟨(h.val*g⁻¹).coord i, (M.latticeGauge_lt_iff _ hr).mp h.property i⟩
  invFun a := ⟨Point.mk (fun i => (a i).val)*g, by
    rw [mul_inv_cancel_right]
    exact (M.latticeGauge_lt_iff _ hr).mpr (fun i => (a i).property)⟩
  left_inv h := by
    apply Subtype.ext
    change h.val*g⁻¹*g = h.val
    exact inv_mul_cancel_right _ _
  right_inv a := by
    funext i
    apply Subtype.ext
    change ((Point.mk (fun j => (a j).val)*g)*g⁻¹).coord i = (a i).val
    rw [mul_inv_cancel_right]

theorem latticeOpenBall_card {r : ℝ} (hr : 0 ≤ r) (g : M.Point ℤ) :
    letI := M.finiteIndex
    Nat.card (M.latticeOpenBall r g) = ∏ i : M.Index, (M.latticeOpenAxisInterval r i).card := by
  classical
  letI := M.finiteIndex
  rw [Nat.card_congr (M.latticeOpenBallEquiv hr g), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_coe]

theorem lattice_count_real_center {r : ℝ} (hr : 1 ≤ r) (g : M.Point ℝ) (s : Finset (M.Point ℤ))
    (hs : ∀ a ∈ s, M.gaugeDist (M.coefficientHom (Int.castRingHom ℝ) a) g ≤ r) :
    letI := M.finiteIndex
    (s.card : ℝ) ≤ 3^(Fintype.card M.Index)*(2*M.gaugeConstant*r)^M.homogeneousDimension := by
  classical
  letI := M.finiteIndex
  let φ := M.coefficientHom (Int.castRingHom ℝ)
  let R := 2*M.gaugeConstant*r
  have hR : 1 ≤ R := by
    dsimp [R]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) M.one_le_gaugeConstant) hr
  rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity
  let h (b : s) : M.latticeBall R a := ⟨b.val, by
    change M.gauge (φ (b.val*a⁻¹)) ≤ R
    rw [map_mul,map_inv]
    change M.gaugeDist (φ b.val) (φ a) ≤ R
    apply (M.gaugeDist_triangle _ g _).trans
    rw [M.gaugeDist_symm g (φ a)]
    have hb := add_le_add (hs b.val b.property) (hs a ha)
    exact (mul_le_mul_of_nonneg_left hb (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq (by dsimp [R]; ring)⟩
  haveI : Finite (M.latticeBall R a) := Finite.of_equiv _ (M.latticeBallEquiv (zero_le_one.trans hR) a).symm
  have hc := Nat.card_le_card_of_injective h (fun _ _ he => Subtype.ext (congrArg (fun u : M.latticeBall R a => u.val) he))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have hc' : (s.card : ℝ) ≤ (Nat.card (M.latticeBall R a) : ℝ) := by exact_mod_cast hc
  exact hc'.trans (M.latticeBall_count hR a).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
namespace NilpotentActions

def coordinateShear {ι : Type*} [DecidableEq ι] (i : ι) (C : (ι → ℝ) → ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  Function.update x i (x i+C x)

theorem coordinateShear_preserves {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (C : (ι → ℝ) → ℝ) (hC : Measurable C)
    (hOff : ∀ x y : ι → ℝ, (∀ j ≠ i, x j = y j) → C x = C y) :
    MeasurePreserving (coordinateShear i C) volume volume := by
  classical
  let p (j : ι) := j ≠ i
  let L := Subtype p → ℝ
  let R := Subtype (fun j => ¬ p j) → ℝ
  let E : (ι → ℝ) ≃ᵐ L × R := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p
  let extend (x : L) (j : ι) : ℝ := if h : p j then x ⟨j,h⟩ else 0
  let offset (x : L) : R := fun _ => C (extend x)
  let S (x : L × R) := (x.1,x.2+offset x.1)
  have hExtend : Measurable extend := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : p j
    · simpa only [extend,dif_pos hj] using
        (measurable_pi_apply (⟨j,hj⟩ : Subtype p) : Measurable (fun x : L => x ⟨j,hj⟩))
    · simp only [extend,dif_neg hj]
      exact measurable_const
  have hm : Measurable (fun x : L × R => x.2+offset x.1) := by
    apply measurable_snd.add
    apply measurable_pi_lambda
    intro j
    exact (hC.comp hExtend).comp measurable_fst
  have hS : MeasurePreserving S volume volume :=
    (MeasurePreserving.id (volume : Measure L)).skew_product hm
      (Filter.Eventually.of_forall fun x => (measurePreserving_add_right (volume : Measure R) (offset x)).map_eq)
  have hE : MeasurePreserving E volume volume := volume_preserving_piEquivPiSubtypeProd _ p
  have hEq : coordinateShear i C = fun x => E.symm (S (E x)) := by
    funext x
    apply E.injective
    rw [MeasurableEquiv.apply_symm_apply]
    have he : C (extend (E x).1) = C x := by
      apply hOff
      intro j hj
      exact dif_pos hj
    apply Prod.ext
    · funext j
      exact Function.update_of_ne j.property _ _
    · funext j
      have hj : (j : ι) = i := not_not.mp j.property
      change Function.update x i (x i+C x) j = x j+C (extend (E x).1)
      rw [hj,Function.update_self,he]
  rw [hEq]
  exact (hE.symm E).comp (hS.comp hE)

def triangularShift {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (C : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ s then x i+C i x else x i

theorem triangularShift_preserves {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (C : ι → (ι → ℝ) → ℝ) (hC : ∀ i, Measurable (C i))
    (hLower : ∀ i x y, (∀ j, w j < w i → x j = y j) → C i x = C i y)
    (s : Finset ι) : MeasurePreserving (triangularShift s C) volume volume := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  ·
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst s
      have he : triangularShift (∅ : Finset ι) C = id := by
        funext x j
        simp [triangularShift]
      rw [he]
      exact MeasurePreserving.id (volume : Measure (ι → ℝ))
    obtain ⟨i,hi,hTop⟩ := exists_mem_eq_sup' hs w
    have hiMax (j : ι) (hj : j ∈ s) : w j ≤ w i := hTop ▸ le_sup' w hj
    have hSingle := coordinateShear_preserves i (C i) (hC i) (fun x y h =>
      hLower i x y fun j hj => h j fun he => (lt_irrefl (w i)) (he ▸ hj))
    have hEq : triangularShift s C =
        triangularShift (s.erase i) C ∘ coordinateShear i (C i) := by
      funext x j
      by_cases he : j = i
      · subst j
        simp [triangularShift,coordinateShear,hi]
      · have hj : coordinateShear i (C i) x j = x j := Function.update_of_ne he _ _
        by_cases hm : j ∈ s
        · have hl : C j (coordinateShear i (C i) x) = C j x := by
            apply hLower
            intro k hk
            have hk' : k ≠ i := fun eq => (not_lt_of_ge (hiMax j hm)) (by simpa only [eq] using hk)
            exact Function.update_of_ne hk' _ _
          simp [triangularShift,hm,he,hj,hl]
        · simp [triangularShift,hm,he,hj]
    rw [hEq]
    exact (ih (s.erase i) (erase_ssubset hi)).comp hSingle

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def realRightTranslation (g : M.Point ℝ) (x : M.Index → ℝ) : M.Index → ℝ :=
  (((⟨x⟩ : M.Point ℝ) * g)).coord

def realLeftTranslation (g : M.Point ℝ) (x : M.Index → ℝ) : M.Index → ℝ :=
  ((g * (⟨x⟩ : M.Point ℝ))).coord

theorem measurable_productCorrection (i : M.Index) (z : (M.Index → ℝ) → M.Index ⊕ M.Index → ℝ)
    (h : ∀ j, Measurable (fun x => z x j)) :
    Measurable (fun x => (M.correction i).eval₂ (Int.castRingHom ℝ) (z x)) := by
  simp only [MvPolynomial.eval₂_eq]
  exact Finset.measurable_sum _ fun m _ => measurable_const.mul
    (Finset.measurable_prod _ fun j _ => (h j).pow_const (m j))

theorem realRightTranslation_preserves (g : M.Point ℝ) :
    letI := M.finiteIndex
    MeasurePreserving (M.realRightTranslation g) volume volume := by
  classical
  letI := M.finiteIndex
  let C (i : M.Index) (x : M.Index → ℝ) := g.coord i+
    (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim x g.coord)
  have hm (i : M.Index) : Measurable (C i) :=
    measurable_const.add (M.measurable_productCorrection i _ fun j => by
      cases j with
      | inl j => exact measurable_pi_apply j
      | inr j => exact measurable_const)
  have hl (i : M.Index) (x y : M.Index → ℝ) (h : ∀ j, M.weight j < M.weight i → x j = y j) :
      C i x = C i y := congrArg (g.coord i + ·) (M.correction_eval_congr_below i fun j hj => by
        cases j with
        | inl j => exact h j hj
        | inr j => rfl)
  have he : M.realRightTranslation g = triangularShift univ C := by
    funext x i
    simp [realRightTranslation,triangularShift,C]
    change x i+g.coord i+_ = x i+(g.coord i+_)
    rw [add_assoc]
  rw [he]
  exact triangularShift_preserves M.weight C hm hl univ

theorem realLeftTranslation_preserves (g : M.Point ℝ) :
    letI := M.finiteIndex
    MeasurePreserving (M.realLeftTranslation g) volume volume := by
  classical
  letI := M.finiteIndex
  let C (i : M.Index) (x : M.Index → ℝ) := g.coord i+
    (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim g.coord x)
  have hm (i : M.Index) : Measurable (C i) :=
    measurable_const.add (M.measurable_productCorrection i _ fun j => by
      cases j with
      | inl j => exact measurable_const
      | inr j => exact measurable_pi_apply j)
  have hl (i : M.Index) (x y : M.Index → ℝ) (h : ∀ j, M.weight j < M.weight i → x j = y j) :
      C i x = C i y := congrArg (g.coord i + ·) (M.correction_eval_congr_below i fun j hj => by
        cases j with
        | inl j => rfl
        | inr j => exact h j hj)
  have he : M.realLeftTranslation g = triangularShift univ C := by
    funext x i
    simp [realLeftTranslation,triangularShift,C]
    change g.coord i+x i+_ = x i+(g.coord i+_)
    rw [add_comm (g.coord i),add_assoc]
  rw [he]
  exact triangularShift_preserves M.weight C hm hl univ

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem normalized_branchYX (t X Y Z β : ℝ) (U g : M.Point ℝ) :
    M.yAxis (t*Y-t*(X+Y+Z+β))*M.xAxis (t*X)*M.dilate t U*g =
      M.dilate t (M.yAxis (-X-Z-β)*M.xAxis X*U)*g := by
  have he : t*Y-t*(X+Y+Z+β) = t*(-X-Z-β) := by ring
  change M.yAxis _*M.xAxis _*M.dilate t U*g = M.dilate t (M.product (M.product _ _) U)*g
  rw [he,M.dilate_product,M.dilate_product,M.dilate_coordinateAxis t _ M.yIndex M.yWeight,
    M.dilate_coordinateAxis t _ M.xIndex M.xWeight]
  rfl

theorem normalized_branchXY (t X Y Z β : ℝ) (V g : M.Point ℝ) :
    M.xAxis (t*X-t*(X+Y+Z+β))*M.yAxis (t*Y)*M.dilate t V*g =
      M.dilate t (M.xAxis (-Y-Z-β)*M.yAxis Y*V)*g := by
  have he : t*X-t*(X+Y+Z+β) = t*(-Y-Z-β) := by ring
  change M.xAxis _*M.yAxis _*M.dilate t V*g = M.dilate t (M.product (M.product _ _) V)*g
  rw [he,M.dilate_product,M.dilate_product,M.dilate_coordinateAxis t _ M.xIndex M.xWeight,
    M.dilate_coordinateAxis t _ M.yIndex M.yWeight]
  rfl

def weightedDilation (t : ℝ) (x : M.Index → ℝ) : M.Index → ℝ :=
  fun i => t^M.weight i*x i

theorem map_volume_weightedDilation {t : ℝ} (ht : 0 < t) :
    letI := M.finiteIndex
    ENNReal.ofReal (t^M.homogeneousDimension) • Measure.map (M.weightedDilation t) volume = volume := by
  classical
  letI := M.finiteIndex
  let D : Matrix M.Index M.Index ℝ := Matrix.diagonal (fun i => t^M.weight i)
  have hDet : D.det = t^M.homogeneousDimension := by
    change (Matrix.diagonal (fun i : M.Index => t^M.weight i)).det = _
    rw [Matrix.det_diagonal,prod_pow_eq_pow_sum]
    rfl
  have hDet₀ : 0 < D.det := hDet ▸ pow_pos ht _
  have hMap : (Matrix.toLin' D : (M.Index → ℝ) → (M.Index → ℝ)) = M.weightedDilation t := by
    funext x i
    rw [show D = Matrix.diagonal (fun i => t^M.weight i) by rfl,Matrix.diagonal_toLin']
    rfl
  have h := Real.smul_map_diagonal_volume_pi (D := fun i => t^M.weight i) hDet₀.ne'
  change ENNReal.ofReal |D.det| • Measure.map (Matrix.toLin' D) volume = volume at h
  rw [hMap,abs_of_pos hDet₀,hDet] at h
  exact h

def weightedDilationMeasurableEquiv {t : ℝ} (ht : t ≠ 0) : (M.Index → ℝ) ≃ᵐ (M.Index → ℝ) where
  toFun := M.weightedDilation t
  invFun := M.weightedDilation t⁻¹
  left_inv x := by
    funext i
    simp only [weightedDilation,← mul_assoc,← mul_pow,inv_mul_cancel₀ ht,one_pow,one_mul]
  right_inv x := by
    funext i
    simp only [weightedDilation,← mul_assoc,← mul_pow,mul_inv_cancel₀ ht,one_pow,one_mul]
  measurable_toFun := measurable_pi_lambda fun i => measurable_const.mul (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda fun i => measurable_const.mul (measurable_pi_apply i)

theorem volume_image_weightedDilation {t : ℝ} (ht : 0 < t) (S : Set (M.Index → ℝ)) :
    letI := M.finiteIndex
    volume (M.weightedDilation t '' S) = ENNReal.ofReal (t^M.homogeneousDimension)*volume S := by
  classical
  letI := M.finiteIndex
  let e := M.weightedDilationMeasurableEquiv ht.ne'
  have hm := M.map_volume_weightedDilation ht
  have h := congrArg (fun μ : Measure (M.Index → ℝ) => μ (e '' S)) hm
  change ENNReal.ofReal (t^M.homogeneousDimension)*(Measure.map e volume) (e '' S) = _ at h
  rw [e.map_apply,e.preimage_image] at h
  exact h.symm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def prefixCorrectionCost (C : ℝ) (i : M.Index) : ℝ :=
  ∑ m ∈ (M.correction i).support, |((M.correction i).coeff m : ℝ)| * (∏ j ∈ m.support, C^m j)

theorem prefixCorrectionCost_nonneg {C : ℝ} (hC : 0 ≤ C) (i : M.Index) :
    0 ≤ M.prefixCorrectionCost C i := by
  exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ => pow_nonneg hC _)

theorem correction_bound_small_left (i : M.Index) {a g : M.Point ℝ} {r C : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hC : 1 ≤ C)
    (ha : ∀ j, |a.coord j| ≤ r) (hg : ∀ j, M.weight j < M.weight i → |g.coord j| ≤ C) :
    |(M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a.coord g.coord)| ≤
      M.prefixCorrectionCost C i*r := by
  classical
  let z := Sum.elim a.coord g.coord
  have hC₀ := zero_le_one.trans hC
  rw [MvPolynomial.eval₂_eq,← Real.norm_eq_abs,prefixCorrectionCost,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m hm
  obtain ⟨⟨j,hj⟩,_⟩ := M.mixed i m (MvPolynomial.mem_support_iff.mp hm)
  let p : M.Index ⊕ M.Index := Sum.inl j
  have hp : p ∈ m.support := Finsupp.mem_support_iff.mpr hj
  have hp' : 0 < m p := Nat.pos_of_ne_zero hj
  have hterm : ∀ k ∈ m.support, |z k| ≤ C := by
    intro k hk
    cases k with
    | inl j => exact (ha j).trans (hr₁.trans hC)
    | inr j =>
      apply hg
      exact M.correction_support_weight_lt (MvPolynomial.mem_support_iff.mp hm)
        (Finsupp.mem_support_iff.mp hk)
  have hsmall : |z p|^m p ≤ r := by
    calc
      _ ≤ r^m p := pow_le_pow_left₀ (abs_nonneg _) (ha j) _
      _ ≤ r^1 := pow_le_pow_of_le_one hr hr₁ hp'
      _ = r := pow_one _
  have hprod : (∏ k ∈ m.support, |z k|^m k) ≤ (∏ k ∈ m.support, C^m k)*r := by
    rw [← prod_erase_mul _ _ hp,← prod_erase_mul _ (fun k => C^m k) hp,mul_assoc]
    apply mul_le_mul
    · exact prod_le_prod₀ (fun _ _ => pow_nonneg (abs_nonneg _) _) fun k hk =>
        pow_le_pow_left₀ (abs_nonneg _) (hterm k (mem_of_mem_erase hk)) _
    · exact hsmall.trans (le_mul_of_one_le_left hr (one_le_pow₀ hC))
    · exact pow_nonneg (abs_nonneg _) _
    · exact prod_nonneg fun _ _ => pow_nonneg hC₀ _
  change ‖((M.correction i).coeff m : ℝ)*∏ k ∈ m.support, z k^m k‖ ≤ _
  rw [norm_mul,norm_prod,Real.norm_eq_abs]
  simp only [norm_pow,Real.norm_eq_abs]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

def gaugeSum (l : List (M.Point ℝ)) : ℝ := (l.map M.gauge).sum

theorem gaugeSum_nonneg (l : List (M.Point ℝ)) : 0 ≤ M.gaugeSum l := by
  induction l with
  | nil => simp [gaugeSum]
  | cons a l ih => exact add_nonneg (M.gauge_nonneg a) ih

theorem gaugeSum_cons (a : M.Point ℝ) (l : List (M.Point ℝ)) :
    M.gaugeSum (a::l) = M.gauge a+M.gaugeSum l := rfl

theorem coord_le_gauge_of_small {a : M.Point ℝ} (ha : M.gauge a ≤ 1) (i : M.Index) :
    |a.coord i| ≤ M.gauge a :=
  ((M.gauge_le_iff a (M.gauge_nonneg a)).mp le_rfl i).trans <|
    (pow_le_pow_of_le_one (M.gauge_nonneg a) ha (M.positive i)).trans_eq (pow_one _)

theorem coord_prod_small_total (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : List (M.Point ℝ), M.gaugeSum l ≤ 1 →
      ∀ i, M.weight i ≤ n → |l.prod.coord i| ≤ C := by
  classical
  letI := M.finiteIndex
  induction n with
  | zero =>
    exact ⟨1,le_rfl,fun _ _ i hi => False.elim ((M.positive i).not_ge hi)⟩
  | succ n ih =>
    obtain ⟨C,hC,hprev⟩ := ih
    let F := 1+∑ i : M.Index, M.prefixCorrectionCost C i
    have hF : 1 ≤ F := by
      unfold F
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => M.prefixCorrectionCost_nonneg (zero_le_one.trans hC) _)
    refine ⟨max C F,hC.trans (le_max_left _ _),fun l hl i hi => ?_⟩
    by_cases hb : M.weight i ≤ n
    · exact (hprev l hl i hb).trans (le_max_left _ _)
    have hweight : M.weight i = n+1 := by omega
    have hlocal : 1+M.prefixCorrectionCost C i ≤ F :=
      add_le_add le_rfl (single_le_sum (f := M.prefixCorrectionCost C)
        (fun _ _ => M.prefixCorrectionCost_nonneg (zero_le_one.trans hC) _) (mem_univ i))
    have hlin : |l.prod.coord i| ≤ F*M.gaugeSum l := by
      induction l with
      | nil => simp [gaugeSum]; rfl
      | cons a l ih =>
        rw [M.gaugeSum_cons] at hl ⊢
        have ha : M.gauge a ≤ 1 := le_trans (le_add_of_nonneg_right (M.gaugeSum_nonneg l)) hl
        have ht : M.gaugeSum l ≤ 1 := le_trans (le_add_of_nonneg_left (M.gauge_nonneg a)) hl
        have hc := M.correction_bound_small_left i (M.gauge_nonneg a) ha hC
          (M.coord_le_gauge_of_small ha) (fun j hj => hprev l ht j (by omega))
        change |a.coord i+l.prod.coord i+
          (M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a.coord l.prod.coord)| ≤ _
        calc
          _ ≤ |a.coord i|+|l.prod.coord i|+
              |(M.correction i).eval₂ (Int.castRingHom ℝ) (Sum.elim a.coord l.prod.coord)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ M.gauge a+F*M.gaugeSum l+M.prefixCorrectionCost C i*M.gauge a :=
            add_le_add (add_le_add (M.coord_le_gauge_of_small ha i) (ih ht)) hc
          _ = (1+M.prefixCorrectionCost C i)*M.gauge a+F*M.gaugeSum l := by ring
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right hlocal (M.gauge_nonneg a)) le_rfl
    exact (hlin.trans (mul_le_of_le_one_right (zero_le_one.trans hF) hl)).trans (le_max_right _ _)

theorem prod_eq_one_of_gaugeSum_zero {l : List (M.Point ℝ)} (h : M.gaugeSum l = 0) :
    l.prod = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [M.gaugeSum_cons] at h
    have ha : M.gauge a = 0 := by linarith [M.gauge_nonneg a,M.gaugeSum_nonneg l]
    rw [List.prod_cons,(M.gauge_eq_zero_iff a).mp ha,ih (by linarith),mul_one]

theorem gauge_product_sum :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : List (M.Point ℝ), M.gauge l.prod ≤ C*M.gaugeSum l := by
  obtain ⟨C,hC,hsmall⟩ := M.coord_prod_small_total d
  refine ⟨C,hC,fun l => ?_⟩
  let R := M.gaugeSum l
  by_cases hR : R = 0
  · change M.gauge l.prod ≤ C*R
    rw [M.prod_eq_one_of_gaugeSum_zero hR,(M.gauge_eq_zero_iff 1).mpr rfl,hR,mul_zero]
  have hR₀ : 0 < R := lt_of_le_of_ne (M.gaugeSum_nonneg l) (fun h => hR h.symm)
  let l' := l.map (M.dilationHom R⁻¹)
  have hsum : M.gaugeSum l' = 1 := by
    unfold gaugeSum l'
    rw [List.map_map]
    have he : (M.gauge ∘ M.dilationHom (R⁻¹ : ℝ)) = fun a => R⁻¹*M.gauge a :=
      funext fun a => M.gauge_dilate (inv_pos.mpr hR₀) a
    rw [he,List.sum_map_mul_left]
    exact inv_mul_cancel₀ hR
  have hg : M.gauge l'.prod ≤ C := by
    apply (M.gauge_le_iff _ (zero_le_one.trans hC)).mpr
    intro i
    exact (hsmall l' hsum.le i (M.bound i)).trans (by
      simpa using (pow_le_pow_right₀ hC (M.positive i) : C^1 ≤ C^M.weight i))
  have hprod : l'.prod = M.dilate R⁻¹ l.prod := by
    change l'.prod = M.dilationHom R⁻¹ l.prod
    simpa only [l',Function.comp_id,List.map_id] using List.prod_map_hom l id (M.dilationHom R⁻¹)
  rw [hprod,M.gauge_dilate (inv_pos.mpr hR₀),← div_eq_inv_mul] at hg
  exact (div_le_iff₀ hR₀).mp hg

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped ContDiff NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem contDiff_productCoord (i : M.Index) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : (M.Index → ℝ) × (M.Index → ℝ) =>
      ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord i) := by
  letI := M.finiteIndex
  let U := (M.Index → ℝ) × (M.Index → ℝ)
  have hA (j : M.Index) : ContDiff ℝ ∞ (fun p : U => p.1 j) :=
    (contDiff_apply ℝ (fun _ : M.Index => ℝ) j).comp contDiff_fst
  have hB (j : M.Index) : ContDiff ℝ ∞ (fun p : U => p.2 j) :=
    (contDiff_apply ℝ (fun _ : M.Index => ℝ) j).comp contDiff_snd
  have hC (j : M.Index ⊕ M.Index) : ContDiff ℝ ∞ (fun p : U => Sum.elim p.1 p.2 j) := by
    cases j with
    | inl j => exact hA j
    | inr j => exact hB j
  change ContDiff ℝ ∞ (fun p : U => p.1 i+p.2 i+(M.correction i).eval₂ (Int.castRingHom ℝ)
      (Sum.elim p.1 p.2))
  apply ((hA i).add (hB i)).add
  simp_rw [MvPolynomial.eval₂_eq]
  exact ContDiff.sum fun m _ => contDiff_const.mul (contDiff_prod fun j _ => (hC j).pow (m j))

theorem realRightTranslation_lipschitz (R : ℝ) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ g : M.Point ℝ, ‖g.coord‖ ≤ R →
      LipschitzOnWith K (M.realRightTranslation g) (Metric.closedBall 0 R) := by
  letI := M.finiteIndex
  let U := (M.Index → ℝ) × (M.Index → ℝ)
  let F (p : U) := ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  have hF : ContDiff ℝ ∞ F := contDiff_pi.mpr (M.contDiff_productCoord)
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall (0 : U) R)
    (isCompact_closedBall (0 : U) R)
  refine ⟨K,fun g hg => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hX (z : M.Index → ℝ) (hz : z ∈ Metric.closedBall 0 R) : (z,g.coord) ∈ Metric.closedBall (0 : U) R := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ((mem_closedBall_zero_iff.mp hz)) hg
  have h := hK.dist_le_mul (x,g.coord) (hX x hx) (y,g.coord) (hX y hy)
  change dist (M.realRightTranslation g x) (M.realRightTranslation g y) ≤ (K : ℝ)*dist (x,g.coord) (y,g.coord) at h
  simpa [Prod.dist_eq,dist_self] using h

theorem weightedDilation_contraction {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    letI := M.finiteIndex
    ∀ x y : M.Index → ℝ, ‖M.weightedDilation r x-M.weightedDilation r y‖ ≤ r*‖x-y‖ := by
  letI := M.finiteIndex
  intro x y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖r^M.weight i*x i-r^M.weight i*y i‖ ≤ _
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul (by simpa using pow_le_pow_of_le_one hr hr₁ (M.positive i))
    (norm_le_pi_norm (x-y) i) (norm_nonneg _) hr

theorem scaledChart_transition_identity {t s : ℝ} (hs : s ≠ 0) (x g h : M.Point ℝ) :
    M.dilate s⁻¹ (M.dilate t x*g*h⁻¹) =
      M.dilate (t/s) x*M.dilate s⁻¹ (g*h⁻¹) := by
  rw [mul_assoc,show M.dilate s⁻¹ (M.dilate t x*(g*h⁻¹)) =
    M.dilate s⁻¹ (M.dilate t x)*M.dilate s⁻¹ (g*h⁻¹) from map_mul (M.dilationHom s⁻¹) _ _,
    M.dilate_comp,div_eq_inv_mul]

theorem chartTransition {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ L ≥ 0, ∀ {t s : ℝ}, 0 < t → t ≤ s → ∀ g h x₀ y₀ : M.Point ℝ,
      ‖x₀.coord‖ ≤ R → ‖y₀.coord‖ ≤ R → M.dilate t x₀*g = M.dilate s y₀*h →
      ∀ x y : M.Index → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖M.realRightTranslation (M.dilate s⁻¹ (g*h⁻¹)) (M.weightedDilation (t/s) x) -
          M.realRightTranslation (M.dilate s⁻¹ (g*h⁻¹)) (M.weightedDilation (t/s) y)‖ ≤ L*(t/s)*‖x-y‖ := by
  letI := M.finiteIndex
  let A := M.gaugeConstant*(R+R)
  have hG : 0 ≤ M.gaugeConstant := zero_le_one.trans M.one_le_gaugeConstant
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant (by linarith)
  let B := max R (A^d)
  obtain ⟨L,hL⟩ := M.realRightTranslation_lipschitz B
  refine ⟨L,NNReal.coe_nonneg _,?_⟩
  intro t s ht hts g h x₀ y₀ hx₀ hy₀ hMeet x y hx hy
  have hs : 0 < s := ht.trans_le hts
  let r := t/s
  let u := M.dilate s⁻¹ (g*h⁻¹)
  have hr : 0 ≤ r := (div_pos ht hs).le
  have hr₁ : r ≤ 1 := (div_le_one hs).mpr hts
  have hU : M.dilate r x₀*u = y₀ := by
    rw [← M.scaledChart_transition_identity hs.ne',hMeet,mul_inv_cancel_right,
      M.dilate_comp,inv_mul_cancel₀ hs.ne',M.dilate_one]
  have hU' : u = (M.dilate r x₀)⁻¹*y₀ := by rw [← hU,inv_mul_cancel_left]
  have hGauge (p : M.Point ℝ) (hp : ‖p.coord‖ ≤ R) : M.gauge p ≤ R := by
    apply (M.gauge_le_iff _ (zero_le_one.trans hR)).mpr
    intro i
    exact ((norm_le_pi_norm p.coord i).trans hp).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hR (M.positive i))
  have hu : M.gauge u ≤ A := by
    rw [hU']
    refine (M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (hGauge y₀ hy₀)) hG)
    rw [M.gauge_inv,M.gauge_dilate (div_pos ht hs)]
    exact (mul_le_of_le_one_left (M.gauge_nonneg x₀) hr₁).trans (hGauge x₀ hx₀)
  have huB : ‖u.coord‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (hR.trans (le_max_left _ _)))).mpr
    intro i
    exact (((M.gauge_le_iff _ (zero_le_one.trans hA)).mp hu i).trans
      (pow_le_pow_right₀ hA (M.bound i))).trans (le_max_right _ _)
  have hB (z : M.Index → ℝ) (hz : ‖z‖ ≤ R) : M.weightedDilation r z ∈ Metric.closedBall 0 B := by
    rw [mem_closedBall_zero_iff]
    have he : M.weightedDilation r 0 = 0 := by ext i; simp [weightedDilation]
    have hb := M.weightedDilation_contraction hr hr₁ z 0
    rw [he,sub_zero,sub_zero] at hb
    exact (hb.trans (mul_le_of_le_one_left (norm_nonneg z) hr₁)).trans (hz.trans (le_max_left _ _))
  have hb := (hL u huB).dist_le_mul _ (hB x hx) _ (hB y hy)
  simp only [dist_eq_norm] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (M.weightedDilation_contraction hr hr₁ x y)
    (NNReal.coe_nonneg _)).trans_eq (by unfold r; ring))

end NilpotentActions.GradedModel
end

noncomputable section
open scoped ContDiff NNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 900000 in
theorem contDiff_mulCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → M.Index → ℝ) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ (fun x => ((⟨f x⟩ : M.Point ℝ)*(⟨g x⟩ : M.Point ℝ)).coord) := by
  letI := M.finiteIndex
  intro hf hg
  have h := contDiff_pi.mpr (M.contDiff_productCoord)
  exact h.comp (hf.prodMk hg)

theorem contDiff_axisCoord (i : M.Index) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun x : ℝ => (M.coordinateAxis i x).coord) := by
  letI := M.finiteIndex
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    have he : (fun x : ℝ => (M.coordinateAxis i x).coord i) = id := by
      funext x
      simp [coordinateAxis]
    rw [he]
    exact contDiff_id
  · simpa [coordinateAxis,h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))

abbrev RowChartSpace := ℝ × ℝ × (M.Index → ℝ)

def rowChartToGroup (yx : Bool) (β : ℝ) (X : M.RowChartSpace) : M.Index → ℝ :=
  (if yx then (M.yAxis (-X.1-X.2.1-β)*M.xAxis X.1)* (⟨X.2.2⟩ : M.Point ℝ)
    else (M.xAxis (-X.1-X.2.1-β)*M.yAxis X.1)* (⟨X.2.2⟩ : M.Point ℝ)).coord

def groupToRowChart (yx : Bool) (β : ℝ) (g : M.Index → ℝ) : M.RowChartSpace :=
  let x := g M.xIndex
  let y := g M.yIndex
  (if yx then x else y, -x-y-β,
    (if yx then (M.xAxis (-x)*M.yAxis (-y))*(⟨g⟩ : M.Point ℝ)
      else (M.yAxis (-y)*M.xAxis (-x))*(⟨g⟩ : M.Point ℝ)).coord)

theorem contDiff_rowChartToGroup (yx : Bool) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : ℝ × M.RowChartSpace => M.rowChartToGroup yx p.1 p.2) := by
  letI := M.finiteIndex
  let E := ℝ × M.RowChartSpace
  have hx : ContDiff ℝ ∞ (fun p : E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ ∞ (fun p : E => p.2.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hβ : ContDiff ℝ ∞ (fun p : E => p.1) := contDiff_fst
  have hOpp : ContDiff ℝ ∞ (fun p : E => -p.2.1-p.2.2.1-p.1) := (hx.neg.sub hz).sub hβ
  have hv : ContDiff ℝ ∞ (fun p : E => p.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  cases yx
  · exact M.contDiff_mulCoordinates _ _ (M.contDiff_mulCoordinates _ _
      ((M.contDiff_axisCoord M.xIndex).comp hOpp) ((M.contDiff_axisCoord M.yIndex).comp hx)) hv
  · exact M.contDiff_mulCoordinates _ _ (M.contDiff_mulCoordinates _ _
      ((M.contDiff_axisCoord M.yIndex).comp hOpp) ((M.contDiff_axisCoord M.xIndex).comp hx)) hv

theorem contDiff_groupToRowChart (yx : Bool) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun p : ℝ × (M.Index → ℝ) => M.groupToRowChart yx p.1 p.2) := by
  letI := M.finiteIndex
  let E := ℝ × (M.Index → ℝ)
  have hx : ContDiff ℝ ∞ (fun p : E => p.2 M.xIndex) :=
    (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.xIndex).comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun p : E => p.2 M.yIndex) :=
    (contDiff_apply ℝ (fun _ : M.Index => ℝ) M.yIndex).comp contDiff_snd
  have hβ : ContDiff ℝ ∞ (fun p : E => p.1) := contDiff_fst
  have hz : ContDiff ℝ ∞ (fun p : E => -p.2 M.xIndex-p.2 M.yIndex-p.1) := (hx.neg.sub hy).sub hβ
  have hX := (M.contDiff_axisCoord M.xIndex).comp hx.neg
  have hY := (M.contDiff_axisCoord M.yIndex).comp hy.neg
  cases yx
  · exact hy.prodMk (hz.prodMk (M.contDiff_mulCoordinates _ _
      (M.contDiff_mulCoordinates _ _ hY hX) contDiff_snd))
  · exact hx.prodMk (hz.prodMk (M.contDiff_mulCoordinates _ _
      (M.contDiff_mulCoordinates _ _ hX hY) contDiff_snd))

theorem sections_lipschitz_on_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ β : ℝ, |β| ≤ R → LipschitzOnWith K (fun x => f (β,x)) (Metric.closedBall 0 R) := by
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : ℝ × E) R) (isCompact_closedBall (0 : ℝ × E) R)
  refine ⟨K,fun β hβ => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hB (z : E) (hz : z ∈ Metric.closedBall 0 R) : (β,z) ∈ Metric.closedBall (0 : ℝ × E) R := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le hβ (mem_closedBall_zero_iff.mp hz)
  have h := hK.dist_le_mul (β,x) (hB x hx) (β,y) (hB y hy)
  simpa [Prod.dist_eq,dist_self] using h

theorem rowChart_lipschitz (yx : Bool) (R : ℝ) :
    letI := M.finiteIndex
    ∃ L₁ L₂ : ℝ≥0, ∀ β : ℝ, |β| ≤ R →
      LipschitzOnWith L₁ (M.rowChartToGroup yx β) (Metric.closedBall 0 R) ∧
      LipschitzOnWith L₂ (M.groupToRowChart yx β) (Metric.closedBall 0 R) := by
  letI := M.finiteIndex
  obtain ⟨L₁,h₁⟩ := sections_lipschitz_on_closedBall _ (M.contDiff_rowChartToGroup yx) R
  obtain ⟨L₂,h₂⟩ := sections_lipschitz_on_closedBall _ (M.contDiff_groupToRowChart yx) R
  exact ⟨L₁,L₂,fun β hβ => ⟨h₁ β hβ,h₂ β hβ⟩⟩

theorem gaugeDist_leftX (x : ℝ) (g : M.Point ℝ) : M.gaugeDist (M.xAxis x*g) g = |x| := by
  rw [gaugeDist,mul_inv_cancel_right,M.gauge_coordinateAxis _ M.xWeight]

theorem gaugeDist_leftY (y : ℝ) (g : M.Point ℝ) : M.gaugeDist (M.yAxis y*g) g = |y| := by
  rw [gaugeDist,mul_inv_cancel_right,M.gauge_coordinateAxis _ M.yWeight]

theorem rowChartTransition (yx₁ yx₂ : Bool) {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ L ≥ 0, ∀ {t s β₁ β₂ : ℝ}, 0 < t → t ≤ s → |β₁| ≤ R → |β₂| ≤ R →
      ∀ g h x₀ y₀ : M.Point ℝ,
      ‖x₀.coord‖ ≤ R → ‖y₀.coord‖ ≤ R → M.dilate t x₀*g = M.dilate s y₀*h →
      let P (x : M.RowChartSpace) := M.rowChartToGroup yx₁ β₁ x
      let T (x : M.RowChartSpace) := M.realRightTranslation (M.dilate s⁻¹ (g*h⁻¹))
        (M.weightedDilation (t/s) (P x))
      ∀ x y : M.RowChartSpace, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖P x‖ ≤ R → ‖P y‖ ≤ R →
        ‖T x‖ ≤ R → ‖T y‖ ≤ R →
        ‖M.groupToRowChart yx₂ β₂ (T x)-M.groupToRowChart yx₂ β₂ (T y)‖ ≤ L*(t/s)*‖x-y‖ := by
  letI := M.finiteIndex
  obtain ⟨L₁,_,h₁⟩ := M.rowChart_lipschitz yx₁ R
  obtain ⟨_,L₂,h₂⟩ := M.rowChart_lipschitz yx₂ R
  obtain ⟨L,hL,hTr⟩ := M.chartTransition hR
  refine ⟨(L₁ : ℝ)*L*(L₂ : ℝ),by positivity,?_⟩
  intro t s β₁ β₂ ht hts hb₁ hb₂ g h x₀ y₀ hx₀ hy₀ hMeet P T x y hx hy hPx hPy hTx hTy
  have h₁' := (h₁ β₁ hb₁).1.dist_le_mul x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy)
  have h₂' := (h₂ β₂ hb₂).2.dist_le_mul (T x) (mem_closedBall_zero_iff.mpr hTx) (T y) (mem_closedBall_zero_iff.mpr hTy)
  simp only [dist_eq_norm] at h₁' h₂'
  have ht' := hTr ht hts g h x₀ y₀ hx₀ hy₀ hMeet (P x) (P y) hPx hPy
  have hr : 0 ≤ t/s := (div_pos ht (ht.trans_le hts)).le
  calc
    _ ≤ (L₂ : ℝ)*‖T x-T y‖ := h₂'
    _ ≤ (L₂ : ℝ)*(L*(t/s)*‖P x-P y‖) := mul_le_mul_of_nonneg_left ht' (NNReal.coe_nonneg _)
    _ ≤ (L₂ : ℝ)*(L*(t/s)*((L₁ : ℝ)*‖x-y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁' (mul_nonneg hL hr)) (NNReal.coe_nonneg _)
    _ = _ := by ring

end NilpotentActions.GradedModel
end
