module

public import Nilpotent.Averages.Splines

/-!
# Discretization
-/

@[expose] public section

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Convolution Interval
namespace NilpotentActions

def signSample (d t i : ℕ) : ℝ := realDyadicSign d ((i : ℝ)/t)

theorem dilationDensity_sign_sum (d : ℕ) {t : ℕ} (ht : 0 < t) (hd : 2^d ∣ t) :
    dilationDensity t (realDyadicSign d) = fun x =>
      ∑ i : Fin t, ((t : ℝ)⁻¹*signSample d t i.val)*box 1 (x-i.val) := by
  classical
  funext x
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hx (i : Fin t) : x-i.val ∈ Ico (0 : ℝ) 1 ↔ x ∈ Ico (i.val : ℝ) ((i.val : ℝ)+1) := by
    simp only [Set.mem_Ico]
    constructor <;> rintro ⟨h₀,h₁⟩ <;> exact ⟨by linarith,by linarith⟩
  by_cases hxt : x ∈ Ico (0 : ℝ) (t : ℝ)
  · let n := ⌊x⌋₊
    have hn : n < t := (Nat.floor_lt hxt.1).mpr hxt.2
    let i : Fin t := ⟨n,hn⟩
    have hi : x ∈ Ico (i.val : ℝ) ((i.val : ℝ)+1) := ⟨Nat.floor_le hxt.1, Nat.lt_floor_add_one x⟩
    have hcell : x/(t : ℝ) ∈ Ico ((i.val : ℝ)/t) (((i.val : ℝ)+1)/t) :=
      ⟨div_le_div_of_nonneg_right hi.1 htr.le, div_lt_div_of_pos_right hi.2 htr⟩
    rw [sum_eq_single i]
    · have hs : realDyadicSign d (x/(t : ℝ)) = signSample d t i.val := by
        exact_mod_cast ((realDyadicSign_constant_on_cell ht i.isLt hd hcell).trans
          (realDyadicSign_sample ht i.isLt).symm)
      simp [dilationDensity,hs,box, (hx i).mpr hi]
    · intro j _ hji
      have hnot : x-i.val ∈ Ico (0 : ℝ) 1 := (hx i).mpr hi
      have hz : x-j.val ∉ Ico (0 : ℝ) 1 := by
        intro hj
        have h₁ := (hx j).mp hj
        rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with h | h
        · have hcast : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (hcast.trans hi.1)) h₁.2
        · have hcast : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (hcast.trans h₁.1)) hi.2
      simp [box,hz]
    · simp
  · have hz : x/(t : ℝ) ∉ Ico (0 : ℝ) 1 := by
      intro h
      exact hxt ⟨by simpa using (le_div_iff₀ htr).mp h.1, (div_lt_one htr).mp h.2⟩
    rw [dilationDensity, realDyadicSign, ite_eq_right hz, mul_zero, eq_comm]
    apply sum_eq_zero
    intro i _
    have hnot : x-i.val ∉ Ico (0 : ℝ) 1 := by
      intro hi
      have hi' := (hx i).mp hi
      have hh : (i.val : ℝ)+1 ≤ t := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      exact hxt ⟨(Nat.cast_nonneg _).trans hi'.1,hi'.2.trans_le hh⟩
    simp [box,hnot]

def translatedSum {ι : Type*} [Fintype ι] (c s : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * f (x-s i)

theorem convolution_translatedSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a u : ι → ℝ) (b v : κ → ℝ) {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    translatedSum a u f ⋆ translatedSum b v g =
      translatedSum (fun p : ι × κ => a p.1*b p.2) (fun p => u p.1+v p.2) (f ⋆ g) := by
  funext x
  classical
  have hi (i : ι) (j : κ) :
      Integrable (fun t => (a i*f (t-u i))*(b j*g (x-t-v j))) volume := by
    have hs := hg.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) (x-v j))
    have h := (hf.comp_sub_right (u i)).mul_bdd hs (Eventually.of_forall fun t => hM (x-v j-t))
    refine (h.const_mul (a i*b j)).congr (Eventually.of_forall fun t => ?_)
    change (a i*b j)*(f (t-u i)*g (x-v j-t)) = _
    rw [show x-v j-t = x-t-v j by ring]
    ring
  change (∫ t, (∑ i, a i*f (t-u i))*(∑ j, b j*g (x-t-v j))) = _
  simp_rw [sum_mul, mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ fun j _ => hi _ j]
  rw [translatedSum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t => (a i*f (t-u i))*(b j*g (x-t-v j))) (u i)
  rw [← h]
  change (∫ t, (a i*f (t+u i-u i))*(b j*g (x-(t+u i)-v j))) =
    (a i*b j)*∫ t, f t*g (x-(u i+v j)-t)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change (a i*f (t+u i-u i))*(b j*g (x-(t+u i)-v j)) = (a i*b j)*(f t*g (x-(u i+v j)-t))
    rw [add_sub_cancel_right, show x-(t+u i)-v j = x-(u i+v j)-t by ring]
    ring

def tripleUnitBox : ℝ → ℝ := box 1 ⋆ (box 1 ⋆ box 1)

def gridCoefficient (rho : ℝ → ℝ) (t : ℕ) (w : ℤ) : ℝ :=
  (t : ℝ)*binIntegral (tripleUnitBox ⋆ dilationDensity t rho) w

private theorem translatedSum_convolution_right {ι : Type*} [Fintype ι] (a u : ι → ℝ)
    {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) : translatedSum a u f ⋆ g = translatedSum a u (f ⋆ g) := by
  have h := convolution_translatedSum a u (fun _ : Unit => 1) (fun _ : Unit => 0) hf hg hM
  have he : translatedSum (fun _ : Unit => 1) (fun _ : Unit => 0) g = g := by funext x; simp [translatedSum]
  rw [he] at h
  rw [h]
  funext x
  simp [translatedSum,Fintype.sum_prod_type]

private theorem box_one_norm_le (x : ℝ) : ‖box 1 x‖ ≤ 1 := by
  by_cases h : x ∈ Ico (0 : ℝ) 1 <;> simp [box,h]

private theorem box_box_norm_le (x : ℝ) : ‖(box 1 ⋆ box 1) x‖ ≤ 1 := by
  have h := convolution_bounded_by_integral (integrable_box 1) (integrable_box 1).aestronglyMeasurable box_one_norm_le x
  have hnorm : ∫ t, ‖box 1 t‖ = 1 := by
    have he (t : ℝ) : ‖box 1 t‖ = box 1 t := by by_cases h : t ∈ Ico (0 : ℝ) 1 <;> simp [box,h]
    simpa only [he] using integral_box (a := 1) zero_le_one
  rw [hnorm,mul_one] at h
  exact h

theorem dilationDensity_splineSign_sum (d : ℕ) {t : ℕ} (ht : 0 < t) (hd : 2^d ∣ t) (h₂ : 2 ∣ t) :
    dilationDensity t (splineSign d) =
      translatedSum (fun p : Fin t × Fin t × Fin t =>
        ((t : ℝ)⁻¹*signSample 1 t p.1.val)*
          (((t : ℝ)⁻¹*signSample 1 t p.2.1.val)*((t : ℝ)⁻¹*signSample d t p.2.2.val)))
        (fun p => (p.1.val : ℝ)+(p.2.1.val+p.2.2.val)) tripleUnitBox := by
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  rw [splineSign, dilationDensity_convolution htr, dilationDensity_convolution htr,
    dilationDensity_sign_sum 1 ht (by simpa using h₂), dilationDensity_sign_sum d ht hd]
  change translatedSum _ _ (box 1) ⋆ (translatedSum _ _ (box 1) ⋆ translatedSum _ _ (box 1)) = _
  rw [convolution_translatedSum _ _ _ _ (integrable_box 1) (integrable_box 1).aestronglyMeasurable box_one_norm_le,
    convolution_translatedSum _ _ _ _ (integrable_box 1)
      ((integrable_box 1).integrable_convolution _ (integrable_box 1)).aestronglyMeasurable box_box_norm_le]
  rfl

private theorem integrable_tripleUnitBox : Integrable tripleUnitBox volume :=
  (integrable_box 1).integrable_convolution _ ((integrable_box 1).integrable_convolution _ (integrable_box 1))

theorem binIntegral_translate (f : ℝ → ℝ) (a w : ℤ) :
    binIntegral (fun x => f (x-a)) w = binIntegral f (w-a) := by
  simp only [binIntegral, unitBin, integral_Ico_eq_integral_Ioc, Int.cast_sub]
  rw [← intervalIntegral.integral_of_le (show (w : ℝ) ≤ w+1 by linarith),
    ← intervalIntegral.integral_of_le (show (w : ℝ)-(a : ℝ) ≤ w-a+1 by linarith),
    intervalIntegral.integral_comp_sub_right]
  rw [show (w : ℝ)+1-a = w-a+1 by ring]

private theorem binIntegral_translatedSum {ι : Type*} [Fintype ι] (c : ι → ℝ) (s : ι → ℤ)
    {f : ℝ → ℝ} (hf : Integrable f volume) (w : ℤ) :
    binIntegral (translatedSum c (fun i => (s i : ℝ)) f) w = ∑ i, c i*binIntegral f (w-s i) := by
  change (∫ x in unitBin w, ∑ i, c i*f (x-(s i : ℝ))) = _
  rw [integral_finsetSum _ fun i _ => ((hf.comp_sub_right (s i : ℝ)).const_mul (c i)).integrableOn]
  simp_rw [integral_const_mul]
  change (∑ i, c i*binIntegral (fun x => f (x-(s i : ℝ))) w) = _
  simp_rw [binIntegral_translate]

/-- Averaging the dilated sign convolution over a unit bin contributes the fourth factor of the scale. -/
theorem gridKernel (d : ℕ) {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hd : 2^d ∣ t) (h₂ : 2 ∣ t)
    (L : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y)))
    (hfi : Integrable f volume) {M : ℝ}
    (hrhoi : Integrable (splinePrimitive d m L) volume) (hb : ∀ x, ‖splinePrimitive d m L x‖ ≤ M) (w : ℤ) :
    binIntegral (dilationDensity (((m+1 : ℕ) : ℝ)*t) f) w -
      binIntegral (dilationDensity ((m : ℝ)*t) f) w =
      (t : ℝ)⁻¹^4 * ∑ p : Fin t × Fin t × Fin t,
        signSample 1 t p.1.val * signSample 1 t p.2.1.val * signSample d t p.2.2.val *
          gridCoefficient (splinePrimitive d m L) t
            (w-((p.1.val : ℤ)+p.2.1.val+p.2.2.val)) := by
  let rho := splinePrimitive d m L
  let g := dilationDensity t rho
  let P := Fin t × Fin t × Fin t
  let s (p : P) : ℤ := (p.1.val : ℤ)+p.2.1.val+p.2.2.val
  let a (p : P) : ℝ := ((t : ℝ)⁻¹*signSample 1 t p.1.val)*
    (((t : ℝ)⁻¹*signSample 1 t p.2.1.val)*((t : ℝ)⁻¹*signSample d t p.2.2.val))
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hi : Integrable g volume := integrable_dilationDensity hrhoi htr.ne'
  have hgi (x : ℝ) : ‖g x‖ ≤ (t : ℝ)⁻¹*M := by
    change ‖(t : ℝ)⁻¹*rho (x/t)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr htr.le)]
    exact mul_le_mul_of_nonneg_left (hb _) (inv_nonneg.mpr htr.le)
  have hformula : dilationDensity t (splineSign d) ⋆ g =
      translatedSum a (fun p => (s p : ℝ)) (tripleUnitBox ⋆ g) := by
    rw [dilationDensity_splineSign_sum d ht hd h₂, translatedSum_convolution_right _ _ integrable_tripleUnitBox
      hi.aestronglyMeasurable hgi]
    congr 1
    funext p
    simp only [s,Int.cast_add,Int.cast_natCast]
    ring
  have hFi : Integrable (dilationDensity (((m+1 : ℕ) : ℝ)*t) f) volume := integrable_dilationDensity hfi (by positivity)
  have hFj : Integrable (dilationDensity ((m : ℝ)*t) f) volume := integrable_dilationDensity hfi (by positivity)
  have hbin : binIntegral (dilationDensity (((m+1 : ℕ) : ℝ)*t) f) w -
      binIntegral (dilationDensity ((m : ℝ)*t) f) w = binIntegral (dilationDensity t (splineSign d) ⋆ g) w := by
    rw [← splineDifferences d hm htr L hf]
    exact (integral_sub hFi.integrableOn hFj.integrableOn).symm
  rw [hbin,hformula,binIntegral_translatedSum _ _ (integrable_tripleUnitBox.integrable_convolution _ hi),mul_sum]
  apply sum_congr rfl
  intro p _
  dsimp [a,s,gridCoefficient,g,rho]
  field_simp

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Convolution
namespace NilpotentActions

theorem tripleUnitBox_nonneg (x : ℝ) : 0 ≤ tripleUnitBox x := boxChain_nonneg 1 [1,1] x

theorem tripleUnitBox_integral : ∫ x, tripleUnitBox x = 1 := by
  change (∫ x, boxChain 1 [1,1] x) = 1
  rw [integral_boxChain (by norm_num) _ (by intro a ha; simp at ha; simp [ha])]
  norm_num

theorem tripleUnitBox_eq_zero_outside (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 3) : tripleUnitBox x = 0 := by
  change boxChain 1 [1,1] x = 0
  apply boxChain_eq_zero_outside _ (by intro a ha; simp at ha; simp [ha])
  norm_num at *
  exact hx

theorem norm_gridCoefficient_le {rho : ℝ → ℝ} {M : ℝ} (hrho : Integrable rho volume)
    (hb : ∀ x, ‖rho x‖ ≤ M) {t : ℕ} (ht : 0 < t) (w : ℤ) : ‖gridCoefficient rho t w‖ ≤ M := by
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hi : Integrable tripleUnitBox volume := integrable_boxChain 1 [1,1]
  have hd : AEStronglyMeasurable (dilationDensity t rho) volume :=
    (integrable_dilationDensity hrho htr.ne').aestronglyMeasurable
  have hbd (x : ℝ) : ‖dilationDensity t rho x‖ ≤ (t : ℝ)⁻¹*M := by
    rw [dilationDensity, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr htr.le)]
    exact mul_le_mul_of_nonneg_left (hb _) (inv_nonneg.mpr htr.le)
  have hnorm : ∫ x, ‖tripleUnitBox x‖ = 1 := by
    simpa only [Real.norm_of_nonneg (tripleUnitBox_nonneg _)] using tripleUnitBox_integral
  have h (x : ℝ) := convolution_bounded_by_integral hi hd hbd x
  simp only [hnorm,mul_one] at h
  have hv : volume (unitBin w) = 1 := by
    rw [unitBin, Real.volume_Ico, show (w : ℝ)+1-w = 1 by ring, ENNReal.ofReal_one]
  have hv' : volume (unitBin w) < ⊤ := by rw [hv]; exact ENNReal.one_lt_top
  have hu := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) hv' (fun x _ => h x)
  rw [Measure.real,hv,ENNReal.toReal_one,mul_one] at hu
  rw [gridCoefficient,norm_mul,Real.norm_of_nonneg htr.le]
  exact (mul_le_mul_of_nonneg_left hu htr.le).trans_eq (by rw [← mul_assoc,mul_inv_cancel₀ htr.ne',one_mul])

theorem gridCoefficient_eq_zero_of_support {rho : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hrho : ∀ x ∉ Icc (-A) A, rho x = 0) {t : ℕ} (ht : 0 < t) {w : ℤ}
    (hw : (w : ℝ) < -(A+4)*t ∨ (A+4)*t < (w : ℝ)) : gridCoefficient rho t w = 0 := by
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hscaled (x : ℝ) (hx : x ∉ Icc (-A*(t : ℝ)) (A*t)) : dilationDensity t rho x = 0 := by
    rw [dilationDensity, hrho _ (fun h => hx ⟨(le_div_iff₀ htr).mp h.1, (div_le_iff₀ htr).mp h.2⟩), mul_zero]
  have hconv (x : ℝ) (hx : x ∉ Icc (-A*(t : ℝ)) (3+A*t)) :
      (tripleUnitBox ⋆ dilationDensity t rho) x = 0 := by
    by_contra h
    obtain ⟨u,hu,v,hv,rfl⟩ := support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ) h
    have hu' : u ∈ Icc (-A*(t : ℝ)) (A*t) := by_contra fun hn => hu (hscaled _ hn)
    have hv' : v ∈ Icc (0 : ℝ) 3 := by_contra fun hn => hv (tripleUnitBox_eq_zero_outside _ hn)
    exact hx ⟨by linarith [hu'.1,hv'.1],by linarith [hu'.2,hv'.2]⟩
  unfold gridCoefficient binIntegral
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro x hx
  apply hconv
  intro hx'
  rcases hw with h | h
  · nlinarith [hx.2,hx'.1]
  · nlinarith [hx.1,hx'.2]

/-- The compact primitive supplies coefficients with a bound independent of the dilation scale. -/
theorem gridSupport {rho : ℝ → ℝ} {A M : ℝ} (hA : 0 ≤ A)
    (hrho : Integrable rho volume) (hs : ∀ x ∉ Icc (-A) A, rho x = 0)
    (hb : ∀ x, ‖rho x‖ ≤ M) :
    ∀ t : ℕ, 0 < t → ∀ w : ℤ, ‖gridCoefficient rho t w‖ ≤ M ∧
      ((A+4)*t < |(w : ℝ)| → gridCoefficient rho t w = 0) := by
  intro t ht w
  refine ⟨norm_gridCoefficient_le hrho hb ht w, fun h => ?_⟩
  apply gridCoefficient_eq_zero_of_support hA hs ht
  rcases lt_abs.mp h with h | h
  · exact Or.inr h
  · exact Or.inl (by linarith)

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

def uniformOffset {t : ℕ} (ht : 0 < t) (x gamma : ℤ) : Fin t :=
  ⟨((x-gamma) % (t : ℤ)).toNat, by
    have h : 0 < (t : ℤ) := by exact_mod_cast ht
    have h₁ := Int.emod_nonneg (x-gamma) h.ne'
    have h₂ := Int.emod_lt_of_pos (x-gamma) h
    omega⟩

theorem coe_uniformOffset {t : ℕ} (ht : 0 < t) (x gamma : ℤ) :
    ((uniformOffset ht x gamma).val : ℤ) = (x-gamma)%(t : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast ht.ne'))

def offsetPermutation {t : ℕ} (ht : 0 < t) (x : ℤ) : Fin t ≃ Fin t :=
  Function.Involutive.toPerm (fun r : Fin t => uniformOffset ht x r.val) (by
    intro r
    apply Fin.ext
    change (uniformOffset ht x ↑(uniformOffset ht x ↑r.val).val).val = r.val
    apply Int.ofNat_inj.mp
    simp only [coe_uniformOffset]
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, sub_sub_cancel]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.isLt))

private theorem offset_on_block {t k : ℕ} (ht : 0 < t) (x : ℤ) (p : Fin k × Fin t) :
    uniformOffset ht x (finProdFinEquiv p).val = offsetPermutation ht x p.2 := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  change ((uniformOffset ht x ↑(finProdFinEquiv p).val).val : ℤ) = ↑(uniformOffset ht x ↑p.2.val).val
  simp only [coe_uniformOffset]
  change (x-((p.2.val+t*p.1.val : ℕ) : ℤ))%(t : ℤ) = (x-↑p.2.val)%(t : ℤ)
  push_cast
  rw [show x-(↑p.2.val+(t : ℤ)*↑p.1.val) = (x-↑p.2.val)+(-↑p.1.val)*(t : ℤ) by ring,
    Int.add_mul_emod_self_right]

theorem sum_uniformOffsets {A : Type*} [AddCommMonoid A] {t k : ℕ} (ht : 0 < t) (x : ℤ)
    (f : Fin t → A) : ∑ gamma : Fin (k*t), f (uniformOffset ht x gamma.val) = k • ∑ r, f r := by
  classical
  rw [← finProdFinEquiv.sum_comp (fun gamma => f (uniformOffset ht x gamma.val))]
  simp_rw [offset_on_block ht x]
  rw [Fintype.sum_prod_type]
  simp only [(offsetPermutation ht x).sum_comp f, sum_const, card_univ, Fintype.card_fin]

/-- Averaging a modular offset over a whole number of periods gives the uniform average. -/
theorem uniformOffsets {t T : ℕ} (ht : 0 < t) (hT : 0 < T) (hdvd : t ∣ T) (x : ℤ) (f : Fin t → ℂ) :
    (∑ gamma : Fin T, f (uniformOffset ht x gamma.val))/(T : ℂ) = (∑ r, f r)/(t : ℂ) := by
  obtain ⟨k,rfl⟩ := hdvd
  rw [Nat.mul_comm t k] at hT ⊢
  rw [sum_uniformOffsets ht x, nsmul_eq_mul, Nat.cast_mul]
  have hk₀ : k ≠ 0 := by intro h; simp [h] at hT
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast hk₀
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem sum_uniformOffsets_three {A : Type*} [AddCommMonoid A] {t k : ℕ} (ht : 0 < t)
    (x y z : ℤ) (f : Fin t → Fin t → Fin t → A) :
    (∑ i : Fin (k*t), ∑ j : Fin (k*t), ∑ l : Fin (k*t),
      f (uniformOffset ht x i.val) (uniformOffset ht y j.val) (uniformOffset ht z l.val)) =
      k^3 • ∑ i, ∑ j, ∑ l, f i j l := by
  have h₁ (i j : Fin t) := sum_uniformOffsets (A := A) (k := k) ht z (f i j)
  have h₂ (i : Fin t) := sum_uniformOffsets (A := A) (k := k) ht y (fun j => ∑ l, f i j l)
  have h₃ := sum_uniformOffsets (A := A) (k := k) ht x (fun i => ∑ j, ∑ l, f i j l)
  calc
    _ = k • (∑ i : Fin (k*t), ∑ j : Fin (k*t), ∑ l, f (uniformOffset ht x i.val) (uniformOffset ht y j.val) l) := by
      simp_rw [h₁, ← smul_sum]
    _ = k • (k • (∑ i : Fin (k*t), ∑ j, ∑ l, f (uniformOffset ht x i.val) j l)) := by
      congr 1
      simp_rw [h₂, ← smul_sum]
    _ = _ := by rw [h₃, smul_smul, smul_smul, pow_succ, pow_succ, pow_one]

theorem uniformOffsets_three {t T : ℕ} (ht : 0 < t) (hT : 0 < T) (hdvd : t ∣ T)
    (x y z : ℤ) (f : Fin t → Fin t → Fin t → ℂ) :
    (∑ i : Fin T, ∑ j : Fin T, ∑ l : Fin T,
      f (uniformOffset ht x i.val) (uniformOffset ht y j.val) (uniformOffset ht z l.val))/(T : ℂ)^3 =
      (∑ i, ∑ j, ∑ l, f i j l)/(t : ℂ)^3 := by
  obtain ⟨k,rfl⟩ := hdvd
  rw [Nat.mul_comm t k] at hT ⊢
  rw [sum_uniformOffsets_three ht x y z, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  have hk₀ : k ≠ 0 := by intro h; simp [h] at hT
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast hk₀
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

def gridOffsetsTerm {t : ℕ} (d : ℕ) (coefficient : ℤ → ℝ) (w : ℤ)
    (i j l : Fin t) : ℂ :=
  (t : ℂ)⁻¹ * (coefficient (w-i.val-j.val-l.val) : ℂ) * sign d t i.val * sign 1 t j.val * sign 1 t l.val

theorem gridOffsetsTerm_average {d m t T : ℕ} (hm : 0 < m) (ht : 0 < t) (hT : 0 < T)
    (htT : t ∣ T) (hd : 2^d ∣ t) (h₂ : 2 ∣ t) (L : CompactFunctional)
    {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline d (x-y)))
    (hfi : MeasureTheory.Integrable f MeasureTheory.volume) {M : ℝ}
    (hi : MeasureTheory.Integrable (splinePrimitive d m L) MeasureTheory.volume)
    (hb : ∀ x, ‖splinePrimitive d m L x‖ ≤ M) (x y z : ℤ) :
    (∑ i : Fin T, ∑ j : Fin T, ∑ l : Fin T,
      gridOffsetsTerm d (gridCoefficient (splinePrimitive d m L) t) (x+y+z)
        (uniformOffset ht x i.val) (uniformOffset ht y j.val) (uniformOffset ht z l.val))/(T : ℂ)^3 =
      ((binIntegral (dilationDensity (((m+1 : ℕ) : ℝ)*t) f) (x+y+z) -
        binIntegral (dilationDensity ((m : ℝ)*t) f) (x+y+z) : ℝ) : ℂ) := by
  rw [uniformOffsets_three ht hT htT x y z]
  rw [gridKernel d hm ht hd h₂ L hf hfi hi hb]
  let q (p : Fin t × Fin t × Fin t) : ℂ := (signSample 1 t p.1.val : ℂ)*
    (signSample 1 t p.2.1.val : ℂ)*(signSample d t p.2.2.val : ℂ)*
      (gridCoefficient (splinePrimitive d m L) t (x+y+z-((p.1.val : ℤ)+p.2.1.val+p.2.2.val)) : ℂ)
  let e : Fin t × Fin t × Fin t ≃ Fin t × Fin t × Fin t :=
    ⟨fun p => (p.2.1,p.2.2,p.1),fun p => (p.2.2,p.1,p.2.1),fun _ => rfl,fun _ => rfl⟩
  have hsum := e.sum_comp q
  push_cast
  change _ = (t : ℂ)⁻¹^4 * ∑ p, q p
  rw [← hsum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [div_eq_mul_inv, mul_comm _ (↑t ^ 3 : ℂ)⁻¹]
  simp_rw [mul_sum]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [show e (i,j,l) = (j,l,i) by rfl]
  unfold gridOffsetsTerm q
  unfold signSample
  rw [realDyadicSign_sample ht j.isLt, realDyadicSign_sample ht l.isLt, realDyadicSign_sample ht i.isLt]
  rw [show x+y+z-↑i.val-↑j.val-↑l.val = x+y+z-(↑j.val+↑l.val+↑i.val) by ring]
  rw [← inv_pow]
  ring

def gridCover (D : ℕ) (gamma : ℤ) (t : ℕ) : Finset ℤ :=
  (Icc (-(D : ℤ)) (D : ℤ)).image fun x => (x-gamma)/(t : ℤ)

private def coverEmbedding {t : ℕ} (ht : 0 < t) (gamma : ℤ) : (ℤ × Fin t) ↪ ℤ where
  toFun p := gamma+p.1*(t : ℤ)+p.2.val
  inj' := by
    have ht' : 0 < (t : ℤ) := by exact_mod_cast ht
    let e := gridAddress gamma (t : ℤ) ht'
    intro a b h
    let G (p : ℤ × Fin t) : ℤ × Set.Ico (0 : ℤ) (t : ℤ) :=
      (p.1, ⟨p.2.val,Int.natCast_nonneg _,by exact_mod_cast p.2.isLt⟩)
    have he : G a = G b := e.symm.injective h
    refine Prod.ext (congrArg (fun p : ℤ × Set.Ico (0 : ℤ) (t : ℤ) => p.1) he) ?_
    apply Fin.ext
    exact Int.ofNat_inj.mp (congrArg (fun z : ℤ × Set.Ico (0 : ℤ) (t : ℤ) => z.2.val) he)

theorem sum_gridCover {A : Type*} [AddCommMonoid A] (D : ℕ) {t : ℕ} (ht : 0 < t) (gamma : ℤ)
    (F : ℤ → A) (hF : ∀ x : ℤ, ¬ |x| ≤ D → F x = 0) :
    (∑ b ∈ gridCover D gamma t, ∑ i : Fin t, F (gamma+b*(t : ℤ)+i.val)) =
      ∑ x ∈ Icc (-(D : ℤ)) (D : ℤ), F x := by
  classical
  let e := coverEmbedding ht gamma
  let L := (gridCover D gamma t) ×ˢ (univ : Finset (Fin t))
  have hcover : Icc (-(D : ℤ)) (D : ℤ) ⊆ L.map e := by
    intro x hx
    let b := (x-gamma)/(t : ℤ)
    let i := uniformOffset ht x gamma
    refine mem_map.mpr ⟨(b,i),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩,?_⟩
    change gamma+b*(t : ℤ)+(i.val : ℤ) = x
    rw [coe_uniformOffset]
    have hi := Int.emod_add_ediv_mul (x-gamma) (t : ℤ)
    dsimp only [b]
    linarith
  calc
    _ = ∑ p ∈ L, F (e p) := (sum_product ..).symm
    _ = ∑ x ∈ L.map e, F x := (sum_map ..).symm
    _ = _ := (sum_subset hcover (fun x _ hx => hF x (by simpa [mem_Icc, ← abs_le] using hx))).symm

theorem offset_at_gridPoint {t : ℕ} (ht : 0 < t) (gamma b : ℤ) (i : Fin t) :
    uniformOffset ht (gamma+b*(t : ℤ)+i.val) gamma = i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  simp only [coe_uniformOffset]
  rw [show gamma+b*(t : ℤ)+↑i.val-gamma = ↑i.val+b*(t : ℤ) by ring, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)

theorem base_at_gridPoint {t : ℕ} (ht : 0 < t) (gamma b : ℤ) (i : Fin t) :
    (gamma+b*(t : ℤ)+i.val-gamma)/(t : ℤ) = b := by
  have ht' : 0 < (t : ℤ) := by exact_mod_cast ht
  rw [show gamma+b*(t : ℤ)+↑i.val-gamma = ↑i.val+b*(t : ℤ) by ring, Int.add_mul_ediv_right _ _ ht'.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt),zero_add]

def originFormSum {ν : Type} (A : Geometry ν) (D t : ℕ) (gamma : Origins)
    (coefficient : ℤ → ℝ) (P H S : Kernel ν) : ℂ :=
  ∑ a ∈ gridCover D gamma.1 t, ∑ b ∈ gridCover D gamma.2.1 t, ∑ c ∈ gridCover D gamma.2.2 t,
    let x := gamma.1+a*(t : ℤ)
    let y := gamma.2.1+b*(t : ℤ)
    let z := gamma.2.2+c*(t : ℤ)
    (coefficient (x+y+z) : ℂ)*form A D t (x,y,z) P H S

def edgeKernel {ν : Type} (A : Geometry ν) (D : ℕ) (P H S : Kernel ν) (x y z : ℤ) : ℂ :=
  ∑ u ∈ A.vertical D, star (P x z u)*H x y u*S y z (A.shift x y u)

set_option maxHeartbeats 800000 in
theorem originFormSum_eq_pointSum {ν : Type} (A : Geometry ν) (D : ℕ) {t : ℕ} (ht : 0 < t)
    (gamma : Origins) (coefficient : ℤ → ℝ) (P H S : Kernel ν) (hp : InBox A D P) (hh : InBox A D H) :
    originFormSum A D t gamma coefficient P H S =
      ∑ x ∈ Icc (-(D : ℤ)) (D : ℤ), ∑ y ∈ Icc (-(D : ℤ)) (D : ℤ), ∑ z ∈ Icc (-(D : ℤ)) (D : ℤ),
        edgeKernel A D P H S x y z * gridOffsetsTerm A.d coefficient (x+y+z)
          (uniformOffset ht x gamma.1) (uniformOffset ht y gamma.2.1) (uniformOffset ht z gamma.2.2) := by
  let I := Icc (-(D : ℤ)) (D : ℤ)
  let F (x y z : ℤ) := edgeKernel A D P H S x y z * gridOffsetsTerm A.d coefficient (x+y+z)
    (uniformOffset ht x gamma.1) (uniformOffset ht y gamma.2.1) (uniformOffset ht z gamma.2.2)
  have hx (x : ℤ) (h : ¬ |x| ≤ (D : ℤ)) (y z : ℤ) : F x y z = 0 := by
    have he : edgeKernel A D P H S x y z = 0 := by
      apply sum_eq_zero
      intro u _
      have hP : P x z u = 0 := by by_contra hn; exact h ((hp x z u).2 hn).1
      simp [hP]
    simp [F,he]
  have hy (y : ℤ) (h : ¬ |y| ≤ (D : ℤ)) (x z : ℤ) : F x y z = 0 := by
    have he : edgeKernel A D P H S x y z = 0 := by
      apply sum_eq_zero
      intro u _
      have hH : H x y u = 0 := by by_contra hn; exact h ((hh x y u).2 hn).2.1
      simp [hH]
    simp [F,he]
  have hz (z : ℤ) (h : ¬ |z| ≤ (D : ℤ)) (x y : ℤ) : F x y z = 0 := by
    have he : edgeKernel A D P H S x y z = 0 := by
      apply sum_eq_zero
      intro u _
      have hP : P x z u = 0 := by by_contra hn; exact h ((hp x z u).2 hn).2.1
      simp [hP]
    simp [F,he]
  let B := gridCover D gamma.1 t
  let C := gridCover D gamma.2.1 t
  let E := gridCover D gamma.2.2 t
  let X (b : ℤ) (i : Fin t) := gamma.1+b*(t : ℤ)+(i.val : ℤ)
  let Y (c : ℤ) (j : Fin t) := gamma.2.1+c*(t : ℤ)+(j.val : ℤ)
  let Z (e : ℤ) (l : Fin t) := gamma.2.2+e*(t : ℤ)+(l.val : ℤ)
  have hcell (b c e : ℤ) :
      (coefficient (gamma.1+b*(t : ℤ)+(gamma.2.1+c*(t : ℤ))+(gamma.2.2+e*(t : ℤ))) : ℂ)*
        form A D t (gamma.1+b*(t : ℤ),gamma.2.1+c*(t : ℤ),gamma.2.2+e*(t : ℤ)) P H S =
      ∑ i : Fin t, ∑ j : Fin t, ∑ l : Fin t, F (X b i) (Y c j) (Z e l) := by
    simp only [form, Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [mul_sum]
    apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    change ∑ u ∈ A.vertical D, _ = _
    simp only [F,X,Y,Z,gridOffsetsTerm,offset_at_gridPoint ht,edgeKernel]
    rw [sum_mul]
    exact sum_congr rfl fun u _ => by
      rw [show X b i+Y c j+Z e l-↑i.val-↑j.val-↑l.val =
          gamma.1+b*(t : ℤ)+(gamma.2.1+c*(t : ℤ))+(gamma.2.2+e*(t : ℤ)) by dsimp [X,Y,Z]; ring]
      ring
  have hZ (x y : ℤ) : (∑ e ∈ E, ∑ l : Fin t, F x y (Z e l)) = ∑ z ∈ I, F x y z :=
    sum_gridCover D ht gamma.2.2 (F x y) (fun z hn => hz z hn x y)
  have hY (x : ℤ) :
      (∑ c ∈ C, ∑ j : Fin t, ∑ z ∈ I, F x (Y c j) z) = ∑ y ∈ I, ∑ z ∈ I, F x y z :=
    sum_gridCover D ht gamma.2.1 _ (fun y hn => sum_eq_zero fun z _ => hy y hn x z)
  have hX : (∑ b ∈ B, ∑ i : Fin t, ∑ y ∈ I, ∑ z ∈ I, F (X b i) y z) =
      ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I, F x y z :=
    sum_gridCover D ht gamma.1 _ (fun x hn => sum_eq_zero fun y _ => sum_eq_zero fun z _ => hx x hn y z)
  calc
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ E, ∑ i : Fin t, ∑ j : Fin t, ∑ l : Fin t,
          F (X b i) (Y c j) (Z e l) := by
        unfold originFormSum
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun e _ => hcell b c e
    _ = ∑ b ∈ B, ∑ i : Fin t, ∑ c ∈ C, ∑ j : Fin t, ∑ e ∈ E, ∑ l : Fin t,
          F (X b i) (Y c j) (Z e l) := by
        apply sum_congr rfl
        intro b _
        simp_rw [sum_comm (s := E) (t := (univ : Finset (Fin t)))]
        rw [sum_comm (s := C) (t := (univ : Finset (Fin t)))]
    _ = ∑ b ∈ B, ∑ i : Fin t, ∑ y ∈ I, ∑ z ∈ I, F (X b i) y z := by simp_rw [hZ,hY]
    _ = _ := hX

/-- The average of the weighted tile forms recovers the binned increment. -/
theorem gridIdentity {ν : Type} (A : Geometry ν) (D : ℕ) {m t T : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hT : 0 < T) (htT : t ∣ T) (hd : 2^A.d ∣ t) (h₂ : 2 ∣ t)
    (L : CompactFunctional) {f : ℝ → ℝ} (hf : ∀ x, f x = L.eval (fun y => probabilityBoxSpline A.d (x-y)))
    (hfi : MeasureTheory.Integrable f MeasureTheory.volume) {M : ℝ}
    (hi : MeasureTheory.Integrable (splinePrimitive A.d m L) MeasureTheory.volume)
    (hb : ∀ x, ‖splinePrimitive A.d m L x‖ ≤ M) (P H S : Kernel ν)
    (hp : InBox A D P) (hh : InBox A D H) :
    (∑ gamma : Fin T × Fin T × Fin T,
      originFormSum A D t (gamma.1.val,gamma.2.1.val,gamma.2.2.val)
        (gridCoefficient (splinePrimitive A.d m L) t) P H S)/(T : ℂ)^3 =
      ∑ p ∈ (Icc (-(D : ℤ)) (D : ℤ)) ×ˢ ((Icc (-(D : ℤ)) (D : ℤ)) ×ˢ (Icc (-(D : ℤ)) (D : ℤ))),
        edgeKernel A D P H S p.1 p.2.1 p.2.2 *
          ((binIntegral (dilationDensity (((m+1 : ℕ) : ℝ)*t) f) (p.1+p.2.1+p.2.2) -
            binIntegral (dilationDensity ((m : ℝ)*t) f) (p.1+p.2.1+p.2.2) : ℝ) : ℂ) := by
  let I := Icc (-(D : ℤ)) (D : ℤ)
  let Ω := Fin T × Fin T × Fin T
  let R := I ×ˢ (I ×ˢ I)
  let c := gridCoefficient (splinePrimitive A.d m L) t
  let E (p : ℤ × ℤ × ℤ) := edgeKernel A D P H S p.1 p.2.1 p.2.2
  let J (p : ℤ × ℤ × ℤ) (g : Ω) := gridOffsetsTerm A.d c (p.1+p.2.1+p.2.2)
    (uniformOffset ht p.1 g.1.val) (uniformOffset ht p.2.1 g.2.1.val) (uniformOffset ht p.2.2 g.2.2.val)
  have he (g : Ω) : originFormSum A D t (g.1.val,g.2.1.val,g.2.2.val) c P H S =
      ∑ p ∈ R, E p*J p g := by
    rw [originFormSum_eq_pointSum A D ht _ _ _ _ _ hp hh]
    simp only [R, sum_product, E,J,I]
  change (∑ g : Ω, originFormSum A D t (g.1.val,g.2.1.val,g.2.2.val) c P H S)/(T : ℂ)^3 = _
  simp_rw [he]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum, mul_div_assoc]
  congr 1
  change (∑ g : Fin T × Fin T × Fin T, J p g)/(T : ℂ)^3 = _
  simp_rw [Fintype.sum_prod_type]
  exact gridOffsetsTerm_average hm ht hT htT hd h₂ L hf hfi hi hb p.1 p.2.1 p.2.2

end NilpotentActions
end
