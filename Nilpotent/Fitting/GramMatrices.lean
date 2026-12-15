module

public import Nilpotent.Fitting.LagEstimates
public import Nilpotent.Incidence.TensorApproximation
public import Nilpotent.Matrix.ColumnVariance

/-!
# Gram matrices
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable (D I : Type*) [Fintype D] [Fintype I]

/-- In the normalized Euclidean coordinates of the synthesis operator, constant
coefficients carry the inverse square root of the cell count. -/
def constantCoefficients :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ (D × I) :=
  LinearMap.toContinuousLinearMap {
    toFun w := WithLp.toLp 2 fun p => (Real.sqrt (Fintype.card D):ℂ)⁻¹ * w p.2
    map_add' w v := by ext p; simp [mul_add]
    map_smul' c w := by ext p; simp [mul_left_comm c]
  }

variable {D I}

theorem constantCoefficients_adjoint (a : EuclideanSpace ℂ (D × I)) (i : I) :
    (constantCoefficients D I).adjoint a i =
      (Real.sqrt (Fintype.card D):ℂ)⁻¹ * ∑ d, a (d,i) := by
  have hh (w : EuclideanSpace ℂ I) : ⟪EuclideanSpace.single i 1,w⟫_ℂ = w i := by
    simp [PiLp.inner_apply]
  rw [← hh,ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_eq_single i]
  · simp [constantCoefficients,mul_comm]
  · intro j _ hj
    simp [constantCoefficients,hj]
  · simp

theorem constantCoefficients_mean (a : EuclideanSpace ℂ (D × I)) (p : D × I) :
    constantCoefficients D I ((constantCoefficients D I).adjoint a) p =
      (Fintype.card D : ℂ)⁻¹ * ∑ d, a (d,p.2) := by
  change (Real.sqrt (Fintype.card D):ℂ)⁻¹ * (constantCoefficients D I).adjoint a p.2 = _
  rw [constantCoefficients_adjoint,← mul_assoc,← mul_inv,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

variable [Nonempty D]

theorem constantCoefficients_isometry (w : EuclideanSpace ℂ I) :
    (constantCoefficients D I).adjoint (constantCoefficients D I w) = w := by
  ext i
  rw [constantCoefficients_adjoint]
  change (Real.sqrt (Fintype.card D):ℂ)⁻¹ *
    (∑ _d : D, (Real.sqrt (Fintype.card D):ℂ)⁻¹ * w i) = w i
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,← mul_assoc (Real.sqrt (Fintype.card D):ℂ)⁻¹,
    ← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem constantCoefficients_norm (w : EuclideanSpace ℂ I) : ‖constantCoefficients D I w‖ = ‖w‖ := by
  have h := congrArg (fun z : ℂ => z.re)
    ((constantCoefficients D I).adjoint_inner_right w (constantCoefficients D I w))
  rw [constantCoefficients_isometry] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  change ((‖w‖ : ℂ)^2).re = ((‖constantCoefficients D I w‖ : ℂ)^2).re at h
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem norm_centered_coefficients (a : EuclideanSpace ℂ (D × I)) :
    ‖a - constantCoefficients D I ((constantCoefficients D I).adjoint a)‖^2 =
      ‖a‖^2 - ‖(constantCoefficients D I).adjoint a‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),constantCoefficients_norm,← ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  simp
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

variable {X : Type*} [Fintype X]

theorem constantCoefficients_gram (L : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ X)
    {e : ℝ} (h : ‖L.adjoint ∘L L - 1‖ ≤ e) :
    let F := L ∘L constantCoefficients D I
    ‖F.adjoint ∘L F - 1‖ ≤ e := by
  let U := constantCoefficients D I
  let T := L.adjoint ∘L L - 1
  have hU : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one fun w =>
    (constantCoefficients_norm (D := D) w).le.trans_eq (one_mul _).symm
  have hUa : ‖U.adjoint‖ ≤ 1 := by simpa using hU
  intro F
  have he : F.adjoint ∘L F - 1 = U.adjoint ∘L T ∘L U := by
    ext w : 1
    simp only [F,T,U,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
      sub_apply,one_apply_eq_self,map_sub,constantCoefficients_isometry]
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hUa).trans ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hU).trans h)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X D K V W : Type*} [Fintype X] [Fintype D] [Fintype K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem fitEnergy_unweighted (F : V →L[ℂ] EuclideanSpace ℂ X) (a : EuclideanSpace ℂ X) :
    fitEnergy (fun _ => 1) F 0 a = ‖F.toLinearMap.range.starProjection a‖^2 := by
  have hid (b : EuclideanSpace ℂ X) : weightedFitCoordinates (fun _ => 1) b = b := by
    ext x
    change (Real.sqrt 1:ℂ) * b x = b x
    simp
  have he : weightedFitRange (fun _ => 1) F = F.toLinearMap.range := by
    unfold weightedFitRange
    refine congrArg LinearMap.range ?_
    ext w : 1
    exact hid _
  rw [fitEnergy_zero_eq_projection _ (fun _ => zero_le_one),fitProjectionEnergy]
  simp only [he,hid]

set_option maxHeartbeats 570000 in
/-- Zero penalty allows one to use any parametrization of the
piecewise synthesis range. -/
theorem fitPartitionEnergy_synthesis (c : X → D)
    (F : V →L[ℂ] EuclideanSpace ℂ X) (L : W →L[ℂ] EuclideanSpace ℂ X)
    (ha : ∀ w, ∃ b : D → V, ∀ x, L w x = F (b (c x)) x)
    (hb : ∀ b : D → V, ∃ w, ∀ x, L w x = F (b (c x)) x)
    (a : EuclideanSpace ℂ X) :
    fitPartitionEnergy (fun _ => 1) c F 0 a = ‖L.toLinearMap.range.starProjection a‖^2 := by
  let f (w : W) := ∑ x, (2*(star (a x)*L w x).re - ‖L w x‖^2)
  let g (j : D) (v : V) :=
    ∑ x, fitCellWeights (fun _ => 1) c j x * (2*(star (a x)*F v x).re - ‖F v x‖^2)
  have he (w : W) (b : D → V) (h : ∀ x, L w x = F (b (c x)) x) :
      f w = ∑ j, g j (b j) := by
    unfold f g
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [h,fitCellWeights,ite_mul]
  have hL : (∃ w, f w = fitEnergy (fun _ => 1) L 0 a) ∧
      ∀ w, f w ≤ fitEnergy (fun _ => 1) L 0 a := by
    simpa only [f,zero_mul,sub_zero,one_mul] using
      fit_operator _ (fun _ => zero_le_one) L (le_refl (0:ℝ)) a
  have hF (j : D) :
      (∃ v, g j v = fitEnergy (fitCellWeights (fun _ => 1) c j) F 0 a) ∧
      ∀ v, g j v ≤ fitEnergy (fitCellWeights (fun _ => 1) c j) F 0 a := by
    simpa only [g,zero_mul,sub_zero] using
      fit_operator _ (fitCellWeights_nonneg _ (fun _ => zero_le_one) c j) F (le_refl (0:ℝ)) a
  rw [← fitEnergy_unweighted]
  apply le_antisymm
  · choose b h using fun j => (hF j).1
    obtain ⟨w,hw⟩ := hb b
    refine le_trans ?_ (hL.2 w)
    rw [he w b hw]
    exact (sum_congr rfl fun j _ => (h j).symm).le
  · obtain ⟨w,hw⟩ := hL.1
    obtain ⟨b,hb'⟩ := ha w
    rw [← hw,he w b hb']
    exact sum_le_sum fun j _ => (hF j).2 _

set_option maxHeartbeats 600000 in
theorem fitWindowGain_synthesis (c : X → D)
    (F : V →L[ℂ] EuclideanSpace ℂ X) (L : W →L[ℂ] EuclideanSpace ℂ X)
    (ha : ∀ w, ∃ b : D → V, ∀ x, L w x = F (b (c x)) x)
    (hb : ∀ b : D → V, ∃ w, ∀ x, L w x = F (b (c x)) x)
    (a : K → EuclideanSpace ℂ X) :
    fitWindowGain (fun _ => 1) c F 0 a =
      ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))⁻¹ *
        ∑ z, (‖L.toLinearMap.range.starProjection (a z)‖^2 -
          ‖F.toLinearMap.range.starProjection (a z)‖^2) := by
  have ht (b : EuclideanSpace ℂ X) :
      fitPartitionEnergy (fun _ => 1) (fun _ => ()) F 0 b =
        ‖F.toLinearMap.range.starProjection b‖^2 := by
    exact fitPartitionEnergy_synthesis _ F F (fun w => ⟨fun _ => w,fun _ => rfl⟩)
      (fun u => ⟨u (),fun _ => rfl⟩) b
  simp only [fitWindowGain,fitWindowEnergy,fitPartitionEnergy_synthesis c F L ha hb,ht,
    ← mul_sub,← sum_sub_distrib]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X D I K : Type*} [Fintype X] [Fintype D] [Fintype I] [Fintype K]
  {N : ℕ} (c : X → D) (χ : I → X → ℂ)

def meanCoefficient (a : EuclideanSpace ℂ (D × I)) :=
  constantCoefficients D I ((constantCoefficients D I).adjoint a)

theorem meanCoefficient_apply (a : EuclideanSpace ℂ (D × I)) (d : D) (i : I) :
    meanCoefficient a (d,i) = (Fintype.card D : ℂ)⁻¹ * ∑ e, a (e,i) :=
  constantCoefficients_mean a (d,i)

def centeredAdjointEnergy (L : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ X)
    (a : K → EuclideanSpace ℂ X) : ℝ :=
  ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))⁻¹ *
    ∑ z, ‖L.adjoint (a z) - meanCoefficient (L.adjoint (a z))‖^2

def fitDataEnergy (a : K → EuclideanSpace ℂ X) : ℝ :=
  ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))⁻¹ * ∑ z, ‖a z‖^2

/-- The restriction to constant coefficients is the global synthesis
with a single normalization for all cells. -/
theorem constant_synthesis_apply (N : ℕ) (w : EuclideanSpace ℂ I) (x : X) :
    (cellSynthesis N c χ ∘L constantCoefficients D I) w x =
      (Real.sqrt ((N:ℝ)*Fintype.card D):ℂ)⁻¹ * ∑ i, χ i x * w i := by
  rw [ContinuousLinearMap.comp_apply,cellSynthesis_apply,Real.sqrt_mul (by positivity),
    Complex.ofReal_mul,mul_inv,mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

variable [Nonempty D]

set_option maxHeartbeats 950000 in
theorem cellSynthesis_window (N : ℕ) (a : K → EuclideanSpace ℂ X) :
    let L := cellSynthesis N c χ
    let F := L ∘L constantCoefficients D I
    fitWindowGain (fun _ => 1) c F 0 a =
      ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))⁻¹ *
        ∑ z, (‖L.toLinearMap.range.starProjection (a z)‖^2 -
          ‖F.toLinearMap.range.starProjection (a z)‖^2) := by
  intro L F
  let s : ℂ := Real.sqrt (Fintype.card D)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have he (w : EuclideanSpace ℂ (D × I)) (b : D → EuclideanSpace ℂ I)
      (h : ∀ d i, w (d,i) = s⁻¹ * b d i) (x : X) : L w x = F (b (c x)) x := by
    rw [show F (b (c x)) = L (constantCoefficients D I (b (c x))) from rfl]
    unfold L
    rw [cellSynthesis_apply,cellSynthesis_apply]
    congr 1
    exact sum_congr rfl fun i _ => congrArg (χ i x * ·) (h (c x) i)
  refine fitWindowGain_synthesis c F L ?_ ?_ a
  · intro w
    let b (d : D) : EuclideanSpace ℂ I := WithLp.toLp 2 fun i => s * w (d,i)
    exact ⟨b,he w b fun d i => (inv_mul_cancel_left₀ hs (w (d,i))).symm⟩
  · intro b
    let w : EuclideanSpace ℂ (D × I) := WithLp.toLp 2 fun p => s⁻¹ * b p.1 p.2
    exact ⟨w,he w b fun _ _ => rfl⟩

theorem centered_adjoint_gram {e : ℝ}
    (h : ‖(cellSynthesis N c χ).adjoint ∘L cellSynthesis N c χ - 1‖ ≤ e)
    (a : K → EuclideanSpace ℂ X) :
    let L := cellSynthesis N c χ
    let F := L ∘L constantCoefficients D I
    centeredAdjointEnergy L a ≤ fitWindowGain (fun _ => 1) c F 0 a +
      2*e*fitDataEnergy a := by
  intro L F
  have hw := cellSynthesis_window c χ N a
  refine le_trans ?_ (congrArg (· + 2*e*fitDataEnergy a) hw.symm).le
  unfold centeredAdjointEnergy fitDataEnergy
  rw [mul_left_comm (2*e),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have h₁ := (abs_le.mp (near_isometry_energy L h (a z))).2
  have h₂ := (abs_le.mp (near_isometry_energy F (constantCoefficients_gram L h) (a z))).1
  have hu : F.adjoint (a z) = (constantCoefficients D I).adjoint (L.adjoint (a z)) := by
    rw [show F = L ∘L constantCoefficients D I from rfl,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
  rw [meanCoefficient,norm_centered_coefficients,← hu]
  change ‖L.adjoint (a z)‖^2 - ‖F.adjoint (a z)‖^2 ≤
    ‖L.toLinearMap.range.starProjection (a z)‖^2 - ‖F.toLinearMap.range.starProjection (a z)‖^2 +
      2*e*‖a z‖^2
  linarith only [h₁,h₂]

variable {ι : Type*} [Fintype ι] {r : ℕ} [NeZero r]
  (p : X → ι → ℤ) (freq : I → ι → ZMod r)

set_option maxHeartbeats 670000 in
/-- Compressing the fine Gram estimate
to constant coefficients gives the coarse Gram estimate with the same
error. Each of the two projection comparisons contributes once. -/
theorem centered_adjoint {J t Q : ℕ} {C : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hN : 0 < N)
    (hd : ∀ d, (synthesisFiber c d).card = N)
    (hfreq : Function.Injective freq) (hOrd : ∀ i, addOrderOf (freq i) ≤ Q)
    (hRes : CellFrequencies c p N J t C)
    (hScale : max 1 (4*C)*(Fintype.card I:ℝ)*(Q:ℝ)^2*J ≤ t)
    (a : K → EuclideanSpace ℂ X) :
    let L := cellSynthesis N c (synthesisCharacters p freq)
    let F := L ∘L constantCoefficients D I
    centeredAdjointEnergy L a ≤ fitWindowGain (fun _ => 1) c F 0 a +
      2*(C*(Fintype.card I:ℝ)*(Q:ℝ)^2*J/t)*fitDataEnergy a := by
  exact centered_adjoint_gram c _ (synthesis_gram c p freq hC ht hN hd hfreq hOrd hRes hScale).1 a

end NilpotentActions
end

noncomputable section
open Finset
open scoped ENNReal
namespace NilpotentActions

def gramError (C : ℝ) (R Q J t : ℕ) := 2*(C*(R:ℝ)*(Q:ℝ)^2*J/t)

theorem gramError_nonneg {C : ℝ} (hC : 0 ≤ C) (R Q J t : ℕ) :
    0 ≤ gramError C R Q J t := by unfold gramError; positivity

theorem geometric_sum_sparse {f : ℕ → ℝ} (S : Finset ℕ)
    (hn : ∀ i ∈ S, 0 ≤ f i)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*f i ≤ f j)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ S, f i ≤ c) :
    ∑ i ∈ S, f i ≤ 2*c := by
  induction S using Finset.induction_on_max generalizing c with
  | empty => simp [hc]
  | insert j S hj ih =>
    have hne : j ∉ S := fun hm => (lt_irrefl _ (hj j hm))
    rw [sum_insert hne]
    have h₁ := hn j (mem_insert_self j S)
    have h₂ := h j (mem_insert_self j S)
    have ht := ih (fun i hi => hn i (mem_insert_of_mem hi))
      (fun i hi l hl => hd i (mem_insert_of_mem hi) l (mem_insert_of_mem hl))
      (show 0 ≤ f j/2 by positivity) (fun i hi => by
        linarith only [hd i (mem_insert_of_mem hi) j (mem_insert_self j S) (hj i hi)])
    linarith only [ht,h₂]

theorem gramError_sum {C : ℝ} (hC : 0 ≤ C) (R Q J : ℕ) (S : Finset ℕ) (t : ℕ → ℕ)
    (ht : ∀ k ∈ S, 0 < t k)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*t j ≤ t i)
    (hs : ∀ i ∈ S, max 1 (4*C)*(R:ℝ)*(Q:ℝ)^2*J ≤ t i) :
    ∑ i ∈ S, gramError C R Q J (t i) ≤ 1 := by
  let a := C*(R:ℝ)*(Q:ℝ)^2*J
  have ha : 0 ≤ a := by unfold a; positivity
  have hp (i) (hi : i ∈ S) : 0 < (t i:ℝ) := by exact_mod_cast ht i hi
  refine le_trans (geometric_sum_sparse S (fun i _ => gramError_nonneg hC R Q J (t i))
    ?_ (by norm_num : (0:ℝ) ≤ 1/2) ?_) (by norm_num)
  · intro i hi j hj hij
    have h : 2*(t j:ℝ) ≤ t i := by exact_mod_cast hd i hi j hj hij
    have h₁ := hp i hi
    have h₂ := hp j hj
    change 2*(2*(a/(t i:ℝ))) ≤ 2*(a/(t j:ℝ))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h ha]
  · intro i hi
    have h : 4*a ≤ t i := by
      unfold a
      rw [← mul_assoc,← mul_assoc,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
        (by positivity)).trans (hs i hi)
    have h₁ := hp i hi
    change 2*(a/(t i:ℝ)) ≤ 1/2
    field_simp
    linarith only [h]

theorem gramError_weighted {C : ℝ} (hC : 0 ≤ C) {R Q J : ℕ} {S : Finset ℕ} {t : ℕ → ℕ}
    (h : ∑ i ∈ S, gramError C R Q J (t i) ≤ 1)
    {F : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hf : ∀ i ∈ S, F i ≤ B) :
    ∑ i ∈ S, ENNReal.ofReal (gramError C R Q J (t i))*F i ≤ B := by
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) bot_le) ?_
  rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => gramError_nonneg hC _ _ _ _)]
  exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) (show 0 ≤ B from bot_le)).trans_eq (by simp)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X I K : Type*} [Fintype X] [Fintype I] [Fintype K]

theorem fitDataEnergy_sum (a : I → K → EuclideanSpace ℂ X) :
    ∑ i, fitDataEnergy (a i) =
      ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))⁻¹ *
        ∑ x, ∑ z, ∑ i, ‖a i z x‖^2 := by
  simp only [fitDataEnergy,EuclideanSpace.norm_sq_eq,← mul_sum]
  congr 1
  rw [sum_comm, sum_comm (s := (univ : Finset X))]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem reduce_data_mean {c x : ℝ} (hx : 0 ≤ x) :
    c⁻¹ * (c*x) ≤ x := by
  by_cases h : c = 0
  · simpa [h] using hx
  · exact (inv_mul_cancel_left₀ h x).le

/-- The window matrix already carries the square roots of the row and
column masses. Rescale to compute the mean square on a cell. -/
def gramRawColumn (A : Matrix X K ℂ) (f : I → X → ℂ) (i : I) (z : K) :
    EuclideanSpace ℂ X :=
  WithLp.toLp 2 fun x =>
    (Real.sqrt ((Fintype.card X:ℝ)*(Fintype.card K:ℝ)):ℂ) * star (f i x) * A x z

def gramRawMass (A : Matrix X K ℂ) (f : I → X → ℂ) := ∑ i, fitDataEnergy (gramRawColumn A f i)

theorem gramRawMass_le (A : Matrix X K ℂ) (f : I → X → ℂ) {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ x, ∑ i, ‖f i x‖^2 ≤ b) :
    gramRawMass A f ≤ b*matrixHSsq A := by
  let c := (Fintype.card X:ℝ)*(Fintype.card K:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [gramRawMass,fitDataEnergy_sum]
  refine le_trans ?_ (reduce_data_mean (c := c) (show 0 ≤ b*matrixHSsq A from
    mul_nonneg hb (sum_nonneg fun x _ => sum_nonneg fun z _ => sq_nonneg _)))
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc)
  unfold matrixHSsq
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  change ∑ i, ‖(Real.sqrt c:ℂ) * star (f i x) * A x z‖^2 ≤ _
  simp only [norm_mul,mul_pow,norm_star,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),Real.sq_sqrt hc,← sum_mul,← mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _)) hc

def gramProductColumn (K : Type*) (f : I → X → ℂ) (χ : X → ℂ)
    (p : I × I) (_ : K) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 fun x => star (f p.1 x) * f p.2 x * χ x

def gramProductMass (K : Type*) [Fintype K] (f : I → X → ℂ) (χ : X → ℂ) :=
  ∑ p, fitDataEnergy (gramProductColumn K f χ p)

theorem gramProductMass_le (K : Type*) [Fintype K] (f : I → X → ℂ)
    (χ : X → ℂ) (hχ : ∀ x, ‖χ x‖ = 1) {b : ℝ} (hf : ∀ x, ∑ i, ‖f i x‖^2 ≤ b) :
    gramProductMass K f χ ≤ b^2 := by
  rw [gramProductMass,fitDataEnergy_sum]
  refine le_trans ?_ (reduce_data_mean
    (c := (Fintype.card X:ℝ)*(Fintype.card K:ℝ)) (sq_nonneg b))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _x : X, ∑ _z : K, b^2 := by
      refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
      rw [Fintype.sum_prod_type]
      change ∑ i, ∑ j, ‖star (f i x) * f j x * χ x‖^2 ≤ _
      simp only [norm_mul,hχ,mul_one,norm_star,mul_pow,← mul_sum,← sum_mul]
      exact (mul_self_le_mul_self (sum_nonneg fun i _ => sq_nonneg _) (hf x)).trans_eq (sq b).symm
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- Data at one scale. The Boolean chooses the vertex, and the
multiplier may depend on the triple and the translated origin. -/
structure GramRawLevel (I : Type*) (B t : ℕ) where
  first : Bool
  γ : Origins
  H : Finset Triple
  level : ℕ
  q : ℤ
  fixed : ∀ h ∈ H, h.1 = level
  plane : ∀ h ∈ H, h.2.1 + h.2.2.1 + h.2.2.2 = q
  V : Triple → Finset M.SampleVertical
  P : M.SampleKernel
  f : ∀ h, M.CutoffVertical → I → Fin t × ↥(V h) → ℂ

namespace GramRawLevel

variable {M} {I : Type*} [Fintype I] {B t : ℕ} (G : M.GramRawLevel I B t)

structure Bounded (b A : ℝ) : Prop where
  multipliers : ∀ h ∈ G.H, ∀ ξ x, ∑ i, ‖G.f h ξ i x‖^2 ≤ b
  kernel : ∀ U, M.physicalWindowEnergy G.P U ≤ A

def mass : ℝ≥0∞ :=
  letI := M.finiteIndex
  ∑ h ∈ G.H, (t:ℝ≥0∞)^M.homogeneousDimension *
    ∫⁻ ξ, ENNReal.ofReal (gramRawMass
      (M.windowMatrix G.first B (grid G.γ t h) t ξ G.P (G.V h)) (G.f h ξ))

variable [M.AxisLaws]

set_option maxHeartbeats 1100000 in
theorem mass_le (hB : 0 < B) (ht : 0 < t) {b A : ℝ} (hb : 0 ≤ b)
    (h : G.Bounded b A) :
    G.mass ≤ ENNReal.ofReal (b*A) := by
  let _ := M.finiteIndex
  let T (j : Triple) (ξ : M.CutoffVertical) :=
    M.windowMatrix G.first B (grid G.γ t j) t ξ G.P (G.V j)
  let F (j : Triple) (ξ : M.CutoffVertical) := matrixHSsq (T j ξ)
  have hF (j) (ξ) : 0 ≤ F j ξ :=
    sum_nonneg fun x _ => sum_nonneg fun z _ => sq_nonneg _
  have hi (j) : Integrable (F j) volume :=
    (M.windowMass_integral hB G.first (grid G.γ t j) t G.P (G.V j)).1
  have hlevel : (∑ j ∈ G.H, (t:ℝ)^M.homogeneousDimension * ∫ ξ, F j ξ) ≤ A :=
    (M.window_level_one hB G.first G.γ ht G.H G.fixed G.plane G.V G.P).trans_le (h.kernel _)
  have hl (j) (hj : j ∈ G.H) :
      (∫⁻ ξ, ENNReal.ofReal (gramRawMass (T j ξ) (G.f j ξ))) ≤
        ENNReal.ofReal (b * ∫ ξ, F j ξ) := by
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((hi j).const_mul b)
      (Filter.Eventually.of_forall fun ξ => mul_nonneg hb (hF j ξ))]
    exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal
      (gramRawMass_le (T j ξ) (G.f j ξ) hb (h.multipliers j hj ξ))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlevel hb))
  have hn (j) : 0 ≤ ∫ ξ, F j ξ := integral_nonneg (hF j)
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hb
    (mul_nonneg (by positivity) (hn j)))]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm b,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left (hl j hj) bot_le

end GramRawLevel
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- On a representative the exposed row set may vary with the origin.
A fixed character contributes only its unit modulus. -/
structure GramProductLevel (I : Type*) (t : ℕ) where
  S : Finset M.OriginChartIndex
  X : M.OriginChartIndex → (M.verticalIndices → ℝ) → Type
  finite : ∀ i ξ, Fintype (X i ξ)
  f : ∀ i ξ, I → X i ξ → ℂ
  χ : ∀ i ξ, X i ξ → ℂ
  center : M.Point ℝ

namespace GramProductLevel

variable {M} {I : Type*} [Fintype I] {t : ℕ} (G : M.GramProductLevel I t)

structure Bounded (b A D : ℝ) : Prop where
  multipliers : ∀ i ∈ G.S, ∀ ξ x, ∑ j, ‖G.f i ξ j x‖^2 ≤ b
  unit : ∀ i ∈ G.S, ∀ ξ x, ‖G.χ i ξ x‖ = 1
  support : ∀ i ∈ G.S, ∃ y, M.gaugeDist y G.center ≤ A*D ∧
    ∀ z ∈ M.originChart t i, M.gaugeDist (M.latticeReal z) y ≤ A*D

def entryMass (i : M.OriginChartIndex) (ξ : M.verticalIndices → ℝ) :=
  letI := G.finite i ξ
  gramProductMass (Fin t) (G.f i ξ) (G.χ i ξ)

def mass : ℝ≥0∞ :=
  letI := M.finiteIndex
  letI : Fintype M.verticalIndices := Fintype.ofFinite _
  ∫⁻ ξ, ∑ i ∈ G.S.filter (fun i => i.2 = M.originCubeIndex ξ),
    (t:ℝ≥0∞)^M.homogeneousDimension * ENNReal.ofReal (G.entryMass i ξ)

set_option maxHeartbeats 900000 in
theorem mass_le (ht : 0 < t) {b A D : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D)
    (h : G.Bounded b A D) :
    G.mass ≤ ENNReal.ofReal (b^2 *
      (M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension)) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  have he (i) (hi : i ∈ G.S) (ξ) : G.entryMass i ξ ≤ b^2 := by
    let _ := G.finite i ξ
    exact gramProductMass_le (Fin t) _ _ (h.unit i hi ξ) (h.multipliers i hi ξ)
  rw [ENNReal.ofReal_mul (sq_nonneg b)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (M.originFamily_level ht G.S hA hD G.center h.support) bot_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [originFamilyWeight,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm (ENNReal.ofReal (b^2))]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (he i (mem_filter.mp hi).1 ξ)) bot_le

end GramProductLevel
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws] {I : Type*} [Fintype I]

set_option maxHeartbeats 950000 in
/-- The scale condition is the one
used for synthesis. Neither the number of levels nor the order of the
extra modulating character enters either bound. -/
theorem gram_sum {C : ℝ} (hC : 0 ≤ C) (R Q J : ℕ) (S : Finset ℕ) (t : ℕ → ℕ)
    (ht : ∀ k ∈ S, 0 < t k)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*t j ≤ t i)
    (hs : ∀ i ∈ S, max 1 (4*C)*(R:ℝ)*(Q:ℝ)^2*J ≤ t i)
    {B : ℕ} (hB : 0 < B) {b A D H : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (G : ∀ k, M.GramRawLevel I B (t k)) (P : ∀ k, M.GramProductLevel I (t k))
    (hG : ∀ k ∈ S, (G k).Bounded b (H*D^M.homogeneousDimension))
    (hP : ∀ k ∈ S, (P k).Bounded b A D) :
    (∑ k ∈ S, ENNReal.ofReal (gramError C R Q J (t k)) * (G k).mass) ≤
        ENNReal.ofReal (b*(H*D^M.homogeneousDimension)) ∧
    (∑ k ∈ S, ENNReal.ofReal (gramError C R Q J (t k)) * (P k).mass) ≤
        ENNReal.ofReal (b^2 * (M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension)) := by
  have h := gramError_sum hC R Q J S t ht hd hs
  exact ⟨gramError_weighted hC h (fun k hk => (G k).mass_le hB (ht k hk) hb (hG k hk)),
    gramError_weighted hC h (fun k hk => (P k).mass_le (ht k hk) hA hD (hP k hk))⟩

/-- The geometric scales of the manuscript satisfy the separation
hypothesis for every subset of the admissible levels. -/
theorem gram_sum_scale {C : ℝ} (hC : 0 ≤ C) (R Q J : ℕ) (S : Finset ℕ)
    {L N : ℕ} (hL : 2 ≤ L) (hn : ∀ k ∈ S, k ≤ N)
    (hs : ∀ i ∈ S, max 1 (4*C)*(R:ℝ)*(Q:ℝ)^2*J ≤ scale L N i)
    {B : ℕ} (hB : 0 < B) {b A D H : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (G : ∀ k, M.GramRawLevel I B (scale L N k)) (P : ∀ k, M.GramProductLevel I (scale L N k))
    (hG : ∀ k ∈ S, (G k).Bounded b (H*D^M.homogeneousDimension))
    (hP : ∀ k ∈ S, (P k).Bounded b A D) :
    (∑ k ∈ S, ENNReal.ofReal (gramError C R Q J (scale L N k)) * (G k).mass) ≤
        ENNReal.ofReal (b*(H*D^M.homogeneousDimension)) ∧
    (∑ k ∈ S, ENNReal.ofReal (gramError C R Q J (scale L N k)) * (P k).mass) ≤
        ENNReal.ofReal (b^2 * (M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension)) := by
  refine gram_sum hC R Q J S (scale L N)
    (fun k _ => pow_pos (by omega : 0 < L) _) ?_ hs hB hb hA hD G P hG hP
  intro i _ j hj hij
  have hj' := hn j hj
  unfold scale
  rw [mul_comm]
  refine (Nat.mul_le_mul_left _ hL).trans ?_
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end NilpotentActions.GradedModel
end

noncomputable section
open scoped InnerProductSpace
namespace NilpotentActions

variable {V W H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (L : V →L[ℂ] W) {η : ℝ} (hη : 0 < η)

def wholeSolver : W →L[ℂ] V :=
  (regularizedGramEquiv L hη).symm.toLinearMap.toContinuousLinearMap ∘L L.adjoint

def wholeLeft : W →L[ℂ] W := ContinuousLinearMap.id ℂ W - L ∘L wholeSolver L hη

def wholeCoefficient (P : H →L[ℂ] W) : H →L[ℂ] V := wholeSolver L hη ∘L P

def wholeResidual (P : H →L[ℂ] W) : H →L[ℂ] W := P - L ∘L wholeCoefficient L hη P

theorem wholeResidual_eq (P : H →L[ℂ] W) :
    wholeResidual L hη P = wholeLeft L hη ∘L P := by
  ext x
  rfl

/-- The normal equations give the residual contraction and the sharp
coefficient bound by completing a scalar square. -/
theorem wholeSolver_estimate (a : W) :
    let w := wholeSolver L hη a
    regularizedGram L η w = L.adjoint a ∧
    (∀ v, regularizedFitValue L a η v ≤ regularizedFitValue L a η w) ∧
    ‖a-L w‖ ≤ ‖a‖ ∧ ‖w‖ ≤ (2*Real.sqrt η)⁻¹ * ‖a‖ := by
  intro w
  have hfit : regularizedFitValue L a η w = (⟪a,L w⟫_ℂ).re ∧
      ∀ v, regularizedFitValue L a η v ≤ regularizedFitValue L a η w :=
    fit_normal_inverse L a hη
  have hdiag : ‖L w‖^2 + η*‖w‖^2 = (⟪a,L w⟫_ℂ).re := by
    have he := hfit.1
    unfold regularizedFitValue at he
    linarith
  refine ⟨(regularizedGramEquiv L hη).apply_symm_apply _,hfit.2,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [@norm_sub_sq ℂ W]
    change ‖a‖^2 - 2*(⟪a,L w⟫_ℂ).re + ‖L w‖^2 ≤ _
    linarith [sq_nonneg ‖L w‖,mul_nonneg hη.le (sq_nonneg ‖w‖)]
  · have he := hdiag.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [le_inv_mul_iff₀ (by positivity)]
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [mul_pow,mul_pow,Real.sq_sqrt hη.le]
    linarith [sq_nonneg (‖a‖-2*‖L w‖)]

theorem wholeLeft_norm : ‖wholeLeft L hη‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  exact (wholeSolver_estimate L hη a).2.2.1

theorem wholeSolver_norm : ‖wholeSolver L hη‖ ≤ (2*Real.sqrt η)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => (wholeSolver_estimate L hη a).2.2.2

theorem wholeCoefficient_norm (P : H →L[ℂ] W) :
    ‖wholeCoefficient L hη P‖ ≤ (2*Real.sqrt η)⁻¹ * ‖P‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (wholeSolver_norm L hη) (norm_nonneg _))

theorem wholeResidual_norm (P : H →L[ℂ] W) : ‖wholeResidual L hη P‖ ≤ ‖P‖ := by
  rw [wholeResidual_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wholeLeft_norm L hη))

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X ι I : Type*} [Fintype ι] [Fintype X] [Fintype I] {n : ℕ}

/-- Each physical list slot receives all the retained characters, with
counting measure on the pair of indices. -/
def wholeColumns (Q : ℕ) (f : Fin n → X → ℂ) (x : X → ι → ℤ)
    (i : Fin n × RetainedLabel ι Q) (a : X) := f i.1 a * retainedCharacter x i.2 a

def wholeDesign (F : I → X → ℂ) : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X :=
  ((weightedFitCoordinates (fun _ : X => (Fintype.card X:ℝ)⁻¹)) ∘ₗ
    (Matrix.of fun a i => F i a).toEuclideanLin).toContinuousLinearMap

theorem wholeDesign_apply (F : I → X → ℂ) (v : EuclideanSpace ℂ I) (a : X) :
    wholeDesign F v a =
      (Real.sqrt (Fintype.card X:ℝ)⁻¹ : ℂ) * ∑ i, F i a * v i := rfl

def wholeColumnBound (n Q b : ℕ) : ℝ := ((n * Q^(b+1) : ℕ):ℝ)

theorem wholeColumns_bound (Q : ℕ) (f : Fin n → X → ℂ) (x : X → ι → ℤ)
    (hf : ∀ i a, ‖f i a‖ ≤ 1) :
    Real.sqrt (∑ i, ‖wholeColumns Q f x i‖^2) ≤ wholeColumnBound n Q (Fintype.card ι) := by
  have hu (i) : ‖wholeColumns Q f x i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    rw [wholeColumns,retainedCharacter,norm_mul,norm_finiteCoordinateCharacter,mul_one]
    exact hf _ _
  have hc : Fintype.card (Fin n × RetainedLabel ι Q) ≤ n*Q^(Fintype.card ι+1) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left n (retainedLabel_card ι Q)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by unfold wholeColumnBound; positivity)
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  refine (sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hu i) 2).trans ?_
  simp only [one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr hc).trans ?_
  unfold wholeColumnBound
  exact_mod_cast (show n*Q^(Fintype.card ι+1) ≤ (n*Q^(Fintype.card ι+1))^2 by
    rw [sq]; exact Nat.le_mul_self _)

def wholeScale (n Q b c : ℕ) : ℝ := 1 + wholeColumnBound n Q b + wholeColumnBound n Q c

theorem one_le_wholeScale (n Q b c : ℕ) : 1 ≤ wholeScale n Q b c := by
  unfold wholeScale wholeColumnBound
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

def wholeEta (θ : ℝ) (n Q b c : ℕ) := (θ / wholeScale n Q b c)^2

theorem wholeEta_pos {θ : ℝ} (hθ : 0 < θ) (n Q b c : ℕ) : 0 < wholeEta θ n Q b c :=
  pow_pos (div_pos hθ (zero_lt_one.trans_le (one_le_wholeScale _ _ _ _))) _

theorem wholeEta_le_one {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (n Q b c : ℕ) :
    wholeEta θ n Q b c ≤ 1 := by
  have h := one_le_wholeScale n Q b c
  exact pow_le_one₀ (div_nonneg hθ.le (zero_le_one.trans h))
    ((div_le_one (zero_lt_one.trans_le h)).mpr (hθ'.trans h))

theorem wholeEta_inv (θ : ℝ) (n Q b c : ℕ) :
    (wholeEta θ n Q b c)⁻¹ = (wholeScale n Q b c * θ⁻¹)^2 := by
  rw [wholeEta,← inv_pow,inv_div,div_eq_mul_inv]

theorem wholeEta_small {Y κ : Type*} [Fintype Y] [Fintype κ] {θ : ℝ}
    (hθ : 0 < θ) (Q : ℕ) (f : Fin n → X → ℂ) (x : X → ι → ℤ)
    (g : Fin n → Y → ℂ) (y : Y → κ → ℤ)
    (hf : ∀ i a, ‖f i a‖ ≤ 1) (hg : ∀ i b, ‖g i b‖ ≤ 1) :
    Real.sqrt (wholeEta θ n Q (Fintype.card ι) (Fintype.card κ)) *
      (1 + Real.sqrt (∑ i, ‖wholeColumns Q f x i‖^2) +
        Real.sqrt (∑ i, ‖wholeColumns Q g y i‖^2)) ≤ θ := by
  have h := zero_lt_one.trans_le (one_le_wholeScale n Q (Fintype.card ι) (Fintype.card κ))
  rw [wholeEta,Real.sqrt_sq (div_pos hθ h).le]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (wholeColumns_bound Q f x hf)) (wholeColumns_bound Q g y hg))
    (div_pos hθ h).le).trans_eq (div_mul_cancel₀ _ h.ne')

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure WholeFitBounds {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (L : V →L[ℂ] W) {η : ℝ} (hη : 0 < η) (P : H →L[ℂ] W) : Prop where
  normal : ∀ a, regularizedGram L η (wholeCoefficient L hη P a) = L.adjoint (P a)
  optimal : ∀ a v, regularizedFitValue L (P a) η v ≤
    regularizedFitValue L (P a) η (wholeCoefficient L hη P a)
  residual : wholeResidual L hη P = wholeLeft L hη ∘L P
  contraction : ‖wholeLeft L hη‖ ≤ 1
  residual_norm : ‖wholeResidual L hη P‖ ≤ ‖P‖
  coefficient_norm : ‖wholeCoefficient L hη P‖ ≤ (2*Real.sqrt η)⁻¹ * ‖P‖

theorem wholeFitBounds {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (L : V →L[ℂ] W) {η : ℝ} (hη : 0 < η) (P : H →L[ℂ] W) :
    WholeFitBounds L hη P :=
  ⟨fun a => (wholeSolver_estimate L hη (P a)).1,
    fun a => (wholeSolver_estimate L hη (P a)).2.1,
    wholeResidual_eq L hη P,wholeLeft_norm L hη,wholeResidual_norm L hη P,
    wholeCoefficient_norm L hη P⟩

section Probability

variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]

/-- In row coordinates the optimum uses the uniform probability on the window.
The regularizer is counted once because the row weights sum to one. -/
theorem whole_probability_maximizer (F : I → X → ℂ) (a : EuclideanSpace ℂ X)
    {η : ℝ} (hη : 0 < η) :
    let α := fun _ : X => (Fintype.card X:ℝ)⁻¹
    let w := wholeSolver (wholeDesign F) hη (weightedFitCoordinates α a)
    let E := fun v : EuclideanSpace ℂ I =>
      ∑ x, α x * (2*(star (a x) * (∑ i, F i x * v i)).re - ‖∑ i, F i x * v i‖^2 - η*‖v‖^2)
    ∀ v, E v ≤ E w := by
  intro α w E v
  let L := (Matrix.of fun x i => F i x).toEuclideanLin.toContinuousLinearMap
  have ha (x : X) : 0 ≤ α x := by dsimp [α]; positivity
  have hsum : (∑ x, α x) = 1 := by
    dsimp [α]
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have he (u : EuclideanSpace ℂ I) :
      regularizedFitValue (wholeDesign F) (weightedFitCoordinates α a) η u = E u := by
    have h := weightedFitValue_eq α ha L a η u
    dsimp only at h
    rw [hsum,one_mul] at h
    exact h
  rw [← he,← he]
  exact (wholeSolver_estimate (wholeDesign F) hη (weightedFitCoordinates α a)).2.1 v

end Probability

set_option maxHeartbeats 1600000 in
/-- The same parameter works for all windows with n padded factors. The two
row spaces have probability weights, the coefficient spaces counting weights. -/
theorem whole_fit {X Y ι κ : Type*} [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ]
    {n : ℕ} (Q : ℕ) {θ C σ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (f : Fin n → X → ℂ) (x : X → ι → ℤ) (g : Fin n → Y → ℂ) (y : Y → κ → ℤ)
    (hf : ∀ i a, ‖f i a‖ ≤ 1) (hg : ∀ i b, ‖g i b‖ ≤ 1)
    (P : H →L[ℂ] EuclideanSpace ℂ X) (S : H →L[ℂ] EuclideanSpace ℂ Y)
    (hPS : ‖P‖ + ‖S‖ ≤ C*σ) :
    let b := Fintype.card ι
    let c := Fintype.card κ
    let η := wholeEta θ n Q b c
    let hη : 0 < η := wholeEta_pos hθ n Q b c
    let F := wholeColumns Q f x
    let G := wholeColumns Q g y
    let L := wholeDesign F
    let R := wholeDesign G
    η ≤ 1 ∧ η⁻¹ = (wholeScale n Q b c * θ⁻¹)^2 ∧
    Real.sqrt η * (1 + Real.sqrt (∑ i, ‖F i‖^2) + Real.sqrt (∑ i, ‖G i‖^2)) ≤ θ ∧
    WholeFitBounds L hη P ∧ WholeFitBounds R hη S ∧
    ‖wholeCoefficient L hη P‖ + ‖wholeCoefficient R hη S‖ ≤
      (2*Real.sqrt η)⁻¹ * (C*σ) := by
  intro b c η hη F G L R
  refine ⟨wholeEta_le_one hθ hθ' _ _ _ _,wholeEta_inv _ _ _ _ _,
    wholeEta_small hθ Q f x g y hf hg,wholeFitBounds L hη P,wholeFitBounds R hη S,?_⟩
  refine (add_le_add (wholeCoefficient_norm L hη P) (wholeCoefficient_norm R hη S)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hPS (by positivity)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Matrix
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y]

def matrixRep (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) : Matrix X Y ℂ :=
  Matrix.toEuclideanLin.symm T.toLinearMap

theorem matrixRep_eq (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    (matrixRep T).toEuclideanLin.toContinuousLinearMap = T := by
  rw [matrixRep,LinearEquiv.apply_symm_apply]
  rfl

theorem matrixRep_comp [DecidableEq Z]
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    (S : EuclideanSpace ℂ Z →L[ℂ] EuclideanSpace ℂ Y) :
    matrixRep (T ∘L S) = matrixRep T * matrixRep S := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul]
  simp [matrixRep]

theorem matrixRep_adjoint [DecidableEq X]
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    matrixRep T.adjoint = (matrixRep T)ᴴ := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,matrixRep,matrixRep,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have he := LinearMap.adjoint_toContinuousLinearMap T.toLinearMap
  exact (congrArg ContinuousLinearMap.toLinearMap he).symm

theorem matrixRep_sub (T S : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    matrixRep (T-S) = matrixRep T - matrixRep S := by
  rw [matrixRep,matrixRep,matrixRep,← map_sub]
  rfl

theorem matrixRep_sum {I : Type*} [Fintype I]
    (T : I → EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    matrixRep (∑ i, T i) = ∑ i, matrixRep (T i) := by
  simp only [matrixRep,← map_sum]
  congr 1
  ext v
  simp

end Matrix

section Center
variable (D I : Type*) [Fintype D] [Fintype I]

def centeredCells : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I) :=
  1 - constantCoefficients D I ∘L (constantCoefficients D I).adjoint

theorem centeredCells_apply (v : EuclideanSpace ℂ (D × I)) :
    centeredCells D I v = v - meanCoefficient v := rfl

theorem centeredCells_adjoint : (centeredCells D I).adjoint = centeredCells D I := by
  rw [centeredCells,map_sub,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_one]

theorem centeredCells_right (T : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I))
    (h : ∀ u, T (constantCells D u) = 0) :
    T ∘L centeredCells D I = T := by
  apply ContinuousLinearMap.ext
  intro v
  let u := (Real.sqrt (Fintype.card D):ℂ)⁻¹ • (constantCoefficients D I).adjoint v
  have hu : meanCoefficient v = constantCells D u := rfl
  rw [ContinuousLinearMap.comp_apply,centeredCells_apply,map_sub,hu,h,sub_zero]

theorem centeredCells_sandwich (T : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I))
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0) :
    centeredCells D I ∘L T ∘L centeredCells D I = T := by
  have ha := congrArg ContinuousLinearMap.adjoint (centeredCells_right D I T.adjoint (fun u => (h u).2))
  rw [ContinuousLinearMap.adjoint_comp,centeredCells_adjoint,ContinuousLinearMap.adjoint_adjoint] at ha
  rw [centeredCells_right D I T (fun u => (h u).1)]
  exact ha

theorem matrixRep_centered [DecidableEq D] [DecidableEq I]
    (T : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I))
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0) :
    matrixRep T = matrixRep (centeredCells D I) * matrixRep T * matrixRep (centeredCells D I) := by
  rw [Matrix.mul_assoc,← matrixRep_comp,← matrixRep_comp,centeredCells_sandwich D I T h]

end Center

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Y I D : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]

def complexMultiplier (f : X → ℂ) : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun x => f x * v x
    map_add' v w := by ext i; simp [mul_add]
    map_smul' c v := by ext i; simp [mul_left_comm c]
  }

theorem complexMultiplier_apply (f : X → ℂ) (v : EuclideanSpace ℂ X) (x : X) :
    complexMultiplier f v x = f x * v x := rfl

theorem complexMultiplier_norm (f : X → ℂ) : ‖complexMultiplier f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact vertexMul_bound f (norm_nonneg _) (norm_le_pi_norm _)

theorem complexMultiplier_adjoint (f : X → ℂ) :
    (complexMultiplier f).adjoint = complexMultiplier (star f) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply,RCLike.inner_apply',complexMultiplier_apply,map_mul,
    Pi.star_apply,Complex.star_def,starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => by ring

def bandAction (f : I → X → ℂ) (g : I → Y → ℂ)
    (A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :=
  ∑ i, complexMultiplier (f i) ∘L A ∘L (complexMultiplier (g i)).adjoint

theorem bandAction_sub (f : I → X → ℂ) (g : I → Y → ℂ)
    (A B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    bandAction f g (A-B) = bandAction f g A - bandAction f g B := by
  unfold bandAction
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  simp

set_option maxHeartbeats 1000000 in
theorem bandAction_error (f : I → X → ℂ) (g : I → Y → ℂ)
    {A B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X}
    {E : ℝ} (h : ‖A-B‖ ≤ E) :
    ‖bandAction f g A - bandAction f g B‖ ≤ (∑ i, ‖f i‖ * ‖g i‖) * E := by
  rw [← bandAction_sub,bandAction,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  have ha : ‖(complexMultiplier (g i)).adjoint‖ ≤ ‖g i‖ :=
    (ContinuousLinearMap.adjoint.norm_map _).trans_le (complexMultiplier_norm _)
  exact (sandwich_norm (complexMultiplier_norm (f i)) h ha).trans_eq (by rw [mul_comm E,← mul_assoc])

set_option maxHeartbeats 900000 in
theorem bandAction_matrix [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (L : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ Y)
    (T : EuclideanSpace ℂ D →L[ℂ] EuclideanSpace ℂ D) :
    matrixRep (bandAction f g (L ∘L T ∘L R.adjoint)) =
      ∑ i, (matrixRep (complexMultiplier (f i) ∘L L)) * matrixRep T *
        (matrixRep (complexMultiplier (g i) ∘L R))ᴴ := by
  rw [bandAction,matrixRep_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← matrixRep_adjoint,← matrixRep_comp,← matrixRep_comp,ContinuousLinearMap.adjoint_comp]
  congr 1

set_option maxHeartbeats 900000 in
theorem bandAction_centered [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {J : Type*} [Fintype J] [DecidableEq J]
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (L : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ Y)
    (T : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J))
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0) :
    matrixRep (bandAction f g (L ∘L T ∘L R.adjoint)) =
      ∑ i, (matrixRep (centeredCells D J ∘L (complexMultiplier (f i) ∘L L).adjoint))ᴴ *
        matrixRep T * matrixRep (centeredCells D J ∘L (complexMultiplier (g i) ∘L R).adjoint) := by
  rw [bandAction_matrix]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← matrixRep_adjoint,ContinuousLinearMap.adjoint_comp,centeredCells_adjoint,
    ContinuousLinearMap.adjoint_adjoint,matrixRep_comp _ (centeredCells D J),
    matrixRep_comp (centeredCells D J),matrixRep_adjoint]
  conv_lhs => rw [matrixRep_centered D J T h]
  simp only [Matrix.mul_assoc]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

theorem bandAction_vertices {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq Y]
    (f : I → X → ℂ) (g : I → Y → ℂ) (A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    matrixRep (bandAction f g A) =
      ∑ i, vertexWeighted (f i) (star (g i)) (matrixRep A) := by
  rw [bandAction,matrixRep_sum]
  apply sum_congr rfl
  intro i _
  rw [complexMultiplier_adjoint]
  apply Matrix.toEuclideanLin.injective
  conv_lhs => rw [matrixRep,LinearEquiv.apply_symm_apply]
  have he (v : EuclideanSpace ℂ Y) (x : X) :
      A v x = ∑ y, matrixRep A x y * v y := by
    conv_lhs => rw [← matrixRep_eq A]
    rfl
  apply LinearMap.ext
  intro v
  ext x
  change f i x * A (complexMultiplier (star (g i)) v) x =
    ∑ y, f i x * matrixRep A x y * star (g i) y * v y
  rw [he,mul_sum]
  exact sum_congr rfl fun y _ => by rw [complexMultiplier_apply]; ring

namespace GradedModel
universe u
variable {d : ℕ} (M : GradedModel.{u} d) [M.ProductLaws] {W V : Finset M.IncidenceRow}

theorem row_slot (r s : M.IncidenceRow) :
    (∃ e, M.incidenceRowX e = r ∧ M.incidenceRowY e = s) ↔
      M.verticalShift (r.1,s.1) r.2 = s.2 := by
  constructor
  · rintro ⟨e,rfl,rfl⟩
    change M.verticalShift (M.rowYX.symm e).1 (M.rowYX.symm e).2 =
      (M.rowXY.symm e).2
    rw [← M.row_switch_eq_verticalShift,Prod.mk.eta,Equiv.apply_symm_apply]
  · intro h
    let e := M.rowYX ((r.1,s.1),r.2)
    refine ⟨e,?_,?_⟩
    · change ((M.rowYX.symm e).1.1,(M.rowYX.symm e).2) = r
      rw [show M.rowYX.symm e = _ from M.rowYX.symm_apply_apply _]
    · change ((M.rowYX.symm e).1.2,(M.rowXY.symm e).2) = s
      unfold e
      rw [Equiv.symm_apply_apply,M.row_switch_eq_verticalShift,h]

variable [M.AxisLaws]

theorem weightedWindow_matrix [DecidableEq (↥V)]
    (t : ℕ) (w : M.CutoffVertical) (S : Finset (M.Point ℤ))
    (full : ∀ r : W, ∀ s : V, ∀ e, M.incidenceRowX e = r.val → M.incidenceRowY e = s.val → e ∈ S) :
    matrixRep (M.weightedWindow t w W V) =
      M.incidenceWindow S (M.bandCutoff (M.sampleRow t w) (fun s => (M.sampleRow t w s).1))
        t (fun r : W => r.val) (fun s : V => s.val) := by
  let A : Matrix W V ℂ := fun r s =>
    if M.verticalShift (r.val.1,s.val.1) r.val.2 = s.val.2 then
      (t:ℂ)⁻¹ * (M.sampleWeight t w (M.packEdge r.val s.val.1) : ℂ) else 0
  have he : matrixRep (M.weightedWindow t w W V) = A := by
    apply Matrix.toEuclideanLin.injective
    rw [matrixRep,LinearEquiv.apply_symm_apply]
    rfl
  rw [he]
  ext r s
  dsimp only [A,incidenceWindow]
  split
  · rename_i h
    obtain ⟨e,hr,hs⟩ := (M.row_slot r.val s.val).mpr h
    have ht := M.incidenceEntry_eq_nonzero_slot S
      (M.bandCutoff (M.sampleRow t w) (fun z => (M.sampleRow t w z).1)) t (full r s e hr hs)
    rw [hr,hs] at ht
    rw [ht,bandCutoff,hr,hs,M.sampleWeight_eq,Complex.ofReal_natCast,div_eq_inv_mul]
  · rename_i h
    symm
    exact M.incidenceEntry_eq_zero_of_no_edge _ _ _ _ _ (fun ⟨e,_,hr,hs⟩ =>
      h ((M.row_slot r.val s.val).mp ⟨e,hr,hs⟩))

theorem bandAction_incidenceWindow [DecidableEq (↥V)]
    {I : Type*} [Fintype I] (t : ℕ) (w : M.CutoffVertical)
    (S : Finset (M.Point ℤ)) (f g : I → M.IncidenceRow → ℂ)
    (full : ∀ r : W, ∀ s : V, ∀ e, M.incidenceRowX e = r.val → M.incidenceRowY e = s.val → e ∈ S)
    (J : M.Point ℤ → ℂ)
    (he : ∀ e ∈ S, J e = ∑ i, f i (M.incidenceRowX e) * star (g i (M.incidenceRowY e))) :
    matrixRep (bandAction (fun i r => f i r.val) (fun i s => g i s.val) (M.weightedWindow t w W V)) =
      M.incidenceWindow S (fun e => J e *
        M.bandCutoff (M.sampleRow t w) (fun s => (M.sampleRow t w s).1) e)
        t (fun r : W => r.val) (fun s : V => s.val) := by
  rw [bandAction_vertices,M.weightedWindow_matrix t w S full,
    M.band_expansion S J _ _ _ _ f (fun i s => star (g i s)) he]
  rfl

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem matrixRep_norm {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) : tileCountingNorm (matrixRep T) = ‖T‖ := by
  rw [tileCountingNorm,matrixRep_eq]

section Centered
variable {D J I X Y : Type*} [Fintype D] [Fintype J] [Fintype I] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq D] [DecidableEq J]
    (f : I → X → ℂ) (g : I → Y → ℂ)
    (L : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ X)
    (R : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ Y)
    (T : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J))
    (A B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) (E : ℝ)

def CenteredDifference : Prop :=
  let P := centeredCells D J
  let F i := matrixRep (P ∘L (complexMultiplier (f i) ∘L L).adjoint)
  let G i := matrixRep (P ∘L (complexMultiplier (g i) ∘L R).adjoint)
  tileCountingNorm (matrixRep T) ≤ E ∧ matrixRep A - matrixRep B =
    ∑ i, (F i)ᴴ * matrixRep T * G i

theorem centeredDifference_of_eq (hE : ‖T‖ ≤ E)
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0)
    (he : A-B = bandAction f g (L ∘L T ∘L R.adjoint)) :
    CenteredDifference f g L R T A B E := by
  constructor
  · rw [matrixRep_norm]
    exact hE
  · rw [← matrixRep_sub,he]
    exact bandAction_centered f g L R T h
end Centered

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {B t q Q j J n N : ℕ} {W V : Finset M.IncidenceRow} {I : Type*} [Fintype I]
local instance modelIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 900000

def modelBand (f : I → W → ℂ) (g : I → V → ℂ) (B Q N : ℕ)
    (a : W → M.CellIndex J) (b : V → M.CellIndex J) :=
  bandAction f g (M.localModel B Q N a b)

def sampledBand (f : I → W → ℂ) (g : I → V → ℂ) (t : ℕ) (w : M.CutoffVertical) :=
  bandAction f g (M.weightedWindow t w W V)

omit [M.AxisLaws] in
theorem incidence_models (f : I → W → ℂ) (g : I → V → ℂ)
    {σ : M.Vertical (R := ℝ)} {δ K : ℝ} {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    (h : M.TensorAccuracy B Q t N σ a b (K*(Q:ℝ)^(-δ))) :
    ‖M.sampledBand f g t (M.normalizedRightShift t σ) - M.modelBand f g B Q N a b‖ ≤
      ((∑ i, ‖f i‖*‖g i‖)*K)*(Q:ℝ)^(-δ) := by
  rw [mul_assoc]
  exact bandAction_error f g h.error

omit [M.AxisLaws] in
theorem incidence_models_matrix [DecidableEq (↥V)] (f : I → W → ℂ) (g : I → V → ℂ)
    {σ : M.Vertical (R := ℝ)} {δ K : ℝ} {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    (h : M.TensorAccuracy B Q t N σ a b (K*(Q:ℝ)^(-δ))) :
    tileCountingNorm (matrixRep (M.sampledBand f g t (M.normalizedRightShift t σ)) -
      matrixRep (M.modelBand f g B Q N a b)) ≤
      ((∑ i, ‖f i‖*‖g i‖)*K)*(Q:ℝ)^(-δ) := by
  rw [← matrixRep_sub,matrixRep_norm]
  exact M.incidence_models f g h

variable {a : W → M.CellIndex J} {b : V → M.CellIndex J}
  {a' : W → M.CellIndex j} {b' : V → M.CellIndex j}
  {U : M.IncidenceCoefficients q j →L[ℂ] M.IncidenceCoefficients Q J}
  {E : ℝ} {z : M.Point ℤ}

theorem incidence_models_diff (f : I → W → ℂ) (g : I → V → ℂ)
    (h : M.TensorStep B q Q j J n N z a b a' b' U E) :
    M.modelBand f g B Q N a b - M.modelBand f g B q n a' b' =
      bandAction f g (M.physicalSynthesis true z Q N a ∘L
        resolutionChange U (M.physicalModel z B Q J) (M.physicalModel z B q j) ∘L
        (M.physicalSynthesis false z Q N b).adjoint) := by
  rw [TensorStep.synthesis M h,bandAction_sub]
  rfl

set_option maxHeartbeats 900000 in
theorem incidence_models_centered [DecidableEq (↥W)] [DecidableEq (↥V)]
    (f : I → W → ℂ) (g : I → V → ℂ)
    (h : M.TensorStep B q Q j J n N z a b a' b' U E) :
    CenteredDifference f g (M.physicalSynthesis true z Q N a) (M.physicalSynthesis false z Q N b)
      (resolutionChange U (M.physicalModel z B Q J) (M.physicalModel z B q j))
      (M.modelBand f g B Q N a b) (M.modelBand f g B q n a' b') E :=
  centeredDifference_of_eq _ _ _ _ _ _ _ _ h.bound h.cancels (M.incidence_models_diff f g h)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {D I J X Y : Type*} [Fintype D] [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

def jointSlice (i : I) (v : EuclideanSpace ℂ (D × I × J)) : EuclideanSpace ℂ (D × J) :=
  WithLp.toLp 2 fun p => v (p.1,i,p.2)

theorem jointSlice_norm (v : EuclideanSpace ℂ (D × I × J)) :
    ‖v‖^2 = ∑ i, ‖jointSlice i v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,jointSlice]
  exact sum_comm

def jointMiddle (I : Type*) [Fintype I]
    (B : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J)) :
    EuclideanSpace ℂ (D × I × J) →L[ℂ] EuclideanSpace ℂ (D × I × J) :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun p => B (jointSlice p.2.1 v) (p.1,p.2.2)
    map_add' v w := by
      ext p
      change B (jointSlice p.2.1 v + jointSlice p.2.1 w) (p.1,p.2.2) = _
      rw [map_add]
      rfl
    map_smul' a v := by
      ext p
      change B (a • jointSlice p.2.1 v) (p.1,p.2.2) = _
      rw [map_smul]
      rfl
  }

theorem jointSlice_middle (B : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J))
    (v : EuclideanSpace ℂ (D × I × J)) (i : I) :
    jointSlice i (jointMiddle I B v) = B (jointSlice i v) := rfl

theorem jointMiddle_norm (I : Type*) [Fintype I]
    (B : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J)) :
    ‖jointMiddle I B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),jointSlice_norm,mul_pow,jointSlice_norm v,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [jointSlice_middle,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) _

theorem jointMiddle_constant
    (B : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J))
    (h : ∀ v, B (constantCells D v) = 0)
    (u : EuclideanSpace ℂ (I × J)) :
    jointMiddle I B (constantCells D u) = 0 := by
  ext ⟨d,i,j⟩
  exact congrArg (fun v : EuclideanSpace ℂ (D × J) => v (d,j))
    (h (WithLp.toLp 2 fun l => u (i,l)))

theorem jointSlice_inner (v w : EuclideanSpace ℂ (D × I × J)) :
    ⟪v,w⟫_ℂ = ∑ i, ⟪jointSlice i v,jointSlice i w⟫_ℂ := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,jointSlice]
  exact sum_comm

theorem jointMiddle_adjoint (I : Type*) [Fintype I]
    (B : EuclideanSpace ℂ (D × J) →L[ℂ] EuclideanSpace ℂ (D × J)) :
    (jointMiddle I B).adjoint = jointMiddle I B.adjoint := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,jointSlice_inner w _,jointSlice_inner _ v]
  refine sum_congr rfl fun i _ => ?_
  rw [jointSlice_middle,jointSlice_middle,B.adjoint_inner_left]

theorem joint_fiber_sum {N : ℕ} (c : X → D)
    (hc : ∀ d, (synthesisFiber c d).card = N) (F : D → ℝ) :
    ∑ x, F (c x) = N * ∑ d, F d := by
  rw [← sum_fiberwise_of_maps_to (g := c) (t := univ) (fun _ _ => mem_univ _),mul_sum]
  refine sum_congr rfl fun d _ => ?_
  change ∑ x ∈ synthesisFiber c d, F (c x) = _
  have he (x) (hx : x ∈ synthesisFiber c d) : F (c x) = F d := congrArg F (mem_filter.mp hx).2
  rw [sum_congr rfl he,sum_const,hc,nsmul_eq_mul]

theorem joint_norm {N : ℕ} (c : X → D) (f : I → X → ℂ)
    (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N) :
    ‖cellSynthesis N c f‖ ≤ Real.sqrt (∑ i, ‖f i‖^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let F (d : D) := ∑ i, ‖v (d,i)‖^2
  let K := ∑ i, ‖f i‖^2
  have hp : 0 ≤ K := sum_nonneg fun _ _ => sq_nonneg _
  have hb (x : X) : ‖cellSynthesis N c f v x‖^2 ≤ (N:ℝ)⁻¹*(K*F (c x)) := by
    rw [cellSynthesis_apply,norm_mul,mul_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg
      (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h : ‖∑ i, f i x*v (c x,i)‖ ≤ ∑ i, ‖f i‖*‖v (c x,i)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ x) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖v (c x,i)‖))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt hp]
  refine (sum_le_sum fun x _ => hb x).trans_eq ?_
  rw [← mul_sum,← mul_sum,joint_fiber_sum c hc,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  dsimp [K,F]
  field_simp

variable {ι : Type*} [Fintype ι] {n : ℕ}

def jointDesign (Q N : ℕ) (a : X → D) (x : X → ι → ℤ) (f : Fin n → X → ℂ) :=
  cellSynthesis N a (wholeColumns Q f x)

theorem jointDesign_norm (Q : ℕ) {N : ℕ} (a : X → D) (x : X → ι → ℤ)
    (f : Fin n → X → ℂ) (hN : 0 < N) (ha : ∀ d, (synthesisFiber a d).card = N)
    (hf : ∀ i r, ‖f i r‖ ≤ 1) :
    ‖jointDesign Q N a x f‖ ≤ wholeColumnBound n Q (Fintype.card ι) :=
  (joint_norm a (wholeColumns Q f x) hN ha).trans (wholeColumns_bound Q f x hf)

theorem jointDesign_apply (Q N : ℕ) (a : X → D) (x : X → ι → ℤ) (f : Fin n → X → ℂ)
    (v : EuclideanSpace ℂ (D × Fin n × RetainedLabel ι Q)) :
    jointDesign Q N a x f v =
      ∑ i, complexMultiplier (f i) (incidenceSynthesis Q N a x (jointSlice i v)) := by
  ext r
  simp only [jointDesign,cellSynthesis_apply,wholeColumns,Fintype.sum_prod_type,
    WithLp.ofLp_sum,Finset.sum_apply,complexMultiplier_apply,incidenceSynthesis,
    jointSlice,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem jointDesign_adjoint (Q N : ℕ) (a : X → D) (x : X → ι → ℤ) (f : Fin n → X → ℂ)
    (v : EuclideanSpace ℂ X) (i : Fin n) :
    jointSlice i ((jointDesign Q N a x f).adjoint v) =
      (incidenceSynthesis Q N a x).adjoint ((complexMultiplier (f i)).adjoint v) := by
  ext ⟨d,j⟩
  change (cellSynthesis N a (wholeColumns Q f x)).adjoint v (d,i,j) = _
  rw [cellSynthesis_adjoint,incidenceSynthesis,cellSynthesis_adjoint,complexMultiplier_adjoint]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [wholeColumns,star_mul,complexMultiplier_apply,Pi.star_apply,mul_assoc]

theorem jointDesign_factor (Q N : ℕ) (a : X → D) (b : Y → D)
    (x : X → ι → ℤ) (y : Y → ι → ℤ) (f : Fin n → X → ℂ) (g : Fin n → Y → ℂ)
    (B : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q)) :
    bandAction f g (incidenceSynthesis Q N a x ∘L B ∘L (incidenceSynthesis Q N b y).adjoint) =
      jointDesign Q N a x f ∘L jointMiddle (Fin n) B ∘L (jointDesign Q N b y g).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [bandAction,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    jointDesign_apply,jointSlice_middle,jointDesign_adjoint]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X Y D ι : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype ι] {n N Q : ℕ}

/-- The direct sum acts once on every original list slot. Its norm
does not carry a factor counting those slots. -/
theorem joint_synthesis
    (a : X → D) (b : Y → D) (x : X → ι → ℤ) (y : Y → ι → ℤ)
    (f : Fin n → X → ℂ) (g : Fin n → Y → ℂ)
    (B : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (hN : 0 < N) (ha : ∀ d, (synthesisFiber a d).card = N)
    (hb : ∀ d, (synthesisFiber b d).card = N)
    (hf : ∀ i r, ‖f i r‖ ≤ 1) (hg : ∀ i s, ‖g i s‖ ≤ 1) :
    let L := jointDesign Q N a x f
    let R := jointDesign Q N b y g
    let T := jointMiddle (Fin n) B
    bandAction f g (incidenceSynthesis Q N a x ∘L B ∘L (incidenceSynthesis Q N b y).adjoint) =
      L ∘L T ∘L R.adjoint ∧
    1 + ‖L‖ + ‖R‖ ≤ wholeScale n Q (Fintype.card ι) (Fintype.card ι) ∧ ‖T‖ ≤ ‖B‖ := by
  exact ⟨jointDesign_factor Q N a b x y f g B,
    add_le_add (add_le_add (le_refl _) (jointDesign_norm Q a x f hN ha hf))
      (jointDesign_norm Q b y g hN hb hg),jointMiddle_norm _ _⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {B t J : ℕ} {W V : Finset M.IncidenceRow}
local instance jointIndexFintype : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def bandDesign (first : Bool) (z : M.Point ℤ) (Q N : ℕ) (a : W → M.CellIndex J)
    (f : Fin n → W → ℂ) :=
  jointDesign Q N a ((M.physicalChart first z).integer ∘ M.localRow W) f

theorem joint_band (z : M.Point ℤ) {σ : M.Vertical (R := ℝ)}
    {U G : ℝ} {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    (h : M.TensorWindow B t N U G σ a b) (Q : ℕ)
    (f : Fin n → W → ℂ) (g : Fin n → V → ℂ)
    (hf : ∀ i r, ‖f i r‖ ≤ 1) (hg : ∀ i s, ‖g i s‖ ≤ 1) :
    let L := M.bandDesign true z Q N a f
    let R := M.bandDesign false z Q N b g
    let T := jointMiddle (Fin n) (M.physicalModel z B Q J)
    let m := Fintype.card (Option M.verticalIndices)
    M.modelBand f g B Q N a b = L ∘L T ∘L R.adjoint ∧
      1 + ‖L‖ + ‖R‖ ≤ wholeScale n Q m m ∧ ‖T‖ ≤ ‖M.cellOperator B J‖ := by
  intro L R T m
  obtain ⟨he,hn,ht⟩ := joint_synthesis a b ((M.physicalChart true z).integer ∘ M.localRow W)
    ((M.physicalChart false z).integer ∘ M.localRow V) f g (M.physicalModel z B Q J)
    h.nonempty h.leftCount h.rightCount hf hg
  rw [modelBand,← M.physicalSynthesis_model z]
  exact ⟨he,hn,ht.trans (M.physicalModel_bound z B Q J)⟩

theorem joint_band_constant (z : M.Point ℤ) (hB : M.IsIncidenceRadius B) (hJ : 0 < J)
    (u : EuclideanSpace ℂ (Fin n × M.IncidenceLabel Q)) :
    let T := jointMiddle (Fin n) (M.physicalModel z B Q J)
    T (constantCells _ u) = 0 ∧ T.adjoint (constantCells _ u) = 0 := by
  intro T
  constructor
  · exact jointMiddle_constant _ (fun v => (M.physicalModel_constant z hB hJ v).1) u
  · unfold T
    rw [jointMiddle_adjoint]
    exact jointMiddle_constant _ (fun v => (M.physicalModel_constant z hB hJ v).2) u

end GradedModel

end NilpotentActions
end

noncomputable section
open scoped Classical InnerProductSpace ComplexOrder
namespace NilpotentActions

variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ V] [CompleteSpace W] (L : V →L[ℂ] W) {η : ℝ}

def jointRoot (η : ℝ) : V →L[ℂ] V :=
  CFC.sqrt (L.adjoint ∘L L + (η:ℂ) • (1 : V →L[ℂ] V))

theorem jointRoot_adjoint (η : ℝ) : (jointRoot L η).adjoint = jointRoot L η := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  have hp : 0 ≤ jointRoot L η := CFC.sqrt_nonneg _
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).isSelfAdjoint.star_eq

theorem jointRoot_sq (hη : 0 ≤ η) (v : V) :
    jointRoot L η (jointRoot L η v) = regularizedGram L η v := by
  let A := L.adjoint ∘L L + (η:ℂ) • (1 : V →L[ℂ] V)
  have hA : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_adjoint_comp_self L).add
      (ContinuousLinearMap.isPositive_one.smul_of_nonneg (by exact_mod_cast hη)))
  have he : jointRoot L η * jointRoot L η = A :=
    (pow_two _).symm.trans (CFC.sq_sqrt A hA)
  exact DFunLike.congr_fun he v

theorem jointRoot_norm_sq (hη : 0 ≤ η) (v : V) :
    ‖jointRoot L η v‖^2 = ‖L v‖^2 + η*‖v‖^2 := by
  have h := (jointRoot L η).adjoint_inner_left v (jointRoot L η v)
  rw [jointRoot_adjoint,jointRoot_sq L hη] at h
  change ⟪L.adjoint (L v) + (η:ℂ) • v,v⟫_ℂ = _ at h
  rw [inner_add_left,inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  change (‖L v‖ : ℂ)^2 + (η:ℂ)*(‖v‖:ℂ)^2 = (‖jointRoot L η v‖:ℂ)^2 at h
  exact_mod_cast h.symm

theorem jointRoot_bound (hη : 0 ≤ η) (v : V) :
    ‖jointRoot L η v‖ ≤ ‖L v‖ + Real.sqrt η * ‖v‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [jointRoot_norm_sq L hη,add_sq,mul_pow,Real.sq_sqrt hη]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem jointRoot_comp (hη : 0 ≤ η) (B : X →L[ℂ] V) :
    ‖jointRoot L η ∘L B‖ ≤ ‖L ∘L B‖ + Real.sqrt η * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [add_mul,mul_assoc]
  exact (jointRoot_bound L hη (B v)).trans (add_le_add ((L ∘L B).le_opNorm _)
    (mul_le_mul_of_nonneg_left (B.le_opNorm _) (Real.sqrt_nonneg _)))

theorem jointRoot_comp_right [CompleteSpace X] (hη : 0 ≤ η) (B : V →L[ℂ] X) :
    ‖B ∘L jointRoot L η‖ ≤ ‖B ∘L L.adjoint‖ + Real.sqrt η * ‖B‖ := by
  have h := jointRoot_comp L hη B.adjoint
  rw [← ContinuousLinearMap.adjoint.norm_map (B ∘L jointRoot L η),
    ← ContinuousLinearMap.adjoint.norm_map (B ∘L L.adjoint),
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    jointRoot_adjoint,ContinuousLinearMap.adjoint_adjoint]
  simpa only [ContinuousLinearMap.adjoint.norm_map] using h

theorem jointRoot_both [CompleteSpace X] (R : V →L[ℂ] X) (D : V →L[ℂ] V) (hη : 0 ≤ η) :
    ‖jointRoot L η ∘L D ∘L jointRoot R η‖ ≤
      ‖L ∘L D ∘L R.adjoint‖ + ‖D‖*Real.sqrt η*(‖L‖+‖R‖+Real.sqrt η) := by
  have hr : ‖D ∘L R.adjoint‖ ≤ ‖D‖*‖R‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
      (congrArg (fun x => ‖D‖*x) (ContinuousLinearMap.adjoint.norm_map R))
  have h₁ : ‖(jointRoot L η ∘L D) ∘L R.adjoint‖ ≤
      ‖L ∘L D ∘L R.adjoint‖ + Real.sqrt η * (‖D‖*‖R‖) :=
    (jointRoot_comp L hη (D ∘L R.adjoint)).trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)))
  have h₂ := (jointRoot_comp L hη D).trans (add_le_add
    (ContinuousLinearMap.opNorm_comp_le _ _) (le_refl _))
  refine ((jointRoot_comp_right R hη (jointRoot L η ∘L D)).trans (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)))).trans_eq ?_
  ring

end NilpotentActions
end

noncomputable section
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {V W X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ V] [CompleteSpace W] [CompleteSpace X]

/-- The regularization loss is bounded on the full direct sum, without
a factor counting the slots of either list. -/
theorem joint_gram_norm
    (L : V →L[ℂ] W) (R : V →L[ℂ] X) (D : V →L[ℂ] V) (T : X →L[ℂ] W)
    {n Q b c : ℕ} {θ C H E : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hC : 0 ≤ C) (hD : ‖D‖ ≤ H) (hT : ‖T‖ ≤ C*θ)
    (hS : 1 + ‖L‖ + ‖R‖ ≤ wholeScale n Q b c)
    (hE : ‖T - L ∘L D ∘L R.adjoint‖ ≤ E) :
    let η := wholeEta θ n Q b c
    ‖jointRoot L η ∘L D ∘L jointRoot R η‖ ≤ (C+H+1)*(θ+E) := by
  intro η
  have hη : 0 < η := wholeEta_pos hθ _ _ _ _
  have hη₁ : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (wholeEta_le_one hθ hθ' _ _ _ _)
  have h₀ : 0 < wholeScale n Q b c := zero_lt_one.trans_le (one_le_wholeScale _ _ _ _)
  have hs : Real.sqrt η * (‖L‖+‖R‖+Real.sqrt η) ≤ θ := by
    refine (mul_le_mul_of_nonneg_left (le_trans ?_ hS) (Real.sqrt_nonneg _)).trans_eq ?_
    · linarith only [hη₁]
    · unfold η wholeEta
      rw [Real.sqrt_sq (div_pos hθ h₀).le,div_mul_cancel₀ _ h₀.ne']
  have hB : ‖L ∘L D ∘L R.adjoint‖ ≤ C*θ + E := by
    have h := norm_sub_le T (T - L ∘L D ∘L R.adjoint)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add hT hE)
  refine (jointRoot_both L R D hη.le).trans ?_
  rw [mul_assoc ‖D‖]
  have hH := (norm_nonneg _).trans hD
  have he := (norm_nonneg _).trans hE
  refine (add_le_add hB (mul_le_mul hD hs (by positivity) hH)).trans ?_
  nlinarith only [mul_nonneg (add_nonneg hC hH) he,hθ.le]

end NilpotentActions
end
