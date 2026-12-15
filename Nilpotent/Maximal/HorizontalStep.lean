module

public import Nilpotent.Maximal.PoweredLaw

/-!
# Horizontal step
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace NilpotentActions

theorem powerRoot {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (M : E →L[ℂ] F) (w : E) (k : ℕ) :
    ‖M w‖^(2*2^k) ≤ ‖((ContinuousLinearMap.adjoint M ∘L M)^ (2^k)) w‖ * ‖w‖^(2*2^k-1) := by
  let B := ContinuousLinearMap.adjoint M ∘L M
  have hB : IsSelfAdjoint B := by
    change ContinuousLinearMap.adjoint B = B
    simp [B]
  have hs (n : ℕ) : ‖(B^n) w‖^2 ≤ ‖(B^(n+n)) w‖*‖w‖ := by
    calc
      _ = ‖⟪(B^n) w,(B^n) w⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K,norm_pow]
      _ = ‖⟪(B^(n+n)) w,w⟫_ℂ‖ := by
        rw [← ContinuousLinearMap.adjoint_inner_left,show ContinuousLinearMap.adjoint (B^n) = B^n by
          change star (B^n) = B^n
          exact (hB.pow n).star_eq, pow_add]
        rfl
      _ ≤ _ := norm_inner_le_norm _ _
  change ‖M w‖^(2*2^k) ≤ ‖(B^(2^k)) w‖ * ‖w‖^(2*2^k-1)
  induction k with
  | zero =>
    simp only [pow_zero,mul_one,pow_one,Nat.reduceSub]
    calc
      _ = ‖⟪M w,M w⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K,norm_pow]
      _ = ‖⟪B w,w⟫_ℂ‖ := by rw [← ContinuousLinearMap.adjoint_inner_left]; rfl
      _ ≤ _ := norm_inner_le_norm _ _
  | succ k ih =>
    have hn : 0 < (2^k : ℕ) := pow_pos (by decide) _
    rw [pow_succ (2 : ℕ),show 2*(2^k*2) = (2*2^k)*2 by ring, pow_mul]
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ‖M w‖^(2*2^k)) ih 2
    refine hh.trans ?_
    rw [mul_pow,← pow_mul]
    apply (mul_le_mul_of_nonneg_right (hs (2^k)) (by positivity)).trans_eq
    rw [mul_assoc,← pow_succ',show 2^k+2^k = 2^k*2 by omega]
    have he : ((2*2^k-1)*2)+1 = (2*2^k)*2-1 := by omega
    rw [he]

end NilpotentActions
end

noncomputable section
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem composedPowerRoot (M D : H →L[ℂ] H) (j : ℕ) {A B : ℝ}
    (hA : ‖((M.adjoint ∘L M)^(2^j)) ∘L D‖ ≤ A) (hB : ‖D‖ ≤ B) :
    ‖M ∘L D‖ ≤ (A*B^(2*2^j-1))^(1/((2*2^j : ℕ) : ℝ)) := by
  let k : ℕ := 2*2^j
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  let C := A*B^(k-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPower : (C^(1/(k : ℝ)))^k = C := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hC,one_div,inv_mul_cancel₀ hk',Real.rpow_one]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hC _)
  intro f
  change ‖(M ∘L D) f‖ ≤ C^(1/(k : ℝ))*‖f‖
  apply le_of_pow_le_pow_left₀ (n := k) hk.ne' (by positivity)
  rw [mul_pow,hPower]
  change ‖M (D f)‖^k ≤ C*‖f‖^k
  have h₁ : ‖((M.adjoint ∘L M)^(2^j)) (D f)‖ ≤ A*‖f‖ :=
    ((((M.adjoint ∘L M)^(2^j)) ∘L D).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h₂ : ‖D f‖ ≤ B*‖f‖ := (D.le_opNorm f).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  calc
    _ ≤ ‖((M.adjoint ∘L M)^(2^j)) (D f)‖*‖D f‖^(k-1) := powerRoot M (D f) j
    _ ≤ (A*‖f‖)*(B*‖f‖)^(k-1) :=
      mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg _) h₂ _) (by positivity) (by positivity)
    _ = C*(‖f‖^(k-1)*‖f‖) := by rw [mul_pow]; dsimp only [C]; ring
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hk]

theorem horizontalApproximation_of_operators (M S T U A F G : H →L[ℂ] H) (j : ℕ) {C R ε : ℝ}
    (hS : ‖S‖ ≤ R) (hT : ‖T‖ ≤ R) (hU : ‖U‖ ≤ R)
    (h₁ : ‖((M.adjoint ∘L M)^(2^j)) ∘L (1-S)‖ ≤ C)
    (h₂ : ‖((M.adjoint ∘L M)^(2^j)) ∘L (U-T)‖ ≤ C)
    (hA : ‖M ∘L S-A‖ ≤ ε) (hF : ‖M ∘L T-F‖ ≤ ε) (hG : ‖M ∘L U-G‖ ≤ ε) :
    ‖M-A‖+‖G-F‖ ≤ 2*(C*(1+2*R)^(2*2^j-1))^(1/((2*2^j : ℕ) : ℝ))+3*ε := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hS
  let B := 1+2*R
  let D : ℝ := (C*B^(2*2^j-1))^(1/((2*2^j : ℕ) : ℝ))
  have hS' : ‖(1 : H →L[ℂ] H)-S‖ ≤ B := by
    refine (norm_sub_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le hS).trans ?_)
    dsimp [B]; linarith
  have hU' : ‖U-T‖ ≤ B := by
    refine (norm_sub_le _ _).trans ((add_le_add hU hT).trans ?_)
    dsimp [B]; linarith
  have hDef₁ : ‖M ∘L (1-S)‖ ≤ D := composedPowerRoot M (1-S) j h₁ hS'
  have hDef₂ : ‖M ∘L (U-T)‖ ≤ D := composedPowerRoot M (U-T) j h₂ hU'
  have he₁ : M-A = M ∘L (1-S)+(M ∘L S-A) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply,map_sub]
    abel
  have he₂ : G-F = M ∘L (U-T)+(G-M ∘L U)+(M ∘L T-F) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hW₁ : ‖M-A‖ ≤ D+ε := by
    rw [he₁]
    exact (norm_add_le _ _).trans (add_le_add hDef₁ hA)
  have hW₂ : ‖G-F‖ ≤ D+ε+ε := by
    rw [he₂]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hDef₂ (by rwa [norm_sub_rev]))) hF)
  exact (add_le_add hW₁ hW₂).trans_eq (by dsimp [D,B]; ring)

end NilpotentActions
end

noncomputable section
open MeasureTheory
open scoped Classical NNReal ENNReal InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev LatticeL2 := lp (fun _ : M.Point ℤ => ℂ) 2

theorem countablePoint : Countable (M.Point ℤ) := by
  letI := M.finiteIndex
  exact (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) by
    intro x y h; cases x; cases y; cases h; rfl).countable

theorem memLatticeL2_iff (f : M.Point ℤ → ℂ) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    Memℓp f 2 ↔ Integrable (fun z => ‖f z‖^2) Measure.count := by
  letI := M.countablePoint
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),integrable_count_iff]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _)]

theorem latticeL2_norm_sq (f : M.LatticeL2) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ‖f‖^2 = ∫ z, ‖f z‖^2 ∂Measure.count := by
  letI := M.countablePoint
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  have hf : Integrable (fun z => ‖f z‖^2) Measure.count := (M.memLatticeL2_iff f).mp f.property
  rw [integral_countable hf]
  simpa only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f

def countSampleLinear (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    M.LatticeL2 →ₗ[ℂ] M.LatticeL2 := by
  letI := M.finiteIndex
  letI := M.countablePoint
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : MeasurableMul₂ (M.Point ℤ) := ⟨measurable_of_countable _⟩
  letI : MeasurableInv (M.Point ℤ) := ⟨measurable_of_countable _⟩
  let K (z : M.Point ℤ) := k z.coord
  have hI := M.latticeL1_integrable_count k hk
  have hF (f : M.LatticeL2) : Integrable (fun z => ‖f z‖^2) Measure.count := (M.memLatticeL2_iff f).mp f.property
  have hf (f : M.LatticeL2) := M.countL2_pointwise_bound f (hF f)
  have hMem (f : M.LatticeL2) : Memℓp (leftSample Measure.count K f) 2 :=
    (M.memLatticeL2_iff _).mpr ((leftSample_l2_sq Measure.count hI (measurable_of_countable K)
      (measurable_of_countable _) (hF f)).1)
  refine {
    toFun f := ⟨leftSample Measure.count K f,hMem f⟩
    map_add' := ?_
    map_smul' := ?_
  }
  · intro f g
    ext z
    change (∫ a, K a*(f (a*z)+g (a*z)) ∂Measure.count) =
      (∫ a, K a*f (a*z) ∂Measure.count)+(∫ a, K a*g (a*z) ∂Measure.count)
    simp only [mul_add]
    exact integral_add (M.countKernelPair_integrable K f z hI (hf f)) (M.countKernelPair_integrable K g z hI (hf g))
  · intro c f
    ext z
    change (∫ a, K a*(c*f (a*z)) ∂Measure.count) = c*(∫ a, K a*f (a*z) ∂Measure.count)
    simp only [mul_left_comm (K _),integral_const_mul]

theorem countSampleLinear_bound (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) (f : M.LatticeL2) :
    ‖M.countSampleLinear k hk f‖ ≤ A*‖f‖ := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  have hA : 0 ≤ A := (tsum_nonneg fun _ => norm_nonneg _).trans hk.2
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow,M.latticeL2_norm_sq,M.latticeL2_norm_sq]
  exact M.latticeL1_sample_l2_sq k hk f ((M.memLatticeL2_iff f).mp f.property)

def countSampleOperator (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    M.LatticeL2 →L[ℂ] M.LatticeL2 :=
  (M.countSampleLinear k hk).mkContinuous A (M.countSampleLinear_bound k hk)

theorem countSampleOperator_norm (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    ‖M.countSampleOperator k hk‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ ((tsum_nonneg fun _ => norm_nonneg _).trans hk.2) (M.countSampleLinear_bound k hk)

theorem countSampleOperator_apply (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A)
    (f : M.LatticeL2) (x : M.Point ℤ) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    (M.countSampleOperator k hk f) x = leftSample Measure.count (fun z : M.Point ℤ => k z.coord) f x := rfl

theorem countSample_apply_finset (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A)
    (X : Finset (M.Point ℤ)) (f : M.LatticeL2) (hf : ∀ x ∉ X, f x = 0) (x : M.Point ℤ) :
    M.countSampleOperator k hk f x = ∑ y ∈ X, k (y*x⁻¹).coord*f y := by
  letI := M.finiteIndex
  letI := M.countablePoint
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  let e := Equiv.mulRight x⁻¹
  let T := X.map e.toEmbedding
  let F (z : M.Point ℤ) := k z.coord*f (z*x)
  have hF (z) (hz : z ∉ T) : F z = 0 := by
    have h : z*x ∉ X := by
      intro h
      exact hz (Finset.mem_map.mpr ⟨z*x,h,mul_inv_cancel_right _ _⟩)
    simp only [F,hf _ h,mul_zero]
  have hInt : Integrable F Measure.count := integrable_count_iff.mpr
    (summable_of_ne_finset_zero fun z hz => by rw [hF z hz,norm_zero])
  rw [M.countSampleOperator_apply]
  change (∫ z, F z ∂Measure.count) = _
  rw [integral_countable hInt]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  rw [tsum_eq_sum hF,Finset.sum_map]
  exact Finset.sum_congr rfl fun y _ => by change k (y*x⁻¹).coord*f (y*x⁻¹*x) = _; rw [inv_mul_cancel_right]

theorem latticeL2_window_norm (X : Finset (M.Point ℤ)) (f : M.LatticeL2) (hf : ∀ x ∉ X, f x = 0) :
    ‖WithLp.toLp 2 (fun x : X => f x.val)‖ = ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have he (f : M.LatticeL2) : ‖f‖^2 = ∑' x, ‖f x‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.norm_rpow_eq_tsum hp f
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [EuclideanSpace.norm_sq_eq,he,tsum_eq_sum (s := X) (fun x hx => by rw [hf x hx,norm_zero,zero_pow (by decide)]),
    Finset.sum_subtype X (fun _ => Iff.rfl)]

theorem countSample_inner_finset (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A)
    (X Y : Finset (M.Point ℤ)) (f g : M.LatticeL2) (hf : ∀ x ∉ X, f x = 0) (hg : ∀ y ∉ Y, g y = 0) :
    ⟪f,M.countSampleOperator k hk g⟫_ℂ = kernelPair X Y (fun z : M.Point ℤ => k z.coord) f g := by
  rw [lp.inner_eq_tsum,tsum_eq_sum (s := X)]
  · unfold kernelPair
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [RCLike.inner_apply',M.countSample_apply_finset k hk Y g hg]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp only [starRingEnd_apply]; ring
  · intro x hx
    rw [hf x hx,inner_zero_left]

private theorem dense_latticeL2_finite : Dense {f : M.LatticeL2 | ∃ X : Finset (M.Point ℤ), ∀ x ∉ X, f x = 0} := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) f) ?_
  exact Filter.Eventually.of_forall fun X => ⟨X,fun x hx => by
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
    exact Finset.sum_eq_zero fun y hy => by
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      simp [Pi.single,Function.update,hxy]⟩

set_option maxHeartbeats 1700000 in
theorem countSampleOperator_norm_fromWindows (k : (M.Index → ℤ) → ℂ) {A B : ℝ}
    (hk : M.latticeL1 k A) (hB : 0 ≤ B)
    (hWin : ∀ (X Y : Finset (M.Point ℤ)) (f g : M.Point ℤ → ℂ),
      (∀ x ∉ X, f x = 0) → (∀ y ∉ Y, g y = 0) →
      ‖kernelPair X Y (fun z : M.Point ℤ => k z.coord) f g‖ ≤
        B*‖WithLp.toLp 2 (fun x : X => f x.val)‖*‖WithLp.toLp 2 (fun y : Y => g y.val)‖) :
    ‖M.countSampleOperator k hk‖ ≤ B := by
  let T := M.countSampleOperator k hk
  let F := {f : M.LatticeL2 | ∃ X : Finset (M.Point ℤ), ∀ x ∉ X, f x = 0}
  have hDense : Dense F := M.dense_latticeL2_finite
  have hPair (f g : M.LatticeL2) : ‖⟪f,T g⟫_ℂ‖ ≤ B*‖f‖*‖g‖ := by
    refine hDense.induction ?_ (isClosed_le (continuous_const.inner (T.continuous)).norm
      ((continuous_const.mul continuous_const).mul continuous_norm)) g
    intro g hg
    refine hDense.induction ?_ (isClosed_le (continuous_id.inner continuous_const).norm
      ((continuous_const.mul continuous_norm).mul continuous_const)) f
    intro f hf
    obtain ⟨X,hX⟩ := hf
    obtain ⟨Y,hY⟩ := hg
    rw [show T = M.countSampleOperator k hk from rfl,M.countSample_inner_finset k hk X Y f g hX hY]
    exact (hWin X Y f g hX hY).trans_eq (by rw [M.latticeL2_window_norm X f hX,M.latticeL2_window_norm Y g hY])
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  change ‖T f‖ ≤ B*‖f‖
  by_cases h : ‖T f‖ = 0
  · rw [h]; positivity
  · have hh := hPair (T f) f
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
    have h' : ‖T f‖*‖T f‖ ≤ (B*‖f‖)*‖T f‖ := by rw [← pow_two]; exact hh.trans_eq (by ring)
    exact le_of_mul_le_mul_right h' (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

theorem latticeOrderDelta_common {r s : ℕ} [NeZero r] (hs : 0 < s) (hDiv : s ∣ r)
    (z : M.Index → ℤ) : M.latticeOrderDelta s z = M.orderDelta s (M.reduceMod r ⟨z⟩) := by
  letI : NeZero s := ⟨hs.ne'⟩
  rw [latticeOrderDelta,dif_pos hs,M.orderDelta_reducePeriod hDiv]
  have he : M.reduceMod r (⟨z⟩ : M.Point ℤ) = M.reduceIntegerPoint r ⟨z⟩ := by ext i; rfl
  rw [he,M.reducePeriod_integer]

theorem countSampleProjectedCutoff_norm {R : ℝ} (hR : 1 ≤ R) (ρ : (M.Index → ℝ) → ℝ) {L : ℝ≥0}
    (hL : letI := M.finiteIndex; LipschitzWith L ρ)
    (hS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0)
    (hP : ∀ x, 0 ≤ ρ x) (hInt : letI := M.finiteIndex; (∫ x, ρ x) = 1) :
    letI := M.finiteIndex
    ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile Q ρ x : ℂ)
      ∀ {A A₀ : ℝ} (hk : M.latticeL1 (M.sampledProjectedCutoff t l Q) A)
        (hk₀ : M.latticeL1 (M.sampledProjectedCutoff t l 1) A₀),
      ‖M.countSampleOperator _ hk‖ ≤ 3+8*(Fintype.card M.Index : ℝ) ∧
        ‖M.countSampleOperator _ hk₀‖ ≤ 2 := by
  letI := M.finiteIndex
  obtain ⟨C,hC,p,h⟩ := M.auxBound hR ρ hL hS hP hInt
  refine ⟨C,hC,p,?_⟩
  intro Q hQ t ht l A A₀ hk hk₀
  let r := Q.factorial
  letI : NeZero r := ⟨(Nat.factorial_pos Q).ne'⟩
  have hd (s) (hs : s ∈ Finset.Icc 1 Q) : s ∣ r := Nat.dvd_factorial (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  have he (z : M.Point ℤ) : M.sampledProjectedCutoff t l Q z.coord =
      M.sampledProfile t l (fun _ => 1) z.coord*(∑ q ∈ Finset.Icc 1 Q, M.orderDelta q (M.reduceMod r z)) := by
    unfold sampledProjectedCutoff sampledProfile
    rw [mul_one]
    apply congrArg _
    refine Finset.sum_congr rfl fun q hq => ?_
    have hQ₀ := (Finset.mem_Icc.mp hq).1
    have hh := M.latticeOrderDelta_common hQ₀ (hd q hq) z.coord
    exact hh
  constructor
  · refine M.countSampleOperator_norm_fromWindows _ hk (by positivity) fun X Y f g hf hg => ?_
    have hp := (h hQ hd ht X Y f g hf hg).2
    simp_rw [he]
    exact hp.trans_eq (mul_assoc _ _ _).symm
  · refine M.countSampleOperator_norm_fromWindows _ hk₀ (by norm_num) fun X Y f g hf hg => ?_
    have hp := (h hQ hd ht X Y f g hf hg).1
    simp_rw [M.sampledProjectedCutoff_one]
    exact hp.trans_eq (mul_assoc _ _ _).symm

theorem countSampleOperator_comp (k l : (M.Index → ℤ) → ℂ) {A B : ℝ}
    (hk : M.latticeL1 k A) (hl : M.latticeL1 l B) :
    M.countSampleOperator k hk ∘L M.countSampleOperator l hl =
      M.countSampleOperator (fun z => M.indexedSampleConvolution k l ⟨z⟩) (M.indexedSampleConvolution_l1 k l hk hl).1 := by
  letI := M.finiteIndex
  letI := M.countablePoint
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : MeasurableMul₂ (M.Point ℤ) := ⟨measurable_of_countable _⟩
  letI : MeasurableInv (M.Point ℤ) := ⟨measurable_of_countable _⟩
  ext f x
  simp only [ContinuousLinearMap.comp_apply,M.countSampleOperator_apply]
  have hf := (M.memLatticeL2_iff f).mp f.property
  have hStep : ((M.countSampleOperator l hl f : M.LatticeL2) : M.Point ℤ → ℂ) =
      leftSample Measure.count (fun z : M.Point ℤ => l z.coord) f :=
    funext (M.countSampleOperator_apply l hl f)
  rw [hStep]
  rw [leftSample_comp Measure.count (M.latticeL1_integrable_count k hk) (M.latticeL1_integrable_count l hl)
    (measurable_of_countable _) (Real.sqrt_nonneg _) (M.countL2_pointwise_bound f hf)]
  have hh (a : M.Point ℤ) : sampleConvolution Measure.count (fun z : M.Point ℤ => k z.coord)
      (fun z : M.Point ℤ => l z.coord) a = M.indexedSampleConvolution k l ⟨a.coord⟩ := by
    rw [M.indexedSampleConvolution_count k l hk hl]
  simp only [leftSample,hh]

def indexedSampleAdjoint (k : (M.Index → ℤ) → ℂ) (z : M.Index → ℤ) : ℂ :=
  star (k ((⟨z⟩ : M.Point ℤ)⁻¹).coord)

theorem indexedSampleAdjoint_l1 (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    M.latticeL1 (M.indexedSampleAdjoint k) A := by
  let e : (M.Index → ℤ) ≃ (M.Index → ℤ) := {
    toFun := fun z => ((⟨z⟩ : M.Point ℤ)⁻¹).coord
    invFun := fun z => ((⟨z⟩ : M.Point ℤ)⁻¹).coord
    left_inv := fun z => congrArg Point.coord (inv_inv (⟨z⟩ : M.Point ℤ))
    right_inv := fun z => congrArg Point.coord (inv_inv (⟨z⟩ : M.Point ℤ))
  }
  let h (z : M.Index → ℤ) := ‖k z‖
  have he (z) : ‖M.indexedSampleAdjoint k z‖ = h (e z) := norm_star _
  simp only [latticeL1,he]
  exact ⟨e.summable_iff.mpr hk.1,(e.tsum_eq h).le.trans hk.2⟩

theorem countSampleOperator_adjoint (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    (M.countSampleOperator k hk).adjoint = M.countSampleOperator (M.indexedSampleAdjoint k) (M.indexedSampleAdjoint_l1 k hk) := by
  let T := M.countSampleOperator k hk
  let k' := M.indexedSampleAdjoint k
  let hk' := M.indexedSampleAdjoint_l1 k hk
  let U := M.countSampleOperator k' hk'
  change T.adjoint = U
  apply lp.ext_continuousLinearMap (p := 2) (by norm_num)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  ext x
  change (T.adjoint (lp.single 2 i c)) x = (U (lp.single 2 i c)) x
  have hF (i : M.Point ℤ) (a : ℂ) : ∀ z ∉ ({i} : Finset (M.Point ℤ)), (lp.single (E := fun _ : M.Point ℤ => ℂ) 2 i a) z = 0 := by
    intro z hz
    rw [lp.single_apply,Pi.single_eq_of_ne (fun h => hz (Finset.mem_singleton.mpr h))]
  have hT : (T (lp.single 2 x 1)) i = k (x*i⁻¹).coord := by
    rw [show T = M.countSampleOperator k hk from rfl,M.countSample_apply_finset k hk {x} _ (hF x 1),Finset.sum_singleton]
    rw [lp.single_apply,Pi.single_eq_same,mul_one]
  have hU : (U (lp.single 2 i c)) x = k' (i*x⁻¹).coord*c := by
    rw [show U = M.countSampleOperator k' hk' from rfl,M.countSample_apply_finset k' hk' {i} _ (hF i c),Finset.sum_singleton]
    rw [lp.single_apply,Pi.single_eq_same]
  rw [hU]
  calc
    _ = ⟪lp.single 2 x (1 : ℂ),T.adjoint (lp.single 2 i c)⟫_ℂ := by
      rw [lp.inner_single_left,RCLike.inner_apply']; simp
    _ = ⟪T (lp.single 2 x (1 : ℂ)),lp.single 2 i c⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = _ := by
      rw [lp.inner_single_right,RCLike.inner_apply',hT]
      change star (k (x*i⁻¹).coord)*c = star (k ((i*x⁻¹)⁻¹).coord)*c
      rw [mul_inv_rev,inv_inv]

theorem countSampleOperator_sub (k l : (M.Index → ℤ) → ℂ) {A B D : ℝ}
    (hk : M.latticeL1 k A) (hl : M.latticeL1 l B) (hD : M.latticeL1 (fun z => k z-l z) D) :
    M.countSampleOperator k hk-M.countSampleOperator l hl = M.countSampleOperator (fun z => k z-l z) hD := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  ext f x
  simp only [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,M.countSampleOperator_apply]
  have hf := M.countL2_pointwise_bound f ((M.memLatticeL2_iff f).mp f.property)
  unfold leftSample
  simp only [sub_mul]
  exact (integral_sub
    (M.countKernelPair_integrable _ f x (M.latticeL1_integrable_count k hk) hf)
    (M.countKernelPair_integrable _ f x (M.latticeL1_integrable_count l hl) hf)).symm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

def horizontalStepKernel (ψ : ℝ → ℝ) (B t : ℝ) (z : M.Index → ℤ) : ℂ :=
  M.normalizedHorizontalWordFiber horizontalDirectLetters ψ t B ⟨z⟩

theorem horizontalStepKernel_l1 (ψ : ℝ → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) : M.latticeL1 (M.horizontalStepKernel ψ B t) 1 := by
  obtain ⟨hs,hsum⟩ := M.normalizedHorizontalWordFiber_norm_sum horizontalDirectLetters ψ hψ
    (sampledHorizontalMass_pos ψ hB ht hψ h0)
  exact ⟨hs,hsum.le⟩

theorem horizontalStepKernel_apply (ψ : ℝ → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (f : M.LatticeL2) (g : M.Point ℤ) :
    M.countSampleOperator (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ hB ht hψ h0) f g =
      M.sampledHorizontalAverage ψ B t f g := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  rw [M.countSampleOperator_apply]
  change leftSample Measure.count (M.normalizedHorizontalWordFiber horizontalDirectLetters ψ t B) f g = _
  rw [M.normalizedHorizontalWordFiber_leftSample, M.sampledHorizontalAverage_eq_direct]
  rfl

theorem horizontalStepKernel_adjoint_apply (ψ : ℝ → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (f : M.LatticeL2) (g : M.Point ℤ) :
    (M.countSampleOperator (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ hB ht hψ h0)).adjoint f g =
      M.sampledHorizontalInverse ψ B t f g := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  rw [M.countSampleOperator_adjoint,M.countSampleOperator_apply]
  have hK (x : M.Point ℤ) : M.indexedSampleAdjoint (M.horizontalStepKernel ψ B t) x.coord =
      M.normalizedHorizontalWordFiber (invertSignedWord horizontalDirectLetters) ψ t B x := by
    have hw (u : Fin 2 → ℤ) : M.wordPoint (invertSignedWord horizontalDirectLetters) u =
        (M.wordPoint horizontalDirectLetters u)⁻¹ := signedWordValue_invert _ _ _ _
    have hx : (⟨x.coord⟩ : M.Point ℤ) = x := by cases x; rfl
    have hInv : (⟨(x⁻¹).coord⟩ : M.Point ℤ) = x⁻¹ := by cases (x⁻¹ : M.Point ℤ); rfl
    unfold indexedSampleAdjoint horizontalStepKernel normalizedHorizontalWordFiber
    simp only [hx,hInv,star_mul,star_inv₀,star_pow,Complex.star_def,Complex.conj_ofReal,star_sum,star_prod,hw,inv_eq_iff_eq_inv]
    ring
  simp_rw [hK]
  rw [M.normalizedHorizontalWordFiber_leftSample]
  rfl

set_option maxHeartbeats 1200000 in
theorem indexedSampleConvolution_word {n : ℕ} (w : List (SignedLetter n)) (ψ : ℝ → ℝ) (t B : ℝ)
    (l : (M.Index → ℤ) → ℂ) (g : M.Point ℤ) :
    M.indexedSampleConvolution (fun z => M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩) l g =
      ((sampledHorizontalMass ψ B t : ℂ)^n)⁻¹*∑ z ∈ wordBox n t B,
        (∏ i : Fin n, (ψ ((z i : ℝ)/t) : ℂ))*l (g*(M.wordPoint w z)⁻¹).coord := by
  let Z := wordBox n t B
  let e (z : Fin n → ℤ) := (M.wordPoint w z).coord
  let T := Z.image e
  let k (z : M.Index → ℤ) := M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩
  let c := ((sampledHorizontalMass ψ B t : ℂ)^n)⁻¹
  let F (z : Fin n → ℤ) := (∏ i : Fin n, (ψ ((z i : ℝ)/t) : ℂ))*l (g*(M.wordPoint w z)⁻¹).coord
  have hOut (z) (hz : z ∉ T) : k z = 0 := by
    have hEmpty : Z.filter (fun u => M.wordPoint w u = ⟨z⟩) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hz (mem_image.mpr ⟨u,(mem_filter.mp hu).1,congrArg Point.coord (mem_filter.mp hu).2⟩)
    change c*(∑ u ∈ Z.filter (fun u => M.wordPoint w u = ⟨z⟩), ∏ i, (ψ ((u i : ℝ)/t) : ℂ)) = 0
    rw [hEmpty,sum_empty,mul_zero]
  have hFiber (z : M.Index → ℤ) : (Z.filter (fun u => M.wordPoint w u = ⟨z⟩)) = Z.filter (fun u => e u = z) := by
    ext u
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨congrArg Point.coord,Point.ext⟩
  have hLocal (z : M.Index → ℤ) : k z*l (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord = c*∑ u ∈ Z.filter (fun u => e u = z), F u := by
    change (c*(∑ u ∈ Z.filter (fun u => M.wordPoint w u = ⟨z⟩), ∏ i, (ψ ((u i : ℝ)/t) : ℂ)))*_ = _
    rw [mul_assoc,sum_mul]
    congr 1
    refine sum_congr (hFiber z) fun u hu => ?_
    dsimp only [F]
    have hh : M.wordPoint w u = (⟨z⟩ : M.Point ℤ) := Point.ext (mem_filter.mp hu).2
    rw [hh]
  rw [M.indexedSampleConvolution_eq_sum T k l hOut]
  simp only [hLocal,← mul_sum]
  exact congrArg (c * ·) (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem e hz) F)

theorem directWordParameterPoint (z : Fin 2 → ℤ) :
    M.wordPoint horizontalDirectLetters z = M.horizontalParameterPoint z := by
  simp [wordPoint,horizontalDirectLetters,signedWordValue,SignedLetter.value,horizontalParameterPoint,horizontalPoint]

theorem sampledHorizontalPair_eq_wordConvolution {r : ℕ} (ψ : ℝ → ℝ) (B t : ℝ)
    (l : (M.Index → ℝ) → ℂ) (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ) :
    M.sampledHorizontalPair ψ B t l v g =
      M.indexedSampleConvolution (M.horizontalStepKernel ψ B t)
        (M.sampledProfile t l (fun z => v (M.reduceIntegerPoint r ⟨z⟩))) g := by
  unfold horizontalStepKernel
  rw [M.indexedSampleConvolution_word]
  simp only [M.directWordParameterPoint,sampledHorizontalPair]

def horizontalProfile (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ) (x : M.Index → ℝ) : ℂ :=
  letI := M.finiteIndex
  ∫ u, M.horizontalParameterIntegrand (horizontalWeight ψ 2) l ⟨x⟩ u

def horizontalLiftOrder (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ) (t : ℝ) (q : ℕ) (z : M.Index → ℤ) : ℂ :=
  if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    M.horizontalPairLift t (horizontalWeight ψ 2) l (M.orderDelta (r := q) q) ⟨z⟩
  else 0

def horizontalLiftSum (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ) (t : ℝ) (Q : ℕ) (z : M.Index → ℤ) : ℂ :=
  ∑ q ∈ Icc 1 Q, M.horizontalLiftOrder ψ l t q z

def finZModEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun a := (a.val : ZMod q)
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  right_inv := ZMod.natCast_zmod_val

theorem horizontalPairLift_delta {q : ℕ} [NeZero q] (s : ℕ) (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ)
    (t : ℝ) (z : M.Index → ℤ) :
    M.horizontalPairLift t (horizontalWeight ψ 2) l (M.orderDelta (r := q) s) ⟨z⟩ =
      M.sampledProfile t (M.horizontalProfile ψ l)
        (fun a => M.horizontalOrderDensity s (M.reduceIntegerPoint q ⟨a⟩)) z := by
  letI := M.finiteIndex
  let E := ((Equiv.piCongrRight fun _ : Fin 2 => finZModEquiv q).trans (finTwoArrowEquiv (ZMod q))).trans (Equiv.prodComm _ _)
  let g := M.reduceIntegerPoint q (⟨z⟩ : M.Point ℤ)
  let D (a : ZMod q × ZMod q) := M.orderDelta s (g*(M.horizontalPoint a.1 a.2)⁻¹)
  have hSum : (∑ b : Fin 2 → Fin q, M.horizontalParameterPeriodic (M.orderDelta (r := q) s) ⟨z⟩ b) =
      ∑ a : ZMod q × ZMod q, D a := Equiv.sum_comp E D
  have hD : (((q : ℂ)^2)⁻¹*(∑ b : Fin 2 → Fin q, M.horizontalParameterPeriodic (M.orderDelta (r := q) s) ⟨z⟩ b)) =
      M.horizontalOrderDensity s g := by
    rw [hSum,M.horizontalOrderDensity_avg]
    simp only [zpow_neg,zpow_ofNat,D]
  dsimp only [horizontalPairLift,sampledProfile,horizontalProfile]
  rw [hD]
  have he : M.scaledRealPoint t (⟨z⟩ : M.Point ℤ) = ⟨meshNode (M.profileSpacing t) 0 z⟩ := by
    ext i
    exact congrFun (M.scaledRealPoint_coord t ⟨z⟩) i
  rw [he,mul_assoc]

theorem horizontalLiftSum_one (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ) (t : ℝ) (z : M.Index → ℤ) :
    M.horizontalLiftSum ψ l t 1 z = M.sampledProfile t (M.horizontalProfile ψ l) (fun _ => 1) z := by
  letI : NeZero (1 : ℕ) := ⟨by decide⟩
  rw [horizontalLiftSum,Icc_self,sum_singleton,horizontalLiftOrder,dif_pos (by decide : 0 < (1 : ℕ)),M.horizontalPairLift_delta]
  have hD (a : M.Index → ℤ) : M.horizontalOrderDensity 1 (M.reduceIntegerPoint 1 ⟨a⟩) = 1 := by
    rw [M.horizontalOrderDensity_avg]
    have hΔ (z : M.Point (ZMod 1)) : M.orderDelta 1 z = 1 := by
      obtain ⟨a,ha⟩ := M.reduceIntegerPoint_surjective (r := 1) z
      have he := M.latticeOrderDelta_one a.coord
      rw [latticeOrderDelta,dif_pos (by decide : 0 < (1 : ℕ))] at he
      change M.reduceIntegerPoint 1 (⟨a.coord⟩ : M.Point ℤ) = z at ha
      exact ha ▸ he
    simp only [hΔ,Nat.cast_one,one_zpow,one_mul]
    simp
  simp only [hD]

theorem indexedSampleConvolution_horizontalProjection (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ)
    (t B : ℝ) (Q : ℕ) (g : M.Point ℤ) :
    M.indexedSampleConvolution (M.horizontalStepKernel ψ B t) (M.sampledProjectedCutoff t l Q) g =
      ∑ q ∈ Icc 1 Q, if h : 0 < q then
        letI : NeZero q := ⟨h.ne'⟩
        M.sampledHorizontalPair ψ B t l (M.orderDelta (r := q) q) g else 0 := by
  let v (q : ℕ) := M.sampledProfile t l (M.latticeOrderDelta q)
  have hV (z : M.Index → ℤ) : M.sampledProjectedCutoff t l Q z = ∑ q ∈ Icc 1 Q, v q z := by
    simp only [sampledProjectedCutoff,sampledProfile,v,mul_sum]
  unfold horizontalStepKernel
  rw [M.indexedSampleConvolution_word]
  simp only [hV,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hq₀ : 0 < q := (mem_Icc.mp hq).1
  letI : NeZero q := ⟨hq₀.ne'⟩
  have he : M.latticeOrderDelta q = fun a => M.orderDelta (r := q) q (M.reduceIntegerPoint q ⟨a⟩) :=
    funext fun a => by rw [latticeOrderDelta,dif_pos hq₀]
  simp only [sampledHorizontalPair,v,he,dif_pos hq₀,mul_sum,M.directWordParameterPoint]

set_option maxHeartbeats 1400000 in
theorem horizontalProjectionApprox_kernel {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hsψ : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ (l : (M.Index → ℝ) → ℂ) (L N : ℝ≥0), LipschitzWith L l →
      (∀ x, ‖l x‖ ≤ N) → (∀ x, R < ‖x‖ → l x = 0) →
      ∀ {t : ℝ} {Q : ℕ}, 1 ≤ t → (Q : ℝ) ≤ t →
        M.latticeL1 (fun z => M.indexedSampleConvolution (M.horizontalStepKernel ψ B t)
          (M.sampledProjectedCutoff t l Q) ⟨z⟩-M.horizontalLiftSum ψ l t Q z)
          (C*((N+L : ℝ≥0) : ℝ)*(Q : ℝ)^(Fintype.card M.Index+2)/t) := by
  letI := M.finiteIndex
  obtain ⟨C,hC,hList⟩ := M.sampledHorizontal_list hB hR ψ hd hψ h0 hsψ
  refine ⟨C,hC,?_⟩
  intro l L N hl hN hs t Q ht hQt
  let J := Icc (1 : ℕ) Q
  let r (j : J) := j.val
  have hR' (j : J) : 0 < r j ∧ r j ≤ Q := mem_Icc.mp j.property
  let v (j : J) : M.Point (ZMod (r j)) → ℂ := by
    letI : NeZero (r j) := ⟨(hR' j).1.ne'⟩
    exact M.orderDelta (r := r j) (r j)
  let K : ℝ≥0 := (Q : ℝ≥0)^Fintype.card M.Index
  have hV (j : J) (x : M.Point (ZMod (r j))) : ‖v j x‖ ≤ K := by
    letI : NeZero (r j) := ⟨(hR' j).1.ne'⟩
    refine (M.norm_orderDelta_le (r j) x).trans ?_
    change _ ≤ (Q : ℝ)^Fintype.card M.Index
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hR' j).2) _
  have h := hList r hR' l L N K hl hN hs v hV ht hQt
  let T (q : ℕ) (g : M.Point ℤ) := if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    M.sampledHorizontalPair ψ B t l (M.orderDelta (r := q) q) g else 0
  have hEq (z : M.Index → ℤ) : M.indexedSampleConvolution (M.horizontalStepKernel ψ B t)
      (M.sampledProjectedCutoff t l Q) ⟨z⟩-M.horizontalLiftSum ψ l t Q z =
        ∑ j : J, (M.sampledHorizontalPair ψ B t l (v j) ⟨z⟩-
          M.horizontalPairLift t (horizontalWeight ψ 2) l (v j) ⟨z⟩) := by
    rw [M.indexedSampleConvolution_horizontalProjection,horizontalLiftSum]
    change (∑ q ∈ J, T q ⟨z⟩)-(∑ q ∈ J, M.horizontalLiftOrder ψ l t q z) = _
    rw [← sum_sub_distrib,Finset.sum_subtype J (fun _ => Iff.rfl)]
    refine sum_congr rfl fun j _ => ?_
    simp only [T,horizontalLiftOrder,v,r,dif_pos (hR' j).1]
  simp_rw [hEq]
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [Fintype.card_coe,show J.card = Q by simp [J,Nat.card_Icc]]
  simp only [K,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
  ring

theorem horizontalStep_normalPower_apply (ψ : ℝ → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (m : ℕ) (f : M.LatticeL2) (x : M.Point ℤ) :
    let T := M.countSampleOperator (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ hB ht hψ h0)
    ((T.adjoint ∘L T)^m) f x =
      (M.sampledHorizontalInverse ψ B t ∘ M.sampledHorizontalAverage ψ B t)^[m] f x := by
  intro T
  let B' := T.adjoint ∘L T
  let N := M.sampledHorizontalInverse ψ B t ∘ M.sampledHorizontalAverage ψ B t
  have hB' : Function.Semiconj (fun f : M.LatticeL2 => (f : M.Point ℤ → ℂ)) B' N := by
    intro g
    funext y
    change (T.adjoint (T g)) y = M.sampledHorizontalInverse ψ B t (M.sampledHorizontalAverage ψ B t g) y
    have hT : ((T g : M.LatticeL2) : M.Point ℤ → ℂ) = M.sampledHorizontalAverage ψ B t g :=
      funext (M.horizontalStepKernel_apply ψ hB ht hψ h0 g)
    rw [show T = M.countSampleOperator (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ hB ht hψ h0) from rfl]
    rw [M.horizontalStepKernel_adjoint_apply ψ hB ht hψ h0,hT]
  change (B'^m) f x = N^[m] f x
  rw [IsNPowApplyEqIterate.pow_apply_eq_iterate]
  exact congrFun (hB'.iterate_right m f) x

theorem horizontalStep_normalPower_kernel {m n : ℕ} (he : 4*m = n+1)
    (ψ : ℝ → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {A : ℝ}
    (hWord : M.latticeL1 (fun z => M.normalizedHorizontalWordFiber
      ((horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))) ψ t B ⟨z⟩) A) :
    let T := M.countSampleOperator (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ hB ht hψ h0)
    (T.adjoint ∘L T)^m = M.countSampleOperator _ hWord := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  intro T
  ext f x
  rw [M.countSampleOperator_apply]
  change ((T.adjoint ∘L T)^m) f x = leftSample Measure.count
    (M.normalizedHorizontalWordFiber ((horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))) ψ t B) f x
  exact (M.horizontalStep_normalPower_apply ψ hB ht hψ h0 m f x).trans
    (M.normalizedHorizontalWordFiber_normalPower he ψ B t f x).symm

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 1600000 in
theorem horizontalLiftError {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hL : letI := M.finiteIndex; LipschitzWith L ρ)
    (hN : ∀ x, ‖ρ x‖ ≤ N) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∃ p : ℕ, ∀ {Q S U : ℕ}, 2 ≤ Q → S ≤ Q → Q ≤ U → U ≤ 2*Q →
      ∀ {t : ℝ}, (Q : ℝ)^p ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile U ρ x : ℂ)
      M.latticeL1 (fun z => M.indexedSampleConvolution (M.horizontalStepKernel ψ B t)
        (M.sampledProjectedCutoff t l S) ⟨z⟩-M.horizontalLiftSum ψ l t S z) (C/(Q : ℝ)) := by
  letI := M.finiteIndex
  obtain ⟨C,hC,hApprox⟩ := M.horizontalProjectionApprox_kernel hB hR ψ hd hψ h0 hψS
  let n := Fintype.card M.Index
  let e := M.homogeneousDimension+d
  let p := e+n+3
  let A := C*((N+L : ℝ≥0) : ℝ)*(2 : ℝ)^e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,p,?_⟩
  intro Q S U hQ hSQ hQU hU t ht l
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hU₁ : (1 : ℝ) ≤ U := hQ₁.trans (by exact_mod_cast hQU)
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  have htQ : (Q : ℝ) ≤ t := by
    have hp : 1 ≤ p := by dsimp [p]; omega
    exact (by simpa using pow_le_pow_right₀ hQ₁ hp : (Q : ℝ) ≤ (Q : ℝ)^p).trans ht
  let u : ℝ≥0 := U
  have hu : 1 ≤ u := hU₁
  let Lu : ℝ≥0 := u^M.homogeneousDimension*(L*u^d)
  let Nu : ℝ≥0 := u^M.homogeneousDimension*N
  have hLip : LipschitzWith Lu l := by
    have h := M.dilatedProfile_lipschitz u hu ρ hL
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,show l x-l y = ((M.dilatedProfile U ρ x-M.dilatedProfile U ρ y : ℝ) : ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real]
    exact h.norm_sub_le x y
  have hNu (x) : ‖l x‖ ≤ Nu := by
    change ‖(M.dilatedProfile U ρ x : ℂ)‖ ≤ _
    rw [Complex.norm_real,dilatedProfile,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hN _) (by positivity)
  have hSupp (x) (hx : R < ‖x‖) : l x = 0 := by
    change (M.dilatedProfile U ρ x : ℂ) = 0
    rw [M.dilatedProfile_zero_outside hU₁ (by linarith) ρ hρS x hx,Complex.ofReal_zero]
  have h := hApprox l Lu Nu hLip hNu hSupp ht₁ ((by exact_mod_cast hSQ : (S : ℝ) ≤ Q).trans htQ)
  refine M.latticeL1_mono h ?_
  have hU' : (U : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hU
  have hScale : ((Nu+Lu : ℝ≥0) : ℝ) ≤ ((N+L : ℝ≥0) : ℝ)*(2*(Q : ℝ))^e := by
    calc
      _ ≤ ((N+L : ℝ≥0) : ℝ)*(U : ℝ)^e := by
        simp only [Nu,Lu,u,e,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
        have hPow : (U : ℝ)^M.homogeneousDimension ≤ (U : ℝ)^M.homogeneousDimension*(U : ℝ)^d :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU₁)
        calc
          _ ≤ ((U : ℝ)^M.homogeneousDimension*(U : ℝ)^d)*(N : ℝ)+
              (U : ℝ)^M.homogeneousDimension*((L : ℝ)*(U : ℝ)^d) :=
            add_le_add (mul_le_mul_of_nonneg_right hPow N.property) le_rfl
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU' _) (by positivity)
  calc
    _ ≤ C*(((N+L : ℝ≥0) : ℝ)*(2*(Q : ℝ))^e)*(Q : ℝ)^(n+2)/t := by
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hScale hC) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hSQ) _)
        (by positivity) (by positivity)) (by positivity)
    _ = A*(Q : ℝ)^(e+(n+2))/t := by simp only [A,mul_pow,pow_add]; ring
    _ ≤ A*(Q : ℝ)^(e+(n+2))/(Q : ℝ)^p :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht
    _ = _ := by
      rw [show p = e+(n+2)+1 by dsimp [p]; omega,pow_succ]
      field_simp

theorem horizontalPowerDefects_norm {m n : ℕ} (he : 4*m = n+1)
    (ψ : ℝ → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (σ σ₁ σ₂ : (M.Index → ℤ) → ℂ) {A B₀ B₁ B₂ C : ℝ}
    (hσ : M.latticeL1 σ B₀) (hσ₁ : M.latticeL1 σ₁ B₁) (hσ₂ : M.latticeL1 σ₂ B₂)
    (hWord : M.latticeL1 (fun z => M.normalizedHorizontalWordFiber
      ((horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))) ψ t B ⟨z⟩) A) :
    let k := fun z : M.Index → ℤ => M.normalizedHorizontalWordFiber
      ((horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))) ψ t B ⟨z⟩
    let T := M.countSampleOperator (M.horizontalStepKernel ψ B t) (M.horizontalStepKernel_l1 ψ hB ht hψ h0)
    M.latticeL1 (fun z => k z-M.indexedSampleConvolution k σ ⟨z⟩) C →
    M.latticeL1 (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-M.indexedSampleConvolution k σ₁ ⟨z⟩) C →
    ‖((T.adjoint ∘L T)^m) ∘L (1-M.countSampleOperator σ hσ)‖ ≤ C ∧
      ‖((T.adjoint ∘L T)^m) ∘L (M.countSampleOperator σ₂ hσ₂-M.countSampleOperator σ₁ hσ₁)‖ ≤ C := by
  intro k T h₁ h₂
  let Bm := (T.adjoint ∘L T)^m
  have hBm : Bm = M.countSampleOperator k hWord := M.horizontalStep_normalPower_kernel he ψ hB ht hψ h0 hWord
  have hC : 0 ≤ C := (tsum_nonneg fun _ => norm_nonneg _).trans h₁.2
  constructor
  · calc
      _ = ‖Bm-Bm ∘L M.countSampleOperator σ hσ‖ := by
        congr 1
        ext f x
        simp [Bm]
      _ ≤ _ := by
        rw [hBm,M.countSampleOperator_comp k σ hWord hσ,
          M.countSampleOperator_sub k _ hWord (M.indexedSampleConvolution_l1 k σ hWord hσ).1 h₁]
        exact M.countSampleOperator_norm _ h₁
  · calc
      _ = ‖Bm ∘L M.countSampleOperator σ₂ hσ₂-Bm ∘L M.countSampleOperator σ₁ hσ₁‖ := by
        congr 1
        ext f x
        simp [Bm]
      _ ≤ _ := by
        rw [hBm,M.countSampleOperator_comp k σ₂ hWord hσ₂,M.countSampleOperator_comp k σ₁ hWord hσ₁,
          M.countSampleOperator_sub _ _ (M.indexedSampleConvolution_l1 k σ₂ hWord hσ₂).1
            (M.indexedSampleConvolution_l1 k σ₁ hWord hσ₁).1 h₂]
        exact M.countSampleOperator_norm _ h₂

set_option maxHeartbeats 3500000 in
theorem horizontalApproximation
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ∃ m : ℕ, 0 < m ∧ ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let l (u : ℕ) (x : M.Index → ℝ) := (M.dilatedProfile u ρ x : ℂ)
      ∃ T A Φ₁ Φ₂ : M.LatticeL2 →L[ℂ] M.LatticeL2,
        (∀ f x, T f x = M.sampledHorizontalAverage ψ B t f x) ∧
        (∀ f x, A f x = leftSample Measure.count (fun a : M.Point ℤ => M.horizontalLiftSum ψ (l Q) t Q a.coord) f x) ∧
        (∀ f x, Φ₁ f x = leftSample Measure.count
          (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l Q)) (fun _ => 1) a.coord) f x) ∧
        (∀ f x, Φ₂ f x = leftSample Measure.count
          (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l (2*Q))) (fun _ => 1) a.coord) f x) ∧
        ‖T-A‖+‖Φ₂-Φ₁‖ ≤ C*(Q : ℝ)^(-(1/((2*m : ℕ) : ℝ))) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  obtain ⟨m,n,he,⟨j,hj⟩,C₀,hC₀,p₀,hPower⟩ :=
    M.poweredDefect_kernel ψ hψd hψ h0 hB hψS ρ L N hρd hρL hρ hρN hρM hρS
  obtain ⟨C₁,hC₁,p₁,hAux⟩ := M.countSampleProjectedCutoff_norm hR ρ hρL hρS hρ hρM
  obtain ⟨C₂,hC₂,p₂,hLift⟩ := M.horizontalLiftError hB hR ψ hψd hψ h0 hψS ρ L N hρL hρN hρS
  let D : ℝ := 3+8*(Fintype.card M.Index : ℝ)
  let a : ℝ := 1/((2*m : ℕ) : ℝ)
  let V : ℝ := 2*(C₀*(1+2*D)^(2*m-1))^a+3*C₂
  let C : ℝ := max (max C₀ C₁) (max 1 V)
  let p := max p₀ (max p₁ p₂)
  have hm : 0 < m := by rw [hj]; positivity
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁C : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hVC : V ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m,hm,C,hC,p,?_⟩
  intro Q hQ t ht l
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have hCpow {C' : ℝ} {r : ℕ} (hC' : C' ≤ C) (hr : r ≤ p) : C'*(Q : ℝ)^r ≤ t :=
    (mul_le_mul hC' (pow_le_pow_right₀ hQ₁ hr) (by positivity) (by linarith)).trans ht
  have ht₀ : 0 ≤ t := (mul_nonneg (by linarith : 0 ≤ C) (by positivity : 0 ≤ (Q : ℝ)^p)).trans ht
  obtain ⟨hWord,hσ,hσ₁,hσ₂,hE₁,hE₂⟩ := hPower hQ (hCpow hC₀C (le_max_left _ _))
  let k := M.horizontalStepKernel ψ B t
  let σ := M.sampledProjectedCutoff t (l Q) Q
  let σ₁ := M.sampledProjectedCutoff t (l Q) 1
  let σ₂ := M.sampledProjectedCutoff t (l (2*Q)) 1
  have hk := M.horizontalStepKernel_l1 ψ hB ht₀ hψ h0
  let T := M.countSampleOperator k hk
  let S := M.countSampleOperator σ hσ
  let U₁ := M.countSampleOperator σ₁ hσ₁
  let U₂ := M.countSampleOperator σ₂ hσ₂
  let A₀ := M.horizontalLiftSum ψ (l Q) t Q
  let F₁ := M.horizontalLiftSum ψ (l Q) t 1
  let F₂ := M.horizontalLiftSum ψ (l (2*Q)) t 1
  have ht₂ : (Q : ℝ)^p₂ ≤ t := by
    simpa only [one_mul] using hCpow hC ((le_max_right _ _).trans (le_max_right _ _))
  have hA := hLift (S := Q) (U := Q) hQ le_rfl le_rfl (by omega) ht₂
  have hF₁ := hLift (S := 1) (U := Q) hQ (by omega) le_rfl (by omega) ht₂
  have hF₂ := hLift (S := 1) (U := 2*Q) hQ (by omega) (by omega) le_rfl ht₂
  change M.latticeL1 (fun z => M.indexedSampleConvolution k σ ⟨z⟩-A₀ z) (C₂/(Q : ℝ)) at hA
  change M.latticeL1 (fun z => M.indexedSampleConvolution k σ₁ ⟨z⟩-F₁ z) (C₂/(Q : ℝ)) at hF₁
  change M.latticeL1 (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-F₂ z) (C₂/(Q : ℝ)) at hF₂
  have hA₀ : M.latticeL1 A₀ (1*((Q : ℝ)^(Fintype.card M.Index+1)*2)+C₂/(Q : ℝ)) := by
    simpa only [sub_sub_cancel] using (M.latticeL1_sub (M.indexedSampleConvolution_l1 k σ hk hσ).1 hA)
  have hF₁' : M.latticeL1 F₁ (1*2+C₂/(Q : ℝ)) := by
    simpa only [sub_sub_cancel] using (M.latticeL1_sub (M.indexedSampleConvolution_l1 k σ₁ hk hσ₁).1 hF₁)
  have hF₂' : M.latticeL1 F₂ (1*2+C₂/(Q : ℝ)) := by
    simpa only [sub_sub_cancel] using (M.latticeL1_sub (M.indexedSampleConvolution_l1 k σ₂ hk hσ₂).1 hF₂)
  let A := M.countSampleOperator A₀ hA₀
  let Φ₁ := M.countSampleOperator F₁ hF₁'
  let Φ₂ := M.countSampleOperator F₂ hF₂'
  refine ⟨T,A,Φ₁,Φ₂,M.horizontalStepKernel_apply ψ hB ht₀ hψ h0,?_⟩
  refine ⟨M.countSampleOperator_apply A₀ hA₀,?_,?_,?_⟩
  · intro f x
    rw [show Φ₁ = M.countSampleOperator F₁ hF₁' from rfl,M.countSampleOperator_apply]
    simp only [F₁,M.horizontalLiftSum_one]
  · intro f x
    rw [show Φ₂ = M.countSampleOperator F₂ hF₂' from rfl,M.countSampleOperator_apply]
    simp only [F₂,M.horizontalLiftSum_one]
  · obtain ⟨hS,hU₁⟩ := hAux hQ (hCpow hC₁C ((le_max_left _ _).trans (le_max_right _ _))) hσ hσ₁
    have hD₂ : 2 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card M.Index)]
    have hU₂ : ‖U₂‖ ≤ D := (M.countSampleOperator_norm σ₂ hσ₂).trans hD₂
    have hU₁' : ‖U₁‖ ≤ D := hU₁.trans hD₂
    obtain ⟨hp₁,hp₂⟩ := M.horizontalPowerDefects_norm he ψ hB ht₀ hψ h0 σ σ₁ σ₂ hσ hσ₁ hσ₂ hWord hE₁ hE₂
    have hTSA : ‖T ∘L S-A‖ ≤ C₂/(Q : ℝ) := by
      dsimp only [T,S,A]
      rw [M.countSampleOperator_comp k σ hk hσ,M.countSampleOperator_sub _ _
        (M.indexedSampleConvolution_l1 k σ hk hσ).1 hA₀ hA]
      exact M.countSampleOperator_norm _ hA
    have hTU₁ : ‖T ∘L U₁-Φ₁‖ ≤ C₂/(Q : ℝ) := by
      dsimp only [T,U₁,Φ₁]
      rw [M.countSampleOperator_comp k σ₁ hk hσ₁,M.countSampleOperator_sub _ _
        (M.indexedSampleConvolution_l1 k σ₁ hk hσ₁).1 hF₁' hF₁]
      exact M.countSampleOperator_norm _ hF₁
    have hTU₂ : ‖T ∘L U₂-Φ₂‖ ≤ C₂/(Q : ℝ) := by
      dsimp only [T,U₂,Φ₂]
      rw [M.countSampleOperator_comp k σ₂ hk hσ₂,M.countSampleOperator_sub _ _
        (M.indexedSampleConvolution_l1 k σ₂ hk hσ₂).1 hF₂' hF₂]
      exact M.countSampleOperator_norm _ hF₂
    rw [hj] at hp₁ hp₂
    have hRaw := horizontalApproximation_of_operators T S U₁ U₂ A Φ₁ Φ₂ j hS hU₁' hU₂ hp₁ hp₂ hTSA hTU₁ hTU₂
    rw [← hj] at hRaw
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have ha₀ : 0 ≤ a := by dsimp [a]; positivity
    have ha₁ : a ≤ 1 := by
      dsimp only [a]
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast (show 1 ≤ 2*m by omega)
    have hFactor : ((C₀/(Q : ℝ))*(1+2*D)^(2*m-1))^a = (C₀*(1+2*D)^(2*m-1))^a*(Q : ℝ)^(-a) := by
      rw [show C₀/(Q : ℝ)*(1+2*D)^(2*m-1) = (C₀*(1+2*D)^(2*m-1))/(Q : ℝ) by ring,
        Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ (Q : ℝ)),div_eq_mul_inv]
    change ‖T-A‖+‖Φ₂-Φ₁‖ ≤ 2*((C₀/(Q : ℝ))*(1+2*D)^(2*m-1))^a+3*(C₂/(Q : ℝ)) at hRaw
    rw [hFactor] at hRaw
    have hTail : (Q : ℝ)⁻¹ ≤ (Q : ℝ)^(-a) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hQ₁ (neg_le_neg ha₁)
    refine hRaw.trans ?_
    calc
      _ ≤ 2*((C₀*(1+2*D)^(2*m-1))^a*(Q : ℝ)^(-a))+3*(C₂*(Q : ℝ)^(-a)) := by
        rw [div_eq_mul_inv]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTail hC₂) (by norm_num))
      _ = V*(Q : ℝ)^(-a) := by dsimp only [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hVC (Real.rpow_nonneg hQ₀.le _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff InnerProductSpace
namespace NilpotentActions

/-- Taking the normal root on Euclidean space preserves the counting norm. -/
theorem finiteNormalRoot {G : Type*} [Fintype G]
    (T : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G) (j : ℕ) {A : ℝ}
    (h : finiteEuclideanOperatorNorm ((T.adjoint*T)^(2^j)) ≤ A) :
    finiteEuclideanOperatorNorm T ≤ A^(1/((2*2^j : ℕ) : ℝ)) := by
  let U := T.toContinuousLinearMap
  have hpow (n : ℕ) : ((T.adjoint*T)^n).toContinuousLinearMap = (U.adjoint ∘L U)^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change T.adjoint.toContinuousLinearMap ∘L (U ∘L ((T.adjoint*T)^n).toContinuousLinearMap) = _
      rw [ih,LinearMap.adjoint_toContinuousLinearMap]
      rfl
  unfold finiteEuclideanOperatorNorm at h
  rw [hpow] at h
  have bound := composedPowerRoot U 1 j (A := A) (B := 1) h
    ContinuousLinearMap.norm_id_le
  rw [one_pow,mul_one] at bound
  exact bound

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

def horizontalQuotientNorm (q r : ℕ) [NeZero r] : ℝ :=
  letI := M.periodFintype (r := r)
  finiteEuclideanOperatorNorm (finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹)
    (M.horizontalOrderDensity (r := r) q))

set_option maxHeartbeats 1600000 in
/-- The normal word and decay exponent are chosen before either modulus. -/
theorem horizontalFinite (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {q r : ℕ} [NeZero r], q ∣ r →
      M.horizontalQuotientNorm q r ≤ C*(q : ℝ)^(-c) := by
  letI := M.finiteIndex
  obtain ⟨m,n,he,⟨j,hj⟩,_,⟨A,hA,hDecay⟩,_⟩ := M.poweredApproximation_kernel ψ hd hψ h0 hB hs
  subst m
  let a : ℝ := 1/((2*2^j : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,ha,A^a,by positivity,?_⟩
  intro q r hr hqr
  letI := M.periodFintype (r := r)
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hqr (NeZero.pos _)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans_le hq₁
  have hPow := M.finitePower_norm he (by positivity) hqr (A := A) (hDecay hq)
  refine (finiteNormalRoot _ j hPow).trans ?_
  calc
    _ ≤ (A/(q : ℝ))^a := Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hA hq₀ (by simpa using pow_le_pow_right₀ hq₁ (show 1 ≤ 4 by decide))) ha.le
    _ = _ := by rw [Real.div_rpow hA hq₀.le,Real.rpow_neg hq₀.le,div_eq_mul_inv]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Use the two parameters in word order, so the point is Y(u₀) X(u₁). -/
def horizontalPlaneDensity (ψ : ℝ → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  ∏ i, ψ (u i)/(∫ x, ψ x)

theorem horizontalPlaneDensity_cast (ψ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    (horizontalPlaneDensity ψ u : ℂ) = horizontalWeight ψ 2 u := by
  simp only [horizontalPlaneDensity,horizontalWeight,Complex.ofReal_prod]

def horizontalProfileMeasure (ψ : ℝ → ℝ) : Measure (M.Index → ℝ) :=
  (volume.withDensity (fun u => ENNReal.ofReal (horizontalPlaneDensity ψ u))).map
    (fun u => (M.horizontalParameterPoint u).coord)

theorem horizontalPlaneDensity_continuous (ψ : ℝ → ℝ) (hd : Continuous ψ) :
    Continuous (horizontalPlaneDensity ψ) :=
  continuous_finsetProd _ fun i _ => (hd.comp (continuous_apply i)).div_const _

theorem horizontalPlaneDensity_nonneg (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (u : Fin 2 → ℝ) :
    0 ≤ horizontalPlaneDensity ψ u :=
  prod_nonneg fun i _ => div_nonneg (hψ (u i)) (integral_nonneg hψ)

set_option maxHeartbeats 900000 in
theorem horizontalProfileMeasure_bounds (ψ : ℝ → ℝ) (hd : Continuous ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    IsProbabilityMeasure (M.horizontalProfileMeasure ψ) ∧
      ∃ D ≥ (1 : ℝ), ∀ᵐ a ∂M.horizontalProfileMeasure ψ, ‖a‖ ≤ D := by
  letI := M.finiteIndex
  let p := horizontalPlaneDensity ψ
  let ν := volume.withDensity (fun u => ENNReal.ofReal (p u))
  have hp : Continuous p := horizontalPlaneDensity_continuous ψ hd
  have hp₀ := horizontalPlaneDensity_nonneg ψ hψ
  have hψK : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall 0 B) (fun x hx =>
    hs x (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)))
  have hInt := realHorizontalMass_pos ψ hd hψK hψ h0
  have hs' (u : Fin 2 → ℝ) (hu : B < ‖u‖) : p u = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [horizontalPlaneDensity_cast]
    apply horizontalWeight_supported hs
    by_contra! h
    exact hu.not_ge ((pi_norm_le_iff_of_nonneg hB).mpr fun i => h i)
  have hpK : HasCompactSupport p := HasCompactSupport.intro (isCompact_closedBall 0 B)
    (fun u hu => hs' u (lt_of_not_ge fun h => hu (mem_closedBall_zero_iff.mpr h)))
  have hpI := hp.integrable_of_hasCompactSupport (μ := volume) hpK
  have hMass : (∫ u, p u) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_one]
    simp only [p,horizontalPlaneDensity_cast,integral_horizontalWeight hInt.ne']
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (volume.withDensity fun u => ENNReal.ofReal (p u)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpI (Eventually.of_forall hp₀),hMass,ENNReal.ofReal_one]
  have hP := M.horizontalParameterPoint_contDiff.continuous
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) B).exists_bound_of_continuousOn hP.continuousOn
  refine ⟨(Measure.isProbabilityMeasure_map_iff hP.measurable.aemeasurable).mpr hν,
    max 1 D,le_max_left _ _,?_⟩
  apply (ae_map_iff hP.measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
  apply (ae_withDensity_iff hp.measurable.ennreal_ofReal).mpr
  exact Eventually.of_forall fun u hu => (hD u (mem_closedBall_zero_iff.mpr (le_of_not_gt fun h =>
    hu (by rw [hs' u h,ENNReal.ofReal_zero])))).trans (le_max_right _ _)

set_option maxHeartbeats 1600000 in
theorem horizontalProfile_eq_convolved (ψ : ℝ → ℝ) (hd : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (l : (M.Index → ℝ) → ℝ) (hl : letI := M.finiteIndex; ContDiff ℝ 1 l) (x : M.Index → ℝ) :
    M.horizontalProfile ψ (fun y => (l y : ℂ)) x =
      (M.convolvedProfile (M.horizontalProfileMeasure ψ) l x : ℂ) := by
  letI := M.finiteIndex
  have hP := M.horizontalParameterPoint_contDiff.continuous.measurable
  have hp := (horizontalPlaneDensity_continuous ψ hd).measurable
  have hF : Continuous (fun a : M.Index → ℝ => l (M.realRightTranslation (⟨a⟩ : M.Point ℝ)⁻¹ x)) :=
    (M.convolvedProfile_integrand_contDiff l hl).continuous.comp (continuous_const.prodMk continuous_id)
  unfold horizontalProfile convolvedProfile horizontalProfileMeasure
  rw [integral_map hP.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  rw [ENNReal.toReal_ofReal (horizontalPlaneDensity_nonneg ψ hψ u),smul_eq_mul,
    Complex.ofReal_mul,horizontalPlaneDensity_cast]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

def horizontalSmoothProfile (ψ : ℝ → ℝ) (ρ : (M.Index → ℝ) → ℝ) (Q : ℕ) :=
  M.convolvedProfile (M.horizontalProfileMeasure ψ) (M.dilatedProfile Q ρ)

def HorizontalRegular (ψ : ℝ → ℝ) (ρ : (M.Index → ℝ) → ℝ) (D : ℝ) (K N : ℝ≥0) : Prop :=
  letI := M.finiteIndex
  ∀ Q : ℕ, 1 ≤ Q →
    let f := M.horizontalSmoothProfile ψ ρ Q
    (∀ x, M.horizontalProfile ψ (fun y => (M.dilatedProfile Q ρ y : ℂ)) x = (f x : ℂ)) ∧
    ContDiff ℝ 1 f ∧ LipschitzWith (K*(Q : ℝ≥0)^(M.homogeneousDimension+d)) f ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x, ‖f x‖ ≤ (Q : ℝ)^M.homogeneousDimension*N) ∧
    (∀ x, D < ‖x‖ → f x = 0) ∧ (∫ x, f x) = 1

def HorizontalScaleEstimate (ψ : ℝ → ℝ) (B : ℝ) (ρ : (M.Index → ℝ) → ℝ) (c C : ℝ) : Prop :=
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^C ≤ t →
    let l (u : ℕ) (x : M.Index → ℝ) := (M.dilatedProfile u ρ x : ℂ)
    ∃ T A Φ₁ Φ₂ : M.LatticeL2 →L[ℂ] M.LatticeL2,
      (∀ f x, T f x = M.sampledHorizontalAverage ψ B t f x) ∧
      (∀ f x, A f x = leftSample Measure.count (fun a : M.Point ℤ => M.horizontalLiftSum ψ (l Q) t Q a.coord) f x) ∧
      (∀ f x, Φ₁ f x = leftSample Measure.count
        (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l Q)) (fun _ => 1) a.coord) f x) ∧
      (∀ f x, Φ₂ f x = leftSample Measure.count
        (fun a : M.Point ℤ => M.sampledProfile t (M.horizontalProfile ψ (l (2*Q))) (fun _ => 1) a.coord) f x) ∧
      ‖T-A‖+‖Φ₂-Φ₁‖ ≤ C*(Q : ℝ)^(-c)

set_option maxHeartbeats 1400000 in
theorem horizontalRegular
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    ∃ D ≥ (1 : ℝ), ∃ K : ℝ≥0, M.HorizontalRegular ψ ρ D K N := by
  letI := M.finiteIndex
  obtain ⟨hμ,S,hS,hSupport⟩ := M.horizontalProfileMeasure_bounds ψ hψd.continuous hψ h0 hB hψS
  letI : IsProbabilityMeasure (M.horizontalProfileMeasure ψ) := hμ
  obtain ⟨D,hD,K,hK⟩ := M.profileBounds hR hS (M.horizontalProfileMeasure ψ) hSupport
    ρ L N ⟨hρd,hρL,hρ,hρN,hρS,hρM⟩
  refine ⟨D,hD,K,?_⟩
  intro Q hQ f
  refine ⟨M.horizontalProfile_eq_convolved ψ hψd.continuous hψ _
    (M.dilatedProfile_contDiff Q ρ hρd),?_⟩
  have hk := hK Q (by exact_mod_cast hQ) f (Or.inr (by simp [f,horizontalSmoothProfile]))
  simpa only [NNReal.coe_natCast] using hk

set_option maxHeartbeats 2400000 in
/-- The single-scale horizontal estimate. Both normal words are chosen before the common exponent c
and scale threshold C. The support and regularity bounds hold for every Q ≥ 1. -/
theorem horizontalSingle
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∃ K : ℝ≥0,
      M.HorizontalRegular ψ ρ D K N ∧ M.HorizontalScaleEstimate ψ B ρ c C ∧
      ∀ {q r : ℕ} [NeZero r], q ∣ r → M.horizontalQuotientNorm q r ≤ C*(q : ℝ)^(-c) := by
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  obtain ⟨m,hm,A,hA,p,hScale⟩ :=
    M.horizontalApproximation ψ hψd hψ h0 hB hψS ρ L N hρd hρL hρ hρN hρM hR hρS
  obtain ⟨b,hb,F,hF,hFin⟩ := M.horizontalFinite ψ hψd hψ h0 hB hψS
  obtain ⟨D,hD,K,hK⟩ :=
    M.horizontalRegular ψ hψd hψ h0 hB hψS ρ L N hρd hρL hρ hρN hρM hR hρS
  let a : ℝ := 1/((2*m : ℕ) : ℝ)
  let c := min a b
  let C : ℝ := max (max A F) p
  have ha : 0 < a := by dsimp [a]; positivity
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hFC : F ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hpC : (p : ℝ) ≤ C := le_max_right _ _
  have hC := hA.trans hAC
  refine ⟨c,lt_min ha hb,C,hC,D,hD,K,hK,?_,?_⟩
  · intro Q hQ t ht l
    have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    have hPow : (Q : ℝ)^p ≤ (Q : ℝ)^C := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hQ₁ hpC
    obtain ⟨T,U,V,W,hT,hU,hV,hW,hErr⟩ :=
      hScale hQ ((mul_le_mul hAC hPow (by positivity) (by linarith)).trans ht)
    refine ⟨T,U,V,W,hT,hU,hV,hW,hErr.trans ?_⟩
    exact mul_le_mul hAC (Real.rpow_le_rpow_of_exponent_le hQ₁ (neg_le_neg (min_le_left a b)))
      (by positivity) (by linarith)
  · intro q r hr hqr
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.pos_of_dvd_of_pos hqr (NeZero.pos _))
    exact (hFin hqr).trans (mul_le_mul hFC
      (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg (min_le_right a b))) (by positivity) (by linarith))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

/-- The low part of the horizontal average, with the small scales left unchanged. -/
def horizontalLow (ψ : ℝ → ℝ) (H : ℝ) (ρ : (M.Index → ℝ) → ℝ)
    (D B : ℕ) (t : ℝ) (z : M.Index → ℤ) : ℂ :=
  if t < (B : ℝ)^D then M.horizontalStepKernel ψ H t z
  else M.horizontalLiftSum ψ (fun y => (M.dilatedProfile B ρ y : ℂ)) t B z

theorem scaled_coord_gauge {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (z : M.Index → ℤ) :
    letI := M.finiteIndex
    ‖meshNode (M.profileSpacing t) 0 z‖ ≤ C →
      M.gauge (M.coefficientHom (Int.castRingHom ℝ) ⟨z⟩) ≤ C*t := by
  letI := M.finiteIndex
  intro hz
  have h := M.gauge_le_of_coord_norm hC (M.scaledRealPoint t ⟨z⟩) (by
    rw [M.scaledRealPoint_coord]; exact hz)
  change M.gauge (M.dilate t⁻¹ (M.coefficientHom (Int.castRingHom ℝ) ⟨z⟩)) ≤ C at h
  rw [M.gauge_dilate (inv_pos.mpr ht),← div_eq_inv_mul,div_le_iff₀ ht] at h
  exact h

theorem horizontalStepKernel_support (H : ℝ) (hH : 0 ≤ H) :
    ∃ C ≥ (1 : ℝ), ∀ (ψ : ℝ → ℝ) {t : ℝ}, 0 < t → ∀ z : M.Index → ℤ,
      M.horizontalStepKernel ψ H t z ≠ 0 →
      M.gauge (M.coefficientHom (Int.castRingHom ℝ) ⟨z⟩) ≤ C*t := by
  letI := M.finiteIndex
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) H).exists_bound_of_continuousOn
    M.horizontalParameterPoint_contDiff.continuous.continuousOn
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro ψ t ht z hz
  have hNE : ((wordBox 2 t H).filter (fun u => M.wordPoint horizontalDirectLetters u = ⟨z⟩)).Nonempty := by
    by_contra h
    rw [horizontalStepKernel,normalizedHorizontalWordFiber,not_nonempty_iff_eq_empty.mp h,sum_empty,mul_zero] at hz
    exact hz rfl
  obtain ⟨u,hu⟩ := hNE
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  have hU : ‖fun i => (u i : ℝ)/t‖ ≤ H := by
    apply (pi_norm_le_iff_of_nonneg hH).mpr
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact mem_wordBox_iff_abs.mp hu i
  apply M.scaled_coord_gauge (le_max_left _ _) ht
  have hX := hC _ (mem_closedBall_zero_iff.mpr hU)
  rw [← M.horizontalParameterPoint_scaled t u,← M.directWordParameterPoint,he,M.scaledRealPoint_coord] at hX
  exact hX.trans (le_max_right _ _)

def latticeHorizontalOrder (q : ℕ) (z : M.Index → ℤ) : ℂ :=
  if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    M.horizontalOrderDensity q (M.reduceIntegerPoint q ⟨z⟩)
  else 0

theorem horizontalLiftSum_eq_profile (ψ : ℝ → ℝ) (l : (M.Index → ℝ) → ℂ)
    (t : ℝ) (B : ℕ) (z : M.Index → ℤ) :
    M.horizontalLiftSum ψ l t B z = M.sampledProfile t (M.horizontalProfile ψ l)
      (fun a => ∑ q ∈ Icc 1 B, M.latticeHorizontalOrder q a) z := by
  simp only [horizontalLiftSum,sampledProfile,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hq₀ : 0 < q := (mem_Icc.mp hq).1
  letI : NeZero q := ⟨hq₀.ne'⟩
  rw [horizontalLiftOrder,dif_pos hq₀,M.horizontalPairLift_delta,latticeHorizontalOrder,dif_pos hq₀]
  rfl

theorem latticeHorizontalOrder_sum_bound (B : ℕ) (z : M.Index → ℤ) :
    letI := M.finiteIndex
    ‖∑ q ∈ Icc 1 B, M.latticeHorizontalOrder q z‖ ≤ (B : ℝ)^(Fintype.card M.Index+1) := by
  letI := M.finiteIndex
  refine (norm_sum_le _ _).trans ?_
  have h (q : ℕ) (hq : q ∈ Icc 1 B) : ‖M.latticeHorizontalOrder q z‖ ≤ (B : ℝ)^Fintype.card M.Index := by
    have hq₀ : 0 < q := (mem_Icc.mp hq).1
    letI : NeZero q := ⟨hq₀.ne'⟩
    rw [latticeHorizontalOrder,dif_pos hq₀]
    exact (M.norm_horizontalOrderDensity_le q _).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Icc.mp hq).2) _)
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,pow_succ']


set_option maxHeartbeats 1400000 in
/-- The polynomial loss below the cutoff only needs the unit mass of the
step kernel. Above it we sum over all denominators in [1,B]. -/
theorem lowKernel_of_regular (ψ : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) (ρ : (M.Index → ℝ) → ℝ)
    {R : ℝ} (hR : 1 ≤ R) {K N : ℝ≥0} (hReg : M.HorizontalRegular ψ ρ R K N) (D : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℕ}, 1 ≤ B → ∀ {t : ℝ}, 1 ≤ t →
      ∀ z : M.Index → ℤ, let k := M.horizontalLow ψ H ρ D B t z
      (k ≠ 0 → M.gauge (M.coefficientHom (Int.castRingHom ℝ) ⟨z⟩) ≤ C*t) ∧
        ‖k‖ ≤ C*(B : ℝ)^A / t^M.homogeneousDimension := by
  letI := M.finiteIndex
  obtain ⟨S,hS,hSup⟩ := M.horizontalStepKernel_support H hH
  let C : ℝ := max S (max R N)
  let n := Fintype.card M.Index
  let a := M.homogeneousDimension+(n+1)
  let A := max (D*M.homogeneousDimension) a
  have hSC : S ≤ C := le_max_left _ _
  have hRC : R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hNC : (N : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hS.trans hSC
  refine ⟨C,hC,A,le_trans (show 1 ≤ a by dsimp only [a]; omega) (le_max_right _ _),?_⟩
  intro B hB t ht z
  have ht₀ := zero_lt_one.trans_le ht
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  dsimp only [horizontalLow]
  split
  · rename_i hSmall
    constructor
    · intro hz
      exact (hSup ψ ht₀ z hz).trans (mul_le_mul_of_nonneg_right hSC ht₀.le)
    · have hMass := M.horizontalStepKernel_l1 ψ hH ht₀.le hψ h0
      have hk : ‖M.horizontalStepKernel ψ H t z‖ ≤ 1 := by
        simpa only [sum_singleton] using
          (hMass.1.sum_le_tsum {z} (fun _ _ => norm_nonneg _)).trans hMass.2
      refine hk.trans ((one_le_div (by positivity : 0 < t^M.homogeneousDimension)).mpr ?_)
      calc
        _ ≤ ((B : ℝ)^D)^M.homogeneousDimension := pow_le_pow_left₀ ht₀.le hSmall.le _
        _ ≤ (B : ℝ)^A := by rw [← pow_mul]; exact pow_le_pow_right₀ hB₁ (le_max_left _ _)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  · obtain ⟨hCast,_,_,_,hN,hOut,_⟩ := hReg B hB
    rw [M.horizontalLiftSum_eq_profile,sampledProfile,hCast]
    constructor
    · intro hz
      apply (M.scaled_coord_gauge hR ht₀ z _).trans (mul_le_mul_of_nonneg_right hRC ht₀.le)
      by_contra! h
      rw [hOut _ h,Complex.ofReal_zero,mul_zero,zero_mul] at hz
      exact hz rfl
    · rw [norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀.le,
        Complex.norm_real]
      calc
        _ ≤ ((t^M.homogeneousDimension)⁻¹*((B : ℝ)^M.homogeneousDimension*N))*(B : ℝ)^(n+1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hN _) (by positivity))
            (M.latticeHorizontalOrder_sum_bound B z) (norm_nonneg _) (by positivity)
        _ = (N : ℝ)*(B : ℝ)^a/t^M.homogeneousDimension := by
          dsimp only [a]; rw [pow_add]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hNC
          (pow_le_pow_right₀ hB₁ (le_max_right _ _)) (by positivity) (by linarith)) (by positivity)

theorem lowKernel
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (L N : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ N)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {R : ℝ} (hR : 1 ≤ R) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0) :
    ∀ D : ℕ, ∃ C ≥ (1 : ℝ), ∃ A : ℕ, 1 ≤ A ∧ ∀ {Q : ℕ}, 1 ≤ Q → ∀ {t : ℝ}, 1 ≤ t →
      ∀ z : M.Index → ℤ, let k := M.horizontalLow ψ B ρ D Q t z
      (k ≠ 0 → M.gauge (M.coefficientHom (Int.castRingHom ℝ) ⟨z⟩) ≤ C*t) ∧
        ‖k‖ ≤ C*(Q : ℝ)^A/t^M.homogeneousDimension := by
  obtain ⟨S,hS,K,hReg⟩ := M.horizontalRegular ψ hψd hψ h0 hB hψS ρ L N hρd hρL hρ hρN hρM hR hρS
  exact M.lowKernel_of_regular ψ hB hψ h0 ρ hS hReg

end NilpotentActions.GradedModel
end
