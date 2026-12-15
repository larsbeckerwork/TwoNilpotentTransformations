module

public import Nilpotent.Incidence.LineEstimates

/-!
# Resolution sum
-/

@[expose] public section

noncomputable section
namespace NilpotentActions

/-- At resolution Q, the number of characters costs Q^(nε). The mesh
depth adds p b d ε to that exponent. -/
theorem resolution_rank {n p b d h Q j : ℕ} {R ε : ℝ} (hε : 0 ≤ ε)
    (hQ : Q = 2^h) (hj : j = p*h) (hR : 0 ≤ R) (hr : R ≤ (Q:ℝ)^n) :
    R^ε*(2:ℝ)^(((b*d:ℕ):ℝ)*ε*j) ≤ (Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε) := by
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR hr hε) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg Q),hQ,hj,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  push_cast
  ring

theorem resolution_growth {δ : ℝ} (hδ : 0 < δ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h Q j : ℕ}, Q = 2^h → j = p*h →
      ∀ y : ℝ, y ≤ δ/2 → 1+(j:ℝ)+(Q:ℝ)^y ≤ C*(Q:ℝ)^(δ/2) := by
  let u := (2:ℝ)^(δ/2)
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) (by positivity)
  have hv : 0 < u-1 := sub_pos.mpr hu
  refine ⟨2+(p:ℝ)/(u-1),by positivity,?_⟩
  intro h Q j hQ hj y hy
  have hu' : (Q:ℝ)^(δ/2) = u^h := by
    rw [hQ,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (h:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have ht : (h:ℝ) ≤ (Q:ℝ)^(δ/2)/(u-1) := by
    rw [le_div_iff₀ hv,hu']
    linarith [one_add_mul_sub_le_pow (show -1 ≤ u by linarith) h]
  have hj' : (j:ℝ) ≤ (p:ℝ)/(u-1)*(Q:ℝ)^(δ/2) := by
    rw [hj,Nat.cast_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg p)
  have hq : 1 ≤ (Q:ℝ) := by
    rw [hQ,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hy' := Real.rpow_le_rpow_of_exponent_le hq hy
  linarith [Real.one_le_rpow hq (show 0 ≤ δ/2 by positivity)]

/-- The exponent and growth constant are chosen before the truncation
threshold or the coarse resolution. -/
theorem resolution_exponent {n p b d : ℕ} (hb : 0 < b*d) (ha : 0 < n+p*b*d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/((b*d:ℕ):ℝ) ∧ ε < δ/(2*((n+p*b*d:ℕ):ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {h Q j : ℕ}, Q = 2^h → j = p*h →
      (∀ R : ℝ, 0 ≤ R → R ≤ (Q:ℝ)^n →
        R^ε*(2:ℝ)^(((b*d:ℕ):ℝ)*ε*j) ≤ (Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε)) ∧
      1+(j:ℝ)+(Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε) ≤ C*(Q:ℝ)^(δ/2) := by
  have hb' : 0 < ((b*d:ℕ):ℝ) := Nat.cast_pos.mpr hb
  have ha' : 0 < ((n+p*b*d:ℕ):ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨ε,hε,he⟩ := exists_between (show 0 < min (1/((b*d:ℕ):ℝ))
    (δ/(2*((n+p*b*d:ℕ):ℝ))) by positivity)
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨C,hC,h⟩ := resolution_growth hδ p
  refine ⟨ε,hε,he₁,he₂,C,hC,?_⟩
  intro k Q j hQ hj
  exact ⟨fun _ hR hr => resolution_rank hε.le hQ hj hR hr,
    h hQ hj _ (by linarith [(lt_div_iff₀ (by positivity)).mp he₂])⟩

theorem resolution_raw_factor {n p b d h Q j : ℕ} {R ε δ C σ E A : ℝ}
    (hε : 0 ≤ ε) (hQ : Q = 2^h) (hj : j = p*h) (hR : 0 ≤ R) (hr : R ≤ (Q:ℝ)^n)
    (hσ : 0 ≤ σ) (hs : σ ≤ 1) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hc : 1+(j:ℝ)+(Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε) ≤ C*(Q:ℝ)^(δ/2)) :
    E*((j:ℝ)+1)+A*R^ε*(2:ℝ)^(((b*d:ℕ):ℝ)*ε*j)*σ^(2*ε) ≤
      (E+A)*C*(Q:ℝ)^(δ/2) := by
  have hσ' := Real.rpow_le_one hσ hs (show 0 ≤ 2*ε by positivity)
  have hg := resolution_rank (b := b) (d := d) hε hQ hj hR hr
  rw [mul_assoc A,add_comm (j:ℝ) 1]
  refine (add_le_add le_rfl ((mul_le_of_le_one_right (by positivity) hσ').trans
    (mul_le_mul_of_nonneg_left hg hA))).trans ?_
  rw [mul_assoc (E+A)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  nlinarith [mul_nonneg hA (show 0 ≤ 1+(j:ℝ) by positivity),
    mul_nonneg hE (show 0 ≤ (Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε) by positivity)]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X D I : Type*} [Fintype X] [Fintype D] [Fintype I] {N : ℕ}
    (c : X → D) (f : I → X → ℂ) (a : EuclideanSpace ℂ X) {η : ℝ}

def rawDesign : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X :=
  (Matrix.of (fun x i => f i x)).toEuclideanLin.toContinuousLinearMap

def cellParameter (N : ℕ) (v : EuclideanSpace ℂ (D × I)) (d : D) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i => (Real.sqrt N:ℂ)⁻¹ * v (d,i)

theorem cellParameter_surjective (hN : 0 < N) (u : D → EuclideanSpace ℂ I) :
    ∃ v, cellParameter N v = u := by
  have h : (Real.sqrt N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨WithLp.toLp 2 fun p => (Real.sqrt N:ℂ) * u p.1 p.2,?_⟩
  funext d
  ext i
  exact inv_mul_cancel_left₀ h _

theorem cellParameter_apply (N : ℕ) (v : EuclideanSpace ℂ (D × I)) (x : X) :
    rawDesign f (cellParameter N v (c x)) x = cellSynthesis N c f v x := by
  rw [cellSynthesis_apply,mul_sum]
  change (∑ i, f i x * ((Real.sqrt N:ℂ)⁻¹ * v (c x,i))) = _
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem cellParameter_norm (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N)
    (v : EuclideanSpace ℂ (D × I)) :
    ∑ x, ‖cellParameter N v (c x)‖^2 = ‖v‖^2 := by
  rw [joint_fiber_sum c hc (fun d => ‖cellParameter N v d‖^2),EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (N:ℝ) * ‖(Real.sqrt N:ℂ)⁻¹ * v (d,i)‖^2 = _
  rw [norm_mul,mul_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel_left₀ (by positivity)]

def pointScore (η : ℝ) (x : X) (v : EuclideanSpace ℂ I) :=
  2*(star (a x)*rawDesign f v x).re - ‖rawDesign f v x‖^2 - η*‖v‖^2

theorem cellParameter_value (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N)
    (η : ℝ) (v : EuclideanSpace ℂ (D × I)) :
    regularizedFitValue (cellSynthesis N c f) a η v =
      ∑ x, pointScore f a η x (cellParameter N v (c x)) := by
  have he (u : EuclideanSpace ℂ X) : ⟪a,u⟫_ℂ = ∑ x, star (a x)*u x := by
    simp only [PiLp.inner_apply,RCLike.inner_apply',starRingEnd_apply]
  rw [regularizedFitValue,he,Complex.re_sum,EuclideanSpace.norm_sq_eq,
    ← cellParameter_norm c hN hc v]
  simp only [pointScore,cellParameter_apply,mul_sum,sum_sub_distrib]

theorem regularized_partition (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N)
    (hη : 0 < η) :
    let L := cellSynthesis N c f
    fitPartitionEnergy (fun _ => 1) c (rawDesign f) η a =
      regularizedFitValue L a η (wholeSolver L hη a) := by
  intro L
  let F (d : D) (v : EuclideanSpace ℂ I) :=
    ∑ x, fitCellWeights (fun _ => 1) c d x * pointScore f a η x v
  have hp (d : D) :
      (∃ v, F d v = fitEnergy (fitCellWeights (fun _ => 1) c d) (rawDesign f) η a) ∧
      (∀ v, F d v ≤ fitEnergy (fitCellWeights (fun _ => 1) c d) (rawDesign f) η a) :=
    fit_operator _ (fitCellWeights_nonneg _ (fun _ => zero_le_one) c d) _ hη.le a
  have he (v : EuclideanSpace ℂ (D × I)) :
      regularizedFitValue L a η v = ∑ d, F d (cellParameter N v d) := by
    rw [cellParameter_value c f a hN hc]
    unfold F
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [fitCellWeights,ite_mul]
  apply le_antisymm
  · choose u hu using fun d => (hp d).1
    obtain ⟨v,hv⟩ := cellParameter_surjective hN u
    refine le_trans ?_ ((wholeSolver_estimate L hη a).2.1 v)
    rw [he,hv]
    exact (sum_congr rfl fun d _ => (hu d).symm).le
  · rw [he]
    exact sum_le_sum fun d _ => (hp d).2 _

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X D I : Type*} [Fintype X] [Fintype D] [Fintype I] {N : ℕ}
    (c : X → D) (f : I → X → ℂ) (a : EuclideanSpace ℂ X) {η : ℝ}

theorem cell_normalizer (hc : ∀ d, (synthesisFiber c d).card = N) :
    (N:ℝ)*Fintype.card D = Fintype.card X := by
  simpa using (joint_fiber_sum c hc (fun _ => 1)).symm

theorem cell_whole_design (hc : ∀ d, (synthesisFiber c d).card = N) :
    cellSynthesis N c f ∘L constantCoefficients D I = wholeDesign f := by
  apply ContinuousLinearMap.ext
  intro w
  ext x
  rw [constant_synthesis_apply,cell_normalizer c hc,wholeDesign_apply,
    Real.sqrt_inv,Complex.ofReal_inv]

theorem cell_whole_parameter (hc : ∀ d, (synthesisFiber c d).card = N)
    (v : EuclideanSpace ℂ I) (d : D) :
    cellParameter N (constantCoefficients D I v) d =
      (Real.sqrt (Fintype.card X):ℂ)⁻¹ • v := by
  ext i
  change (Real.sqrt N:ℂ)⁻¹ * ((Real.sqrt (Fintype.card D):ℂ)⁻¹ * v i) =
    (Real.sqrt (Fintype.card X):ℂ)⁻¹ * v i
  rw [← cell_normalizer c hc,Real.sqrt_mul (by positivity),Complex.ofReal_mul,mul_inv,mul_assoc]

variable [Nonempty D]

theorem regularized_whole (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N)
    (hη : 0 < η) :
    let C := constantCoefficients D I (wholeSolver (wholeDesign f) hη a)
    fitPartitionEnergy (fun _ => 1) (fun _ => ()) (rawDesign f) η a =
      regularizedFitValue (cellSynthesis N c f) a η C := by
  intro C
  let L := wholeDesign f
  let s := (Real.sqrt (Fintype.card X):ℂ)
  have hs : s ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rw [← cell_normalizer c hc]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have he (v : EuclideanSpace ℂ I) :
      regularizedFitValue (cellSynthesis N c f) a η (constantCoefficients D I v) =
        regularizedFitValue L a η v := by
    unfold regularizedFitValue
    rw [constantCoefficients_norm,← ContinuousLinearMap.comp_apply,cell_whole_design c f hc]
  have ht (v : EuclideanSpace ℂ I) :
      regularizedFitValue L a η v = ∑ x, pointScore f a η x (s⁻¹ • v) := by
    rw [← he,cellParameter_value c f a hN hc]
    exact sum_congr rfl fun x _ => by rw [cell_whole_parameter c hc]
  have hp : (∃ v, (∑ x, pointScore f a η x v) = fitEnergy (fun _ => 1) (rawDesign f) η a) ∧
      ∀ v, (∑ x, pointScore f a η x v) ≤ fitEnergy (fun _ => 1) (rawDesign f) η a := by
    simpa only [pointScore,one_mul] using
      fit_operator (fun _ => 1) (fun _ => zero_le_one) (rawDesign f) hη.le a
  have htriv : fitCellWeights (fun _ => (1:ℝ)) (fun _ : X => ()) () = fun _ => 1 := by
    funext x
    simp [fitCellWeights]
  unfold C fitPartitionEnergy
  rw [Fintype.sum_unique,show (default : Unit) = () from rfl,htriv,he]
  apply le_antisymm
  · obtain ⟨v,hv⟩ := hp.1
    refine le_trans ?_ ((wholeSolver_estimate L hη a).2.1 (s • v))
    rw [ht,inv_smul_smul₀ hs,hv]
  · rw [ht]
    exact hp.2 _

end NilpotentActions
end

noncomputable section
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (L : V →L[ℂ] W) {η : ℝ} (hη : 0 < η)

def jointInvRoot : V →L[ℂ] V :=
  jointRoot L η ∘L (regularizedGramEquiv L hη).symm.toLinearMap.toContinuousLinearMap

theorem jointInvRoot_gram (v : V) :
    jointInvRoot L hη (regularizedGram L η v) = jointRoot L η v := by
  change jointRoot L η ((regularizedGramEquiv L hη).symm (regularizedGramEquiv L hη v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem jointRoot_inverse (v : V) : jointRoot L η (jointInvRoot L hη v) = v := by
  change jointRoot L η (jointRoot L η ((regularizedGramEquiv L hη).symm v)) = _
  rw [jointRoot_sq L hη.le]
  exact (regularizedGramEquiv L hη).apply_symm_apply v

theorem jointRoot_gain (a : W) (v : V) :
    regularizedFitValue L a η (wholeSolver L hη a) - regularizedFitValue L a η v =
      ‖jointInvRoot L hη (L.adjoint (a-L v) - (η:ℂ) • v)‖^2 := by
  obtain ⟨w,hw,_,h⟩ := fit_normal L a hη.le
  have hw' : regularizedGram L η w = L.adjoint a := hw
  have hu : wholeSolver L hη a = w := by
    apply regularizedGram_injective L hη
    exact (wholeSolver_estimate L hη a).1.trans hw'.symm
  have he : L.adjoint (a-L v) - (η:ℂ) • v = regularizedGram L η (w-v) := by
    rw [map_sub,map_sub,hw']
    change _ = L.adjoint a - (L.adjoint (L v) + (η:ℂ) • v)
    abel
  rw [hu,h,he,jointInvRoot_gram,jointRoot_norm_sq L hη.le,map_sub,map_sub,
    norm_sub_rev (L v),norm_sub_rev v]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {X D I K : Type*} [Fintype X] [Fintype D] [Fintype I] [Fintype K]
  {N : ℕ} (c : X → D) (f : I → X → ℂ) {η : ℝ} (hη : 0 < η)

def scoreMap (N : ℕ) :
    EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ (D × I) :=
  (cellSynthesis N c f).adjoint ∘L wholeLeft (wholeDesign f) hη -
    (η:ℂ) • (constantCoefficients D I ∘L wholeSolver (wholeDesign f) hη)

def gainMap (N : ℕ) :=
  jointInvRoot (cellSynthesis N c f) hη ∘L scoreMap c f hη N

theorem rooted_gainMap (N : ℕ) :
    jointRoot (cellSynthesis N c f) η ∘L gainMap c f hη N = scoreMap c f hη N := by
  apply ContinuousLinearMap.ext
  intro v
  exact jointRoot_inverse _ hη _

variable [Nonempty D]

theorem gain_square_column (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N)
    (v : EuclideanSpace ℂ X) :
    fitPartitionEnergy (fun _ => 1) c (rawDesign f) η v -
      fitPartitionEnergy (fun _ => 1) (fun _ => ()) (rawDesign f) η v =
        ‖gainMap c f hη N v‖^2 := by
  rw [regularized_partition c f v hN hc hη,regularized_whole c f v hN hc hη]
  rw [jointRoot_gain _ hη,← ContinuousLinearMap.comp_apply,cell_whole_design c f hc]
  rfl

theorem gain_square (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N)
    (a : K → EuclideanSpace ℂ X) :
    fitWindowGain (fun _ => 1) c (rawDesign f) η a =
      ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))⁻¹ * ∑ z, ‖gainMap c f hη N (a z)‖^2 := by
  rw [fitWindowGain,fitWindowEnergy,fitWindowEnergy,← mul_sub,← sum_sub_distrib]
  exact congrArg (_ * ·) (sum_congr rfl fun z _ => gain_square_column c f hη hN hc _)

def principalColumn (P : Matrix X K ℂ) (z : K) : EuclideanSpace ℂ X :=
  (Real.sqrt ((Fintype.card X:ℝ)*Fintype.card K):ℂ) •
    (WithLp.toLp 2 (fun x => P x z) : EuclideanSpace ℂ X)

variable [DecidableEq X]

omit [Nonempty D] in
theorem gainMap_column (N : ℕ) (P : Matrix X K ℂ) (z : K) :
    gainMap c f hη N (principalColumn P z) =
      (Real.sqrt ((Fintype.card X:ℝ)*Fintype.card K):ℂ) •
        (WithLp.toLp 2 (fun p => (matrixRep (gainMap c f hη N) * P) p z) :
          EuclideanSpace ℂ (D × I)) := by
  rw [principalColumn,map_smul]
  congr 1
  conv_lhs => rw [← matrixRep_eq (gainMap c f hη N)]
  rfl

theorem gain_square_matrix [Nonempty X] [Nonempty K]
    (hN : 0 < N) (hc : ∀ d, (synthesisFiber c d).card = N) (P : Matrix X K ℂ) :
    fitWindowGain (fun _ => 1) c (rawDesign f) η (principalColumn P) =
      matrixHSsq (matrixRep (gainMap c f hη N) * P) := by
  have hp : 0 < (Fintype.card X:ℝ)*Fintype.card K := by positivity
  rw [gain_square c f hη hN hc]
  simp only [gainMap_column,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le,← mul_sum,inv_mul_cancel_left₀ hp.ne']
  rw [matrixHSsq,sum_comm]
  exact sum_congr rfl fun z _ => EuclideanSpace.norm_sq_eq _

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y I J Z : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J] [DecidableEq Z]

theorem fittedResidual_hs (L : Matrix X I ℂ) {η : ℝ} (hη : 0 < η) (P : Matrix X Z ℂ) :
    matrixHSsq (fittedResidual L hη P) ≤ matrixHSsq P := by
  refine (matrixHSsq_mul_le _ _).trans ?_
  rw [fittedLeft_eq]
  exact mul_le_of_le_one_left (matrixHSsq_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (wholeLeft_norm _ hη))

theorem terminal_trace_bound (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    (D : Matrix Z Z ℂ) (hD : ‖D‖ ≤ 1) {A : ℝ} (hT : ‖T‖ ≤ A) :
    ‖(Pᴴ*T*S*D).trace‖ ≤ A*(matrixHSsq P+matrixHSsq S) := by
  have ha := (norm_nonneg _).trans hT
  have hs : matrixHSsq (T*S*D) ≤ A^2 * matrixHSsq S := by
    have h₁ : matrixHSsq (T*S*D) ≤ ‖D‖^2*matrixHSsq (T*S) := matrixHSsq_mul_le_right _ _
    have h₂ : matrixHSsq (T*S) ≤ ‖T‖^2*matrixHSsq S := matrixHSsq_mul_le _ _
    exact (h₁.trans (mul_le_of_le_one_left (matrixHSsq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hD))).trans (h₂.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT _) (matrixHSsq_nonneg _)))
  rw [Matrix.mul_assoc Pᴴ,Matrix.mul_assoc Pᴴ]
  refine (rectangular_trace_hs _ _).trans ?_
  rw [matrixHSsq_conjTranspose]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (by positivity)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ha
  have h := sq_nonneg (Real.sqrt (matrixHSsq P)-Real.sqrt (matrixHSsq S))
  rw [sub_sq,Real.sq_sqrt (matrixHSsq_nonneg _),Real.sq_sqrt (matrixHSsq_nonneg _)] at h
  linarith [matrixHSsq_nonneg P,matrixHSsq_nonneg S]

def resolutionSign (t : ℕ) : Matrix (Fin t) (Fin t) ℂ :=
  Matrix.diagonal fun z => sign 1 t z.val

theorem resolutionSign_norm (t : ℕ) : ‖resolutionSign t‖ ≤ 1 :=
  sampleDiagonal_norm _ fun _ => (horizontalSign_norm _ _ _).le

theorem residual_terminal_trace {t : ℕ} (P : Matrix X (Fin t) ℂ) (T : Matrix X Y ℂ)
    (S : Matrix Y (Fin t) ℂ) (L : Matrix X I ℂ) (R : Matrix Y J ℂ)
    {η A : ℝ} (hη : 0 < η) (hT : ‖T‖ ≤ A) :
    ‖((fittedResidual L hη P)ᴴ*T*fittedResidual R hη S*resolutionSign t).trace‖ ≤
      A*(matrixHSsq P+matrixHSsq S) :=
  (terminal_trace_bound _ _ _ _ (resolutionSign_norm t) hT).trans
    (mul_le_mul_of_nonneg_left (add_le_add (fittedResidual_hs L hη P)
      (fittedResidual_hs R hη S)) ((norm_nonneg _).trans hT))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y D I K : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype I] [Fintype K]
    (N : ℕ) (a : X → D) (b : Y → D) (f : I → X → ℂ) (g : I → Y → ℂ)
    {η : ℝ} (hη : 0 < η)
    (T : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I))

theorem scoreMap_cancel (h : ∀ u, T (constantCells D u) = 0) (v : EuclideanSpace ℂ X) :
    T (scoreMap a f hη N v) =
      T ((cellSynthesis N a f).adjoint (wholeLeft (wholeDesign f) hη v)) := by
  have he (w : EuclideanSpace ℂ I) : T (constantCoefficients D I w) = 0 :=
    h ((Real.sqrt (Fintype.card D):ℂ)⁻¹ • w)
  simp only [scoreMap,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    map_sub,map_smul,he,smul_zero,sub_zero]

theorem principal_factor
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0) :
    let L := cellSynthesis N a f
    let R := cellSynthesis N b g
    let A := wholeLeft (wholeDesign f) hη
    let B := wholeLeft (wholeDesign g) hη
    A.adjoint ∘L (L ∘L T ∘L R.adjoint) ∘L B =
      (gainMap a f hη N).adjoint ∘L (jointRoot L η ∘L T ∘L jointRoot R η) ∘L
        gainMap b g hη N := by
  intro L R A B
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro u
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_right L,← ContinuousLinearMap.adjoint_inner_right (jointRoot L η),
    jointRoot_adjoint]
  have he (w) : jointRoot L η (gainMap a f hη N w) = scoreMap a f hη N w :=
    jointRoot_inverse _ hη _
  have he' (w) : jointRoot R η (gainMap b g hη N w) = scoreMap b g hη N w :=
    jointRoot_inverse _ hη _
  rw [he,he',scoreMap_cancel N b g hη T (fun w => (h w).1)]
  simp only [← ContinuousLinearMap.adjoint_inner_right T,
    scoreMap_cancel N a f hη T.adjoint (fun w => (h w).2)]
  rfl

variable [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq D]

omit [DecidableEq D] in
theorem fittedLeft_matrix (L : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X) :
    fittedLeft (matrixRep L) hη = matrixRep (wholeLeft L hη) := by
  apply Matrix.toEuclideanLin.injective
  have h := fittedLeft_eq (matrixRep L) hη
  rw [matrixRep_eq] at h
  conv_rhs => rw [matrixRep,LinearEquiv.apply_symm_apply]
  exact congrArg ContinuousLinearMap.toLinearMap h

set_option maxHeartbeats 600000 in
theorem principal_matrix (P : Matrix X K ℂ) (S : Matrix Y K ℂ)
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0) :
    let L := cellSynthesis N a f
    let R := cellSynthesis N b g
    let A := fittedResidual (matrixRep (wholeDesign f)) hη P
    let B := fittedResidual (matrixRep (wholeDesign g)) hη S
    Aᴴ * matrixRep (L ∘L T ∘L R.adjoint) * B =
      (matrixRep (gainMap a f hη N) * P)ᴴ *
      matrixRep (jointRoot L η ∘L T ∘L jointRoot R η) *
      (matrixRep (gainMap b g hη N) * S) := by
  intro L R A B
  have he := congrArg matrixRep (principal_factor N a b f g hη T h)
  rw [matrixRep_comp,matrixRep_comp _ (wholeLeft (wholeDesign g) hη),
    matrixRep_comp (gainMap a f hη N).adjoint,
    matrixRep_comp _ (gainMap b g hη N), matrixRep_adjoint,matrixRep_adjoint] at he
  unfold A B fittedResidual
  rw [fittedLeft_matrix,fittedLeft_matrix,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  simpa only [L,R,Matrix.mul_assoc] using congrArg (fun F => Pᴴ * F * S) he

variable [Nonempty X] [Nonempty Y] [Nonempty K] [Nonempty D] [DecidableEq K]

set_option maxHeartbeats 650000 in
theorem principal_pointwise (P : Matrix X K ℂ) (S : Matrix Y K ℂ)
    (Z : Matrix K K ℂ) (hZ : ‖Z‖ ≤ 1) (hN : 0 < N)
    (ha : ∀ d, (synthesisFiber a d).card = N) (hb : ∀ d, (synthesisFiber b d).card = N)
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0)
    {H : ℝ}
    (hT : ‖jointRoot (cellSynthesis N a f) η ∘L T ∘L jointRoot (cellSynthesis N b g) η‖ ≤ H) :
    let L := cellSynthesis N a f
    let R := cellSynthesis N b g
    let A := fittedResidual (matrixRep (wholeDesign f)) hη P
    let B := fittedResidual (matrixRep (wholeDesign g)) hη S
    ‖(Aᴴ * matrixRep (L ∘L T ∘L R.adjoint) * B * Z).trace‖ ≤
      H * (fitWindowGain (fun _ => 1) a (rawDesign f) η (principalColumn P) +
        fitWindowGain (fun _ => 1) b (rawDesign g) η (principalColumn S)) := by
  have he := principal_matrix N a b f g hη T P S h
  intro L R A B
  rw [he,gain_square_matrix a f hη hN ha,gain_square_matrix b g hη hN hb]
  refine terminal_trace_bound _ _ _ _ hZ ?_
  change ‖(matrixRep (jointRoot L η ∘L T ∘L jointRoot R η)).toEuclideanLin.toContinuousLinearMap‖ ≤ H
  rw [matrixRep_eq]
  exact hT

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

/-- The measures include the scale weight and the restriction to good
charts. They may be different at different levels. -/
structure TailSum (Ω : Type*) [MeasurableSpace Ω] where
  S : Finset ℕ
  t : ℕ → ℕ
  μ : ℕ → Measure Ω
  pos : ∀ k ∈ S, 0 < t k
  separated : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*t j ≤ t i

namespace TailSum

variable {Ω : Type*} [MeasurableSpace Ω] (T : TailSum Ω)

def total (f : ℕ → Ω → ℝ) :=
  ∑ k ∈ T.S, ∫⁻ ξ, ENNReal.ofReal (f k ξ) ∂T.μ k

def Regular (f : ℕ → Ω → ℝ) : Prop :=
  ∀ k ∈ T.S, AEMeasurable (f k) (T.μ k)

theorem mono {f g : ℕ → Ω → ℝ} (h : ∀ k ∈ T.S, ∀ ξ, f k ξ ≤ g k ξ) :
    T.total f ≤ T.total g :=
  sum_le_sum fun k hk => lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (h k hk ξ)

theorem const_mul {c : ℝ} (hc : 0 ≤ c) (f : ℕ → Ω → ℝ) :
    T.total (fun k ξ => c*f k ξ) = ENNReal.ofReal c * T.total f := by
  unfold total
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem add {f g : ℕ → Ω → ℝ} (hf : ∀ k ξ, 0 ≤ f k ξ) (hg : ∀ k ξ, 0 ≤ g k ξ)
    (hm : T.Regular g) :
    T.total (fun k ξ => f k ξ + g k ξ) = T.total f + T.total g := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [ENNReal.ofReal_add (hf k _) (hg k _)]
  exact lintegral_add_right' _ (hm k hk).ennreal_ofReal

theorem two_terms {x f g : ℕ → Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ k ξ, 0 ≤ f k ξ) (hg : ∀ k ξ, 0 ≤ g k ξ) (hm : T.Regular g)
    (h : ∀ k ∈ T.S, ∀ ξ, x k ξ ≤ a*f k ξ+b*g k ξ) :
    T.total x ≤ ENNReal.ofReal a*T.total f + ENNReal.ofReal b*T.total g := by
  rw [← T.const_mul ha,← T.const_mul hb,← T.add (fun _ _ => mul_nonneg ha (hf _ _))
    (fun _ _ => mul_nonneg hb (hg _ _)) (fun k hk => (hm k hk).const_mul b)]
  exact T.mono h

theorem gram_total {C : ℝ} {R Q J : ℕ} (hC : 0 ≤ C)
    (hs : ∀ k ∈ T.S, max 1 (4*C)*(R:ℝ)*(Q:ℝ)^2*J ≤ T.t k)
    {x f g : ℕ → Ω → ℝ} (hf : ∀ k ξ, 0 ≤ f k ξ) (hg : ∀ k ξ, 0 ≤ g k ξ)
    (hm : T.Regular g)
    (h : ∀ k ∈ T.S, ∀ ξ, x k ξ ≤ f k ξ + gramError C R Q J (T.t k)*g k ξ)
    {B : ℝ≥0∞} (hB : ∀ k ∈ T.S, (∫⁻ ξ, ENNReal.ofReal (g k ξ) ∂T.μ k) ≤ B) :
    T.total x ≤ T.total f + B := by
  let e := fun k => gramError C R Q J (T.t k)
  have he (k) : 0 ≤ e k := gramError_nonneg hC _ _ _ _
  have hs' := gramError_sum hC R Q J T.S T.t T.pos T.separated hs
  refine (T.mono h).trans ?_
  rw [T.add hf (fun k ξ => mul_nonneg (he k) (hg k ξ)) (fun k hk => (hm k hk).const_mul (e k))]
  refine add_le_add le_rfl (le_trans ?_ (gramError_weighted hC hs' hB))
  refine sum_le_sum fun k _ => le_of_eq ?_
  simp only [ENNReal.ofReal_mul (he k)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end TailSum
end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical InnerProductSpace Matrix.Norms.L2Operator ENNReal
namespace NilpotentActions

/-- The rows, columns and real cells may vary from one chart to the
next. The index I comprises all pairs of a list slot and a character. -/
structure PrincipalSample (I : Type) [Fintype I] where
  X : Type
  Y : Type
  D : Type
  K : Type
  [finiteX : Fintype X]
  [finiteY : Fintype Y]
  [finiteD : Fintype D]
  [finiteK : Fintype K]
  [x : Nonempty X]
  [y : Nonempty Y]
  [d : Nonempty D]
  [k : Nonempty K]
  N : ℕ
  a : X → D
  b : Y → D
  f : I → X → ℂ
  g : I → Y → ℂ
  P : Matrix X K ℂ
  S : Matrix Y K ℂ
  Z : Matrix K K ℂ
  T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X
  middle : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I)

attribute [instance] PrincipalSample.finiteX PrincipalSample.finiteY PrincipalSample.finiteD
  PrincipalSample.finiteK PrincipalSample.x PrincipalSample.y PrincipalSample.d PrincipalSample.k

variable {I : Type} [Fintype I] {n Q b c : ℕ} {θ C H E : ℝ}

namespace PrincipalSample
variable (A : PrincipalSample I)

def left := cellSynthesis A.N A.a A.f
def right := cellSynthesis A.N A.b A.g
def model := A.left ∘L A.middle ∘L A.right.adjoint

def totalGain (η : ℝ) :=
  fitWindowGain (fun _ => 1) A.a (rawDesign A.f) η (principalColumn A.P) +
    fitWindowGain (fun _ => 1) A.b (rawDesign A.g) η (principalColumn A.S)

def contribution {η : ℝ} (hη : 0 < η) :=
  let P := fittedResidual (matrixRep (wholeDesign A.f)) hη A.P
  let S := fittedResidual (matrixRep (wholeDesign A.g)) hη A.S
  ‖(Pᴴ * matrixRep A.model * S * A.Z).trace‖

structure Valid (n Q b c : ℕ) (θ C H E : ℝ) : Prop where
  count : 0 < A.N
  leftCount : ∀ d, (synthesisFiber A.a d).card = A.N
  rightCount : ∀ d, (synthesisFiber A.b d).card = A.N
  sign : ‖A.Z‖ ≤ 1
  cancels : ∀ u, A.middle (constantCells A.D u) = 0 ∧ A.middle.adjoint (constantCells A.D u) = 0
  middleNorm : ‖A.middle‖ ≤ H
  small : ‖A.T‖ ≤ C*θ
  scale : 1 + ‖A.left‖ + ‖A.right‖ ≤ wholeScale n Q b c
  approximation : ‖A.T-A.model‖ ≤ E

theorem contribution_le (hθ : 0 < θ) (hθ' : θ ≤ 1) (hC : 0 ≤ C)
    (h : A.Valid n Q b c θ C H E) :
    A.contribution (wholeEta_pos hθ n Q b c) ≤
      (C+H+1)*(θ+E) * A.totalGain (wholeEta θ n Q b c) :=
  principal_pointwise A.N A.a A.b A.f A.g (wholeEta_pos hθ n Q b c)
    A.middle A.P A.S A.Z h.sign h.count h.leftCount h.rightCount h.cancels
    (joint_gram_norm A.left A.right A.middle A.T hθ hθ' hC h.middleNorm h.small
      h.scale h.approximation)

end PrincipalSample

theorem principal_total {Ω : Type*} [MeasurableSpace Ω] (R : TailSum Ω)
    (A : ℕ → Ω → PrincipalSample I) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (h : ∀ k ∈ R.S, ∀ ξ, (A k ξ).Valid n Q b c θ C H E)
    {Y : ℝ} (hY : R.total (fun k ξ => (A k ξ).totalGain (wholeEta θ n Q b c)) ≤ ENNReal.ofReal Y) :
    R.total (fun k ξ => (A k ξ).contribution (wholeEta_pos hθ n Q b c)) ≤
      ENNReal.ofReal ((C+H+1)*(θ+E)*Y) := by
  have hp : 0 ≤ (C+H+1)*(θ+E) := by positivity
  refine (R.mono (fun k hk ξ => (A k ξ).contribution_le hθ hθ' hC (h k hk ξ))).trans ?_
  rw [R.const_mul hp,ENNReal.ofReal_mul hp]
  exact mul_le_mul_of_nonneg_left hY (by positivity)

end NilpotentActions
end

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

def principalConstant (C : ℝ) (p : ℕ) :=
  1 + C * (1 + p / Real.log 2)

theorem principal_height {Q h j p : ℕ} (hQ : Q = 2^h) (hj : j = p*h) :
    (j:ℝ)+1 ≤ (1 + (p:ℝ)/Real.log 2) * (1 + Real.log Q) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (Q:ℝ) = h * Real.log 2 := by
    rw [hQ,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have he : ((p:ℝ)/Real.log 2)*Real.log Q = j := by
    rw [hlog,hj,Nat.cast_mul]
    field_simp
  have h₁ : 0 ≤ Real.log (Q:ℝ) := by rw [hlog]; positivity
  have h₂ : 0 ≤ (p:ℝ)/Real.log 2 := by positivity
  linarith

theorem principal_gain_rate {n p b d h Q j : ℕ} {R ε G P σ : ℝ}
    (hQ : Q = 2^h) (hj : j = p*h) (hR : 0 ≤ R) (hr : R ≤ (Q:ℝ)^n)
    (hε : 0 ≤ ε) (hG : 0 ≤ G) (hP : 0 ≤ P) (hσ : 0 ≤ σ) :
    G*(j+1) + P*R^ε*(2:ℝ)^(((b*d:ℕ):ℝ)*ε*j)*σ^(2*ε) ≤
      principalConstant G p *
        (1+Real.log Q + P*(Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε)*σ^(2*ε)) := by
  have h₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 0 ≤ Real.log (Q:ℝ) := by
    rw [hQ,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    positivity
  have hA := resolution_rank (b := b) (d := d) hε hQ hj hR hr
  have hB := mul_le_mul_of_nonneg_left (principal_height hQ hj) hG
  have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hP)
    (show 0 ≤ σ^(2*ε) by positivity)
  rw [← mul_assoc P] at hC
  rw [principalConstant,add_mul,one_mul]
  refine (add_le_add hB hC).trans ?_
  have hD : 0 ≤ G*(1+(p:ℝ)/Real.log 2)*(P*(Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε)*σ^(2*ε)) := by positivity
  linarith only [hD,h₁]

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

/-- The coefficient on the logarithmic term is uniform in both lists.
The second term absorbs the character rank and cell depth. -/
theorem principal_trace (T : TailSum Ω) (A : ℕ → Ω → PrincipalSample I)
    {n p b d h Q j slots u v : ℕ} {θ C H E R ε G P σ V δ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hQ : Q = 2^h) (hj : j = p*h) (hR : 0 ≤ R) (hr : R ≤ (Q:ℝ)^n)
    (hε : 0 ≤ ε) (hG : 0 ≤ G) (hP : 0 ≤ P) (hσ : 0 ≤ σ) (hV : 0 ≤ V)
    (ha : ∀ k ∈ T.S, ∀ ξ, (A k ξ).Valid slots Q u v θ C H (E*(Q:ℝ)^(-δ)))
    (hg : T.total (fun k ξ => (A k ξ).totalGain (wholeEta θ slots Q u v)) ≤
      ENNReal.ofReal (V*(G*(j+1)+P*R^ε*(2:ℝ)^(((b*d:ℕ):ℝ)*ε*j)*σ^(2*ε)))) :
    T.total (fun k ξ => (A k ξ).contribution (wholeEta_pos hθ slots Q u v)) ≤
      ENNReal.ofReal ((C+H+1)*(θ+E*(Q:ℝ)^(-δ))*
        (V*principalConstant G p*(1+Real.log Q+P*(Q:ℝ)^(((n+p*b*d:ℕ):ℝ)*ε)*σ^(2*ε)))) := by
  refine principal_total T A hθ hθ' hC hH (by positivity) ha (hg.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_assoc V]
  exact mul_le_mul_of_nonneg_left (principal_gain_rate hQ hj hR hr hε hG hP hσ) hV

namespace GradedModel

universe v x

/-- For the principal fit the dimension is the list length times the
number of characters. Only the second term of the estimate sees that
dimension. -/
theorem KernelFitBound.principal {d : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
    {A B ε C H : ℝ} {L m₀ : ℕ}
    (h : M.KernelFitBound.{0,v,0,x} A B ε C H L m₀)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    {α : Type v} {I J : Type} [Fintype I] [Fintype J]
    {D N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {X : ℕ → U → Type x} [∀ k z, Fintype (X k z)]
    (T : G.Targets A B X) {P : ℝ} (hk : K ≤ N) (hL : 2 ≤ L) (hD : scale L N 0 ≤ D)
    (hp : M.ChangeBudget Z.marks P D)
    (a : M.EntryKernel) (hs : M.entrySupported (M.matrixBox D) a) (ha : ∀ p, ‖a p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ)
    (F : List α → EuclideanSpace ℂ (J × I) →L[ℂ] EuclideanSpace ℂ W)
    {η : List α → ℝ} (hη : ∀ l, 0 ≤ η l)
    {n p Q u j : ℕ} (hQ : Q = 2^u) (hj : j = p*u) (hr : Fintype.card I ≤ Q^n) :
    let Y := M.truncateLevels side hL N a σ
    T.total (fun (_ : Unit) (z : U) => kernelData Y F hη z.val) j ≤
      ENNReal.ofReal ((D:ℝ)^M.homogeneousDimension * principalConstant C p *
        (1+Real.log Q + H*((P+1)*(Fintype.card J:ℝ)^ε)*
          (Q:ℝ)^(((n+p*M.rowDimension*d:ℕ):ℝ)*ε)*σ^(2*ε))) := by
  have hP := hp.nonneg
  have hdim : (Module.finrank ℂ (EuclideanSpace ℂ (J × I)):ℝ) ≤
      (Fintype.card J:ℝ)*Fintype.card I := by simp
  have hc := principal_gain_rate (b := M.rowDimension) (d := d) (n := n)
    hQ hj (Nat.cast_nonneg (Fintype.card I)) (by exact_mod_cast hr) hε hC
    (show 0 ≤ H*((P+1)*(Fintype.card J:ℝ)^ε) by positivity) hσ.le
  refine (h T hk hL hD hp a hs ha hσ F hη (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hdim j).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc ((D:ℝ)^M.homogeneousDimension)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- h is the exponent of the dyadic resolution. p is the separation
exponent, and t is the length of one test. -/
def ResolutionAllowed (C : ℝ) (p t h : ℕ) := C*((2:ℝ)^h)^p ≤ t

def terminalExponent (C : ℝ) (p t : ℕ) := Nat.findGreatest (ResolutionAllowed C p t) t

variable {C : ℝ} {p t i j h h₀ : ℕ}

theorem ResolutionAllowed.le_length (hC : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t h) : h ≤ t := by
  have hq : (2:ℝ)^h ≤ t := (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    hp.ne').trans ((le_mul_of_one_le_left (by positivity) hC).trans ha)
  exact (Nat.lt_two_pow_self).le.trans (by exact_mod_cast hq)

theorem ResolutionAllowed.mono (hC : 0 ≤ C) (ha : ResolutionAllowed C p t j)
    (hij : i ≤ j) : ResolutionAllowed C p t i := by
  refine le_trans ?_ ha
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij) _) hC

theorem ResolutionAllowed.terminal (hC : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t h₀) : ResolutionAllowed C p t (terminalExponent C p t) :=
  Nat.findGreatest_spec (ha.le_length hC hp) ha

theorem ResolutionAllowed.le_terminal (hC : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t h) : h ≤ terminalExponent C p t :=
  Nat.le_findGreatest (ha.le_length hC hp) ha

theorem terminalExponent_iff (hC : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t h₀) :
    h ≤ terminalExponent C p t ↔ ResolutionAllowed C p t h :=
  ⟨(ha.terminal hC hp).mono (zero_le_one.trans hC),fun hh => hh.le_terminal hC hp⟩

theorem terminalExponent_maximal (hC : 1 ≤ C) (hp : 0 < p) (t : ℕ) :
    (t:ℝ) < C*((2:ℝ)^(terminalExponent C p t+1))^p := by
  by_contra! h
  have hh : ResolutionAllowed C p t (terminalExponent C p t+1) := h
  exact Nat.not_succ_le_self _ (hh.le_terminal hC hp)

/-- The approximation beyond h₀ is a terminal error plus successive
differences of the models at resolutions 2^(h+1) and 2^h. -/
theorem resolution_telescope {E : Type*} [AddCommGroup E] (T : E) (A : ℕ → E)
    (hC : 1 ≤ C) (hp : 0 < p) (ha : ResolutionAllowed C p t h₀) :
    T-A h₀ = T-A (terminalExponent C p t) +
      ∑ h ∈ Ico h₀ (terminalExponent C p t), (A (h+1)-A h) := by
  rw [sum_Ico_eq_sub _ (ha.le_terminal hC hp),sum_range_sub,sum_range_sub]
  abel

/-- Once a level admits a fixed resolution, all earlier levels do. -/
theorem resolution_initial {L K : ℕ} (hL : 2 ≤ L) (hij : i ≤ j)
    (ha : ResolutionAllowed C p (scale L K j) h) :
    ResolutionAllowed C p (scale L K i) h := by
  have hpow : scale L K j ≤ scale L K i :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hij _)
  exact le_trans ha (Nat.cast_le.mpr hpow)

theorem resolution_active_iff (hC : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t h₀) :
    h ∈ Ico h₀ (terminalExponent C p t) ↔ h₀ ≤ h ∧ ResolutionAllowed C p t (h+1) := by
  rw [mem_Ico,← terminalExponent_iff hC hp ha]
  rfl

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def resolutionDecay (δ : ℝ) (h : ℕ) := ((2:ℝ)^h)^(-δ)

def resolutionConstant (δ : ℝ) := (1-(2:ℝ)^(-δ))⁻¹

theorem resolutionConstant_pos {δ : ℝ} (hδ : 0 < δ) : 0 < resolutionConstant δ :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

theorem resolutionDecay_pos (δ : ℝ) (h : ℕ) : 0 < resolutionDecay δ h := by
  unfold resolutionDecay
  positivity

theorem resolutionDecay_eq (δ : ℝ) (h : ℕ) : resolutionDecay δ h = ((2:ℝ)^(-δ))^h := by
  rw [resolutionDecay,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (h:ℝ)]

theorem resolutionDecay_le_one {δ : ℝ} (hδ : 0 < δ) (h : ℕ) : resolutionDecay δ h ≤ 1 := by
  rw [resolutionDecay_eq]
  exact pow_le_one₀ (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).le

theorem resolutionDecay_sum {δ : ℝ} (hδ : 0 < δ) (S : Finset ℕ) {h₀ : ℕ}
    (hs : ∀ h ∈ S, h₀ ≤ h) :
    ∑ h ∈ S, resolutionDecay δ h ≤ resolutionConstant δ * resolutionDecay δ h₀ := by
  let q := (2:ℝ)^(-δ)
  let f := fun h : ℕ => h-h₀
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hi : (↑S : Set ℕ).InjOn f := by
    intro a ha b hb he
    have h₁ := hs a ha
    have h₂ := hs b hb
    unfold f at he
    omega
  have hg : (∑ k ∈ S.image f, q^k) ≤ (1-q)⁻¹ :=
    ((summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun k _ => pow_nonneg hq k)).trans_eq
      (tsum_geometric_of_lt_one hq hq')
  rw [sum_image hi] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (resolutionDecay_pos δ h₀).le)
  rw [sum_mul,resolutionDecay_eq]
  refine sum_le_sum fun h hh => le_of_eq ?_
  rw [resolutionDecay_eq,← pow_add,Nat.sub_add_cancel (hs h hh)]

theorem resolution_scale_separation {L K i j p : ℕ} (hL : 2 ≤ L) (hj : j ≤ K) (hij : i+p ≤ j) :
    2^p*scale L K j ≤ scale L K i := by
  unfold scale
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL p)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

variable {L K p h₀ : ℕ} {C : ℝ}

/-- Moving p levels toward larger lengths at least doubles the largest
admissible resolution. -/
theorem terminalExponent_increase (hC : 1 ≤ C) (hp : 0 < p) (hL : 2 ≤ L)
    {i j : ℕ} (hj : j ≤ K) (hij : i+p ≤ j) (ha : ResolutionAllowed C p (scale L K j) h₀) :
    terminalExponent C p (scale L K j) < terminalExponent C p (scale L K i) := by
  have ht := ha.terminal hC hp
  let H := terminalExponent C p (scale L K j)
  have h : ResolutionAllowed C p (scale L K i) (H+1) := by
    unfold ResolutionAllowed
    rw [pow_succ,mul_pow,← mul_assoc,mul_comm]
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^p)).trans ?_
    exact_mod_cast resolution_scale_separation hL hj hij
  exact h.le_terminal hC hp

theorem terminalExponent_card (hC : 1 ≤ C) (hp : 0 < p) (hL : 2 ≤ L) (S : Finset ℕ)
    (hK : ∀ k ∈ S, k ≤ K) (ha : ∀ k ∈ S, ResolutionAllowed C p (scale L K k) h₀) (u : ℕ) :
    (S.filter fun k => terminalExponent C p (scale L K k) = u).card ≤ p := by
  let A := S.filter fun k => terminalExponent C p (scale L K k) = u
  change A.card ≤ p
  by_cases hA : A.Nonempty
  · let i := A.min' hA
    have hi : i ∈ A := A.min'_mem hA
    have hs : A ⊆ Ico i (i+p) := by
      intro j hj
      refine mem_Ico.mpr ⟨A.min'_le j hj,?_⟩
      by_contra! hij
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      have h := terminalExponent_increase hC hp hL (hK j hj) hij (ha j hj)
      rw [hj',(mem_filter.mp hi).2] at h
      exact lt_irrefl u h
    simpa using card_le_card hs
  · simp [not_nonempty_iff_eq_empty.mp hA]

theorem terminalDecay_sum (hC : 1 ≤ C) (hp : 0 < p) (hL : 2 ≤ L) (S : Finset ℕ)
    (hK : ∀ k ∈ S, k ≤ K) (ha : ∀ k ∈ S, ResolutionAllowed C p (scale L K k) h₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ k ∈ S, resolutionDecay δ (terminalExponent C p (scale L K k)) ≤
      (p:ℝ) * (resolutionConstant δ * resolutionDecay δ h₀) := by
  let f := fun k => terminalExponent C p (scale L K k)
  have hh : ∀ h ∈ S.image f, h₀ ≤ h := by
    intro h he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    exact (ha k hk).le_terminal hC hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (resolutionDecay_sum hδ _ hh) (Nat.cast_nonneg p))
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi),mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sum_congr rfl (g := fun _ => resolutionDecay δ u)
    (fun k hk => congrArg _ (mem_filter.mp hk).2),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (terminalExponent_card hC hp hL S hK ha u))
    (resolutionDecay_pos δ u).le

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- At one fixed length and index plane, the lists, the designs and the
models may vary with the triple and the vertical origin. -/
structure ResolutionLevel (B t : ℕ) (I J : Type) where
  γ : Origins
  H : Finset Triple
  level : ℕ
  q : ℤ
  fixed : ∀ h ∈ H, h.1 = level
  plane : ∀ h ∈ H, h.2.1+h.2.2.1+h.2.2.2 = q
  V : Triple → Finset M.SampleVertical
  W : Triple → Finset M.SampleVertical
  P : M.SampleKernel
  S : M.SampleKernel
  good : Triple → M.CutoffVertical → Prop
  L : ∀ h, M.CutoffVertical → Matrix (Fin t × V h) I ℂ
  R : ∀ h, M.CutoffVertical → Matrix (Fin t × W h) J ℂ
  T : ∀ h, M.CutoffVertical → Matrix (Fin t × V h) (Fin t × W h) ℂ
  model : ∀ h, M.CutoffVertical → ℕ → Matrix (Fin t × V h) (Fin t × W h) ℂ

namespace ResolutionLevel

variable {M} {B t p h₀ : ℕ} {C E δ η : ℝ} {I J : Type} [Fintype I] [Fintype J]
  (A : M.ResolutionLevel B t I J)

def leftData (h : Triple) (ξ : M.CutoffVertical) :=
  M.windowMatrix true B (grid A.γ t h) t ξ A.P (A.V h)

def rightData (h : Triple) (ξ : M.CutoffVertical) :=
  M.windowMatrix false B (grid A.γ t h) t ξ A.S (A.W h)

def traceAt (hη : 0 < η) (h : Triple) (ξ : M.CutoffVertical) :
    Matrix (Fin t × A.V h) (Fin t × A.W h) ℂ →+ ℂ where
  toFun T :=
    ((fittedResidual (A.L h ξ) hη (A.leftData h ξ))ᴴ * T *
      fittedResidual (A.R h ξ) hη (A.rightData h ξ) * resolutionSign t).trace
  map_zero' := by simp
  map_add' T U := by rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,Matrix.trace_add]

def Approximates (C E δ : ℝ) (p : ℕ) : Prop :=
  ∀ h ∈ A.H, ∀ ξ, A.good h ξ → ∀ j, ResolutionAllowed C p t j →
    ‖A.T h ξ - A.model h ξ j‖ ≤ E*resolutionDecay δ j

def terminalCost (hη : 0 < η) (C : ℝ) (p : ℕ) : ℝ≥0∞ :=
  letI := M.finiteIndex
  ∑ h ∈ A.H, (t:ℝ≥0∞)^M.homogeneousDimension * ∫⁻ ξ,
    ENNReal.ofReal (if A.good h ξ then
      ‖A.traceAt hη h ξ (A.T h ξ - A.model h ξ (terminalExponent C p t))‖ else 0)

theorem trace_telescope (hη : 0 < η) (hC : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t h₀) (h : Triple) (ξ : M.CutoffVertical) :
    A.traceAt hη h ξ (A.T h ξ - A.model h ξ h₀) =
      A.traceAt hη h ξ (A.T h ξ - A.model h ξ (terminalExponent C p t)) +
      ∑ j ∈ Ico h₀ (terminalExponent C p t),
        A.traceAt hη h ξ (A.model h ξ (j+1)-A.model h ξ j) := by
  rw [resolution_telescope (A.T h ξ) (A.model h ξ) hC hp ha,map_add,map_sum]

variable [M.AxisLaws]

set_option maxHeartbeats 1500000 in
theorem terminalCost_le (hη : 0 < η) (hC : 1 ≤ C) (hp : 0 < p) (hE : 0 ≤ E)
    (hB : 0 < B) (ht : 0 < t) (ha : ResolutionAllowed C p t h₀)
    (hm : A.Approximates C E δ p) {U V : ℝ}
    (hP : ∀ D, M.physicalWindowEnergy A.P D ≤ U)
    (hS : ∀ D, M.physicalWindowEnergy A.S D ≤ V) :
    A.terminalCost hη C p ≤ ENNReal.ofReal (E*resolutionDecay δ (terminalExponent C p t)*(U+V)) := by
  let := M.finiteIndex
  let z := terminalExponent C p t
  let c := E*resolutionDecay δ z
  have hc : 0 ≤ c := mul_nonneg hE (resolutionDecay_pos δ z).le
  let F (h : Triple) (ξ : M.CutoffVertical) :=
    matrixHSsq (A.leftData h ξ)+matrixHSsq (A.rightData h ξ)
  have hF (h ξ) : 0 ≤ F h ξ := add_nonneg (matrixHSsq_nonneg _) (matrixHSsq_nonneg _)
  have hi (h) : Integrable (F h) volume :=
    (M.windowMass_integral hB true (grid A.γ t h) t A.P (A.V h)).1.add
      (M.windowMass_integral hB false (grid A.γ t h) t A.S (A.W h)).1
  have hlevel : (∑ h ∈ A.H, (t:ℝ)^M.homogeneousDimension * ∫ ξ, F h ξ) ≤ U+V :=
    M.window_level hB A.γ ht A.H A.fixed A.plane A.V A.W A.P A.S hP hS
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlevel hc))
  have hn (h) : 0 ≤ ∫ ξ, F h ξ := integral_nonneg (hF h)
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun h _ =>
    mul_nonneg hc (mul_nonneg (by positivity) (hn h)))]
  refine sum_le_sum fun h hh => ?_
  rw [mul_left_comm c,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((hi h).const_mul c)
    (Filter.Eventually.of_forall fun ξ => mul_nonneg hc (hF h ξ))]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  split
  · rename_i hg
    exact residual_terminal_trace _ _ _ _ _ hη (hm h hh ξ hg z (ha.terminal hC hp))
  · exact mul_nonneg hc (hF h ξ)

end ResolutionLevel
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

/-- Group the differences by resolution. For exponent j+1 the inner
sum is over the levels admitting that resolution. -/
theorem resolution_regroup {E : Type*} [AddCommMonoid E] (f : ℕ → ℕ → E)
    {p h₀ : ℕ} {C : ℝ} (hC : 1 ≤ C) (hp : 0 < p) (S : Finset ℕ) (t : ℕ → ℕ)
    (ha : ∀ k ∈ S, ResolutionAllowed C p (t k) h₀) :
    (∑ k ∈ S, ∑ j ∈ Ico h₀ (terminalExponent C p (t k)), f k j) =
      ∑ j ∈ Ico h₀ (S.sup t), ∑ k ∈ S.filter
        (fun k => ResolutionAllowed C p (t k) (j+1)), f k j := by
  simp only [sum_filter]
  rw [sum_comm (s := Ico h₀ (S.sup t))]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter]
  congr 1
  ext j
  rw [resolution_active_iff hC hp (ha k hk),mem_filter,mem_Ico]
  refine ⟨fun ⟨hl,hr⟩ => ⟨⟨hl,?_⟩,hr⟩,fun h => ⟨h.1.1,h.2⟩⟩
  exact (hr.le_length hC hp).trans (le_sup hk)

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- At any fixed testing plane there are at most p levels with the
same terminal resolution. Thus the terminal error is summable over
the long levels, with no dependence on their number. -/
theorem resolution_terminal_sum {L K B p h₀ : ℕ} (hL : 2 ≤ L) (hp : 0 < p) (hB : 0 < B)
    {C E δ η : ℝ} (hC : 1 ≤ C) (hE : 0 ≤ E) (hδ : 0 < δ) (hη : 0 < η)
    (S : Finset ℕ) (hK : ∀ k ∈ S, k ≤ K)
    (ha : ∀ k ∈ S, ResolutionAllowed C p (scale L K k) h₀)
    {I J : Type} [Fintype I] [Fintype J]
    (A : ∀ k, M.ResolutionLevel B (scale L K k) I J)
    (hm : ∀ k ∈ S, (A k).Approximates C E δ p)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hP : ∀ k ∈ S, ∀ D, M.physicalWindowEnergy (A k).P D ≤ U)
    (hS : ∀ k ∈ S, ∀ D, M.physicalWindowEnergy (A k).S D ≤ V) :
    ∑ k ∈ S, (A k).terminalCost hη C p ≤
      ENNReal.ofReal (E*(p:ℝ)*resolutionConstant δ*(U+V)*resolutionDecay δ h₀) := by
  refine (sum_le_sum fun k hk => (A k).terminalCost_le hη hC hp hE hB
    (truncationScale_pos hL K k) (ha k hk) (hm k hk) (hP k hk) (hS k hk)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg hE (resolutionDecay_pos δ _).le) (add_nonneg hU hV)),← sum_mul,← mul_sum]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (terminalDecay_sum hC hp hL S hK ha hδ) hE) (add_nonneg hU hV)).trans_eq ?_
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t Q N J : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] {W V : Finset M.IncidenceRow}
  {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq Y]

local instance compressionIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 1200000

/-- Restricting and extending the testing rows by contractions R and S
preserves the error bound for the incidence model. -/
theorem resolution_compression (f : I → W → ℂ) (g : I → V → ℂ)
    {σ : M.Vertical (R := ℝ)} {δ K : ℝ} {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    (h : M.TensorAccuracy B Q t N σ a b (K*(Q:ℝ)^(-δ)))
    (R : Matrix X W ℂ) (S : Matrix V Y ℂ) (hR : ‖R‖ ≤ 1) (hS : ‖S‖ ≤ 1) :
    ‖R * matrixRep (M.sampledBand f g t (M.normalizedRightShift t σ)) * S -
      R * matrixRep (M.modelBand f g B Q N a b) * S‖ ≤
      ((∑ i, ‖f i‖*‖g i‖)*K)*(Q:ℝ)^(-δ) := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR).trans ?_)
  change tileCountingNorm (matrixRep _ - matrixRep _) ≤ _
  rw [← matrixRep_sub,matrixRep_norm]
  exact M.incidence_models f g h

def ResolutionLevel.ModeledAt {B t : ℕ} {F G : Type}
    (A : M.ResolutionLevel B t F G) (h : Triple) (ξ : M.CutoffVertical) (u : ℕ)
    (cost : ℝ × ℝ) : Prop :=
  ∃ (W V : Finset M.IncidenceRow) (i N J : ℕ) (f : Fin i → W → ℂ) (g : Fin i → V → ℂ)
    (σ : M.Vertical (R := ℝ)) (K : ℝ) (a : W → M.CellIndex J) (b : V → M.CellIndex J)
    (R : Matrix (Fin t × A.V h) W ℂ) (S : Matrix V (Fin t × A.W h) ℂ),
    M.TensorAccuracy B (2^u) t N σ a b (K*((2^u:ℕ):ℝ)^(-cost.2)) ∧
    (∑ l, ‖f l‖*‖g l‖)*K ≤ cost.1 ∧ ‖R‖ ≤ 1 ∧ ‖S‖ ≤ 1 ∧
    A.T h ξ = R * matrixRep (M.sampledBand f g t (M.normalizedRightShift t σ)) * S ∧
    A.model h ξ u = R * matrixRep (M.modelBand f g B (2^u) N a b) * S

theorem ResolutionLevel.approximates_of_models {B t p : ℕ} {F G : Type}
    (A : M.ResolutionLevel B t F G) {C E δ : ℝ}
    (ha : ∀ h ∈ A.H, ∀ ξ, A.good h ξ → ∀ u, ResolutionAllowed C p t u →
      A.ModeledAt h ξ u (E,δ)) : A.Approximates C E δ p := by
  intro h hh ξ hg u hu
  obtain ⟨W,V,i,N,J,f,g,σ,K,a,b,R,S,hh,hK,hR,hS,ht,hm⟩ := ha h hh ξ hg u hu
  rw [ht,hm]
  refine (resolution_compression f g hh R S hR hS).trans ?_
  dsimp only
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right hK (resolutionDecay_pos δ u).le

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

universe v x

variable {d : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
  {A B ε C H : ℝ} {L m₀ : ℕ}

/-- Apply the fit estimate to the unpenalized design at order Q. The constant in
the resulting bound does not involve the coarse resolution. -/
theorem RawFitBound.tail (h : M.RawFitBound.{0,v,0,x} A B ε C H L m₀)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    {α : Type v} {I J : Type} [Fintype I] [Fintype J]
    {D N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {X : ℕ → U → Type x} [∀ k z, Fintype (X k z)]
    (T : G.Targets A B X) {P : ℝ} (hk : K ≤ N) (hL : 2 ≤ L) (hD : scale L N 0 ≤ D)
    (hp : M.ChangeBudget Z.marks P D)
    (a : M.EntryKernel) (hs : M.entrySupported (M.matrixBox D) a) (ha : ∀ p, ‖a p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hs' : σ ≤ 1)
    (F : List α → EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ W)
    {b : ℝ} (hb : 0 < b) (f : J → List α → W → ℂ) (hf : ∀ i l x, ‖f i l x‖ ≤ b)
    {n p Q u j : ℕ} (hQ : Q = 2^u) (hj : j = p*u) (hr : Fintype.card I ≤ Q^n)
    {C₁ δ : ℝ} (hg : 1+(j:ℝ)+(Q:ℝ)^(((n+p*M.rowDimension*d:ℕ):ℝ)*ε) ≤ C₁*(Q:ℝ)^(δ/2)) :
    let Y := M.truncateLevels side hL N a σ
    T.total (fun i (z : U) => rawData Y F (η := fun _ => 0) (fun _ => le_rfl) (f i) z.val) j ≤
      ENNReal.ofReal ((Fintype.card J:ℝ)*b^2*(C+H*(P+1))*C₁*(Q:ℝ)^(δ/2)*
        (D:ℝ)^M.homogeneousDimension) := by
  have hP := hp.nonneg
  have hc := resolution_raw_factor (b := M.rowDimension) (d := d) (n := n)
    hε hQ hj (Nat.cast_nonneg (Fintype.card I)) (by exact_mod_cast hr) hσ.le hs' hC
      (mul_nonneg hH (show 0 ≤ P+1 by positivity)) hg
  have hr' : (Module.finrank ℂ (EuclideanSpace ℂ I):ℝ) ≤ Fintype.card I := by simp
  refine (h T hk hL hD hp a hs ha hσ F (η := fun _ => 0) (fun _ => le_rfl) hb
    (Nat.cast_nonneg _) hr' f hf j).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X D I J K : Type} [Fintype X] [Fintype D] [Fintype I] [Fintype J] [Fintype K]

/-- Z is the adjoint of cell synthesis followed by subtraction of the
mean across the real cells, separately at every physical character. -/
structure TailFrame (X D I : Type) [Fintype X] [Fintype D] [Fintype I] where
  N : ℕ
  c : X → D
  χ : I → X → ℂ

namespace TailFrame

variable (A : TailFrame X D I)

def L := cellSynthesis A.N A.c A.χ

def Z := matrixRep (centeredCells D I ∘L A.L.adjoint)

theorem projects (v : EuclideanSpace ℂ X) :
    A.Z.toEuclideanLin v = A.L.adjoint v - meanCoefficient (A.L.adjoint v) := by
  change A.Z.toEuclideanLin.toContinuousLinearMap v = _
  rw [Z,matrixRep_eq,ContinuousLinearMap.comp_apply,centeredCells_apply]

def F := A.L ∘L constantCoefficients D I

def gram (e : ℝ) : Prop := ‖A.L.adjoint ∘L A.L - 1‖ ≤ e

def multiplier (f : X → ℂ) := A.Z * Matrix.diagonal (fun x => star (f x))

def energy (P : Matrix X K ℂ) (f : J → X → ℂ) :=
  ∑ i, matrixHSsq (A.multiplier (f i) * P)

def rawGain (P : Matrix X K ℂ) (f : J → X → ℂ) :=
  ∑ i, fitWindowGain (fun _ => 1) A.c A.F 0 (gramRawColumn P f i)

theorem energy_nonneg (P : Matrix X K ℂ) (f : J → X → ℂ) : 0 ≤ A.energy P f :=
  sum_nonneg fun _ _ => matrixHSsq_nonneg _

theorem rawGain_nonneg (P : Matrix X K ℂ) (f : J → X → ℂ) : 0 ≤ A.rawGain P f :=
  sum_nonneg fun _ _ => fitWindowGain_nonneg _ (fun _ => zero_le_one) _ _ le_rfl _

theorem gram_of_characters {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]
    (x : X → ι → ℤ) (freq : I → ι → ZMod r) (hχ : A.χ = synthesisCharacters x freq)
    {J t Q : ℕ} {C : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hN : 0 < A.N)
    (hd : ∀ d, (synthesisFiber A.c d).card = A.N)
    (hfreq : Function.Injective freq) (hOrd : ∀ i, addOrderOf (freq i) ≤ Q)
    (hRes : CellFrequencies A.c x A.N J t C)
    (hScale : max 1 (4*C)*(Fintype.card I:ℝ)*(Q:ℝ)^2*J ≤ t) :
    A.gram (C*(Fintype.card I:ℝ)*(Q:ℝ)^2*J/t) := by
  unfold gram L
  rw [hχ]
  exact (synthesis_gram A.c x freq hC ht hN hd hfreq hOrd hRes hScale).1

omit [Fintype J] in
theorem raw_projection (P : Matrix X K ℂ) (f : J → X → ℂ) (i : J) (z : K) :
    A.L.adjoint (gramRawColumn P f i z) - meanCoefficient (A.L.adjoint (gramRawColumn P f i z)) =
      (Real.sqrt ((Fintype.card X:ℝ)*(Fintype.card K:ℝ)):ℂ) •
        (WithLp.toLp 2 fun p => (A.multiplier (f i) * P) p z : EuclideanSpace ℂ (D × I)) := by
  rw [← A.projects]
  ext p
  let s : ℂ := Real.sqrt ((Fintype.card X:ℝ)*(Fintype.card K:ℝ))
  change (∑ x, A.Z p x * (s * star (f i x) * P x z)) =
    s * ((A.Z * Matrix.diagonal (fun x => star (f i x))) * P) p z
  rw [Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun x _ => by rw [Matrix.mul_diagonal]; ring

theorem raw_energy_eq [Nonempty X] [Nonempty K] (P : Matrix X K ℂ)
    (f : J → X → ℂ) (i : J) :
    centeredAdjointEnergy A.L (gramRawColumn P f i) =
      matrixHSsq (A.multiplier (f i)*P) := by
  have hc : 0 < (Fintype.card X:ℝ)*(Fintype.card K:ℝ) := by positivity
  simp only [centeredAdjointEnergy,A.raw_projection,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc.le,← mul_sum,inv_mul_cancel_left₀ hc.ne']
  rw [matrixHSsq,sum_comm]
  exact sum_congr rfl fun z _ => EuclideanSpace.norm_sq_eq _

theorem raw_energy_le [Nonempty X] [Nonempty D] [Nonempty K] (P : Matrix X K ℂ)
    (f : J → X → ℂ) {e : ℝ} (hg : A.gram e) :
    A.energy P f ≤ A.rawGain P f + 2*e*gramRawMass P f := by
  rw [energy,rawGain,gramRawMass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← A.raw_energy_eq P f i]
  exact centered_adjoint_gram A.c A.χ hg (gramRawColumn P f i)

end TailFrame
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

/-- One vertex of a translated window. Its row and column sets may
depend on the level, the horizontal labels and the real origin. -/
structure TailSample (I J : Type) [Fintype I] where
  X : Type
  D : Type
  Z : Type
  [finiteX : Fintype X]
  [finiteD : Fintype D]
  [finiteZ : Fintype Z]
  [x : Nonempty X]
  [d : Nonempty D]
  [z : Nonempty Z]
  frame : TailFrame X D I
  P : Matrix X Z ℂ
  f : J → X → ℂ

attribute [instance] TailSample.finiteX TailSample.finiteD TailSample.finiteZ
  TailSample.x TailSample.d TailSample.z

variable {I J : Type} [Fintype I] [Fintype J]

namespace TailSample

variable (A : TailSample I J)

def original := A.frame.energy A.P A.f

def raw := A.frame.rawGain A.P A.f

def mass := gramRawMass A.P A.f

theorem original_nonneg : 0 ≤ A.original := A.frame.energy_nonneg _ _

theorem raw_nonneg : 0 ≤ A.raw := A.frame.rawGain_nonneg _ _

theorem mass_nonneg : 0 ≤ A.mass :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem original_le {e : ℝ} (hg : A.frame.gram e) :
    A.original ≤ A.raw + 2*e*A.mass :=
  A.frame.raw_energy_le _ _ hg

end TailSample

namespace TailSum

variable {Ω : Type*} [MeasurableSpace Ω] (T : TailSum Ω)
  (A : ℕ → Ω → TailSample I J)

structure Gram (C : ℝ) (Q m : ℕ) : Prop where
  positive : 0 ≤ C
  separated : ∀ k ∈ T.S, max 1 (4*C)*(Fintype.card I:ℝ)*(Q:ℝ)^2*m ≤ T.t k
  bound : ∀ k ∈ T.S, ∀ ξ, (A k ξ).frame.gram (C*(Fintype.card I:ℝ)*(Q:ℝ)^2*m/T.t k)

theorem original_total {C : ℝ} {Q m : ℕ} (hg : T.Gram A C Q m)
    (hm : T.Regular (fun k ξ => (A k ξ).mass))
    {B : ℝ≥0∞} (hB : ∀ k ∈ T.S, (∫⁻ ξ, ENNReal.ofReal (A k ξ).mass ∂T.μ k) ≤ B) :
    T.total (fun k ξ => (A k ξ).original) ≤ T.total (fun k ξ => (A k ξ).raw) + B :=
  T.gram_total hg.positive hg.separated (fun _ _ => TailSample.raw_nonneg _)
    (fun _ _ => TailSample.mass_nonneg _) hm
    (fun k hk ξ => (A k ξ).original_le (hg.bound k hk ξ)) hB

theorem original_estimate {C : ℝ} {Q m : ℕ} (hg : T.Gram A C Q m)
    (hm : T.Regular (fun k ξ => (A k ξ).mass))
    {δ E B V : ℝ} (hδ : 0 < δ) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (hB : ∀ k ∈ T.S, (∫⁻ ξ, ENNReal.ofReal (A k ξ).mass ∂T.μ k) ≤ ENNReal.ofReal (B*V))
    (hr : T.total (fun k ξ => (A k ξ).raw) ≤ ENNReal.ofReal (E*(Q:ℝ)^(δ/2)*V)) :
    T.total (fun k ξ => (A k ξ).original) ≤ ENNReal.ofReal ((E+B)*(Q:ℝ)^(δ/2)*V) := by
  refine (T.original_total A hg hm hB).trans ((add_le_add hr le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul,add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb
    (Real.one_le_rpow (by exact_mod_cast hQ) (by positivity))) hv

end TailSum
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

universe v x

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 1400000 in
/-- The gain is counted in the retained history windows and the
mass in the full level windows. Their comparisons are stated separately
because the two indexings differ even for the same test. -/
theorem original_tail {A B ε C H : ℝ} {L m₀ : ℕ}
    (h : M.RawFitBound.{0,v,0,x} A B ε C H L m₀)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    {α : Type v} {I J : Type} [Fintype I] [Fintype J]
    {D N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {X : ℕ → U → Type x} [∀ k z, Fintype (X k z)]
    (T : G.Targets A B X) {P : ℝ} (hk : K ≤ N) (hL : 2 ≤ L) (hD : scale L N 0 ≤ D)
    (hp : M.ChangeBudget Z.marks P D)
    (a : M.EntryKernel) (hs : M.entrySupported (M.matrixBox D) a) (ha : ∀ p, ‖a p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hs' : σ ≤ 1)
    (F : List α → EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ W)
    {b : ℝ} (hb : 0 < b) (f : J → List α → W → ℂ) (hf : ∀ i l x, ‖f i l x‖ ≤ b)
    {n p Q u j : ℕ} (hQ : Q = 2^u) (hj : j = p*u) (hr : Fintype.card I ≤ Q^n)
    {C₁ δ : ℝ} (hc : 0 < C₁) (hδ : 0 < δ)
    (hg : 1+(j:ℝ)+(Q:ℝ)^(((n+p*M.rowDimension*d:ℕ):ℝ)*ε) ≤ C₁*(Q:ℝ)^(δ/2))
    {Ω : Type*} [MeasurableSpace Ω] (R : TailSum Ω) (Y : ℕ → Ω → TailSample I J)
    {C₂ : ℝ} (hgram : R.Gram Y C₂ Q (Q^p))
    (hm : R.Regular (fun k ξ => (Y k ξ).mass))
    {r : ℕ} (hr₀ : 0 < r) (V : ∀ k, M.GramRawLevel J r (R.t k))
    {b₀ H₀ : ℝ} (hb₀ : 0 ≤ b₀) (hH₀ : 0 ≤ H₀)
    (hv : ∀ k ∈ R.S, (V k).Bounded b₀ (H₀*(D:ℝ)^M.homogeneousDimension))
    (hMass : ∀ k ∈ R.S, (∫⁻ ξ, ENNReal.ofReal (Y k ξ).mass ∂R.μ k) ≤ (V k).mass)
    (hGain : R.total (fun k ξ => (Y k ξ).raw) ≤
      T.total (fun i (z : U) => rawData (M.truncateLevels side hL N a σ)
        F (η := fun _ => 0) (fun _ => le_rfl) (f i) z.val) j) :
    R.total (fun k ξ => (Y k ξ).original) ≤
      ENNReal.ofReal (((Fintype.card J:ℝ)*b^2*(C+H*(P+1))*C₁ + b₀*H₀)*
        (Q:ℝ)^(δ/2)*(D:ℝ)^M.homogeneousDimension) := by
  have hP := hp.nonneg
  have hq : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_two_pow
  have ht := h.tail hC hH hε T hk hL hD hp a hs ha hσ hs' F hb f hf hQ hj hr hg
  refine R.original_estimate Y hgram hm hδ hq (by positivity) (by positivity) (by positivity)
    (fun k hk => ?_) (hGain.trans ht)
  rw [mul_assoc]
  exact (hMass k hk).trans ((V k).mass_le hr₀ (R.pos k hk) hb₀ (hv k hk))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X D I J H : Type} [Fintype X] [Fintype D] [Fintype I] [Fintype J] [Fintype H]

/-- The coarse design uses probability weights on X and counting
measure on the original list and its retained character labels. -/
def coarseDesign (f : J → X → ℂ) (χ : H → X → ℂ) : Matrix X (J × H) ℂ :=
  Matrix.of fun x j => (Real.sqrt (Fintype.card X:ℝ)⁻¹:ℂ) * (f j.1 x * χ j.2 x)

theorem coarseDesign_eq (f : J → X → ℂ) (χ : H → X → ℂ) :
    (coarseDesign f χ).toEuclideanLin.toContinuousLinearMap =
      wholeDesign (fun j : J × H => fun x => f j.1 x * χ j.2 x) := by
  ext v x
  rw [wholeDesign_apply,mul_sum]
  change ∑ j, (coarseDesign f χ) x j * v j = _
  exact sum_congr rfl fun j _ => by simp [coarseDesign,mul_assoc]

namespace TailFrame

variable (A : TailFrame X D I)

def productEnergy (f : J → X → ℂ) (χ : X → ℂ) :=
  ∑ p, centeredAdjointEnergy A.L (gramProductColumn Unit f χ p)

def productGain (f : J → X → ℂ) (χ : X → ℂ) :=
  ∑ p : J × J, fitWindowGain (fun _ => 1) A.c
    (rowModulation (fun x => star (χ x)) ∘L A.F) 0
      (fun _ : Unit => WithLp.toLp 2 fun x => star (f p.1 x)*f p.2 x)

theorem productGain_nonneg (f : J → X → ℂ) (χ : X → ℂ) : 0 ≤ A.productGain f χ :=
  sum_nonneg fun _ _ => fitWindowGain_nonneg _ (fun _ => zero_le_one) _ _ le_rfl _

theorem productEnergy_nonneg (f : J → X → ℂ) (χ : X → ℂ) : 0 ≤ A.productEnergy f χ :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Only the gain uses a translated list. The Gram estimate was for
the original synthesis A.L. -/
theorem product_energy_le [Nonempty D] (f : J → X → ℂ) (χ : X → ℂ)
    (hχ : ∀ x, ‖χ x‖ = 1) {e : ℝ} (hg : A.gram e) :
    A.productEnergy f χ ≤ A.productGain f χ + 2*e*gramProductMass Unit f χ := by
  rw [productEnergy,productGain,gramProductMass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have he : gramProductColumn Unit f χ p =
      fun _ : Unit => rowModulation χ
        (WithLp.toLp 2 fun x => star (f p.1 x)*f p.2 x) := by
    ext u x
    exact mul_comm _ _
  have h := centered_adjoint_gram A.c A.χ hg (gramProductColumn Unit f χ p)
  refine h.trans_eq ?_
  rw [he,modulated_gain _ (fun _ => zero_le_one) _ χ hχ]
  rfl

omit [Fintype J] [Fintype H] in
theorem coarse_entry (f : J → X → ℂ) (χ : H → X → ℂ)
    (i j : J) (a : H) (r : D × I) :
    (A.multiplier (f i) * coarseDesign f χ) r (j,a) =
      (Real.sqrt (Fintype.card X:ℝ)⁻¹:ℂ) *
        A.Z.toEuclideanLin (gramProductColumn Unit f (χ a) (i,j) ()) r := by
  let s : ℂ := Real.sqrt (Fintype.card X:ℝ)⁻¹
  change _ = s * (∑ x, A.Z r x * (star (f i x)*f j x*χ a x))
  rw [Matrix.mul_apply,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [multiplier,Matrix.mul_diagonal]
  change _ * (s * (f j x * χ a x)) = _
  ring

omit [Fintype J] [Fintype H] in
theorem coarse_column (f : J → X → ℂ) (χ : H → X → ℂ) (i j : J) (a : H) :
    (∑ r, ‖(A.multiplier (f i) * coarseDesign f χ) r (j,a)‖^2) =
      centeredAdjointEnergy A.L (gramProductColumn Unit f (χ a) (i,j)) := by
  simp only [centeredAdjointEnergy,← A.projects,EuclideanSpace.norm_sq_eq,
    Fintype.card_unit,Nat.cast_one,mul_one,Fintype.sum_unique,A.coarse_entry,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card X:ℝ)⁻¹),← mul_sum]

theorem coarse_energy (f : J → X → ℂ) (χ : H → X → ℂ) :
    A.energy (coarseDesign f χ) f = ∑ a, A.productEnergy f (χ a) := by
  have he (i : J) : matrixHSsq (A.multiplier (f i) * coarseDesign f χ) =
      ∑ j, ∑ a, centeredAdjointEnergy A.L (gramProductColumn Unit f (χ a) (i,j)) := by
    rw [matrixHSsq,sum_comm,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => A.coarse_column f χ i j a
  simp only [energy,he,productEnergy,Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset H))]
  exact sum_congr rfl fun i _ => sum_comm

end TailFrame
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X D I J H K : Type} [Fintype X] [Fintype D] [Fintype I] [Fintype J] [Fintype H]
  [Fintype K]

theorem rectangular_sub_energy (P Q : Matrix X K ℂ) :
    matrixHSsq (P-Q) ≤ 2*matrixHSsq P + 2*matrixHSsq Q := by
  unfold matrixHSsq
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  rw [Matrix.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans ?_
  linarith [sq_nonneg (‖P x z‖-‖Q x z‖)]

theorem tail_fit_coefficient (P : Matrix X K ℂ) (F : Matrix X H ℂ) {η σ B : ℝ}
    (hη : 0 < η) (hP : ‖P‖ ≤ B*σ) :
    ‖fittedSolver F hη * P‖ ≤ ((2*Real.sqrt η)⁻¹*B)*σ := by
  have hh : ‖fittedSolver F hη‖ ≤ (2*Real.sqrt η)⁻¹ := by
    change ‖(fittedSolver F hη).toEuclideanLin.toContinuousLinearMap‖ ≤ _
    rw [fittedSolver_eq]
    exact wholeSolver_norm _ hη
  rw [mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hh hP (norm_nonneg _) (by positivity))

namespace TailFrame

theorem residual_energy_le (A : TailFrame X D I) (P : Matrix X K ℂ) (f : J → X → ℂ)
    (χ : H → X → ℂ) {η σ B : ℝ} (hη : 0 < η) (hP : ‖P‖ ≤ B*σ) :
    A.energy (fittedResidual (coarseDesign f χ) hη P) f ≤
      2*A.energy P f + (2*((2*Real.sqrt η)⁻¹*B)^2*σ^2) * (∑ a, A.productEnergy f (χ a)) := by
  let F := coarseDesign f χ
  let Z := fittedSolver F hη * P
  have hc : ‖Z‖ ≤ ((2*Real.sqrt η)⁻¹*B)*σ := tail_fit_coefficient P F hη hP
  have he : fittedResidual F hη P = P-F*Z := by
    rw [fittedResidual,fittedLeft,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  rw [← A.coarse_energy]
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let U := A.multiplier (f i) * F
  have hu : matrixHSsq (U*Z) ≤ ‖Z‖^2 * matrixHSsq U := matrixHSsq_mul_le_right _ _
  rw [he,Matrix.mul_sub,← Matrix.mul_assoc]
  refine (rectangular_sub_energy _ _).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hc 2) (matrixHSsq_nonneg U))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [mul_pow,← mul_assoc,← mul_assoc]

end TailFrame

namespace TailSample

variable (A : TailSample I J)

def residual {η : ℝ} (hη : 0 < η) (χ : H → A.X → ℂ) :=
  A.frame.energy (fittedResidual (coarseDesign A.f χ) hη A.P) A.f

theorem residual_nonneg {η : ℝ} (hη : 0 < η) (χ : H → A.X → ℂ) : 0 ≤ A.residual hη χ :=
  A.frame.energy_nonneg _ _

end TailSample
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.TailSum

variable {Ω : Type*} [MeasurableSpace Ω] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (T : TailSum Ω) (A : ℕ → Ω → TailSample I J)

def products (χ : ∀ k ξ, H → (A k ξ).X → ℂ) (a : H) (k : ℕ) (ξ : Ω) :=
  (A k ξ).frame.productEnergy (A k ξ).f (χ k ξ a)

def gains (χ : ∀ k ξ, H → (A k ξ).X → ℂ) (a : H) (k : ℕ) (ξ : Ω) :=
  (A k ξ).frame.productGain (A k ξ).f (χ k ξ a)

def masses (χ : ∀ k ξ, H → (A k ξ).X → ℂ) (a : H) (k : ℕ) (ξ : Ω) :=
  gramProductMass Unit (A k ξ).f (χ k ξ a)

omit [Fintype H] in
theorem product_total (χ : ∀ k ξ, H → (A k ξ).X → ℂ)
    (hχ : ∀ k ∈ T.S, ∀ ξ a x, ‖χ k ξ a x‖ = 1)
    {C : ℝ} {Q m : ℕ} (hg : T.Gram A C Q m) (a : H)
    (hm : T.Regular (masses A χ a)) {B : ℝ≥0∞}
    (hB : ∀ k ∈ T.S, (∫⁻ ξ, ENNReal.ofReal (masses A χ a k ξ) ∂T.μ k) ≤ B) :
    T.total (products A χ a) ≤ T.total (gains A χ a) + B := by
  refine T.gram_total hg.positive hg.separated
    (fun _ _ => TailFrame.productGain_nonneg _ _ _) ?_ hm ?_ hB
  · exact fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · exact fun k hk ξ => (A k ξ).frame.product_energy_le _ _ (hχ k hk ξ a) (hg.bound k hk ξ)

theorem total_finite_sum (F : H → ℕ → Ω → ℝ)
    (hF : ∀ a k ξ, 0 ≤ F a k ξ) (hm : ∀ a, T.Regular (F a)) :
    T.total (fun k ξ => ∑ a, F a k ξ) = ∑ a, T.total (F a) := by
  unfold total
  rw [sum_comm (s := (univ : Finset H))]
  refine sum_congr rfl fun k hk => ?_
  simp only [ENNReal.ofReal_sum_of_nonneg (fun a _ => hF a k _)]
  exact lintegral_finsetSum' univ (fun a _ => (hm a k hk).ennreal_ofReal)

theorem total_products (χ : ∀ k ξ, H → (A k ξ).X → ℂ)
    (hm : ∀ a, T.Regular (products A χ a)) {Q₀ n : ℕ} (hH : Fintype.card H ≤ Q₀^n)
    {F : ℝ} (hF : 0 ≤ F) (hg : ∀ a, T.total (products A χ a) ≤ ENNReal.ofReal F) :
    T.total (fun k ξ => ∑ a, products A χ a k ξ) ≤ ENNReal.ofReal ((Q₀:ℝ)^n * F) := by
  rw [T.total_finite_sum (products A χ) (fun _ _ _ => TailFrame.productEnergy_nonneg _ _ _) hm]
  refine (sum_le_sum (s := univ) fun a _ => hg a).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hH) hF)

end NilpotentActions.TailSum
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

universe v x

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

set_option maxHeartbeats 1500000 in
/-- Estimate the contribution for one coarse character. The product-fit
bound receives the modulated design and the original products, with no
order condition on the modulated design. -/
theorem product_tail {A B C : ℝ} {L m₀ : ℕ}
    (h : M.ProductFitBound.{0,v,0,x} A B C L m₀) (hC : 0 ≤ C)
    {α : Type v} {I J H : Type} [Fintype I] [Fintype J]
    {D N K : ℕ} {Z : M.ChangeLists α}
    {side : ProductTileSide} {W : Finset M.IncidenceRow} {U : Finset ℤ}
    {G : FitGrid Z side W U L N K m₀} {X : ℕ → U → Type x} [∀ k z, Fintype (X k z)]
    (T : G.Targets A B X) {P b : ℝ} (hk : K ≤ N) (hp : M.ChangeBudget Z.marks P D)
    (ht : ∀ z ∈ U, TerminalPosition (G.S z) Z side z K m₀)
    (F : J × J → List α → EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ W)
    (f : J → List α → W → ℂ) (hf : ∀ i x, f i [] x = 0)
    (hf' : ∀ l x, ∑ i, ‖f i l x‖^2 ≤ b)
    {Q j p : ℕ} {C₁ δ : ℝ} (hQ : 1 ≤ Q) (hδ : 0 < δ)
    (hj : 1+(j:ℝ) ≤ C₁*(Q:ℝ)^(δ/2))
    {Ω : Type*} [MeasurableSpace Ω] (R : TailSum Ω) (Y : ℕ → Ω → TailSample I J)
    {C₂ : ℝ} (hg : R.Gram Y C₂ Q (Q^p))
    (χ : ∀ k ξ, H → (Y k ξ).X → ℂ) (a : H)
    (hχ : ∀ k ∈ R.S, ∀ ξ u x, ‖χ k ξ u x‖ = 1)
    (hm : R.Regular (TailSum.masses Y χ a))
    (V : ∀ k, M.GramProductLevel J (R.t k))
    {b₀ R₀ : ℝ} (hr : 0 ≤ R₀) (hD : 1 ≤ (D:ℝ))
    (hv : ∀ k ∈ R.S, (V k).Bounded b₀ R₀ D)
    (hMass : ∀ k ∈ R.S,
      (∫⁻ ξ, ENNReal.ofReal (TailSum.masses Y χ a k ξ) ∂R.μ k) ≤ (V k).mass)
    (hGain : R.total (TailSum.gains Y χ a) ≤
      T.total (fun i _ _ => productFitData F (η := fun _ _ => 0)
        (fun _ _ => le_rfl) f i) j) :
    R.total (TailSum.products Y χ a) ≤
      ENNReal.ofReal ((C*(P+1)*b^2*C₁ + b₀^2*M.matrixBallConstant (M.gaugeConstant*(R₀+R₀)))*
        (Q:ℝ)^(δ/2)*(D:ℝ)^M.homogeneousDimension) := by
  have hP := hp.nonneg
  have hb := M.matrixBallConstant_nonneg (mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant)
    (add_nonneg hr hr))
  have hu := h T hk hp ht F (η := fun _ _ => 0) (fun _ _ => le_rfl) f hf hf' j
  refine (R.product_total Y χ hχ hg a hm
    (fun k hk => (hMass k hk).trans ((V k).mass_le (R.pos k hk) hr hD (hv k hk)))).trans ?_
  refine (add_le_add (hGain.trans hu) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hq := Real.one_le_rpow (by exact_mod_cast hQ : (1:ℝ) ≤ Q) (show 0 ≤ δ/2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ C*(P+1)*b^2*(D:ℝ)^M.homogeneousDimension by positivity)
  have h₂ := le_mul_of_one_le_right
    (show 0 ≤ b₀^2*(M.matrixBallConstant (M.gaugeConstant*(R₀+R₀))*
      (D:ℝ)^M.homogeneousDimension) by positivity) hq
  linarith only [h₁,h₂]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

set_option maxHeartbeats 1000000 in
/-- Only the fitted part incurs the cost of summing over the
coarse characters. Its coefficient carries σ² from the solver bound. -/
theorem residual_tail (T : TailSum Ω) (Y : ℕ → Ω → TailSample I J)
    (χ : ∀ k ξ, H → (Y k ξ).X → ℂ)
    {Q₀ n : ℕ} (hH : Fintype.card H ≤ Q₀^n) {Q : ℕ} {δ η σ A B E V : ℝ}
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hP : ∀ k ∈ T.S, ∀ ξ, ‖(Y k ξ).P‖ ≤ E*σ)
    (hm : ∀ a, T.Regular (TailSum.products Y χ a))
    (hRaw : T.total (fun k ξ => (Y k ξ).original) ≤ ENNReal.ofReal (A*(Q:ℝ)^(δ/2)*V))
    (hProduct : ∀ a, T.total (TailSum.products Y χ a) ≤ ENNReal.ofReal (B*(Q:ℝ)^(δ/2)*V)) :
    T.total (fun k ξ => (Y k ξ).residual hη (χ k ξ)) ≤
      ENNReal.ofReal ((2*A+(2*((2*Real.sqrt η)⁻¹*E)^2*(Q₀:ℝ)^n*B)*σ^2)*
        (Q:ℝ)^(δ/2)*V) := by
  let c := 2*((2*Real.sqrt η)⁻¹*E)^2*σ^2
  have hc : 0 ≤ c := by unfold c; positivity
  have hProd := T.total_products Y χ hm hH (by positivity) hProduct
  have hmeas : T.Regular (fun k ξ => ∑ a, TailSum.products Y χ a k ξ) :=
    fun k hk => Finset.aemeasurable_fun_sum _ (fun a _ => hm a k hk)
  refine (T.two_terms (by norm_num : (0:ℝ) ≤ 2) hc
    (fun k ξ => (Y k ξ).original_nonneg)
    (fun k ξ => sum_nonneg (fun _ _ => TailFrame.productEnergy_nonneg _ _ _)) hmeas
    (fun k hk ξ => (Y k ξ).frame.residual_energy_le _ _ _ hη (hP k hk ξ))).trans ?_
  refine (add_le_add (mul_le_mul_right hRaw _) (mul_le_mul_right hProd _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold c
  ring

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

theorem resolution_half_decay (δ : ℝ) (j : ℕ) :
    resolutionDecay δ j * ((2:ℝ)^j)^(δ/2) = resolutionDecay (δ/2) j := by
  rw [resolutionDecay,resolutionDecay,← Real.rpow_add (by positivity)]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem TailSum.finer_level (T : TailSum Ω) (g x y : ℕ → Ω → ℝ)
    (hx : ∀ k ξ, 0 ≤ x k ξ) (hy : ∀ k ξ, 0 ≤ y k ξ) (hm : T.Regular y)
    {E A V δ : ℝ} (he : 0 ≤ E) (hA : 0 ≤ A) (hv : 0 ≤ V) (j : ℕ)
    (ht : ∀ k ∈ T.S, ∀ ξ, g k ξ ≤ E*resolutionDecay δ j*(x k ξ + y k ξ))
    (hX : T.total x ≤ ENNReal.ofReal (A*((2:ℝ)^j)^(δ/2)*V))
    (hY : T.total y ≤ ENNReal.ofReal (A*((2:ℝ)^j)^(δ/2)*V)) :
    T.total g ≤ ENNReal.ofReal (2*E*A*V*resolutionDecay (δ/2) j) := by
  have hc := mul_nonneg he (resolutionDecay_pos δ j).le
  refine (T.two_terms hc hc hx hy hm (fun k hk ξ => by rw [← mul_add]; exact ht k hk ξ)).trans ?_
  refine (add_le_add (mul_le_mul_right hX _) (mul_le_mul_right hY _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add
    (mul_nonneg hc (by positivity)) (mul_nonneg hc (by positivity)),← resolution_half_decay δ]
  congr 1
  ring

theorem finer_decay_sum (S : Finset ℕ) {j₀ : ℕ} (hs : ∀ j ∈ S, j₀ < j)
    {E A B σ V δ : ℝ} (he : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : 0 ≤ V)
    (hδ : 0 < δ) (g : ℕ → ℝ≥0∞)
    (h : ∀ j ∈ S, g j ≤ ENNReal.ofReal
      (2*E*(A+B*σ^2)*V*resolutionDecay (δ/2) j)) :
    ∑ j ∈ S, g j ≤ ENNReal.ofReal (2*E*resolutionConstant (δ/2)*
      (A*resolutionDecay (δ/2) j₀+B*σ^2)*V) := by
  have hd : 0 < δ/2 := by positivity
  have hc := resolutionConstant_pos hd
  refine (sum_le_sum h).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (by positivity) (resolutionDecay_pos (δ/2) j).le),← mul_sum]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left
    (resolutionDecay_sum hd S (fun j hj => (hs j hj).le)) (by positivity)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (resolutionDecay_le_one hd j₀)
    (by positivity : 0 ≤ 2*E*resolutionConstant (δ/2)*B*σ^2*V)
  linarith only [hh]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y U V D I J K : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [Fintype D] [Fintype I] [Fintype J] [Fintype K]

theorem difference_trace_bound (P : Matrix X K ℂ) (S : Matrix Y K ℂ)
    (Z : Matrix K K ℂ) (hZ : ‖Z‖ ≤ 1) (F : Matrix X Y ℂ)
    (L : J → Matrix U X ℂ) (R : J → Matrix V Y ℂ) (T : Matrix U V ℂ)
    (he : F = ∑ i, (L i)ᴴ*T*R i) {E : ℝ} (hT : ‖T‖ ≤ E) :
    ‖(Pᴴ*F*S*Z).trace‖ ≤
      E*((∑ i, matrixHSsq (L i*P))+(∑ i, matrixHSsq (R i*S))) := by
  rw [he,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul,Matrix.trace_sum,
    ← sum_add_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have h := terminal_trace_bound (L i*P) T (R i*S) Z hZ hT
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using h

theorem matrixRep_multiplier (f : X → ℂ) :
    matrixRep (complexMultiplier f) = Matrix.diagonal f := by
  apply Matrix.toEuclideanLin.injective
  rw [matrixRep,LinearEquiv.apply_symm_apply]
  ext v x
  change f x * v x = (Matrix.diagonal f *ᵥ (fun y => v y)) x
  rw [Matrix.mulVec_diagonal]

theorem TailFrame.centered_multiplier (A : TailFrame X D I) (f : X → ℂ) :
    matrixRep (centeredCells D I ∘L (complexMultiplier f ∘L A.L).adjoint) = A.multiplier f := by
  rw [ContinuousLinearMap.adjoint_comp,complexMultiplier_adjoint,← ContinuousLinearMap.comp_assoc,
    matrixRep_comp,matrixRep_multiplier]
  rfl

theorem centered_band_trace (P : Matrix X K ℂ) (S : Matrix Y K ℂ)
    (Z : Matrix K K ℂ) (hZ : ‖Z‖ ≤ 1)
    (A : TailFrame X D I) (B : TailFrame Y D I) (f : J → X → ℂ) (g : J → Y → ℂ)
    (T : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I))
    (h : ∀ u, T (constantCells D u) = 0 ∧ T.adjoint (constantCells D u) = 0)
    {E : ℝ} (hT : ‖T‖ ≤ E) :
    ‖(Pᴴ * matrixRep (bandAction f g (A.L ∘L T ∘L B.L.adjoint)) * S * Z).trace‖ ≤
      E*(A.energy P f+B.energy S g) := by
  have he := bandAction_centered f g A.L B.L T h
  simp only [TailFrame.centered_multiplier] at he
  have hm : ‖matrixRep T‖ ≤ E := by
    change ‖(matrixRep T).toEuclideanLin.toContinuousLinearMap‖ ≤ E
    rw [matrixRep_eq]
    exact hT
  exact difference_trace_bound P S Z hZ _ _ _ _ he hm

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B q Q j J n N : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
  {W V : Finset M.IncidenceRow} {I Z : Type} [Fintype I] [Fintype Z]

local instance resolutionIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 550000

theorem matrixRep_classical {X Y : Type} [Fintype X] [Fintype Y] [e : DecidableEq Y]
    (T : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X) :
    matrixRep T = (letI : DecidableEq Y := Classical.typeDecidableEq Y; matrixRep T) := by
  cases Subsingleton.elim (Classical.typeDecidableEq Y) e
  rfl

def physicalTailFrame (first : Bool) (z : M.Point ℤ) (Q N : ℕ) (a : W → M.CellIndex J) :
    TailFrame W (M.CellIndex J) (M.IncidenceLabel Q) where
  N := N
  c := a
  χ := retainedCharacter ((M.physicalChart first z).integer ∘ M.localRow W)

theorem physicalTailFrame_L (first : Bool) (z : M.Point ℤ) (Q N : ℕ) (a : W → M.CellIndex J) :
    (M.physicalTailFrame first z Q N a).L = M.physicalSynthesis first z Q N a := rfl

theorem resolution_difference (f : I → W → ℂ) (g : I → V → ℂ)
    {a : W → M.CellIndex J} {b : V → M.CellIndex J}
    {a' : W → M.CellIndex j} {b' : V → M.CellIndex j}
    {U : M.IncidenceCoefficients q j →L[ℂ] M.IncidenceCoefficients Q J}
    {E : ℝ} {z : M.Point ℤ}
    (h : M.TensorStep B q Q j J n N z a b a' b' U E)
    (P : Matrix W Z ℂ) (S : Matrix V Z ℂ) (D : Matrix Z Z ℂ) (hD : ‖D‖ ≤ 1) :
    ‖(Pᴴ * (matrixRep (M.modelBand f g B Q N a b) -
      matrixRep (M.modelBand f g B q n a' b')) * S * D).trace‖ ≤
      E*((M.physicalTailFrame true z Q N a).energy P f +
        (M.physicalTailFrame false z Q N b).energy S g) := by
  rw [← matrixRep_sub,M.incidence_models_diff f g h,← M.physicalTailFrame_L,← M.physicalTailFrame_L,
    matrixRep_classical]
  exact centered_band_trace P S D hD (M.physicalTailFrame true z Q N a)
    (M.physicalTailFrame false z Q N b) f g
    (resolutionChange U (M.physicalModel z B Q J) (M.physicalModel z B q j)) h.cancels h.bound

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

/-- The residual matrices P and S have already been formed at the
coarse resolution. The difference operator acts on the finer cells. -/
structure FinerTest where
  X : Type
  Y : Type
  Z : Type
  I : Type
  J : Type
  D : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [fz : Fintype Z]
  [fi : Fintype I]
  [fj : Fintype J]
  [fd : Fintype D]
  left : TailFrame X D I
  right : TailFrame Y D I
  P : Matrix X Z ℂ
  S : Matrix Y Z ℂ
  sign : Matrix Z Z ℂ
  sign_bound : ‖sign‖ ≤ 1
  f : J → X → ℂ
  g : J → Y → ℂ
  Δ : EuclideanSpace ℂ (D × I) →L[ℂ] EuclideanSpace ℂ (D × I)
  cancels : ∀ u, Δ (constantCells D u) = 0 ∧ Δ.adjoint (constantCells D u) = 0

attribute [instance] FinerTest.fx FinerTest.fy FinerTest.fz FinerTest.fi FinerTest.fj FinerTest.fd

namespace FinerTest

variable (W : FinerTest)

def leftEnergy := W.left.energy W.P W.f

def rightEnergy := W.right.energy W.S W.g

def difference := matrixRep (bandAction W.f W.g (W.left.L ∘L W.Δ ∘L W.right.L.adjoint))

def cost := ‖(W.Pᴴ * W.difference * W.S * W.sign).trace‖

theorem cost_le {E : ℝ} (he : ‖W.Δ‖ ≤ E) :
    W.cost ≤ E*(W.leftEnergy+W.rightEnergy) :=
  centered_band_trace W.P W.S W.sign W.sign_bound W.left W.right W.f W.g W.Δ W.cancels he

end FinerTest

/-- A geometric series with exponent δ/2 bounds all dyadic
differences. The loss involving the coarse resolution retains σ². -/
theorem finer_trace {Ω : Type*} [MeasurableSpace Ω]
    (R : Finset ℕ) {j₀ : ℕ} (hR : ∀ j ∈ R, j₀ < j)
    (T : ℕ → TailSum Ω) (W : ℕ → ℕ → Ω → FinerTest)
    {E A B σ V δ : ℝ} (he : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : 0 ≤ V)
    (hδ : 0 < δ)
    (ht : ∀ j ∈ R, ∀ k ∈ (T j).S, ∀ ξ, ‖(W j k ξ).Δ‖ ≤ E*resolutionDecay δ j)
    (hm : ∀ j ∈ R, (T j).Regular (fun k ξ => (W j k ξ).rightEnergy))
    (hx : ∀ j ∈ R, (T j).total (fun k ξ => (W j k ξ).leftEnergy) ≤
      ENNReal.ofReal ((A+B*σ^2)*((2:ℝ)^j)^(δ/2)*V))
    (hy : ∀ j ∈ R, (T j).total (fun k ξ => (W j k ξ).rightEnergy) ≤
      ENNReal.ofReal ((A+B*σ^2)*((2:ℝ)^j)^(δ/2)*V)) :
    (∑ j ∈ R, (T j).total (fun k ξ => (W j k ξ).cost)) ≤
      ENNReal.ofReal (2*E*resolutionConstant (δ/2)*
        (A*resolutionDecay (δ/2) j₀+B*σ^2)*V) := by
  refine finer_decay_sum R hR he hA hB hv hδ _ fun j hj => ?_
  exact (T j).finer_level _ (fun k ξ => (W j k ξ).leftEnergy)
    (fun k ξ => (W j k ξ).rightEnergy)
    (fun _ _ => TailFrame.energy_nonneg _ _ _) (fun _ _ => TailFrame.energy_nonneg _ _ _)
    (hm j hj) he (by positivity) hv j
    (fun k hk ξ => (W j k ξ).cost_le (ht j hj k hk ξ)) (hx j hj) (hy j hj)

end NilpotentActions
end

noncomputable section
open scoped Classical
namespace NilpotentActions

theorem round_resolution {Y : ℝ} (hY : 2 ≤ Y) :
    ∃ h : ℕ, 0 < h ∧ Y ≤ (2:ℝ)^h ∧ (2:ℝ)^h < 2*Y ∧
      ∀ i < h, (2:ℝ)^i < Y := by
  have hx : ∃ n : ℕ, Y ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.le⟩
  let n := Nat.find hx
  have hn : Y ≤ (2:ℝ)^n := Nat.find_spec hx
  have hp : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hn
    linarith
  have hmin : ∀ i < n, (2:ℝ)^i < Y := fun i hi => lt_of_not_ge (Nat.find_min hx hi)
  refine ⟨n,hp,hn,?_,hmin⟩
  calc
    _ = 2*(2:ℝ)^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
    _ < _ := mul_lt_mul_of_pos_left (hmin _ (by omega)) (by norm_num)

theorem resolution_log_loss {δ Q : ℝ} (hδ : 0 < δ) (hQ : 1 ≤ Q) :
    (Q^(-δ)+Q^(-δ/2))*(1+Real.log Q) ≤ 2*(1+4/δ)*Q^(-δ/4) := by
  have hq := zero_lt_one.trans_le hQ
  have h := Real.log_le_sub_one_of_pos (show 0 < Q^(δ/4) by positivity)
  rw [Real.log_rpow hq] at h
  have hz : Real.log Q ≤ 4/δ * Q^(δ/4) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith
  have hu := Real.one_le_rpow hQ (by positivity : 0 ≤ δ/4)
  have hs : Q^(-δ)+Q^(-δ/2) ≤ 2*Q^(-δ/2) := by
    rw [two_mul]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) le_rfl
  have hl : 1+Real.log Q ≤ (1+4/δ)*Q^(δ/4) := by linarith
  refine (mul_le_mul hs hl (add_nonneg zero_le_one (Real.log_nonneg hQ)) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hq,show -δ/2+δ/4 = -δ/4 by ring]

theorem resolution_decay_absorb {X Q δ : ℝ} {A B : ℕ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hA : (B:ℝ)+1 ≤ A*(δ/4)) (hQ : X^A ≤ Q) :
    X^B * Q^(-δ/4) ≤ X⁻¹ := by
  have hx := zero_lt_one.trans_le hX
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (pow_pos hx _) hQ
    (by linarith : -δ/4 ≤ 0)) (by positivity)).trans ?_
  rw [← Real.rpow_natCast_mul hx.le,← Real.rpow_natCast X B,← Real.rpow_add hx,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

theorem resolution_polynomial {X Q : ℝ} {A : ℕ} (hX : 1 ≤ X) (hq : 0 ≤ Q)
    (hQ : Q ≤ 2*X^A) {s : ℝ} (hs : 0 ≤ s) :
    Q^s ≤ (2:ℝ)^s * X^⌈(A:ℝ)*s⌉₊ := by
  have hx := zero_lt_one.trans_le hX
  refine (Real.rpow_le_rpow hq hQ hs).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hx.le,
    ← Real.rpow_natCast X ⌈(A:ℝ)*s⌉₊]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (Nat.le_ceil _)) (by positivity)

/-- A and K depend only on the polynomial degree B and the decay
exponent. The same dyadic resolution works for every factor P bounded
by a constant times X^B, with X = 2J/θ. -/
theorem choose_resolution (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ (B:ℝ)+1 ≤ A*(δ/4) ∧ ∃ K : ℝ, 0 < K ∧
      ∀ {J θ : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 →
      let X := 2*J/θ
      ∃ h : ℕ, 0 < h ∧
      let Q := (2:ℝ)^h
      X^A ≤ Q ∧ Q < 2*X^A ∧ (∀ i < h, (2:ℝ)^i < X^A) ∧
      Real.log Q ≤ ((A:ℝ)+1)*Real.log X ∧
      (∀ {P C : ℝ}, 0 ≤ P → 0 ≤ C → P ≤ C*X^B →
        P*(Q^(-δ)+Q^(-δ/2))*(1+Real.log Q) ≤ K*C*θ) ∧
      ∀ {s : ℝ}, 0 ≤ s → Q^s ≤ (2:ℝ)^s * X^⌈(A:ℝ)*s⌉₊ := by
  obtain ⟨A,hA⟩ := exists_nat_gt (((B:ℝ)+1)/(δ/4))
  have hA₀ : 0 < (A:ℝ) := lt_trans (by positivity) hA
  have ha : 1 ≤ A := Nat.cast_pos.mp hA₀
  have ha' := ((div_lt_iff₀ (by positivity)).mp hA).le
  let K := 2*(1+4/δ)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨A,ha,ha',K,hk,?_⟩
  intro J θ hJ hθ ht X
  have hx : 2 ≤ X := by
    unfold X
    rw [le_div_iff₀ hθ]
    linarith
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hx' : X⁻¹ ≤ θ := by
    unfold X
    rw [inv_div]
    exact div_le_self hθ.le (by linarith)
  obtain ⟨h,hh,hq,hq',hm⟩ := round_resolution (hx.trans (le_self_pow₀ hx₁ (show A ≠ 0 by omega)))
  refine ⟨h,hh,?_⟩
  intro Q
  have hQ : 1 ≤ Q := (one_le_pow₀ hx₁).trans hq
  have hQ₀ := zero_lt_one.trans_le hQ
  refine ⟨hq,hq',hm,?_,?_,fun hs => resolution_polynomial hx₁ hQ₀.le hq'.le hs⟩
  · refine (Real.log_le_log hQ₀ hq'.le).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith [Real.log_le_log (by norm_num) hx]
  · intro P C hp hc hb
    rw [mul_assoc]
    refine (mul_le_mul hb (resolution_log_loss hδ hQ)
      (mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.log_nonneg hQ))) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,mul_comm C]
    exact mul_le_mul_of_nonneg_left ((resolution_decay_absorb hx₁ hδ ha' hq).trans hx')
      (mul_nonneg hk.le hc)

end NilpotentActions
end
