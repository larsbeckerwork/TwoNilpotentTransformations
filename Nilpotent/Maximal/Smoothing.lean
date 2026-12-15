module

public import Nilpotent.Maximal.SampledConvolution

/-!
# Smoothing
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NilpotentActions

def finiteCharacterGram {U : Type*} [Fintype U] {I : Type*}
    (μ : U → ℝ) (χ : I → U → ℂ) (i j : I) : ℂ :=
  ∑ u, (μ u : ℂ)*χ i u*star (χ j u)

theorem finiteCharacterFrame {U I : Type*} [Fintype U] [Fintype I]
    (μ : U → ℝ) (hμ : ∀ u, 0 ≤ μ u) (hMass : (∑ u, μ u) = 1)
    (χ : I → U → ℂ) (hχ : ∀ i u, ‖χ i u‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hOff : ∀ i j, i ≠ j → ‖finiteCharacterGram μ χ i j‖ ≤ ε) (a : I → ℂ) :
    (∑ u, μ u*‖∑ i, χ i u*a i‖^2) ≤ (1+ε*(Fintype.card I : ℝ))*(∑ i, ‖a i‖^2) := by
  let G := finiteCharacterGram μ χ
  have hDiag (i : I) : ‖G i i‖ ≤ 1 := by
    unfold G finiteCharacterGram
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (hμ _),hχ,mul_one]
    rw [hMass]
  have hPoint (u : U) :
      ((μ u*‖∑ i, χ i u*a i‖^2 : ℝ) : ℂ) =
        ∑ i, ∑ j, ((μ u : ℂ)*χ i u*star (χ j u))*(a i*star (a j)) := by
    rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    change (μ u : ℂ)*((∑ i, χ i u*a i)*star (∑ i, χ i u*a i)) = _
    rw [star_sum,sum_mul]
    simp_rw [mul_sum,star_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hSum : ((∑ u, μ u*‖∑ i, χ i u*a i‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, G i j*(a i*star (a j)) := by
    rw [Complex.ofReal_sum]
    simp_rw [hPoint,G,finiteCharacterGram,sum_mul]
    rw [sum_comm (s := (univ : Finset U)) (t := (univ : Finset I))]
    exact sum_congr rfl fun i _ => sum_comm
  have hAbs := congrArg norm hSum
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun u _ => mul_nonneg (hμ u) (sq_nonneg _))] at hAbs
  rw [hAbs]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then 1 else 0)+ε)*(‖a i‖*‖a j‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
      rw [norm_mul,norm_mul,norm_star]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      by_cases h : i = j
      · subst j
        exact (hDiag i).trans (by simp [hε])
      · simpa [h] using hOff i j h
    _ = (∑ i, ‖a i‖^2)+ε*(∑ i, ‖a i‖)^2 := by
      simp_rw [add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
        ← pow_two,← mul_sum]
      congr 1
      rw [← sum_mul,pow_two]
    _ ≤ _ := by
      rw [add_mul,one_mul,mul_assoc]
      have hCs : (∑ i, ‖a i‖)^2 ≤ (Fintype.card I : ℝ)*(∑ i, ‖a i‖^2) := by
        simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset I)) (f := fun i => ‖a i‖)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hCs hε)

theorem finiteCharacterFrame_adjoint {U I : Type*} [Fintype U] [Fintype I]
    (μ : U → ℝ) (hμ : ∀ u, 0 ≤ μ u) (χ : I → U → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hFrame : ∀ a : I → ℂ, (∑ u, μ u*‖∑ i, χ i u*a i‖^2) ≤ B*(∑ i, ‖a i‖^2))
    (F : U → ℂ) :
    (∑ i, ‖∑ u, (μ u : ℂ)*star (χ i u)*F u‖^2) ≤ B*(∑ u, μ u*‖F u‖^2) := by
  let A : Matrix U I ℂ := fun u i => (Real.sqrt (μ u) : ℂ)*χ i u
  let v : EuclideanSpace ℂ U := WithLp.toLp 2 fun u => (Real.sqrt (μ u) : ℂ)*F u
  let L := A.toEuclideanLin
  have hOp : ‖L.toContinuousLinearMap‖ ≤ Real.sqrt B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    have hF : ‖f‖^2 = ∑ i, ‖f i‖^2 := by
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt hB,hF]
    change ‖L f‖^2 ≤ _
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun u _ => sq_nonneg _)]
    change (∑ u, ‖∑ i, (Real.sqrt (μ u) : ℂ)*χ i u*f i‖^2) ≤ _
    simp_rw [mul_assoc,← mul_sum,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hμ _)]
    exact hFrame _
  have hV : ‖v‖^2 = ∑ u, μ u*‖F u‖^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun u _ => sq_nonneg _)]
    change (∑ u, ‖(Real.sqrt (μ u) : ℂ)*F u‖^2) = _
    simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hμ _)]
  have hL : ‖L.adjoint v‖^2 = ∑ i, ‖∑ u, (μ u : ℂ)*star (χ i u)*F u‖^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
    unfold L
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (∑ i, ‖∑ u, star ((Real.sqrt (μ u) : ℂ)*χ i u)*((Real.sqrt (μ u) : ℂ)*F u)‖^2) = _
    refine sum_congr rfl fun i _ => congrArg (fun z : ℂ => ‖z‖^2) (sum_congr rfl fun u _ => ?_)
    have hStar : star ((Real.sqrt (μ u) : ℝ) : ℂ) = (Real.sqrt (μ u) : ℂ) :=
      Complex.conj_ofReal _
    rw [star_mul,hStar]
    have hm := congrArg (fun x : ℝ => (x : ℂ)) (Real.mul_self_sqrt (hμ u))
    push_cast at hm
    linear_combination star (χ i u)*F u*hm
  have hAdj : ‖L.adjoint.toContinuousLinearMap‖ ≤ Real.sqrt B := by
    simpa only [LinearMap.adjoint_toContinuousLinearMap,LinearIsometryEquiv.norm_map] using hOp
  have h := (L.adjoint.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hAdj (norm_nonneg _))
  change ‖L.adjoint v‖ ≤ Real.sqrt B*‖v‖ at h
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hL,mul_pow,Real.sq_sqrt hB,hV] at h₁
  exact h₁

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ι : Type*} [Fintype ι]

def naturalCoordinateBox (ι : Type*) [Fintype ι] (H : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range H

theorem mem_naturalCoordinateBox {H : ℕ} {x : ι → ℕ} :
    x ∈ naturalCoordinateBox ι H ↔ ∀ i, x i < H := by
  simp [naturalCoordinateBox]

theorem card_naturalCoordinateBox (H : ℕ) :
    (naturalCoordinateBox ι H).card = H^Fintype.card ι := by
  simp [naturalCoordinateBox,Fintype.card_piFinset]

theorem naturalCoordinateBox_mono {H K : ℕ} (h : H ≤ K) :
    naturalCoordinateBox ι H ⊆ naturalCoordinateBox ι K := fun _ hx =>
  mem_naturalCoordinateBox.mpr fun i => (mem_naturalCoordinateBox.mp hx i).trans_le h

theorem naturalCoordinateBox_sum {A : Type*} [AddCommMonoid A] (H : ℕ) (F : (ι → ℕ) → A) :
    (∑ x ∈ naturalCoordinateBox ι H, F x) = ∑ x : ι → Fin H, F (fun i => (x i).val) := by
  symm
  refine sum_bij (fun x _ i => (x i).val) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_naturalCoordinateBox.mpr fun i => (x i).isLt
  · intro x _ y _ h
    exact funext fun i => Fin.ext (congrFun h i)
  · intro x hx
    exact ⟨fun i => ⟨x i,mem_naturalCoordinateBox.mp hx i⟩,mem_univ _,rfl⟩
  · intros
    rfl

private theorem finEquiv_natCast {b : ℕ} [NeZero b] (u : Fin b) :
    ZMod.finEquiv b u = (u.val : ZMod b) := by
  cases b with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ b =>
    let z : ZMod (b+1) := ZMod.finEquiv (b+1) u
    change z = (z.val : ZMod (b+1))
    exact (ZMod.natCast_zmod_val z).symm

theorem completeCoordinateBox_sum {b : ℕ} [NeZero b] (m : ℕ) (F : (ι → ZMod b) → ℂ) :
    (∑ x ∈ naturalCoordinateBox ι (m*b), F (fun i => x i)) =
      (m : ℂ)^Fintype.card ι*(∑ x, F x) := by
  let e : ((ι → Fin m) × (ι → Fin b)) ≃ (ι → Fin (m*b)) :=
    (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin m) (fun _ => Fin b)).symm.trans
      (Equiv.piCongrRight fun _ => finProdFinEquiv)
  have hm (a : (ι → Fin m) × (ι → Fin b)) (i : ι) :
      ((e a i).val : ZMod b) = ZMod.finEquiv b (a.2 i) := by
    change ((a.2 i).val+(b*(a.1 i).val) : ℕ) = (ZMod.finEquiv b (a.2 i) : ZMod b)
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,finEquiv_natCast]
  rw [naturalCoordinateBox_sum]
  rw [← Equiv.sum_comp e (fun x : ι → Fin (m*b) => F (fun i => (x i).val))]
  simp_rw [hm,Fintype.sum_prod_type]
  have h := Equiv.sum_comp (Equiv.piCongrRight (fun _ : ι => (ZMod.finEquiv b).toEquiv)) F
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply congrArg ((m : ℂ)^Fintype.card ι * ·)
  exact h

theorem periodicCoordinateBox_error {b H : ℕ} [NeZero b] (hH : 0 < H)
    (F : (ι → ZMod b) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (hZero : (∑ x, F x) = 0) :
    ‖((H : ℂ)^Fintype.card ι)⁻¹ *
        ∑ x ∈ naturalCoordinateBox ι H, F (fun i => x i)‖ ≤
      (Fintype.card ι : ℝ)*b/(H : ℝ) := by
  let n := Fintype.card ι
  let K := H/b*b
  let T := naturalCoordinateBox ι H
  let U := naturalCoordinateBox ι K
  have hK : K ≤ H := Nat.div_mul_le_self H b
  have hSub : U ⊆ T := naturalCoordinateBox_mono hK
  have hU : (∑ x ∈ U, F (fun i => x i)) = 0 := by
    rw [completeCoordinateBox_sum,hZero,mul_zero]
  have hSum : (∑ x ∈ T, F (fun i => x i)) = ∑ x ∈ (T \ U), F (fun i => x i) := by
    rw [← sum_sdiff hSub,hU,add_zero]
  have hDiff : (0 : ℝ) ≤ (H : ℝ)-(K : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hK)
  have hRem : (H : ℝ)-(K : ℝ) ≤ b := by
    have h := Nat.mod_add_div H b
    rw [mul_comm b (H/b)] at h
    have h' : ((H % b : ℕ) : ℝ)+(K : ℝ) = H := by exact_mod_cast h
    have hlt : ((H % b : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt H (NeZero.pos b)
    linarith
  have hCard : ((T \ U).card : ℝ) ≤ (b : ℝ)*n*(H : ℝ)^(n-1) := by
    rw [card_sdiff_of_subset hSub,Nat.cast_sub (card_le_card hSub)]
    simp only [T,U,card_naturalCoordinateBox,Nat.cast_pow]
    have hEq : max |(H : ℝ)| |(K : ℝ)| = H := by simp [max_eq_left (Nat.cast_le.mpr hK)]
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le (a := (H : ℝ)) (b := (K : ℝ))
      (n := Fintype.card ι)).trans ?_)
    rw [hEq,abs_of_nonneg hDiff]
    gcongr
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,hSum]
  have hBound : ‖∑ x ∈ (T \ U), F (fun i => x i)‖ ≤ ((T \ U).card : ℝ) :=
    (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hF _).trans_eq (by simp))
  refine (mul_le_mul_of_nonneg_left (hBound.trans hCard) (by positivity)).trans_eq ?_
  by_cases hn : n = 0
  · simp [hn,n]
  · have hPos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hE : (H : ℝ)^n = (H : ℝ)^(n-1)*H := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    change ((H : ℝ)^n)⁻¹*((b : ℝ)*n*(H : ℝ)^(n-1)) = (n : ℝ)*b/H
    rw [hE]
    field_simp <;> ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

private theorem sum_finsetSubtype {Z A : Type*} [AddCommMonoid A] (U : Finset Z) (F : Z → A) :
    (∑ u : U, F u.val) = ∑ u ∈ U, F u := by
  change (∑ u ∈ U.attach, F u.val) = _
  exact sum_attach U F

def latticeBoxPoint (u : M.Index → ℕ) : M.Point ℤ := ⟨fun i => u i⟩

def latticeCoordinateCharacter {r : ℕ} [NeZero r]
    (a : M.Index → ZMod r) (g : M.Point ℤ) : ℂ :=
  letI := M.finiteIndex
  finiteCoordinateCharacter a (M.reduceMod r g).coord

theorem norm_latticeCoordinateCharacter {r : ℕ} [NeZero r] (a : M.Index → ZMod r) (g : M.Point ℤ) :
    ‖M.latticeCoordinateCharacter a g‖ = 1 := by
  simp only [latticeCoordinateCharacter,finiteCoordinateCharacter,norm_prod,ZMod.stdAddChar_apply,
    Circle.norm_coe,prod_const_one]

theorem latticeCoordinateCharacter_reduce {r b : ℕ} [NeZero r] [NeZero b] (hb : b ∣ r)
    (a : M.Index → ZMod b) (g : M.Point ℤ) :
    M.latticeCoordinateCharacter (liftFrequency r ∘ a) g = M.latticeCoordinateCharacter a g := by
  letI := M.finiteIndex
  unfold latticeCoordinateCharacter
  rw [finiteCoordinateCharacter_lift hb]
  congr 1
  funext i
  change ZMod.castHom hb (ZMod b) (g.coord i : ZMod r) = (g.coord i : ZMod b)
  rw [map_intCast]

theorem box_character_cross {r : ℕ} [NeZero r] {H : ℕ} (hH : 0 < H)
    (a c : M.Index → ZMod r) (hac : a ≠ c) (g : M.Point ℤ) :
    letI := M.finiteIndex
    let b := Nat.lcm (addOrderOf a) (addOrderOf c)
    ‖((H : ℂ)^Fintype.card M.Index)⁻¹ * ∑ u ∈ naturalCoordinateBox M.Index H,
      M.latticeCoordinateCharacter a (M.latticeBoxPoint u*g) *
        star (M.latticeCoordinateCharacter c (M.latticeBoxPoint u*g))‖ ≤
      (Fintype.card M.Index : ℝ)*b/H := by
  letI := M.finiteIndex
  intro b
  have hb : b ∣ r := Nat.lcm_dvd (coordinate_addOrderOf_dvd a) (coordinate_addOrderOf_dvd c)
  letI : NeZero b := ⟨fun h => NeZero.ne r (by simpa [h] using hb)⟩
  obtain ⟨a',ha'⟩ := frequency_of_order_dvd hb a (Nat.dvd_lcm_left _ _)
  obtain ⟨c',hc'⟩ := frequency_of_order_dvd hb c (Nat.dvd_lcm_right _ _)
  have hne : c' ≠ a' := fun h => hac ((ha'.symm.trans (congrArg (liftFrequency r ∘ ·) h.symm)).trans hc')
  let w := M.reduceMod b g
  let e : (M.Index → ZMod b) ≃ (M.Index → ZMod b) :=
    { toFun := fun x => ((⟨x⟩ : M.Point (ZMod b))*w).coord
      invFun := fun x => ((⟨x⟩ : M.Point (ZMod b))*w⁻¹).coord
      left_inv := fun x => by change (((⟨x⟩ : M.Point (ZMod b))*w)*w⁻¹).coord = x; rw [mul_inv_cancel_right]
      right_inv := fun x => by change (((⟨x⟩ : M.Point (ZMod b))*w⁻¹)*w).coord = x; rw [inv_mul_cancel_right] }
  let F (x : M.Index → ZMod b) :=
    finiteCoordinateCharacter a' (e x)*star (finiteCoordinateCharacter c' (e x))
  have hF (x : M.Index → ZMod b) : ‖F x‖ ≤ 1 := by
    simp [F,norm_mul,norm_star,finiteCoordinateCharacter,norm_prod,ZMod.stdAddChar_apply,Circle.norm_coe]
  have hZero : (∑ x, F x) = 0 := by
    change (∑ x, finiteCoordinateCharacter a' (e x)*star (finiteCoordinateCharacter c' (e x))) = 0
    rw [Equiv.sum_comp e (fun x => finiteCoordinateCharacter a' x*star (finiteCoordinateCharacter c' x))]
    simp_rw [mul_comm (finiteCoordinateCharacter a' _)]
    simp only [coordinateCharacter_orthogonal c' a',if_neg hne]
  have hPoint (u : M.Index → ℕ) :
      M.latticeCoordinateCharacter a (M.latticeBoxPoint u*g) *
        star (M.latticeCoordinateCharacter c (M.latticeBoxPoint u*g)) = F (fun i => u i) := by
    rw [← ha',← hc',M.latticeCoordinateCharacter_reduce hb,M.latticeCoordinateCharacter_reduce hb]
    unfold latticeCoordinateCharacter
    rw [map_mul]
    have he : M.reduceMod b (M.latticeBoxPoint u) = ⟨fun i => (u i : ZMod b)⟩ := by
      ext i
      change ((u i : ℤ) : ZMod b) = (u i : ZMod b)
      rw [Int.cast_natCast]
    rw [he]
    rfl
  simp only [hPoint]
  exact periodicCoordinateBox_error hH F hF hZero

theorem boxBessel {I : Type*} [Fintype I] {r Q : ℕ} [NeZero r] (hQ : 2 ≤ Q)
    (freq : I → M.Index → ZMod r) (hfreq : Function.Injective freq)
    (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q) {C : ℝ} (hC : 0 ≤ C) (g : M.Point ℤ) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let H := Q^(n+6)
    let U := naturalCoordinateBox M.Index H
    let μ := ((H : ℝ)^n)⁻¹
    (Fintype.card I : ℝ) ≤ C*(Q : ℝ)^(n+1) →
    (∀ a : I → ℂ, ∑ u ∈ U, μ*‖∑ i, M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g)*a i‖^2
      ≤ (1+4*n*C)*(∑ i, ‖a i‖^2)) ∧
    ∀ F : (M.Index → ℕ) → ℂ,
      (∑ i, ‖∑ u ∈ U, (μ : ℂ)*star (M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g))*F u‖^2) ≤
      (1+4*n*C)*(∑ u ∈ U, μ*‖F u‖^2) := by
  letI := M.finiteIndex
  intro n H U μ hCount
  have hQ₀ : 0 < Q := by omega
  have hH : 0 < H := pow_pos hQ₀ _
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  let χ (i : I) (u : U) := M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u.val*g)
  let ε := (n : ℝ)*((4 : ℝ)*(Q : ℝ)^2)/(H : ℝ)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hMass : (∑ _ : U, μ) = 1 := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,card_naturalCoordinateBox,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hH.ne'))
  have hOff (i j : I) (hij : i ≠ j) : ‖finiteCharacterGram (fun _ : U => μ) χ i j‖ ≤ ε := by
    unfold finiteCharacterGram
    simp only [χ,mul_assoc,← mul_sum]
    rw [sum_finsetSubtype U (fun u => M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g)*
      star (M.latticeCoordinateCharacter (freq j) (M.latticeBoxPoint u*g)))]
    have hc := M.box_character_cross hH (freq i) (freq j) (fun he => hij (hfreq he)) g
    dsimp only [μ]
    rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
    refine hc.trans ?_
    have hB : (Nat.lcm (addOrderOf (freq i)) (addOrderOf (freq j)) : ℝ) ≤ 4*(Q : ℝ)^2 := by
      have hOrd (i : I) : 0 < addOrderOf (freq i) := Nat.pos_of_ne_zero fun hz =>
        NeZero.ne r (by simpa [hz] using coordinate_addOrderOf_dvd (freq i))
      have hb : Nat.lcm (addOrderOf (freq i)) (addOrderOf (freq j)) ≤ (2*Q)*(2*Q) :=
        (Nat.lcm_le_mul (hOrd i) (hOrd j)).trans (Nat.mul_le_mul (hOrder i) (hOrder j))
      exact (by exact_mod_cast hb :
        (Nat.lcm (addOrderOf (freq i)) (addOrderOf (freq j)) : ℝ) ≤ (2*Q)*(2*Q)).trans_eq (by ring)
    dsimp [ε]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)
  have hScale : ε*(Fintype.card I : ℝ) ≤ 4*n*C := by
    refine (mul_le_mul_of_nonneg_left hCount hε).trans ?_
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
    have hQr' : (0 : ℝ) < Q := zero_lt_one.trans_le hQr
    dsimp only [ε,H]
    rw [Nat.cast_pow]
    have hExp : (Q : ℝ)^2*(Q : ℝ)^(n+1) ≤ (Q : ℝ)^(n+6) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hQr (by omega)
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hQr' _)]
    calc
      _ = (4*n*C)*((Q : ℝ)^2*(Q : ℝ)^(n+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
  have hFrame (a : I → ℂ) :
    (∑ u : U, μ*‖∑ i, χ i u*a i‖^2) ≤ (1+4*n*C)*(∑ i, ‖a i‖^2) :=
      (finiteCharacterFrame (fun _ : U => μ) (fun _ => hμ) hMass χ
        (fun _ _ => M.norm_latticeCoordinateCharacter _ _) hε hOff a).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hScale) (sum_nonneg fun i _ => sq_nonneg _))
  refine ⟨?_,?_⟩
  · intro a
    rw [← sum_finsetSubtype U (fun u => μ *
      ‖∑ i, M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g)*a i‖^2)]
    exact hFrame a
  · intro F
    have h := finiteCharacterFrame_adjoint (fun _ : U => μ) (fun _ => hμ) χ
      (by positivity : 0 ≤ 1+4*(n : ℝ)*C) hFrame (fun u => F u.val)
    change (∑ i, ‖∑ u : U, (μ : ℂ)*star (χ i u)*F u.val‖^2) ≤
      (1+4*n*C)*(∑ u : U, μ*‖F u.val‖^2) at h
    have hSum (i : I) := sum_finsetSubtype U (fun u =>
      (μ : ℂ)*star (M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g))*F u)
    simp_rw [χ,hSum] at h
    rw [sum_finsetSubtype U (fun u => μ*‖F u‖^2)] at h
    exact h

theorem boxBessel_finput {I : Type*} [Fintype I] {r Q : ℕ} [NeZero r] (hQ : 2 ≤ Q)
    (freq : I → M.Index → ZMod r) (hfreq : Function.Injective freq)
    (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q) {C : ℝ} (hC : 0 ≤ C)
    (out support : Finset (M.Point ℤ)) (f : M.Point ℤ → ℂ) (hf : ∀ g ∉ support, f g = 0) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let H := Q^(n+6)
    let U := naturalCoordinateBox M.Index H
    let μ := ((H : ℝ)^n)⁻¹
    (Fintype.card I : ℝ) ≤ C*(Q : ℝ)^(n+1) →
    (∑ g ∈ out, ∑ i, ‖∑ u ∈ U, (μ : ℂ)*
        star (M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint u*g))*f (M.latticeBoxPoint u*g)‖^2) ≤
      (1+4*n*C)*(∑ g ∈ support, ‖f g‖^2) := by
  letI := M.finiteIndex
  intro n H U μ hCount
  let K : ℝ := 1+4*n*C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hQ' : 0 < Q := by omega
  have hH : 0 < H := pow_pos hQ' _
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hMass : (∑ _ ∈ U, μ) = 1 := by
    rw [sum_const,nsmul_eq_mul,card_naturalCoordinateBox,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hH.ne'))
  have hOne (u : M.Index → ℕ) :
      (∑ g ∈ out, ‖f (M.latticeBoxPoint u*g)‖^2) ≤ ∑ g ∈ support, ‖f g‖^2 := by
    let e := Equiv.mulLeft (M.latticeBoxPoint u)
    let S := out.map e.toEmbedding
    have he : (∑ g ∈ out, ‖f (M.latticeBoxPoint u*g)‖^2) = ∑ h ∈ S, ‖f h‖^2 := by
      rw [sum_map]
      rfl
    rw [he,← sum_subset (s₁ := S ∩ support) (s₂ := S) inter_subset_left]
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
    · intro g hg hgs
      have hg' : g ∉ support := fun h => hgs (mem_inter.mpr ⟨hg,h⟩)
      simp [hf g hg']
  calc
    _ ≤ ∑ g ∈ out, K*(∑ u ∈ U, μ*‖f (M.latticeBoxPoint u*g)‖^2) := by
      refine sum_le_sum fun g _ => ?_
      exact (M.boxBessel hQ freq hfreq hOrder hC g hCount).2 (fun u => f (M.latticeBoxPoint u*g))
    _ = K*(∑ u ∈ U, μ*(∑ g ∈ out, ‖f (M.latticeBoxPoint u*g)‖^2)) := by
      rw [← mul_sum,sum_comm]
      simp_rw [mul_sum]
    _ ≤ K*(∑ u ∈ U, μ*(∑ g ∈ support, ‖f g‖^2)) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hOne u) hμ) hK
    _ = _ := by rw [← sum_mul,hMass,one_mul]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace NNReal
namespace NilpotentActions

def finiteExtensionZero {G : Type*} (support : Finset G) (f : EuclideanSpace ℂ support)
    (x : G) : ℂ := if h : x ∈ support then f ⟨x,h⟩ else 0

def finiteRestrictionTranslate {G : Type*} [Group G] (out support : Finset G) (a : G) :
    EuclideanSpace ℂ support →ₗ[ℂ] EuclideanSpace ℂ out where
  toFun f := WithLp.toLp 2 fun x => finiteExtensionZero support f (a*x.val)
  map_add' f g := by
    ext x
    by_cases hx : a*x.val ∈ support <;> simp [finiteExtensionZero,hx]
  map_smul' c f := by
    ext x
    by_cases hx : a*x.val ∈ support <;> simp [finiteExtensionZero,hx]

theorem finiteRestrictionTranslate_norm_le {G : Type*} [Group G] (out support : Finset G) (a : G) :
    ‖(finiteRestrictionTranslate out support a).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  let e := Equiv.mulLeft a
  let T := out.map e.toEmbedding
  have hOut : (∑ x : out, ‖(finiteRestrictionTranslate out support a f) x‖^2) =
      ∑ y ∈ T, ‖finiteExtensionZero support f y‖^2 := by
    rw [sum_map,Finset.sum_subtype out (fun _ => Iff.rfl)]
    rfl
  change (∑ x : out, ‖(finiteRestrictionTranslate out support a f) x‖^2) ≤ _
  rw [hOut,← sum_subset (s₁ := T ∩ support) (s₂ := T) inter_subset_left]
  · calc
      _ ≤ ∑ y ∈ support, ‖finiteExtensionZero support f y‖^2 :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_subtype support (fun _ => Iff.rfl)]
        exact sum_congr rfl fun y _ => by simp [finiteExtensionZero,y.property]
  · intro y hyT hy
    have hNot : y ∉ support := fun h => hy (mem_inter.mpr ⟨hyT,h⟩)
    simp [finiteExtensionZero,hNot]

def finiteRestrictionSample {G : Type*} [Group G] (out support A : Finset G) (k : G → ℂ) :
    EuclideanSpace ℂ support →L[ℂ] EuclideanSpace ℂ out :=
  ∑ a ∈ A, k a • (finiteRestrictionTranslate out support a).toContinuousLinearMap

theorem finiteRestrictionSample_norm_le {G : Type*} [Group G] (out support A : Finset G) (k : G → ℂ) :
    ‖finiteRestrictionSample out support A k‖ ≤ ∑ a ∈ A, ‖k a‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (finiteRestrictionTranslate_norm_le out support a) (norm_nonneg _)).trans_eq (mul_one _)

def kernelPair {G : Type*} [Group G] (X Y : Finset G) (k f g : G → ℂ) : ℂ :=
  ∑ x ∈ X, ∑ y ∈ Y, star (f x)*k (y*x⁻¹)*g y

theorem finiteRestrictionSample_apply {G : Type*} [Group G] (X Y A : Finset G) (k : G → ℂ)
    (hk : ∀ a ∉ A, k a = 0) (f : EuclideanSpace ℂ Y) (x : X) :
    (finiteRestrictionSample X Y A k f) x = ∑ y : Y, k (y.val*x.val⁻¹)*f y := by
  classical
  let e := Equiv.mulRight x.val
  let T := Y.map e.symm.toEmbedding
  let F (a : G) := k a*finiteExtensionZero Y f (a*x.val)
  have hF (a : G) (ha : a ∉ T) : F a = 0 := by
    have hh : a*x.val ∉ Y := by
      intro ham
      apply ha
      exact mem_map.mpr ⟨a*x.val,ham,mul_inv_cancel_right _ _⟩
    simp [F,finiteExtensionZero,hh]
  have hFA (a : G) (ha : a ∉ A) : F a = 0 := by simp [F,hk a ha]
  have hSum : ∑ a ∈ A, F a = ∑ a ∈ T, F a := by
    trans ∑ a ∈ A ∪ T, F a
    · exact sum_subset subset_union_left fun a _ ha => hFA a ha
    · exact (sum_subset subset_union_right fun a _ ha => hF a ha).symm
  let ev : EuclideanSpace ℂ X →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : X => ℂ) x
  change ev (finiteRestrictionSample X Y A k f) = _
  simp only [finiteRestrictionSample,ContinuousLinearMap.sum_apply,map_sum]
  change (∑ a ∈ A, F a) = _
  rw [hSum,sum_map,Finset.sum_subtype Y (fun _ => Iff.rfl)]
  exact sum_congr rfl fun y _ => by
    dsimp [F,e]
    rw [inv_mul_cancel_right]
    simp [finiteExtensionZero,y.property]

theorem finiteRestrictionSample_inner {G : Type*} [Group G] (X Y A : Finset G) (k : G → ℂ)
    (hk : ∀ a ∉ A, k a = 0) (f g : G → ℂ) :
    ⟪WithLp.toLp 2 (fun x : X => f x.val),
      finiteRestrictionSample X Y A k (WithLp.toLp 2 fun y : Y => g y.val)⟫_ℂ = kernelPair X Y k f g := by
  rw [PiLp.inner_apply,kernelPair,Finset.sum_subtype X (fun _ => Iff.rfl)]
  refine sum_congr rfl fun x _ => ?_
  rw [RCLike.inner_apply',finiteRestrictionSample_apply X Y A k hk,Finset.sum_subtype Y (fun _ => Iff.rfl),mul_sum]
  exact sum_congr rfl fun y _ => by simp only [starRingEnd_apply]; ring

theorem kernelPair_bound {G : Type*} [Group G] (X Y A : Finset G) (k f g : G → ℂ)
    (hk : ∀ a ∉ A, k a = 0) :
    ‖kernelPair X Y k f g‖ ≤ (∑ a ∈ A, ‖k a‖)*
      ‖WithLp.toLp 2 (fun x : X => f x.val)‖*‖WithLp.toLp 2 (fun y : Y => g y.val)‖ := by
  rw [← finiteRestrictionSample_inner X Y A k hk f g]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((finiteRestrictionSample X Y A k).le_opNorm _) (norm_nonneg _)).trans ?_
  calc
    _ ≤ ‖WithLp.toLp 2 (fun x : X => f x.val)‖*((∑ a ∈ A, ‖k a‖)*‖WithLp.toLp 2 (fun y : Y => g y.val)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (finiteRestrictionSample_norm_le X Y A k) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

def kernelPairSupport {G : Type*} [Group G] (X Y : Finset G) : Finset G :=
  X.biUnion fun x => Y.image fun y => y*x⁻¹

theorem kernelPair_truncate {G : Type*} [Group G] (X Y : Finset G) (k f g : G → ℂ) :
    kernelPair X Y (fun a => if a ∈ kernelPairSupport X Y then k a else 0) f g = kernelPair X Y k f g := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have h : y*x⁻¹ ∈ kernelPairSupport X Y := mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  simp only [if_pos h]

theorem kernelPair_bound_tsum {G : Type*} [Group G] (X Y : Finset G) (k f g : G → ℂ)
    (hk : Summable fun a => ‖k a‖) :
    ‖kernelPair X Y k f g‖ ≤ (∑' a, ‖k a‖)*
      ‖WithLp.toLp 2 (fun x : X => f x.val)‖*‖WithLp.toLp 2 (fun y : Y => g y.val)‖ := by
  let A := kernelPairSupport X Y
  let k' (a : G) := if a ∈ A then k a else 0
  have h₀ (a) (ha : a ∉ A) : k' a = 0 := if_neg ha
  have hL : (∑ a ∈ A, ‖k' a‖) ≤ ∑' a, ‖k a‖ := by
    calc
      _ = ∑ a ∈ A, ‖k a‖ := sum_congr rfl fun a ha => by rw [show k' a = k a from if_pos ha]
      _ ≤ _ := hk.sum_le_tsum A fun a _ => norm_nonneg _
  rw [← kernelPair_truncate X Y k f g]
  exact (kernelPair_bound X Y A k' f g h₀).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (norm_nonneg _))

theorem kernelPair_sub {G : Type*} [Group G] (X Y : Finset G) (k l f g : G → ℂ) :
    kernelPair X Y k f g-kernelPair X Y l f g = kernelPair X Y (fun a => k a-l a) f g := by
  unfold kernelPair
  simp only [← sum_sub_distrib,mul_sub,sub_mul]

def smoothedBoxKernel {G : Type*} [Group G] (U : Finset G) (p : G → ℝ)
    (k : G → ℂ) (x : G) : ℂ := ∑ u ∈ U, ∑ v ∈ U, ((p u*p v : ℝ) : ℂ)*k (v⁻¹*x*u)

def boxReach {G : Type*} [Group G] (U X : Finset G) : Finset G :=
  U.biUnion fun u => X.map (Equiv.mulLeft u⁻¹).toEmbedding

theorem sum_boxReach_translate {G E : Type*} [Group G] [AddCommMonoid E]
    (U X : Finset G) (u : G) (hu : u ∈ U) (f : G → E) (hf : ∀ x ∉ X, f x = 0) :
    (∑ x ∈ boxReach U X, f (u*x)) = ∑ x ∈ X, f x := by
  let T := X.map (Equiv.mulLeft u⁻¹).toEmbedding
  have hT : T ⊆ boxReach U X := fun x hx => mem_biUnion.mpr ⟨u,hu,hx⟩
  rw [← sum_subset hT]
  · rw [sum_map]
    exact sum_congr rfl fun x _ => by change f (u*(u⁻¹*x)) = f x; rw [mul_inv_cancel_left]
  · intro x _ hx
    apply hf
    intro h
    exact hx (mem_map.mpr ⟨u*x,h,inv_mul_cancel_left _ _⟩)

def boxAverage {G : Type*} [Group G] (U : Finset G) (p : G → ℝ) (f : G → ℂ) (x : G) : ℂ :=
  ∑ u ∈ U, (p u : ℂ)*f (u*x)

set_option maxHeartbeats 1000000 in
/-- Moving the averaging boxes from the two inputs to the kernel gives the
two-sided translated kernel on the original supports. -/
theorem kernelPair_boxAverage {G : Type*} [Group G] (U X Y : Finset G) (p : G → ℝ)
    (k f g : G → ℂ) (hf : ∀ x ∉ X, f x = 0) (hg : ∀ y ∉ Y, g y = 0) :
    kernelPair (boxReach U X) (boxReach U Y) k (boxAverage U p f) (boxAverage U p g) =
      kernelPair X Y (smoothedBoxKernel U p k) f g := by
  let A (u v x y : G) := ((p u*p v : ℝ) : ℂ)*star (f (u*x))*k (y*x⁻¹)*g (v*y)
  let B (u v x y : G) := ((p u*p v : ℝ) : ℂ)*star (f x)*k (v⁻¹*(y*x⁻¹)*u)*g y
  have hA (x y : G) : star (boxAverage U p f x)*k (y*x⁻¹)*boxAverage U p g y =
      ∑ u ∈ U, ∑ v ∈ U, A u v x y := by
    simp only [boxAverage,star_sum,star_mul,Complex.star_def,Complex.conj_ofReal,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp [A]
    rw [Complex.ofReal_mul]
    ring
  have hB (x y : G) : star (f x)*smoothedBoxKernel U p k (y*x⁻¹)*g y =
      ∑ u ∈ U, ∑ v ∈ U, B u v x y := by
    simp only [smoothedBoxKernel,mul_sum,sum_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by dsimp [B]; ring
  have hSwap (P Q : Finset G) (F : G → G → G → G → ℂ) :
      (∑ x ∈ P, ∑ y ∈ Q, ∑ u ∈ U, ∑ v ∈ U, F u v x y) =
        ∑ u ∈ U, ∑ v ∈ U, ∑ x ∈ P, ∑ y ∈ Q, F u v x y := by
    calc
      _ = ∑ x ∈ P, ∑ u ∈ U, ∑ v ∈ U, ∑ y ∈ Q, F u v x y := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
      _ = ∑ u ∈ U, ∑ x ∈ P, ∑ v ∈ U, ∑ y ∈ Q, F u v x y := sum_comm
      _ = _ := sum_congr rfl fun u _ => sum_comm
  unfold kernelPair
  simp only [hA,hB]
  rw [hSwap,hSwap]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have hPoint (x y) : A u v x y = B u v (u*x) (v*y) := by
    dsimp [A,B]
    simp [mul_inv_rev,mul_assoc]
  simp only [hPoint]
  calc
    _ = ∑ x ∈ boxReach U X, ∑ y ∈ Y, B u v (u*x) y := by
      exact sum_congr rfl fun x _ => sum_boxReach_translate U Y v hv _ fun y hy => by simp [B,hg y hy]
    _ = _ := sum_boxReach_translate U X u hu (fun x => ∑ y ∈ Y, B u v x y) fun x hx => by simp [B,hf x hx]

/-- Inserting a probability average on both sides costs the sum of the left and
right translation errors for the kernel. -/
theorem smoothedBoxKernel_error {G : Type*} [Group G] (U : Finset G) (p : G → ℝ) (k : G → ℂ)
    (hp : ∀ u ∈ U, 0 ≤ p u) (hP : ∑ u ∈ U, p u = 1) {A B : ℝ}
    (hLeft : ∀ v ∈ U, Summable (fun x => ‖k (v⁻¹*x)-k x‖) ∧ (∑' x, ‖k (v⁻¹*x)-k x‖) ≤ A)
    (hRight : ∀ u ∈ U, Summable (fun x => ‖k (x*u)-k x‖) ∧ (∑' x, ‖k (x*u)-k x‖) ≤ B) :
    Summable (fun x => ‖smoothedBoxKernel U p k x-k x‖) ∧
      (∑' x, ‖smoothedBoxKernel U p k x-k x‖) ≤ A+B := by
  let D (u v x : G) := ‖k (v⁻¹*x*u)-k x‖
  let W (u v x : G) := p u*p v*D u v x
  have hD (u) (hu : u ∈ U) (v) (hv : v ∈ U) : Summable (D u v) ∧ (∑' x, D u v x) ≤ A+B := by
    let e := Equiv.mulLeft v⁻¹
    let L (x : G) := ‖k (v⁻¹*x)-k x‖
    let R (x : G) := ‖k (x*u)-k x‖
    have hL := (hLeft v hv).1
    have hR : Summable (R ∘ e) := e.summable_iff.mpr (hRight u hu).1
    have hLe (x : G) : D u v x ≤ L x+(R ∘ e) x := by
      change ‖k (v⁻¹*x*u)-k x‖ ≤ ‖k (v⁻¹*x)-k x‖+‖k (v⁻¹*x*u)-k (v⁻¹*x)‖
      rw [add_comm]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hSum : Summable (D u v) := Summable.of_nonneg_of_le (fun x => norm_nonneg _) hLe (hL.add hR)
    refine ⟨hSum,(hSum.tsum_le_tsum hLe (hL.add hR)).trans ?_⟩
    rw [hL.tsum_add hR]
    change (∑' x, L x)+(∑' x, R (e x)) ≤ _
    rw [e.tsum_eq R]
    exact add_le_add (hLeft v hv).2 (hRight u hu).2
  have hW (u) (hu : u ∈ U) (v) (hv : v ∈ U) : Summable (W u v) ∧
      (∑' x, W u v x) ≤ p u*p v*(A+B) := by
    obtain ⟨h,he⟩ := hD u hu v hv
    refine ⟨h.mul_left _,?_⟩
    dsimp only [W]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg (hp u hu) (hp v hv))
  let H (x : G) := ∑ u ∈ U, ∑ v ∈ U, W u v x
  have hS₁ (u) (hu : u ∈ U) : Summable (fun x => ∑ v ∈ U, W u v x) :=
    summable_sum fun v hv => (hW u hu v hv).1
  have hH : Summable H := summable_sum hS₁
  have hDom (x : G) : ‖smoothedBoxKernel U p k x-k x‖ ≤ H x := by
    have hMass : ∑ u ∈ U, ∑ v ∈ U, (((p u*p v : ℝ) : ℂ)*k x) = k x := by
      have hPc : (∑ u ∈ U, (p u : ℂ)) = 1 := by exact_mod_cast hP
      simp only [Complex.ofReal_mul,mul_assoc,← mul_sum,← sum_mul,hPc,one_mul]
    rw [← hMass,smoothedBoxKernel,← sum_sub_distrib]
    simp_rw [← sum_sub_distrib,← mul_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => (norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun v hv => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hp u hu) (hp v hv))]
  have hSum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom hH
  refine ⟨hSum,(hSum.tsum_le_tsum hDom hH).trans ?_⟩
  dsimp only [H]
  rw [Summable.tsum_finsetSum hS₁]
  have hAll : (∑ u ∈ U, ∑' x, ∑ v ∈ U, W u v x) ≤ ∑ u ∈ U, ∑ v ∈ U, p u*p v*(A+B) := by
    refine sum_le_sum fun u hu => ?_
    rw [Summable.tsum_finsetSum (fun v hv => (hW u hu v hv).1)]
    exact sum_le_sum fun v hv => (hW u hu v hv).2
  refine hAll.trans_eq ?_
  simp only [mul_assoc,← mul_sum,← sum_mul,hP,one_mul]

theorem leftInverseTranslation_l1 {G : Type*} [Group G] (a : G) (k : G → ℂ) {A : ℝ}
    (h : Summable (fun x => ‖k (a*x)-k x‖) ∧ (∑' x, ‖k (a*x)-k x‖) ≤ A) :
    Summable (fun x => ‖k (a⁻¹*x)-k x‖) ∧ (∑' x, ‖k (a⁻¹*x)-k x‖) ≤ A := by
  let e := Equiv.mulLeft a⁻¹
  let S (x : G) := ‖k (a*x)-k x‖
  have hEq : (fun x => ‖k (a⁻¹*x)-k x‖) = S ∘ e := by
    funext x
    change ‖k (a⁻¹*x)-k x‖ = ‖k (a*(a⁻¹*x))-k (a⁻¹*x)‖
    rw [mul_inv_cancel_left,norm_sub_rev]
  rw [hEq]
  exact ⟨e.summable_iff.mpr h.1,(e.tsum_eq S).le.trans h.2⟩

/-- A common-box analysis bound on both inputs controls the sum of the
smoothed bilinear forms with a single copy of the norm of the smoothing operator. -/
theorem smoothedBessel_pair {I E F H V : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : I → E → H) (B : I → F → V) (S : V →L[ℂ] H) (f : E) (g : F)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : ∑ i, ‖A i f‖^2 ≤ (C₁*‖f‖)^2) (hB : ∑ i, ‖B i g‖^2 ≤ (C₂*‖g‖)^2) :
    ‖∑ i, ⟪A i f,S (B i g)⟫_ℂ‖ ≤ ‖S‖*C₁*C₂*‖f‖*‖g‖ := by
  have hCS : ∑ i, ‖A i f‖*‖B i g‖ ≤ (C₁*‖f‖)*(C₂*‖g‖) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq (s := univ) (fun i => ‖A i f‖) (fun i => ‖B i g‖)).trans
      (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i, ‖⟪A i f,S (B i g)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖S‖*(‖A i f‖*‖B i g‖) := by
      refine sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans ?_
      calc
        _ ≤ ‖A i f‖ * (‖S‖*‖B i g‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hCS (norm_nonneg _)).trans_eq (by ring)

theorem smoothedBessel_add_errors {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    (actual smoothed : I → E) {B D : ℝ}
    (hSmoothed : ‖∑ i, smoothed i‖ ≤ B)
    (hError : ∀ i, ‖actual i-smoothed i‖ ≤ D) :
    ‖∑ i, actual i‖ ≤ B+Fintype.card I*D := by
  have hSum : (∑ i, actual i) = (∑ i, smoothed i)+(∑ i, (actual i-smoothed i)) := by
    rw [sum_sub_distrib,add_sub_cancel]
  rw [hSum]
  refine (norm_add_le _ _).trans (add_le_add hSmoothed ((norm_sum_le _ _).trans ?_))
  exact (sum_le_sum fun i _ => hError i).trans_eq (by simp)

/-- Abstract norm estimate for the smoothed modulation sum. Both copies of the
common-box analysis map use the same Bessel constant. -/
theorem smoothedBessel_operator {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : I → H →L[ℂ] H) (S : H →L[ℂ] H) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ f, (∑ i, ‖A i f‖^2) ≤ K*‖f‖^2) :
    ‖∑ i, (A i).adjoint ∘L S ∘L A i‖ ≤ K*‖S‖ := by
  let U : H →L[ℂ] H := ∑ i, (A i).adjoint ∘L S ∘L A i
  have hBound (f g : H) : ‖⟪f,U g⟫_ℂ‖ ≤ K*‖S‖*‖f‖*‖g‖ := by
    have h₁ (x : H) : (∑ i, ‖A i x‖^2) ≤ (Real.sqrt K*‖x‖)^2 := by
      rw [mul_pow,Real.sq_sqrt hK]
      exact hA x
    have h := smoothedBessel_pair (fun i f => A i f) (fun i g => A i g) S f g
      (Real.sqrt_nonneg K) (Real.sqrt_nonneg K) (h₁ f) (h₁ g)
    have he : ⟪f,U g⟫_ℂ = ∑ i, ⟪A i f,S (A i g)⟫_ℂ := by
      dsimp only [U]
      rw [ContinuousLinearMap.sum_apply,inner_sum]
      exact sum_congr rfl fun i _ => by simp [ContinuousLinearMap.adjoint_inner_right]
    rw [he]
    refine h.trans_eq ?_
    rw [show ‖S‖*Real.sqrt K*Real.sqrt K = ‖S‖*(Real.sqrt K)^2 by ring,Real.sq_sqrt hK,mul_comm ‖S‖ K]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖U g‖ ≤ K*‖S‖*‖g‖
  by_cases h : ‖U g‖ = 0
  · rw [h]
    positivity
  · have hSq := hBound (U g) g
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hSq
    have h' : ‖U g‖*‖U g‖ ≤ (K*‖S‖*‖g‖)*‖U g‖ := by
      calc
        _ = ‖U g‖^2 := (pow_two _).symm
        _ ≤ _ := hSq.trans_eq (by ring)
    exact le_of_mul_le_mul_right h' (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

set_option maxHeartbeats 1000000 in
/-- Replacing the kernel between each pair of modulations costs one copy of
the smoothing error per character. The smoothed sum uses the Bessel bound. -/
theorem auxBound_of_boxAnalysis {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π S₀ : H →L[ℂ] H) (M : I → H →L[ℂ] H)
    (hM : ∀ i, ‖M i‖ ≤ 1) {K D : ℝ} (hK : 0 ≤ K)
    (hError : ‖S₀-π.adjoint ∘L S₀ ∘L π‖ ≤ D)
    (hBessel : ∀ f, (∑ i, ‖π (M i f)‖^2) ≤ K*‖f‖^2) :
    ‖∑ i, (M i).adjoint ∘L S₀ ∘L M i‖ ≤ K*‖S₀‖+Fintype.card I*D := by
  let A (i : I) := π ∘L M i
  let U (i : I) := (M i).adjoint ∘L S₀ ∘L M i
  let V (i : I) := (A i).adjoint ∘L S₀ ∘L A i
  have hV : ‖∑ i, V i‖ ≤ K*‖S₀‖ := smoothedBessel_operator A S₀ hK hBessel
  have hD : 0 ≤ D := (norm_nonneg _).trans hError
  refine smoothedBessel_add_errors U V hV fun i => ?_
  let W := S₀-π.adjoint ∘L S₀ ∘L π
  have hEq : U i-V i = (M i).adjoint ∘L W ∘L M i := by
    ext x
    simp [U,V,A,W,ContinuousLinearMap.adjoint_comp,map_sub]
  rw [hEq]
  have ha : ‖(M i).adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map (M i)).trans_le (hM i)
  calc
    _ ≤ ‖(M i).adjoint‖*(‖W‖*‖M i‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1*(D*1) := mul_le_mul ha (mul_le_mul hError (hM i) (norm_nonneg _) hD) (by positivity) zero_le_one
    _ = _ := by simp

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem scaledRealPoint_latticeBoxPoint_bound {H : ℕ} {t : ℝ} (ht : 1 ≤ t)
    (a : M.Index → ℕ) (ha : letI := M.finiteIndex; a ∈ naturalCoordinateBox M.Index H) :
    letI := M.finiteIndex
    ‖(M.scaledRealPoint t (M.latticeBoxPoint a)).coord‖ ≤ (H : ℝ)/t := by
  letI := M.finiteIndex
  have ht₀ := zero_lt_one.trans_le ht
  rw [M.scaledRealPoint_coord]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (Nat.cast_nonneg _) ht₀.le)).mpr
  intro i
  change ‖0 + M.profileSpacing t i*((a i : ℤ) : ℝ)‖ ≤ _
  rw [zero_add,Int.cast_natCast,norm_mul,Real.norm_of_nonneg,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  · have ha' : (a i : ℝ) ≤ H := by exact_mod_cast (mem_naturalCoordinateBox.mp ha i).le
    rw [div_eq_inv_mul]
    exact mul_le_mul (M.profileSpacing_le ht i) ha' (Nat.cast_nonneg _) (inv_nonneg.mpr ht₀.le)
  · exact inv_nonneg.mpr (pow_nonneg ht₀.le _)

theorem sampledKernel_translation {B : ℝ} (hB : 1 ≤ B) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {L : ℝ≥0} (f : (M.Index → ℝ) → ℂ), LipschitzWith L f →
      (∀ x, B < ‖x‖ → f x = 0) → ∀ {t ε : ℝ}, 1 ≤ t → 0 ≤ ε → ε ≤ 1 →
      ∀ (a : M.Point ℤ) (side : Bool), ‖(M.scaledRealPoint t a).coord‖ ≤ ε →
        let k := fun z : M.Point ℤ => M.sampledProfile t f (fun _ => 1) z.coord
        let v := fun z : M.Point ℤ => ‖k (if side then a*z else z*a)-k z‖
        Summable v ∧ (∑' z, v z) ≤ C*L*ε := by
  letI := M.finiteIndex
  obtain ⟨C,hC,hTrans⟩ := M.sampledProfile_translation hB
  obtain ⟨D,hD,hWindow⟩ := M.profileTranslation_window B hB
  refine ⟨C,hC,?_⟩
  intro L f hf hSupp t ε ht hε hε₁ a side ha k v
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  let p := M.scaledRealPoint t a
  let w := ((t : ℂ)^M.homogeneousDimension)⁻¹
  let x (z : M.Index → ℤ) := (⟨meshNode (M.profileSpacing t) 0 z⟩ : M.Point ℝ)
  let V (z : M.Index → ℤ) := ‖w*(f (M.windowProduct side p (x z)).coord-f (x z).coord)‖
  have hEq (z : M.Index → ℤ) : v (e z) = V z := by
    have hScale (y : M.Point ℤ) : k y = w*f (M.scaledRealPoint t y).coord := by
      rw [M.scaledRealPoint_coord]
      simp [k,w,sampledProfile]
    have hx : M.scaledRealPoint t (e z) = x z := by
      ext i
      exact congrFun (M.scaledRealPoint_coord t (e z)) i
    have hProduct : M.scaledRealPoint t (if side then a*e z else e z*a) = M.windowProduct side p (x z) := by
      cases side <;> simp [windowProduct,map_mul,hx,p]
    change ‖k (if side then a*e z else e z*a)-k (e z)‖ = V z
    rw [hScale,hScale,hProduct,hx,← mul_sub]
  have hZero (z) (hz : z ∉ M.profileGrid D t) : V z = 0 := by
    have hN : D < ‖(x z).coord‖ := lt_of_not_ge fun h => hz
      ((M.mem_profileGrid (by linarith) (zero_lt_one.trans_le ht) z).mpr h)
    simp [V,hWindow f hSupp side p (x z) (ha.trans hε₁) hN]
  have hV : v ∘ e = V := funext hEq
  have hSum : Summable (v ∘ e) := by rw [hV]; exact summable_of_ne_finset_zero hZero
  refine ⟨e.summable_iff.mp hSum,?_⟩
  rw [← e.tsum_eq v]
  change (∑' z, (v ∘ e) z) ≤ _
  rw [hV]
  exact hTrans f hf hSupp ht hε hε₁ p side ha

def boundedOrderFrequencies {r : ℕ} [NeZero r] (Q : ℕ) : Finset (M.Index → ZMod r) :=
  letI := M.finiteIndex
  univ.filter (fun a => addOrderOf a ≤ Q)

set_option maxHeartbeats 1300000 in
theorem boundedOrderFrequencies_card_le {r : ℕ} [NeZero r] (Q : ℕ) :
    letI := M.finiteIndex
    (M.boundedOrderFrequencies (r := r) Q).card ≤ Q^(Fintype.card M.Index+1) := by
  letI := M.finiteIndex
  let F (q : ℕ) : Finset (M.Index → ZMod r) := univ.filter (fun a => addOrderOf a = q)
  have hEq : M.boundedOrderFrequencies (r := r) Q = (Icc 1 Q).biUnion F := by
    ext a
    simp only [boundedOrderFrequencies,mem_filter,mem_univ,true_and,mem_biUnion,F]
    constructor
    · intro h
      exact ⟨addOrderOf a,mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (addOrderOf_pos a),h⟩,rfl⟩
    · rintro ⟨q,hq,h⟩
      exact h.symm ▸ (mem_Icc.mp hq).2
  have hF (q : ℕ) (hq : q ∈ Icc 1 Q) : (F q).card ≤ q^Fintype.card M.Index := by
    by_cases hNonempty : (F q).Nonempty
    · obtain ⟨a,ha⟩ := hNonempty
      have haq : addOrderOf a = q := (mem_filter.mp ha).2
      have hQr : q ∣ r := haq ▸ coordinate_addOrderOf_dvd a
      letI : NeZero q := ⟨(Nat.succ_le_iff.mp (mem_Icc.mp hq).1).ne'⟩
      let e (b : M.Index → ZMod q) := liftFrequency r ∘ b
      have hSub : F q ⊆ univ.image e := by
        intro b hb
        obtain ⟨c,_,he⟩ := order_eq_liftFrequency hQr b (mem_filter.mp hb).2
        exact mem_image.mpr ⟨c,mem_univ _,he⟩
      refine (card_le_card hSub).trans (card_image_le.trans_eq ?_)
      simp [Fintype.card_fun,ZMod.card]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty,card_empty]
      exact Nat.zero_le _
  rw [hEq]
  refine (Finset.card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, Q^Fintype.card M.Index := by
      refine sum_le_sum fun q hq => (hF q hq).trans (Nat.pow_le_pow_left (mem_Icc.mp hq).2 _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp [pow_succ,Nat.mul_comm]

theorem sum_orderDelta_eq_boundedOrder {r : ℕ} [NeZero r] (Q : ℕ) (g : M.Point (ZMod r)) :
    letI := M.finiteIndex
    (∑ q ∈ Icc 1 Q, M.orderDelta q g) =
      ∑ a ∈ M.boundedOrderFrequencies Q, finiteCoordinateCharacter a g.coord := by
  letI := M.finiteIndex
  have he (q : ℕ) : M.orderDelta q g = ∑ a ∈ (M.boundedOrderFrequencies Q).filter
      (fun a => addOrderOf a = q), finiteCoordinateCharacter a g.coord ∨ Q < q := by
    by_cases hq : q ≤ Q
    · left
      unfold orderDelta orderKernel
      congr 1
      ext a
      simp only [boundedOrderFrequencies,mem_filter,mem_univ,true_and]
      exact ⟨fun he => ⟨he.symm ▸ hq,he⟩,And.right⟩
    · exact Or.inr (lt_of_not_ge hq)
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ a ∈ (M.boundedOrderFrequencies Q).filter
        (fun a => addOrderOf a = q), finiteCoordinateCharacter a g.coord := by
      exact sum_congr rfl fun q hq => (he q).resolve_right (not_lt_of_ge (mem_Icc.mp hq).2)
    _ = _ := sum_fiberwise_of_maps_to
      (fun a ha => mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (addOrderOf_pos a),(mem_filter.mp ha).2⟩) _

theorem sum_orderDelta_eq_modulation {r : ℕ} [NeZero r] (Q : ℕ)
    (hDiv : ∀ q ∈ Icc 1 Q, q ∣ r) (x y : M.Point ℤ) :
    letI := M.finiteIndex
    (∑ q ∈ Icc 1 Q, M.orderDelta q (M.reduceMod r (y*x⁻¹))) =
      ∑ a ∈ M.boundedOrderFrequencies (r := r) Q,
        M.latticeCoordinateCharacter a y*star (M.latticeCoordinateCharacter a x) := by
  letI := M.finiteIndex
  let F (a : M.Index → ZMod r) := M.latticeCoordinateCharacter a y*star (M.latticeCoordinateCharacter a x)
  have hEq (q) (hq : q ∈ Icc 1 Q) : M.orderDelta q (M.reduceMod r (y*x⁻¹)) =
      ∑ a ∈ (M.boundedOrderFrequencies (r := r) Q).filter (fun a => addOrderOf a = q), F a := by
    rw [map_mul,map_inv,← M.orderPairKernel_eq_delta q (hDiv q hq)]
    unfold orderPairKernel orderKernel
    refine sum_congr ?_ fun a _ => ?_
    · ext a
      simp only [boundedOrderFrequencies,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.symm ▸ (mem_Icc.mp hq).2,h⟩,And.right⟩
    · simp only [F,latticeCoordinateCharacter,sub_eq_add_neg,finiteCoordinateCharacter_add,coordinateCharacter_neg]
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ a ∈ (M.boundedOrderFrequencies (r := r) Q).filter (fun a => addOrderOf a = q), F a :=
      sum_congr rfl hEq
    _ = _ := sum_fiberwise_of_maps_to
      (fun a ha => mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (addOrderOf_pos a),(mem_filter.mp ha).2⟩) _

theorem latticeCoordinateCharacter_neg_frequency {r : ℕ} [NeZero r] (a : M.Index → ZMod r)
    (x : M.Point ℤ) : M.latticeCoordinateCharacter (-a) x = star (M.latticeCoordinateCharacter a x) := by
  letI := M.finiteIndex
  unfold latticeCoordinateCharacter
  rw [← coordinateCharacter_neg]
  unfold finiteCoordinateCharacter
  exact prod_congr rfl fun i _ => by rw [Pi.neg_apply,Pi.neg_apply,neg_mul,mul_neg]

theorem kernelPair_orderDelta {r : ℕ} [NeZero r] (Q : ℕ)
    (hDiv : ∀ q ∈ Icc 1 Q, q ∣ r) (X Y : Finset (M.Point ℤ)) (k f g : M.Point ℤ → ℂ) :
    kernelPair X Y (fun a => k a*(∑ q ∈ Icc 1 Q, M.orderDelta q (M.reduceMod r a))) f g =
      ∑ b ∈ M.boundedOrderFrequencies (r := r) Q,
        kernelPair X Y k (fun x => M.latticeCoordinateCharacter b x*f x)
          (fun y => M.latticeCoordinateCharacter b y*g y) := by
  unfold kernelPair
  let T (x y : M.Point ℤ) (b : M.Index → ZMod r) :=
    star (f x)*(k (y*x⁻¹)*(M.latticeCoordinateCharacter b y*star (M.latticeCoordinateCharacter b x)))*g y
  let B := M.boundedOrderFrequencies (r := r) Q
  calc
    _ = ∑ x ∈ X, ∑ b ∈ B, ∑ y ∈ Y, T x y b := by
      simp only [M.sum_orderDelta_eq_modulation Q hDiv,mul_sum,sum_mul]
      exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ b ∈ B, ∑ x ∈ X, ∑ y ∈ Y, T x y b := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [star_mul]
      dsimp [T]
      ring

set_option maxHeartbeats 1000000 in
theorem sampledPositiveProfile_l1 {B : ℝ} (hB : 0 ≤ B)
    (f : (M.Index → ℝ) → ℝ) {L : ℝ≥0}
    (hl : letI := M.finiteIndex; LipschitzWith L f)
    (hs : letI := M.finiteIndex; ∀ x, B < ‖x‖ → f x = 0)
    (hn : ∀ x, 0 ≤ f x) (hm : letI := M.finiteIndex; (∫ x, f x) = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    letI := M.finiteIndex
    let k := M.sampledProfile t (fun x => (f x : ℂ)) (fun _ => 1)
    Summable (fun z => ‖k z‖) ∧
      (∑' z, ‖k z‖) ≤ 1+(L : ℝ)/t*(2*(B+1))^Fintype.card M.Index := by
  letI := M.finiteIndex
  intro k
  have ht₀ := zero_lt_one.trans_le ht
  have hPos (i : M.Index) : 0 < M.profileSpacing t i := inv_pos.mpr (pow_pos ht₀ _)
  let g (x : M.Index → ℝ) : ℂ := f x
  have hLg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,show g x-g y = ((f x-f y : ℝ) : ℂ) by simp [g],Complex.norm_real]
    exact hl.norm_sub_le x y
  have hSup (x : M.Index → ℝ) (hx : ∃ i, B < |x i|) : g x = 0 := by
    obtain ⟨i,hi⟩ := hx
    suffices f x = 0 by simp [g,this]
    exact hs x (hi.trans_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i))
  have hInt : (∫ x, g x) = 1 := by
    rw [show (∫ x, g x) = ↑(∫ x, f x) from integral_complex_ofReal,hm,Complex.ofReal_one]
  let S := meshIndices (M.profileSpacing t) 0 B
  have hErr : ‖(1 : ℂ)-∑ z ∈ S, k z‖ ≤ (L : ℝ)*t⁻¹*(2*(B+1))^Fintype.card M.Index := by
    have h := M.sampledProfile_mass hLg hB hSup ht
    rwa [hInt] at h
  have hOut (z) (hz : z ∉ S) : ‖k z‖ = 0 := by
    have hSupport : ∃ i, B < |meshNode (M.profileSpacing t) 0 z i| := by
      by_contra! hh
      apply hz
      apply (mem_meshIndices hPos).mpr
      intro i
      have h := abs_le.mp (hh i)
      exact ⟨by linarith [h.1],h.2⟩
    change ‖((t : ℂ)^M.homogeneousDimension)⁻¹*g (meshNode (M.profileSpacing t) 0 z)*1‖ = 0
    simp [hSup _ hSupport]
  have hNorm (z) : k z = (‖k z‖ : ℂ) := by
    let x := meshNode (M.profileSpacing t) 0 z
    let b := t^M.homogeneousDimension
    have he : k z = (((b⁻¹*f x : ℝ)) : ℂ) := by
      simp only [k,sampledProfile,mul_one,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,b,x]
    rw [he,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (by positivity) (hn _))]
  refine ⟨summable_of_ne_finset_zero hOut,?_⟩
  rw [tsum_eq_sum hOut]
  have hSum : ‖∑ z ∈ S, k z‖ = ∑ z ∈ S, ‖k z‖ := by
    have hCast : (∑ z ∈ S, k z) = ((∑ z ∈ S, ‖k z‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun z _ => hNorm z
    rw [hCast,Complex.norm_real]
    exact Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
  rw [← hSum]
  have hTri := norm_add_le (1 : ℂ) ((∑ z ∈ S, k z)-1)
  rw [show (1 : ℂ)+((∑ z ∈ S, k z)-1) = ∑ z ∈ S, k z by ring,
    norm_one,norm_sub_rev] at hTri
  exact (hTri.trans (add_le_add le_rfl hErr)).trans_eq (by rw [div_eq_mul_inv])

def finiteBoxAnalysis {I : Type*} {r : ℕ} [NeZero r] (Q : ℕ) (freq : I → M.Index → ZMod r)
    (out : Finset (M.Point ℤ)) (f : M.Point ℤ → ℂ) (i : I) : EuclideanSpace ℂ out :=
  letI := M.finiteIndex
  let n := Fintype.card M.Index
  let H := Q^(n+6)
  let U := naturalCoordinateBox M.Index H
  let μ := ((H : ℝ)^n)⁻¹
  WithLp.toLp 2 fun g => ∑ a ∈ U, (μ : ℂ)*
    star (M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint a*g.val))*f (M.latticeBoxPoint a*g.val)

theorem finiteBoxAnalysis_energy {I : Type*} [Fintype I] {r Q : ℕ} [NeZero r] (hQ : 2 ≤ Q)
    (freq : I → M.Index → ZMod r) (hfreq : Function.Injective freq) (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q)
    {C : ℝ} (hC : 0 ≤ C) (out support : Finset (M.Point ℤ)) (f : M.Point ℤ → ℂ)
    (hf : ∀ g ∉ support, f g = 0) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    (Fintype.card I : ℝ) ≤ C*(Q : ℝ)^(n+1) →
    (∑ i, ‖M.finiteBoxAnalysis Q freq out f i‖^2) ≤
      (1+4*n*C)*(∑ g ∈ support, ‖f g‖^2) := by
  letI := M.finiteIndex
  intro n hCount
  let H := Q^(n+6)
  let μ := ((H : ℝ)^n)⁻¹
  let J (g : M.Point ℤ) := ∑ i, ‖∑ a ∈ naturalCoordinateBox M.Index H, (μ : ℂ)*
      star (M.latticeCoordinateCharacter (freq i) (M.latticeBoxPoint a*g))*f (M.latticeBoxPoint a*g)‖^2
  have hEq : (∑ g : out, J g.val) = ∑ g ∈ out, J g :=
    (Finset.sum_subtype out (fun _ => Iff.rfl) J).symm
  simp only [EuclideanSpace.norm_sq_eq,finiteBoxAnalysis,WithLp.ofLp_toLp]
  rw [sum_comm]
  change (∑ g : out, J g.val) ≤ _
  rw [hEq]
  exact M.boxBessel_finput hQ freq hfreq hOrder hC out support f hf hCount

set_option maxHeartbeats 1000000 in
/-- The smoothed modulation sum is bounded uniformly over both finite output
windows and both finite input supports. -/
theorem finiteBoxAnalysis_smoothed_pair {I : Type*} [Fintype I] {r Q : ℕ} [NeZero r] (hQ : 2 ≤ Q)
    (freq : I → M.Index → ZMod r) (hfreq : Function.Injective freq) (hOrder : ∀ i, addOrderOf (freq i) ≤ 2*Q)
    {C : ℝ} (hC : 0 ≤ C) (outX outY supportX supportY : Finset (M.Point ℤ))
    (S : EuclideanSpace ℂ outY →L[ℂ] EuclideanSpace ℂ outX)
    (f g : M.Point ℤ → ℂ) (hf : ∀ x ∉ supportX, f x = 0) (hg : ∀ y ∉ supportY, g y = 0) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    (Fintype.card I : ℝ) ≤ C*(Q : ℝ)^(n+1) →
      ‖∑ i, ⟪M.finiteBoxAnalysis Q freq outX f i,S (M.finiteBoxAnalysis Q freq outY g i)⟫_ℂ‖ ≤
        ‖S‖*(1+4*n*C)*Real.sqrt (∑ x ∈ supportX, ‖f x‖^2)*Real.sqrt (∑ y ∈ supportY, ‖g y‖^2) := by
  letI := M.finiteIndex
  intro n hCount
  let K : ℝ := 1+4*n*C
  let SX : ℝ := ∑ x ∈ supportX, ‖f x‖^2
  let SY : ℝ := ∑ y ∈ supportY, ‖g y‖^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hSX : 0 ≤ SX := sum_nonneg fun _ _ => sq_nonneg _
  have hSY : 0 ≤ SY := sum_nonneg fun _ _ => sq_nonneg _
  let a (i : I) := M.finiteBoxAnalysis Q freq outX f i
  let b (i : I) := M.finiteBoxAnalysis Q freq outY g i
  have hA : ∑ i, ‖a i‖^2 ≤ K*SX := M.finiteBoxAnalysis_energy hQ freq hfreq hOrder hC outX supportX f hf hCount
  have hB : ∑ i, ‖b i‖^2 ≤ K*SY := M.finiteBoxAnalysis_energy hQ freq hfreq hOrder hC outY supportY g hg hCount
  have hCS : ∑ i, ‖a i‖*‖b i‖ ≤ K*Real.sqrt SX*Real.sqrt SY := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    calc
      _ ≤ (K*SX)*(K*SY) :=
        (sum_mul_sq_le_sq_mul_sq (s := univ) (fun i => ‖a i‖) (fun i => ‖b i‖)).trans
          (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hSX,Real.sq_sqrt hSY]; ring
  change ‖∑ i, ⟪a i,S (b i)⟫_ℂ‖ ≤ ‖S‖*K*Real.sqrt SX*Real.sqrt SY
  calc
    _ ≤ ∑ i, ‖⟪a i,S (b i)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ‖S‖*(∑ i, ‖a i‖*‖b i‖) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCS (norm_nonneg _)).trans_eq (by ring)

def latticeBoxEmbedding : (M.Index → ℕ) ↪ M.Point ℤ where
  toFun := M.latticeBoxPoint
  inj' a b h := funext fun i => Int.ofNat_inj.mp (congrArg (fun x => x.coord i) h)

def latticeBox (H : ℕ) : Finset (M.Point ℤ) :=
  letI := M.finiteIndex
  (naturalCoordinateBox M.Index H).map M.latticeBoxEmbedding

def latticeBoxWeight (H : ℕ) : ℝ :=
  letI := M.finiteIndex
  ((H : ℝ)^Fintype.card M.Index)⁻¹

theorem latticeBoxWeight_sum {H : ℕ} (hH : 0 < H) :
    (∑ _a ∈ M.latticeBox H, M.latticeBoxWeight H) = 1 := by
  letI := M.finiteIndex
  rw [sum_const,nsmul_eq_mul,latticeBox,card_map,card_naturalCoordinateBox,latticeBoxWeight,Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hH.ne'))

theorem finiteBoxAnalysis_modulated {r : ℕ} [NeZero r] (Q : ℕ) (a : M.Index → ZMod r)
    (X : Finset (M.Point ℤ)) (f : M.Point ℤ → ℂ) :
    letI := M.finiteIndex
    let H := Q^(Fintype.card M.Index+6)
    WithLp.toLp 2 (fun x : X => boxAverage (M.latticeBox H) (fun _ => M.latticeBoxWeight H)
      (fun y => M.latticeCoordinateCharacter a y*f y) x.val) =
      M.finiteBoxAnalysis Q (fun _ : Unit => -a) X f () := by
  letI := M.finiteIndex
  intro H
  apply WithLp.ofLp_injective
  funext x
  simp only [WithLp.ofLp_toLp,boxAverage,latticeBox,sum_map,finiteBoxAnalysis,latticeBoxWeight,
    M.latticeCoordinateCharacter_neg_frequency,star_star]
  refine sum_congr rfl fun z _ => ?_
  change _*(_*_) = _
  rw [mul_assoc]
  rfl

set_option maxHeartbeats 1700000 in
theorem auxBound_box {r Q : ℕ} [NeZero r] (hQ : 2 ≤ Q) (hDiv : ∀ q ∈ Icc 1 Q, q ∣ r)
    (k : M.Point ℤ → ℂ) {A D : ℝ} (hA : Summable (fun a => ‖k a‖) ∧ (∑' a, ‖k a‖) ≤ A)
    (X Y : Finset (M.Point ℤ)) (f g : M.Point ℤ → ℂ) (hf : ∀ x ∉ X, f x = 0) (hg : ∀ y ∉ Y, g y = 0) :
    letI := M.finiteIndex
    let n := Fintype.card M.Index
    let H := Q^(n+6)
    let U := M.latticeBox H
    let p := fun _ : M.Point ℤ => M.latticeBoxWeight H
    let δ := fun a => smoothedBoxKernel U p k a-k a
    Summable (fun a => ‖δ a‖) ∧ (∑' a, ‖δ a‖) ≤ D →
    ‖kernelPair X Y (fun a => k a*(∑ q ∈ Icc 1 Q, M.orderDelta q (M.reduceMod r a))) f g‖ ≤
      ((1+4*(n : ℝ))*A+(Q : ℝ)^(n+1)*D)*
        ‖WithLp.toLp 2 (fun x : X => f x.val)‖*‖WithLp.toLp 2 (fun y : Y => g y.val)‖ := by
  letI := M.finiteIndex
  intro n H U p δ hD
  let B := M.boundedOrderFrequencies (r := r) Q
  let χ (i : B) := M.latticeCoordinateCharacter i.val
  let F (i : B) (x : M.Point ℤ) := χ i x*f x
  let G (i : B) (y : M.Point ℤ) := χ i y*g y
  let X' := boxReach U X
  let Y' := boxReach U Y
  let J := kernelPairSupport X' Y'
  let k' (a : M.Point ℤ) := if a ∈ J then k a else 0
  let S := finiteRestrictionSample X' Y' J k'
  let mX := ‖WithLp.toLp 2 (fun x : X => f x.val)‖
  let mY := ‖WithLp.toLp 2 (fun y : Y => g y.val)‖
  have hS : ‖S‖ ≤ A := by
    refine (finiteRestrictionSample_norm_le X' Y' J k').trans ?_
    have hK : (∑ a ∈ J, ‖k' a‖) = ∑ a ∈ J, ‖k a‖ := sum_congr rfl fun a ha => by
      rw [show k' a = k a from if_pos ha]
    rw [hK]
    exact (hA.1.sum_le_tsum J fun a _ => norm_nonneg _).trans hA.2
  have hCount : (Fintype.card B : ℝ) ≤ (Q : ℝ)^(n+1) := by
    rw [Fintype.card_coe]
    exact_mod_cast M.boundedOrderFrequencies_card_le (r := r) Q
  let freq (i : B) := -i.val
  have hFreq : Function.Injective freq := fun i j h => Subtype.ext (neg_injective h)
  have hOrder (i : B) : addOrderOf (freq i) ≤ 2*Q := by
    rw [show freq i = -i.val from rfl,addOrderOf_neg]
    exact ((mem_filter.mp i.property).2).trans (by omega)
  have hBX (i : B) : WithLp.toLp 2 (fun x : X' => boxAverage U p (F i) x.val) =
      M.finiteBoxAnalysis Q freq X' f i := M.finiteBoxAnalysis_modulated Q i.val X' f
  have hBY (i : B) : WithLp.toLp 2 (fun y : Y' => boxAverage U p (G i) y.val) =
      M.finiteBoxAnalysis Q freq Y' g i := M.finiteBoxAnalysis_modulated Q i.val Y' g
  have hPair (i : B) : kernelPair X Y (smoothedBoxKernel U p k) (F i) (G i) =
      ⟪M.finiteBoxAnalysis Q freq X' f i,S (M.finiteBoxAnalysis Q freq Y' g i)⟫_ℂ := by
    rw [← kernelPair_boxAverage U X Y p k (F i) (G i)
      (fun x hx => by simp [F,hf x hx]) (fun y hy => by simp [G,hg y hy]),← hBX,← hBY]
    rw [finiteRestrictionSample_inner X' Y' J k' (fun a ha => if_neg ha),kernelPair_truncate]
  have hNormX : Real.sqrt (∑ x ∈ X, ‖f x‖^2) = mX := by
    rw [Finset.sum_subtype X (fun _ => Iff.rfl),← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun x : X => f x.val)]
    exact Real.sqrt_sq (norm_nonneg _)
  have hNormY : Real.sqrt (∑ y ∈ Y, ‖g y‖^2) = mY := by
    rw [Finset.sum_subtype Y (fun _ => Iff.rfl),← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun y : Y => g y.val)]
    exact Real.sqrt_sq (norm_nonneg _)
  let V (i : B) := kernelPair X Y (smoothedBoxKernel U p k) (F i) (G i)
  have hV : ‖∑ i, V i‖ ≤ ((1+4*(n : ℝ))*A)*mX*mY := by
    simp only [V,hPair]
    have h := M.finiteBoxAnalysis_smoothed_pair hQ freq hFreq hOrder (C := 1) zero_le_one X' Y' X Y S f g hf hg
      (by rw [one_mul]; exact hCount)
    rw [hNormX,hNormY,mul_one] at h
    refine h.trans ?_
    rw [mul_comm ‖S‖]
    gcongr
  let W (i : B) := kernelPair X Y k (F i) (G i)
  have hErr (i : B) : ‖W i-V i‖ ≤ D*mX*mY := by
    have hX : ‖WithLp.toLp 2 (fun x : X => F i x.val)‖ = mX := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      rw [EuclideanSpace.norm_sq_eq,show mX^2 = ∑ x : X, ‖f x.val‖^2 from EuclideanSpace.norm_sq_eq _]
      exact sum_congr rfl fun x _ => by simp [F,χ,norm_mul,M.norm_latticeCoordinateCharacter]
    have hY : ‖WithLp.toLp 2 (fun y : Y => G i y.val)‖ = mY := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      rw [EuclideanSpace.norm_sq_eq,show mY^2 = ∑ y : Y, ‖g y.val‖^2 from EuclideanSpace.norm_sq_eq _]
      exact sum_congr rfl fun y _ => by simp [G,χ,norm_mul,M.norm_latticeCoordinateCharacter]
    change ‖W i-V i‖ ≤ _
    rw [norm_sub_rev,show V i-W i = kernelPair X Y δ (F i) (G i) from kernelPair_sub _ _ _ _ _ _]
    have h := kernelPair_bound_tsum X Y δ (F i) (G i) hD.1
    rw [hX,hY] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD.2 (norm_nonneg _)) (norm_nonneg _))
  have hD₀ : 0 ≤ D := (tsum_nonneg fun _ => norm_nonneg _).trans hD.2
  rw [M.kernelPair_orderDelta Q hDiv,Finset.sum_subtype B (fun _ => Iff.rfl)]
  change ‖∑ i, W i‖ ≤ _
  refine (smoothedBessel_add_errors W V hV hErr).trans ?_
  have hE := mul_le_mul_of_nonneg_right hCount (show 0 ≤ D*mX*mY by positivity)
  have hPlus := add_le_add_left hE (((1+4*(n : ℝ))*A)*mX*mY)
  convert hPlus using 1 <;> ring

set_option maxHeartbeats 2400000 in
/-- The auxiliary smoothing operators have uniform bounds on all finite
compressions once the lattice scale dominates a fixed power of the cutoff. -/
theorem auxBound {B : ℝ} (hB : 1 ≤ B) (ρ : (M.Index → ℝ) → ℝ) {L : ℝ≥0}
    (hL : letI := M.finiteIndex; LipschitzWith L ρ)
    (hS : letI := M.finiteIndex; ∀ x, B < ‖x‖ → ρ x = 0)
    (hP : ∀ x, 0 ≤ ρ x) (hInt : letI := M.finiteIndex; (∫ x, ρ x) = 1) :
    letI := M.finiteIndex
    ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ {r Q : ℕ} [NeZero r], 2 ≤ Q →
      (∀ q ∈ Icc 1 Q, q ∣ r) → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      ∀ (X Y : Finset (M.Point ℤ)) (f g : M.Point ℤ → ℂ),
        (∀ x ∉ X, f x = 0) → (∀ y ∉ Y, g y = 0) →
        let k := fun a : M.Point ℤ => M.sampledProfile t (fun x => (M.dilatedProfile Q ρ x : ℂ)) (fun _ => 1) a.coord
        let N := ‖WithLp.toLp 2 (fun x : X => f x.val)‖*‖WithLp.toLp 2 (fun y : Y => g y.val)‖
        ‖kernelPair X Y k f g‖ ≤ 2*N ∧
        ‖kernelPair X Y (fun a => k a*(∑ q ∈ Icc 1 Q, M.orderDelta q (M.reduceMod r a))) f g‖ ≤
          (3+8*(Fintype.card M.Index : ℝ))*N := by
  letI := M.finiteIndex
  obtain ⟨C₁,hC₁,hTranslation⟩ := M.sampledKernel_translation hB
  let n := Fintype.card M.Index
  let l := M.homogeneousDimension+d
  let A := (2*(B+1))^n
  let C : ℝ := 1+A*L+2*C₁*L
  let p := l+(n+6)+(n+1)
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hAL : 0 ≤ A*(L : ℝ) := mul_nonneg hA₀ L.property
  have hCL : 0 ≤ 2*C₁*(L : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hC₁) L.property
  have hC : 1 ≤ C := (le_add_of_nonneg_right hAL).trans (le_add_of_nonneg_right hCL)
  refine ⟨C,hC,p,?_⟩
  intro r Q _ hQ hDiv t ht X Y f g hf hg k N
  let q : ℝ≥0 := Q
  have hqR : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ (q : ℝ)
    exact hqR
  let H := Q^(n+6)
  let U := M.latticeBox H
  let b := fun _ : M.Point ℤ => M.latticeBoxWeight H
  have hH : 0 < H := pow_pos (by omega) _
  have hHt : (H : ℝ) ≤ t := by
    have hle : (H : ℝ) ≤ (Q : ℝ)^p := by
      dsimp only [H]
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ hqR (by dsimp only [p]; omega)
    exact hle.trans ((le_mul_of_one_le_left (by positivity) hC).trans ht)
  have ht₁ : 1 ≤ t := (by exact_mod_cast hH : (1 : ℝ) ≤ H).trans hHt
  have ht₀ := zero_lt_one.trans_le ht₁
  let Lq : ℝ≥0 := q^M.homogeneousDimension*(L*q^d)
  let F := M.dilatedProfile (Q : ℝ) ρ
  let Fc (x : M.Index → ℝ) : ℂ := F x
  have hLq : (Lq : ℝ) = (L : ℝ)*(Q : ℝ)^l := by
    simp only [Lq,q,l,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
    ring
  have hLip : LipschitzWith Lq F := M.dilatedProfile_lipschitz q hq ρ hL
  have hF : ∀ x, B < ‖x‖ → F x = 0 := M.dilatedProfile_zero_outside hqR (by linarith) ρ hS
  have hIntF : (∫ x, F x) = 1 :=
    (M.integral_dilatedProfile (zero_lt_one.trans_le hqR) ρ hL.continuous.measurable).trans hInt
  have hFc : LipschitzWith Lq Fc := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,show Fc x-Fc y = ((F x-F y : ℝ) : ℂ) by exact (Complex.ofReal_sub _ _).symm,Complex.norm_real]
    exact hLip.norm_sub_le x y
  have hA_le : A*L ≤ C := by dsimp only [C]; linarith only [hCL]
  have hM : (Lq : ℝ)/t*A ≤ 1 := by
    have hh : A*(Lq : ℝ) ≤ t := by
      rw [hLq,← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hA_le (by positivity)).trans ?_
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hqR (by dsimp only [p]; omega)) (by linarith)).trans ht
    rwa [show (Lq : ℝ)/t*A = (A*Lq)/t by ring,div_le_one ht₀]
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  have hK : Summable (fun a => ‖k a‖) ∧ (∑' a, ‖k a‖) ≤ 2 := by
    have h := M.sampledPositiveProfile_l1 (by linarith : 0 ≤ B) F hLip hF
      (fun x => mul_nonneg (pow_nonneg (by linarith) _) (hP _)) hIntF ht₁
    refine ⟨e.summable_iff.mp h.1,?_⟩
    rw [← e.tsum_eq (fun a => ‖k a‖)]
    exact h.2.trans (by dsimp only [A] at hM; linarith)
  let ε : ℝ := (H : ℝ)/t
  have hε₀ : 0 ≤ ε := by positivity
  have hε₁ : ε ≤ 1 := (div_le_one ht₀).mpr hHt
  have hTranslate (a : M.Point ℤ) (ha : a ∈ U) (side : Bool) :
      Summable (fun x => ‖k (if side then a*x else x*a)-k x‖) ∧
      (∑' x, ‖k (if side then a*x else x*a)-k x‖) ≤ C₁*Lq*ε := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    exact hTranslation Fc hFc (fun x hx => by simp [Fc,hF x hx]) ht₁ hε₀ hε₁ _ side
      (M.scaledRealPoint_latticeBoxPoint_bound ht₁ z hz)
  have hErr := smoothedBoxKernel_error U b k (fun _ _ => by dsimp [b,latticeBoxWeight]; positivity)
    (M.latticeBoxWeight_sum hH) (fun a ha => leftInverseTranslation_l1 a k (hTranslate a ha true))
      (fun a ha => hTranslate a ha false)
  have hE : (Q : ℝ)^(n+1)*(C₁*(Lq : ℝ)*ε+C₁*Lq*ε) ≤ 1 := by
    have hTop : 2*C₁*(L : ℝ) ≤ C := by dsimp only [C]; linarith only [hAL]
    have he : (Q : ℝ)^(n+1)*(C₁*(Lq : ℝ)*ε+C₁*Lq*ε) = (2*C₁*L*(Q : ℝ)^p)/t := by
      rw [hLq]
      have hCast : (H : ℝ) = (Q : ℝ)^(n+6) := by dsimp only [H]; rw [Nat.cast_pow]
      dsimp only [ε]
      rw [hCast]
      simp only [p,pow_add]
      ring
    rw [he,div_le_one ht₀]
    exact (mul_le_mul_of_nonneg_right hTop (by positivity)).trans ht
  constructor
  · have h := kernelPair_bound_tsum X Y k f g hK.1
    exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK.2 (norm_nonneg _)) (norm_nonneg _))).trans_eq (by dsimp [N]; ring)
  · have h := M.auxBound_box hQ hDiv k hK X Y f g hf hg hErr
    have hC' := add_le_add (le_refl ((1+4*(n : ℝ))*2)) hE
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_)
    dsimp [N,n]
    ring

end GradedModel
end NilpotentActions
end
