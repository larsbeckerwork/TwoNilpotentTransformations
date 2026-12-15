module

public import Nilpotent.Arithmetic.Denominators
public import Nilpotent.Groups.Coordinates

/-!
# Polynomial differences
-/

@[expose] public section

noncomputable section
namespace NilpotentActions

structure SignedLetter (n : ℕ) where
  index : Fin n
  yAxis : Bool
  positive : Bool
  deriving DecidableEq

namespace SignedLetter

def reindex {m n : ℕ} (f : Fin m → Fin n) (x : SignedLetter m) : SignedLetter n :=
  ⟨f x.index,x.yAxis,x.positive⟩

def invert {n : ℕ} (x : SignedLetter n) : SignedLetter n :=
  {x with positive := !x.positive}

def value {n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (t : Fin n → T) (x : SignedLetter n) : G :=
  let a := if x.yAxis then Y (t x.index) else X (t x.index)
  if x.positive then a else a⁻¹

theorem value_reindex {m n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (f : Fin m → Fin n)
    (t : Fin n → T) (x : SignedLetter m) : value X Y t (reindex f x) = value X Y (t ∘ f) x := rfl

theorem value_invert {n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (t : Fin n → T) (x : SignedLetter n) :
    value X Y t x.invert = (value X Y t x)⁻¹ := by
  rcases x with ⟨i,y,p⟩
  cases p <;> simp [value,invert]

end SignedLetter

def signedWordValue {n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (t : Fin n → T)
    (w : List (SignedLetter n)) : G := (w.map (SignedLetter.value X Y t)).prod

def invertSignedWord {n : ℕ} (w : List (SignedLetter n)) : List (SignedLetter n) :=
  w.reverse.map SignedLetter.invert

theorem signedWordValue_append {n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (t : Fin n → T)
    (u v : List (SignedLetter n)) : signedWordValue X Y t (u++v) = signedWordValue X Y t u*signedWordValue X Y t v := by
  simp [signedWordValue,List.prod_append]

theorem signedWordValue_invert {n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (t : Fin n → T)
    (w : List (SignedLetter n)) : signedWordValue X Y t (invertSignedWord w) = (signedWordValue X Y t w)⁻¹ := by
  induction w with
  | nil => simp [invertSignedWord,signedWordValue]
  | cons a w ih =>
    rw [show invertSignedWord (a::w) = invertSignedWord w ++ [a.invert] by simp [invertSignedWord],
      signedWordValue_append, ih]
    simp [signedWordValue,SignedLetter.value_invert,mul_inv_rev]

theorem signedWordValue_reindex {m n : ℕ} {G T : Type*} [Group G] (X Y : T → G) (f : Fin m → Fin n)
    (t : Fin n → T) (w : List (SignedLetter m)) :
    signedWordValue X Y t (w.map (SignedLetter.reindex f)) = signedWordValue X Y (t ∘ f) w := by
  simp [signedWordValue,List.map_map, Function.comp_def, SignedLetter.value_reindex]

namespace GradedModel

def BracketTree.signedWord : (tree : BracketTree) → List (SignedLetter tree.leaves)
  | .x => [⟨⟨0,Nat.zero_lt_one⟩,false,true⟩]
  | .y => [⟨⟨0,Nat.zero_lt_one⟩,true,true⟩]
  | .bracket a b =>
    let u := a.signedWord.map (SignedLetter.reindex (Fin.castAdd b.leaves))
    let v := b.signedWord.map (SignedLetter.reindex (Fin.natAdd a.leaves))
    u ++ v ++ invertSignedWord u ++ invertSignedWord v

theorem BracketTree.signedWord_evaluate {P T : Type*} [Group P] (X Y : T → P)
    (tree : BracketTree) (t : Fin tree.leaves → T) : signedWordValue X Y t tree.signedWord = tree.evaluate X Y t := by
  induction tree with
  | x => simp [BracketTree.signedWord,BracketTree.evaluate,signedWordValue,SignedLetter.value]
  | y => simp [BracketTree.signedWord,BracketTree.evaluate,signedWordValue,SignedLetter.value]
  | bracket a b iha ihb =>
    let t' : Fin (a.leaves+b.leaves) → T := t
    let u := a.signedWord.map (SignedLetter.reindex (Fin.castAdd b.leaves))
    let v := b.signedWord.map (SignedLetter.reindex (Fin.natAdd a.leaves))
    have hu : signedWordValue X Y t' u = a.evaluate X Y (t' ∘ Fin.castAdd b.leaves) :=
      (signedWordValue_reindex X Y _ t' _).trans (iha _)
    have hv : signedWordValue X Y t' v = b.evaluate X Y (t' ∘ Fin.natAdd a.leaves) :=
      (signedWordValue_reindex X Y _ t' _).trans (ihb _)
    change signedWordValue X Y t' (u++v++invertSignedWord u++invertSignedWord v) = _
    rw [signedWordValue_append, signedWordValue_append, signedWordValue_append,
      signedWordValue_invert, signedWordValue_invert, hu, hv]
    rfl

example : (BracketTree.bracket .x (.bracket .x .y)).signedWord.length = 10 := by decide

open scoped Classical in
theorem bracketLeading {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.BracketLaws] (i : M.Index) :
    ∃ (tree : BracketTree) (m : ℤ), tree.leaves = M.weight i ∧ m ≠ 0 ∧
      ∀ (r : Fin tree.leaves → ℤ) (j : M.Index), M.weight j ≤ M.weight i →
        (signedWordValue (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex) r tree.signedWord).coord j =
          if j = i then m*∏ k, r k else 0 := by
  classical
  obtain ⟨tree,m,ht,hm,hw⟩ := BracketLaws.witness (M := M) i
  refine ⟨tree,m,ht,hm,?_⟩
  intro r j hj
  rw [tree.signedWord_evaluate]
  let φ := MvPolynomial.eval r
  have he := congrArg (fun a : M.Point ℤ => a.coord j)
    (M.map_bracketValue φ tree (MvPolynomial.X : Fin tree.leaves → MvPolynomial (Fin tree.leaves) ℤ))
  have hφ : φ ∘ (MvPolynomial.X : Fin tree.leaves → MvPolynomial (Fin tree.leaves) ℤ) = r := by
    funext k
    simp [φ]
  rw [hφ] at he
  change φ ((M.bracketValue tree (MvPolynomial.X : Fin tree.leaves → MvPolynomial (Fin tree.leaves) ℤ)).coord j) =
    (M.bracketValue tree r).coord j at he
  change (M.bracketValue tree r).coord j = _
  rw [← he,hw j hj]
  by_cases h : j = i <;> simp [h,φ]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem distanceToInteger_sub_le (x y : ℝ) : distanceToInteger x - distanceToInteger y ≤ |x-y| := by
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ |x-(round y : ℝ)| := round_le _ _
    _ ≤ _ := by
      rw [show x-(round y : ℝ) = (x-y)+(y-(round y : ℝ)) by ring]
      exact abs_add_le _ _

theorem continuous_distanceToInteger : Continuous distanceToInteger := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  constructor
  · have h := distanceToInteger_sub_le y x
    rw [abs_sub_comm] at h
    linarith
  · exact distanceToInteger_sub_le x y

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

def heightCandidate (t : ℝ) (θ : M.Index → ℝ) (q : ℕ) : ℝ :=
  letI := M.finiteIndex
  max (q : ℝ) (univ.sup' ⟨M.xIndex,mem_univ _⟩
    (fun i => t^(M.weight i)*distanceToInteger ((q : ℝ)*θ i)))

def heightDenominators (d : ℕ) (t : ℝ) : Finset ℕ := Icc 1 (max 1 ⌈t^d⌉₊)

theorem one_mem_heightDenominators (t : ℝ) : 1 ∈ heightDenominators d t :=
  mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩

def wordHeight (t : ℝ) (θ : M.Index → ℝ) : ℝ :=
  (heightDenominators d t).inf' ⟨1,one_mem_heightDenominators t⟩ (M.heightCandidate t θ)

theorem one_le_wordHeight (t : ℝ) (θ : M.Index → ℝ) : 1 ≤ M.wordHeight t θ := by
  apply le_inf' _ _
  intro q hq
  exact (by exact_mod_cast (mem_Icc.mp hq).1 : (1 : ℝ) ≤ q).trans (le_max_left _ _)

theorem heightCandidate_one_le {t : ℝ} (ht : 1 ≤ t) (θ : M.Index → ℝ) : M.heightCandidate t θ 1 ≤ t^d := by
  letI := M.finiteIndex
  unfold heightCandidate
  apply max_le
  · simpa using one_le_pow₀ ht (n := d)
  · apply sup'_le
    intro i _
    rw [Nat.cast_one]
    have hi : distanceToInteger ((1 : ℝ)*θ i) ≤ 1 := (abs_sub_round _).trans (by norm_num)
    exact (mul_le_of_le_one_right (by positivity) hi).trans (pow_le_pow_right₀ ht (M.bound i))

theorem wordHeight_le_candidate {t : ℝ} (ht : 1 ≤ t) (θ : M.Index → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    M.wordHeight t θ ≤ M.heightCandidate t θ q := by
  by_cases hq' : q ∈ heightDenominators d t
  · exact inf'_le _ hq'
  have hlarge : (⌈t^d⌉₊ : ℕ) ≤ q := by
    have h := not_le.mp (fun h => hq' (mem_Icc.mpr ⟨hq,h⟩))
    exact (le_max_right _ _).trans h.le
  exact (inf'_le _ (one_mem_heightDenominators t)).trans
    ((M.heightCandidate_one_le ht θ).trans ((Nat.le_ceil _).trans
      ((by exact_mod_cast hlarge : (⌈t^d⌉₊ : ℝ) ≤ q).trans (le_max_left _ _))))

theorem wordHeight_attained (t : ℝ) (θ : M.Index → ℝ) :
    ∃ q ∈ heightDenominators d t, M.wordHeight t θ = M.heightCandidate t θ q := by
  unfold wordHeight
  obtain ⟨q,hq,h⟩ := exists_mem_eq_inf' ⟨1,one_mem_heightDenominators t⟩ (M.heightCandidate t θ)
  exact ⟨q,hq,h⟩

theorem continuous_wordHeight (t : ℝ) : Continuous (M.wordHeight t) := by
  letI := M.finiteIndex
  unfold wordHeight
  apply Continuous.finset_inf'_apply
  intro q _
  unfold heightCandidate
  apply continuous_const.max
  apply Continuous.finset_sup'_apply
  intro i _
  exact continuous_const.mul (continuous_distanceToInteger.comp (continuous_const.mul (continuous_apply i)))

theorem measurable_wordHeight (t : ℝ) : Measurable (M.wordHeight t) := by
  letI := M.finiteIndex
  exact (M.continuous_wordHeight t).measurable

theorem wordHeight_add_integer (t : ℝ) (θ : M.Index → ℝ) (k : M.Index → ℤ) :
    M.wordHeight t (fun i => θ i+k i) = M.wordHeight t θ := by
  letI := M.finiteIndex
  unfold wordHeight heightCandidate
  congr 1
  funext q
  congr 1
  congr 1
  funext i
  rw [mul_add,← Int.cast_natCast q,← Int.cast_mul,distanceToInteger_add_int]

variable [M.ProductLaws]

def wordPoint {n : ℕ} {R : Type*} [CommRing R] (w : List (SignedLetter n)) (z : Fin n → R) : M.Point R :=
  signedWordValue (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex) z w

private theorem map_signedWordValue {G H T S : Type*} [Group G] [Group H] {n : ℕ}
    (φ : G →* H) (e : T → S) (X Y : T → G) (X' Y' : S → H)
    (hX : ∀ s, φ (X s) = X' (e s)) (hY : ∀ s, φ (Y s) = Y' (e s))
    (z : Fin n → T) (w : List (SignedLetter n)) :
    φ (signedWordValue X Y z w) = signedWordValue X' Y' (e ∘ z) w := by
  unfold signedWordValue
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i,a,b⟩ _
  cases a <;> cases b <;> simp [SignedLetter.value,Function.comp_def,hX,hY]

def wordPolynomial {n : ℕ} (w : List (SignedLetter n)) (i : M.Index) : MvPolynomial (Fin n) ℤ :=
  (M.wordPoint w MvPolynomial.X).coord i

theorem eval_wordPolynomial {n : ℕ} {R : Type*} [CommRing R] (w : List (SignedLetter n))
    (z : Fin n → R) (i : M.Index) :
    (M.wordPolynomial w i).eval₂ (Int.castRingHom R) z = (M.wordPoint w z).coord i := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) z
  have he := map_signedWordValue (M.coefficientHom φ) φ
    (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex)
    (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex)
    (M.coeffMap_coordinateAxis φ _) (M.coeffMap_coordinateAxis φ _) MvPolynomial.X w
  have hz : φ ∘ MvPolynomial.X = z := by funext k; simp [φ]
  rw [hz] at he
  exact congrArg (fun a : M.Point R => a.coord i) he

theorem wordPoint_scale {n : ℕ} {R : Type*} [CommRing R] (w : List (SignedLetter n)) (z : Fin n → R) (t : R) :
    M.wordPoint w (fun a => t*z a) = M.dilate t (M.wordPoint w z) := by
  exact (map_signedWordValue (M.dilationHom t) (fun s => t*s)
    (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex)
    (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex)
    (M.dilate_coordinateAxis t · M.xIndex M.xWeight) (M.dilate_coordinateAxis t · M.yIndex M.yWeight) z w).symm

private theorem coeff_eval_scale {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (m : Fin n →₀ ℕ) (c : ℤ) :
    (p.eval₂ MvPolynomial.C (fun a => MvPolynomial.C c*MvPolynomial.X a)).coeff m =
      c^(∑ a ∈ m.support, m a)*p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial k r =>
    have he : (MvPolynomial.monomial k r).eval₂ MvPolynomial.C
        (fun a => MvPolynomial.C c*MvPolynomial.X a) =
        MvPolynomial.monomial k (c^(∑ a ∈ k.support, k a)*r) := by
      rw [MvPolynomial.eval₂_monomial]
      simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,← map_pow,← map_prod,
        Finset.prod_pow_eq_pow_sum,MvPolynomial.prod_X_pow_eq_monomial]
      rw [← mul_assoc,← map_mul,MvPolynomial.C_mul_monomial,mul_one,mul_comm r]
    rw [he]
    by_cases h : k = m
    · subst k; simp
    · simp [MvPolynomial.coeff_monomial,h,Ne.symm h]
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add]

theorem wordPolynomial_homogeneous {n : ℕ} (w : List (SignedLetter n)) (i : M.Index) :
    (M.wordPolynomial w i).IsHomogeneous (M.weight i) := by
  classical
  intro m hm
  have hcoeff : (M.wordPolynomial w i).coeff m ≠ 0 := hm
  have hs := congrArg (fun a : M.Point (MvPolynomial (Fin n) ℤ) => a.coord i)
    (M.wordPoint_scale w (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) (MvPolynomial.C (2 : ℤ)))
  change (M.wordPoint w (fun a => MvPolynomial.C (2 : ℤ)*MvPolynomial.X a)).coord i =
    (MvPolynomial.C (2 : ℤ))^(M.weight i)*M.wordPolynomial w i at hs
  rw [← M.eval_wordPolynomial,show Int.castRingHom (MvPolynomial (Fin n) ℤ) = MvPolynomial.C by ext; simp] at hs
  have he := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff m) hs
  rw [coeff_eval_scale,← map_pow,MvPolynomial.coeff_C_mul] at he
  have hpow := mul_right_cancel₀ hcoeff he
  have hn := (pow_right_injective₀ (show (0 : ℤ) < 2 by decide) (by decide)) hpow
  simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hn

def wordPhase (θ : M.Index → ℝ) (g : M.Point ℤ) : ℂ :=
  letI := M.finiteIndex
  phase (∑ i, θ i * (g.coord i : ℝ))

theorem norm_wordPhase (θ : M.Index → ℝ) (g : M.Point ℤ) : ‖M.wordPhase θ g‖ = 1 := norm_phase _

def wordBox (n : ℕ) (t C : ℝ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Icc (-⌊C*t⌋) ⌊C*t⌋)

def wordSum {n : ℕ} (letters : List (SignedLetter n)) (w : (Fin n → ℝ) → ℂ)
    (t C : ℝ) (θ : M.Index → ℝ) : ℂ :=
  ((t : ℂ)^n)⁻¹ * ∑ z ∈ wordBox n t C,
    w (fun i => (z i : ℝ)/t) * M.wordPhase θ (M.wordPoint letters z)

theorem norm_wordSum_le {n : ℕ} (letters : List (SignedLetter n)) {w : (Fin n → ℝ) → ℂ}
    {B t C : ℝ} (hB : 0 ≤ B) (hw : ∀ z, ‖w z‖ ≤ B) (ht : 1 ≤ t) (hC : 0 ≤ C)
    (θ : M.Index → ℝ) : ‖M.wordSum letters w t C θ‖ ≤ B*(2*C+1)^n := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let r : ℤ := ⌊C*t⌋
  let I : Finset ℤ := Icc (-r) r
  have hr : 0 ≤ r := Int.floor_nonneg.mpr (mul_nonneg hC ht'.le)
  have hi : (I.card : ℝ) ≤ (2*C+1)*t := by
    have he : (I.card : ℤ) = 2*r+1 := by
      unfold I
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
      omega
    have he' : (I.card : ℝ) = 2*(r : ℝ)+1 := by exact_mod_cast he
    rw [he']
    have hr' : (r : ℝ) ≤ C*t := Int.floor_le _
    nlinarith only [hr',ht]
  have hb : ((wordBox n t C).card : ℝ) ≤ ((2*C+1)*t)^n := by
    change (((Fintype.piFinset (fun _ : Fin n => I)).card : ℕ) : ℝ) ≤ _
    rw [Fintype.card_piFinset_const,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hi _
  have hsum : ‖∑ z ∈ wordBox n t C, w (fun i => (z i : ℝ)/t)*M.wordPhase θ (M.wordPoint letters z)‖ ≤
      ((wordBox n t C).card : ℝ)*B := by
    apply (norm_sum_le _ _).trans
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (g := fun _ => B) (fun z _ => by
      rw [norm_mul,M.norm_wordPhase,mul_one]
      exact hw _)
  unfold wordSum
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht'.le]
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hb hB)) (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped ComplexConjugate
namespace NilpotentActions

theorem norm_weighted_sum_sq_le_subprob {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ)*f i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖f i‖ ^ 2 := by
  have hs (i : ι) (hi : i ∈ s) : Real.sqrt (w i) * Real.sqrt (w i) = w i :=
    Real.mul_self_sqrt (hw i hi)
  have ht : ‖∑ i ∈ s, (w i : ℂ)*f i‖ ≤ ∑ i ∈ s, w i * ‖f i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    exact sum_congr rfl fun i hi => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
  have hsum₀ : 0 ≤ ∑ i ∈ s, w i * ‖f i‖ := sum_nonneg fun i hi => mul_nonneg (hw i hi) (norm_nonneg _)
  have hCS := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*‖f i‖)
  calc
    _ ≤ (∑ i ∈ s, w i * ‖f i‖)^2 := by gcongr
    _ = (∑ i ∈ s, Real.sqrt (w i)*(Real.sqrt (w i)*‖f i‖))^2 := by
      congr 1
      exact sum_congr rfl fun i hi => by rw [← mul_assoc, hs i hi]
    _ ≤ (∑ i ∈ s, w i)*(∑ i ∈ s, w i*‖f i‖^2) := hCS.trans_eq (by
      congr 1
      · exact sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
      · exact sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)])
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmass (sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (sq_nonneg _))).trans_eq (one_mul _)

theorem norm_weighted_sum_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1) :
    ‖∑ i ∈ s, (w i : ℂ)*f i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖f i‖ ^ 2 :=
  norm_weighted_sum_sq_le_subprob s w f hw hmass.le

/-- Reindex the square of a finite sum by the base point and the displacement. -/
theorem finite_sum_square_displacements {A : Type*} [AddCommGroup A] [DecidableEq A]
    (B D : Finset A) (hD : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D) (f : A → ℂ) :
    (‖∑ x ∈ B, f x‖^2 : ℝ) =
      (∑ x ∈ B, ∑ h ∈ D, if x+h ∈ B then f (x+h)*conj (f x) else 0).re := by
  have he (x : A) (hx : x ∈ B) :
      (∑ h ∈ D, if x+h ∈ B then f (x+h)*conj (f x) else 0) = ∑ y ∈ B, f y*conj (f x) := by
    let s := B.image (fun y => y-x)
    have hs : s ⊆ D := by
      intro h hh
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hh
      exact hD x hx y hy
    rw [← sum_subset hs (fun h _ hh => ?_)]
    · change (∑ h ∈ B.image (fun y => y-x), if x+h ∈ B then f (x+h)*conj (f x) else 0) = _
      have hinj : ∀ y ∈ B, ∀ z ∈ B, y-x = z-x → y = z := by
        intro y _ z _ hyz
        have h := congrArg (fun u => u+x) hyz
        simpa only [sub_add_cancel] using h
      rw [sum_image hinj]
      exact sum_congr rfl fun y hy => by rw [add_sub_cancel, ite_eq_left hy]
    · have hnot : x+h ∉ B := fun hm => hh (mem_image.mpr ⟨x+h, hm, by abel⟩)
      rw [ite_eq_right hnot]
  have hdouble : (∑ x ∈ B, ∑ h ∈ D, if x+h ∈ B then f (x+h)*conj (f x) else 0) =
      (∑ x ∈ B, f x) * conj (∑ x ∈ B, f x) := by
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun x hx => by rw [he x hx, sum_mul]
  rw [hdouble, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A single column difference retains the translated indicator inside the correlation. -/
theorem column_difference_bound_subprob {I A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i ≤ 1)
    (B D : Finset A) (hB : B.Nonempty) (hD : D.Nonempty)
    (hdiff : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D) (v : I → ℂ) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (f : I → A → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ)*(v i*((B.card : ℂ)⁻¹ * ∑ x ∈ B, f i x))‖^2 ≤
      ((D.card : ℝ)/B.card) * ∑ i ∈ s, w i *
        ((∑ x ∈ B, ∑ h ∈ D, if x+h ∈ B then f i (x+h)*conj (f i x) else 0).re /
          ((B.card : ℝ)*D.card)) := by
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hDc : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have h := norm_weighted_sum_sq_le_subprob s w (fun i => v i * ((B.card : ℂ)⁻¹ * ∑ x ∈ B, f i x)) hw hmass
  apply h.trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  let z := (B.card : ℂ)⁻¹ * ∑ x ∈ B, f i x
  have hn : ‖v i*z‖ ≤ ‖z‖ := by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hv i hi) (norm_nonneg _)).trans_eq (one_mul _)
  have hsq : ‖v i*z‖^2 ≤ ‖z‖^2 := by gcongr
  apply (mul_le_mul_of_nonneg_left hsq (hw i hi)).trans_eq
  have he : ‖∑ x ∈ B, f i x‖ ^ 2 =
      (∑ x ∈ B, ∑ h ∈ D, if x+h ∈ B then f i (x+h)*conj (f i x) else 0).re :=
    finite_sum_square_displacements B D hdiff (f i)
  dsimp [z]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, he]
  field_simp

theorem column_difference_bound {I A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (B D : Finset A) (hB : B.Nonempty) (hD : D.Nonempty)
    (hdiff : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D) (v : I → ℂ) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1)
    (f : I → A → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ)*(v i*((B.card : ℂ)⁻¹ * ∑ x ∈ B, f i x))‖^2 ≤
      ((D.card : ℝ)/B.card) * ∑ i ∈ s, w i *
        ((∑ x ∈ B, ∑ h ∈ D, if x+h ∈ B then f i (x+h)*conj (f i x) else 0).re /
          ((B.card : ℝ)*D.card)) :=
  column_difference_bound_subprob s w hw hmass.le B D hB hD hdiff v hv f

def columnBox (K T : ℕ) : Finset (Fin K → ℤ) := Fintype.piFinset fun _ => Icc 1 T

def displacementBox (K T : ℕ) : Finset (Fin K → ℤ) := Fintype.piFinset fun _ => Icc (-(T : ℤ)) T

theorem columnBox_card (K T : ℕ) : (columnBox K T).card = T^K := by
  rw [columnBox, Fintype.card_piFinset_const, Int.card_Icc]
  have ht : (T : ℤ) + 1 - 1 = T := by ring
  rw [ht, Int.toNat_natCast]

theorem displacementBox_card (K T : ℕ) : (displacementBox K T).card = (2*T+1)^K := by
  rw [displacementBox, Fintype.card_piFinset_const, Int.card_Icc]
  have ht : (T : ℤ) + 1 - -(T : ℤ) = ↑(2*T+1 : ℕ) := by push_cast; ring
  rw [ht, Int.toNat_natCast]

theorem sub_mem_displacementBox {K T : ℕ} {x y : Fin K → ℤ} (hx : x ∈ columnBox K T)
    (hy : y ∈ columnBox K T) : y-x ∈ displacementBox K T := by
  apply Fintype.mem_piFinset.mpr
  intro j
  have hx' := mem_Icc.mp (Fintype.mem_piFinset.mp hx j)
  have hy' := mem_Icc.mp (Fintype.mem_piFinset.mp hy j)
  apply mem_Icc.mpr
  change -(T : ℤ) ≤ y j-x j ∧ y j-x j ≤ T
  omega

theorem displacementBox_cost (K : ℕ) {T : ℕ} (hT : 0 < T) :
    ((displacementBox K T).card : ℝ)/(columnBox K T).card ≤ (3 : ℝ)^K := by
  rw [displacementBox_card, columnBox_card]
  push_cast
  rw [← div_pow]
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have ht₁ : (1 : ℝ) ≤ T := by exact_mod_cast hT
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_iff₀ ht).2 (by linarith)

end NilpotentActions
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions.PolynomialDifferences

variable {ι : Type*}

def translatePolynomial (h : ι → ℝ) : MvPolynomial ι ℝ →+* MvPolynomial ι ℝ :=
  MvPolynomial.eval₂Hom C (fun i => X i+C (h i))

def differencePolynomial (h : ι → ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  translatePolynomial h p-p

@[simp] theorem translatePolynomial_C (h : ι → ℝ) (c : ℝ) : translatePolynomial h (C c) = C c := by
  simp [translatePolynomial]

@[simp] theorem translatePolynomial_X (h : ι → ℝ) (i : ι) : translatePolynomial h (X i) = X i+C (h i) := by
  simp [translatePolynomial]

@[simp] theorem differencePolynomial_C (h : ι → ℝ) (c : ℝ) : differencePolynomial h (C c) = 0 := by
  simp [differencePolynomial]

theorem differencePolynomial_add (h : ι → ℝ) (p q : MvPolynomial ι ℝ) :
    differencePolynomial h (p+q) = differencePolynomial h p+differencePolynomial h q := by
  simp only [differencePolynomial,map_add]
  abel

theorem differencePolynomial_mul (h : ι → ℝ) (p q : MvPolynomial ι ℝ) :
    differencePolynomial h (p*q) = differencePolynomial h p*translatePolynomial h q+p*differencePolynomial h q := by
  simp only [differencePolynomial,map_mul]
  ring

private structure TranslationBound (h : ι → ℝ) (n : ℕ) (p : MvPolynomial ι ℝ) : Prop where
  degree : p.totalDegree ≤ n
  translated : (translatePolynomial h p).totalDegree ≤ n
  difference : (differencePolynomial h p).totalDegree ≤ n-1

private theorem TranslationBound.mul {h : ι → ℝ} {n m : ℕ} {p q : MvPolynomial ι ℝ}
    (hp : TranslationBound h n p) (hq : TranslationBound h m q) : TranslationBound h (n+m) (p*q) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.degree hq.degree),?_,?_⟩
  · rw [map_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hp.translated hq.translated)
  rw [differencePolynomial_mul]
  have hpd := hp.degree
  have hqd := hq.degree
  have hpf := hp.difference
  have hqf := hq.difference
  have hpt := hp.translated
  have hqt := hq.translated
  by_cases hn : n = 0
  · have hz := (totalDegree_eq_zero_iff_eq_C (p := p)).mp (by omega)
    rw [hz,differencePolynomial_C,zero_mul,zero_add,← hz]
    exact (totalDegree_mul _ _).trans (by omega)
  by_cases hm : m = 0
  · have hz := (totalDegree_eq_zero_iff_eq_C (p := q)).mp (by omega)
    rw [hz,differencePolynomial_C,mul_zero,add_zero,translatePolynomial_C,← hz]
    exact (totalDegree_mul _ _).trans (by omega)
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)

private theorem TranslationBound.C (h : ι → ℝ) (c : ℝ) : TranslationBound h 0 (C c) := by
  constructor <;> simp

private theorem TranslationBound.X (h : ι → ℝ) (i : ι) : TranslationBound h 1 (X i) := by
  constructor
  · rw [totalDegree_X]
  · rw [translatePolynomial_X]
    apply (totalDegree_add _ _).trans
    simp
  · simp [differencePolynomial]

private theorem TranslationBound.pow {h : ι → ℝ} {n : ℕ} {p : MvPolynomial ι ℝ}
    (hp : TranslationBound h n p) (k : ℕ) : TranslationBound h (n*k) (p^k) := by
  induction k with
  | zero => simpa using TranslationBound.C h 1
  | succ k ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hp

private theorem TranslationBound.prod {κ : Type*} (h : ι → ℝ) (s : Finset κ) {f : κ → MvPolynomial ι ℝ}
    {n : κ → ℕ} (hf : ∀ k ∈ s, TranslationBound h (n k) (f k)) :
    TranslationBound h (∑ k ∈ s, n k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TranslationBound.C h 1
  | @insert k s hk ih =>
    rw [sum_insert hk, prod_insert hk]
    exact (hf k (mem_insert_self _ _)).mul (ih fun l hl => hf l (mem_insert_of_mem hl))

private theorem TranslationBound.monomial (h : ι → ℝ) (m : ι →₀ ℕ) (c : ℝ) :
    TranslationBound h (m.sum fun _ e => e) (monomial m c) := by
  rw [monomial_eq]
  simpa only [zero_add,Finsupp.sum,Finsupp.prod] using (TranslationBound.C h c).mul
    (TranslationBound.prod h m.support (fun i _ => by simpa using (TranslationBound.X h i).pow (m i)))

theorem totalDegree_differencePolynomial_le (h : ι → ℝ) (p : MvPolynomial ι ℝ) :
    (differencePolynomial h p).totalDegree ≤ p.totalDegree-1 := by
  classical
  conv_lhs => rw [p.as_sum]
  have hlin (s : Finset (ι →₀ ℕ)) :
      differencePolynomial h (∑ m ∈ s, monomial m (p.coeff m)) =
        ∑ m ∈ s, differencePolynomial h (monomial m (p.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => simp [differencePolynomial]
    | @insert m s hm ih => rw [sum_insert hm,sum_insert hm,differencePolynomial_add,ih]
  rw [hlin]
  apply totalDegree_finsetSum_le
  intro m hm
  exact ((TranslationBound.monomial h m (p.coeff m)).difference).trans
    (Nat.sub_le_sub_right (le_totalDegree hm) 1)

def iteratedDifference (hs : List (ι → ℝ)) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  hs.foldl (fun p h => differencePolynomial h p) p

theorem totalDegree_iteratedDifference_le (hs : List (ι → ℝ)) (p : MvPolynomial ι ℝ) :
    (iteratedDifference hs p).totalDegree ≤ p.totalDegree-hs.length := by
  induction hs generalizing p with
  | nil => simp [iteratedDifference]
  | cons h hs ih =>
    change (iteratedDifference hs (differencePolynomial h p)).totalDegree ≤ p.totalDegree-(hs.length+1)
    exact (ih _).trans (by
      have hd := totalDegree_differencePolynomial_le h p
      omega)

theorem iteratedDifference_isConstant (hs : List (ι → ℝ)) (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree ≤ hs.length) : iteratedDifference hs p = C ((iteratedDifference hs p).coeff 0) := by
  apply totalDegree_eq_zero_iff_eq_C.mp
  have h := totalDegree_iteratedDifference_le hs p
  omega

theorem differencePolynomial_C_mul (h : ι → ℝ) (r : ℝ) (p : MvPolynomial ι ℝ) :
    differencePolynomial h (C r*p) = C r*differencePolynomial h p := by
  rw [differencePolynomial_mul,differencePolynomial_C,zero_mul,zero_add]

theorem iteratedDifference_add (hs : List (ι → ℝ)) (p q : MvPolynomial ι ℝ) :
    iteratedDifference hs (p+q) = iteratedDifference hs p+iteratedDifference hs q := by
  induction hs generalizing p q with
  | nil => rfl
  | cons h hs ih =>
    change iteratedDifference hs (differencePolynomial h (p+q)) = _
    rw [differencePolynomial_add,ih]
    rfl

theorem iteratedDifference_C_mul (hs : List (ι → ℝ)) (r : ℝ) (p : MvPolynomial ι ℝ) :
    iteratedDifference hs (C r*p) = C r*iteratedDifference hs p := by
  induction hs generalizing p with
  | nil => rfl
  | cons h hs ih =>
    change iteratedDifference hs (differencePolynomial h (C r*p)) = _
    rw [differencePolynomial_C_mul,ih]
    rfl

theorem iteratedDifference_sum {κ : Type*} (hs : List (ι → ℝ)) (s : Finset κ) (f : κ → MvPolynomial ι ℝ) :
    iteratedDifference hs (∑ a ∈ s, f a) = ∑ a ∈ s, iteratedDifference hs (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    induction hs with
    | nil => rfl
    | cons h hs ih =>
      change iteratedDifference hs (differencePolynomial h 0) = 0
      simpa [differencePolynomial] using ih
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,iteratedDifference_add,ih]

section Columns

variable {κ : Type*} [DecidableEq κ]

def columnIncrement (c : κ) (h : ι → ℝ) (a : ι × κ) : ℝ := if a.2 = c then h a.1 else 0

def rowMonomial (i : ι) (s : Finset κ) : MvPolynomial (ι × κ) ℝ := ∏ c ∈ s, X (i,c)

theorem differencePolynomial_rowMonomial (i : ι) (s : Finset κ) {c : κ} (hc : c ∈ s) (h : ι → ℝ) :
    differencePolynomial (columnIncrement c h) (rowMonomial i s) = C (h i)*rowMonomial i (s.erase c) := by
  have he : translatePolynomial (columnIncrement c h) (rowMonomial i (s.erase c)) = rowMonomial i (s.erase c) := by
    unfold rowMonomial
    rw [map_prod]
    apply prod_congr rfl
    intro j hj
    simp only [translatePolynomial_X,columnIncrement,if_neg (ne_of_mem_erase hj),map_zero,add_zero]
  rw [show rowMonomial i s = X (i,c)*rowMonomial i (s.erase c) by
    unfold rowMonomial
    exact (mul_prod_erase s (fun j => X (i,j)) hc).symm]
  simp [differencePolynomial_mul,differencePolynomial,he,columnIncrement]
  ring

def columnDifferences (hs : List (κ × (ι → ℝ))) := hs.map (fun ch => columnIncrement ch.1 ch.2)

def columnFactors (hs : List (κ × (ι → ℝ))) (i : ι) : ℝ := (hs.map (fun ch => ch.2 i)).prod

theorem iteratedDifference_rowMonomial (i : ι) (s : Finset κ) (hs : List (κ × (ι → ℝ)))
    (hnd : (hs.map Prod.fst).Nodup) (hsub : (hs.map Prod.fst).toFinset ⊆ s) :
    iteratedDifference (columnDifferences hs) (rowMonomial i s) =
      C (columnFactors hs i)*rowMonomial i (s \ (hs.map Prod.fst).toFinset) := by
  induction hs generalizing s with
  | nil => simp [iteratedDifference,columnDifferences,columnFactors]
  | cons ch hs ih =>
    obtain ⟨c,h⟩ := ch
    simp only [List.map_cons,List.toFinset_cons,List.nodup_cons] at hnd hsub
    have hc : c ∈ s := hsub (mem_insert_self _ _)
    have hs' : (hs.map Prod.fst).toFinset ⊆ s.erase c := by
      intro j hj
      apply mem_erase.mpr
      refine ⟨fun e => ?_,hsub (mem_insert_of_mem hj)⟩
      exact hnd.1 (e ▸ List.mem_toFinset.mp hj)
    change iteratedDifference (columnDifferences hs) (differencePolynomial (columnIncrement c h) (rowMonomial i s)) = _
    rw [differencePolynomial_rowMonomial i s hc h,iteratedDifference_C_mul,ih _ hnd.2 hs']
    have he : s.erase c \ (hs.map Prod.fst).toFinset = s \ insert c (hs.map Prod.fst).toFinset := by
      ext a
      simp only [mem_sdiff,mem_erase,mem_insert]
      tauto
    simp only [columnFactors,List.map_cons,List.prod_cons,List.toFinset_cons,map_mul,MulHomClass.map_mul,he,mul_assoc]

/-- After differencing every other column, the homogeneous row products are linear in the remaining column. -/
theorem lastColumnPhase {r : Finset ι} {s : Finset κ} {last : κ} (hlast : last ∈ s)
    (hs : List (κ × (ι → ℝ))) (hnd : (hs.map Prod.fst).Nodup)
    (hcolumns : (hs.map Prod.fst).toFinset = s.erase last)
    (α : ℝ) (p : MvPolynomial (ι × κ) ℝ) (hp : p.totalDegree ≤ hs.length) :
    ∃ b : ℝ, iteratedDifference (columnDifferences hs) (p+∑ i ∈ r, C α*rowMonomial i s) =
      C b+∑ i ∈ r, C (α*columnFactors hs i)*X (i,last) := by
  have hp' : p.totalDegree ≤ (columnDifferences hs).length := by simpa [columnDifferences] using hp
  refine ⟨(iteratedDifference (columnDifferences hs) p).coeff 0,?_⟩
  rw [iteratedDifference_add,iteratedDifference_sum]
  nth_rw 1 [iteratedDifference_isConstant _ _ hp']
  congr 1
  apply sum_congr rfl
  intro i _
  have hsub : (hs.map Prod.fst).toFinset ⊆ s := by rw [hcolumns]; exact erase_subset _ _
  rw [iteratedDifference_C_mul,iteratedDifference_rowMonomial i s hs hnd hsub,hcolumns]
  have he : s \ s.erase last = {last} := by
    ext c
    by_cases h : c = last <;> simp [h,hlast]
  simp [he,rowMonomial,mul_assoc]

end Columns

end NilpotentActions.PolynomialDifferences
end

noncomputable section
open Finset
open scoped ComplexConjugate
namespace NilpotentActions

def finiteMean {X R : Type*} [DivisionSemiring R] (s : Finset X) (f : X → R) : R :=
  (s.card : R)⁻¹ * ∑ x ∈ s, f x

theorem finiteMean_mul_left {X R : Type*} [Semifield R] (s : Finset X)
    (c : R) (f : X → R) :
    finiteMean s (fun x => c*f x) = c*finiteMean s f := by
  rw [finiteMean,finiteMean,← mul_sum]
  ring

theorem finiteMean_product {X Y R : Type*} [Semifield R] (s : Finset X) (t : Finset Y)
    (f : X × Y → R) :
    finiteMean (s ×ˢ t) f = finiteMean s (fun x => finiteMean t (fun y => f (x,y))) := by
  simp only [finiteMean,card_product,sum_product,Nat.cast_mul,mul_inv_rev,← mul_sum]
  ring

theorem finiteMean_re {X : Type*} (s : Finset X) (f : X → ℂ) :
    (finiteMean s f).re = finiteMean s (fun x => (f x).re) := by
  simp [finiteMean,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,Complex.re_sum]

theorem norm_finiteMean_le {X : Type*} (s : Finset X) (f : X → ℂ) :
    ‖finiteMean s f‖ ≤ finiteMean s (fun x => ‖f x‖) := by
  rw [finiteMean,finiteMean,norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem finiteMean_const {X R : Type*} [DivisionSemiring R] [CharZero R] {s : Finset X}
    (h : s.Nonempty) (c : R) : finiteMean s (fun _ => c) = c := by
  have hc : (s.card : R) ≠ 0 := by exact_mod_cast h.card_ne_zero
  simp only [finiteMean,sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem finiteMean_mono {X : Type*} (s : Finset X) {f g : X → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : finiteMean s f ≤ finiteMean s g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem finiteMean_congr {X R : Type*} [DivisionSemiring R] (s : Finset X) {f g : X → R}
    (h : ∀ x ∈ s, f x = g x) : finiteMean s f = finiteMean s g := by
  rw [finiteMean,finiteMean,sum_congr rfl h]

theorem finiteMean_comm {X Y R : Type*} [Semifield R] (s : Finset X) (t : Finset Y) (f : X → Y → R) :
    finiteMean s (fun x => finiteMean t (f x)) = finiteMean t (fun y => finiteMean s (fun x => f x y)) := by
  simp only [finiteMean,← mul_sum]
  rw [sum_comm (s := s)]
  ring

private theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  rw [phase,phase,← Complex.exp_conj]
  simp
  rw [show conj (2 : ℂ) = 2 by exact map_ofNat (starRingEnd ℂ) 2]

theorem phase_diff_mul (x y : ℝ) : phase x*conj (phase y) = phase (x-y) := by
  rw [conj_phase,sub_eq_add_neg,phase_add]

theorem rectangularColumnDifference {I Q X : Type*} [AddCommGroup X] [DecidableEq X]
    (s : Finset (I × Q)) (hs : s.Nonempty) (B D : Finset X) (hB : B.Nonempty) (hD : D.Nonempty)
    (hBD : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D)
    (b : Q → ℝ) (hb : ∀ y, b y ∈ Set.Icc (0 : ℝ) 1)
    (v : I → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (a : X → ℂ)
    (P : I → Q → X → ℝ) :
    ‖finiteMean s (fun p => (b p.2 : ℂ)*
        (v p.1*finiteMean B (fun x => a x*phase (P p.1 p.2 x))))‖^2 ≤
      ((D.card : ℝ)/B.card)*‖finiteMean (s ×ˢ (B ×ˢ D)) (fun p =>
        (b p.1.2 : ℂ)*(if p.2.1+p.2.2 ∈ B then
          (a (p.2.1+p.2.2)*conj (a p.2.1))*phase
            (P p.1.1 p.1.2 (p.2.1+p.2.2)-P p.1.1 p.1.2 p.2.1) else 0))‖ := by
  let w (p : I × Q) := (s.card : ℝ)⁻¹*b p.2
  let f (p : I × Q) (x : X) := a x*phase (P p.1 p.2 x)
  let F (p : I × Q) (q : X × X) :=
    if q.1+q.2 ∈ B then f p (q.1+q.2)*conj (f p q.1) else 0
  have hmass : (∑ p ∈ s, w p) ≤ 1 := by
    rw [show (∑ p ∈ s, w p) = finiteMean s (fun p => b p.2) by
      simp only [w,finiteMean,mul_sum]]
    exact (finiteMean_mono s (g := fun _ => 1) fun p _ => (hb p.2).2).trans_eq (finiteMean_const hs 1)
  have hw (p : I × Q) (_ : p ∈ s) : 0 ≤ w p :=
    mul_nonneg (by positivity) (hb p.2).1
  have he (p : I × Q) (q : X × X) : F p q = if q.1+q.2 ∈ B then
      (a (q.1+q.2)*conj (a q.1))*phase (P p.1 p.2 (q.1+q.2)-P p.1 p.2 q.1) else 0 := by
    dsimp [F]
    split
    · unfold f
      rw [map_mul]
      calc
        _ = (a (q.1+q.2)*conj (a q.1))*
            (phase (P p.1 p.2 (q.1+q.2))*conj (phase (P p.1 p.2 q.1))) := by ring
        _ = _ := by rw [phase_diff_mul]
    · rfl
  simp_rw [← he]
  have hcs := column_difference_bound_subprob s w hw hmass B D hB hD hBD (fun p => v p.1)
    (fun p _ => hv p.1) f
  have hleft : (∑ p ∈ s, (w p : ℂ)*(v p.1*finiteMean B (f p))) =
      finiteMean s (fun p => (b p.2 : ℂ)*(v p.1*finiteMean B (f p))) := by
    simp [w,finiteMean,mul_sum,mul_assoc]
  change ‖∑ p ∈ s, (w p : ℂ)*(v p.1*finiteMean B (f p))‖^2 ≤ _ at hcs
  rw [hleft] at hcs
  refine hcs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (Complex.re_le_norm _)
  apply le_of_eq
  rw [finiteMean_product,finiteMean_re]
  have hinner (p : I × Q) : (finiteMean (B ×ˢ D) (fun q => (b p.2 : ℂ)*F p q)).re =
      b p.2*((∑ x ∈ B, ∑ h ∈ D, F p (x,h)).re/((B.card : ℝ)*D.card)) := by
    rw [finiteMean_mul_left,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      finiteMean_re,finiteMean,card_product,sum_product,Nat.cast_mul]
    simp only [Complex.re_sum,div_eq_mul_inv,mul_comm]
  simp_rw [hinner]
  simp only [finiteMean,mul_sum,w,F]
  exact sum_congr rfl fun p _ => by ring

universe u

abbrev ColumnTuple (X : Type u) : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n+1 => X × ColumnTuple X n

def columnTupleBox {X : Type*} (B : Finset X) : (n : ℕ) → Finset (ColumnTuple X n)
  | 0 => {PUnit.unit}
  | n+1 => B ×ˢ columnTupleBox B n

theorem columnTupleBox_nonempty {X : Type*} {B : Finset X} (hB : B.Nonempty) (n : ℕ) :
    (columnTupleBox B n).Nonempty := by
  induction n with
  | zero => exact ⟨PUnit.unit,mem_singleton_self _⟩
  | succ n ih => exact hB.product ih

def columnTupleMask {X : Type*} : {n : ℕ} → (Fin n → X → ℝ) → ColumnTuple X n → ℝ
  | 0, _, _ => 1
  | n+1, b, x => b 0 x.1*columnTupleMask (fun i => b i.succ) x.2

theorem columnTupleMask_mem_Icc {X : Type*} {n : ℕ} {b : Fin n → X → ℝ}
    (hb : ∀ j y, b j y ∈ Set.Icc (0 : ℝ) 1) (x : ColumnTuple X n) :
    columnTupleMask b x ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := hb 0 x.1
    obtain ⟨ht₀,ht₁⟩ := ih (fun j => hb j.succ) x.2
    exact ⟨mul_nonneg h₀ ht₀,(mul_le_of_le_one_right h₀ ht₁).trans h₁⟩

def rectangularBoxMean {I X : Type*} {n : ℕ} (s : Finset I) (B : Finset X)
    (mask : Fin n → X → ℝ) (v : I → ℂ) (P : I → ColumnTuple X n → ℝ) : ℂ :=
  finiteMean s fun i => v i*finiteMean (columnTupleBox B n) fun x =>
    (columnTupleMask mask x : ℂ)*phase (P i x)

def nextColumnPhase {I X : Type*} [Add X] {n : ℕ} (P : I → ColumnTuple X (n+1) → ℝ)
    (p : I × (X × X)) (tail : ColumnTuple X n) : ℝ :=
  P p.1 (p.2.1+p.2.2,tail)-P p.1 (p.2.1,tail)

def nextColumnMask {I X : Type*} [Add X] [DecidableEq X] (B : Finset X) (a : X → ℝ)
    (p : I × (X × X)) : ℂ :=
  if p.2.1+p.2.2 ∈ B then ((a (p.2.1+p.2.2) : ℂ)*conj (a p.2.1 : ℂ)) else 0

theorem norm_nextColumnMask_le {I X : Type*} [Add X] [DecidableEq X] (B : Finset X) {a : X → ℝ}
    (ha : ∀ x, a x ∈ Set.Icc (0 : ℝ) 1) (p : I × (X × X)) :
    ‖nextColumnMask B a p‖ ≤ 1 := by
  unfold nextColumnMask
  split
  · rw [norm_mul,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (ha _).1,Real.norm_of_nonneg (ha _).1]
    exact (mul_le_of_le_one_right (ha _).1 (ha _).2).trans (ha _).2
  · simp

theorem rectangularBoxMean_step {I X : Type*} [AddCommGroup X] [DecidableEq X] {n : ℕ}
    (s : Finset I) (hs : s.Nonempty) (B D : Finset X) (hB : B.Nonempty) (hD : D.Nonempty)
    (hBD : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D)
    (mask : Fin (n+1) → X → ℝ) (hmask : ∀ j y, mask j y ∈ Set.Icc (0 : ℝ) 1)
    (v : I → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (P : I → ColumnTuple X (n+1) → ℝ) :
    ‖rectangularBoxMean s B mask v P‖^2 ≤ (D.card : ℝ)/B.card*
      ‖rectangularBoxMean (s ×ˢ (B ×ˢ D)) B (fun i => mask i.succ)
        (nextColumnMask B (mask 0)) (nextColumnPhase P)‖ := by
  let t := columnTupleBox B n
  let a (x : X) : ℂ := mask 0 x
  let b := columnTupleMask (fun i : Fin n => mask i.succ)
  have hL : rectangularBoxMean s B mask v P =
      finiteMean (s ×ˢ t) (fun p => (b p.2 : ℂ)*
        (v p.1*finiteMean B (fun x => a x*phase (P p.1 (x,p.2))))) := by
    rw [finiteMean_product]
    apply finiteMean_congr
    intro i _
    change v i*finiteMean (B ×ˢ t) (fun x => (columnTupleMask mask x : ℂ)*phase (P i x)) = _
    rw [finiteMean_product,finiteMean_comm,← finiteMean_mul_left]
    apply finiteMean_congr
    intro q _
    rw [← finiteMean_mul_left,← finiteMean_mul_left,← finiteMean_mul_left]
    apply finiteMean_congr
    intro x _
    change v i*((((mask 0 x)*b q : ℝ) : ℂ)*phase (P i (x,q))) =
      (b q : ℂ)*(v i*(a x*phase (P i (x,q))))
    rw [Complex.ofReal_mul]
    dsimp [a]
    ring
  have hR : finiteMean ((s ×ˢ t) ×ˢ (B ×ˢ D)) (fun (p : (I × ColumnTuple X n) × (X × X)) =>
        (b p.1.2 : ℂ)*(if p.2.1+p.2.2 ∈ B then
          (a (p.2.1+p.2.2)*conj (a p.2.1))*phase
            (P p.1.1 (p.2.1+p.2.2,p.1.2)-P p.1.1 (p.2.1,p.1.2)) else 0)) =
      rectangularBoxMean (s ×ˢ (B ×ˢ D)) B (fun i => mask i.succ)
        (nextColumnMask B (mask 0)) (nextColumnPhase P) := by
    unfold rectangularBoxMean
    rw [finiteMean_product,finiteMean_product,finiteMean_product]
    apply finiteMean_congr
    intro i _
    rw [finiteMean_comm]
    apply finiteMean_congr
    intro q _
    change _ = nextColumnMask B (mask 0) (i,q)*finiteMean t (fun x => (b x : ℂ)*
      phase (nextColumnPhase P (i,q) x))
    rw [← finiteMean_mul_left]
    apply finiteMean_congr
    intro x _
    simp only [nextColumnMask,nextColumnPhase,a]
    split <;> ring
  rw [hL,← hR]
  exact rectangularColumnDifference (s ×ˢ t) (hs.product (columnTupleBox_nonempty hB n)) B D hB hD hBD b
    (columnTupleMask_mem_Icc (fun j => hmask j.succ)) v hv a
    (fun i q x => P i (x,q))

def rectangularEnvelope {X : Type u} [AddCommGroup X] [DecidableEq X] (B D : Finset X) :
    (n : ℕ) → {I : Type u} → Finset I → (Fin (n+1) → X → ℝ) → (I → ColumnTuple X (n+1) → ℝ) → ℝ
  | 0, _, s, mask, P =>
    finiteMean s (fun i => ‖finiteMean B (fun x => (mask 0 x : ℂ)*phase (P i (x,PUnit.unit)))‖)
  | n+1, _, s, mask, P =>
    rectangularEnvelope B D n (s ×ˢ (B ×ˢ D)) (fun i => mask i.succ) (nextColumnPhase P)

theorem rectangularBoxMean_iterate {X : Type u} [AddCommGroup X] [DecidableEq X]
    (B D : Finset X) (hB : B.Nonempty) (hD : D.Nonempty)
    (hBD : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D) (n : ℕ)
    {I : Type u} (s : Finset I) (hs : s.Nonempty)
    (mask : Fin (n+1) → X → ℝ) (hmask : ∀ j y, mask j y ∈ Set.Icc (0 : ℝ) 1)
    (v : I → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (P : I → ColumnTuple X (n+1) → ℝ) :
    ‖rectangularBoxMean s B mask v P‖^(2^n) ≤
      ((D.card : ℝ)/B.card)^(2^n-1)*rectangularEnvelope B D n s mask P := by
  let cost := (D.card : ℝ)/B.card
  have hcost : 0 ≤ cost := by unfold cost; positivity
  induction n generalizing I with
  | zero =>
    simp only [pow_zero,Nat.sub_self,pow_one,one_mul,rectangularEnvelope]
    unfold rectangularBoxMean
    apply (norm_finiteMean_le _ _).trans
    apply finiteMean_mono
    intro i _
    rw [show columnTupleBox B 1 = B ×ˢ ({PUnit.unit} : Finset (ColumnTuple X 0)) by rfl,
      finiteMean_product]
    simp only [finiteMean,card_singleton,Nat.cast_one,inv_one,one_mul,sum_singleton,
      columnTupleMask,mul_one]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)).trans_eq (one_mul _)
  | succ n ih =>
    have hstep := rectangularBoxMean_step s hs B D hB hD hBD mask hmask v hv P
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hstep (2^n)
    have hin := ih (s ×ˢ (B ×ˢ D)) (hs.product (hB.product hD)) (fun i => mask i.succ)
      (fun i => hmask i.succ) (nextColumnMask B (mask 0)) (norm_nextColumnMask_le B (hmask 0))
      (nextColumnPhase P)
    change ‖rectangularBoxMean s B mask v P‖^(2^(n+1)) ≤ cost^(2^(n+1)-1)*_
    have hpower : 2^(n+1) = 2*2^n := by rw [pow_succ,mul_comm]
    rw [hpower,pow_mul]
    apply hpow.trans
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hin (pow_nonneg hcost _)).trans_eq ?_
    rw [← mul_assoc,← pow_add]
    have he : 2^n+(2^n-1) = 2*2^n-1 := by
      have hp : 0 < (2 : ℕ)^n := by positivity
      omega
    rw [he]
    rfl

def terminalColumnPhase {X : Type u} [Add X] :
    (n : ℕ) → (ColumnTuple X (n+1) → ℝ) → ColumnTuple (X × X) n → X → ℝ
  | 0, P, _, x => P (x,PUnit.unit)
  | n+1, P, z, x => terminalColumnPhase n
    (fun tail => P (z.1.1+z.1.2,tail)-P (z.1.1,tail)) z.2 x

def columnIncrements {X : Type u} : (n : ℕ) → ColumnTuple (X × X) n → ColumnTuple X n
  | 0, _ => PUnit.unit
  | n+1, z => (z.1.2,columnIncrements n z.2)

theorem finiteMean_columnIncrements {X : Type u} (B D : Finset X) (hB : B.Nonempty)
    (n : ℕ) (f : ColumnTuple X n → ℝ) :
    finiteMean (columnTupleBox (B ×ˢ D) n) (fun z => f (columnIncrements n z)) =
      finiteMean (columnTupleBox D n) f := by
  induction n with
  | zero =>
    cases (PUnit.unit : ColumnTuple X 0)
    rfl
  | succ n ih =>
    change finiteMean ((B ×ˢ D) ×ˢ columnTupleBox (B ×ˢ D) n)
      (fun z => f (z.1.2,columnIncrements n z.2)) =
      finiteMean (D ×ˢ columnTupleBox D n) f
    rw [finiteMean_product,finiteMean_product,finiteMean_product]
    rw [show (fun x : X => finiteMean D (fun y => finiteMean (columnTupleBox (B ×ˢ D) n)
      (fun z => f (y,columnIncrements n z)))) = fun _ =>
        finiteMean D (fun y => finiteMean (columnTupleBox D n) (fun z => f (y,z))) by
      funext _
      apply finiteMean_congr
      intro y _
      exact ih (fun z => f (y,z))]
    exact finiteMean_const hB _

theorem rectangularEnvelope_terminal {X : Type u} [AddCommGroup X] [DecidableEq X] (B D : Finset X)
    (n : ℕ) {I : Type u} (s : Finset I) (mask : Fin (n+1) → X → ℝ)
    (P : I → ColumnTuple X (n+1) → ℝ) :
    rectangularEnvelope B D n s mask P =
      finiteMean s (fun i =>
        finiteMean (columnTupleBox (B ×ˢ D) n) (fun z =>
          ‖finiteMean B (fun x => (mask (Fin.last n) x : ℂ)*phase (terminalColumnPhase n (P i) z x))‖)) := by
  induction n generalizing I with
  | zero =>
    apply finiteMean_congr
    intro i _
    simp [rectangularEnvelope,finiteMean,columnTupleBox,terminalColumnPhase]
  | succ n ih =>
    change rectangularEnvelope B D n (s ×ˢ (B ×ˢ D)) (fun i => mask i.succ) (nextColumnPhase P) = _
    rw [ih,finiteMean_product]
    apply finiteMean_congr
    intro i _
    simp only [columnTupleBox,finiteMean_product,terminalColumnPhase,Fin.succ_last]
    rfl

theorem rectangularBoxMean_of_terminal_bound {X : Type u} [AddCommGroup X] [DecidableEq X]
    (B D : Finset X) (hB : B.Nonempty) (hD : D.Nonempty)
    (hBD : ∀ x ∈ B, ∀ y ∈ B, y-x ∈ D) (n : ℕ)
    {I : Type u} (s : Finset I) (hs : s.Nonempty)
    (mask : Fin (n+1) → X → ℝ) (hmask : ∀ j y, mask j y ∈ Set.Icc (0 : ℝ) 1)
    (v : I → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (P : I → ColumnTuple X (n+1) → ℝ)
    (G : ColumnTuple X n → ℝ)
    (hG : ∀ i ∈ s, ∀ z ∈ columnTupleBox (B ×ˢ D) n,
      ‖finiteMean B (fun x => (mask (Fin.last n) x : ℂ)*phase (terminalColumnPhase n (P i) z x))‖ ≤
        G (columnIncrements n z)) :
    ‖rectangularBoxMean s B mask v P‖^(2^n) ≤
      ((D.card : ℝ)/B.card)^(2^n-1)*finiteMean (columnTupleBox D n) G := by
  apply (rectangularBoxMean_iterate B D hB hD hBD n s hs mask hmask v hv P).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rectangularEnvelope_terminal]
  have he (i : I) (hi : i ∈ s) :
      finiteMean (columnTupleBox (B ×ˢ D) n) (fun z =>
          ‖finiteMean B (fun x => (mask (Fin.last n) x : ℂ)*phase (terminalColumnPhase n (P i) z x))‖) ≤
        finiteMean (columnTupleBox D n) G :=
    (finiteMean_mono _ (hG i hi)).trans_eq (finiteMean_columnIncrements B D hB n G)
  exact (finiteMean_mono _ he).trans_eq (finiteMean_const hs _)

end NilpotentActions
end

noncomputable section
open Finset AddChar
open scoped Classical
namespace NilpotentActions

section FiniteFourier

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def finiteCoordinateCharacter {r : ℕ} [NeZero r] (a x : ι → ZMod r) : ℂ :=
  ∏ i : ι, ZMod.stdAddChar (a i*x i)

theorem finiteCoordinateCharacter_add {r : ℕ} [NeZero r] (a x y : ι → ZMod r) :
    finiteCoordinateCharacter a (x+y) = finiteCoordinateCharacter a x*finiteCoordinateCharacter a y := by
  simp only [finiteCoordinateCharacter,Pi.add_apply,mul_add,map_add_eq_mul,prod_mul_distrib]

theorem finiteCoordinateCharacter_sum {r : ℕ} [NeZero r] (x : ι → ZMod r) :
    (∑ a : ι → ZMod r, finiteCoordinateCharacter a x) = if x = 0 then (r : ℂ)^Fintype.card ι else 0 := by
  classical
  have h1 (t : ZMod r) : (∑ a : ZMod r, ZMod.stdAddChar (t*a)) = if t = 0 then (r : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht,ZMod.card]
    · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar r ht)
  unfold finiteCoordinateCharacter
  have hsum : (∑ a : ι → ZMod r, ∏ i, ZMod.stdAddChar (a i*x i)) =
      ∏ i : ι, ∑ a : ZMod r, ZMod.stdAddChar (x i*a) := by
    simp only [mul_comm (x _) _, Finset.prod_univ_sum,Fintype.piFinset_univ]
  rw [hsum]
  simp only [h1]
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg hx]
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact prod_eq_zero (mem_univ j) (if_neg hj)

def completeWordCharacter {r : ℕ} [NeZero r] (F : (κ → ZMod r) → (ι → ZMod r))
    (a g : ι → ZMod r) : ℂ := ((r : ℂ)^Fintype.card κ)⁻¹ *
      ∑ z : κ → ZMod r, finiteCoordinateCharacter a (F z-g)

def finiteFiberCard {r : ℕ} [NeZero r] (F : (κ → ZMod r) → (ι → ZMod r)) (g : ι → ZMod r) : ℕ :=
  (univ.filter (fun z => F z = g)).card

theorem finiteWordDensity_inversion {r : ℕ} [NeZero r] (F : (κ → ZMod r) → (ι → ZMod r)) (g : ι → ZMod r) :
    (∑ a : ι → ZMod r, completeWordCharacter F a g) =
      ((r : ℂ)^Fintype.card κ)⁻¹ * (r : ℂ)^Fintype.card ι *
        (finiteFiberCard F g : ℂ) := by
  classical
  unfold completeWordCharacter finiteFiberCard
  rw [← mul_sum,sum_comm]
  simp only [finiteCoordinateCharacter_sum,sub_eq_zero,← sum_filter,sum_const,nsmul_eq_mul]
  ring

def finiteWordOrderTerm {r : ℕ} [NeZero r] (F : (κ → ZMod r) → (ι → ZMod r)) (q : ℕ) (g : ι → ZMod r) : ℂ :=
  ∑ a ∈ univ.filter (fun a : ι → ZMod r => addOrderOf a = q), completeWordCharacter F a g

theorem coordinate_addOrderOf_dvd {r : ℕ} [NeZero r] (a : ι → ZMod r) : addOrderOf a ∣ r := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  funext i
  simp [nsmul_eq_mul]

theorem finiteWordDensity_by_order {r : ℕ} [NeZero r] (F : (κ → ZMod r) → (ι → ZMod r)) (g : ι → ZMod r) :
    (∑ q ∈ r.divisors, finiteWordOrderTerm F q g) =
      ((r : ℂ)^Fintype.card κ)⁻¹ * (r : ℂ)^Fintype.card ι *
        (finiteFiberCard F g : ℂ) := by
  classical
  rw [← finiteWordDensity_inversion]
  unfold finiteWordOrderTerm
  refine sum_fiberwise_of_maps_to ?_ _
  intro a _
  exact Nat.mem_divisors.mpr ⟨coordinate_addOrderOf_dvd a,NeZero.ne r⟩

end FiniteFourier

section Reduction

variable {r q : ℕ} [NeZero r] [NeZero q]

def liftFrequency (r : ℕ) (a : ZMod q) : ZMod r := ((a.val*(r/q) : ℕ) : ZMod r)

theorem addCircle_liftFrequency (h : q ∣ r) (a : ZMod q) :
    ZMod.toAddCircle (liftFrequency r a) = ZMod.toAddCircle a := by
  rw [liftFrequency,ZMod.toAddCircle_natCast,ZMod.toAddCircle_apply]
  suffices he : ((a.val*(r/q) : ℕ) : ℝ)/(r : ℝ) = (a.val : ℝ)/q by rw [he]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have he : (q : ℝ)*((r/q : ℕ) : ℝ) = r := by exact_mod_cast Nat.mul_div_cancel' h
  rw [Nat.cast_mul]
  apply (div_eq_div_iff hr hq).mpr
  rw [mul_assoc,mul_comm ((r/q : ℕ) : ℝ),he]

theorem liftFrequency_injective (h : q ∣ r) : Function.Injective (liftFrequency r : ZMod q → ZMod r) := by
  intro a b hab
  apply ZMod.toAddCircle_injective q
  rw [← addCircle_liftFrequency h a,← addCircle_liftFrequency h b,hab]

theorem exists_frequency_of_annihilated (u : UnitAddCircle) (hu : q • u = 0) : ∃ a : ZMod q, ZMod.toAddCircle a = u := by
  obtain ⟨k,_,hk⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos q)).mp hu
  exact ⟨(k : ZMod q),by simpa [ZMod.toAddCircle_natCast] using hk⟩

theorem stdAddChar_liftFrequency_mul (h : q ∣ r) (a : ZMod q) (b : ZMod r) :
    ZMod.stdAddChar (liftFrequency r a * b) = ZMod.stdAddChar (a*ZMod.castHom h (ZMod q) b) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective b
  rw [map_intCast,mul_comm (liftFrequency r a),mul_comm a,← zsmul_eq_mul,← zsmul_eq_mul]
  change (↑(AddCircle.toCircle (ZMod.toAddCircle (z • liftFrequency r a))) : ℂ) =
    ↑(AddCircle.toCircle (ZMod.toAddCircle (z • a)))
  rw [map_zsmul,map_zsmul,addCircle_liftFrequency h]

def reduceCoordinates (h : q ∣ r) (ι : Type*) : (ι → ZMod r) →+ (ι → ZMod q) :=
  AddMonoidHom.pi fun i => (ZMod.castHom h (ZMod q)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)

theorem reduceCoordinates_surjective (h : q ∣ r) (ι : Type*) : Function.Surjective (reduceCoordinates h ι) := by
  classical
  intro a
  choose b hb using fun i => ZMod.castHom_surjective h (a i)
  exact ⟨b,funext hb⟩

theorem finiteCoordinateCharacter_lift {ι : Type*} [Fintype ι] (h : q ∣ r)
    (a : ι → ZMod q) (b : ι → ZMod r) :
    finiteCoordinateCharacter (liftFrequency r ∘ a) b = finiteCoordinateCharacter a (reduceCoordinates h ι b) := by
  unfold finiteCoordinateCharacter
  exact prod_congr rfl fun i _ => stdAddChar_liftFrequency_mul h (a i) (b i)

theorem coordinateLift_order {ι : Type*} (h : q ∣ r) (a : ι → ZMod q) :
    addOrderOf (liftFrequency r ∘ a) = addOrderOf a := by
  let f (s : ℕ) [NeZero s] : (ι → ZMod s) →+ (ι → UnitAddCircle) :=
    AddMonoidHom.pi fun i => (ZMod.toAddCircle (N := s)).comp (Pi.evalAddMonoidHom _ i)
  have hf (s : ℕ) [NeZero s] : Function.Injective (f s) := fun x y hxy =>
    funext fun i => ZMod.toAddCircle_injective s (congrFun hxy i)
  have he : f r (liftFrequency r ∘ a) = f q a := funext fun i => addCircle_liftFrequency h (a i)
  rw [← addOrderOf_injective (f r) (hf r), he, addOrderOf_injective (f q) (hf q)]

theorem order_eq_liftFrequency {ι : Type*} (h : q ∣ r) (a : ι → ZMod r) (ha : addOrderOf a = q) :
    ∃ b : ι → ZMod q, addOrderOf b = q ∧ liftFrequency r ∘ b = a := by
  have hn : q • a = 0 := ha ▸ addOrderOf_nsmul_eq_zero a
  have htz (i : ι) : q • ZMod.toAddCircle (a i) = 0 := by
    rw [← map_nsmul]
    have hi := congrFun hn i
    change q • a i = 0 at hi
    rw [hi,map_zero]
  choose b hb using fun i => exists_frequency_of_annihilated (ZMod.toAddCircle (a i)) (htz i)
  have he : liftFrequency r ∘ b = a := funext fun i =>
    ZMod.toAddCircle_injective r ((addCircle_liftFrequency h (b i)).trans (hb i))
  refine ⟨b,?_,he⟩
  rw [← coordinateLift_order h b,he,ha]

theorem normalized_sum_comp_surjective {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (u : H → ℂ) :
    (Fintype.card G : ℂ)⁻¹*(∑ a : G, u (f a)) = (Fintype.card H : ℂ)⁻¹*(∑ a : H, u a) := by
  classical
  let c := (univ.filter fun a : G => f a = 0).card
  have hc (b : H) : (univ.filter fun a : G => f a = b).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)
  have hi : (univ : Finset G).image f = (univ : Finset H) := by
    ext b
    simp [hf b]
  have he (v : H → ℂ) : (∑ a : G, v (f a)) = (c : ℂ)*(∑ b : H, v b) := by
    rw [sum_comp v f,hi,mul_sum]
    simp only [hc,nsmul_eq_mul]
  have hcard : (Fintype.card G : ℂ) = (c : ℂ)*(Fintype.card H : ℂ) := by
    simpa [sum_const,nsmul_eq_mul] using he (fun _ => (1 : ℂ))
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [he]
  field_simp
  rw [hcard]
  ring

theorem completeWordCharacter_reduce {ι κ : Type*} [Fintype ι] [Fintype κ] (h : q ∣ r)
    (F : (κ → ZMod r) → (ι → ZMod r)) (F' : (κ → ZMod q) → (ι → ZMod q))
    (hF : ∀ z, reduceCoordinates h ι (F z) = F' (reduceCoordinates h κ z))
    (a : ι → ZMod q) (g : ι → ZMod r) :
    completeWordCharacter F (liftFrequency r ∘ a) g = completeWordCharacter F' a (reduceCoordinates h ι g) := by
  have he (z : κ → ZMod r) : finiteCoordinateCharacter (liftFrequency r ∘ a) (F z-g) =
      finiteCoordinateCharacter a (F' (reduceCoordinates h κ z)-reduceCoordinates h ι g) := by
    rw [finiteCoordinateCharacter_lift h,map_sub,hF]
  simp only [completeWordCharacter,he]
  have hs := normalized_sum_comp_surjective (reduceCoordinates h κ) (reduceCoordinates_surjective h κ)
    (fun z => finiteCoordinateCharacter a (F' z-reduceCoordinates h ι g))
  simpa only [Fintype.card_fun,ZMod.card,Nat.cast_pow] using hs

theorem finiteWordOrderTerm_reduce {ι κ : Type*} [Fintype ι] [Fintype κ] (h : q ∣ r)
    (F : (κ → ZMod r) → (ι → ZMod r)) (F' : (κ → ZMod q) → (ι → ZMod q))
    (hF : ∀ z, reduceCoordinates h ι (F z) = F' (reduceCoordinates h κ z)) (g : ι → ZMod r) :
    finiteWordOrderTerm F q g = finiteWordOrderTerm F' q (reduceCoordinates h ι g) := by
  classical
  symm
  unfold finiteWordOrderTerm
  refine sum_bij (fun a _ => liftFrequency r ∘ a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter,mem_univ,true_and] at ha ⊢
    rw [coordinateLift_order h a, ha]
  · intro a _ b _ hab
    exact funext fun i => liftFrequency_injective h (congrFun hab i)
  · intro a ha
    simp only [mem_filter,mem_univ,true_and] at ha
    obtain ⟨b,hb,h⟩ := order_eq_liftFrequency h a ha
    exact ⟨b,by simp [hb],h⟩
  · intro a _
    exact (completeWordCharacter_reduce h F F' hF a g).symm

end Reduction

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem wordPoint_reduceCoordinates {n r q : ℕ} [NeZero r] [NeZero q] (h : q ∣ r)
    (w : List (SignedLetter n)) (z : Fin n → ZMod r) :
    reduceCoordinates h M.Index (M.wordPoint w z).coord = (M.wordPoint w (reduceCoordinates h (Fin n) z)).coord := by
  funext i
  let f := ZMod.castHom h (ZMod q)
  change f ((M.wordPoint w z).coord i) = _
  rw [← M.eval_wordPolynomial, MvPolynomial.hom_eval₂]
  have he : f.comp (Int.castRingHom (ZMod r)) = Int.castRingHom (ZMod q) := by ext a; simp
  rw [he]
  exact M.eval_wordPolynomial w (reduceCoordinates h (Fin n) z) i

def canonicalWordOrderTerm {n : ℕ} (w : List (SignedLetter n)) (q : ℕ) (g : M.Point ℤ) : ℂ :=
  letI := M.finiteIndex
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    finiteWordOrderTerm (fun z : Fin n → ZMod q => (M.wordPoint w z).coord) q (fun i => (g.coord i : ZMod q))

theorem finiteWordDensity {n r : ℕ} [NeZero r] (w : List (SignedLetter n)) (g : M.Point ℤ) :
    letI := M.finiteIndex
    (∑ q ∈ r.divisors, M.canonicalWordOrderTerm w q g) =
      ((r : ℂ)^n)⁻¹*(r : ℂ)^Fintype.card M.Index*
        (finiteFiberCard (fun z : Fin n → ZMod r => (M.wordPoint w z).coord) (fun i => (g.coord i : ZMod r)) : ℂ) := by
  classical
  letI := M.finiteIndex
  have he := finiteWordDensity_by_order (F := fun z : Fin n → ZMod r => (M.wordPoint w z).coord)
    (g := fun i => (g.coord i : ZMod r))
  rw [Fintype.card_fin] at he
  rw [← he]
  apply sum_congr rfl
  intro q hq
  have h := (Nat.mem_divisors.mp hq).1
  have hq₀ : q ≠ 0 := fun e => by subst q; simpa [NeZero.ne r] using h
  letI : NeZero q := ⟨hq₀⟩
  have hg : reduceCoordinates h M.Index (fun i => (g.coord i : ZMod r)) = fun i => (g.coord i : ZMod q) := by
    funext i
    change ZMod.castHom h (ZMod q) (g.coord i : ZMod r) = (g.coord i : ZMod q)
    exact map_intCast _ _
  unfold canonicalWordOrderTerm
  rw [dif_neg hq₀,finiteWordOrderTerm_reduce h (fun z : Fin n → ZMod r => (M.wordPoint w z).coord)
    (fun z : Fin n → ZMod q => (M.wordPoint w z).coord) (M.wordPoint_reduceCoordinates h w),hg]

theorem canonicalWordOrderTerm_one {n : ℕ} (w : List (SignedLetter n)) (g : M.Point ℤ) :
    M.canonicalWordOrderTerm w 1 g = 1 := by
  classical
  letI := M.finiteIndex
  letI : NeZero (1 : ℕ) := ⟨by decide⟩
  unfold canonicalWordOrderTerm finiteWordOrderTerm
  rw [dif_neg Nat.one_ne_zero]
  have horder (a : M.Index → ZMod 1) : addOrderOf a = 1 := by
    have h : a = 0 := Subsingleton.elim _ _
    rw [h,addOrderOf_zero]
  have hchar (a b : M.Index → ZMod 1) : finiteCoordinateCharacter a b = 1 := by
    have h : b = 0 := Subsingleton.elim _ _
    simp [h,finiteCoordinateCharacter]
  simp [horder,completeWordCharacter,hchar,Fintype.card_fun,ZMod.card]

end GradedModel

end NilpotentActions
end

noncomputable section
open List
namespace NilpotentActions

theorem sublist_of_alternating_length (a b : List Bool) (hb : b.IsChain (· ≠ ·))
    (hlen : 2*a.length ≤ b.length) : a <+ b := by
  induction a generalizing b with
  | nil => exact List.nil_sublist _
  | cons x a ih =>
    cases b with
    | nil => simp at hlen
    | cons y b =>
      cases b with
      | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
      | cons z b =>
        have htail := ih b hb.tail.tail (by simp only [List.length_cons] at hlen; omega)
        have hyz := (List.isChain_cons_cons.mp hb).1
        by_cases hxy : x = y
        · subst y
          exact (htail.cons z).cons_cons x
        · have hxz : x = z := by cases x <;> cases y <;> cases z <;> simp_all
          subst z
          exact (htail.cons_cons x).cons y

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

private theorem coordinateAxis_zero_int (i : M.Index) : M.coordinateAxis i (0 : ℤ) = 1 := by
  change M.coordinateAxis i (0 : ℤ) = M.origin
  ext j
  simp [coordinateAxis,origin]

private theorem coordinateAxis_neg_int (i : M.Index) (hi : i = M.xIndex ∨ i = M.yIndex) (s : ℤ) :
    M.coordinateAxis i (-s) = (M.coordinateAxis i s)⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  have he := M.coordinateAxis_add i hi s (-s)
  rw [add_neg_cancel,M.coordinateAxis_zero_int] at he
  exact he

private def letterAt {n : ℕ} (a : SignedLetter n) (z : Fin n → ℤ) : M.Point ℤ :=
  a.value (M.coordinateAxis M.xIndex) (M.coordinateAxis M.yIndex) z

private theorem letterAt_zero {n : ℕ} (a : SignedLetter n) (z : Fin n → ℤ) (h : z a.index = 0) :
    M.letterAt a z = 1 := by
  rcases a with ⟨i,x,e⟩
  cases x <;> cases e <;> simp [letterAt,SignedLetter.value,h,M.coordinateAxis_zero_int]

private theorem letterAt_aligned {n m : ℕ} (a : SignedLetter n) (b : SignedLetter m)
    (h : a.yAxis = b.yAxis) (z : Fin n → ℤ) (u : Fin m → ℤ)
    (hz : z a.index = (if a.positive = b.positive then 1 else -1)*u b.index) :
    M.letterAt a z = M.letterAt b u := by
  rcases a with ⟨i,x,e⟩
  rcases b with ⟨j,y,f⟩
  change x = y at h
  subst y
  have hX := M.coordinateAxis_neg_int M.xIndex (Or.inl rfl)
  have hY := M.coordinateAxis_neg_int M.yIndex (Or.inr rfl)
  cases x <;> cases e <;> cases f <;> simp_all [letterAt,SignedLetter.value]

private theorem wordPoint_cons_int {n : ℕ} (a : SignedLetter n) (w : List (SignedLetter n)) (z : Fin n → ℤ) :
    M.wordPoint (a::w) z = M.letterAt a z*M.wordPoint w z := rfl

private theorem wordPoint_congr_int {n : ℕ} (w : List (SignedLetter n)) {z z' : Fin n → ℤ}
    (h : ∀ a ∈ w, z a.index = z' a.index) : M.wordPoint w z = M.wordPoint w z' := by
  unfold wordPoint signedWordValue
  congr 1
  apply List.map_congr_left
  intro a ha
  simp only [SignedLetter.value,h a ha]

private def insertSignedParameter {n m : ℕ} (a : SignedLetter n) (b : SignedLetter m) :
    (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
  (LinearMap.single ℤ (fun _ : Fin n => ℤ) a.index).comp
    ((if a.positive = b.positive then (1 : ℤ) else -1) • LinearMap.proj b.index)

private theorem insertSignedParameter_apply {n m : ℕ} (a : SignedLetter n) (b : SignedLetter m) (r : Fin m → ℤ) :
    insertSignedParameter a b r = Pi.single a.index ((if a.positive = b.positive then 1 else -1)*r b.index) := by
  by_cases h : a.positive = b.positive <;> simp [insertSignedParameter,h]
  funext i
  by_cases hi : i = a.index <;> simp [Pi.single_apply,hi]

private theorem embedChosenWord {n m : ℕ} {w inner : List (SignedLetter n)} (hsub : inner <+ w)
    (hn : (w.map SignedLetter.index).Nodup) (target : List (SignedLetter m))
    (ht : inner.map SignedLetter.yAxis = target.map SignedLetter.yAxis) :
    ∃ D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ),
      (∀ i ∉ w.map SignedLetter.index, ∀ r, D r i = 0) ∧ ∀ r, M.wordPoint w (D r) = M.wordPoint target r := by
  induction hsub generalizing target with
  | slnil =>
    cases target with
    | nil => exact ⟨0,fun _ _ _ => rfl,fun _ => rfl⟩
    | cons a as => simp at ht
  | @cons u w a hsub ih =>
    have hn' : a.index ∉ w.map SignedLetter.index ∧ (w.map SignedLetter.index).Nodup := by simpa using hn
    obtain ⟨D,hD,he⟩ := ih hn'.2 target ht
    refine ⟨D,fun i hi => hD i (fun hi' => hi (by simp [hi'])),fun r => ?_⟩
    rw [wordPoint_cons_int,M.letterAt_zero a _ (hD _ hn'.1 r),one_mul,he]
  | @cons_cons u w a hsub ih =>
    cases target with
    | nil => simp at ht
    | cons b tail =>
      have ht' : a.yAxis = b.yAxis ∧ u.map SignedLetter.yAxis = tail.map SignedLetter.yAxis := by simpa using ht
      have hn' : a.index ∉ w.map SignedLetter.index ∧ (w.map SignedLetter.index).Nodup := by simpa using hn
      obtain ⟨D,hD,he⟩ := ih hn'.2 tail ht'.2
      let E := insertSignedParameter a b
      refine ⟨D+E,?_ ,?_⟩
      · intro i hi r
        have hia : i ≠ a.index := fun e => hi (by simp [e])
        have hiw : i ∉ w.map SignedLetter.index := fun h => hi (by simp [h])
        simp [E,insertSignedParameter_apply,Pi.single_apply,hia,hD _ hiw r]
      · intro r
        rw [M.wordPoint_cons_int,M.wordPoint_cons_int]
        have hfirst : M.letterAt a ((D+E) r) = M.letterAt b r := by
          apply M.letterAt_aligned a b ht'.1
          simp [E,insertSignedParameter_apply,hD _ hn'.1 r]
        have htail : M.wordPoint w ((D+E) r) = M.wordPoint w (D r) := by
          apply M.wordPoint_congr_int
          intro c hc
          have hca : c.index ≠ a.index := fun e => hn'.1 (List.mem_map.mpr ⟨c,hc,e⟩)
          simp [E,insertSignedParameter_apply,Pi.single_apply,hca]
        rw [hfirst,htail,he]

theorem embedSignedWord {n m : ℕ} (w : List (SignedLetter n)) (target : List (SignedLetter m))
    (hn : (w.map SignedLetter.index).Nodup) {alts : List Bool}
    (ha : alts <+ w.map SignedLetter.yAxis) (hc : alts.IsChain (· ≠ ·)) (hlen : 2*target.length ≤ alts.length) :
    ∃ D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ), ∀ r, M.wordPoint w (D r) = M.wordPoint target r := by
  have hsub := (sublist_of_alternating_length (target.map SignedLetter.yAxis) alts hc (by simpa using hlen)).trans ha
  obtain ⟨u,hu,he⟩ := List.sublist_map_iff.mp hsub
  obtain ⟨D,_,h⟩ := M.embedChosenWord hu hn target he.symm
  exact ⟨D,h⟩

private theorem correction_eval_at_zero (i : M.Index) :
    (M.correction i).eval₂ (Int.castRingHom ℤ) 0 = 0 := by
  have hzero : (M.correction i).coeff 0 = 0 := by
    by_contra! h
    obtain ⟨⟨j,hj⟩,_⟩ := M.mixed i 0 h
    exact hj rfl
  change MvPolynomial.eval₂Hom (Int.castRingHom ℤ) 0 (M.correction i) = 0
  rw [MvPolynomial.eval₂Hom_zero]
  exact hzero

theorem coord_product_of_zero_lower (i : M.Index) (a b : M.Point ℤ)
    (ha : ∀ j, M.weight j < M.weight i → a.coord j = 0) (hb : ∀ j, M.weight j < M.weight i → b.coord j = 0) :
    (a*b).coord i = a.coord i+b.coord i := by
  change a.coord i+b.coord i+(M.correction i).eval₂ (Int.castRingHom ℤ) (Sum.elim a.coord b.coord) = _
  have he := M.correction_eval_congr_below i (x := Sum.elim a.coord b.coord) (y := (0 : M.Index ⊕ M.Index → ℤ))
    (by rintro (j|j) h; exact ha j h; exact hb j h)
  rw [he,M.correction_eval_at_zero,add_zero]

def copySignedWord {m : ℕ} (word : List (SignedLetter m)) : (k : ℕ) → List (SignedLetter (m*k))
  | 0 => []
  | k+1 => (copySignedWord word k).map (SignedLetter.reindex (Fin.castAdd m)) ++
    word.map (SignedLetter.reindex (Fin.natAdd (m*k)))

theorem copySignedWord_length {m : ℕ} (word : List (SignedLetter m)) (k : ℕ) :
    (copySignedWord word k).length = k*word.length := by
  induction k with
  | zero => simp [copySignedWord]
  | succ k ih => simp [copySignedWord,ih,Nat.succ_mul]

def copyMonomialSum (m : ℕ) : (k : ℕ) → (Fin (m*k) → ℤ) → ℤ
  | 0, _ => 0
  | k+1, r => copyMonomialSum m k (r ∘ Fin.castAdd m)+∏ l, r (Fin.natAdd (m*k) l)

theorem wordPoint_copy_cons {m : ℕ} (word : List (SignedLetter m)) (k : ℕ) (r : Fin (m*(k+1)) → ℤ) :
    M.wordPoint (copySignedWord word (k+1)) r =
      M.wordPoint (copySignedWord word k) (r ∘ Fin.castAdd m)*M.wordPoint word (r ∘ Fin.natAdd (m*k)) := by
  simp only [copySignedWord,wordPoint,signedWordValue_append,signedWordValue_reindex]

open scoped Classical in
theorem copy_word_leading {n : ℕ} (word : List (SignedLetter n)) (i : M.Index) (c : ℤ)
    (hw : ∀ r : Fin n → ℤ, ∀ j, M.weight j ≤ M.weight i →
      (M.wordPoint word r).coord j = if j = i then c*∏ l, r l else 0) :
    ∀ (k : ℕ) (r : Fin (n*k) → ℤ) j, M.weight j ≤ M.weight i →
      (M.wordPoint (copySignedWord word k) r).coord j = if j = i then c*copyMonomialSum n k r else 0 := by
  intro k
  induction k with
  | zero =>
    intro r j _
    change (0 : ℤ) = if j = i then c*0 else 0
    simp
  | succ k ih =>
    intro r j hj
    rw [wordPoint_copy_cons]
    have hlow (a : M.Index) (hla : M.weight a < M.weight j) : a ≠ i :=
      fun h => (Nat.not_lt_of_ge hj) (h ▸ hla)
    have h₁ (a : M.Index) (hla : M.weight a < M.weight j) :
        (M.wordPoint (copySignedWord word k) (r ∘ Fin.castAdd n)).coord a = 0 := by
      rw [ih _ _ (hla.le.trans hj),if_neg (hlow a hla)]
    have h₂ (a : M.Index) (hla : M.weight a < M.weight j) :
        (M.wordPoint word (r ∘ Fin.natAdd (n*k))).coord a = 0 := by
      rw [hw _ _ (hla.le.trans hj),if_neg (hlow a hla)]
    rw [M.coord_product_of_zero_lower j _ _ h₁ h₂,ih _ _ hj,hw _ _ hj]
    by_cases h : j = i <;> simp [h,copyMonomialSum,mul_add]

section Translated

open Finset MvPolynomial PolynomialDifferences

def linearInputPolynomial {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (i : Fin n) :
    MvPolynomial (Fin m) ℝ :=
  ∑ j : Fin m, C ((D (Pi.single j 1) i : ℤ) : ℝ)*X j

theorem totalDegree_linearInputPolynomial {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (i : Fin n) :
    (linearInputPolynomial D i).totalDegree ≤ 1 := by
  unfold linearInputPolynomial
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

theorem totalDegree_substituteLinear_le {n m : ℕ} (u : Fin n → MvPolynomial (Fin m) ℝ)
    (hu : ∀ i, (u i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) ℝ) :
    (eval₂Hom C u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro k hk
  rw [eval₂Hom_monomial]
  have hprod : (∏ i ∈ k.support, u i^k i).totalDegree ≤ ∑ i ∈ k.support, k i := by
    refine (totalDegree_finsetProd _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (k i) (hu i))
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C,zero_add]
    exact hprod.trans (le_totalDegree hk))

theorem translate_linear_degree {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    (eval₂Hom C (fun i => C (z i)+linearInputPolynomial D i) p-
      eval₂Hom C (linearInputPolynomial D) p).totalDegree ≤ p.totalDegree-1 := by
  let E := eval₂Hom C (linearInputPolynomial D)
  have hc : E.comp C = C := by ext; simp [E]
  have hE : E (translatePolynomial z p) = eval₂Hom C (fun i => C (z i)+linearInputPolynomial D i) p := by
    change E (eval₂Hom C (fun i => X i+C (z i)) p) = _
    rw [map_eval₂Hom, hc]
    simp [E,add_comm]
  rw [← hE,← map_sub]
  exact (totalDegree_substituteLinear_le _ (totalDegree_linearInputPolynomial D) _).trans
    (totalDegree_differencePolynomial_le z p)

theorem wordPolynomial_translated_degree {n m : ℕ} (w : List (SignedLetter n)) (i : M.Index)
    (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (z : Fin n → ℝ) :
    let p := MvPolynomial.map (Int.castRingHom ℝ) (M.wordPolynomial w i)
    (eval₂Hom C (fun a => C (z a)+linearInputPolynomial D a) p-
      eval₂Hom C (linearInputPolynomial D) p).totalDegree ≤ M.weight i-1 := by
  dsimp only
  exact (translate_linear_degree D _ z).trans (Nat.sub_le_sub_right
    (((M.wordPolynomial_homogeneous w i).map (Int.castRingHom ℝ)).totalDegree_le) 1)

end Translated

open scoped Classical in
theorem embedBracket [M.BracketLaws] : ∃ B : ℕ, 0 < B ∧
    ∀ (K n : ℕ) (w : List (SignedLetter n)) (i : M.Index) (alts : List Bool),
      (w.map SignedLetter.index).Nodup → alts <+ w.map SignedLetter.yAxis → alts.IsChain (· ≠ ·) → B*K ≤ alts.length →
      ∃ (t : BracketTree) (c : ℤ) (D : (Fin (t.leaves*K) → ℤ) →ₗ[ℤ] (Fin n → ℤ)),
        t.leaves = M.weight i ∧ c ≠ 0 ∧
        ∀ r j, M.weight j ≤ M.weight i →
          (M.wordPoint w (D r)).coord j = if j = i then c*copyMonomialSum t.leaves K r else 0 := by
  letI := M.finiteIndex
  choose t c hle hne hlead using fun i => M.bracketLeading i
  let L := (Finset.univ : Finset M.Index).sup (fun i => (t i).signedWord.length)
  refine ⟨2*L+1,by omega,?_⟩
  intro K n w i alts hn ha hc hlen
  let v := copySignedWord (t i).signedWord K
  have hlen' : 2*v.length ≤ alts.length := by
    have hi : (t i).signedWord.length ≤ L := Finset.le_sup (f := fun i => (t i).signedWord.length) (Finset.mem_univ i)
    have he : 2*v.length = (2*(t i).signedWord.length)*K := by dsimp [v]; rw [copySignedWord_length]; ring
    rw [he]
    exact (Nat.mul_le_mul_right K (by omega)).trans hlen
  obtain ⟨D,hD⟩ := M.embedSignedWord w v hn ha hc hlen'
  refine ⟨t i,c i,D,hle i,hne i,?_⟩
  intro r j hj
  rw [hD]
  exact M.copy_word_leading (t i).signedWord i (c i) (hlead i) K r j hj

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset AddChar
open scoped Classical
namespace NilpotentActions

private theorem univ_eq_univ_of_fintype {X : Type*} (F G : Fintype X) :
    @Finset.univ X F = @Finset.univ X G :=
  congrArg (@Finset.univ X) (Subsingleton.elim F G)

section FourierExpansion

variable {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]

theorem norm_finiteCoordinateCharacter (a x : ι → ZMod q) : ‖finiteCoordinateCharacter a x‖ = 1 := by
  simp [finiteCoordinateCharacter,norm_prod,ZMod.stdAddChar_apply]

def finiteFourierCoefficient (f : (ι → ZMod q) → ℂ) (a : ι → ZMod q) : ℂ :=
  ((q : ℂ)^Fintype.card ι)⁻¹*∑ y : ι → ZMod q, f y*finiteCoordinateCharacter a (-y)

theorem norm_finiteFourierCoefficient_le (f : (ι → ZMod q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (a : ι → ZMod q) : ‖finiteFourierCoefficient f a‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold finiteFourierCoefficient
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  have hsum : ‖∑ y : ι → ZMod q, f y*finiteCoordinateCharacter a (-y)‖ ≤ (q : ℝ)^Fintype.card ι := by
    apply (norm_sum_le _ _).trans
    have ht := sum_le_sum (s := (univ : Finset (ι → ZMod q)))
        (f := fun y => ‖f y*finiteCoordinateCharacter a (-y)‖) (g := fun _ => (1 : ℝ)) fun y _ => by
      rw [norm_mul,norm_finiteCoordinateCharacter,mul_one]
      exact hf y
    simpa [Fintype.card_fun,ZMod.card] using ht
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ (pow_ne_zero _ hq.ne'))

theorem finiteFourierCoefficient_l1 (f : (ι → ZMod q) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ a, ‖finiteFourierCoefficient f a‖) ≤ (q : ℝ)^Fintype.card ι := by
  have h := sum_le_sum (s := (univ : Finset (ι → ZMod q))) (g := fun _ => (1 : ℝ))
    fun a _ => norm_finiteFourierCoefficient_le f hf a
  simpa [Fintype.card_fun,ZMod.card] using h

theorem finiteFourier_inversion (f : (ι → ZMod q) → ℂ) (x : ι → ZMod q) :
    (∑ a : ι → ZMod q, finiteFourierCoefficient f a*finiteCoordinateCharacter a x) = f x := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let N := (q : ℂ)^Fintype.card ι
  have h₁ (a : ι → ZMod q) : finiteFourierCoefficient f a*finiteCoordinateCharacter a x =
      N⁻¹*∑ y : ι → ZMod q, f y*finiteCoordinateCharacter a (x-y) := by
    rw [finiteFourierCoefficient,mul_assoc,sum_mul]
    apply congrArg (fun z => N⁻¹*z)
    apply sum_congr rfl
    intro y _
    rw [mul_assoc,← finiteCoordinateCharacter_add,sub_eq_add_neg,add_comm (-y) x]
  simp_rw [h₁]
  rw [← mul_sum,sum_comm]
  have h₂ (y : ι → ZMod q) : (∑ a : ι → ZMod q, f y*finiteCoordinateCharacter a (x-y)) =
      if y = x then f y*N else 0 := by
    have hn : (∑ a : ι → ZMod q, finiteCoordinateCharacter a (x-y)) = if x-y = 0 then N else 0 := by
      exact finiteCoordinateCharacter_sum (x-y)
    rw [← mul_sum,hn]
    by_cases he : y = x
    · subst y
      simp [N]
    · have he' : x-y ≠ 0 := fun h => he (sub_eq_zero.mp h).symm
      simp [he,he']
  simp_rw [h₂]
  rw [sum_ite_eq',if_pos (mem_univ x),mul_comm (f x) N,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq),one_mul]

end FourierExpansion

theorem phase_div_intCast {q : ℕ} [NeZero q] (k : ℤ) : phase ((k : ℝ)/q) = ZMod.stdAddChar (k : ZMod q) := by
  rw [ZMod.stdAddChar_coe,phase]
  congr 1
  push_cast
  ring

theorem phase_finite_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) : phase (∑ i ∈ s, x i) = ∏ i ∈ s, phase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem residualFrequency_bound {q w : ℕ} (hq : 0 < q) {t θ H : ℝ} (ht : 0 ≤ t)
    (h : t^w*distanceToInteger ((q : ℝ)*θ) ≤ H) :
    t^w*|θ-(round ((q : ℝ)*θ) : ℝ)/(q : ℝ)| ≤ H := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := zero_lt_one.trans_le hq₁
  have he : θ-(round ((q : ℝ)*θ) : ℝ)/(q : ℝ) =
      ((q : ℝ)*θ-(round ((q : ℝ)*θ) : ℝ))/(q : ℝ) := by field_simp <;> ring
  rw [he,abs_div,abs_of_pos hq₀]
  apply (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hq₁) (pow_nonneg ht _)).trans
  exact h

theorem splitHigher {ι κ : Type*} [Fintype κ] {q : ℕ} [NeZero q] (s : Finset ι)
    (w : ι → ℕ) (θ : ι → ℝ) (t H : ℝ) (ht : 0 ≤ t)
    (hθ : ∀ i ∈ s, t^w i*distanceToInteger ((q : ℝ)*θ i) ≤ H)
    (F : (κ → ℤ) → ι → ℤ) (Fq : (κ → ZMod q) → ι → ZMod q)
    (hF : ∀ r i, (F r i : ZMod q) = Fq (fun k => (r k : ZMod q)) i) :
    ∃ (p : ι → ℤ) (η : ι → ℝ) (c : (κ → ZMod q) → ℂ),
      (∀ i, θ i = (p i : ℝ)/(q : ℝ)+η i) ∧ (∀ i ∈ s, t^w i*|η i| ≤ H) ∧
      (∀ a, ‖c a‖ ≤ 1) ∧ (∑ a, ‖c a‖) ≤ (q : ℝ)^Fintype.card κ ∧
      ∀ r, phase (∑ i ∈ s, θ i*(F r i : ℝ)) =
        (∑ a, c a*finiteCoordinateCharacter a (fun k => (r k : ZMod q))) *
          phase (∑ i ∈ s, η i*(F r i : ℝ)) := by
  let p (i : ι) := round ((q : ℝ)*θ i)
  let η (i : ι) := θ i-(p i : ℝ)/(q : ℝ)
  let f (r : κ → ZMod q) : ℂ := ZMod.stdAddChar (∑ i ∈ s, (p i : ZMod q)*Fq r i)
  have hnorm (r : κ → ZMod q) : ‖f r‖ ≤ 1 := by simp [f,ZMod.stdAddChar_apply]
  have he (i : ι) : θ i = (p i : ℝ)/(q : ℝ)+η i := by dsimp [η]; ring
  refine ⟨p,η,finiteFourierCoefficient f,he,fun i hi => residualFrequency_bound (NeZero.pos q) ht (hθ i hi),
    norm_finiteFourierCoefficient_le f hnorm,finiteFourierCoefficient_l1 f hnorm,?_⟩
  intro r
  rw [finiteFourier_inversion]
  have hsplit : (∑ i ∈ s, θ i*(F r i : ℝ)) =
      ((∑ i ∈ s, (p i * F r i : ℤ)) : ℝ)/(q : ℝ)+(∑ i ∈ s, η i*(F r i : ℝ)) := by
    push_cast
    rw [sum_div,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [he i]; ring
  rw [hsplit,phase_add,← Int.cast_sum,phase_div_intCast]
  congr 1
  simp [f,hF]

theorem linearMap_apply_integer_box {n m : ℕ} (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (r : Fin m → ℤ) (i : Fin n) :
    D r i = ∑ j : Fin m, r j*D (Pi.single j 1) i := by
  have he : (∑ j : Fin m, r j • Pi.single j (1 : ℤ)) = r := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,mul_ite,eq_comm]
  have hd := congrArg (fun a => D a i) he
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hd.symm

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem wordPoint_cast_int {R : Type*} [CommRing R] {n : ℕ} (w : List (SignedLetter n)) (r : Fin n → ℤ) (i : M.Index) :
    ((M.wordPoint w r).coord i : R) = (M.wordPoint w (fun j => (r j : R))).coord i := by
  change Int.castRingHom R ((M.wordPoint w r).coord i) = _
  rw [← M.eval_wordPolynomial, MvPolynomial.hom_eval₂]
  have he : (Int.castRingHom R).comp (Int.castRingHom ℤ) = Int.castRingHom R := by ext a; simp
  rw [he]
  exact M.eval_wordPolynomial w (fun j => (r j : R)) i

theorem splitHigher_word {n m q : ℕ} [NeZero q] (letters : List (SignedLetter n))
    (z : Fin n → ℤ) (D : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (s : Finset M.Index)
    (θ : M.Index → ℝ) {t H : ℝ} (ht : 0 < t)
    (hθ : ∀ i ∈ s, t^M.weight i*distanceToInteger ((q : ℝ)*θ i) ≤ H) :
    ∃ (p : M.Index → ℤ) (η : M.Index → ℝ) (c : (Fin m → ZMod q) → ℂ),
      (∀ i, θ i = (p i : ℝ)/(q : ℝ)+η i) ∧ (∀ i ∈ s, t^M.weight i*|η i| ≤ H) ∧
      (∀ a, ‖c a‖ ≤ 1) ∧ (∑ a, ‖c a‖) ≤ (q : ℝ)^m ∧
      ∀ r : Fin m → ℤ, phase (∑ i ∈ s, θ i*((M.wordPoint letters (z+D r)).coord i : ℝ)) =
        (∑ a, c a*finiteCoordinateCharacter a (fun k => (r k : ZMod q))) *
          phase (∑ i ∈ s, (t^M.weight i*η i) *
            (M.wordPoint letters (fun k => ((z+D r) k : ℝ)/t)).coord i) := by
  let F (r : Fin m → ℤ) := (M.wordPoint letters (z+D r)).coord
  let Fq (r : Fin m → ZMod q) :=
    (M.wordPoint letters (fun i => (z i : ZMod q)+∑ k : Fin m, r k*(D (Pi.single k 1) i : ZMod q))).coord
  have hF (r : Fin m → ℤ) (i : M.Index) : (F r i : ZMod q) = Fq (fun k => (r k : ZMod q)) i := by
    change ((M.wordPoint letters (z+D r)).coord i : ZMod q) = _
    rw [M.wordPoint_cast_int]
    congr 2
    funext j
    change ((z j+D r j : ℤ) : ZMod q) = _
    rw [linearMap_apply_integer_box D r j]
    push_cast
    rfl
  obtain ⟨p,η,c,hp,hη,hc,hℓ,hphase⟩ := splitHigher s M.weight θ t H ht.le hθ F Fq hF
  have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
  rw [hcard] at hℓ
  refine ⟨p,η,c,hp,hη,hc,?_,?_⟩
  · convert hℓ using 2 <;> apply univ_eq_univ_of_fintype
  intro r
  change phase (∑ i ∈ s, θ i*(F r i : ℝ)) = _
  rw [hphase r]
  have he : (∑ i ∈ s, η i*(F r i : ℝ)) = ∑ i ∈ s, (t^M.weight i*η i) *
      (M.wordPoint letters (fun k => ((z+D r) k : ℝ)/t)).coord i := by
    apply sum_congr rfl
    intro i _
    change η i*((M.wordPoint letters (z+D r)).coord i : ℝ) = _
    rw [M.wordPoint_cast_int]
    have hscale := M.wordPoint_scale letters (fun k => ((z+D r) k : ℝ)/t) t
    have hargs : (fun k => t*(((z+D r) k : ℝ)/t)) = fun k => ((z+D r) k : ℝ) := by
      funext j
      field_simp
    rw [hargs] at hscale
    rw [hscale]
    simp only [dilate]
    ring
  rw [he]
  congr 2 <;> apply univ_eq_univ_of_fintype

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem phase_integerInterval_bound (T : ℕ) (hT : 0 < T) (l u : ℤ) (ξ : ℝ)
    (hsize : (Icc l u).card ≤ T) :
    ‖∑ r ∈ Icc l u, phase ((r : ℝ)*ξ)‖/(T : ℝ) ≤ geometricCutoff T ξ := by
  rw [Int.card_Icc] at hsize
  rw [Int.Icc_eq_finset_map,sum_map]
  simpa [geometricCutoff,Int.cast_add] using
    phase_interval_bound T (u+1-l).toNat hsize hT l ξ

theorem phase_rectangle_factor {K : ℕ} (I : Fin K → Finset ℤ) (β : ℝ) (ξ : Fin K → ℝ) :
    (∑ r ∈ Fintype.piFinset I, phase (β+∑ j, ξ j*(r j : ℝ))) =
      phase β*∏ j : Fin K, ∑ k ∈ I j, phase ((k : ℝ)*ξ j) := by
  simp_rw [phase_add,phase_finite_sum]
  rw [← mul_sum,prod_univ_sum]
  apply congrArg (phase β * ·)
  exact sum_congr rfl fun r _ => prod_congr rfl fun _ _ => by rw [mul_comm]

theorem phase_column_rectangle_bound {K T : ℕ} (hT : 0 < T) (l u : Fin K → ℤ)
    (hsub : ∀ j, Icc (l j) (u j) ⊆ Icc (1 : ℤ) T) (β : ℝ) (ξ : Fin K → ℝ) :
    ‖∑ r ∈ columnBox K T, if r ∈ Fintype.piFinset (fun j => Icc (l j) (u j))
        then phase (β+∑ j, ξ j*(r j : ℝ)) else 0‖ / (T : ℝ)^K ≤
      ∏ j : Fin K, geometricCutoff T (ξ j) := by
  let I (j : Fin K) := Icc (l j) (u j)
  have hS : Fintype.piFinset I ⊆ columnBox K T := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun j => hsub j (Fintype.mem_piFinset.mp hx j)
  have hSize (j : Fin K) : (I j).card ≤ T := by
    have he := card_le_card (hsub j)
    rw [Int.card_Icc] at he
    have hInt : (↑T : ℤ)+1-1 = T := by ring
    simpa only [I,Int.card_Icc,hInt,Int.toNat_natCast] using he
  have he : (∑ r ∈ columnBox K T, if r ∈ Fintype.piFinset I
        then phase (β+∑ j, ξ j*(r j : ℝ)) else 0) =
      ∑ r ∈ Fintype.piFinset I, phase (β+∑ j, ξ j*(r j : ℝ)) := by
    rw [← sum_filter]
    congr 1
    ext r
    rw [mem_filter]
    exact ⟨And.right,fun hr => ⟨hS hr,hr⟩⟩
  rw [he,phase_rectangle_factor,norm_mul,norm_phase,one_mul,norm_prod]
  rw [← show (∏ _j : Fin K, (T : ℝ)) = (T : ℝ)^K by simp,← prod_div_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
    phase_integerInterval_bound T hT (l j) (u j) (ξ j) (hSize j)

end NilpotentActions
end

noncomputable section
open Finset MvPolynomial
open NilpotentActions.PolynomialDifferences
namespace NilpotentActions

def putPhaseColumn {ι κ : Type*} [DecidableEq κ] (z : ι × κ → ℝ)
    (c : κ) (x : ι → ℤ) : ι × κ → ℝ :=
  fun u => if u.2 = c then (x u.1 : ℝ) else z u

def fillPhaseColumns {ι κ : Type*} [DecidableEq κ] :
    {n : ℕ} → (ι × κ → ℝ) → (Fin n → κ) → ColumnTuple (ι → ℤ) n → ι × κ → ℝ
  | 0, z, _, _ => z
  | n+1, z, c, x => fillPhaseColumns (putPhaseColumn z (c 0) x.1) (fun i => c i.succ) x.2

theorem putPhaseColumn_add {ι κ : Type*} [DecidableEq κ] (z : ι × κ → ℝ)
    (c : κ) (x h : ι → ℤ) :
    putPhaseColumn z c (x+h) = putPhaseColumn z c x+columnIncrement c (fun i => (h i : ℝ)) := by
  funext u
  by_cases hu : u.2 = c <;> simp [putPhaseColumn,columnIncrement,hu]

theorem fillPhaseColumns_add {ι κ : Type*} [DecidableEq κ] {n : ℕ}
    (z : ι × κ → ℝ) (c : Fin n → κ) (x : ColumnTuple (ι → ℤ) n)
    (j : κ) (h : ι → ℝ) (hj : ∀ i, c i ≠ j) :
    fillPhaseColumns (z+columnIncrement j h) c x =
      fillPhaseColumns z c x+columnIncrement j h := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change fillPhaseColumns (putPhaseColumn (z+columnIncrement j h) (c 0) x.1)
        (fun i => c i.succ) x.2 =
      fillPhaseColumns (putPhaseColumn z (c 0) x.1) (fun i => c i.succ) x.2+columnIncrement j h
    have hput : putPhaseColumn (z+columnIncrement j h) (c 0) x.1 =
        putPhaseColumn z (c 0) x.1+columnIncrement j h := by
      funext u
      by_cases hu : u.2 = c 0
      · simp [putPhaseColumn,columnIncrement,hu,hj 0]
      · simp [putPhaseColumn,hu]
    rw [hput]
    exact ih _ _ _ fun i => hj i.succ

theorem eval_differencePolynomial {ι : Type*} (z h : ι → ℝ) (p : MvPolynomial ι ℝ) :
    eval z (differencePolynomial h p) = eval (z+h) p-eval z p := by
  have he : (eval z).comp (translatePolynomial h) = eval (z+h) := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp
  rw [differencePolynomial,map_sub]
  exact congrArg (fun r : ℝ => r-eval z p) (DFunLike.congr_fun he p)

def columnBaseTuple {X : Type*} : (n : ℕ) → ColumnTuple (X × X) n → X → ColumnTuple X (n+1)
  | 0, _, x => (x,PUnit.unit)
  | n+1, z, x => (z.1.1,columnBaseTuple n z.2 x)

def columnPathShifts {ι κ : Type*} :
    (n : ℕ) → (Fin (n+1) → κ) → ColumnTuple ((ι → ℤ) × (ι → ℤ)) n → List (κ × (ι → ℝ))
  | 0, _, _ => []
  | n+1, c, w => (c 0,fun i => (w.1.2 i : ℝ)) :: columnPathShifts n (fun i => c i.succ) w.2

theorem columnPathShifts_length {ι κ : Type*} (n : ℕ) (c : Fin (n+1) → κ)
    (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) : (columnPathShifts n c z).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [columnPathShifts,ih]

theorem terminalColumnPhase_eval {ι κ : Type*} [DecidableEq κ] (n : ℕ)
    (c : Fin (n+1) → κ) (hc : Function.Injective c) (b : ι × κ → ℝ) (p : MvPolynomial (ι × κ) ℝ)
    (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) (x : ι → ℤ) :
    terminalColumnPhase n (fun y => eval (fillPhaseColumns b c y) p) z x =
      eval (fillPhaseColumns b c (columnBaseTuple n z x))
        (iteratedDifference (columnDifferences (columnPathShifts n c z)) p) := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    let c' (i : Fin (n+1)) := c i.succ
    have hc' : Function.Injective c' := fun _ _ h => Fin.succ_injective _ (hc h)
    have hne (i : Fin (n+1)) : c' i ≠ c 0 := fun h => Fin.succ_ne_zero _ (hc h)
    let b' := putPhaseColumn b (c 0) z.1.1
    let h := columnIncrement (c 0) (fun i => (z.1.2 i : ℝ))
    have hdiff (y : ColumnTuple (ι → ℤ) (n+1)) :
        eval (fillPhaseColumns b c (z.1.1+z.1.2,y)) p -
          eval (fillPhaseColumns b c (z.1.1,y)) p =
        eval (fillPhaseColumns b' c' y) (differencePolynomial h p) := by
      change eval (fillPhaseColumns (putPhaseColumn b (c 0) (z.1.1+z.1.2)) c' y) p -
        eval (fillPhaseColumns b' c' y) p = _
      rw [putPhaseColumn_add,fillPhaseColumns_add _ _ _ _ _ hne,eval_differencePolynomial]
    change terminalColumnPhase n (fun y =>
        eval (fillPhaseColumns b c (z.1.1+z.1.2,y)) p-
          eval (fillPhaseColumns b c (z.1.1,y)) p) z.2 x =
      eval (fillPhaseColumns b' c' (columnBaseTuple n z.2 x))
        (iteratedDifference (columnDifferences (columnPathShifts n c' z.2)) (differencePolynomial h p))
    rw [show (fun y => _ - _) =
      (fun y => eval (fillPhaseColumns b' c' y) (differencePolynomial h p)) from funext hdiff]
    exact ih c' hc' b' _ z.2

theorem columnPathShifts_map_fst {ι κ : Type*} (n : ℕ) (c : Fin (n+1) → κ)
    (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) :
    (columnPathShifts n c z).map Prod.fst = List.ofFn (fun j : Fin n => c j.castSucc) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [columnPathShifts,List.map_cons,Fin.castSucc_zero]
    rw [ih]
    congr 1

theorem columnPathShifts_nodup {ι κ : Type*} (n : ℕ) (c : Fin (n+1) → κ)
    (hc : Function.Injective c) (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) :
    ((columnPathShifts n c z).map Prod.fst).Nodup := by
  rw [columnPathShifts_map_fst,List.nodup_ofFn]
  exact hc.comp (Fin.castSucc_injective n)

theorem columnPathShifts_finset {ι : Type*} (n : ℕ)
    (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) :
    ((columnPathShifts n id z).map Prod.fst).toFinset = univ.erase (Fin.last n) := by
  rw [columnPathShifts_map_fst]
  ext i
  simp only [List.mem_toFinset,List.mem_ofFn,mem_erase,mem_univ,and_true,id_eq]
  exact Fin.lastCases (by simp) (fun j => ⟨fun _ => Fin.castSucc_ne_last j,fun _ => ⟨j,rfl⟩⟩) i

theorem fillPhaseColumns_last {ι κ : Type*} [DecidableEq κ] (n : ℕ) (c : Fin (n+1) → κ)
    (b : ι × κ → ℝ) (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) (x : ι → ℤ) (i : ι) :
    fillPhaseColumns b c (columnBaseTuple n z x) (i,c (Fin.last n)) = (x i : ℝ) := by
  induction n generalizing b with
  | zero => simp [fillPhaseColumns,columnBaseTuple,putPhaseColumn]
  | succ n ih =>
    simpa only [fillPhaseColumns,columnBaseTuple,Fin.succ_last] using
      ih (fun j => c j.succ) (putPhaseColumn b (c 0) z.1.1) z.2

def columnShiftProduct {ι : Type*} : (n : ℕ) → ColumnTuple (ι → ℤ) n → ι → ℝ
  | 0, _, _ => 1
  | n+1, z, i => (z.1 i : ℝ)*columnShiftProduct n z.2 i

theorem columnFactors_columnPathShifts {ι κ : Type*} (n : ℕ) (c : Fin (n+1) → κ)
    (z : ColumnTuple ((ι → ℤ) × (ι → ℤ)) n) (i : ι) :
    columnFactors (columnPathShifts n c z) i = columnShiftProduct n (columnIncrements n z) i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (z.1.2 i : ℝ)*columnFactors (columnPathShifts n (fun j => c j.succ) z.2) i =
      (z.1.2 i : ℝ)*columnShiftProduct n (columnIncrements n z.2) i
    rw [ih]

theorem terminalColumnPhase_row_products {K n : ℕ} (α : ℝ) (b : Fin K × Fin (n+1) → ℝ)
    (p : MvPolynomial (Fin K × Fin (n+1)) ℝ) (hp : p.totalDegree ≤ n)
    (z : ColumnTuple ((Fin K → ℤ) × (Fin K → ℤ)) n) :
    ∃ β : ℝ, ∀ x : Fin K → ℤ,
      terminalColumnPhase n
        (fun y => eval (fillPhaseColumns b id y) (p+∑ i, C α*rowMonomial i univ)) z x =
        β+∑ i : Fin K, (α*columnShiftProduct n (columnIncrements n z) i)*(x i : ℝ) := by
  let hs := columnPathShifts n id z
  have hlen : hs.length = n := columnPathShifts_length n id z
  obtain ⟨β,hβ⟩ := lastColumnPhase (r := (univ : Finset (Fin K))) (s := univ)
    (last := Fin.last n) (mem_univ _) hs (columnPathShifts_nodup n id Function.injective_id z)
      (columnPathShifts_finset n z) α p (by simpa only [hlen] using hp)
  refine ⟨β,fun x => ?_⟩
  rw [terminalColumnPhase_eval n id Function.injective_id,hβ]
  simp only [map_add,MvPolynomial.eval_C,map_sum,map_mul,MvPolynomial.eval_X,
    hs,columnFactors_columnPathShifts]
  have he (i : Fin K) :
      fillPhaseColumns b id (columnBaseTuple n z x) (i,Fin.last n) = (x i : ℝ) :=
    fillPhaseColumns_last n id b z x i
  simp_rw [he]

theorem finiteMean_displacementBox_rows (K T : ℕ) (f : Fin K → ℤ → ℝ) :
    finiteMean (displacementBox K T) (fun x => ∏ j, f j (x j)) =
      ∏ j : Fin K, finiteMean (differenceInterval T) (f j) := by
  change finiteMean (Fintype.piFinset (fun _ : Fin K => differenceInterval T))
    (fun x => ∏ j, f j (x j)) = _
  rw [finiteMean,Fintype.card_piFinset_const,← prod_univ_sum]
  simp only [finiteMean,Nat.cast_pow]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow]

theorem cutoffAverage_columnTuple (K T n : ℕ) (ξ : Fin K → ℝ) :
    finiteMean (columnTupleBox (displacementBox K T) n)
      (fun z => ∏ j, geometricCutoff T (ξ j*columnShiftProduct n z j)) =
      ∏ j, cutoffAverage T n (ξ j) := by
  induction n generalizing ξ with
  | zero => simp [finiteMean,columnTupleBox,columnShiftProduct,cutoffAverage]
  | succ n ih =>
    change finiteMean ((displacementBox K T) ×ˢ columnTupleBox (displacementBox K T) n)
      (fun z => ∏ j, geometricCutoff T (ξ j*((z.1 j : ℝ)*columnShiftProduct n z.2 j))) = _
    rw [finiteMean_product]
    have he (x : Fin K → ℤ) :
        finiteMean (columnTupleBox (displacementBox K T) n) (fun y =>
          ∏ j, geometricCutoff T (ξ j*((x j : ℝ)*columnShiftProduct n y j))) =
        ∏ j, cutoffAverage T n ((x j : ℝ)*ξ j) := by
      rw [← ih (fun j => (x j : ℝ)*ξ j)]
      exact finiteMean_congr _ fun y _ => prod_congr rfl fun j _ => by
        congr 1
        ring
    simp_rw [he]
    rw [finiteMean_displacementBox_rows K T (fun j x => cutoffAverage T n ((x : ℝ)*ξ j))]
    apply prod_congr rfl
    intro i _
    rw [cutoffAverage,finiteMean,← sum_div,div_eq_inv_mul]

theorem rectDifference {K T n : ℕ} (hT : 0 < T) (α : ℝ)
    (p : MvPolynomial (Fin K × Fin (n+1)) ℝ) (hp : p.totalDegree ≤ n)
    (l u : Fin (n+1) → Fin K → ℤ)
    (hsub : ∀ j k, Icc (l j k) (u j k) ⊆ Icc (1 : ℤ) T) :
    let mask (j : Fin (n+1)) (x : Fin K → ℤ) : ℝ :=
      if x ∈ Fintype.piFinset (fun k => Icc (l j k) (u j k)) then 1 else 0
    let P (_ : Unit) (z : ColumnTuple (Fin K → ℤ) (n+1)) :=
      eval (fillPhaseColumns (fun _ => 0) id z) (p+∑ i, C α*rowMonomial i univ)
    ‖rectangularBoxMean ({()} : Finset Unit) (columnBox K T) mask (fun _ => 1) P‖^(2^n) ≤
      (3 : ℝ)^(K*(2^n-1))*(cutoffAverage T n α)^K := by
  intro mask P
  have hB : (columnBox K T).Nonempty := by
    have hc := columnBox_card K T
    rw [← card_pos,hc]
    exact pow_pos hT _
  have hD : (displacementBox K T).Nonempty := by
    rw [← card_pos,displacementBox_card]
    positivity
  have hmask (j : Fin (n+1)) (x : Fin K → ℤ) : mask j x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [mask]
    split <;> norm_num
  let G (z : ColumnTuple (Fin K → ℤ) n) := ∏ i, geometricCutoff T (α*columnShiftProduct n z i)
  have hG (i : Unit) (hi : i ∈ ({()} : Finset Unit)) (z : ColumnTuple ((Fin K → ℤ) × (Fin K → ℤ)) n)
      (hz : z ∈ columnTupleBox ((columnBox K T) ×ˢ (displacementBox K T)) n) :
      ‖finiteMean (columnBox K T) (fun x =>
        (mask (Fin.last n) x : ℂ)*phase (terminalColumnPhase n (P i) z x))‖ ≤
        G (columnIncrements n z) := by
    obtain ⟨β,hβ⟩ := terminalColumnPhase_row_products α (fun _ => 0) p hp z
    change ‖finiteMean (columnBox K T) (fun x => (mask (Fin.last n) x : ℂ)*
      phase (terminalColumnPhase n
        (fun y => eval (fillPhaseColumns (fun _ => 0) id y) (p+∑ i, C α*rowMonomial i univ)) z x))‖ ≤ _
    simp_rw [hβ]
    unfold finiteMean G
    rw [norm_mul,norm_inv,Complex.norm_natCast,columnBox_card,Nat.cast_pow,← div_eq_inv_mul]
    simp_rw [show ∀ x : Fin K → ℤ, (mask (Fin.last n) x : ℂ)*
        phase (β+∑ j, (α*columnShiftProduct n (columnIncrements n z) j)*(x j : ℝ)) =
      if x ∈ Fintype.piFinset (fun k => Icc (l (Fin.last n) k) (u (Fin.last n) k)) then
        phase (β+∑ j, (α*columnShiftProduct n (columnIncrements n z) j)*(x j : ℝ)) else 0 by
      intro x
      dsimp only [mask]
      split <;> simp]
    exact phase_column_rectangle_bound hT (l (Fin.last n)) (u (Fin.last n)) (hsub (Fin.last n)) β _
  have h := rectangularBoxMean_of_terminal_bound (columnBox K T) (displacementBox K T) hB hD
    (fun _ hx _ hy => sub_mem_displacementBox hx hy) n _ (singleton_nonempty ()) mask hmask
    (fun _ => 1) (fun _ => by simp) P G hG
  refine h.trans ?_
  have hFact : finiteMean (columnTupleBox (displacementBox K T) n) G = (cutoffAverage T n α)^K := by
    simpa only [G,prod_const,card_univ,Fintype.card_fin] using cutoffAverage_columnTuple K T n (fun _ => α)
  rw [hFact,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (displacementBox_cost K hT) _)
    (pow_nonneg (cutoffAverage_nonneg T n α) _)

end NilpotentActions
end
