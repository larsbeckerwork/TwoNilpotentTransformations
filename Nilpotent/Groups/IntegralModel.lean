module

public import Nilpotent.Groups.LyndonBrackets

/-!
# Integral model
-/

@[expose] public section

noncomputable section
open Finset
open scoped Lie
namespace NilpotentActions.WordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

def gradedSlice {W : Type*} (degree : W → ℕ) (j : ℕ) : MonoidAlgebra ℚ W →ₗ[ℚ] MonoidAlgebra ℚ W where
  toFun a := MonoidAlgebra.ofCoeff (a.coeff.filter (fun w => degree w = j))
  map_add' a b := by rw [MonoidAlgebra.coeff_add,Finsupp.filter_add,MonoidAlgebra.ofCoeff_add]
  map_smul' c a := by
    change MonoidAlgebra.ofCoeff (((c • a).coeff).filter _) = c • MonoidAlgebra.ofCoeff (a.coeff.filter _)
    rw [MonoidAlgebra.coeff_smul,Finsupp.filter_smul,MonoidAlgebra.ofCoeff_smul]

theorem gradedSlice_coeff {W : Type*} (degree : W → ℕ) (j : ℕ) (a : MonoidAlgebra ℚ W) (w : W) :
    (gradedSlice degree j a).coeff w = if degree w = j then a.coeff w else 0 := rfl

def OfDegree {W : Type*} (degree : W → ℕ) (j : ℕ) (a : MonoidAlgebra ℚ W) : Prop :=
  ∀ w, a.coeff w ≠ 0 → degree w = j

theorem gradedSlice_ofDegree {W : Type*} (degree : W → ℕ) (j : ℕ) (a : MonoidAlgebra ℚ W) :
    OfDegree degree j (gradedSlice degree j a) := by
  intro w hw
  rw [gradedSlice_coeff] at hw
  by_contra! h
  exact hw (if_neg h)

theorem OfDegree.single {W : Type*} (degree : W → ℕ) (w : W) (c : ℚ) :
    OfDegree degree (degree w) (MonoidAlgebra.single w c) := by
  classical
  intro v hv
  rw [MonoidAlgebra.coeff_single,Finsupp.single_apply] at hv
  by_contra! h
  exact hv (if_neg (fun e => h (congrArg degree e.symm)))

theorem OfDegree.add {W : Type*} {degree : W → ℕ} {j : ℕ} {a b : MonoidAlgebra ℚ W}
    (ha : OfDegree degree j a) (hb : OfDegree degree j b) : OfDegree degree j (a+b) := by
  intro w hw
  by_contra! h
  have h₁ : a.coeff w = 0 := not_ne_iff.mp (fun hw => h (ha w hw))
  have h₂ : b.coeff w = 0 := not_ne_iff.mp (fun hw => h (hb w hw))
  exact hw (by simp [h₁,h₂])

theorem OfDegree.mul {W : Type*} [Monoid W] {degree : W → ℕ}
    (hadd : ∀ u v, degree (u*v) = degree u+degree v) {i j : ℕ} {a b : MonoidAlgebra ℚ W}
    (ha : OfDegree degree i a) (hb : OfDegree degree j b) : OfDegree degree (i+j) (a*b) := by
  classical
  intro w hw
  by_contra! h
  apply hw
  rw [MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  change (if u*v = w then a.coeff u*b.coeff v else 0) = 0
  have heu := ha u (Finsupp.mem_support_iff.mp hu)
  have hev := hb v (Finsupp.mem_support_iff.mp hv)
  exact if_neg (fun he => h (by rw [← he,hadd,heu,hev]))

theorem gradedSlice_eq_of_ofDegree {W : Type*} {degree : W → ℕ} {j k : ℕ} {a : MonoidAlgebra ℚ W}
    (ha : OfDegree degree k a) : gradedSlice degree j a = if k = j then a else 0 := by
  ext w
  rw [gradedSlice_coeff]
  by_cases hw : a.coeff w = 0
  · by_cases h : k = j <;> simp [h,hw]
  · rw [ha w hw]
    by_cases h : k = j <;> simp [h]

theorem coproduct_word_ofDegree (w : Word) : OfDegree pairDegree w.length (coproduct (wordBasis w)) := by
  induction w using FreeMonoid.inductionOn with
  | one =>
    rw [wordBasis_one,map_one,MonoidAlgebra.one_def]
    exact OfDegree.single pairDegree 1 1
  | of b =>
    have he : coproduct (wordBasis (FreeMonoid.of b)) = pairLetter b := coproduct_letter b
    rw [he,pairLetter]
    exact (OfDegree.single pairDegree (letterWord b,1) 1).add (OfDegree.single pairDegree (1,letterWord b) 1)
  | mul u v hu hv =>
    rw [wordBasis_mul,map_mul,FreeMonoid.length_mul]
    exact hu.mul pairDegree_mul hv

private theorem pairedMap_gradedSlice (φ : Algebra →ₐ[ℚ] PairAlgebra)
    (hφ : ∀ w : Word, OfDegree pairDegree w.length (φ (wordBasis w))) (j : ℕ) (a : Algebra) :
    φ (gradedSlice FreeMonoid.length j a) = gradedSlice pairDegree j (φ a) := by
  induction a using MonoidAlgebra.induction_on with
  | of w =>
    change φ (gradedSlice _ j (wordBasis w)) = gradedSlice _ j (φ (wordBasis w))
    have hword : OfDegree FreeMonoid.length w.length (wordBasis w) := OfDegree.single _ _ _
    rw [gradedSlice_eq_of_ofDegree hword,gradedSlice_eq_of_ofDegree (hφ w)]
    split <;> simp
  | add a b ha hb => simp [ha,hb]
  | smul c a ha => simp [ha]

theorem coproduct_gradedSlice (j : ℕ) (a : Algebra) :
    coproduct (gradedSlice FreeMonoid.length j a) = gradedSlice pairDegree j (coproduct a) :=
  pairedMap_gradedSlice coproduct coproduct_word_ofDegree j a

theorem leftCopy_gradedSlice (j : ℕ) (a : Algebra) :
    leftCopy (gradedSlice FreeMonoid.length j a) = gradedSlice pairDegree j (leftCopy a) := by
  apply pairedMap_gradedSlice
  intro w
  change OfDegree pairDegree w.length (leftCopy (MonoidAlgebra.of ℚ Word w))
  rw [leftCopy_of]
  simpa [pairDegree,FreeMonoid.length] using OfDegree.single pairDegree (w,1) 1

theorem rightCopy_gradedSlice (j : ℕ) (a : Algebra) :
    rightCopy (gradedSlice FreeMonoid.length j a) = gradedSlice pairDegree j (rightCopy a) := by
  apply pairedMap_gradedSlice
  intro w
  change OfDegree pairDegree w.length (rightCopy (MonoidAlgebra.of ℚ Word w))
  rw [rightCopy_of]
  simpa [pairDegree,FreeMonoid.length] using OfDegree.single pairDegree (1,w) 1

def shortPairCoeff {d : ℕ} (x : PairedTruncated d) (w : WordPair) (h : pairDegree w ≤ d) : ℚ :=
  Quotient.liftOn x (fun a : PairAlgebra => a.coeff w) (fun _ _ e => e w h)

theorem pairPrimitive_gradedSlice {d j : ℕ} {a : Algebra} (hj : j ≤ d)
    (ha : PairPrimitiveTruncated (truncate d a)) : PairPrimitive (gradedSlice FreeMonoid.length j a) := by
  have he : pairTruncate d (coproduct a) = pairTruncate d (leftCopy a+rightCopy a) := by
    rw [map_add]
    exact ha
  rw [PairPrimitive,coproduct_gradedSlice,leftCopy_gradedSlice,rightCopy_gradedSlice,← map_add]
  ext w
  simp only [gradedSlice_coeff]
  by_cases hw : pairDegree w = j
  · simp only [hw,ite_true]
    exact congrArg (fun x => shortPairCoeff x w (hw ▸ hj)) he
  · simp [hw]

def letterBasis (b : Bool) : Algebra := wordBasis (letterWord b)

theorem lyndonValue_letterBasis (w : List Bool) (hw : IsLyndon w) :
    lyndonValue letterBasis w hw = lyndonBracket (R := ℚ) w hw := by
  rw [lyndonValue,lyndonBracket]
  by_cases h : 1 < w.length
  · rw [dif_pos h,dif_pos h]
    let s := chooseStandardSplit w hw h
    change ⁅lyndonValue letterBasis s.left s.leftLyndon,lyndonValue letterBasis s.right s.rightLyndon⁆ = _
    rw [lyndonValue_letterBasis s.left s.leftLyndon,lyndonValue_letterBasis s.right s.rightLyndon]
    rfl
  · rw [dif_neg h,dif_neg h]
    cases w with
    | nil => exact (hw.1 rfl).elim
    | cons b l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by
        change ¬ 1 < l.length+1 at h
        omega)
      subst l
      rfl
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

def rationalLyndonLayer (j : ℕ) : Submodule ℚ Algebra :=
  Submodule.span ℚ {a | ∃ (w : List Bool) (h : IsLyndon w), w.length = j ∧ lyndonValue letterBasis w h = a}

theorem lyndonSpanFrom_le_rationalLyndonLayer {j : ℕ} {w : List Bool} {a : Algebra}
    (ha : a ∈ lyndonSpanFrom letterBasis j w) : a ∈ rationalLyndonLayer j := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v,hv,hl,_,rfl⟩ := ha
    exact Submodule.subset_span ⟨v,hv,hl,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact (rationalLyndonLayer j).smul_mem (r : ℚ) ha

theorem rationalLyndonLayer_lie {i j : ℕ} {a b : Algebra} (ha : a ∈ rationalLyndonLayer i)
    (hb : b ∈ rationalLyndonLayer j) : ⁅a,b⁆ ∈ rationalLyndonLayer (i+j) := by
  let S := rationalLyndonLayer (i+j)
  refine Submodule.span_induction₂ (p := fun a b _ _ => ⁅a,b⁆ ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro a b ⟨u,hu,hlen,rfl⟩ ⟨v,hv,vlen,rfl⟩
    rcases lt_trichotomy u v with h | h | h
    · have hm := lyndonSpanFrom_le_rationalLyndonLayer (lyndonSpan letterBasis u v hu hv h)
      rwa [hlen,vlen] at hm
    · subst v
      simp [lie_self,S.zero_mem]
    · have hm := lyndonSpanFrom_le_rationalLyndonLayer (lyndonSpan letterBasis v u hv hu h)
      rw [hlen,vlen,Nat.add_comm j i] at hm
      simpa only [lie_skew] using S.neg_mem hm
  · intro b _; simpa using S.zero_mem
  · intro a _; simpa using S.zero_mem
  · intro a b c _ _ _ ha hb
    simpa only [add_lie] using S.add_mem ha hb
  · intro a b c _ _ _ hb hc
    simpa only [lie_add] using S.add_mem hb hc
  · intro r a b _ _ h
    simpa only [smul_lie] using S.smul_mem r h
  · intro r a b _ _ h
    simpa only [lie_smul] using S.smul_mem r h

theorem tensorBracket_mem_lyndonLayer (t : GradedModel.BracketTree) :
    tensorBracket t ∈ rationalLyndonLayer t.leaves := by
  induction t with
  | x =>
    apply Submodule.subset_span
    refine ⟨[false],isLyndon_singleton false,rfl,?_⟩
    rw [lyndonValue_letterBasis,lyndonBracket]
    rfl
  | y =>
    apply Submodule.subset_span
    refine ⟨[true],isLyndon_singleton true,rfl,?_⟩
    rw [lyndonValue_letterBasis,lyndonBracket]
    rfl
  | bracket a b ha hb => exact rationalLyndonLayer_lie ha hb

theorem primitive_mem_lyndonLayer {j : ℕ} {a : Algebra} (hj : 0 < j)
    (ha : PairPrimitive a) (hd : OfDegree FreeMonoid.length j a) : a ∈ rationalLyndonLayer j := by
  have hm := primitive_mem_bracket_span hj ha hd
  apply (Submodule.span_le.mpr ?_) hm
  rintro _ ⟨t,ht,rfl⟩
  exact ht ▸ tensorBracket_mem_lyndonLayer t

theorem truncate_sum_gradedSlice (d : ℕ) (a : Algebra) :
    truncate d (∑ j ∈ range (d+1), gradedSlice FreeMonoid.length j a) = truncate d a := by
  classical
  apply shortCoeff_ext
  intro w
  simp only [shortCoeff_truncate,MonoidAlgebra.coeff_sum,Finset.sum_apply',gradedSlice_coeff]
  simp [sum_ite_eq',Nat.lt_succ_of_le w.property]

theorem gradedSlice_zero_of_augmentation {a : Algebra} (ha : StartsAt 1 a) :
    gradedSlice FreeMonoid.length 0 a = 0 := by
  ext w
  rw [gradedSlice_coeff,MonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_cases hw : w.length = 0
  · rw [if_pos hw,ha _ (by omega)]
  · rw [if_neg hw]

theorem pairPrimitive_lyndonLayer {d : ℕ} {a : Algebra} (ha : StartsAt 1 a)
    (hp : PairPrimitiveTruncated (truncate d a)) :
    ∃ x : Algebra, truncate d x = truncate d a ∧
      x ∈ Submodule.span ℚ {b | ∃ (w : List Bool) (hw : IsLyndon w), w.length ≤ d ∧ lyndonValue letterBasis w hw = b} := by
  let S := Submodule.span ℚ {b | ∃ (w : List Bool) (hw : IsLyndon w), w.length ≤ d ∧ lyndonValue letterBasis w hw = b}
  refine ⟨∑ j ∈ range (d+1), gradedSlice FreeMonoid.length j a, truncate_sum_gradedSlice d a,?_⟩
  apply Submodule.sum_mem S
  intro j hj
  have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  rcases j with _ | j
  · rw [gradedSlice_zero_of_augmentation ha]
    exact S.zero_mem
  · have hmem := primitive_mem_lyndonLayer (Nat.zero_lt_succ j) (pairPrimitive_gradedSlice hjd hp)
      (gradedSlice_ofDegree FreeMonoid.length (j+1) a)
    apply (Submodule.span_mono ?_) hmem
    rintro _ ⟨w,hw,hl,rfl⟩
    exact ⟨w,hw,hl.trans_le hjd,rfl⟩

def bchWord (d : ℕ) (a b : Algebra) : Algebra := logTrunc d (expTrunc d a*expTrunc d b-1)

def bchTruncated (d : ℕ) (a b : Truncated d) : Truncated d := logTrunc d (expTrunc d a*expTrunc d b-1)

theorem truncate_bchWord (d : ℕ) (a b : Algebra) :
    truncate d (bchWord d a b) = bchTruncated d (truncate d a) (truncate d b) := by
  change truncateAlg d (bchWord d a b) = _
  simp only [bchWord,bchTruncated,map_logTrunc,map_sub,map_mul,map_expTrunc,map_one]
  rfl

theorem expTrunc_bchWord (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b) :
    expTrunc d (truncate d (bchWord d a b)) = expTrunc d (truncate d a)*expTrunc d (truncate d b) := by
  have hpow := truncate_augmentation_pow_eq_zero d (startsAt_expTrunc_prod_sub_one d ha hb)
  have he : truncate d (expTrunc d a*expTrunc d b-1) = expTrunc d (truncate d a)*expTrunc d (truncate d b)-1 := by
    change truncateAlg d (expTrunc d a*expTrunc d b-1) = _
    simp only [map_sub,map_mul,map_expTrunc,map_one]
    rfl
  rw [he] at hpow
  rw [truncate_bchWord,bchTruncated,(expLogTrunc hpow).1,add_sub_cancel]

theorem startsAt_bchWord (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b) :
    StartsAt 1 (bchWord d a b) := startsAt_logTrunc d (startsAt_expTrunc_prod_sub_one d ha hb)

theorem bchWord_primitive (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b)
    (hpa : PairPrimitiveTruncated (truncate d a)) (hpb : PairPrimitiveTruncated (truncate d b)) :
    PairPrimitiveTruncated (truncate d (bchWord d a b)) := by
  rw [truncate_bchWord]
  exact primitiveLog ha hb hpa hpb

theorem expTrunc_injOn_augmentation (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b)
    (h : expTrunc d (truncate d a) = expTrunc d (truncate d b)) : truncate d a = truncate d b := by
  have he := congrArg (fun x => logTrunc d (x-1)) h
  rwa [(expLogTrunc (truncate_augmentation_pow_eq_zero d ha)).2,
    (expLogTrunc (truncate_augmentation_pow_eq_zero d hb)).2] at he

theorem bchTruncated_assoc (d : ℕ) {a b c : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b) (hc : StartsAt 1 c) :
    bchTruncated d (bchTruncated d (truncate d a) (truncate d b)) (truncate d c) =
      bchTruncated d (truncate d a) (bchTruncated d (truncate d b) (truncate d c)) := by
  rw [← truncate_bchWord,← truncate_bchWord,← truncate_bchWord,← truncate_bchWord]
  apply expTrunc_injOn_augmentation d (startsAt_bchWord d (startsAt_bchWord d ha hb) hc)
    (startsAt_bchWord d ha (startsAt_bchWord d hb hc))
  rw [expTrunc_bchWord d (startsAt_bchWord d ha hb) hc,expTrunc_bchWord d ha (startsAt_bchWord d hb hc),
    expTrunc_bchWord d ha hb,expTrunc_bchWord d hb hc,mul_assoc]

abbrev LyndonIndex (d : ℕ) := {w : List Bool // IsLyndon w ∧ w.length ≤ d}

instance (d : ℕ) : Finite (LyndonIndex d) := by
  let f (w : LyndonIndex d) : ShortWord d := ⟨FreeMonoid.ofList w.val,w.property.2⟩
  exact Finite.of_injective f fun a b h =>
    Subtype.ext (congrArg (fun w : ShortWord d => w.val.toList) h)

instance (d : ℕ) : Fintype (LyndonIndex d) := Fintype.ofFinite _

def lyndonBasisWord {d : ℕ} (i : LyndonIndex d) : Algebra := lyndonBracket i.val i.property.1

theorem lyndonBasisWord_leading {d : ℕ} (i : LyndonIndex d) :
    HasLeading (FreeMonoid.ofList i.val) (lyndonBasisWord i) := lyndonLeading _ _

theorem lyndonBracket_primitive (w : List Bool) (hw : IsLyndon w) :
    PairPrimitive (lyndonBracket (R := ℚ) w hw) := by
  rw [lyndonBracket]
  by_cases h : 1 < w.length
  · rw [dif_pos h]
    let s := chooseStandardSplit w hw h
    exact (lyndonBracket_primitive s.left s.leftLyndon).bracket (lyndonBracket_primitive s.right s.rightLyndon)
  · rw [dif_neg h]
    cases w with
    | nil => exact (hw.1 rfl).elim
    | cons b l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by
        change ¬ 1 < l.length+1 at h
        omega)
      subst l
      exact pairPrimitive_letter b
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

private theorem pairPrimitive_add {a b : Algebra} (ha : PairPrimitive a) (hb : PairPrimitive b) :
    PairPrimitive (a+b) := by
  unfold PairPrimitive at *
  simp only [map_add,ha,hb]
  abel

private theorem pairPrimitive_smul {a : Algebra} (ha : PairPrimitive a) (c : ℚ) : PairPrimitive (c • a) := by
  unfold PairPrimitive at *
  simp [ha,smul_add]

def lyndonCoordinateWord (d : ℕ) : (LyndonIndex d → ℚ) →ₗ[ℚ] Algebra :=
  Fintype.linearCombination ℚ lyndonBasisWord

def lyndonCoordinateTruncated (d : ℕ) : (LyndonIndex d → ℚ) →ₗ[ℚ] Truncated d :=
  (truncateAlg d).toLinearMap.comp (lyndonCoordinateWord d)

theorem lyndonCoordinateWord_startsAt (d : ℕ) (c : LyndonIndex d → ℚ) : StartsAt 1 (lyndonCoordinateWord d c) := by
  rw [lyndonCoordinateWord,Fintype.linearCombination_apply]
  apply startsAt_sum
  intro i _
  apply StartsAt.smul
  intro w h
  by_contra! hw
  have he := ((lyndonBasisWord_leading i).support w hw).1
  have hi : 0 < i.val.length := List.length_pos_iff.mpr i.property.1.1
  change w.length = i.val.length at he
  omega

theorem lyndonCoordinateWord_primitive (d : ℕ) (c : LyndonIndex d → ℚ) : PairPrimitive (lyndonCoordinateWord d c) := by
  rw [lyndonCoordinateWord,Fintype.linearCombination_apply]
  classical
  induction (univ : Finset (LyndonIndex d)) using Finset.induction_on with
  | empty => simp [PairPrimitive]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact pairPrimitive_add (pairPrimitive_smul (lyndonBracket_primitive i.val i.property.1) (c i)) ih

theorem lyndonCoordinateWord_coeff_zero {d : ℕ} (c : LyndonIndex d → ℚ) (w : Word) (hw : d < w.length) :
    (lyndonCoordinateWord d c).coeff w = 0 := by
  rw [lyndonCoordinateWord,Fintype.linearCombination_apply]
  simp only [MonoidAlgebra.coeff_sum,Finset.sum_apply',MonoidAlgebra.coeff_smul_apply]
  apply sum_eq_zero
  intro i _
  have hi : (lyndonBasisWord i).coeff w = 0 := by
    by_contra! h
    have he := ((lyndonBasisWord_leading i).support w h).1
    exact (not_le_of_gt hw) (he.trans_le i.property.2)
  rw [hi,smul_zero]

theorem lyndonCoordinateTruncated_injective (d : ℕ) : Function.Injective (lyndonCoordinateTruncated d) := by
  intro a b hab
  have hf (i : LyndonIndex d) : lyndonBasisWord i = lyndonBracket (R := ℚ) i.val i.property.1 := rfl
  have hl : LinearIndependent ℚ (lyndonBasisWord (d := d)) :=
    (lyndonBracket_linearIndependent (R := ℚ)).comp (fun i : LyndonIndex d => ⟨i.val,i.property.1⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun w : {w : List Bool // IsLyndon w} => w.val) h))
  apply hl.fintypeLinearCombination_injective
  change lyndonCoordinateWord d a = lyndonCoordinateWord d b
  ext w
  by_cases hw : w.length ≤ d
  · exact congrArg (fun x => shortCoeff x ⟨w,hw⟩) hab
  · rw [lyndonCoordinateWord_coeff_zero a w (lt_of_not_ge hw),lyndonCoordinateWord_coeff_zero b w (lt_of_not_ge hw)]

theorem bchTruncated_mem_range (d : ℕ) (a b : LyndonIndex d → ℚ) :
    bchTruncated d (lyndonCoordinateTruncated d a) (lyndonCoordinateTruncated d b) ∈
      LinearMap.range (lyndonCoordinateTruncated d) := by
  let a' := lyndonCoordinateWord d a
  let b' := lyndonCoordinateWord d b
  have ha := lyndonCoordinateWord_startsAt d a
  have hb := lyndonCoordinateWord_startsAt d b
  have hpa := (lyndonCoordinateWord_primitive d a).truncate (d := d)
  have hpb := (lyndonCoordinateWord_primitive d b).truncate (d := d)
  obtain ⟨x,hx,hspan⟩ := pairPrimitive_lyndonLayer (startsAt_bchWord d ha hb) (bchWord_primitive d ha hb hpa hpb)
  have hset : {v : Algebra | ∃ (w : List Bool) (hw : IsLyndon w), w.length ≤ d ∧ lyndonValue letterBasis w hw = v} ⊆
      Set.range (lyndonBasisWord (d := d)) := by
    rintro _ ⟨w,hw,hd,rfl⟩
    exact ⟨⟨w,hw,hd⟩,(lyndonValue_letterBasis w hw).symm⟩
  have hmem := Submodule.span_mono (R := ℚ) hset hspan
  rw [← Fintype.range_linearCombination] at hmem
  obtain ⟨z,hz⟩ := hmem
  refine ⟨z,?_⟩
  change truncate d (lyndonCoordinateWord d z) = bchTruncated d (truncate d a') (truncate d b')
  rw [show lyndonCoordinateWord d z = x from hz,hx,truncate_bchWord]

def readLyndonCoordinates (d : ℕ) : Truncated d →ₗ[ℚ] (LyndonIndex d → ℚ) :=
  (lyndonCoordinateTruncated d).leftInverse

theorem readLyndonCoordinates_leftInverse (d : ℕ) :
    Function.LeftInverse (readLyndonCoordinates d) (lyndonCoordinateTruncated d) := by
  intro a
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (lyndonCoordinateTruncated_injective d)) a

def bchCoordinate (d : ℕ) (a b : LyndonIndex d → ℚ) : LyndonIndex d → ℚ :=
  readLyndonCoordinates d (bchTruncated d (lyndonCoordinateTruncated d a) (lyndonCoordinateTruncated d b))

theorem lyndonCoordinateTruncated_bch (d : ℕ) (a b : LyndonIndex d → ℚ) :
    lyndonCoordinateTruncated d (bchCoordinate d a b) =
      bchTruncated d (lyndonCoordinateTruncated d a) (lyndonCoordinateTruncated d b) := by
  obtain ⟨x,hx⟩ := bchTruncated_mem_range d a b
  rw [bchCoordinate,← hx,readLyndonCoordinates_leftInverse]

theorem bchCoordinate_assoc (d : ℕ) (a b c : LyndonIndex d → ℚ) :
    bchCoordinate d (bchCoordinate d a b) c = bchCoordinate d a (bchCoordinate d b c) := by
  apply lyndonCoordinateTruncated_injective d
  simp only [lyndonCoordinateTruncated_bch]
  exact bchTruncated_assoc d (lyndonCoordinateWord_startsAt d a) (lyndonCoordinateWord_startsAt d b)
    (lyndonCoordinateWord_startsAt d c)

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset
namespace NilpotentActions.WordAlgebra

theorem expTrunc_zero {A : Type*} [Ring A] [Module ℚ A] (d : ℕ) : expTrunc d (0 : A) = 1 := by
  rw [expTrunc_eq_exp (zero_pow (Nat.succ_ne_zero d)),IsNilpotent.exp_zero]

theorem bchTruncated_add_of_commute (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b)
    (hab : Commute (truncate d a) (truncate d b)) :
    bchTruncated d (truncate d a) (truncate d b) = truncate d a+truncate d b := by
  have ha' := truncate_augmentation_pow_eq_zero d ha
  have hb' := truncate_augmentation_pow_eq_zero d hb
  have hab' := truncate_augmentation_pow_eq_zero d (ha.add hb)
  rw [map_add] at hab'
  rw [bchTruncated,← expTrunc_add_of_commute hab ha' hb' hab']
  exact (expLogTrunc hab').2

theorem bchCoordinate_add_of_commute (d : ℕ) (a b : LyndonIndex d → ℚ)
    (h : Commute (lyndonCoordinateTruncated d a) (lyndonCoordinateTruncated d b)) :
    bchCoordinate d a b = a+b := by
  apply lyndonCoordinateTruncated_injective d
  rw [lyndonCoordinateTruncated_bch,map_add]
  exact bchTruncated_add_of_commute d (lyndonCoordinateWord_startsAt d a) (lyndonCoordinateWord_startsAt d b) h

theorem bchCoordinate_zero_left (d : ℕ) (a : LyndonIndex d → ℚ) : bchCoordinate d 0 a = a := by
  rw [bchCoordinate_add_of_commute,zero_add]
  rw [map_zero]
  exact Commute.zero_left _

theorem bchCoordinate_zero_right (d : ℕ) (a : LyndonIndex d → ℚ) : bchCoordinate d a 0 = a := by
  rw [bchCoordinate_add_of_commute,add_zero]
  rw [map_zero]
  exact Commute.zero_right _

theorem bchCoordinate_neg_left (d : ℕ) (a : LyndonIndex d → ℚ) : bchCoordinate d (-a) a = 0 := by
  rw [bchCoordinate_add_of_commute,neg_add_cancel]
  rw [map_neg]
  exact (Commute.refl (lyndonCoordinateTruncated d a)).neg_left

theorem bchCoordinate_axis (d : ℕ) (i : LyndonIndex d) (s t : ℚ) :
    bchCoordinate d (Pi.single i s) (Pi.single i t) = Pi.single i (s+t) := by
  classical
  rw [bchCoordinate_add_of_commute,Pi.single_add]
  change Commute (truncateAlg d (lyndonCoordinateWord d (Pi.single i s)))
    (truncateAlg d (lyndonCoordinateWord d (Pi.single i t)))
  rw [lyndonCoordinateWord,Fintype.linearCombination_apply_single,Fintype.linearCombination_apply_single,
    map_smul,map_smul]
  exact ((Commute.refl _).smul_left s).smul_right t

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions.WordAlgebra

variable {ι : Type*}

abbrev PolynomialWord (ι : Type*) := MonoidAlgebra (MvPolynomial ι ℚ) Word

def WordWeighted (weight : ι → ℕ) (a : PolynomialWord ι) : Prop :=
  ∀ w : Word, IsWeightedHomogeneous weight (a.coeff w) w.length

theorem WordWeighted.one (weight : ι → ℕ) : WordWeighted weight 1 := by
  classical
  intro w
  rw [MonoidAlgebra.one_def,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases h : (1 : Word) = w
  · subst w
    simpa [FreeMonoid.length] using isWeightedHomogeneous_one ℚ weight
  · simp only [if_neg h]
    exact isWeightedHomogeneous_zero ℚ _ _

theorem WordWeighted.add {weight : ι → ℕ} {a b : PolynomialWord ι}
    (ha : WordWeighted weight a) (hb : WordWeighted weight b) : WordWeighted weight (a+b) := by
  intro w
  rw [MonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (ha w).add (hb w)

theorem WordWeighted.sub {weight : ι → ℕ} {a b : PolynomialWord ι}
    (ha : WordWeighted weight a) (hb : WordWeighted weight b) : WordWeighted weight (a-b) := by
  intro w
  rw [MonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact (ha w).sub (hb w)

theorem WordWeighted.mul {weight : ι → ℕ} {a b : PolynomialWord ι}
    (ha : WordWeighted weight a) (hb : WordWeighted weight b) : WordWeighted weight (a*b) := by
  classical
  intro w
  rw [MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply IsWeightedHomogeneous.sum
  intro u _
  apply IsWeightedHomogeneous.sum
  intro v _
  change IsWeightedHomogeneous weight (if u*v = w then a.coeff u*b.coeff v else 0) w.length
  split_ifs with h
  · rw [← h,FreeMonoid.length_mul]
    exact (ha u).mul (hb v)
  · exact isWeightedHomogeneous_zero ℚ _ _

theorem WordWeighted.smul {weight : ι → ℕ} {a : PolynomialWord ι} (ha : WordWeighted weight a) (r : ℚ) :
    WordWeighted weight (r • a) := by
  intro w
  rw [MonoidAlgebra.coeff_smul_apply,MvPolynomial.smul_eq_C_mul]
  exact (ha w).C_mul r

theorem WordWeighted.pow {weight : ι → ℕ} {a : PolynomialWord ι} (ha : WordWeighted weight a) (n : ℕ) :
    WordWeighted weight (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using WordWeighted.one weight
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem wordWeighted_sum {κ : Type*} {weight : ι → ℕ} (s : Finset κ) {f : κ → PolynomialWord ι}
    (h : ∀ i ∈ s, WordWeighted weight (f i)) : WordWeighted weight (∑ i ∈ s, f i) := by
  intro w
  simp only [MonoidAlgebra.coeff_sum,Finset.sum_apply']
  exact IsWeightedHomogeneous.sum _ _ _ (fun i hi => h i hi w)

theorem wordWeighted_expTrunc {weight : ι → ℕ} {a : PolynomialWord ι} (ha : WordWeighted weight a) (d : ℕ) :
    WordWeighted weight (expTrunc d a) := by
  unfold expTrunc
  exact wordWeighted_sum _ fun i _ => (ha.pow i).smul _

theorem wordWeighted_logTrunc {weight : ι → ℕ} {a : PolynomialWord ι} (ha : WordWeighted weight a) (d : ℕ) :
    WordWeighted weight (logTrunc d a) := by
  unfold logTrunc
  exact wordWeighted_sum _ fun i _ => (ha.pow i).smul _

def lyndonWeight {d : ℕ} (i : LyndonIndex d) : ℕ := i.val.length

def productWeights (d : ℕ) : (LyndonIndex d ⊕ LyndonIndex d) → ℕ := Sum.elim lyndonWeight lyndonWeight

def liftCoefficientPolynomials (ι : Type*) : Algebra →ₐ[ℚ] PolynomialWord ι :=
  MonoidAlgebra.mapAlgHom Word (_root_.Algebra.ofId ℚ (MvPolynomial ι ℚ))

def genericLyndonSum (d : ℕ) (side : LyndonIndex d → LyndonIndex d ⊕ LyndonIndex d) :
    PolynomialWord (LyndonIndex d ⊕ LyndonIndex d) :=
  ∑ i : LyndonIndex d, (X (side i) : MvPolynomial (LyndonIndex d ⊕ LyndonIndex d) ℚ) •
    liftCoefficientPolynomials _ (lyndonBasisWord i)

theorem genericLyndonSum_weighted (d : ℕ) (side : LyndonIndex d → LyndonIndex d ⊕ LyndonIndex d)
    (hside : ∀ i, productWeights d (side i) = lyndonWeight i) :
    WordWeighted (productWeights d) (genericLyndonSum d side) := by
  classical
  unfold genericLyndonSum
  apply wordWeighted_sum
  intro i _ w
  rw [MonoidAlgebra.coeff_smul_apply]
  change IsWeightedHomogeneous _ (X (side i)*C ((lyndonBasisWord i).coeff w)) w.length
  by_cases hw : (lyndonBasisWord i).coeff w = 0
  · simp only [hw,map_zero,mul_zero]
    exact isWeightedHomogeneous_zero ℚ _ _
  · have he := ((lyndonBasisWord_leading i).support w hw).1
    change w.length = lyndonWeight i at he
    rw [mul_comm, he,← hside i]
    exact (isWeightedHomogeneous_X ℚ (productWeights d) (side i)).C_mul _

def genericBch (d : ℕ) : PolynomialWord (LyndonIndex d ⊕ LyndonIndex d) :=
  logTrunc d (expTrunc d (genericLyndonSum d Sum.inl)*expTrunc d (genericLyndonSum d Sum.inr)-1)

theorem genericBch_weighted (d : ℕ) : WordWeighted (productWeights d) (genericBch d) := by
  apply wordWeighted_logTrunc
  apply WordWeighted.sub _ (WordWeighted.one _)
  exact (wordWeighted_expTrunc (genericLyndonSum_weighted d Sum.inl (fun _ => rfl)) d).mul
    (wordWeighted_expTrunc (genericLyndonSum_weighted d Sum.inr (fun _ => rfl)) d)

def evalPolynomialWord (x : ι → ℚ) : PolynomialWord ι →ₐ[ℚ] Algebra :=
  MonoidAlgebra.mapAlgHom Word (MvPolynomial.aeval x)

theorem eval_genericLyndonSum (d : ℕ) (side : LyndonIndex d → LyndonIndex d ⊕ LyndonIndex d)
    (x : LyndonIndex d ⊕ LyndonIndex d → ℚ) :
    evalPolynomialWord x (genericLyndonSum d side) = lyndonCoordinateWord d (x ∘ side) := by
  rw [genericLyndonSum,map_sum,lyndonCoordinateWord,Fintype.linearCombination_apply]
  apply sum_congr rfl
  intro i _
  ext w
  simp only [evalPolynomialWord,MonoidAlgebra.coeff_mapAlgHom,MonoidAlgebra.coeff_smul_apply]
  change MvPolynomial.aeval x (X (side i)*C ((lyndonBasisWord i).coeff w)) = x (side i)*(lyndonBasisWord i).coeff w
  simp

theorem eval_genericBch (d : ℕ) (a b : LyndonIndex d → ℚ) :
    evalPolynomialWord (Sum.elim a b) (genericBch d) = bchWord d (lyndonCoordinateWord d a) (lyndonCoordinateWord d b) := by
  simp only [genericBch,bchWord,map_logTrunc,map_sub,map_mul,map_one,map_expTrunc,eval_genericLyndonSum]
  rfl

theorem truncate_eq_sum_wordVector (d : ℕ) (a : Algebra) :
    truncate d a = (letI := Fintype.ofFinite (ShortWord d); ∑ w : ShortWord d, a.coeff w.val • wordVector d w.val) := by
  classical
  letI := Fintype.ofFinite (ShortWord d)
  conv_lhs => rw [← fromShortCoeffs_shortCoeff (truncate d a)]
  unfold fromShortCoeffs
  change truncateAlg d (∑ w : ShortWord d, MonoidAlgebra.single w.val (shortCoeff (truncate d a) w)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro w _
  rw [shortCoeff_truncate]
  have he : MonoidAlgebra.single w.val (a.coeff w.val) = a.coeff w.val • wordBasis w.val := by
    rw [wordBasis,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul]
  rfl

theorem truncate_gradedSlice_congr {d : ℕ} (j : ℕ) {a b : Algebra} (h : truncate d a = truncate d b) :
    truncate d (gradedSlice FreeMonoid.length j a) = truncate d (gradedSlice FreeMonoid.length j b) := by
  apply shortCoeff_ext
  intro w
  have hw := congrArg (fun x => shortCoeff x w) h
  simp only [shortCoeff_truncate] at hw ⊢
  simp only [gradedSlice_coeff,hw]

def readGradedCoordinate {d : ℕ} (i : LyndonIndex d) (a : Algebra) : ℚ :=
  readLyndonCoordinates d (truncate d (gradedSlice FreeMonoid.length (lyndonWeight i) a)) i

theorem gradedSlice_lyndonCoordinateWord (d j : ℕ) (a : LyndonIndex d → ℚ) :
    gradedSlice FreeMonoid.length j (lyndonCoordinateWord d a) =
      lyndonCoordinateWord d (fun i => if lyndonWeight i = j then a i else 0) := by
  simp only [lyndonCoordinateWord,Fintype.linearCombination_apply,map_sum,map_smul]
  apply sum_congr rfl
  intro i _
  have h : OfDegree FreeMonoid.length (lyndonWeight i) (lyndonBasisWord i) := fun w hw =>
    ((lyndonBasisWord_leading i).support w hw).1
  rw [gradedSlice_eq_of_ofDegree h]
  split <;> simp

theorem readGradedCoordinate_coordinateWord {d : ℕ} (i : LyndonIndex d) (a : LyndonIndex d → ℚ) :
    readGradedCoordinate i (lyndonCoordinateWord d a) = a i := by
  unfold readGradedCoordinate
  rw [gradedSlice_lyndonCoordinateWord]
  change readLyndonCoordinates d (lyndonCoordinateTruncated d _) i = _
  rw [readLyndonCoordinates_leftInverse]
  simp

def bchPoly (d : ℕ) (i : LyndonIndex d) : MvPolynomial (LyndonIndex d ⊕ LyndonIndex d) ℚ :=
  letI := Fintype.ofFinite (ShortWord d)
  ∑ w ∈ univ.filter (fun w : ShortWord d => w.val.length = lyndonWeight i),
    C (readLyndonCoordinates d (wordVector d w.val) i)*(genericBch d).coeff w.val

theorem bchPoly_weighted (d : ℕ) (i : LyndonIndex d) :
    IsWeightedHomogeneous (productWeights d) (bchPoly d i) (lyndonWeight i) := by
  unfold bchPoly
  apply IsWeightedHomogeneous.sum
  intro w hw
  rw [← (mem_filter.mp hw).2]
  exact (genericBch_weighted d w.val).C_mul _

theorem eval_bchPoly (d : ℕ) (a b : LyndonIndex d → ℚ) (i : LyndonIndex d) :
    MvPolynomial.eval (Sum.elim a b) (bchPoly d i) = bchCoordinate d a b i := by
  classical
  letI := Fintype.ofFinite (ShortWord d)
  let u := bchWord d (lyndonCoordinateWord d a) (lyndonCoordinateWord d b)
  have he : truncate d u = truncate d (lyndonCoordinateWord d (bchCoordinate d a b)) := by
    rw [truncate_bchWord]
    exact (lyndonCoordinateTruncated_bch d a b).symm
  have hread : readGradedCoordinate i u = bchCoordinate d a b i := by
    unfold readGradedCoordinate
    rw [truncate_gradedSlice_congr _ he]
    exact readGradedCoordinate_coordinateWord i _
  rw [← hread]
  unfold readGradedCoordinate
  rw [truncate_eq_sum_wordVector,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,gradedSlice_coeff]
  unfold bchPoly
  simp only [map_sum,map_mul,eval_C,Finset.sum_filter]
  apply sum_congr rfl
  intro w _
  have hw : MvPolynomial.eval (Sum.elim a b) ((genericBch d).coeff w.val) = u.coeff w.val := by
    exact congrArg (fun p : Algebra => p.coeff w.val) (eval_genericBch d a b)
  split <;> simp [hw,mul_comm]

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions.WordAlgebra

def bchCorrection (d : ℕ) (i : LyndonIndex d) : MvPolynomial (LyndonIndex d ⊕ LyndonIndex d) ℚ :=
  bchPoly d i-X (Sum.inl i)-X (Sum.inr i)

theorem bchCorrection_weighted (d : ℕ) (i : LyndonIndex d) :
    IsWeightedHomogeneous (productWeights d) (bchCorrection d i) (lyndonWeight i) :=
  ((bchPoly_weighted d i).sub (isWeightedHomogeneous_X ℚ (productWeights d) (Sum.inl i))).sub
    (isWeightedHomogeneous_X ℚ (productWeights d) (Sum.inr i))

theorem eval_bchCorrection (d : ℕ) (a b : LyndonIndex d → ℚ) (i : LyndonIndex d) :
    eval (Sum.elim a b) (bchCorrection d i) = bchCoordinate d a b i-a i-b i := by
  simp [bchCorrection,eval_bchPoly]

section Restrict

variable {σ : Type*} (keep : σ → Prop) [DecidablePred keep]

def keepVariables : MvPolynomial σ ℚ →+* MvPolynomial σ ℚ :=
  eval₂Hom C (fun i => if keep i then X i else 0)

theorem eval_keepVariables (x : σ → ℚ) (p : MvPolynomial σ ℚ) :
    eval x (keepVariables keep p) = eval (fun i => if keep i then x i else 0) p := by
  unfold keepVariables
  rw [coe_eval₂Hom,eval₂_comp_left]
  have hC : (eval x).comp C = RingHom.id ℚ := by ext; simp
  rw [hC]
  congr 1
  funext i
  by_cases h : keep i <;> simp [h]

theorem keepVariables_monomial (s : σ →₀ ℕ) (c : ℚ) :
    keepVariables keep (monomial s c) = if ∀ i ∈ s.support, keep i then monomial s c else 0 := by
  classical
  unfold keepVariables
  rw [eval₂Hom_monomial]
  by_cases hs : ∀ i ∈ s.support, keep i
  · rw [if_pos hs,monomial_eq]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp only [if_pos (hs j hj)]
  · push_neg at hs
    obtain ⟨i,hi,hkeep⟩ := hs
    rw [if_neg (fun h => hkeep (h i hi))]
    unfold Finsupp.prod
    rw [prod_eq_zero hi (by simp [hkeep,Finsupp.mem_support_iff.mp hi]),mul_zero]

theorem coeff_keepVariables_of_supported (p : MvPolynomial σ ℚ) (m : σ →₀ ℕ)
    (hm : ∀ i ∈ m.support, keep i) : (keepVariables keep p).coeff m = p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum,AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  have he (s : σ →₀ ℕ) : (keepVariables keep (monomial s (p.coeff s))).coeff m =
      if s = m then p.coeff m else 0 := by
    by_cases hs : s = m
    · subst s
      rw [keepVariables_monomial,if_pos hm,if_pos rfl,coeff_monomial,if_pos rfl]
    · rw [if_neg hs,keepVariables_monomial]
      split <;> simp [coeff_monomial,hs,Ne.symm hs]
  simp only [he,sum_ite_eq']
  by_cases hp : m ∈ p.support
  · simp [hp]
  · simp [hp,notMem_support_iff.mp hp]

end Restrict

def keepLeft {d : ℕ} : (LyndonIndex d ⊕ LyndonIndex d) → Prop := Sum.elim (fun _ => True) (fun _ => False)

def keepRight {d : ℕ} : (LyndonIndex d ⊕ LyndonIndex d) → Prop := Sum.elim (fun _ => False) (fun _ => True)

open scoped Classical in
theorem keepLeft_bchCorrection (d : ℕ) (i : LyndonIndex d) : keepVariables keepLeft (bchCorrection d i) = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_keepVariables]
  have hx : (fun j => if keepLeft j then x j else 0) = Sum.elim (fun j => x (Sum.inl j)) 0 := by
    funext j
    cases j <;> simp [keepLeft]
  rw [hx,eval_bchCorrection,bchCoordinate_zero_right]
  simp

open scoped Classical in
theorem keepRight_bchCorrection (d : ℕ) (i : LyndonIndex d) : keepVariables keepRight (bchCorrection d i) = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_keepVariables]
  have hx : (fun j => if keepRight j then x j else 0) = Sum.elim (0 : LyndonIndex d → ℚ) (fun j => x (Sum.inr j)) := by
    funext j
    cases j <;> simp [keepRight]
  rw [hx,eval_bchCorrection,bchCoordinate_zero_left]
  simp

theorem bchCorrection_mixed (d : ℕ) (i : LyndonIndex d) (m : (LyndonIndex d ⊕ LyndonIndex d) →₀ ℕ)
    (hm : (bchCorrection d i).coeff m ≠ 0) :
    (∃ j, m (Sum.inl j) ≠ 0) ∧ (∃ j, m (Sum.inr j) ≠ 0) := by
  classical
  constructor
  · by_contra! h
    have hkeep : ∀ i ∈ m.support, keepRight i := by
      rintro (j|j) hj
      · exact ((Finsupp.mem_support_iff.mp hj) (h j)).elim
      · trivial
    exact hm ((coeff_keepVariables_of_supported keepRight _ _ hkeep).symm.trans (by rw [keepRight_bchCorrection]; simp))
  · by_contra! h
    have hkeep : ∀ i ∈ m.support, keepLeft i := by
      rintro (j|j) hj
      · trivial
      · exact ((Finsupp.mem_support_iff.mp hj) (h j)).elim
    exact hm ((coeff_keepVariables_of_supported keepLeft _ _ hkeep).symm.trans (by rw [keepLeft_bchCorrection]; simp))

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions.WordAlgebra

section Denominators

variable {I σ : Type*} [Fintype I]

def commonDenominator (p : I → MvPolynomial σ ℚ) : ℕ :=
  ∏ i : I, ∏ m ∈ (p i).support, ((p i).coeff m).den

theorem commonDenominator_pos (p : I → MvPolynomial σ ℚ) : 0 < commonDenominator p := by
  unfold commonDenominator
  exact prod_pos fun i _ => prod_pos fun m _ => Rat.den_pos _

theorem den_dvd_commonDenominator (p : I → MvPolynomial σ ℚ) (i : I) {m : σ →₀ ℕ}
    (hm : m ∈ (p i).support) : ((p i).coeff m).den ∣ commonDenominator p := by
  classical
  exact (dvd_prod_of_mem (fun m => ((p i).coeff m).den) hm).trans
    (dvd_prod_of_mem (fun i => ∏ m ∈ (p i).support, ((p i).coeff m).den) (mem_univ i))

def clearCoefficient (D : ℕ) (n : ℕ) (q : ℚ) : ℤ := q.num * (D/q.den : ℕ) * (D : ℤ)^(n-2)

theorem cast_clearCoefficient {D n : ℕ} (hD : 0 < D) (hn : 2 ≤ n) (q : ℚ) (hdiv : q.den ∣ D) :
    (clearCoefficient D n q : ℚ) = q*(D : ℚ)^(n-1) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q.num : ℚ) = q*(q.den : ℚ) := (div_eq_iff hden).mp q.num_div_den
  have he : (q.den : ℚ)*((D/q.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  unfold clearCoefficient
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [hq,mul_assoc q,he,show n-1 = 1+(n-2) by omega,pow_add,pow_one,mul_assoc]

def ordinaryDegree (m : σ →₀ ℕ) : ℕ := m.sum (fun _ n => n)

def clearCorrection (p : I → MvPolynomial σ ℚ) (i : I) : MvPolynomial σ ℤ :=
  ∑ m ∈ (p i).support, monomial m (clearCoefficient (commonDenominator p) (ordinaryDegree m) ((p i).coeff m))

theorem coeff_clearCorrection (p : I → MvPolynomial σ ℚ) (i : I) (m : σ →₀ ℕ) :
    (clearCorrection p i).coeff m = clearCoefficient (commonDenominator p) (ordinaryDegree m) ((p i).coeff m) := by
  classical
  unfold clearCorrection
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [sum_ite_eq']
  by_cases hm : m ∈ (p i).support
  · simp [hm]
  · rw [if_neg hm]
    rw [notMem_support_iff.mp hm]
    simp [clearCoefficient]

theorem support_clearCorrection_subset (p : I → MvPolynomial σ ℚ) (i : I) :
    (clearCorrection p i).support ⊆ (p i).support := by
  intro m hm
  by_contra! hn
  apply (mem_support_iff.mp hm)
  rw [coeff_clearCorrection,notMem_support_iff.mp hn]
  simp [clearCoefficient]

theorem cast_coeff_clearCorrection (p : I → MvPolynomial σ ℚ) (i : I) {m : σ →₀ ℕ}
    (hm : m ∈ (p i).support) (hn : 2 ≤ ordinaryDegree m) :
    ((clearCorrection p i).coeff m : ℚ) = (p i).coeff m*(commonDenominator p : ℚ)^(ordinaryDegree m-1) := by
  rw [coeff_clearCorrection]
  exact cast_clearCoefficient (commonDenominator_pos p) hn _ (den_dvd_commonDenominator p i hm)

variable {weight : σ → ℕ}

def dividedInput (D : ℕ) (weight : σ → ℕ) (x : σ → ℚ) : σ → ℚ :=
  fun i => ((D : ℚ)^(weight i-1))⁻¹*x i

private theorem monomial_weight_split (hweight : ∀ j, 0 < weight j) (m : σ →₀ ℕ) :
    (∑ j ∈ m.support, weight j*m j) = ordinaryDegree m + ∑ j ∈ m.support, (weight j-1)*m j := by
  unfold ordinaryDegree Finsupp.sum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show weight j = 1+(weight j-1) by have h := hweight j; omega,add_mul,one_mul]
  simp

theorem eval_clearCorrection (p : I → MvPolynomial σ ℚ) (i : I) {k : ℕ} (x : σ → ℚ)
    (hweight : ∀ j, 0 < weight j) (hmixed : ∀ m ∈ (p i).support, 2 ≤ ordinaryDegree m)
    (hgraded : ∀ m ∈ (p i).support, (∑ j ∈ m.support, weight j*m j) = k) :
    (clearCorrection p i).eval₂ (Int.castRingHom ℚ) x =
      (commonDenominator p : ℚ)^(k-1) * MvPolynomial.eval (dividedInput (commonDenominator p) weight x) (p i) := by
  classical
  let D := commonDenominator p
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos p).ne'
  unfold clearCorrection
  change eval₂ (Int.castRingHom ℚ) x (∑ m ∈ (p i).support,
    monomial m (clearCoefficient D (ordinaryDegree m) ((p i).coeff m))) = _
  conv_rhs => rw [(p i).as_sum]
  simp only [eval₂_sum,eval₂_monomial,map_sum,MvPolynomial.eval_monomial,Finsupp.prod,mul_sum]
  apply sum_congr rfl
  intro m hm
  have hco := cast_clearCoefficient (commonDenominator_pos p) (hmixed m hm) _ (den_dvd_commonDenominator p i hm)
  have hk := hgraded m hm
  rw [monomial_weight_split hweight] at hk
  have he : k-1 = (ordinaryDegree m-1)+(∑ j ∈ m.support, (weight j-1)*m j) := by
    have hpos := hmixed m hm
    omega
  change (clearCoefficient D _ _ : ℚ)*(∏ j ∈ m.support, x j^m j) =
    (D : ℚ)^(k-1)*((p i).coeff m*(∏ j ∈ m.support, (dividedInput D weight x j)^m j))
  rw [hco,he,pow_add]
  simp only [dividedInput,mul_pow,inv_pow,← pow_mul,prod_mul_distrib,prod_inv_distrib,prod_pow_eq_pow_sum]
  field_simp
  dsimp only [D]
  ring

end Denominators

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions.WordAlgebra

def xLyndon {d : ℕ} (hd : 1 ≤ d) : LyndonIndex d := ⟨[false],isLyndon_singleton false,hd⟩

def yLyndon {d : ℕ} (hd : 1 ≤ d) : LyndonIndex d := ⟨[true],isLyndon_singleton true,hd⟩

theorem lyndonWeight_pos {d : ℕ} (i : LyndonIndex d) : 0 < lyndonWeight i :=
  List.length_pos_iff.mpr i.property.1.1

theorem bchCorrection_degree_ge_two (d : ℕ) (i : LyndonIndex d) {m : (LyndonIndex d ⊕ LyndonIndex d) →₀ ℕ}
    (hm : m ∈ (bchCorrection d i).support) : 2 ≤ ordinaryDegree m := by
  classical
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := bchCorrection_mixed d i m (mem_support_iff.mp hm)
  have hsub : ({Sum.inl j,Sum.inr k} : Finset (LyndonIndex d ⊕ LyndonIndex d)) ⊆ m.support := by
    simp [insert_subset_iff,Finsupp.mem_support_iff,hj,hk]
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := m) (fun _ _ _ => Nat.zero_le _)
  simp only [sum_insert,mem_singleton,Sum.inl_ne_inr,not_false_eq_true,sum_singleton] at hsum
  change 2 ≤ ∑ l ∈ m.support, m l
  omega

theorem bchCorrection_weight_sum (d : ℕ) (i : LyndonIndex d) {m : (LyndonIndex d ⊕ LyndonIndex d) →₀ ℕ}
    (hm : (bchCorrection d i).coeff m ≠ 0) :
    m.sum (fun j k => productWeights d j*k) = lyndonWeight i := by
  have h := bchCorrection_weighted d i hm
  simpa [Finsupp.weight,Finsupp.linearCombination,mul_comm] using h

/-- The graded multiplication table obtained by one common integral rescaling of the Lyndon basis. -/
abbrev integralLyndonModel {d : ℕ} (hd : 1 ≤ d) : GradedModel d where
  Index := LyndonIndex d
  finiteIndex := inferInstance
  weight := lyndonWeight
  positive := lyndonWeight_pos
  bound i := i.property.2
  xIndex := xLyndon hd
  yIndex := yLyndon hd
  distinct := by intro e; cases congrArg (fun i : LyndonIndex d => i.val) e
  xWeight := rfl
  yWeight := rfl
  horizontal i hi := by
    have h : i.val.length = 1 := hi
    obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp h
    cases b
    · exact Or.inl (Subtype.ext hb)
    · exact Or.inr (Subtype.ext hb)
  correction := clearCorrection (bchCorrection d)
  mixed i m hm := bchCorrection_mixed d i m (mem_support_iff.mp
    (support_clearCorrection_subset (bchCorrection d) i (mem_support_iff.mpr hm)))
  homogeneous i m hm := bchCorrection_weight_sum d i (mem_support_iff.mp
    (support_clearCorrection_subset (bchCorrection d) i (mem_support_iff.mpr hm)))

def dividedCoordinates {d : ℕ} (hd : 1 ≤ d) (a : (integralLyndonModel hd).Point ℚ) : LyndonIndex d → ℚ :=
  dividedInput (commonDenominator (bchCorrection d)) lyndonWeight a.coord

theorem dividedCoordinates_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (dividedCoordinates hd) := by
  intro a b hab
  ext i
  have hD : (commonDenominator (bchCorrection d) : ℚ) ≠ 0 := by
    exact_mod_cast (commonDenominator_pos (bchCorrection d)).ne'
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hD)) (congrFun hab i)

theorem dividedCoordinates_product {d : ℕ} (hd : 1 ≤ d) (a b : (integralLyndonModel hd).Point ℚ) :
    dividedCoordinates hd ((integralLyndonModel hd).product a b) =
      bchCoordinate d (dividedCoordinates hd a) (dividedCoordinates hd b) := by
  funext i
  let D := commonDenominator (bchCorrection d)
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos (bchCorrection d)).ne'
  have hc := eval_clearCorrection (bchCorrection d) i (weight := productWeights d) (k := lyndonWeight i)
    (Sum.elim a.coord b.coord) (fun j => by cases j <;> exact lyndonWeight_pos _)
    (fun _ hm => bchCorrection_degree_ge_two d i hm)
    (fun m hm => bchCorrection_weight_sum d i (mem_support_iff.mp hm))
  have hx : dividedInput D (productWeights d) (Sum.elim a.coord b.coord) =
      Sum.elim (dividedCoordinates hd a) (dividedCoordinates hd b) := by
    funext v
    cases v <;> rfl
  rw [hx,eval_bchCorrection] at hc
  change ((D : ℚ)^(lyndonWeight i-1))⁻¹ * (a.coord i+b.coord i+
    (clearCorrection (bchCorrection d) i).eval₂ (Int.castRingHom ℚ) (Sum.elim a.coord b.coord)) = _
  rw [hc]
  unfold dividedCoordinates dividedInput
  field_simp [D,hD]
  ring

theorem dividedCoordinates_origin {d : ℕ} (hd : 1 ≤ d) :
    dividedCoordinates hd ((integralLyndonModel hd).origin : (integralLyndonModel hd).Point ℚ) = 0 := by
  funext i
  simp [dividedCoordinates,dividedInput,GradedModel.origin]

theorem dividedCoordinates_opposite {d : ℕ} (hd : 1 ≤ d) (a : (integralLyndonModel hd).Point ℚ) :
    dividedCoordinates hd ((integralLyndonModel hd).opposite a) = -dividedCoordinates hd a := by
  funext i
  simp [dividedCoordinates,dividedInput,GradedModel.opposite]

open scoped Classical in
theorem dividedCoordinates_axis {d : ℕ} (hd : 1 ≤ d) (i : LyndonIndex d) (t : ℚ) :
    dividedCoordinates hd ((integralLyndonModel hd).coordinateAxis i t) =
      Pi.single i (((commonDenominator (bchCorrection d) : ℚ)^(lyndonWeight i-1))⁻¹*t) := by
  funext j
  by_cases h : j = i <;> simp [h,dividedCoordinates,dividedInput,GradedModel.coordinateAxis,Pi.single_apply]

theorem integralPoint_eval_ext {d : ℕ} (M : GradedModel d) {σ : Type*} {a b : M.Point (MvPolynomial σ ℤ)}
    (h : ∀ x : σ → ℚ, M.coeffMap (eval₂Hom (Int.castRingHom ℚ) x) a = M.coeffMap (eval₂Hom (Int.castRingHom ℚ) x) b) : a = b := by
  apply GradedModel.Point.ext
  funext i
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply MvPolynomial.funext
  intro x
  rw [eval_map,eval_map]
  exact congrArg (fun p : M.Point ℚ => p.coord i) (h x)

instance {d : ℕ} (hd : 1 ≤ d) : (integralLyndonModel hd).ProductLaws where
  assoc := by
    apply integralPoint_eval_ext
    intro x
    simp only [GradedModel.coeffMap_product]
    apply dividedCoordinates_injective hd
    simp only [dividedCoordinates_product,bchCoordinate_assoc]
  leftId := by
    apply integralPoint_eval_ext
    intro x
    simp only [GradedModel.coeffMap_product,GradedModel.coeffMap_origin]
    apply dividedCoordinates_injective hd
    simp only [dividedCoordinates_product,dividedCoordinates_origin,bchCoordinate_zero_left]
  leftInv := by
    apply integralPoint_eval_ext
    intro x
    simp only [GradedModel.coeffMap_product,GradedModel.coeffMap_origin,GradedModel.coeffMap_opposite]
    apply dividedCoordinates_injective hd
    simp only [dividedCoordinates_product,dividedCoordinates_origin,dividedCoordinates_opposite,bchCoordinate_neg_left]

instance {d : ℕ} (hd : 1 ≤ d) : (integralLyndonModel hd).AxisLaws where
  add i _ := by
    classical
    apply integralPoint_eval_ext
    intro x
    simp only [GradedModel.coeffMap_product,GradedModel.coeffMap_coordinateAxis,map_add]
    apply dividedCoordinates_injective hd
    simp only [dividedCoordinates_product,dividedCoordinates_axis,bchCoordinate_axis,mul_add]

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset
namespace NilpotentActions.WordAlgebra

theorem StartsAt.neg {k : ℕ} {a : Algebra} (ha : StartsAt k a) : StartsAt k (-a) := by
  intro w hw
  simp [ha w hw]

theorem StartsAt.sub {k : ℕ} {a b : Algebra} (ha : StartsAt k a) (hb : StartsAt k b) : StartsAt k (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem startsAt_expSubOne {k : ℕ} (d : ℕ) {a : Algebra} (ha : StartsAt k a) :
    StartsAt k (expTrunc d a-1) := by
  unfold expTrunc
  rw [sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,add_sub_cancel_right]
  exact startsAt_sum _ fun j _ => ((ha.pow (j+1)).mono (by rw [Nat.succ_mul]; omega)).smul _

theorem startsAt_expSubOne_sub {k d : ℕ} (hd : 0 < d) {a : Algebra} (ha : StartsAt k a) :
    StartsAt (k+k) (expTrunc d a-1-a) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold expTrunc
  rw [sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,add_sub_cancel_right]
  rw [sum_range_succ']
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,add_sub_cancel_right]
  apply startsAt_sum
  intro j _
  apply StartsAt.smul
  apply (ha.pow (j+1+1)).mono
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

theorem startsAt_logTrunc_sub {k d : ℕ} (hd : 0 < d) {a : Algebra} (ha : StartsAt k a) :
    StartsAt (k+k) (logTrunc d a-a) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold logTrunc
  rw [sum_range_succ']
  have h₀ : logCoefficient 0 = 0 := rfl
  simp only [h₀,zero_smul,add_zero]
  rw [sum_range_succ']
  have h₁ : logCoefficient 1 = 1 := by norm_num [logCoefficient]
  simp only [Nat.zero_add,h₁,one_smul,pow_one,add_sub_cancel_right]
  apply startsAt_sum
  intro j _
  apply StartsAt.smul
  apply (ha.pow (j+1+1)).mono
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

theorem startsAt_logTrunc_degree {k : ℕ} (d : ℕ) {a : Algebra} (ha : StartsAt k a) :
    StartsAt k (logTrunc d a) := by
  unfold logTrunc
  apply startsAt_sum
  intro j _
  cases j with
  | zero => simp [StartsAt,logCoefficient]
  | succ j => exact ((ha.pow (j+1)).mono (by rw [Nat.succ_mul]; omega)).smul _

def tensorCommutatorDelta (d : ℕ) (a b : Algebra) : Algebra :=
  (expTrunc d a*expTrunc d b-expTrunc d b*expTrunc d a)*(expTrunc d (-a)*expTrunc d (-b))

theorem tensorCommutatorDelta_startsAt {i j : ℕ} (d : ℕ) {a b : Algebra}
    (ha : StartsAt i a) (hb : StartsAt j b) : StartsAt (i+j) (tensorCommutatorDelta d a b) := by
  have hl := (startsAt_expSubOne d ha).mul (startsAt_expSubOne d hb)
  have hr := (startsAt_expSubOne d hb).mul (startsAt_expSubOne d ha)
  rw [Nat.add_comm j i] at hr
  unfold tensorCommutatorDelta
  rw [show expTrunc d a*expTrunc d b-expTrunc d b*expTrunc d a =
    (expTrunc d a-1)*(expTrunc d b-1)-(expTrunc d b-1)*(expTrunc d a-1) by noncomm_ring]
  simpa only [Nat.add_zero] using (hl.sub hr).mul (startsAt_zero _)

theorem tensorCommutatorDelta_sub_bracket {i j d : ℕ} (hd : 0 < d) (hi : 0 < i) (hj : 0 < j)
    {a b : Algebra} (ha : StartsAt i a) (hb : StartsAt j b) :
    StartsAt (i+j+1) (tensorCommutatorDelta d a b-(a*b-b*a)) := by
  let U := expTrunc d a-1
  let V := expTrunc d b-1
  let S := expTrunc d (-a)*expTrunc d (-b)
  have hu : StartsAt i U := startsAt_expSubOne d ha
  have hv : StartsAt j V := startsAt_expSubOne d hb
  have hu' : StartsAt (i+i) (U-a) := startsAt_expSubOne_sub hd ha
  have hv' : StartsAt (j+j) (V-b) := startsAt_expSubOne_sub hd hb
  have hS : StartsAt 1 (S-1) := startsAt_expTrunc_prod_sub_one d (ha.mono hi).neg (hb.mono hj).neg
  have hl : StartsAt (i+j+1) (U*V-a*b) := by
    rw [show U*V-a*b = (U-a)*V+a*(V-b) by noncomm_ring]
    exact ((hu'.mul hv).mono (by omega)).add ((ha.mul hv').mono (by omega))
  have hr : StartsAt (i+j+1) (V*U-b*a) := by
    rw [show V*U-b*a = (V-b)*U+b*(U-a) by noncomm_ring]
    exact ((hv'.mul hu).mono (by omega)).add ((hb.mul hu').mono (by omega))
  have hprod : StartsAt (i+j) (U*V-V*U) := by
    have h := hv.mul hu
    rw [Nat.add_comm j i] at h
    exact (hu.mul hv).sub h
  unfold tensorCommutatorDelta
  change (StartsAt (i+j+1) ((expTrunc d a*expTrunc d b-expTrunc d b*expTrunc d a)*S-(a*b-b*a)))
  rw [show expTrunc d a*expTrunc d b-expTrunc d b*expTrunc d a = U*V-V*U by dsimp [U,V]; noncomm_ring,
    show (U*V-V*U)*S-(a*b-b*a) = (U*V-V*U)*(S-1)+((U*V-a*b)-(V*U-b*a)) by noncomm_ring]
  exact (hprod.mul hS).add (hl.sub hr)

theorem tensorCommutatorLog_leading {i j d : ℕ} (hd : 0 < d) (hi : 0 < i) (hj : 0 < j)
    {a b : Algebra} (ha : StartsAt i a) (hb : StartsAt j b) :
    StartsAt (i+j) (logTrunc d (tensorCommutatorDelta d a b)) ∧
      StartsAt (i+j+1) (logTrunc d (tensorCommutatorDelta d a b)-(a*b-b*a)) := by
  have h := tensorCommutatorDelta_startsAt d ha hb
  refine ⟨startsAt_logTrunc_degree d h,?_⟩
  rw [show logTrunc d (tensorCommutatorDelta d a b)-(a*b-b*a) =
    (logTrunc d (tensorCommutatorDelta d a b)-tensorCommutatorDelta d a b)+
      (tensorCommutatorDelta d a b-(a*b-b*a)) by abel]
  exact ((startsAt_logTrunc_sub hd h).mono (by omega)).add (tensorCommutatorDelta_sub_bracket hd hi hj ha hb)

theorem expTrunc_truncate_mul_neg (d : ℕ) {a : Algebra} (ha : StartsAt 1 a) :
    expTrunc d (truncate d a)*expTrunc d (truncate d (-a)) = 1 := by
  rw [expTrunc_eq_exp (truncate_augmentation_pow_eq_zero d ha),
    expTrunc_eq_exp (truncate_augmentation_pow_eq_zero d ha.neg),map_neg]
  exact IsNilpotent.exp_mul_exp_neg_self ⟨d+1,truncate_augmentation_pow_eq_zero d ha⟩

theorem truncate_tensorCommutatorDelta (d : ℕ) {a b : Algebra} (ha : StartsAt 1 a) (hb : StartsAt 1 b) :
    truncate d (tensorCommutatorDelta d a b) =
      expTrunc d (truncate d a)*expTrunc d (truncate d b)*expTrunc d (truncate d (-a))*expTrunc d (truncate d (-b))-1 := by
  change truncateAlg d (tensorCommutatorDelta d a b) = _
  simp only [tensorCommutatorDelta,map_sub,map_mul,map_expTrunc,sub_mul]
  change expTrunc d (truncate d a)*expTrunc d (truncate d b)*(expTrunc d (truncate d (-a))*expTrunc d (truncate d (-b)))-
    expTrunc d (truncate d b)*expTrunc d (truncate d a)*(expTrunc d (truncate d (-a))*expTrunc d (truncate d (-b))) = _
  have h : expTrunc d (truncate d b)*expTrunc d (truncate d a)*
        (expTrunc d (truncate d (-a))*expTrunc d (truncate d (-b))) = 1 := by
    rw [← mul_assoc, mul_assoc (expTrunc d (truncate d b)),expTrunc_truncate_mul_neg d ha,mul_one,
      expTrunc_truncate_mul_neg d hb]
  rw [h,mul_assoc (expTrunc d (truncate d a)*expTrunc d (truncate d b))]

theorem StartsAt.of_truncate_eq {d k : ℕ} {a b : Algebra} (hb : StartsAt k b)
    (hk : k ≤ d+1) (h : truncate d a = truncate d b) : StartsAt k a := by
  intro w hw
  have hwd : w.length ≤ d := by omega
  have hcoeff := congrArg (fun x => shortCoeff x ⟨w,hwd⟩) h
  exact hcoeff.trans (hb w hw)

theorem bracket_sub_of_approx {i j : ℕ} {a a' b b' : Algebra} (ha : StartsAt i a) (ha' : StartsAt i a')
    (hb : StartsAt j b) (hb' : StartsAt j b') (hx : StartsAt (i+1) (a-a')) (hy : StartsAt (j+1) (b-b')) :
    StartsAt (i+j+1) ((a*b-b*a)-(a'*b'-b'*a')) := by
  rw [show (a*b-b*a)-(a'*b'-b'*a') = ((a-a')*b+a'*(b-b'))-((b-b')*a+b'*(a-a')) by noncomm_ring]
  have h₁ : StartsAt (i+j+1) ((a-a')*b) := by simpa only [Nat.add_right_comm] using hx.mul hb
  have h₂ : StartsAt (i+j+1) (a'*(b-b')) := by simpa only [Nat.add_assoc] using ha'.mul hy
  have h₃ : StartsAt (i+j+1) ((b-b')*a) := by simpa only [Nat.add_right_comm,Nat.add_comm j i] using hy.mul ha
  have h₄ : StartsAt (i+j+1) (b'*(a-a')) := by
    have h := hb'.mul hx
    rwa [show j+(i+1) = i+j+1 by omega] at h
  exact (h₁.add h₂).sub (h₃.add h₄)

end NilpotentActions.WordAlgebra
end

noncomputable section
open Finset MvPolynomial
namespace NilpotentActions.WordAlgebra

open GradedModel (BracketTree)
variable {d : ℕ} (hd : 1 ≤ d)

def tensorImage (p : (integralLyndonModel hd).Point ℚ) : Algebra :=
  lyndonCoordinateWord d (dividedCoordinates hd p)

theorem tensorImage_startsAt (p : (integralLyndonModel hd).Point ℚ) : StartsAt 1 (tensorImage hd p) :=
  lyndonCoordinateWord_startsAt d _

theorem tensorImage_inv (p : (integralLyndonModel hd).Point ℚ) : tensorImage hd p⁻¹ = -tensorImage hd p := by
  unfold tensorImage
  change lyndonCoordinateWord d (dividedCoordinates hd ((integralLyndonModel hd).opposite p)) = _
  rw [dividedCoordinates_opposite,map_neg]

theorem tensorImage_mul (a b : (integralLyndonModel hd).Point ℚ) :
    truncate d (tensorImage hd (a*b)) = bchTruncated d (truncate d (tensorImage hd a)) (truncate d (tensorImage hd b)) := by
  change lyndonCoordinateTruncated d (dividedCoordinates hd ((integralLyndonModel hd).product a b)) = _
  rw [dividedCoordinates_product,lyndonCoordinateTruncated_bch]
  rfl

def tensorExponential : (integralLyndonModel hd).Point ℚ →* Truncated d where
  toFun p := expTrunc d (truncate d (tensorImage hd p))
  map_one' := by
    change expTrunc d (lyndonCoordinateTruncated d (dividedCoordinates hd (integralLyndonModel hd).origin)) = 1
    rw [dividedCoordinates_origin,map_zero,expTrunc_zero]
  map_mul' a b := by
    rw [tensorImage_mul,← truncate_bchWord]
    exact expTrunc_bchWord d (tensorImage_startsAt hd a) (tensorImage_startsAt hd b)

theorem tensorImage_commutator_log (a b : (integralLyndonModel hd).Point ℚ) :
    truncate d (tensorImage hd (a*b*a⁻¹*b⁻¹)) =
      truncate d (logTrunc d (tensorCommutatorDelta d (tensorImage hd a) (tensorImage hd b))) := by
  let g := a*b*a⁻¹*b⁻¹
  have hpow := truncate_augmentation_pow_eq_zero d (tensorImage_startsAt hd g)
  have he : tensorExponential hd g-1 = truncate d (tensorCommutatorDelta d (tensorImage hd a) (tensorImage hd b)) := by
    dsimp only [g]
    simp only [map_mul]
    change expTrunc d (truncate d (tensorImage hd a))*expTrunc d (truncate d (tensorImage hd b))*
      expTrunc d (truncate d (tensorImage hd a⁻¹))*expTrunc d (truncate d (tensorImage hd b⁻¹))-1 = _
    rw [tensorImage_inv,tensorImage_inv,truncate_tensorCommutatorDelta d (tensorImage_startsAt hd a) (tensorImage_startsAt hd b)]
  calc
    _ = logTrunc d (tensorExponential hd g-1) := (expLogTrunc hpow).2.symm
    _ = _ := by rw [he]; exact (map_logTrunc (truncateAlg d) _ _).symm

theorem tensorImage_axis_letter (b : Bool) (t : ℚ) :
    tensorImage hd ((integralLyndonModel hd).coordinateAxis (if b then yLyndon hd else xLyndon hd) t) =
      t • wordBasis (letterWord b) := by
  classical
  unfold tensorImage
  rw [dividedCoordinates_axis,lyndonCoordinateWord,Fintype.linearCombination_apply_single]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,lyndonWeight,xLyndon,yLyndon,List.length_singleton,
    Nat.sub_self,pow_zero,inv_one,one_mul,lyndonBasisWord]
  all_goals rw [lyndonBracket]; rfl

theorem bracketTree_leaves_pos (t : BracketTree) : 0 < t.leaves := by
  induction t <;> simp_all [BracketTree.leaves,Nat.add_pos_left]

theorem tensorImage_bracketTree (t : BracketTree) (hlen : t.leaves ≤ d) (u : Fin t.leaves → ℚ) :
    let a := tensorImage hd ((integralLyndonModel hd).bracketValue t u)
    StartsAt t.leaves a ∧ StartsAt (t.leaves+1) (a-(∏ j, u j) • tensorBracket t) := by
  induction t with
  | x =>
    change StartsAt 1 _ ∧ StartsAt (1+1) _
    have he := tensorImage_axis_letter hd false (u ⟨0,Nat.zero_lt_one⟩)
    change tensorImage hd ((integralLyndonModel hd).bracketValue .x u) = _ at he
    refine ⟨tensorImage_startsAt hd _,?_⟩
    let u' : Fin 1 → ℚ := u
    have hp : (∏ j, u j) = u' 0 := Fin.prod_univ_one u'
    rw [he,hp]
    change StartsAt 2 ((u' 0 • wordBasis (letterWord false))-(u' 0 • wordBasis (letterWord false)))
    simp [StartsAt]
  | y =>
    change StartsAt 1 _ ∧ StartsAt (1+1) _
    have he := tensorImage_axis_letter hd true (u ⟨0,Nat.zero_lt_one⟩)
    change tensorImage hd ((integralLyndonModel hd).bracketValue .y u) = _ at he
    refine ⟨tensorImage_startsAt hd _,?_⟩
    let u' : Fin 1 → ℚ := u
    have hp : (∏ j, u j) = u' 0 := Fin.prod_univ_one u'
    rw [he,hp]
    change StartsAt 2 ((u' 0 • wordBasis (letterWord true))-(u' 0 • wordBasis (letterWord true)))
    simp [StartsAt]
  | bracket s t ihs iht =>
    let us := u ∘ Fin.castAdd t.leaves
    let ut := u ∘ Fin.natAdd s.leaves
    let a := (integralLyndonModel hd).bracketValue s us
    let b := (integralLyndonModel hd).bracketValue t ut
    let A := tensorImage hd a
    let B := tensorImage hd b
    let A' := (∏ j, us j) • tensorBracket s
    let B' := (∏ j, ut j) • tensorBracket t
    have hle : s.leaves+t.leaves ≤ d := hlen
    obtain ⟨ha,ha'⟩ := ihs (by omega) us
    obtain ⟨hb,hb'⟩ := iht (by omega) ut
    change StartsAt s.leaves A at ha
    change StartsAt (s.leaves+1) (A-A') at ha'
    change StartsAt t.leaves B at hb
    change StartsAt (t.leaves+1) (B-B') at hb'
    have hA' : StartsAt s.leaves A' := by
      rw [show A' = A-(A-A') by abel]
      exact ha.sub (ha'.mono (by omega))
    have hB' : StartsAt t.leaves B' := by
      rw [show B' = B-(B-B') by abel]
      exact hb.sub (hb'.mono (by omega))
    have happrox := bracket_sub_of_approx ha hA' hb hB' ha' hb'
    obtain ⟨h₁,h₂⟩ := tensorCommutatorLog_leading hd (bracketTree_leaves_pos s) (bracketTree_leaves_pos t) ha hb
    have he := tensorImage_commutator_log hd a b
    have h₃ : StartsAt (s.leaves+t.leaves+1)
        (tensorImage hd (a*b*a⁻¹*b⁻¹)-(A*B-B*A)) := by
      apply StartsAt.of_truncate_eq (d := d) h₂ (by omega)
      simp only [map_sub,he,A,B]
    refine ⟨h₁.of_truncate_eq (by omega) he,?_⟩
    have htarget : (∏ j, u j) • tensorBracket (.bracket s t) = A'*B'-B'*A' := by
      have hp : (∏ j, u j) = (∏ j, us j)*(∏ j, ut j) :=
        Fin.prod_univ_add (show Fin (s.leaves+t.leaves) → ℚ from u)
      rw [hp]
      change ((∏ j, us j)*(∏ j, ut j)) • (tensorBracket s*tensorBracket t-tensorBracket t*tensorBracket s) = _
      simp only [A',B',smul_sub,smul_mul_smul_comm,mul_comm (∏ j, ut j) (∏ j, us j)]
    change StartsAt (s.leaves+t.leaves+1) (tensorImage hd (a*b*a⁻¹*b⁻¹)-(∏ j, u j) • tensorBracket (.bracket s t))
    rw [htarget,show tensorImage hd (a*b*a⁻¹*b⁻¹)-(A'*B'-B'*A') =
      (tensorImage hd (a*b*a⁻¹*b⁻¹)-(A*B-B*A))+((A*B-B*A)-(A'*B'-B'*A')) by abel]
    exact h₃.add happrox

def standardBracketTree (w : List Bool) (hw : IsLyndon w) : BracketTree :=
  if h : 1 < w.length then
    let s := chooseStandardSplit w hw h
    .bracket (standardBracketTree s.left s.leftLyndon) (standardBracketTree s.right s.rightLyndon)
  else letterTree (w.head hw.1)
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

theorem standardBracketTree_eval (w : List Bool) (hw : IsLyndon w) :
    (standardBracketTree w hw).leaves = w.length ∧ tensorBracket (standardBracketTree w hw) = lyndonBracket (R := ℚ) w hw := by
  rw [standardBracketTree,lyndonBracket]
  by_cases h : 1 < w.length
  · rw [dif_pos h,dif_pos h]
    let s := chooseStandardSplit w hw h
    obtain ⟨hl,hle⟩ := standardBracketTree_eval s.left s.leftLyndon
    obtain ⟨hr,hre⟩ := standardBracketTree_eval s.right s.rightLyndon
    refine ⟨?_,?_⟩
    · change (standardBracketTree s.left s.leftLyndon).leaves+(standardBracketTree s.right s.rightLyndon).leaves = w.length
      rw [hl,hr,← List.length_append,← s.joined]
    · change tensorBracket (standardBracketTree s.left s.leftLyndon) *
        tensorBracket (standardBracketTree s.right s.rightLyndon) -
        tensorBracket (standardBracketTree s.right s.rightLyndon) *
        tensorBracket (standardBracketTree s.left s.leftLyndon) = _
      rw [hle,hre]
  · rw [dif_neg h,dif_neg h]
    cases w with
    | nil => exact (hw.1 rfl).elim
    | cons b l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by
        change ¬ 1 < l.length+1 at h
        omega)
      subst l
      cases b <;> exact ⟨rfl,rfl⟩
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

theorem readGradedCoordinate_congr {i : LyndonIndex d} {a b : Algebra}
    (h : StartsAt (lyndonWeight i+1) (a-b)) : readGradedCoordinate i a = readGradedCoordinate i b := by
  have he : gradedSlice FreeMonoid.length (lyndonWeight i) a = gradedSlice FreeMonoid.length (lyndonWeight i) b := by
    ext w
    simp only [gradedSlice_coeff]
    by_cases hw : w.length = lyndonWeight i
    · have hz := h w (by omega)
      rw [MonoidAlgebra.coeff_sub,Finsupp.sub_apply] at hz
      simp [hw,sub_eq_zero.mp hz]
    · simp [hw]
  simp only [readGradedCoordinate,he]

theorem rational_bracketWitness (i : LyndonIndex d)
    (u : Fin (standardBracketTree i.val i.property.1).leaves → ℚ)
    (j : LyndonIndex d) (hj : lyndonWeight j ≤ lyndonWeight i) :
    ((integralLyndonModel hd).bracketValue (standardBracketTree i.val i.property.1) u).coord j =
      if j = i then (commonDenominator (bchCorrection d) : ℚ)^(lyndonWeight i-1)*∏ k, u k else 0 := by
  classical
  let t := standardBracketTree i.val i.property.1
  let p := (integralLyndonModel hd).bracketValue t u
  let c : ℚ := ∏ k, u k
  let v : LyndonIndex d → ℚ := Pi.single i c
  have ⟨ht,ht'⟩ := standardBracketTree_eval i.val i.property.1
  have hlen : t.leaves ≤ d := ht.trans_le i.property.2
  have h := (tensorImage_bracketTree hd t hlen u).2
  have he : lyndonCoordinateWord d v = c • tensorBracket t := by
    rw [lyndonCoordinateWord,Fintype.linearCombination_apply_single]
    congr 1
    exact ht'.symm
  have h' : StartsAt (lyndonWeight j+1) (tensorImage hd p-lyndonCoordinateWord d v) := by
    rw [he]
    exact h.mono (Nat.add_le_add_right (hj.trans_eq ht.symm) 1)
  have hread := readGradedCoordinate_congr (i := j) h'
  change readGradedCoordinate j (lyndonCoordinateWord d (dividedCoordinates hd p)) =
    readGradedCoordinate j (lyndonCoordinateWord d v) at hread
  rw [readGradedCoordinate_coordinateWord,readGradedCoordinate_coordinateWord] at hread
  let D := commonDenominator (bchCorrection d)
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (commonDenominator_pos (bchCorrection d)).ne'
  change ((D : ℚ)^(lyndonWeight j-1))⁻¹*p.coord j = v j at hread
  have hp : p.coord j = (D : ℚ)^(lyndonWeight j-1)*v j := by
    have hh := congrArg (fun z : ℚ => (D : ℚ)^(lyndonWeight j-1)*z) hread
    simpa only [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hD),one_mul] using hh
  change p.coord j = if j = i then (D : ℚ)^(lyndonWeight i-1)*c else 0
  rw [hp]
  by_cases hji : j = i <;> simp [v,Pi.single_apply,hji]

instance {d : ℕ} (hd : 1 ≤ d) : (integralLyndonModel hd).BracketLaws where
  witness i := by
    classical
    let M := integralLyndonModel hd
    let t := standardBracketTree i.val i.property.1
    let D := commonDenominator (bchCorrection d)
    let c : ℤ := (D : ℤ)^(lyndonWeight i-1)
    have hD : (D : ℤ) ≠ 0 := by exact_mod_cast (commonDenominator_pos (bchCorrection d)).ne'
    refine ⟨t,c,(standardBracketTree_eval i.val i.property.1).1,pow_ne_zero _ hD,?_⟩
    intro j hj
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    apply MvPolynomial.funext
    intro u
    let φ := eval₂Hom (Int.castRingHom ℚ) u
    rw [eval_map,eval_map]
    have hmap := M.map_bracketValue φ t (MvPolynomial.X : Fin t.leaves → MvPolynomial (Fin t.leaves) ℤ)
    have hu : φ ∘ (MvPolynomial.X : Fin t.leaves → MvPolynomial (Fin t.leaves) ℤ) = u := by
      funext k
      simp [φ]
    rw [hu] at hmap
    have hc := congrArg (fun p : M.Point ℚ => p.coord j) hmap
    change φ ((M.bracketValue t MvPolynomial.X).coord j) = (M.bracketValue t u).coord j at hc
    have hfinal : φ ((M.bracketValue t MvPolynomial.X).coord j) =
        φ (if j = i then (C c : MvPolynomial (Fin t.leaves) ℤ)*∏ k, X k else 0) := by
      rw [hc,rational_bracketWitness hd i u j hj]
      split_ifs <;> simp [φ,c,D]
      left
      rfl
    by_cases hji : j = i
    · simpa only [φ,M,MvPolynomial.coe_eval₂Hom,if_pos hji] using hfinal
    · simpa only [φ,M,MvPolynomial.coe_eval₂Hom,if_neg hji] using hfinal

end NilpotentActions.WordAlgebra
end
