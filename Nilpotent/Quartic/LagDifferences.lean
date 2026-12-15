module

public import Nilpotent.Quartic.ConditionalGram

/-!
# Lag differences
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.RowObservation

variable {R E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n N K : ℕ}

def takeLabels (h : n ≤ N) (y : Fin N → R) : Fin n → R := fun i => y (Fin.castLE h i)

abbrev suffixFiber (h : n ≤ N) (x : Fin n → R) := takeLabels h ⁻¹' {x}

def appendFiberEquiv (x : Fin n → R) (l : ℕ) :
    (Fin l → R) ≃ suffixFiber (Nat.le_add_right n l) x where
  toFun y := ⟨Fin.append x y,by
    change takeLabels _ _ = x
    funext i
    exact Fin.append_left x y i⟩
  invFun y i := y.val (Fin.natAdd n i)
  left_inv y := by funext i; exact Fin.append_right x y i
  right_inv y := by
    apply Subtype.ext
    have hy : (fun i : Fin n => y.val (Fin.castAdd l i)) = x := y.property
    exact (congrArg (fun f => Fin.append f (fun i : Fin l => y.val (Fin.natAdd n i)))
      hy.symm).trans Fin.append_castAdd_natAdd

def extendFiberEquiv (h : n ≤ N) (x : Fin n → R) (l : ℕ) :
    (suffixFiber h x × (Fin l → R)) ≃ suffixFiber (h.trans (Nat.le_add_right N l)) x where
  toFun z := ⟨Fin.append z.1.val z.2,by
    change takeLabels _ _ = x
    refine Eq.trans ?_ (show takeLabels h z.1.val = x from z.1.property)
    funext i
    exact Fin.append_left _ _ (Fin.castLE h i)⟩
  invFun z := (⟨takeLabels (Nat.le_add_right N l) z.val,z.property⟩,
    fun i => z.val (Fin.natAdd N i))
  left_inv z := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext i
      exact Fin.append_left _ _ i
    · funext i
      exact Fin.append_right _ _ i
  right_inv z := Subtype.ext Fin.append_castAdd_natAdd

variable (P : ℕ → RowObservation R)

theorem historyMass_fiber (hn : 0 < n) (h : n ≤ N) (x : Fin n → R) :
    HasSum (fun y : suffixFiber h x => historyMass P y.val) (historyMass P x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (appendFiberEquiv x l).hasSum_iff.mp (historyMass_marginal P hn x l)

/-- The conditional mean on a prefix is characterized by its integral on
each fiber. The column is held fixed throughout. -/
def IsHistoryMean (h : n ≤ N) (f : (Fin N → R) → E) (g : (Fin n → R) → E) : Prop :=
  ∀ x, HasSum (fun y : suffixFiber h x => historyMass P y.val • f y.val)
    (historyMass P x • g x)

theorem isHistoryMean_prefix (hn : 0 < n) (h : n ≤ N) (g : (Fin n → R) → E) :
    IsHistoryMean P h (fun y => g (takeLabels h y)) g := by
  intro x
  simpa only [show ∀ y : suffixFiber h x, takeLabels h y.val = x from fun y => y.property] using
    (historyMass_fiber P hn h x).smul_const (g x)

theorem isHistoryMean_gram {Z : Type*} [Fintype Z] (hn : 0 < n) (h : n ≤ N)
    {v : R → Z → ℂ} (hv : Summable (fun r => rowGramEnergy (v r))) :
    IsHistoryMean P h (fun y => conditionalGram P y v) (fun x => conditionalGram P x v) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  intro x
  apply (appendFiberEquiv x l).hasSum_iff.mp
  have he := (conditionalGram_prefix P hn x l hv).const_smul (historyMass P x)
  simp only [← mul_smul,suffixProbability,mul_div_cancel₀ _ (historyMass_positive P hn x).ne'] at he
  exact he

namespace IsHistoryMean
variable {P} {h : n ≤ N} {f g : (Fin N → R) → E} {u v : (Fin n → R) → E}

theorem sub (hf : IsHistoryMean P h f u) (hg : IsHistoryMean P h g v) :
    IsHistoryMean P h (fun y => f y - g y) (fun x => u x - v x) := by
  intro x
  simpa only [smul_sub] using (hf x).sub (hg x)

theorem map (hf : IsHistoryMean P h f u) (T : E →L[ℝ] F) :
    IsHistoryMean P h (fun y => T (f y)) (fun x => T (u x)) := by
  intro x
  simpa only [Function.comp_def,map_smul] using (hf x).map T T.continuous

theorem extend [FiniteDimensional ℝ E] (hf : IsHistoryMean P h f u)
    (hn : 0 < n) (hk : N ≤ K) :
    IsHistoryMean P (h.trans hk) (fun z => f (takeLabels hk z)) u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro x
  let e := extendFiberEquiv h x l
  let g := fun z : suffixFiber h x × (Fin l → R) =>
    historyMass P (Fin.append z.1.val z.2) • f z.1.val
  have hr (y : suffixFiber h x) := historyMass_marginal P (hn.trans_le h) y.val l
  have hnorm (y : suffixFiber h x) : HasSum (fun z => ‖g (y,z)‖)
      ‖historyMass P y.val • f y.val‖ := by
    simpa only [g,norm_smul,Real.norm_of_nonneg
      (historyMass_positive P (show 0 < N+l by omega) _).le,
      Real.norm_of_nonneg (historyMass_positive P (hn.trans_le h) _).le] using
      (hr y).mul_right ‖f y.val‖
  have hs := (sumCost_product (fun z => norm_nonneg (g z)) (hf x).summable.norm
    (fun y => ⟨(hnorm y).summable,(hnorm y).tsum_eq.le⟩)).1.of_norm
  apply e.hasSum_iff.mp
  have he : (fun z : suffixFiber (h.trans hk) x => historyMass P z.val •
      f (takeLabels hk z.val)) ∘ e = g := by
    funext z
    have ht : takeLabels hk (Fin.append z.1.val z.2) = z.1.val := by
      funext i
      exact Fin.append_left _ _ i
    change historyMass P (Fin.append z.1.val z.2) • f (takeLabels hk (Fin.append z.1.val z.2)) = _
    rw [ht]
  rw [he]
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  exact (tsum_congr fun y => ((hr y).smul_const (f y.val)).tsum_eq).trans (hf x).tsum_eq

end IsHistoryMean
end NilpotentActions.RowObservation
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
theorem matrixHSsq_sub (A B : Matrix Z Z ℂ) :
    matrixHSsq (A-B) = matrixHSsq A + matrixHSsq B - 2*(Bᴴ*A).trace.re := by
  have he : (Aᴴ*B).trace.re = (Bᴴ*A).trace.re := by
    have hh := Matrix.trace_conjTranspose (Bᴴ*A)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hh
    rw [hh,Complex.star_def,Complex.conj_re]
  rw [matrixHSsq_trace,Matrix.conjTranspose_sub,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,he,matrixHSsq_trace,matrixHSsq_trace]
  ring

omit [DecidableEq Z] in
theorem matrixHSsq_variance (A : I → Matrix Z Z ℂ) (D : Matrix Z Z ℂ)
    (h : ∑ i, A i = (Fintype.card I:ℝ) • D) :
    (∑ i, matrixHSsq (A i)) =
      (Fintype.card I:ℝ) * matrixHSsq D + ∑ i, matrixHSsq (A i - D) := by
  have he : (∑ i, (Dᴴ * A i).trace.re) = (Fintype.card I:ℝ) * matrixHSsq D := by
    rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,h,Matrix.mul_smul,
      Matrix.trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,matrixHSsq_trace]
  simp_rw [matrixHSsq_sub]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,he]
  ring

omit [DecidableEq Z] in
theorem matrixHSsq_gram_cycle (B : Matrix Z Z ℂ) : matrixHSsq (B*Bᴴ) = matrixHSsq (Bᴴ*B) := by
  rw [matrixHSsq_trace,matrixHSsq_trace,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm B,Matrix.mul_assoc,Matrix.mul_assoc]

theorem compression_cycle (D M : Matrix Z Z ℂ) (hD : D.PosSemidef) (hM : Mᴴ = M) :
    let S := CFC.sqrt D
    matrixHSsq (M*D*M) = matrixHSsq (S*M^2*S) := by
  intro S
  have hs : Sᴴ = S := (CFC.sqrt_nonneg D).posSemidef.isHermitian.eq
  have hh : S*S = D := (pow_two S).symm.trans (CFC.sq_sqrt D hD.nonneg)
  have he := matrixHSsq_gram_cycle (M*S)
  rw [Matrix.conjTranspose_mul,hs,hM,Matrix.mul_assoc,← Matrix.mul_assoc S S M,hh] at he
  simpa only [pow_two,Matrix.mul_assoc] using he

theorem compressionEnergy_sum (D : Matrix Z Z ℂ) (hD : D.PosSemidef)
    (M : I → Matrix Z Z ℂ) (hM : ∀ i, (M i)ᴴ = M i)
    (hsum : ∑ i, (M i)^2 = (Fintype.card I:ℝ) • (1 : Matrix Z Z ℂ)) :
    let S := CFC.sqrt D
    (∑ i, matrixHSsq (M i*D*M i)) = (Fintype.card I:ℝ) * matrixHSsq D +
      ∑ i, matrixHSsq (S*((M i)^2 - 1)*S) := by
  intro S
  have hs : S*S = D := (pow_two S).symm.trans (CFC.sq_sqrt D hD.nonneg)
  have he : (∑ i, S*(M i)^2*S) = (Fintype.card I:ℝ) • D := by
    rw [← Finset.sum_mul,← Finset.mul_sum,hsum,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hs]
  have hu := matrixHSsq_variance (fun i => S*(M i)^2*S) D he
  have hc (i) : matrixHSsq (M i*D*M i) = matrixHSsq (S*(M i)^2*S) :=
    compression_cycle D (M i) hD (hM i)
  simp only [hc,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs]
  exact hu

/-- Averaging the compression energies increases the squared Hilbert–Schmidt
norm by the variance of the conjugated child masks. -/
theorem compressionEnergy [Nonempty I] (D : Matrix Z Z ℂ) (hD : D.PosSemidef)
    (M : I → Matrix Z Z ℂ) (hM : ∀ i, (M i)ᴴ = M i)
    (hsum : ∑ i, (M i)^2 = (Fintype.card I:ℝ) • (1 : Matrix Z Z ℂ)) :
    let S := CFC.sqrt D
    let V := (Fintype.card I:ℝ)⁻¹ * ∑ i, matrixHSsq (S*((M i)^2 - 1)*S)
    (Fintype.card I:ℝ)⁻¹ * (∑ i, matrixHSsq (M i*D*M i)) - matrixHSsq D = V ∧ 0 ≤ V := by
  intro S V
  have hc : (Fintype.card I:ℝ) ≠ 0 := by positivity
  refine ⟨?_,mul_nonneg (by positivity) (sum_nonneg fun _ _ => matrixHSsq_nonneg _)⟩
  rw [compressionEnergy_sum D hD M hM hsum,mul_add,← mul_assoc,inv_mul_cancel₀ hc,one_mul,
    add_sub_cancel_left]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem sumCost_fiber {X Y : Type*} (T : X → Y) {f : X → ℝ} {b : Y → ℝ}
    (hf : 0 ≤ f) (hb : Summable b)
    (h : ∀ y, Summable (fun x : T ⁻¹' {y} => f x.val) ∧
      (∑' x : T ⁻¹' {y}, f x.val) ≤ b y) :
    Summable f ∧ (∑' x, f x) ≤ ∑' y, b y := by
  have he (x) : ∃! y, x ∈ T ⁻¹' {y} := ⟨T x,rfl,fun y hy => Eq.symm hy⟩
  have hs := hb.of_nonneg_of_le
    (fun y => tsum_nonneg (fun x : T ⁻¹' {y} => hf x.val)) (fun y => (h y).2)
  have hg := (summable_partition hf he).mpr ⟨fun y => (h y).1,hs⟩
  exact ⟨hg,(hg.hasSum.tsum_fiberwise T).tsum_eq.symm.trans_le
    (hs.tsum_le_tsum (fun y => (h y).2) hb)⟩

variable {R Z : Type*} [Fintype Z]

def hsPair (B : Matrix Z Z ℂ) : Matrix Z Z ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (Bᴴ*A).trace.re
      map_add' := by intro A D; rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
      map_smul' := by
        intro t A
        rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,sub_zero]
        rfl }

theorem hsPair_abs_le (B A : Matrix Z Z ℂ) :
    |hsPair B A| ≤ ‖B‖ * matrixNuclear A := by
  have he : LinearMap.trace ℂ (EuclideanSpace ℂ Z) ((Bᴴ*A).toEuclideanLin) = (Bᴴ*A).trace :=
    Matrix.trace_toLin_eq (Bᴴ*A) (EuclideanSpace.basisFun Z ℂ).toBasis
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← he,Matrix.toLpLin_mul_same,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact norm_trace_adjoint_comp_le A.toEuclideanLin B.toEuclideanLin

theorem matrixHSsq_difference (A B : Matrix Z Z ℂ) :
    matrixHSsq (A-B) = matrixHSsq A - matrixHSsq B - 2 * hsPair B (A-B) := by
  rw [matrixHSsq_sub,map_sub,show hsPair B A = (Bᴴ*A).trace.re from rfl,
    show hsPair B B = matrixHSsq B from (matrixHSsq_trace B).symm]
  ring

namespace RowObservation

variable {n N : ℕ} {P : ℕ → RowObservation R} {p : n ≤ N}
  {f : (Fin N → R) → Matrix Z Z ℂ} {g : (Fin n → R) → Matrix Z Z ℂ}

theorem IsHistoryMean.pair (hf : IsHistoryMean P p f g) (x : Fin n → R) (B : Matrix Z Z ℂ)
    (t : ℝ) : HasSum (fun y : suffixFiber p x =>
      t * (historyMass P y.val * hsPair B (f y.val))) (t * (historyMass P x * hsPair B (g x))) :=
  (hf.map (hsPair B) x).mul_left t

def historySquare (P : ℕ → RowObservation R) (t : ℝ)
    (f : (Fin N → R) → Matrix Z Z ℂ) (y : Fin N → R) : ℝ :=
  t * (historyMass P y * matrixHSsq (f y))

theorem historySquare_nonneg (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ historySquare P t f :=
  fun _ => mul_nonneg ht (mul_nonneg (historyMass_positive P hn _).le (matrixHSsq_nonneg _))

end RowObservation
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.RowObservation

variable {n N : ℕ} {R Z : Type*} [Fintype Z] (P : ℕ → RowObservation R)

/-- On the fiber of a fixed prefix, the linear term only sees the conditional
mean of the increment. The parent compression is constant on the fiber. -/
theorem historySquare_change (hn : 0 < n) (p : n ≤ N)
    (A : (Fin N → R) → Matrix Z Z ℂ) (B g : (Fin n → R) → Matrix Z Z ℂ)
    (hm : IsHistoryMean P p (fun y => A y - B (takeLabels p y)) g)
    {D t : ℝ} (ht : 0 ≤ t) (hD : ∀ x, ‖B x‖ ≤ D)
    (hA : Summable (historySquare P t A))
    (hB : Summable (historySquare P t (fun y => B (takeLabels p y))))
    (hg : Summable (fun x => t * (historyMass P x * matrixNuclear (g x)))) :
    let δ := historySquare P t (fun y => A y - B (takeLabels p y))
    Summable δ ∧ (∑' y, δ y) ≤
      (∑' y, historySquare P t A y) - (∑' y, historySquare P t (fun z => B (takeLabels p z)) y) +
        2*D * ∑' x, t * (historyMass P x * matrixNuclear (g x)) := by
  intro δ
  let b := fun y => B (takeLabels p y)
  let w := fun x => t * (historyMass P x * matrixNuclear (g x))
  let a := fun x => ∑' y : suffixFiber p x, historySquare P t A y.val
  let c := fun x => ∑' y : suffixFiber p x, historySquare P t b y.val
  have ha : HasSum a (∑' y, historySquare P t A y) := hA.hasSum.tsum_fiberwise (takeLabels p)
  have hc : HasSum c (∑' y, historySquare P t b y) := hB.hasSum.tsum_fiberwise (takeLabels p)
  have hh := (ha.sub hc).add (hg.hasSum.mul_left (2*D))
  have hu : Summable δ ∧ (∑' y, δ y) ≤ ∑' x, (a x - c x + 2*D*w x) := by
    refine sumCost_fiber (takeLabels p) (historySquare_nonneg (hn.trans_le p) ht)
      hh.summable ?_
    intro x
    have hsA : HasSum (fun y : suffixFiber p x => historySquare P t A y.val) (a x) :=
      (hA.subtype (fun y => y ∈ suffixFiber p x)).hasSum
    have hsB : HasSum (fun y : suffixFiber p x => historySquare P t b y.val) (c x) :=
      (hB.subtype (fun y => y ∈ suffixFiber p x)).hasSum
    have hd : HasSum (fun y : suffixFiber p x => δ y.val)
        (a x - c x - 2*(t*(historyMass P x * hsPair (B x) (g x)))) := by
      convert (hsA.sub hsB).sub ((hm.pair x (B x) t).mul_left 2) using 1
      funext y
      have hy : takeLabels p y.val = x := y.property
      dsimp only [δ,b,historySquare]
      rw [hy,matrixHSsq_difference]
      ring
    refine ⟨hd.summable,hd.tsum_eq.trans_le ?_⟩
    have hb := (neg_le_abs (hsPair (B x) (g x))).trans ((hsPair_abs_le (B x) (g x)).trans
      (mul_le_mul_of_nonneg_right (hD x) (matrixNuclear_nonneg _)))
    have ht' := mul_le_mul_of_nonneg_left hb
      (mul_nonneg ht (historyMass_positive P hn x).le)
    dsimp only [w]
    linarith only [ht']
  exact ⟨hu.1,hu.2.trans_eq hh.tsum_eq⟩

end NilpotentActions.RowObservation
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R X Z : Type*} [Fintype X] [Fintype Z] {n k h : ℕ}

def sandwichMap (A : Matrix Z X ℂ) (B : Matrix X Z ℂ) :
    Matrix X X ℂ →L[ℝ] Matrix Z Z ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => A * T * B
      map_add' := by intro U V; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intro a U; simp [Matrix.mul_smul,Matrix.smul_mul] }

def childEmbedMap (e : X ↪ Z) : Matrix X X ℂ →L[ℝ] Matrix Z Z ℂ :=
  sandwichMap (childInclusion e) (childInclusion e)ᴴ

omit [Fintype Z] in
theorem childEmbed_sub (e : X ↪ Z) (A B : Matrix X X ℂ) :
    childEmbed e (A-B) = childEmbed e A - childEmbed e B := by
  rw [childEmbed,Matrix.mul_sub,Matrix.sub_mul]
  rfl

namespace RowObservation

theorem historyMass_congr {P Q : ℕ → RowObservation R} (hc : ∀ i < n, P i = Q i)
    (x : Fin n → R) : historyMass P x = historyMass Q x := by
  apply tsum_congr
  intro r
  exact prod_congr rfl fun i _ => by rw [hc i i.isLt]

theorem conditionalGram_congr {P Q : ℕ → RowObservation R} (hc : ∀ i < n, P i = Q i)
    (x : Fin n → R) (v : R → Z → ℂ) : conditionalGram P x v = conditionalGram Q x v := by
  unfold conditionalGram
  apply tsum_congr
  intro r
  have he : historyWeight P n r x = historyWeight Q n r x :=
    prod_congr rfl fun i _ => by rw [hc i i.isLt]
  rw [posterior,posterior,he,historyMass_congr hc]

/-- The lagged child Gram averaged on a shorter prefix is the Gram with
that shorter posterior. -/
theorem isHistoryMean_lag (P : ℕ → RowObservation R) (hk : h ≤ k)
    (hn : 0 < n) (hl : n ≤ k-h+1)
    {v : R → Z → ℂ} (hv : Summable (fun r => rowGramEnergy (v r))) :
    IsHistoryMean P (show n ≤ k+1 by omega) (fun y => gramLag P y v h)
      (fun x => conditionalGram P x v) := by
  simp only [gramLag,ite_eq_left hk]
  exact (isHistoryMean_gram P hn hl hv).extend hn (show k-h+1 ≤ k+1 by omega)

theorem conditionalGram_embed {K J : Finset ℤ} (hK : K ⊆ J) {L : ℝ} (hL : 0 < L)
    (hcard : (J.card:ℝ) = L*K.card) {P Q : ℕ → RowObservation R}
    (hc : ∀ i < n+1, P i = Q i) (x : Fin (n+1) → R)
    {G : R × ℤ → ℂ} (hG : Summable (fun z => ‖G z‖^2)) :
    let e := columnInclusion hK
    let M := childMultiplier e L
    childEmbed e (conditionalGram P x (columnData G K)) =
      M * conditionalGram Q x (columnData G J) * M := by
  intro e M
  rw [conditionalGram_congr hc]
  change childEmbedMap e _ = sandwichMap M M _
  have hs := (conditionalGram_summable Q x (columnData_energy hG K)).of_norm
  have ht := (conditionalGram_summable Q x (columnData_energy hG J)).of_norm
  rw [conditionalGram,conditionalGram,(childEmbedMap e).map_tsum hs,(sandwichMap M M).map_tsum ht]
  apply tsum_congr
  intro r
  rw [map_smul,map_smul]
  exact congrArg (fun V => posterior Q x r • V) (childGramEmbed_column hK hL hcard G r)

end RowObservation

/-- On a child column `K` of `J` the current and preceding kernels are `F`
and `G`. Their observation laws are `P` and `Q`. -/
def compressedParent {K J : Finset ℤ} (hK : K ⊆ J) (L : ℝ)
    (Q : ℕ → RowObservation R) (G : R × ℤ → ℂ) (k h : ℕ) (y : Fin (k+1+1) → R) :
    Matrix J J ℂ :=
  let M := childMultiplier (columnInclusion hK) L
  M * gramLag Q (takeLabels (Nat.le_succ (k+1)) y) (columnData G J) h * M

def childDifference {K J : Finset ℤ} (hK : K ⊆ J) (L : ℝ)
    (P Q : ℕ → RowObservation R) (F G : R × ℤ → ℂ) (k h : ℕ) (y : Fin (k+1+1) → R) :
    Matrix J J ℂ :=
  childEmbed (columnInclusion hK) (gramLag P y (columnData F K) h) -
    compressedParent hK L Q G k h y

theorem compressedParent_eq {K J : Finset ℤ} (hK : K ⊆ J) {L : ℝ} (hL : 0 < L)
    (hcard : (J.card:ℝ) = L*K.card) {P Q : ℕ → RowObservation R}
    (hc : ∀ i < k+1, P i = Q i) {G : R × ℤ → ℂ} (hG : Summable (fun z => ‖G z‖^2))
    (hh : h ≤ k) (y : Fin (k+1+1) → R) :
    compressedParent hK L Q G k h y = childEmbed (columnInclusion hK)
      (conditionalGram P (takeLabels (show k-h+1 ≤ k+1+1 by omega) y) (columnData G K)) := by
  rw [compressedParent,gramLag,ite_eq_left hh]
  exact (conditionalGram_embed hK hL hcard (P := P) (Q := Q)
    (fun i hi => hc i (by omega)) (takeLabels (show k-h+1 ≤ k+1+1 by omega) y) hG).symm

/-- The conditional mean of the lagged change on the child is the
conditional mean of the full change of kernels with the child fixed. -/
theorem childMean_identity {K J : Finset ℤ} (hK : K ⊆ J) {L : ℝ} (hL : 0 < L)
    (hcard : (J.card:ℝ) = L*K.card) {P Q : ℕ → RowObservation R}
    (hc : ∀ i < k+1, P i = Q i) {F G : R × ℤ → ℂ} (hF : Summable (fun z => ‖F z‖^2))
    (hG : Summable (fun z => ‖G z‖^2)) (hh : h ≤ k) :
    let e := columnInclusion hK
    let p : k-h+1 ≤ k+1+1 := by omega
    let g := fun x : Fin (k-h+1) → R => childEmbed e (gramKernelChange P K F G x)
    IsHistoryMean P p (childDifference hK L P Q F G k h) g ∧
    IsHistoryMean P p (fun y => childEmbed e (gramKernelChange P K F G y)) g := by
  intro e p g
  have hn := Nat.succ_pos (k-h)
  have hcurrent := isHistoryMean_lag P (show h ≤ k+1 by omega) hn
    (by omega) (columnData_energy hF K)
  have hparent := isHistoryMean_prefix P hn p (fun x => conditionalGram P x (columnData G K))
  have hfull := (isHistoryMean_gram P hn p (columnData_energy hF K)).sub
    (isHistoryMean_gram P hn p (columnData_energy hG K))
  refine ⟨?_,hfull.map (childEmbedMap e)⟩
  have he : childDifference hK L P Q F G k h = fun y =>
      childEmbedMap e (gramLag P y (columnData F K) h - conditionalGram P (takeLabels p y)
        (columnData G K)) := by
    funext y
    rw [childDifference,compressedParent_eq hK hL hcard hc hG hh,map_sub]
    rfl
  rw [he]
  exact (hcurrent.sub hparent).map (childEmbedMap e)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]

theorem childMultiplier_diagonal (e : X ↪ Z) (L : ℝ) :
    childMultiplier e L =
      Matrix.diagonal (fun z => if z ∈ Set.range e then (Real.sqrt L:ℂ) else 0) := by
  apply Matrix.mulVec_injective
  funext f z
  rw [childMultiplier_apply,Matrix.mulVec_diagonal]
  split <;> simp [Complex.real_smul]

omit [Fintype Z] [DecidableEq Z] in
theorem childMultiplier_adjoint (e : X ↪ Z) (L : ℝ) :
    (childMultiplier e L)ᴴ = childMultiplier e L := by
  simp [childMultiplier]

theorem childMultiplier_norm (e : X ↪ Z) (L : ℝ) : ‖childMultiplier e L‖ ≤ Real.sqrt L := by
  rw [childMultiplier_diagonal,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro z
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [norm_zero]
    exact Real.sqrt_nonneg _

theorem compression_norm (e : X ↪ Z) {L : ℝ} (hL : 0 ≤ L) (D : Matrix Z Z ℂ) :
    ‖childMultiplier e L * D * childMultiplier e L‖ ≤ L * ‖D‖ := by
  let M := childMultiplier e L
  have h := childMultiplier_norm e L
  refine (Matrix.l2_opNorm_mul (M*D) M).trans ?_
  refine (mul_le_mul (Matrix.l2_opNorm_mul M D) h (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_right_comm,Real.mul_self_sqrt hL]

theorem compression_HSsq_le (e : X ↪ Z) {L : ℝ} (hL : 0 ≤ L) (D : Matrix Z Z ℂ) :
    matrixHSsq (childMultiplier e L * D * childMultiplier e L) ≤ L^2 * matrixHSsq D := by
  rw [childMultiplier_diagonal,matrixHSsq,matrixHSsq,Finset.mul_sum]
  apply sum_le_sum
  intro z _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro w _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hz : z ∈ Set.range e
  · by_cases hw : w ∈ Set.range e
    · rw [ite_eq_left hz,ite_eq_left hw,norm_mul,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,mul_pow,Real.sq_sqrt hL]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hw,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · rw [ite_eq_right hz,zero_mul,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

variable {I : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]

/-- The images of the child embeddings partition the parent. -/
theorem childMultiplier_square_sum (e : ∀ i, Y i ↪ Z)
    (he : ∀ z, ∃! i, z ∈ Set.range (e i)) :
    (∑ i, (childMultiplier (e i) (Fintype.card I))^2) =
      (Fintype.card I:ℝ) • (1 : Matrix Z Z ℂ) := by
  ext z w
  rw [Matrix.sum_apply,Matrix.smul_apply]
  simp_rw [pow_two,childMultiplier_diagonal,Matrix.diagonal_mul_diagonal]
  by_cases h : z = w
  · subst w
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Complex.real_smul,mul_one]
    obtain ⟨i,hi,hu⟩ := he z
    rw [sum_eq_single i]
    · rw [ite_eq_left hi,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    · intro j _ hji
      rw [ite_eq_right (fun h => hji (hu j h)),zero_mul]
    · exact fun h => (h (mem_univ i)).elim
  · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R : Type*} {k h : ℕ} {U J : Finset ℤ}

def compressedPrefix (hU : U ⊆ J) (L : ℝ) (Q : ℕ → RowObservation R)
    (G : R × ℤ → ℂ) (x : Fin (k-h+1) → R) :=
  let M := childMultiplier (columnInclusion hU) L
  M * conditionalGram Q x (columnData G J) * M

theorem compressedParent_prefix (hU : U ⊆ J) (L : ℝ) (Q : ℕ → RowObservation R)
    (G : R × ℤ → ℂ) (hh : h ≤ k) (y : Fin (k+1+1) → R) :
    compressedParent hU L Q G k h y =
      compressedPrefix (k := k) (h := h) hU L Q G
        (takeLabels (show k-h+1 ≤ k+1+1 by omega) y) := by
  rw [compressedParent,gramLag,ite_eq_left hh]
  rfl

theorem compressedPrefix_norm (hU : U ⊆ J) {L : ℝ} (hL : 0 ≤ L)
    (Q : ℕ → RowObservation R) (G : R × ℤ → ℂ) (hh : h ≤ k) {D : ℝ}
    (hD : ∀ m : Fin (k+1) → R, ‖gramLag Q m (columnData G J) h‖ ≤ D)
    (x : Fin (k-h+1) → R) :
    ‖compressedPrefix (k := k) (h := h) hU L Q G x‖ ≤ L * D := by
  let y : Fin (k+1) → R := fun j => if hj : j.val < k-h+1 then x ⟨j.val,hj⟩ else x 0
  have hy : (fun i : Fin (k-h+1) => y (Fin.castLE (by omega) i)) = x := by
    funext i
    simp only [y,Fin.val_castLE,dite_eq_left i.isLt]
  have hu := hD y
  rw [gramLag,ite_eq_left hh,hy] at hu
  exact (compression_norm (columnInclusion hU) hL _).trans (mul_le_mul_of_nonneg_left hu hL)

theorem childSquare_column (hU : U ⊆ J) {L D t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (hcard : (J.card:ℝ) = L*U.card) {P Q : ℕ → RowObservation R}
    (hc : ∀ i < k+1, P i = Q i) {F G : R × ℤ → ℂ} (hF : Summable (fun z => ‖F z‖^2))
    (hG : Summable (fun z => ‖G z‖^2)) (hh : h ≤ k)
    (hD : ∀ m : Fin (k+1) → R, ‖gramLag Q m (columnData G J) h‖ ≤ D)
    (hA : Summable (historySquare P t (fun y : Fin (k+1+1) → R =>
      gramLag P y (columnData F U) h)))
    (hB : Summable (historySquare P t (compressedParent hU L Q G k h)))
    (hg : Summable (fun x : Fin (k-h+1) → R =>
      t * (historyMass P x * matrixNuclear (gramKernelChange P U F G x)))) :
    let δ := historySquare P t (childDifference hU L P Q F G k h)
    Summable δ ∧ (∑' y, δ y) ≤
      (∑' y : Fin (k+1+1) → R, t * (historyMass P y * matrixHSsq (gramLag P y (columnData F U) h))) -
      (∑' y, historySquare P t (compressedParent hU L Q G k h) y) +
        2*(L*D) * ∑' x : Fin (k-h+1) → R, t * (historyMass P x *
          matrixNuclear (gramKernelChange P U F G x)) := by
  let p : k-h+1 ≤ k+1+1 := by omega
  let e := columnInclusion hU
  let A := fun y : Fin (k+1+1) → R => childEmbed e (gramLag P y (columnData F U) h)
  let B := compressedPrefix (k := k) (h := h) hU L Q G
  let g := fun x : Fin (k-h+1) → R => childEmbed e (gramKernelChange P U F G x)
  have hB' : compressedParent hU L Q G k h = fun y => B (takeLabels p y) :=
    funext (compressedParent_prefix hU L Q G hh)
  have hδ : childDifference hU L P Q F G k h = fun y => A y - B (takeLabels p y) := by
    unfold childDifference
    rw [hB']
  have hm : IsHistoryMean P p (childDifference hU L P Q F G k h) g :=
    (childMean_identity hU hL hcard hc hF hG hh).1
  rw [hδ] at hm
  rw [hB'] at hB
  have hsA : historySquare P t A = historySquare P t
      (fun y : Fin (k+1+1) → R => gramLag P y (columnData F U) h) := by
    funext y
    rw [historySquare,historySquare]
    dsimp only [A]
    rw [childEmbed_HSsq]
  have hs := historySquare_change P (Nat.succ_pos _) p A B g hm ht
    (compressedPrefix_norm hU hL.le Q G hh hD) (hsA.symm ▸ hA) hB (by
      simpa only [g,childEmbed_nuclear] using hg)
  rw [hsA] at hs
  simp only [g,childEmbed_nuclear] at hs
  dsimp only
  rw [hδ,hB']
  exact hs

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {L K k h : ℕ}

abbrev ChildOffset (L : ℕ) := Set.Ico (0:ℤ) (L:ℤ)

theorem childOffset_card (L : ℕ) : Fintype.card (ChildOffset L) = L := by
  simp [ChildOffset,Int.card_Ico]

def childColumnIndex (j : ℤ) (i : ChildOffset L) : ℤ := j*L + i.val

def childColumnEquiv (hL : 2 ≤ L) : ℤ × ChildOffset L ≃ ℤ :=
  (gridAddress 0 L (by positivity)).symm

theorem childColumnEquiv_apply (hL : 2 ≤ L) (u : ℤ × ChildOffset L) :
    childColumnEquiv hL u = childColumnIndex u.1 u.2 := by
  change 0 + u.1 * L + u.2.val = _
  rw [zero_add]
  rfl

abbrev parentColumn (L K k : ℕ) (j : ℤ) := tileInterval (scale L K k) j
abbrev childColumn (K k : ℕ) (j : ℤ) (i : ChildOffset L) :=
  tileInterval (scale L K (k+1)) (childColumnIndex j i)

theorem parentColumn_iff (hL : 2 ≤ L) (hk : k < K) (j z : ℤ) :
    z ∈ parentColumn L K k j ↔ ∃ i : ChildOffset L, z ∈ childColumn K k j i := by
  have hs : 0 < (scale L K (k+1) : ℤ) := by exact_mod_cast truncationScale_pos hL K _
  have he := mem_coarse_iff_child (m := (L:ℤ)) 0 hs j z
  simpa only [parentColumn,childColumn,childColumnIndex,tileInterval,scale_succ_mul (L := L) hk,
    Nat.cast_mul,mem_Ico,Set.mem_Ico,zero_add,Subtype.exists,exists_prop] using he

theorem childColumn_subset (hL : 2 ≤ L) (hk : k < K) (j : ℤ) (i : ChildOffset L) :
    childColumn K k j i ⊆ parentColumn L K k j :=
  fun z hz => (parentColumn_iff hL hk j z).mpr ⟨i,hz⟩

theorem childColumn_card (hk : k < K) (j : ℤ) (i : ChildOffset L) :
    ((parentColumn L K k j).card:ℝ) = L * ((childColumn K k j i).card:ℝ) := by
  rw [parentColumn,childColumn,tileInterval_card,tileInterval_card,scale_succ_mul hk,Nat.cast_mul]

theorem observationColumn_of_mem (hL : 2 ≤ L) {z j : ℤ} (hz : z ∈ parentColumn L K k j)
    (l : ℕ) (hl : l ≤ k) :
    observationColumn L K z l = observationColumn L K (j * scale L K k) l := by
  let y := j * (scale L K k:ℤ)
  have hs := truncationScale_pos hL K k
  have hy : y ∈ parentColumn L K k j := tileInterval_left hs j
  have hu := productTileColumns_nested hl hz (observationColumn_mem hL K z l) hy
  have he := (mem_tileInterval_iff (truncationScale_pos hL K l) _ _).mp hu
  exact congrArg (fun i => i * (scale L K l:ℤ)) he.symm

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev childObservations (side : ProductTileSide) (hL : 2 ≤ L) (K k : ℕ)
    (j : ℤ) (i : ChildOffset L) :=
  M.gridObservations side hL K (k+1) (childColumnIndex j i)

theorem childObservations_agree (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (j : ℤ) (i : ChildOffset L) :
    ∀ l < k+1, M.childObservations side hL K k j i l = M.gridObservations side hL K k j l := by
  intro l hl
  have hz := childColumn_subset hL hk j i
    (tileInterval_left (truncationScale_pos hL K (k+1)) (childColumnIndex j i))
  dsimp only [childObservations,gridObservations,observationSequence]
  rw [observationColumn_of_mem hL hz l (Nat.le_of_lt_succ hl)]

def gridChildDifference (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (h : ℕ) (j : ℤ) (i : ChildOffset L) :=
  childDifference (childColumn_subset hL hk j i) L (M.childObservations side hL K k j i)
    (M.gridObservations side hL K k j) (F (k+1)) (F k) k h

def gridChildMean (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (h : ℕ) (j : ℤ) (i : ChildOffset L)
    (x : Fin (k-h+1) → M.IncidenceRow) :=
  childEmbed (columnInclusion (childColumn_subset hL hk j i))
    (gramKernelChange (M.childObservations side hL K k j i)
      (childColumn K k j i) (F (k+1)) (F k) x)

theorem gridChildMean_identity (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (hF : ∀ l ≤ K, Summable (fun z => ‖F l z‖^2))
    (hh : h ≤ k) (j : ℤ) (i : ChildOffset L) :
    let P := M.childObservations side hL K k j i
    let e := columnInclusion (childColumn_subset hL hk j i)
    let p : k-h+1 ≤ k+1+1 := by omega
    let g := M.gridChildMean side hL hk F h j i
    IsHistoryMean P p (M.gridChildDifference side hL hk F h j i) g ∧
      IsHistoryMean P p (fun y => childEmbed e
        (gramKernelChange P (childColumn K k j i) (F (k+1)) (F k) y)) g :=
  childMean_identity _ (by positivity) (childColumn_card hk j i)
    (M.childObservations_agree side hL hk j i) (hF _ hk) (hF _ hk.le) hh

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {Z R : Type*} [Fintype Z]

theorem matrixNuclear_smul {a : ℝ} (ha : 0 ≤ a) (A : Matrix Z Z ℂ) :
    matrixNuclear (a • A) = a * matrixNuclear A := by
  have he : a • A = (a:ℂ) • A := by
    ext
    simp [Complex.real_smul]
  have h (B : EuclideanSpace ℂ Z →ₗ[ℂ] EuclideanSpace ℂ Z) :
      ‖LinearMap.trace ℂ _ (B.adjoint ∘ₗ (a • A).toEuclideanLin)‖ =
      a * ‖LinearMap.trace ℂ _ (B.adjoint ∘ₗ A.toEuclideanLin)‖ := by
    rw [he,map_smul,LinearMap.comp_smul,map_smul,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ha]
  apply le_antisymm
  · obtain ⟨B,hB,hu⟩ := (trace_duality (a • A).toEuclideanLin).1
    rw [matrixNuclear,hu,h]
    exact mul_le_mul_of_nonneg_left ((trace_duality A.toEuclideanLin).2
      ⟨B,hB,rfl⟩) ha
  · obtain ⟨B,hB,hu⟩ := (trace_duality A.toEuclideanLin).1
    rw [matrixNuclear,hu,← h]
    exact (trace_duality (a • A).toEuclideanLin).2 ⟨B,hB,rfl⟩

namespace RowObservation
variable {n N : ℕ} {P : ℕ → RowObservation R} {h : n ≤ N}
  {f : (Fin N → R) → Matrix Z Z ℂ} {g : (Fin n → R) → Matrix Z Z ℂ}

/-- Jensen's inequality for the trace norm, integrated over all prefixes.
The unnormalized history mass can have infinite total mass. -/
theorem IsHistoryMean.nuclear (hm : IsHistoryMean P h f g) (hn : 0 < n)
    (hs : Summable (fun y => historyMass P y * matrixNuclear (f y))) :
    Summable (fun x => historyMass P x * matrixNuclear (g x)) ∧
    (∑' x, historyMass P x * matrixNuclear (g x)) ≤
      ∑' y, historyMass P y * matrixNuclear (f y) := by
  let w := fun x => ∑' y : suffixFiber h x, historyMass P y.val * matrixNuclear (f y.val)
  have hw : HasSum w (∑' y, historyMass P y * matrixNuclear (f y)) :=
    hs.hasSum.tsum_fiberwise (takeLabels h)
  have hu (x) : historyMass P x * matrixNuclear (g x) ≤ w x := by
    rw [← matrixNuclear_smul (historyMass_positive P hn _).le]
    exact matrixNuclear_hasSum (hm x) (hs.subtype (fun y => y ∈ suffixFiber h x))
      (fun y => (matrixNuclear_smul (historyMass_positive P (hn.trans_le h) y.val).le _).le)
  have ht := hw.summable.of_nonneg_of_le
    (fun x => mul_nonneg (historyMass_positive P hn x).le (matrixNuclear_nonneg _)) hu
  exact ⟨ht,(ht.tsum_le_tsum hu hw.summable).trans_eq hw.tsum_eq⟩

end RowObservation
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K k h : ℕ}

/-- Integrate a prefix function on the prefix marginal of the child.
The column weight is the child length. -/
def childMeanLayer (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ)
    (z : (ℤ × ChildOffset L) × (Fin (k-h+1) → M.IncidenceRow)) : ℝ :=
  (scale L K (k+1):ℝ) * M.gramColumnCost
    (M.childObservations side hL K k z.1.1 z.1.2) (childColumn K k z.1.1 z.1.2)
      (F (k+1)) (F k) z.2

theorem childMeanLayer_eq (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (h : ℕ) (j : ℤ) (i : ChildOffset L)
    (x : Fin (k-h+1) → M.IncidenceRow) :
    M.childMeanLayer side hL K F h k ((j,i),x) =
      (scale L K (k+1):ℝ) * (historyMass (M.childObservations side hL K k j i) x *
        matrixNuclear (M.gridChildMean side hL hk F h j i x)) := by
  rw [gridChildMean,childEmbed_nuclear]
  rfl

theorem childMeanCost_column (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (hF : ∀ l ≤ K, Summable (fun z => ‖F l z‖^2))
    (hh : h ≤ k) (j : ℤ) (i : ChildOffset L)
    (hs : Summable (fun y => M.gramChangeCost side hL K F k (childColumnIndex j i,y))) :
    Summable (fun x => M.childMeanLayer side hL K F h k ((j,i),x)) ∧
    (∑' x, M.childMeanLayer side hL K F h k ((j,i),x)) ≤
      ∑' y, M.gramChangeCost side hL K F k (childColumnIndex j i,y) := by
  let P := M.childObservations side hL K k j i
  let f := fun y : Fin (k+1+1) → M.IncidenceRow =>
    gramKernelChange P (childColumn K k j i) (F (k+1)) (F k) y
  let s := (scale L K (k+1):ℝ)
  have hs₀ : 0 < s := Nat.cast_pos.mpr (truncationScale_pos hL K _)
  change Summable (fun y => s * (historyMass P y * matrixNuclear (f y))) at hs
  have hs' : Summable (fun y => historyMass P y * matrixNuclear (f y)) := by
    simpa only [mul_div_cancel_left₀ _ hs₀.ne'] using hs.div_const s
  have hu := (M.gridChildMean_identity side hL hk F hF hh j i).2
  have hv := hu.nuclear (Nat.succ_pos _) (by
    simp only [childEmbed_nuclear]
    exact hs')
  simp only [childEmbed_nuclear] at hv
  simp_rw [M.childMeanLayer_eq side hL hk]
  refine ⟨hv.1.mul_left s,?_⟩
  change (∑' x, s * (historyMass P x * matrixNuclear (M.gridChildMean side hL hk F h j i x))) ≤
    ∑' y, s * (historyMass P y * matrixNuclear (f y))
  rw [tsum_mul_left,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv.2 hs₀.le

theorem childMeanCost_layer (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (hF : ∀ l ≤ K, Summable (fun z => ‖F l z‖^2))
    (hh : h ≤ k) (hs : Summable (M.gramChangeCost side hL K F k)) :
    Summable (M.childMeanLayer side hL K F h k) ∧
    (∑' x, M.childMeanLayer side hL K F h k x) ≤ ∑' y, M.gramChangeCost side hL K F k y := by
  have hpos : 0 ≤ M.childMeanLayer side hL K F h k :=
    fun _ => mul_nonneg (Nat.cast_nonneg _) (M.gramColumnCost_nonneg _ _ _ _ _)
  rw [hs.tsum_prod,← (childColumnEquiv hL).tsum_eq]
  refine sumCost_product hpos ((childColumnEquiv hL).summable_iff.mpr hs.prod) ?_
  rintro ⟨j,i⟩
  rw [childColumnEquiv_apply]
  exact M.childMeanCost_column side hL hk F hF hh j i (hs.prod_factor _)

/-- The integrated conditional mean costs at most the total trace budget of
the changes of kernel, with no loss depending on the lag. -/
theorem childMeanCost_le (side : ProductTileSide) (hL : 2 ≤ L) (F : ℕ → M.EntryKernel)
    (hF : ∀ l ≤ K, Summable (fun z => ‖F l z‖^2))
    (hs : ∀ k < K, Summable (M.gramChangeCost side hL K F k)) (h : ℕ) :
    (∀ k ∈ Ico h K, Summable (M.childMeanLayer side hL K F h k)) ∧
    (∑ k ∈ Ico h K, ∑' x, M.childMeanLayer side hL K F h k x) ≤
      ∑ k ∈ range K, ∑' y, M.gramChangeCost side hL K F k y := by
  have hu (k) (hk : k ∈ Ico h K) := M.childMeanCost_layer side hL (mem_Ico.mp hk).2 F hF
    (mem_Ico.mp hk).1 (hs k (mem_Ico.mp hk).2)
  refine ⟨fun k hk => (hu k hk).1,(sum_le_sum fun k hk => (hu k hk).2).trans ?_⟩
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) ?_
  exact fun _ _ _ => tsum_nonneg fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (M.gramColumnCost_nonneg _ _ _ _ _)

variable [M.AxisLaws] {I : Type*}

/-- At any fixed lag, the sum over the child columns and histories
of the nuclear norm of the conditional mean is bounded by `C*V`. -/
theorem childMeanCost {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (side : ProductTileSide) (K : ℕ) {σ : ℝ}, 0 < σ →
    ∀ (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel),
      M.GramGridFamily side L K A a σ U F →
      (∀ k < K, Summable (M.gramRankLayer L K U F k)) → ∀ {V : ℝ},
      (∑ k ∈ range K, ∑' z, M.gramRankLayer L K U F k z) ≤ V/σ^2 → ∀ h,
      (∀ k ∈ Ico h K, Summable (M.childMeanLayer side hL K F h k)) ∧
      (∑ k ∈ Ico h K, ∑' x, M.childMeanLayer side hL K F h k x) ≤ C*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.conditionalGramChange (I := I) hA ha
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,hC,hu⟩ := h hL hl
  refine ⟨C,hC,?_⟩
  intro side K σ hσ U F hF hs V hv lag
  obtain ⟨hs',hb⟩ := hu side K hσ U F hF hs hv
  obtain ⟨hsum,he⟩ := M.childMeanCost_le side hL F hF.energy hs' lag
  exact ⟨hsum,he.trans hb⟩

theorem truncateLevels_childMeanCost :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ h,
    let P := M.gramTileKernel side hL K F σ
    (∀ k ∈ Ico h K, Summable (M.childMeanLayer side hL K P h k)) ∧
    (∑ k ∈ Ico h K, ∑' x, M.childMeanLayer side hL K P h k x) ≤
      C * (M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension) := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramChange
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,hC,hu⟩ := h hL hl
  refine ⟨C,hC,?_⟩
  intro side D K hD F hF hmax σ hσ lag P
  obtain ⟨hs,hb⟩ := hu side hD F hF hmax hσ
  obtain ⟨hsum,he⟩ := M.childMeanCost_le side hL P
    (M.gramTileFamily side hL hD F hF hmax hσ).energy hs lag
  exact ⟨hsum,he.trans hb⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {L K k : ℕ}

def gridChildMask (hL : 2 ≤ L) (hk : k < K) (j : ℤ) (i : ChildOffset L) :
    Matrix (parentColumn L K k j) (parentColumn L K k j) ℂ :=
  childMultiplier (columnInclusion (childColumn_subset hL hk j i)) L

theorem columnInclusion_range {U J : Finset ℤ} (h : U ⊆ J) (z : J) :
    z ∈ Set.range (columnInclusion h) ↔ z.val ∈ U := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hz
    exact ⟨⟨z.val,hz⟩,rfl⟩

theorem gridChildMask_sum (hL : 2 ≤ L) (hk : k < K) (j : ℤ) :
    (∑ i, (gridChildMask hL hk j i)^2) =
      (L:ℝ) • (1 : Matrix (parentColumn L K k j) (parentColumn L K k j) ℂ) := by
  let e := fun i => columnInclusion (childColumn_subset hL hk j i)
  have he (z : parentColumn L K k j) : ∃! i, z ∈ Set.range (e i) := by
    obtain ⟨i,hi⟩ := (parentColumn_iff hL hk j z.val).mp z.property
    refine ⟨i,(columnInclusion_range _ z).mpr hi,?_⟩
    intro u hu
    have h₁ := (mem_tileInterval_iff (truncationScale_pos hL K (k+1)) _ _).mp hi
    have h₂ := (mem_tileInterval_iff (truncationScale_pos hL K (k+1)) _ _).mp
      ((columnInclusion_range _ z).mp hu)
    exact Subtype.ext (add_left_cancel (show j*L + u.val = j*L + i.val from h₂.symm.trans h₁))
  have h := childMultiplier_square_sum e he
  rw [childOffset_card] at h
  exact h

theorem gridCompressionEnergy (hL : 2 ≤ L) (hk : k < K) (j : ℤ)
    (D : Matrix (parentColumn L K k j) (parentColumn L K k j) ℂ) (hD : D.PosSemidef) :
    (L:ℝ) * matrixHSsq D ≤
      ∑ i, matrixHSsq (gridChildMask hL hk j i * D * gridChildMask hL hk j i) := by
  have he := compressionEnergy_sum D hD (gridChildMask hL hk j)
    (fun _ => childMultiplier_adjoint _ _) (by rw [childOffset_card]; exact gridChildMask_sum hL hk j)
  dsimp only at he
  rw [childOffset_card] at he
  rw [he]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => matrixHSsq_nonneg _)

theorem gridCompressionCost (hL : 2 ≤ L) (hk : k < K) (j : ℤ)
    (D : Matrix (parentColumn L K k j) (parentColumn L K k j) ℂ) (hD : D.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) :
    let T := (scale L K k:ℝ)
    let t := (scale L K (k+1):ℝ)
    let A := T * (p * matrixHSsq D)
    let B := fun i => t * (p * matrixHSsq (gridChildMask hL hk j i * D * gridChildMask hL hk j i))
    A ≤ ∑ i, B i ∧ ∀ i, B i ≤ (L:ℝ) * A := by
  intro T t A B
  have hT : T = (L:ℝ) * t := by
    dsimp only [T,t]
    exact_mod_cast (scale_succ_mul (L := L) hk)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  unfold A B
  rw [hT,← Finset.mul_sum,← Finset.mul_sum]
  constructor
  · have h := mul_le_mul_of_nonneg_left (gridCompressionEnergy hL hk j D hD)
      (mul_nonneg ht hp)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  · intro i
    have h := compression_HSsq_le (columnInclusion (childColumn_subset hL hk j i))
      (Nat.cast_nonneg L) D
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp) ht).trans_eq ?_
    ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

theorem historyCost_extend {I R : Type*} {n N : ℕ} (e : I ≃ ℤ)
    (P Q : I → ℕ → RowObservation R) (hc : ∀ i, ∀ l < n, P i l = Q i l)
    (hn : 0 < n) (h : n ≤ N) (f : I × (Fin n → R) → ℝ) (hf : 0 ≤ f) {B : ℝ}
    (hs : HasSum (fun z : I × (Fin n → R) => historyMass (Q z.1) z.2 * f z) B) :
    HasSum (fun z : I × (Fin N → R) => historyMass (P z.1) z.2 *
      f (z.1,takeLabels h z.2)) B := by
  let P' := fun j => P (e.symm j)
  let f' := fun z : ℤ × (Fin n → R) => f (e.symm z.1,z.2)
  have hs' : HasSum (fun z : ℤ × (Fin n → R) => historyMass (P' z.1) z.2 * f' z) B := by
    apply (e.prodCongr (Equiv.refl _)).hasSum_iff.mp
    convert hs using 1
    funext z
    change historyMass (P (e.symm (e z.1))) z.2 * f (e.symm (e z.1),z.2) = _
    rw [Equiv.symm_apply_apply,historyMass_congr (hc z.1)]
  have ht := historyCost_prefix P' hn h f' (fun _ => hf _) hs'
  convert (e.prodCongr (Equiv.refl _)).hasSum_iff.mpr ht using 1
  funext z
  change _ = historyMass (P (e.symm (e z.1))) z.2 * f (e.symm (e z.1),takeLabels h z.2)
  rw [Equiv.symm_apply_apply]

/-- Integrate a finite family of costs against the same infinite base
measure. A common majorant justifies regrouping the child labels. -/
theorem compressionCost_sum {X I Y : Type*} [Fintype I] (p : X × Y → ℝ)
    (f : (X × I) × Y → ℝ) (hp : Summable p) (hf : 0 ≤ f)
    {B : ℝ} (hu : ∀ x y i, f ((x,i),y) ≤ B * p (x,y))
    (hl : ∀ x y, p (x,y) ≤ ∑ i, f ((x,i),y)) :
    Summable f ∧ (∑' z, p z) ≤ ∑' z, f z := by
  let e : (X × Y) × I ≃ (X × I) × Y := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let g := f ∘ e
  have hg : 0 ≤ g := fun z => hf _
  have hs : Summable g := by
    refine (summable_prod_of_nonneg hg).mpr ⟨fun z => (hasSum_fintype _).summable,?_⟩
    refine ((hp.mul_left B).mul_left (Fintype.card I:ℝ)).of_nonneg_of_le
      (fun z => tsum_nonneg (fun i => hg (z,i))) ?_
    rintro ⟨x,y⟩
    rw [tsum_fintype]
    have hh := sum_le_sum (s := univ) (fun i _ => hu x y i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    exact hh
  refine ⟨e.summable_iff.mp hs,?_⟩
  rw [← e.tsum_eq]
  change _ ≤ ∑' z, g z
  rw [hs.tsum_prod]
  apply hp.tsum_le_tsum _ hs.prod
  rintro ⟨x,y⟩
  rw [tsum_fintype]
  exact hl x y

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K k : ℕ}

def gridCompressed (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (h : ℕ) (j : ℤ) (i : ChildOffset L)
    (x : Fin (k+1) → M.IncidenceRow) :=
  let D := gramLag (M.gridObservations side hL K k j) x
    (columnData (F k) (parentColumn L K k j)) h
  let A := gridChildMask hL hk j i
  A * D * A

def gridCompressedCost (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (h : ℕ)
    (z : (ℤ × ChildOffset L) × (Fin (k+1+1) → M.IncidenceRow)) : ℝ :=
  let j := z.1.1
  let i := z.1.2
  let P := M.childObservations side hL K k j i
  let Q := M.gridObservations side hL K k j
  (scale L K (k+1):ℝ) * (historyMass P z.2 *
    matrixHSsq (compressedParent (childColumn_subset hL hk j i) L Q (F k) k h z.2))

/-- The common marginal passes the sum over the child labels to the parent.
The compression inequality on each parent pays the parent energy. -/
theorem compressionEnergy_integral (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (h : ℕ)
    (hs : Summable (gramLagSquare (M.gridObservations side hL K k) k h (F k) (scale L K k))) :
    Summable (M.gridCompressedCost side hL hk F h) ∧
    (∑' z, gramLagSquare (M.gridObservations side hL K k) k h (F k) (scale L K k) z) ≤
      ∑' z, M.gridCompressedCost side hL hk F h z := by
  let P := fun u : ℤ × ChildOffset L => M.childObservations side hL K k u.1 u.2
  let Q := fun u : ℤ × ChildOffset L => M.gridObservations side hL K k u.1
  let t := (scale L K (k+1):ℝ)
  let f := fun z : (ℤ × ChildOffset L) × (Fin (k+1) → M.IncidenceRow) =>
    t * matrixHSsq (M.gridCompressed side hL hk F h z.1.1 z.1.2 z.2)
  let g := fun z : (ℤ × ChildOffset L) × (Fin (k+1) → M.IncidenceRow) =>
    historyMass (Q z.1) z.2 * f z
  have hf : 0 ≤ f := fun _ => mul_nonneg (Nat.cast_nonneg _) (matrixHSsq_nonneg _)
  have hg : 0 ≤ g := fun z => mul_nonneg (historyMass_pos _ _).le (hf z)
  have he (j : ℤ) (x : Fin (k+1) → M.IncidenceRow) := gridCompressionCost hL hk j
    (gramLag (M.gridObservations side hL K k j) x (columnData (F k) (parentColumn L K k j)) h)
    (gramLag_pos _ _ _ _) (historyMass_pos (M.gridObservations side hL K k j) x).le
  obtain ⟨hs',hu⟩ := compressionCost_sum _ g hs hg (B := L) (by
    intro j x i
    dsimp only [g,f]
    rw [mul_left_comm _ t]
    exact (he j x).2 i) (by
    intro j x
    dsimp only [g,f]
    simp_rw [mul_left_comm _ t]
    exact (he j x).1)
  have hl := historyCost_extend (childColumnEquiv hL) P Q
    (fun u => M.childObservations_agree side hL hk u.1 u.2)
    (Nat.succ_pos k) (Nat.le_succ (k+1)) f hf hs'.hasSum
  have hcost : HasSum (M.gridCompressedCost side hL hk F h) (∑' z, g z) := by
    convert hl using 1
    funext z
    dsimp only [gridCompressedCost,f,t,P]
    rw [mul_left_comm (scale L K (k+1):ℝ)]
    rfl
  exact ⟨hcost.summable,hu.trans_eq hcost.tsum_eq.symm⟩

variable [M.AxisLaws] {I : Type*}

theorem gramGrid_compressionEnergy {A a : ℝ} (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ (side : ProductTileSide) {L K : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∀ {σ : ℝ},
    ∀ (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel),
    M.GramGridFamily side L K A a σ U F → ∀ k (hk : k < K) h,
    Summable (M.gridCompressedCost side hL hk F h) ∧
    (∑' z, gramLagSquare (M.gridObservations side hL K k) k h (F k) (scale L K k) z) ≤
      ∑' z, M.gridCompressedCost side hL hk F h z := by
  obtain ⟨L₀,C,hL₀,_,hu⟩ := M.gramGridSquare (I := I) (A := A) ha
  refine ⟨L₀,hL₀,?_⟩
  intro side L K hL hl σ U F hF k hk h
  exact M.compressionEnergy_integral side hL hk F h (hu side hL hl U F hF k hk.le h).2.1

theorem truncateLevels_compressionEnergy :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
    ∀ (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L), L₀ ≤ L → scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ k (hk : k < K) h,
    let P := M.gramTileKernel side hL K F σ
    Summable (M.gridCompressedCost side hL hk P h) ∧
    (∑' z, gramLagSquare (M.gridObservations side hL K k) k h (P k) (scale L K k) z) ≤
      ∑' z, M.gridCompressedCost side hL hk P h z := by
  obtain ⟨L₀,hL₀,hu⟩ := M.gramGrid_compressionEnergy (I := M.GramTileLabel)
    (A := M.productTileDiameter) zero_lt_one
  refine ⟨L₀,hL₀,?_⟩
  intro side D L K hL hl hD F hF hmax σ hσ k hk h P
  exact hu side hL hl _ P (M.gramTileFamily side hL hD F hF hmax hσ) k hk h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

theorem sumCost_difference {I X Y : Type*} {δ a b : I × Y → ℝ} {g : I × X → ℝ}
    (hδ : 0 ≤ δ) (ha : Summable a) (hb : Summable b) (hg : Summable g) (D : ℝ)
    (h : ∀ i, Summable (fun y => δ (i,y)) ∧
      (∑' y, δ (i,y)) ≤ (∑' y, a (i,y)) - (∑' y, b (i,y)) + D * ∑' x, g (i,x)) :
    Summable δ ∧ (∑' z, δ z) ≤ (∑' z, a z) - (∑' z, b z) + D * ∑' z, g z := by
  have hs := (ha.prod.hasSum.sub hb.prod.hasSum).add (hg.prod.hasSum.mul_left D)
  obtain ⟨hu,he⟩ := sumCost_product hδ hs.summable h
  rw [ha.tsum_prod,hb.tsum_prod,hg.tsum_prod]
  exact ⟨hu,he.trans_eq hs.tsum_eq⟩

def childHistoryEquiv {L : ℕ} (hL : 2 ≤ L) (Y : Type*) :
    ((ℤ × ChildOffset L) × Y) ≃ (ℤ × Y) :=
  (childColumnEquiv hL).prodCongr (Equiv.refl _)

theorem childHistoryEquiv_apply {L : ℕ} {Y : Type*} (hL : 2 ≤ L) (u : ℤ × ChildOffset L)
    (y : Y) : childHistoryEquiv hL Y (u,y) = (childColumnIndex u.1 u.2,y) := by
  change (childColumnEquiv hL u,y) = _
  rw [childColumnEquiv_apply]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K k h : ℕ}

abbrev gridLagCost (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ) :=
  gramLagSquare (M.gridObservations side hL K k) k h (F k) (scale L K k)

def childSquareLayer (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ)
    (z : (ℤ × ChildOffset L) × (Fin (k+1+1) → M.IncidenceRow)) : ℝ :=
  if hk : k < K then historySquare (M.childObservations side hL K k z.1.1 z.1.2)
    (scale L K (k+1)) (M.gridChildDifference side hL hk F h z.1.1 z.1.2) z.2
  else 0

theorem childSquareLayer_nonneg (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ) : 0 ≤ M.childSquareLayer side hL K F h k := by
  intro z
  unfold childSquareLayer
  split
  · exact historySquare_nonneg (Nat.succ_pos _) (Nat.cast_nonneg _) _
  · exact le_rfl

theorem childSquare_layer (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (hF : ∀ l ≤ K, Summable (fun z => ‖F l z‖^2))
    (hh : h ≤ k) {D : ℝ}
    (hD : ∀ j (x : Fin (k+1) → M.IncidenceRow),
      ‖gramLag (M.gridObservations side hL K k j) x (columnData (F k) (parentColumn L K k j)) h‖ ≤ D)
    (hparent : Summable (M.gridLagCost side hL K F h k))
    (hchild : Summable (M.gridLagCost side hL K F h (k+1)))
    (hmean : Summable (M.childMeanLayer side hL K F h k)) :
    Summable (M.childSquareLayer side hL K F h k) ∧
      (∑' z, M.childSquareLayer side hL K F h k z) ≤
        (∑' z, M.gridLagCost side hL K F h (k+1) z) - (∑' z, M.gridLagCost side hL K F h k z) +
          2*(L*D) * ∑' z, M.childMeanLayer side hL K F h k z := by
  obtain ⟨hb,hu⟩ := M.compressionEnergy_integral side hL hk F h hparent
  let e := childHistoryEquiv hL (Fin (k+1+1) → M.IncidenceRow)
  have ha := e.summable_iff.mpr hchild
  have hs := sumCost_difference (M.childSquareLayer_nonneg side hL K F h k)
    ha hb hmean (2*(L*D)) (by
      rintro ⟨j,i⟩
      have h₁ := hchild.prod_factor (childColumnIndex j i)
      have h₂ := hb.prod_factor (j,i)
      have h₃ := hmean.prod_factor (j,i)
      have he (y : Fin (k+1+1) → M.IncidenceRow) : e ((j,i),y) = (childColumnIndex j i,y) :=
        childHistoryEquiv_apply hL (j,i) y
      simp only [childSquareLayer,dite_eq_left hk,Function.comp_apply,he]
      exact childSquare_column (childColumn_subset hL hk j i) (by positivity)
        (Nat.cast_nonneg (scale L K (k+1))) (childColumn_card hk j i)
        (M.childObservations_agree side hL hk j i) (hF _ hk) (hF _ hk.le) hh (hD j) h₁ h₂ h₃)
  refine ⟨hs.1,hs.2.trans (add_le_add (sub_le_sub ?_ hu) le_rfl)⟩
  exact (e.tsum_eq _).le

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- The estimates at a single lag needed for telescoping. The constants
`C` and `E` do not depend on the lag, grid length or kernel. -/
structure GramGridEstimates (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (σ V C E : ℝ) : Prop where
  positive : 0 ≤ V
  Cpos : 0 < C
  Epos : 0 < E
  energy : ∀ k ≤ K, Summable (fun x => ‖F k x‖^2)
  norm : ∀ k ≤ K, ∀ h j (x : Fin (k+1) → M.IncidenceRow),
    ‖gramLag (M.gridObservations side hL K k j) x
      (columnData (F k) (parentColumn L K k j)) h‖ ≤ C*σ^2
  lag : ∀ k ≤ K, ∀ h, Summable (M.gridLagCost side hL K F h k) ∧
    (∑' z, M.gridLagCost side hL K F h k z) ≤ C*σ^2*V
  mean : ∀ h, (∀ k ∈ Ico h K, Summable (M.childMeanLayer side hL K F h k)) ∧
    (∑ k ∈ Ico h K, ∑' x, M.childMeanLayer side hL K F h k x) ≤ E*V

variable [M.AxisLaws] {I : Type*}

theorem gramGridEstimates {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (side : ProductTileSide) (K : ℕ) {σ : ℝ}, 0 < σ →
    ∀ (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel),
      M.GramGridFamily side L K A a σ U F →
      (∀ k < K, Summable (M.gramRankLayer L K U F k)) → ∀ {V : ℝ},
      (∀ k ≤ K, (∑' x, ‖F k x‖^2) ≤ V) →
      (∑ k ∈ range K, ∑' z, M.gramRankLayer L K U F k z) ≤ V/σ^2 →
      M.GramGridEstimates side hL K F σ V C E := by
  obtain ⟨L₁,C,hL₁,hC,hs⟩ := M.gramGridSquare (I := I) (A := A) ha
  obtain ⟨L₂,_,hm⟩ := M.childMeanCost (I := I) hA ha
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨E,hE,hu⟩ := hm hL (max_le_iff.mp hl).2
  refine ⟨C,E,hC,hE,?_⟩
  intro side K σ hσ U F hF hr V hv hb
  have hp : 0 ≤ V := (tsum_nonneg (fun x => sq_nonneg ‖F K x‖)).trans (hv K le_rfl)
  have hs' := hs side hL (max_le_iff.mp hl).1 U F hF
  refine ⟨hp,hC,hE,hF.energy,fun k hk h => (hs' k hk h).1,?_,hu side K hσ U F hF hr hb⟩
  intro k hk h
  obtain ⟨ht,he⟩ := (hs' k hk h).2
  exact ⟨ht,he.trans (mul_le_mul_of_nonneg_left (hv k hk) (by positivity))⟩

theorem truncateLevels_gramEstimates :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ →
    M.GramGridEstimates side hL K (M.gramTileKernel side hL K F σ) σ
      (M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension) C E := by
  obtain ⟨L₀,hL₀,h⟩ := M.gramGridEstimates (I := M.GramTileLabel)
    M.productTileDiameter_nonneg zero_lt_one
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hbound⟩ := h hL hl
  refine ⟨C,E,hC,hE,?_⟩
  intro side D K hD F hF hmax σ hσ
  obtain ⟨_,_,ht⟩ := M.truncate_levels
  have hb := (ht side hL hD F hF hmax hσ).1
  have hr (k) (hk : k < K) := M.gramTileRank_sum side hL F σ k (hb (k+1) (by omega)).1
  refine hbound side K hσ _ _ (M.gramTileFamily side hL hD F hF hmax hσ)
    (fun k hk => (hr k hk).summable) ?_ ?_
  · intro k hk
    exact (M.truncateLevels_gramEnergy side hL hD F hF hmax hσ (k+1) (Nat.succ_le_succ hk)).2
  · refine le_trans (le_of_eq (sum_congr rfl (fun k hk => (hr k (mem_range.mp hk)).tsum_eq))) ?_
    have hu := (hb (K+1) le_rfl).2.2
    rw [sum_range_succ'] at hu
    exact (le_add_of_nonneg_right (M.layerRankCost_nonneg _ _ _ _ _)).trans hu

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

/-- The differences from adjacent levels telescope on the half-open interval
of scales. For a lag beyond the last level the sum is empty. -/
theorem squareCost_telescope {h K : ℕ} (A δ B : ℕ → ℝ) (D : ℝ)
    (hA : 0 ≤ A) (hδ : ∀ k ∈ Ico h K, δ k ≤ A (k+1) - A k + D*B k) :
    (∑ k ∈ Ico h K, δ k) ≤ A K + D * ∑ k ∈ Ico h K, B k := by
  by_cases hh : h ≤ K
  · refine (sum_le_sum hδ).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_Ico_eq_sub _ hh,sum_range_sub,sum_range_sub,
      sub_sub_sub_cancel_right]
    exact add_le_add (sub_le_self _ (hA h)) le_rfl
  · rw [Ico_eq_empty_of_le (by omega : K ≤ h),sum_empty,sum_empty,mul_zero,add_zero]
    exact hA K

namespace GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {side : ProductTileSide} {L K : ℕ} {hL : 2 ≤ L} {F : ℕ → M.EntryKernel} {σ V C E : ℝ}

theorem gridLagCost_nonneg (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ) : 0 ≤ M.gridLagCost side hL K F h k :=
  fun _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (historyMass_pos _ _).le (matrixHSsq_nonneg _))

/-- Sum the child differences at a fixed lag. Each term uses the child
column length and the mass of the complete child history. -/
theorem childSquareSum (hb : M.GramGridEstimates side hL K F σ V C E) (h : ℕ) :
    (∀ k ∈ Ico h K, Summable (M.childSquareLayer side hL K F h k)) ∧
    (∑ k ∈ Ico h K, ∑' z, M.childSquareLayer side hL K F h k z) ≤
      (C + 2*L*C*E) * σ^2 * V := by
  let A := fun k => ∑' z, M.gridLagCost side hL K F h k z
  let δ := fun k => ∑' z, M.childSquareLayer side hL K F h k z
  let B := fun k => ∑' z, M.childMeanLayer side hL K F h k z
  obtain ⟨hm,hu⟩ := hb.mean h
  have he (k : ℕ) (hk : k ∈ Ico h K) := M.childSquare_layer side hL (mem_Ico.mp hk).2 F hb.energy
    (mem_Ico.mp hk).1 (hb.norm k (mem_Ico.mp hk).2.le h)
    (hb.lag k (mem_Ico.mp hk).2.le h).1 (hb.lag (k+1) (mem_Ico.mp hk).2 h).1 (hm k hk)
  have hpos : 0 ≤ A := fun k => tsum_nonneg (M.gridLagCost_nonneg side hL K F h k)
  have hC := hb.Cpos
  have hd : 0 ≤ 2*(L*(C*σ^2)) := by positivity
  refine ⟨fun k hk => (he k hk).1,?_⟩
  refine (squareCost_telescope A δ B _ hpos (fun k hk => (he k hk).2)).trans ?_
  refine (add_le_add (hb.lag K le_rfl h).2 (mul_le_mul_of_nonneg_left hu hd)).trans_eq ?_
  ring

variable [M.AxisLaws]

theorem truncateLevels_childSquareSum :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ B : ℝ, 0 < B ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ h,
    let P := M.gramTileKernel side hL K F σ
    (∀ k ∈ Ico h K, Summable (M.childSquareLayer side hL K P h k)) ∧
    (∑ k ∈ Ico h K, ∑' z, M.childSquareLayer side hL K P h k z) ≤
      B * σ^2 * (M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension) := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramEstimates
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h hL hl
  refine ⟨C + 2*L*C*E,by positivity,?_⟩
  intro side D K hD F hF hmax σ hσ lag
  exact M.childSquareSum (hu side hD F hF hmax hσ) lag

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.RowObservation

variable {n N : ℕ} {R Z : Type*} [Fintype Z] {P : ℕ → RowObservation R} {p : n ≤ N}
  {A : (Fin N → R) → Matrix Z Z ℂ} {g : (Fin n → R) → Matrix Z Z ℂ}

/-- On each prefix fiber, the residual at the conditional mean has
zero pairing with any prefix-measurable matrix. -/
theorem IsHistoryMean.best (hm : IsHistoryMean P p A g) (hn : 0 < n)
    (B : (Fin n → R) → Matrix Z Z ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable (historySquare P t (fun y => A y - B (takeLabels p y)))) :
    let f := historySquare P t (fun y => A y - g (takeLabels p y))
    Summable f ∧ (∑' y, f y) ≤
      ∑' y, historySquare P t (fun z => A z - B (takeLabels p z)) y := by
  intro f
  let d := historySquare P t (fun y => A y - B (takeLabels p y))
  let b := fun x => ∑' y : suffixFiber p x, d y.val
  have hb : HasSum b (∑' y, d y) := hs.hasSum.tsum_fiberwise (takeLabels p)
  rw [← show (∑' x, b x) = ∑' y, historySquare P t
    (fun z => A z - B (takeLabels p z)) y from hb.tsum_eq]
  refine sumCost_fiber (takeLabels p) (historySquare_nonneg (hn.trans_le p) ht) hb.summable ?_
  intro x
  let D := g x - B x
  have hp := (hm.sub (isHistoryMean_prefix P hn p g)).pair x D t
  simp only [sub_self,map_zero,mul_zero] at hp
  have hw := (historyMass_fiber P hn p x).mul_right (t * matrixHSsq D)
  have hd : HasSum (fun y : suffixFiber p x => d y.val) (b x) :=
    (hs.subtype (fun y => y ∈ suffixFiber p x)).hasSum
  have hu : HasSum (fun y : suffixFiber p x => f y.val)
      (b x - historyMass P x * (t * matrixHSsq D)) := by
    have he := (hd.sub hw).sub (hp.mul_left 2)
    rw [mul_zero,sub_zero] at he
    convert he using 1
    funext y
    have hy : takeLabels p y.val = x := y.property
    have hid : A y.val - B x - D = A y.val - g x := by unfold D; abel
    have hsq := matrixHSsq_difference (A y.val - B x) D
    rw [hid] at hsq
    dsimp only [f,d,historySquare]
    rw [hy,hsq]
    ring
  exact ⟨hu.summable,hu.tsum_eq.trans_le (sub_le_self _ (mul_nonneg
    (historyMass_positive P hn x).le (mul_nonneg ht (matrixHSsq_nonneg D))))⟩

end NilpotentActions.RowObservation
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R : Type*} {k h : ℕ} {U J : Finset ℤ}

private theorem prefixGram_eq {n l N : ℕ} (hn : n ≤ N) (hl : l ≤ N) (he : n = l)
    (P : ℕ → RowObservation R) (y : Fin N → R) (v : R → U → ℂ) :
    conditionalGram P (takeLabels hn y) v = conditionalGram P (takeLabels hl y) v := by
  subst l
  rfl

def lagDifference (P : ℕ → RowObservation R) (U : Finset ℤ) (F : R × ℤ → ℂ)
    (k h : ℕ) (y : Fin (k+1) → R) :=
  gramLag P y (columnData F U) h - gramLag P y (columnData F U) (h+1)

/-- The shorter posterior of the frozen kernel cancels the compressed parent
on every child history. The remaining difference changes the lag by one. -/
theorem lagDifference_eq {L : ℝ} (hU : U ⊆ J) (hL : 0 < L)
    (hcard : (J.card:ℝ) = L*U.card) {P Q : ℕ → RowObservation R}
    (hc : ∀ i < k+1, P i = Q i) (F : R × ℤ → ℂ) {G : R × ℤ → ℂ}
    (hG : Summable (fun z => ‖G z‖^2)) (hh : h ≤ k) (y : Fin (k+1+1) → R) :
    let x := takeLabels (show k-h+1 ≤ k+1+1 by omega) y
    let e := columnInclusion hU
    childDifference hU L P Q F G k h y - childEmbed e (gramKernelChange P U F G x) =
      childEmbed e (lagDifference P U F (k+1) h y) := by
  intro x e
  have he : gramLag P y (columnData F U) (h+1) = conditionalGram P x (columnData F U) := by
    rw [gramLag,ite_eq_left (Nat.succ_le_succ hh)]
    exact prefixGram_eq (show k+1-(h+1)+1 ≤ k+1+1 by omega)
      (show k-h+1 ≤ k+1+1 by omega) (by omega) P y (columnData F U)
  rw [childDifference,compressedParent_eq hU hL hcard hc hG hh,gramKernelChange,
    childEmbed_sub,lagDifference,he,childEmbed_sub]
  exact sub_sub_sub_cancel_right _ _ _

theorem lagSquare_column {L t : ℝ} (hU : U ⊆ J) (hL : 0 < L) (ht : 0 ≤ t)
    (hcard : (J.card:ℝ) = L*U.card) {P Q : ℕ → RowObservation R}
    (hc : ∀ i < k+1, P i = Q i) {F G : R × ℤ → ℂ} (hF : Summable (fun z => ‖F z‖^2))
    (hG : Summable (fun z => ‖G z‖^2)) (hh : h ≤ k)
    (hs : Summable (historySquare P t (childDifference hU L P Q F G k h))) :
    let f := historySquare P t (lagDifference P U F (k+1) h)
    Summable f ∧ (∑' y, f y) ≤ ∑' y, historySquare P t (childDifference hU L P Q F G k h) y := by
  have hm := (childMean_identity hU hL hcard hc hF hG hh).1
  have hu := hm.best (Nat.succ_pos _) (fun _ => 0) ht (by simpa only [sub_zero] using hs)
  have he := lagDifference_eq hU hL hcard hc F hG hh
  dsimp only at he
  simp only [sub_zero] at hu
  let p : k-h+1 ≤ k+1+1 := by omega
  let e := columnInclusion hU
  have hsq : historySquare P t (fun y => childDifference hU L P Q F G k h y -
      childEmbed e (gramKernelChange P U F G (takeLabels p y))) =
      historySquare P t (lagDifference P U F (k+1) h) := by
    funext y
    dsimp only [historySquare,e,p]
    rw [he,childEmbed_HSsq]
  rw [hsq] at hu
  exact hu

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {L K : ℕ}

def lagSquareLayer (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ)
    (z : ℤ × (Fin (k+1) → M.IncidenceRow)) : ℝ :=
  let P := M.gridObservations side hL K k z.1
  historySquare P (scale L K k) (lagDifference P (parentColumn L K k z.1) (F k) k h) z.2

theorem lagSquareLayer_nonneg (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h k : ℕ) : 0 ≤ M.lagSquareLayer side hL K F h k :=
  fun _ => historySquare_nonneg (Nat.succ_pos _) (Nat.cast_nonneg _) _

theorem lagSquareLayer_base (side : ProductTileSide) (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (h : ℕ) :
    M.lagSquareLayer side hL K F h h = M.gridLagCost side hL K F h h := by
  funext z
  simp only [lagSquareLayer,historySquare,lagDifference,gramLag_zero,sub_zero]
  rfl

theorem lagSquare_layer (side : ProductTileSide) (hL : 2 ≤ L) (hk : k < K)
    (F : ℕ → M.EntryKernel) (hF : ∀ l ≤ K, Summable (fun z => ‖F l z‖^2))
    (hh : h ≤ k) (hs : Summable (M.childSquareLayer side hL K F h k)) :
    Summable (M.lagSquareLayer side hL K F h (k+1)) ∧
      (∑' z, M.lagSquareLayer side hL K F h (k+1) z) ≤
        ∑' z, M.childSquareLayer side hL K F h k z := by
  let e := childHistoryEquiv hL (Fin (k+1+1) → M.IncidenceRow)
  let f := M.lagSquareLayer side hL K F h (k+1)
  have hpos : 0 ≤ f ∘ e := fun _ => M.lagSquareLayer_nonneg side hL K F h (k+1) _
  have hu := sumCost_product hpos hs.prod (by
    rintro ⟨j,i⟩
    have hs' := hs.prod_factor (j,i)
    simp only [childSquareLayer,dite_eq_left hk] at hs' ⊢
    have he (y : Fin (k+1+1) → M.IncidenceRow) : e ((j,i),y) = (childColumnIndex j i,y) :=
      childHistoryEquiv_apply hL (j,i) y
    simp only [Function.comp_apply,he]
    exact lagSquare_column (childColumn_subset hL hk j i) (by positivity)
      (Nat.cast_nonneg (scale L K (k+1))) (childColumn_card hk j i)
      (M.childObservations_agree side hL hk j i) (hF _ hk) (hF _ hk.le) hh hs')
  exact ⟨e.summable_iff.mp hu.1,(e.tsum_eq f).symm.trans_le (hu.2.trans_eq hs.tsum_prod.symm)⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {side : ProductTileSide} {L K : ℕ} {hL : 2 ≤ L} {F : ℕ → M.EntryKernel} {σ V C E : ℝ}

/-- At level `h` the next lag is zero. At every later level, projecting
onto the shorter history costs at most the error of the parent compression. -/
theorem lagSquareSum (hb : M.GramGridEstimates side hL K F σ V C E) (h : ℕ) :
    (∀ k ∈ Ico h (K+1), Summable (M.lagSquareLayer side hL K F h k)) ∧
    (∑ k ∈ Ico h (K+1), ∑' z, M.lagSquareLayer side hL K F h k z) ≤
      (2*C + 2*L*C*E) * σ^2 * V := by
  have hC := hb.Cpos
  have hE := hb.Epos
  have hv := hb.positive
  by_cases hh : h ≤ K
  · obtain ⟨hs,hu⟩ := M.childSquareSum hb h
    have he (k : ℕ) (hk : k ∈ Ico h K) :=
      M.lagSquare_layer side hL (mem_Ico.mp hk).2 F hb.energy (mem_Ico.mp hk).1 (hs k hk)
    have hbase := hb.lag h hh h
    rw [← M.lagSquareLayer_base] at hbase
    constructor
    · intro k hk
      by_cases hk' : k = h
      · subst k
        exact hbase.1
      · obtain ⟨hl,hr⟩ := mem_Ico.mp hk
        have hpred : k-1 ∈ Ico h K := mem_Ico.mpr ⟨by omega,by omega⟩
        have hm := (he (k-1) hpred).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hm
        exact hm
    · rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hh),← sum_Ico_add' _ h K 1]
      refine (add_le_add hbase.2 ((sum_le_sum (fun k hk => (he k hk).2)).trans hu)).trans_eq ?_
      ring
  · rw [Ico_eq_empty_of_le (by omega : K+1 ≤ h),sum_empty]
    exact ⟨fun k hk => (notMem_empty k hk).elim,by positivity⟩

variable [M.AxisLaws]

/-- The two square sums for the truncation kernels on either side of the
common column. The same constant works for every lag and every grid length. -/
theorem truncateLevels_lagSquareSum :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ B : ℝ, 0 < B ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ h,
    let P := M.gramTileKernel side hL K F σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    (∀ k ∈ Ico h (K+1), Summable (M.lagSquareLayer side hL K P h k)) ∧
    (∑ k ∈ Ico h (K+1), ∑' z, M.lagSquareLayer side hL K P h k z) ≤ B * σ^2 * V ∧
    (∀ k ∈ Ico h K, Summable (M.childSquareLayer side hL K P h k)) ∧
    (∑ k ∈ Ico h K, ∑' z, M.childSquareLayer side hL K P h k z) ≤ B * σ^2 * V := by
  obtain ⟨L₀,hL₀,h⟩ := M.truncateLevels_gramEstimates
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h hL hl
  refine ⟨2*C + 2*L*C*E,by positivity,?_⟩
  intro side D K hD F hF hmax σ hσ lag P V
  have hb := hu side hD F hF hmax hσ
  obtain ⟨hs,hs'⟩ := M.lagSquareSum hb lag
  obtain ⟨ht,ht'⟩ := M.childSquareSum hb lag
  refine ⟨hs,hs',ht,ht'.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (by linarith only [hC]) le_rfl)
      (sq_nonneg σ)) hb.positive

end NilpotentActions.GradedModel
end
