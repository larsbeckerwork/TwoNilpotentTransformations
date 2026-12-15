module

public import Nilpotent.Arithmetic.LocalLimit
public import Nilpotent.Maximal.Smoothing

/-!
# Powered law
-/

@[expose] public section

noncomputable section
namespace NilpotentActions

/-- The four independent parameters in one copy of the normal operator. -/
def horizontalNormalBlock {n : ℕ} (e : Fin 4 → Fin n) : List (SignedLetter n) :=
  [⟨e 0,true,true⟩,⟨e 1,false,true⟩,⟨e 2,false,false⟩,⟨e 3,true,false⟩]

def horizontalNormalWord : (m : ℕ) → List (SignedLetter (4*m))
  | 0 => []
  | m+1 => (horizontalNormalWord m).map (SignedLetter.reindex (Fin.castAdd 4)) ++
      horizontalNormalBlock (Fin.natAdd (4*m))

def horizontalPositiveAxes : ℕ → List Bool
  | 0 => []
  | n+1 => true::false::horizontalPositiveAxes n

theorem horizontalPositiveAxes_snoc (m : ℕ) :
    horizontalPositiveAxes (m+1) = horizontalPositiveAxes m ++ [true,false] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change true::false::horizontalPositiveAxes (m+1) = true::false::(horizontalPositiveAxes m ++ [true,false])
    rw [ih]

theorem horizontalPositiveAxes_chain (m : ℕ) : (horizontalPositiveAxes m).IsChain (· ≠ ·) := by
  induction m with
  | zero => simp [horizontalPositiveAxes]
  | succ m ih =>
    cases m with
    | zero => simp [horizontalPositiveAxes]
    | succ m => simpa [horizontalPositiveAxes,List.isChain_cons_cons] using ih

theorem horizontalPositiveAxes_length (m : ℕ) : (horizontalPositiveAxes m).length = 2*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [horizontalPositiveAxes,List.length_cons,ih]
    omega

theorem horizontalNormalWord_length (m : ℕ) : (horizontalNormalWord m).length = 4*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [horizontalNormalWord,List.length_append,List.length_map,ih,horizontalNormalBlock]
    rfl

theorem horizontalNormalWord_positive (m : ℕ) :
    List.Sublist (horizontalPositiveAxes m) ((horizontalNormalWord m).map SignedLetter.yAxis) := by
  induction m with
  | zero => exact List.Sublist.refl _
  | succ m ih =>
    rw [horizontalPositiveAxes_snoc,horizontalNormalWord,List.map_append,List.map_map]
    change List.Sublist (horizontalPositiveAxes m ++ [true,false])
      (((horizontalNormalWord m).map SignedLetter.yAxis) ++ [true,false,false,true])
    exact ih.append (List.sublist_append_left _ _)

theorem horizontalNormalWord_distinct (m : ℕ) :
    ((horizontalNormalWord m).map SignedLetter.index).Nodup := by
  induction m with
  | zero => simp [horizontalNormalWord]
  | succ m ih =>
    rw [horizontalNormalWord,List.map_append,List.map_map]
    change ((horizontalNormalWord m).map (Fin.castAdd 4 ∘ SignedLetter.index) ++ _).Nodup
    rw [← List.map_map]
    change (((horizontalNormalWord m).map SignedLetter.index).map (Fin.castAdd 4) ++
      [Fin.natAdd (4*m) 0,Fin.natAdd (4*m) 1,Fin.natAdd (4*m) 2,Fin.natAdd (4*m) 3]).Nodup
    have hFin : ([0,1,2,3] : List (Fin 4)).Nodup := by decide
    refine List.nodup_append'.mpr ⟨ih.map (Fin.castAdd_injective (4*m) 4),
      hFin.map (Fin.natAdd_injective 4 (4*m)),?_⟩
    intro i hOld hNew
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hOld
    change j.castAdd 4 ∈ ([0,1,2,3] : List (Fin 4)).map (Fin.natAdd (4*m)) at hNew
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hNew
    have h := congrArg Fin.val hk
    have hj := j.isLt
    simp only [Fin.val_natAdd,Fin.val_castAdd] at h
    omega

theorem horizontalNormalWord_long (s : ℕ) :
    ∃ m : ℕ, (∃ k : ℕ, m = 2^k) ∧ s ≤ (horizontalPositiveAxes m).length := by
  refine ⟨2^s,⟨s,rfl⟩,?_⟩
  rw [horizontalPositiveAxes_length]
  exact s.lt_two_pow_self.le.trans (by omega)

theorem horizontalNormalBlock_evaluate {G T : Type*} [Group G] {n : ℕ}
    (X Y : T → G) (z : Fin n → T) (e : Fin 4 → Fin n) :
    signedWordValue X Y z (horizontalNormalBlock e) =
      (Y (z (e 0))*X (z (e 1)))*((Y (z (e 3))*X (z (e 2)))⁻¹) := by
  simp [signedWordValue,horizontalNormalBlock,SignedLetter.value,mul_inv_rev,mul_assoc]

theorem horizontalNormalWord_eval_succ {G T : Type*} [Group G] (X Y : T → G) (m : ℕ)
    (z : Fin (4*(m+1)) → T) :
    signedWordValue X Y z (horizontalNormalWord (m+1)) =
      signedWordValue X Y (z ∘ Fin.castAdd 4) (horizontalNormalWord m) *
        ((Y (z (Fin.natAdd (4*m) 0))*X (z (Fin.natAdd (4*m) 1)))*
          ((Y (z (Fin.natAdd (4*m) 3))*X (z (Fin.natAdd (4*m) 2)))⁻¹)) := by
  rw [horizontalNormalWord,signedWordValue_append,signedWordValue_reindex,horizontalNormalBlock_evaluate]

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace NilpotentActions

variable {G T : Type*} [Group G] [Fintype T]

def finiteSignedWordAverage {n : ℕ} (X Y : T → G) (a : T → ℂ)
    (w : List (SignedLetter n)) (f : G → ℂ) (x : G) : ℂ :=
  ∑ z : Fin n → T, (∏ i, a (z i))*f (signedWordValue X Y z w*x)

def appendParameterEquiv (T : Type*) (n m : ℕ) :
    ((Fin n → T) × (Fin m → T)) ≃ (Fin (n+m) → T) :=
  (Equiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => T)).symm.trans
    (Equiv.piCongrLeft (fun _ : Fin (n+m) => T) finSumFinEquiv)

theorem appendParameterEquiv_castAdd (n m : ℕ) (p : (Fin n → T) × (Fin m → T)) (i : Fin n) :
    appendParameterEquiv T n m p (i.castAdd m) = p.1 i := by
  change appendParameterEquiv T n m p (finSumFinEquiv (Sum.inl i)) = p.1 i
  exact Equiv.piCongrLeft_sumInl (fun _ => T) finSumFinEquiv p.1 p.2 i

theorem appendParameterEquiv_natAdd (n m : ℕ) (p : (Fin n → T) × (Fin m → T)) (i : Fin m) :
    appendParameterEquiv T n m p (i.natAdd n) = p.2 i := by
  change appendParameterEquiv T n m p (finSumFinEquiv (Sum.inr i)) = p.2 i
  exact Equiv.piCongrLeft_sumInr (fun _ => T) finSumFinEquiv p.1 p.2 i

theorem finiteSignedWordAverage_append {n m : ℕ} (X Y : T → G) (a : T → ℂ)
    (u : List (SignedLetter n)) (v : List (SignedLetter m)) (f : G → ℂ) (x : G) :
    finiteSignedWordAverage X Y a
        (u.map (SignedLetter.reindex (Fin.castAdd m)) ++ v.map (SignedLetter.reindex (Fin.natAdd n))) f x =
      finiteSignedWordAverage X Y a v (finiteSignedWordAverage X Y a u f) x := by
  unfold finiteSignedWordAverage
  let E := appendParameterEquiv T n m
  rw [← E.sum_comp]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [signedWordValue_append,signedWordValue_reindex,signedWordValue_reindex,Fin.prod_univ_add]
  have h₁ : E (y,z) ∘ Fin.castAdd m = y := funext fun i => appendParameterEquiv_castAdd n m (y,z) i
  have h₂ : E (y,z) ∘ Fin.natAdd n = z := funext fun i => appendParameterEquiv_natAdd n m (y,z) i
  rw [h₁,h₂,mul_assoc]
  have h₃ (i : Fin n) : E (y,z) (i.castAdd m) = y i := congrFun h₁ i
  have h₄ (i : Fin m) : E (y,z) (i.natAdd n) = z i := congrFun h₂ i
  simp only [h₃,h₄,mul_assoc]
  ring

theorem finiteSignedWordAverage_normalWord (X Y : T → G) (a : T → ℂ) (m : ℕ) (f : G → ℂ) :
    finiteSignedWordAverage X Y a (horizontalNormalWord m) f =
      (finiteSignedWordAverage X Y a (horizontalNormalBlock (id : Fin 4 → Fin 4)))^[m] f := by
  induction m with
  | zero =>
    funext x
    simp [finiteSignedWordAverage,horizontalNormalWord,signedWordValue]
  | succ m ih =>
    funext x
    have hMap : (horizontalNormalBlock (id : Fin 4 → Fin 4)).map
        (SignedLetter.reindex (Fin.natAdd (4*m))) = horizontalNormalBlock (Fin.natAdd (4*m)) := rfl
    rw [horizontalNormalWord,← hMap,finiteSignedWordAverage_append,ih,Function.iterate_succ_apply']

theorem finiteSignedWordAverage_reindex {n : ℕ} (X Y : T → G) (a : T → ℂ)
    (w : List (SignedLetter n)) (e : Equiv.Perm (Fin n)) (f : G → ℂ) :
    finiteSignedWordAverage X Y a (w.map (SignedLetter.reindex e)) f =
      finiteSignedWordAverage X Y a w f := by
  let E : (Fin n → T) ≃ (Fin n → T) :=
    ⟨fun z => z ∘ e,fun z => z ∘ e.symm,
      fun z => funext fun i => congrArg z (e.apply_symm_apply i),
      fun z => funext fun i => congrArg z (e.symm_apply_apply i)⟩
  funext x
  unfold finiteSignedWordAverage
  rw [← E.sum_comp (fun z => (∏ i, a (z i))*f (signedWordValue X Y z w*x))]
  refine sum_congr rfl fun z _ => ?_
  rw [signedWordValue_reindex]
  change (∏ i, a (z i))*f (signedWordValue X Y (E z) w*x) =
      (∏ i, a (E z i))*f (signedWordValue X Y (E z) w*x)
  exact congrArg (fun c => c*f (signedWordValue X Y (E z) w*x)) (Equiv.prod_comp e (a ∘ z)).symm

def horizontalDirectLetters : List (SignedLetter 2) := [⟨0,true,true⟩,⟨1,false,true⟩]

def horizontalDirectAverage (X Y : T → G) (a : T → ℂ) : (G → ℂ) → (G → ℂ) :=
  finiteSignedWordAverage X Y a horizontalDirectLetters

def horizontalInverseAverage (X Y : T → G) (a : T → ℂ) : (G → ℂ) → (G → ℂ) :=
  finiteSignedWordAverage X Y a (invertSignedWord horizontalDirectLetters)

theorem horizontalNormalBlock_average (X Y : T → G) (a : T → ℂ) :
    finiteSignedWordAverage X Y a (horizontalNormalBlock (id : Fin 4 → Fin 4)) =
      horizontalInverseAverage X Y a ∘ horizontalDirectAverage X Y a := by
  let e := Equiv.swap (0 : Fin 2) 1
  have h : horizontalNormalBlock (id : Fin 4 → Fin 4) =
      horizontalDirectLetters.map (SignedLetter.reindex (Fin.castAdd 2)) ++
        ((invertSignedWord horizontalDirectLetters).map (SignedLetter.reindex e)).map
          (SignedLetter.reindex (Fin.natAdd 2)) := by decide
  funext f x
  rw [h,finiteSignedWordAverage_append,finiteSignedWordAverage_reindex]
  rfl

theorem horizontalNormalWord_average (X Y : T → G) (a : T → ℂ) (m : ℕ) :
    finiteSignedWordAverage X Y a (horizontalNormalWord m) =
      (horizontalInverseAverage X Y a ∘ horizontalDirectAverage X Y a)^[m] := by
  funext f
  rw [finiteSignedWordAverage_normalWord,horizontalNormalBlock_average]

set_option maxHeartbeats 900000 in
/-- On integrable tests and bounded inputs, reversing the letters gives the
adjoint of a word average whose weights are real. -/
theorem finiteSignedWordAverage_adjoint {n : ℕ} [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [IsMulLeftInvariant μ] (X Y : T → G) (a : T → ℝ)
    (w : List (SignedLetter n)) {f g : G → ℂ} (hf : Integrable f μ) (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ x, star (f x)*finiteSignedWordAverage X Y (fun t => (a t : ℂ)) w g x ∂μ) =
      ∫ x, star (finiteSignedWordAverage X Y (fun t => (a t : ℂ)) (invertSignedWord w) f x)*g x ∂μ := by
  let W (z : Fin n → T) := ∏ i : Fin n, (a (z i) : ℂ)
  let b (z : Fin n → T) := signedWordValue X Y z w
  have hW (z : Fin n → T) : star (W z) = W z := by
    simp only [W,Complex.star_def,← Complex.ofReal_prod,Complex.conj_ofReal]
  have hConj {u : G → ℂ} (hu : Integrable u μ) : Integrable (fun x => star (u x)) μ :=
    hu.mono hu.aestronglyMeasurable.star (Filter.Eventually.of_forall fun x => (norm_star (u x)).le)
  have hIntegrable (z : Fin n → T) : Integrable (fun x => W z*star (f x)*g (b z*x)) μ := by
    have hg' : Measurable (fun x => g (b z*x)) := hg.comp (measurable_const.mul measurable_id)
    exact ((hConj hf).const_mul (W z)).mul_bdd hg'.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC _)
  have hAdj (z : Fin n → T) :
      (∫ x, W z*star (f x)*g (b z*x) ∂μ) = ∫ x, W z*star (f ((b z)⁻¹*x))*g x ∂μ := by
    rw [← integral_mul_left_eq_self (fun x => W z*star (f ((b z)⁻¹*x))*g x) (b z)]
    simp only [inv_mul_cancel_left]
  have hIntegrable' (z : Fin n → T) : Integrable (fun x => W z*star (f ((b z)⁻¹*x))*g x) μ := by
    have hF : Integrable (fun x => f ((b z)⁻¹*x)) μ :=
      (measurePreserving_mul_left μ (b z)⁻¹).integrable_comp_of_integrable hf
    exact ((hConj hF).const_mul (W z)).mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hF (x : G) : star (f x)*finiteSignedWordAverage X Y (fun t => (a t : ℂ)) w g x =
      ∑ z, W z*star (f x)*g (b z*x) := by
    rw [finiteSignedWordAverage,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [W,b]
    ring
  have hG (x : G) : star (finiteSignedWordAverage X Y (fun t => (a t : ℂ)) (invertSignedWord w) f x)*g x =
      ∑ z, W z*star (f ((b z)⁻¹*x))*g x := by
    simp only [finiteSignedWordAverage,star_sum,sum_mul,star_mul,signedWordValue_invert]
    refine sum_congr rfl fun z _ => ?_
    change star (f ((b z)⁻¹*x))*star (W z)*g x = _
    rw [hW,mul_comm (star (f ((b z)⁻¹*x)))]
  simp_rw [hF,hG]
  rw [integral_finsetSum _ (fun z _ => hIntegrable z),integral_finsetSum _ (fun z _ => hIntegrable' z)]
  exact sum_congr rfl fun z _ => hAdj z

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open MeasureTheory.Measure
open scoped Classical ContDiff Topology
namespace NilpotentActions

open GradedModel

def horizontalWeight (ψ : ℝ → ℝ) (n : ℕ) (u : Fin n → ℝ) : ℂ :=
  ∏ i : Fin n, ((ψ (u i)/(∫ x, ψ x) : ℝ) : ℂ)

theorem horizontalWeight_contDiff (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ContDiff ℝ ∞ (horizontalWeight ψ n) := by
  unfold horizontalWeight
  apply contDiff_prod
  intro i _
  exact Complex.ofRealCLM.contDiff.comp ((hψ.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)).div_const _)

theorem horizontalWeight_supported {ψ : ℝ → ℝ} {B : ℝ}
    (hψ : ∀ x, B < |x| → ψ x = 0) {n : ℕ} (u : Fin n → ℝ)
    (hu : ∃ i, B < |u i|) : horizontalWeight ψ n u = 0 := by
  obtain ⟨i,hi⟩ := hu
  unfold horizontalWeight
  apply prod_eq_zero (mem_univ i)
  rw [hψ _ hi,zero_div,Complex.ofReal_zero]

theorem integral_horizontalWeight {ψ : ℝ → ℝ} (hψ : (∫ x, ψ x) ≠ 0) (n : ℕ) :
    (∫ u, horizontalWeight ψ n u) = 1 := by
  let g (x : ℝ) : ℂ := (ψ x/(∫ y, ψ y) : ℝ)
  have hg : (∫ x, g x) = 1 := by
    rw [show (∫ x, g x) = ↑(∫ x, ψ x/(∫ y, ψ y)) from
      integral_complex_ofReal,integral_div,div_self hψ]
    simp
  change (∫ u : Fin n → ℝ, ∏ i, g (u i)) = 1
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin n) g,hg,one_pow]

theorem horizontalWeight_lipschitz {ψ : ℝ → ℝ} {B : ℝ}
    (hd : ContDiff ℝ ∞ ψ) (hs : ∀ x, B < |x| → ψ x = 0) (n : ℕ) :
    ∃ L : NNReal, LipschitzWith L (horizontalWeight ψ n) := by
  have h := horizontalWeight_contDiff ψ hd n
  obtain ⟨C,hC,hBound⟩ := exists_wordDerivativeBound 1 h (horizontalWeight_supported hs)
  refine ⟨⟨C,zero_le_one.trans hC⟩,lipschitzWith_of_nnNorm_fderiv_le (h.differentiable (by simp)) ?_⟩
  intro x
  change ‖fderiv ℝ (horizontalWeight ψ n) x‖ ≤ C
  simpa only [norm_iteratedFDeriv_one] using hBound.2 1 le_rfl x

set_option maxHeartbeats 850000 in
/-- The sum of the sampled product weight approaches its real integral at rate `1/t`. -/
theorem horizontalWeight_sampledMass {ψ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hd : ContDiff ℝ ∞ ψ) (hs : ∀ x, B < |x| → ψ x = 0)
    (hψ : (∫ x, ψ x) ≠ 0) (n : ℕ) :
    ∃ C ≥ 0, ∀ {t : ℝ}, 1 ≤ t →
      ‖(1 : ℂ)-((t : ℂ)^n)⁻¹ *
        ∑ z ∈ wordBox n t B, horizontalWeight ψ n (fun i => (z i : ℝ)/t)‖ ≤ C/t := by
  obtain ⟨L,hL⟩ := horizontalWeight_lipschitz hd hs n
  refine ⟨(L : ℝ)*(2*(B+1))^n,by positivity,?_⟩
  intro t ht
  have ht₀ := zero_lt_one.trans_le ht
  let h (_ : Fin n) : ℝ := t⁻¹
  have hh : ∀ i, 0 < h i := fun _ => inv_pos.mpr ht₀
  have hNode (z : Fin n → ℤ) : meshNode h 0 z = fun i => (z i : ℝ)/t := by
    funext i
    simp [meshNode,h,div_eq_mul_inv,mul_comm]
  have hIncl : wordBox n t B ⊆ meshIndices h 0 B := by
    intro z hz
    rw [mem_meshIndices hh,hNode]
    intro i
    have ha := abs_le.mp (mem_wordBox_iff_abs.mp hz i)
    exact ⟨by rw [le_div_iff₀ ht₀]; nlinarith [ha.1],(div_le_iff₀ ht₀).mpr ha.2⟩
  have hSum : (∑ z ∈ wordBox n t B, horizontalWeight ψ n (fun i => (z i : ℝ)/t)) =
      ∑ z ∈ meshIndices h 0 B, horizontalWeight ψ n (meshNode h 0 z) := by
    simp_rw [hNode]
    refine sum_subset hIncl fun z _ hz => horizontalWeight_supported hs _ ?_
    rw [mem_wordBox_iff_abs] at hz
    push_neg at hz
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,by rw [abs_div,abs_of_pos ht₀,lt_div_iff₀ ht₀]; exact hi⟩
  have hm := meshError hL hB (horizontalWeight_supported hs) h 0 hh
    (inv_nonneg.mpr ht₀.le) (inv_le_one_of_one_le₀ ht) (fun _ => le_rfl)
  rw [integral_horizontalWeight hψ] at hm
  rw [hSum]
  simpa only [h,prod_const,card_univ,Fintype.card_fin,Complex.ofReal_inv,inv_pow,
    div_eq_mul_inv,mul_right_comm] using hm

theorem horizontalNormalWord_reindexed {m k : ℕ} (h : 4*m = k) :
    let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast h))
    (w.map SignedLetter.index).Nodup ∧
      (horizontalPositiveAxes m).Sublist (w.map SignedLetter.yAxis) := by
  subst k
  have hId : SignedLetter.reindex (Fin.cast (rfl : 4*m = 4*m)) = id := by
    funext l
    cases l
    rfl
  simp only [hId,List.map_id]
  exact ⟨horizontalNormalWord_distinct m,horizontalNormalWord_positive m⟩

def horizontalWordParameters (n : ℕ) (B t : ℝ) :
    (Fin n → {b : ℤ // b ∈ Icc (-⌊B*t⌋) ⌊B*t⌋}) ≃ { z // z ∈ wordBox n t B } where
  toFun u := ⟨fun i => (u i).val,Fintype.mem_piFinset.mpr fun i => (u i).property⟩
  invFun z i := ⟨z.val i,Fintype.mem_piFinset.mp z.property i⟩
  left_inv u := by funext i; rfl
  right_inv z := by cases z; rfl

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

def normalizedHorizontalWordFiber {n : ℕ} (w : List (SignedLetter n))
    (ψ : ℝ → ℝ) (t B : ℝ) (g : M.Point ℤ) : ℂ :=
  ((sampledHorizontalMass ψ B t : ℂ)^n)⁻¹ *
    ∑ z ∈ (wordBox n t B).filter (fun z => M.wordPoint w z = g),
      ∏ i : Fin n, (ψ ((z i : ℝ)/t) : ℂ)

set_option maxHeartbeats 1500000 in
/-- Expanding the normalized word average and collecting the parameter tuples
with the same endpoint gives the lattice kernel used in the local limit theorem. -/
theorem normalizedHorizontalWordFiber_leftSample {n : ℕ} (w : List (SignedLetter n))
    (ψ : ℝ → ℝ) (B t : ℝ) (f : M.Point ℤ → ℂ) (x : M.Point ℤ) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    let S := Icc (-⌊B*t⌋) ⌊B*t⌋
    let a (b : S) : ℂ := (ψ ((b.val : ℝ)/t)/sampledHorizontalMass ψ B t : ℝ)
    leftSample Measure.count (M.normalizedHorizontalWordFiber w ψ t B) f x =
      finiteSignedWordAverage (fun b : S => M.xAxis b.val) (fun b : S => M.yAxis b.val) a w f x := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  intro S a
  letI : Countable (M.Point ℤ) :=
    (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) from
      fun _ _ h => GradedModel.Point.ext h).countable
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  let Z := wordBox n t B
  let g (z : Fin n → ℤ) := M.wordPoint w z
  let F (g : M.Point ℤ) := M.normalizedHorizontalWordFiber w ψ t B g*f (g*x)
  have hOut (y : M.Point ℤ) (hy : y ∉ Z.image g) : F y = 0 := by
    have hEmpty : Z.filter (fun z => g z = y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hy (mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    change (((sampledHorizontalMass ψ B t : ℂ)^n)⁻¹ *
      (∑ z ∈ Z.filter (fun z => g z = y), ∏ i : Fin n, (ψ ((z i : ℝ)/t) : ℂ)))*f (y*x) = 0
    rw [hEmpty,sum_empty,mul_zero,zero_mul]
  have hI : Integrable F Measure.count := integrable_count_iff.mpr
    (summable_of_ne_finset_zero (fun y hy => by rw [hOut y hy,norm_zero]))
  change (∫ y, F y ∂Measure.count) = _
  rw [integral_countable hI]
  simp_rw [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  rw [tsum_eq_sum hOut]
  let C : ℂ := ((sampledHorizontalMass ψ B t : ℂ)^n)⁻¹
  let D (z : Fin n → ℤ) := (∏ i, (ψ ((z i : ℝ)/t) : ℂ))*f (g z*x)
  have hFiber (y : M.Point ℤ) : F y = C*∑ z ∈ Z.filter (fun z => g z = y), D z := by
    dsimp only [F,normalizedHorizontalWordFiber,C]
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    have hz' := (mem_filter.mp hz).2
    dsimp only [D,g] at hz' ⊢
    rw [hz']
  simp_rw [hFiber]
  rw [← mul_sum,sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem g hz),mul_sum]
  unfold finiteSignedWordAverage
  rw [← (horizontalWordParameters n B t).symm.sum_comp,
    Finset.sum_subtype Z (fun _ => Iff.rfl) (fun z => C*D z)]
  refine sum_congr rfl fun z _ => ?_
  have hParam (i : Fin n) : ((horizontalWordParameters n B t).symm z i).val = z.val i := rfl
  have hWeight (i : Fin n) : a ((horizontalWordParameters n B t).symm z i) =
      (ψ ((z.val i : ℝ)/t) : ℂ)/(sampledHorizontalMass ψ B t : ℂ) := by
    simpa only [a,hParam] using Complex.ofReal_div (ψ ((z.val i : ℝ)/t)) (sampledHorizontalMass ψ B t)
  simp_rw [hWeight]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  have hEval : signedWordValue (fun b : S => M.xAxis b.val) (fun b : S => M.yAxis b.val)
      ((horizontalWordParameters n B t).symm z) w = M.wordPoint w z.val := rfl
  rw [hEval]
  dsimp only [C,D,g]
  ring

theorem sampledHorizontalAverage_eq_direct (ψ : ℝ → ℝ) (B t : ℝ) (f : M.Point ℤ → ℂ) :
    let S := Icc (-⌊B*t⌋) ⌊B*t⌋
    let a (b : S) : ℂ := (ψ ((b.val : ℝ)/t)/sampledHorizontalMass ψ B t : ℝ)
    M.sampledHorizontalAverage ψ B t f =
      horizontalDirectAverage (fun b : S => M.xAxis b.val) (fun b : S => M.yAxis b.val) a f := by
  intro S a
  funext x
  unfold horizontalDirectAverage finiteSignedWordAverage sampledHorizontalAverage
  rw [← (finTwoArrowEquiv S).symm.sum_comp,Fintype.sum_prod_type_right]
  rw [div_eq_mul_inv,mul_comm,mul_sum]
  rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,Finset.sum_subtype S (fun _ => Iff.rfl)]
  refine sum_congr rfl fun c _ => ?_
  simp only [a,Fin.prod_univ_two,Complex.ofReal_div,horizontalDirectLetters,signedWordValue,
    SignedLetter.value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,if_true,if_false,
    Bool.false_eq_true,mul_one]
  have hc : ((finTwoArrowEquiv S).symm (c,b) 0) = c := rfl
  have hb : ((finTwoArrowEquiv S).symm (c,b) 1) = b := rfl
  rw [hc,hb]
  unfold horizontalPoint
  simp only [div_eq_mul_inv,pow_two,mul_inv_rev]
  ring

def sampledHorizontalInverse (ψ : ℝ → ℝ) (B t : ℝ) : (M.Point ℤ → ℂ) → (M.Point ℤ → ℂ) :=
  let S := Icc (-⌊B*t⌋) ⌊B*t⌋
  let a (b : S) : ℂ := (ψ ((b.val : ℝ)/t)/sampledHorizontalMass ψ B t : ℝ)
  horizontalInverseAverage (fun b : S => M.xAxis b.val) (fun b : S => M.yAxis b.val) a

theorem sampledHorizontalInverse_adjoint [MeasurableSpace (M.Point ℤ)] [MeasurableMul₂ (M.Point ℤ)]
    (μ : Measure (M.Point ℤ)) [IsMulLeftInvariant μ] (ψ : ℝ → ℝ) (B t : ℝ)
    {f g : M.Point ℤ → ℂ} (hf : Integrable f μ) (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ x, star (f x)*M.sampledHorizontalAverage ψ B t g x ∂μ) =
      ∫ x, star (M.sampledHorizontalInverse ψ B t f x)*g x ∂μ := by
  rw [M.sampledHorizontalAverage_eq_direct ψ B t g]
  let S := Icc (-⌊B*t⌋) ⌊B*t⌋
  exact finiteSignedWordAverage_adjoint μ (fun b : S => M.xAxis b.val) (fun b : S => M.yAxis b.val)
    (fun b => ψ ((b.val : ℝ)/t)/sampledHorizontalMass ψ B t) horizontalDirectLetters hf hg hC

theorem normalizedHorizontalWordFiber_normalPower {m k : ℕ} (he : 4*m = k)
    (ψ : ℝ → ℝ) (B t : ℝ) (f : M.Point ℤ → ℂ) (x : M.Point ℤ) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
    leftSample Measure.count (M.normalizedHorizontalWordFiber w ψ t B) f x =
      (M.sampledHorizontalInverse ψ B t ∘ M.sampledHorizontalAverage ψ B t)^[m] f x := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  subst k
  intro w
  have hId : SignedLetter.reindex (Fin.cast (rfl : 4*m = 4*m)) = id := by
    funext l
    cases l
    rfl
  have hw : w = horizontalNormalWord m := by dsimp only [w]; rw [hId,List.map_id]
  rw [hw,M.normalizedHorizontalWordFiber_leftSample, horizontalNormalWord_average]
  have hDirect : M.sampledHorizontalAverage ψ B t = horizontalDirectAverage
      (fun b : {a : ℤ // a ∈ Icc (-⌊B*t⌋) ⌊B*t⌋} => M.xAxis b.val)
      (fun b => M.yAxis b.val) (fun b => (ψ ((b.val : ℝ)/t)/sampledHorizontalMass ψ B t : ℝ)) :=
    funext (M.sampledHorizontalAverage_eq_direct ψ B t)
  rw [hDirect]
  rfl

theorem horizontalWord_sampledMass_eq (ψ : ℝ → ℝ) (B t : ℝ) (n : ℕ) :
    ((t : ℂ)^n)⁻¹ * ∑ z ∈ wordBox n t B, horizontalWeight ψ n (fun i => (z i : ℝ)/t) =
      ((sampledHorizontalMass ψ B t : ℂ) / ((t : ℂ) * (↑(∫ x, ψ x) : ℂ)))^n := by
  unfold horizontalWeight wordBox sampledHorizontalMass
  rw [← prod_univ_sum (fun _ : Fin n => Icc (-⌊B*t⌋) ⌊B*t⌋)
    (fun (_ : Fin n) (a : ℤ) => ((ψ ((a : ℝ)/t)/(∫ x, ψ x) : ℝ) : ℂ))]
  simp_rw [Complex.ofReal_div,← sum_div,← Complex.ofReal_sum,prod_const,card_univ,Fintype.card_fin,
    div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem weightedWordFiber_eq_mass_mul_normalized {n : ℕ} (w : List (SignedLetter n))
    (ψ : ℝ → ℝ) {B t : ℝ} (ht : t ≠ 0) (hψ : (∫ x, ψ x) ≠ 0)
    (hSample : sampledHorizontalMass ψ B t ≠ 0) (g : M.Point ℤ) :
    M.weightedWordFiber w (horizontalWeight ψ n) t B g =
      ((sampledHorizontalMass ψ B t : ℂ)/((t : ℂ)*(↑(∫ x, ψ x) : ℂ)))^n *
      M.normalizedHorizontalWordFiber w ψ t B g := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hψ' : (↑(∫ x, ψ x) : ℂ) ≠ 0 := by exact_mod_cast hψ
  have hSample' : (sampledHorizontalMass ψ B t : ℂ) ≠ 0 := by exact_mod_cast hSample
  rw [weightedWordFiber,normalizedHorizontalWordFiber]
  simp_rw [horizontalWeight,Complex.ofReal_div,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    ← sum_div]
  let Z := ∑ b ∈ (wordBox n t B).filter (fun z => M.wordPoint w z = g),
      ∏ i : Fin n, (ψ ((b i : ℝ)/t) : ℂ)
  change ((t : ℂ)^n)⁻¹*(Z/(↑(∫ x, ψ x) : ℂ)^n) =
    ((sampledHorizontalMass ψ B t : ℂ)/((t : ℂ)*(↑(∫ x, ψ x) : ℂ)))^n *
      (((sampledHorizontalMass ψ B t : ℂ)^n)⁻¹*Z)
  let a := (sampledHorizontalMass ψ B t : ℂ)^n
  have ha : a ≠ 0 := pow_ne_zero _ hSample'
  simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev]
  change _ = a*(_*_)*(a⁻¹*Z)
  calc
    _ = (a*a⁻¹)*(((t : ℂ)^n)⁻¹*(Z*((↑(∫ x, ψ x) : ℂ)^n)⁻¹)) := by rw [mul_inv_cancel₀ ha,one_mul]
    _ = _ := by ring

theorem normalizedHorizontalWordFiber_norm_sum {n : ℕ} (w : List (SignedLetter n))
    (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x) {B t : ℝ}
    (hSample : 0 < sampledHorizontalMass ψ B t) :
    Summable (fun z : M.Index → ℤ => ‖M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩‖) ∧
    (∑' z : M.Index → ℤ, ‖M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩‖) = 1 := by
  let S := wordBox n t B
  let Z (z : Fin n → ℤ) := (M.wordPoint w z).coord
  let P (z : Fin n → ℤ) := ∏ i : Fin n, ψ ((z i : ℝ)/t)
  let A := sampledHorizontalMass ψ B t
  have hA : 0 < A := hSample
  have hP (z) : 0 ≤ P z := prod_nonneg fun i _ => hψ _
  have hNorm (z : M.Index → ℤ) : ‖M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩‖ =
      (A^n)⁻¹ * ∑ b ∈ S.filter (fun b => Z b = z), P b := by
    rw [normalizedHorizontalWordFiber]
    have hFilter : S.filter (fun b => M.wordPoint w b = ⟨z⟩) = S.filter (fun b => Z b = z) := by
      apply filter_congr
      intro b _
      exact ⟨congrArg GradedModel.Point.coord,fun h => GradedModel.Point.ext h⟩
    rw [hFilter]
    simp_rw [← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_prod,
      ← Complex.ofReal_sum,← Complex.ofReal_mul,Complex.norm_real]
    exact Real.norm_of_nonneg (mul_nonneg (by positivity) (sum_nonneg fun b _ => hP b))
  have hOut (z) (hz : z ∉ S.image Z) : ‖M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩‖ = 0 := by
    have hEmpty : S.filter (fun b => Z b = z) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hz (mem_image.mpr ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
    simp [hNorm,hEmpty]
  refine ⟨summable_of_ne_finset_zero hOut,?_⟩
  rw [tsum_eq_sum hOut]
  simp_rw [hNorm]
  rw [← mul_sum, sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem Z hb)]
  have hMass : ∑ b ∈ S, P b = A^n := by
    dsimp only [S,P,A,wordBox,sampledHorizontalMass]
    rw [← prod_univ_sum (fun _ : Fin n => Icc (-⌊B*t⌋) ⌊B*t⌋)
      (fun (_ : Fin n) (b : ℤ) => ψ ((b : ℝ)/t)),prod_const,card_univ,Fintype.card_fin]
  rw [hMass,inv_mul_cancel₀ (pow_ne_zero _ hA.ne')]

def liftedWordDensity {n : ℕ} (w : List (SignedLetter n)) (f : (Fin n → ℝ) → ℂ)
    (t : ℝ) (Q : ℕ) (g : M.Point ℤ) : ℂ :=
  ((t : ℂ)^M.homogeneousDimension)⁻¹ *
    (M.wordDensity w f (M.scaledEndpoint t g)*∑ q ∈ Icc 1 Q, M.canonicalWordOrderTerm w q g)

theorem scaledEndpoint_eq_meshNode (t : ℝ) (g : M.Point ℤ) :
    M.scaledEndpoint t g = meshNode (M.profileSpacing t) 0 g.coord := by
  funext i
  simp [scaledEndpoint,meshNode,profileSpacing,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 1000000 in
/-- The pointwise local limit can be summed over the lattice because both kernels
are supported in the same fixed box after dilation. -/
theorem liftedWordDensity_l1_exponent (a : ℕ) {n : ℕ} (w : List (SignedLetter n)) (f : (Fin n → ℝ) → ℂ)
    (hf : HasCompactSupport f) (B : ℝ)
    (hSupp : letI := M.finiteIndex; tsupport (M.wordDensity w f) ⊆
      (fun u => (M.wordPoint w u).coord) '' tsupport f)
    {C : ℝ} (hC : 0 ≤ C)
    (hPoint : ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t → ∀ g : M.Point ℤ,
      ‖M.wordLocalLimitError w f t B Q g‖ ≤ C/(Q : ℝ)^a) :
    ∃ K ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t →
      let E (z : M.Index → ℤ) := ‖M.weightedWordFiber w f t B ⟨z⟩ - M.liftedWordDensity w f t Q ⟨z⟩‖
      Summable E ∧ (∑' z, E z) ≤ K/(Q : ℝ)^a := by
  letI := M.finiteIndex
  let P (u : Fin n → ℝ) := (M.wordPoint w u).coord
  have hP : Continuous P := continuous_pi fun i => (M.contDiff_wordCoordinate w i).continuous
  obtain ⟨R,hR⟩ := (hf.image hP).isBounded.exists_norm_le
  let D := max 1 R
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  let A := (2*D+1)^Fintype.card M.Index
  refine ⟨A*C,by positivity,?_⟩
  intro Q hQ t ht
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQr).trans ht
  have ht₀ := zero_lt_one.trans_le ht₁
  intro E
  have hScale : (t : ℂ)^M.homogeneousDimension ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast ht₀.ne')
  have hErr (z : M.Index → ℤ) : E z ≤ (t^M.homogeneousDimension)⁻¹*(C/(Q : ℝ)^a) := by
    have hEq : M.weightedWordFiber w f t B ⟨z⟩-M.liftedWordDensity w f t Q ⟨z⟩ =
        ((t : ℂ)^M.homogeneousDimension)⁻¹*M.wordLocalLimitError w f t B Q ⟨z⟩ := by
      rw [liftedWordDensity,wordLocalLimitError,mul_sub,inv_mul_cancel_left₀ hScale]
    dsimp only [E]
    rw [hEq,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀.le]
    exact mul_le_mul_of_nonneg_left (hPoint hQ ht _) (by positivity)
  have hOut (z) (hz : z ∉ M.profileGrid D t) : E z = 0 := by
    have hNot : M.scaledEndpoint t ⟨z⟩ ∉ P '' tsupport f := by
      intro h
      apply hz
      apply (M.mem_profileGrid hD ht₀ z).mpr
      rw [← M.scaledEndpoint_eq_meshNode t ⟨z⟩]
      exact (hR _ h).trans (le_max_right _ _)
    have hZero : M.wordDensity w f (M.scaledEndpoint t ⟨z⟩) = 0 := by
      by_contra hn
      exact hNot (hSupp (subset_tsupport _ hn))
    simp only [E,liftedWordDensity,hZero,zero_mul,mul_zero,sub_zero,norm_eq_zero]
    exact M.weightedWordFiber_eq_zero_of_scaledEndpoint w f ht₀ B _ hNot
  refine ⟨summable_of_ne_finset_zero hOut,?_⟩
  rw [tsum_eq_sum hOut]
  refine (sum_le_sum fun z _ => hErr z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (A*t^M.homogeneousDimension)*((t^M.homogeneousDimension)⁻¹*(C/(Q : ℝ)^a)) :=
      mul_le_mul_of_nonneg_right (M.card_profileGrid_le hD ht₁) (by positivity)
    _ = _ := by field_simp

theorem liftedWordDensity_l1 {n : ℕ} (w : List (SignedLetter n)) (f : (Fin n → ℝ) → ℂ)
    (hf : HasCompactSupport f) (B : ℝ)
    (hSupp : letI := M.finiteIndex; tsupport (M.wordDensity w f) ⊆
      (fun u => (M.wordPoint w u).coord) '' tsupport f)
    {C : ℝ} (hC : 0 ≤ C)
    (hPoint : ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t → ∀ g : M.Point ℤ,
      ‖M.wordLocalLimitError w f t B Q g‖ ≤ C/(Q : ℝ)^4) :
    ∃ K ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t →
      let E (z : M.Index → ℤ) := ‖M.weightedWordFiber w f t B ⟨z⟩ - M.liftedWordDensity w f t Q ⟨z⟩‖
      Summable E ∧ (∑' z, E z) ≤ K/(Q : ℝ)^4 :=
  M.liftedWordDensity_l1_exponent 4 w f hf B hSupp hC hPoint

set_option maxHeartbeats 1650000 in
/-- The long normal word has a normalized lattice law which differs from the
truncated periodic expansion by order `Q⁻⁴` in counting measure. -/
theorem poweredApproximation_kernel_exponent (a : ℕ) (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    ∃ (m n : ℕ) (he : 4*m = n+1), (∃ j : ℕ, m = 2^j) ∧
      let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
      ContDiff ℝ 1 (M.wordDensity w (horizontalWeight ψ (n+1))) ∧
      HasCompactSupport (M.wordDensity w (horizontalWeight ψ (n+1))) ∧
      (∃ A ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ z : M.Point ℤ,
        ‖M.canonicalWordOrderTerm w q z‖ ≤ A/(q : ℝ)^a) ∧
      ∃ C ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^(max 4 a) ≤ t →
        let E (z : M.Index → ℤ) :=
          ‖M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩ -
            M.liftedWordDensity w (horizontalWeight ψ (n+1)) t Q ⟨z⟩‖
        Summable E ∧ (∑' z, E z) ≤ C/(Q : ℝ)^a := by
  letI := M.finiteIndex
  obtain ⟨s,_,hLocal⟩ := M.wordLocalLimit a 1
  obtain ⟨m,hm,hLen⟩ := horizontalNormalWord_long s
  have hm₀ : 0 < m := by obtain ⟨j,rfl⟩ := hm; positivity
  let n := 4*m-1
  have he : 4*m = n+1 := by dsimp [n]; omega
  refine ⟨m,n,he,hm,?_⟩
  let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
  have hw := horizontalNormalWord_reindexed he
  let f := horizontalWeight ψ (n+1)
  have hdc : ContDiff ℝ ∞ f := horizontalWeight_contDiff ψ hd _
  have hfs (x : Fin (n+1) → ℝ) (hx : ∃ i, B < |x i|) : f x = 0 := horizontalWeight_supported hs x hx
  obtain ⟨hSmooth,_,hSupp,_,hDecay,_,K,hK,hPoint⟩ :=
    hLocal w (horizontalPositiveAxes m) hw.1 hw.2 (horizontalPositiveAxes_chain m) hLen hdc hB hfs
  have hCpt : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall 0 B) (by
    intro x hx
    apply hfs
    by_contra! hh
    exact hx (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hB).mpr fun i => hh i)))
  have hψCpt : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall 0 B) (by
    intro x hx
    exact hs x (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)))
  have hInt := realHorizontalMass_pos ψ hd.continuous hψCpt hψ h0
  obtain ⟨A,hA,hMass⟩ := horizontalWeight_sampledMass hB hd hs hInt.ne' (n+1)
  obtain ⟨D,hD,hApprox⟩ := M.liftedWordDensity_l1_exponent a w f hCpt B hSupp hK hPoint
  have hImage : IsCompact ((fun u => (M.wordPoint w u).coord) '' tsupport f) :=
    hCpt.isCompact.image (continuous_pi fun i => (M.contDiff_wordCoordinate w i).continuous)
  have hDensityCpt : HasCompactSupport (M.wordDensity w f) :=
    hImage.of_isClosed_subset (isClosed_tsupport _) hSupp
  refine ⟨hSmooth,hDensityCpt,hDecay,A+D,by positivity,?_⟩
  intro Q hQ t ht E
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQr).trans ht
  have ht₀ := zero_lt_one.trans_le ht₁
  have hSample := sampledHorizontalMass_pos ψ hB ht₀.le hψ h0
  let N (z : M.Index → ℤ) := M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩
  let L (z : M.Index → ℤ) := M.weightedWordFiber w f t B ⟨z⟩
  let a := ((sampledHorizontalMass ψ B t : ℂ)/((t : ℂ)*(↑(∫ x, ψ x) : ℂ)))^(n+1)
  have hA' : ‖1-a‖ ≤ A/t := by
    have h := hMass ht₁
    rwa [horizontalWord_sampledMass_eq] at h
  have hDiff (z) : ‖N z-L z‖ = ‖1-a‖*‖N z‖ := by
    have hMul : L z = a*N z := M.weightedWordFiber_eq_mass_mul_normalized w ψ ht₀.ne' hInt.ne' hSample.ne' _
    rw [hMul,show N z-a*N z = (1-a)*N z by ring,norm_mul]
  obtain ⟨hN,hNsum⟩ := M.normalizedHorizontalWordFiber_norm_sum w ψ hψ hSample
  obtain ⟨hDsum,hDbound⟩ := hApprox hQ ((pow_le_pow_right₀ hQr (le_max_left _ _)).trans ht)
  let V (z : M.Index → ℤ) := ‖L z-M.liftedWordDensity w f t Q ⟨z⟩‖
  let U (z : M.Index → ℤ) := ‖1-a‖*‖N z‖
  have hU : Summable U := hN.mul_left _
  have hV : Summable V := hDsum
  have hDom (z) : E z ≤ U z+V z := by
    change ‖N z-M.liftedWordDensity w f t Q ⟨z⟩‖ ≤ ‖1-a‖*‖N z‖+V z
    rw [← hDiff]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hE : Summable E := Summable.of_nonneg_of_le (fun z => norm_nonneg _) hDom (hU.add hV)
  refine ⟨hE,(hE.tsum_le_tsum hDom (hU.add hV)).trans ?_⟩
  rw [hU.tsum_add hV]
  have hUSum : ∑' z, U z = ‖1-a‖ := by dsimp [U]; rw [tsum_mul_left,hNsum,mul_one]
  rw [hUSum]
  have hNorm := hA'.trans (div_le_div_of_nonneg_left hA (by positivity)
    ((pow_le_pow_right₀ hQr (le_max_right _ _)).trans ht))
  exact (add_le_add hNorm hDbound).trans_eq (add_div _ _ _).symm

theorem poweredApproximation_kernel (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    ∃ (m n : ℕ) (he : 4*m = n+1), (∃ j : ℕ, m = 2^j) ∧
      let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
      ContDiff ℝ 1 (M.wordDensity w (horizontalWeight ψ (n+1))) ∧
      (∃ A ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ z : M.Point ℤ,
        ‖M.canonicalWordOrderTerm w q z‖ ≤ A/(q : ℝ)^4) ∧
      ∃ C ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t →
        let E (z : M.Index → ℤ) :=
          ‖M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩ -
            M.liftedWordDensity w (horizontalWeight ψ (n+1)) t Q ⟨z⟩‖
        Summable E ∧ (∑' z, E z) ≤ C/(Q : ℝ)^4 := by
  letI := M.finiteIndex
  obtain ⟨m,n,h,hm,hd',_,hDecay,C,hC,hError⟩ := M.poweredApproximation_kernel_exponent 4 ψ hd hψ h0 hB hs
  refine ⟨m,n,h,hm,hd',hDecay,C,hC,?_⟩
  intro Q hQ t ht
  exact hError hQ (by simpa only [max_self] using ht)

set_option maxHeartbeats 1500000 in
/-- The counting-measure operator bound follows from the `ℓ¹` bound for the normal-word kernel. -/
theorem poweredApproximation_wordOperator (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ∃ (m n : ℕ) (he : 4*m = n+1), (∃ j : ℕ, m = 2^j) ∧
      let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
      ∃ C ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t →
        let J (z : M.Point ℤ) := M.normalizedHorizontalWordFiber w ψ t B z -
          M.liftedWordDensity w (horizontalWeight ψ (n+1)) t Q z
        ∀ f : M.Point ℤ → ℂ, Integrable (fun z => ‖f z‖^2) Measure.count →
          (∫ z, ‖leftSample Measure.count J f z‖^2 ∂Measure.count) ≤
            (C/(Q : ℝ)^4)^2*(∫ z, ‖f z‖^2 ∂Measure.count) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  let E : (M.Index → ℤ) ≃ M.Point ℤ := ⟨GradedModel.Point.mk,GradedModel.Point.coord,fun _ => rfl,fun _ => rfl⟩
  letI : Countable (M.Point ℤ) := E.symm.injective.countable
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : MeasurableMul₂ (M.Point ℤ) := ⟨measurable_of_countable _⟩
  letI : MeasurableInv (M.Point ℤ) := ⟨measurable_of_countable _⟩
  obtain ⟨m,n,he,hm,hSmooth,hDecay,C,hC,hPow⟩ := M.poweredApproximation_kernel ψ hd hψ h0 hB hs
  refine ⟨m,n,he,hm,C,hC,?_⟩
  intro Q hQ t ht J f hf
  obtain ⟨hsJ,hNorm⟩ := hPow hQ ht
  have hS : Summable (fun x => ‖J x‖) := E.summable_iff.mp hsJ
  have hI : Integrable J Measure.count := integrable_count_iff.mpr hS
  have hIntegral : (∫ x, ‖J x‖ ∂Measure.count) ≤ C/(Q : ℝ)^4 := by
    rw [integral_countable hI.norm]
    simp_rw [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    rw [← E.tsum_eq (fun x => ‖J x‖)]
    exact hNorm
  have hL₂ := (leftSample_l2_sq Measure.count hI (measurable_of_countable J) (measurable_of_countable f) hf).2
  apply hL₂.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hIntegral 2)
    (integral_nonneg fun _ => sq_nonneg _)

set_option maxHeartbeats 1650000 in
/-- On the counting-measure space, a sufficiently long power of the normal
operator is approximated in operator norm by the truncated periodic kernel. -/
theorem poweredApproximation (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ)
    (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ∃ (m n : ℕ) (he : 4*m = n+1), (∃ j : ℕ, m = 2^j) ∧
      let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
      (∃ A ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ z : M.Point ℤ,
        ‖M.canonicalWordOrderTerm w q z‖ ≤ A/(q : ℝ)^4) ∧
      ∃ C ≥ 0, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, (Q : ℝ)^4 ≤ t →
        let N := (M.sampledHorizontalInverse ψ B t ∘ M.sampledHorizontalAverage ψ B t)^[m]
        let L := M.liftedWordDensity w (horizontalWeight ψ (n+1)) t Q
        ∀ f : M.Point ℤ → ℂ, Integrable (fun z => ‖f z‖^2) Measure.count →
          (∫ z, ‖N f z-leftSample Measure.count L f z‖^2 ∂Measure.count) ≤
            (C/(Q : ℝ)^4)^2*(∫ z, ‖f z‖^2 ∂Measure.count) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  let E : (M.Index → ℤ) ≃ M.Point ℤ := ⟨GradedModel.Point.mk,GradedModel.Point.coord,fun _ => rfl,fun _ => rfl⟩
  letI : Countable (M.Point ℤ) := E.symm.injective.countable
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : MeasurableMul₂ (M.Point ℤ) := ⟨measurable_of_countable _⟩
  letI : MeasurableInv (M.Point ℤ) := ⟨measurable_of_countable _⟩
  obtain ⟨m,n,he,hm,hSmooth,hDecay,C,hC,hPow⟩ := M.poweredApproximation_kernel ψ hd hψ h0 hB hs
  refine ⟨m,n,he,hm,hDecay,C,hC,?_⟩
  let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
  intro Q hQ t ht N L f hf
  let U := M.normalizedHorizontalWordFiber w ψ t B
  let J (x : M.Point ℤ) := U x-L x
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQr).trans ht
  have hSample := sampledHorizontalMass_pos ψ hB (zero_le_one.trans ht₁) hψ h0
  obtain ⟨hSumJ,hBoundJ⟩ := hPow hQ ht
  obtain ⟨hSumU,_⟩ := M.normalizedHorizontalWordFiber_norm_sum w ψ hψ hSample
  have hI : Integrable J Measure.count := integrable_count_iff.mpr (E.summable_iff.mp hSumJ)
  have hIU : Integrable U Measure.count := integrable_count_iff.mpr (E.summable_iff.mp hSumU)
  have hIL : Integrable L Measure.count := by
    have hEq : U-J = L := by funext x; change U x-(U x-L x) = L x; ring
    rw [← hEq]
    exact hIU.sub hI
  have hIntJ : (∫ x, ‖J x‖ ∂Measure.count) ≤ C/(Q : ℝ)^4 := by
    rw [integral_countable hI.norm]
    simp_rw [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    rw [← E.tsum_eq (fun x => ‖J x‖)]
    exact hBoundJ
  have hBound := (leftSample_l2_sq Measure.count hI (measurable_of_countable J) (measurable_of_countable f) hf).2
  have hInf (x : M.Point ℤ) : ‖f x‖ ≤ Real.sqrt (∫ y, ‖f y‖^2 ∂Measure.count) := by
    have hSummable : Summable (fun y => ‖f y‖^2) := by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using integrable_count_iff.mp hf
    have hSq : ‖f x‖^2 ≤ ∫ y, ‖f y‖^2 ∂Measure.count := by
      rw [integral_countable hf]
      simp_rw [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
      simpa using hSummable.sum_le_tsum ({x} : Finset (M.Point ℤ)) (fun y _ => sq_nonneg _)
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact hSq
  have hOperator (x : M.Point ℤ) : leftSample Measure.count J f x =
      N f x-leftSample Measure.count L f x := by
    have hNorm : leftSample Measure.count U f x = N f x :=
      M.normalizedHorizontalWordFiber_normalPower he ψ B t f x
    rw [← hNorm]
    unfold leftSample
    have hMult : AEStronglyMeasurable (fun y => f (y*x)) Measure.count :=
      (measurable_of_countable _).aestronglyMeasurable
    have hV : ∀ᵐ y : M.Point ℤ ∂Measure.count,
        ‖f (y*x)‖ ≤ Real.sqrt (∫ y, ‖f y‖^2 ∂Measure.count) :=
      Filter.Eventually.of_forall fun y => hInf (y*x)
    have h1 := hIU.mul_bdd hMult hV
    have h2 := hIL.mul_bdd hMult hV
    simp_rw [J,sub_mul]
    exact integral_sub h1 h2
  simp_rw [← hOperator]
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hIntJ 2)
    (integral_nonneg fun _ => sq_nonneg _))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions

open GradedModel

set_option maxHeartbeats 1000000 in
/-- On the horizontal parameter plane, each residue class has mesh `r/t`.
The retained periodic factor is averaged with uniform mass `r⁻²`. -/
theorem parameterResidueSum_error {n r : ℕ} (hr : 0 < r) {t B : ℝ}
    (ht : 1 ≤ t) (hrt : (r : ℝ) ≤ t) (hB : 0 ≤ B)
    {F : (Fin n → ℝ) → ℂ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hs : ∀ x, (∃ i, B < |x i|) → F x = 0)
    (χ : (Fin n → Fin r) → ℂ) {N : ℝ} (hN : ∀ a, ‖χ a‖ ≤ N) :
    ‖((t : ℂ)^n)⁻¹*(∑ z ∈ wordBox n t B, χ (fun i => residueDigit r hr (z i))*F (fun i => (z i : ℝ)/t)) -
      (∫ x, F x)*(((r : ℂ)^n)⁻¹*∑ a, χ a)‖ ≤ N*(L : ℝ)*((r : ℝ)/t)*(2*(B+1))^n := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have ht₀ := zero_lt_one.trans_le ht
  let h (_ : Fin n) := (r : ℝ)/t
  let Z (a : Fin n → Fin r) := ∑ m ∈ meshIndices h (residueOffset t a) B,
    F (meshNode h (residueOffset t a) m)
  let I := ∫ x, F x
  let d := ((r : ℂ)^n)
  let c := ((r : ℂ)/(t : ℂ))^n
  let W := (L : ℝ)*((r : ℝ)/t)*(2*(B+1))^n
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hε : (r : ℝ)/t ≤ 1 := (div_le_one ht₀).mpr hrt
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht₀.ne'
  have hd : d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  have hc : d⁻¹*c = ((t : ℂ)^n)⁻¹ := by
    dsimp only [c,d]
    rw [div_pow,div_eq_mul_inv,inv_mul_cancel_left₀ hd]
  have hM (a : Fin n → Fin r) : ‖I-c*Z a‖ ≤ W := by
    have he := meshError hF hB hs h (residueOffset t a) (fun _ => div_pos hr₀ ht₀)
      (div_nonneg hr₀.le ht₀.le) hε (fun _ => le_rfl)
    simpa only [h,I,c,Z,W,prod_const,card_univ,Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast] using he
  rw [sum_wordBox_by_residues hr ht₀ F hs χ]
  change ‖((t : ℂ)^n)⁻¹*(∑ a : Fin n → Fin r, χ a*Z a)-I*(d⁻¹*∑ a, χ a)‖ ≤ _
  have hEq : ((t : ℂ)^n)⁻¹*(∑ a : Fin n → Fin r, χ a*Z a)-I*(d⁻¹*∑ a, χ a) =
      d⁻¹*∑ a : Fin n → Fin r, χ a*(c*Z a-I) := by
    rw [← hc,← mul_assoc I,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hEq,norm_mul]
  have hRow (a : Fin n → Fin r) : ‖χ a*(c*Z a-I)‖ ≤ N*W := by
    rw [norm_mul,norm_sub_rev]
    exact mul_le_mul (hN a) (hM a) (norm_nonneg _) ((norm_nonneg _).trans (hN a))
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => hRow a))
    (norm_nonneg _)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,d,
    norm_inv,norm_pow,Complex.norm_natCast,Nat.cast_pow]
  dsimp only [W]
  field_simp <;> ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def horizontalParameterPoint {R : Type*} [CommRing R] (u : Fin 2 → R) : M.Point R :=
  M.horizontalPoint (u 1) (u 0)

def horizontalParameterIntegrand (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ)
    (y : M.Point ℝ) (u : Fin 2 → ℝ) : ℂ :=
  w u*l (y*(M.horizontalParameterPoint u)⁻¹).coord

theorem horizontalParameterPoint_contDiff :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (fun u : Fin 2 → ℝ => (M.horizontalParameterPoint u).coord) := by
  letI := M.finiteIndex
  let w : List (SignedLetter 2) := [⟨0,true,true⟩,⟨1,false,true⟩]
  have hPoint (u : Fin 2 → ℝ) : M.wordPoint w u = M.horizontalParameterPoint u := by
    simp [w,wordPoint,signedWordValue,SignedLetter.value,horizontalParameterPoint,horizontalPoint]
  simpa only [← hPoint] using (contDiff_pi.mpr (M.contDiff_wordCoordinate w) :
    ContDiff ℝ ∞ (fun u : Fin 2 → ℝ => (M.wordPoint w u).coord))

set_option maxHeartbeats 1200000 in
theorem horizontalParameterIntegrand_lipschitz (R B : ℝ) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ)
      (Lw Ll Nw Nl : ℝ≥0), LipschitzWith Lw w → LipschitzWith Ll l →
      (∀ u, ‖w u‖ ≤ Nw) → (∀ x, ‖l x‖ ≤ Nl) → (∀ u, B < ‖u‖ → w u = 0) →
      ∀ (y : M.Point ℝ), ‖y.coord‖ ≤ R →
      LipschitzWith (Nl*Lw+Nw*Ll*K) (M.horizontalParameterIntegrand w l y) := by
  letI := M.finiteIndex
  let D := max R B
  let V := (M.Index → ℝ) × (Fin 2 → ℝ)
  let P (p : (M.Index → ℝ) × (M.Index → ℝ)) :=
    ((⟨p.1⟩ : M.Point ℝ)*(⟨p.2⟩ : M.Point ℝ)).coord
  let F (p : V) := (⟨p.1⟩* (M.horizontalParameterPoint p.2)⁻¹ : M.Point ℝ).coord
  have hP : ContDiff ℝ ∞ P := contDiff_pi.mpr M.contDiff_productCoord
  have hPair : ContDiff ℝ ∞ (fun p : V => (p.1,-(M.horizontalParameterPoint p.2).coord)) :=
    contDiff_fst.prodMk ((M.horizontalParameterPoint_contDiff.comp contDiff_snd).neg)
  have hF : ContDiff ℝ ∞ F := hP.comp hPair
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall (0 : V) D)
    (isCompact_closedBall (0 : V) D)
  refine ⟨K,?_⟩
  intro w l Lw Ll Nw Nl hw hl hNw hNl hs y hy
  let f (u : Fin 2 → ℝ) := M.horizontalParameterIntegrand w l y u
  let U (u : Fin 2 → ℝ) := F (y.coord,u)
  have hNear (u v : Fin 2 → ℝ) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) : ‖U u-U v‖ ≤ (K : ℝ)*‖u-v‖ := by
    have hBall (z : Fin 2 → ℝ) (hz : ‖z‖ ≤ B) : (y.coord,z) ∈ Metric.closedBall (0 : V) D := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le (hy.trans (le_max_left _ _)) (hz.trans (le_max_right _ _))
    have h := hK.dist_le_mul (y.coord,u) (hBall u hu) (y.coord,v) (hBall v hv)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at h
    exact h
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  change ‖w u*l (U u)-w v*l (U v)‖ ≤ ((Nl*Lw+Nw*Ll*K : ℝ≥0) : ℝ)*‖u-v‖
  push_cast
  have hAway (x z : Fin 2 → ℝ) (hz : B < ‖z‖) :
      ‖w x*l (U x)-w z*l (U z)‖ ≤ (Nl : ℝ)*Lw*‖x-z‖ := by
    rw [hs z hz,zero_mul,sub_zero,norm_mul,← sub_zero (w x),← hs z hz]
    exact (mul_le_mul (hw.norm_sub_le x z) (hNl _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  by_cases hu : ‖u‖ ≤ B
  · by_cases hv : ‖v‖ ≤ B
    · rw [show w u*l (U u)-w v*l (U v) =
          (w u-w v)*l (U u)+w v*(l (U u)-l (U v)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have hw' := mul_le_mul (hw.norm_sub_le u v) (hNl (U u)) (norm_nonneg _) (by positivity)
      have hl' := (hl.norm_sub_le (U u) (U v)).trans (mul_le_mul_of_nonneg_left (hNear u v hu hv) Ll.property)
      have hL := mul_le_mul (hNw v) hl' (norm_nonneg _) Nw.property
      exact (add_le_add hw' hL).trans_eq (by ring)
    · exact (hAway u v (lt_of_not_ge hv)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · rw [norm_sub_rev,norm_sub_rev u v]
    exact (hAway v u (lt_of_not_ge hu)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))

variable [M.AxisLaws]

theorem horizontalParameterPoint_scaled (t : ℝ) (z : Fin 2 → ℤ) :
    M.scaledRealPoint t (M.horizontalParameterPoint z) =
      M.horizontalParameterPoint (fun i => (z i : ℝ)/t) := by
  rw [horizontalParameterPoint,horizontalPoint,map_mul,scaledRealPoint,MonoidHom.comp_apply,
    MonoidHom.comp_apply,M.coefficientHom_yAxis,M.coefficientHom_xAxis]
  change M.dilate t⁻¹ (M.yAxis (z 0 : ℝ))*M.dilate t⁻¹ (M.xAxis (z 1 : ℝ)) = _
  rw [xAxis,yAxis,M.dilate_coordinateAxis,M.dilate_coordinateAxis]
  · simp [horizontalParameterPoint,horizontalPoint,xAxis,yAxis,div_eq_mul_inv,mul_comm]
  · exact M.xWeight
  · exact M.yWeight

def horizontalParameterPeriodic {r : ℕ} (v : M.Point (ZMod r) → ℂ)
    (g : M.Point ℤ) (b : Fin 2 → Fin r) : ℂ :=
  v (M.reduceIntegerPoint r g*(M.horizontalParameterPoint (fun i => ((b i).val : ZMod r)))⁻¹)

theorem horizontalParameterPeriodic_residue {r : ℕ} (hr : 0 < r)
    (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ) (z : Fin 2 → ℤ) :
    M.horizontalParameterPeriodic v g (fun i => residueDigit r hr (z i)) =
      v (M.reduceIntegerPoint r (g*(M.horizontalParameterPoint z)⁻¹)) := by
  rw [horizontalParameterPeriodic,map_mul,map_inv]
  have h (i : Fin 2) : ((residueDigit r hr (z i)).val : ZMod r) = (z i : ZMod r) := by
    rw [← Int.cast_natCast,residueDigit_cast,ZMod.intCast_mod]
  simp only [horizontalParameterPoint,horizontalPoint,h,reduceIntegerPoint,map_mul,
    M.coefficientHom_yAxis,M.coefficientHom_xAxis]
  rfl

def sampledHorizontalPairRaw {r : ℕ} (t B : ℝ) (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ)
    (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ) : ℂ :=
  ((t : ℂ)^2)⁻¹ * ∑ z ∈ wordBox 2 t B,
    w (fun i => (z i : ℝ)/t) *
      M.sampledProfile t l (fun a => v (M.reduceIntegerPoint r ⟨a⟩))
        (g*(M.horizontalParameterPoint z)⁻¹).coord

def horizontalPairLift {r : ℕ} (t : ℝ) (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ)
    (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ) : ℂ :=
  ((t : ℂ)^M.homogeneousDimension)⁻¹ *
    ((∫ u, M.horizontalParameterIntegrand w l (M.scaledRealPoint t g) u) *
      (((r : ℂ)^2)⁻¹ * ∑ b : Fin 2 → Fin r, M.horizontalParameterPeriodic v g b))

def sampledHorizontalPair {r : ℕ} (ψ : ℝ → ℝ) (B t : ℝ) (l : (M.Index → ℝ) → ℂ)
    (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ) : ℂ :=
  ((sampledHorizontalMass ψ B t : ℂ)^2)⁻¹ * ∑ z ∈ wordBox 2 t B,
    (∏ i : Fin 2, (ψ ((z i : ℝ)/t) : ℂ)) *
      M.sampledProfile t l (fun a => v (M.reduceIntegerPoint r ⟨a⟩))
        (g*(M.horizontalParameterPoint z)⁻¹).coord

set_option maxHeartbeats 1100000 in
theorem sampledHorizontalPairRaw_eq_mass_mul {r : ℕ} (ψ : ℝ → ℝ) {B t : ℝ} (ht : t ≠ 0)
    (hψ : (∫ x, ψ x) ≠ 0) (hSample : sampledHorizontalMass ψ B t ≠ 0)
    (l : (M.Index → ℝ) → ℂ) (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ) :
    M.sampledHorizontalPairRaw t B (horizontalWeight ψ 2) l v g =
      ((sampledHorizontalMass ψ B t : ℂ)/((t : ℂ)*(↑(∫ x, ψ x) : ℂ)))^2 *
        M.sampledHorizontalPair ψ B t l v g := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hψ' : (↑(∫ x, ψ x) : ℂ) ≠ 0 := by exact_mod_cast hψ
  have hSample' : (sampledHorizontalMass ψ B t : ℂ) ≠ 0 := by exact_mod_cast hSample
  let D (z : Fin 2 → ℤ) := M.sampledProfile t l (fun a => v (M.reduceIntegerPoint r ⟨a⟩))
      (g*(M.horizontalParameterPoint z)⁻¹).coord
  let W (z : Fin 2 → ℤ) := ∏ i : Fin 2, (ψ ((z i : ℝ)/t) : ℂ)
  let A : ℂ := Complex.ofReal (∫ x : ℝ, ψ x)
  let C : ℂ := ∑ z ∈ wordBox 2 t B, W z*D z
  have hWeight (z : Fin 2 → ℤ) : horizontalWeight ψ 2 (fun i => (z i : ℝ)/t) = W z/A^2 := by
    simp only [horizontalWeight,W,A,Complex.ofReal_div,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  unfold sampledHorizontalPairRaw sampledHorizontalPair
  simp_rw [hWeight,div_mul_eq_mul_div,← sum_div]
  let B' := (sampledHorizontalMass ψ B t : ℂ)^2
  have hB' : B' ≠ 0 := pow_ne_zero _ hSample'
  change ((t : ℂ)^2)⁻¹*(C/A^2) = ((sampledHorizontalMass ψ B t : ℂ)/((t : ℂ)*A))^2*(B'⁻¹*C)
  simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev]
  change _ = B'*(_*_)*(B'⁻¹*C)
  calc
    _ = (B'*B'⁻¹)*(((t : ℂ)^2)⁻¹*(C*(A^2)⁻¹)) := by rw [mul_inv_cancel₀ hB',one_mul]
    _ = _ := by ring

set_option maxHeartbeats 1100000 in
theorem sampledHorizontalPair_point_bound {r : ℕ} (ψ : ℝ → ℝ) {B t : ℝ} (ht : 0 < t)
    (hψ : ∀ x, 0 ≤ ψ x) (hSample : 0 < sampledHorizontalMass ψ B t)
    (l : (M.Index → ℝ) → ℂ) (v : M.Point (ZMod r) → ℂ) {L V : ℝ}
    (hL : ∀ a, ‖l a‖ ≤ L) (hV : ∀ a, ‖v a‖ ≤ V) (g : M.Point ℤ) :
    ‖M.sampledHorizontalPair ψ B t l v g‖ ≤ (t^M.homogeneousDimension)⁻¹*L*V := by
  let A := sampledHorizontalMass ψ B t
  have hL₀ : 0 ≤ L := (norm_nonneg (l 0)).trans (hL 0)
  let P (z : Fin 2 → ℤ) := ∏ i : Fin 2, ψ ((z i : ℝ)/t)
  have hP (z) : 0 ≤ P z := prod_nonneg fun i _ => hψ _
  have hN (x : M.Index → ℤ) :
      ‖M.sampledProfile t l (fun a => v (M.reduceIntegerPoint r ⟨a⟩)) x‖ ≤
        (t^M.homogeneousDimension)⁻¹*L*V := by
    rw [sampledProfile,norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hL _) (by positivity)) (hV _)
      (norm_nonneg _) (by positivity)
  have hMass : ∑ z ∈ wordBox 2 t B, P z = A^2 := by
    dsimp only [P,A,wordBox,sampledHorizontalMass]
    rw [← prod_univ_sum (fun _ : Fin 2 => Icc (-⌊B*t⌋) ⌊B*t⌋)
      (fun (_ : Fin 2) (z : ℤ) => ψ ((z : ℝ)/t)),prod_const,card_univ,Fintype.card_fin]
  have hRow (z : Fin 2 → ℤ) :
      ‖(∏ i : Fin 2, (ψ ((z i : ℝ)/t) : ℂ)) *
        M.sampledProfile t l (fun a => v (M.reduceIntegerPoint r ⟨a⟩))
          (g*(M.horizontalParameterPoint z)⁻¹).coord‖ ≤ P z*((t^M.homogeneousDimension)⁻¹*L*V) := by
    rw [norm_mul,← Complex.ofReal_prod,Complex.norm_real,Real.norm_of_nonneg (hP z)]
    exact mul_le_mul_of_nonneg_left (hN _) (hP z)
  rw [sampledHorizontalPair,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hSample.le]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun z _ => hRow z))
    (inv_nonneg.mpr (pow_nonneg hSample.le _))).trans_eq ?_
  rw [← sum_mul,hMass,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hSample.ne'),one_mul]

set_option maxHeartbeats 1200000 in
/-- The unrenormalized horizontal pair has the same pointwise Riemann error
as a residue-class sum in its two independent parameters. -/
theorem sampledHorizontalPairRaw_error {B R : ℝ} (hB : 0 ≤ B) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∀ (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ)
      (Lw Ll Nw Nl N : ℝ≥0), LipschitzWith Lw w → LipschitzWith Ll l →
      (∀ u, ‖w u‖ ≤ Nw) → (∀ x, ‖l x‖ ≤ Nl) → (∀ u, B < ‖u‖ → w u = 0) →
      ∀ {r : ℕ}, 0 < r → ∀ (v : M.Point (ZMod r) → ℂ), (∀ a, ‖v a‖ ≤ N) →
      ∀ {t : ℝ}, 1 ≤ t → (r : ℝ) ≤ t → ∀ g : M.Point ℤ, ‖(M.scaledRealPoint t g).coord‖ ≤ R →
        ‖M.sampledHorizontalPairRaw t B w l v g-M.horizontalPairLift t w l v g‖ ≤
          (t^M.homogeneousDimension)⁻¹*N*((Nl*Lw+Nw*Ll*K : ℝ≥0) : ℝ)*(r/t)*(2*(B+1))^2 := by
  letI := M.finiteIndex
  obtain ⟨K,hK⟩ := M.horizontalParameterIntegrand_lipschitz R B
  refine ⟨K,?_⟩
  intro w l Lw Ll Nw Nl N hw hl hNw hNl hs r hr v hv t ht hrt g hg
  let y := M.scaledRealPoint t g
  let F := M.horizontalParameterIntegrand w l y
  let χ := M.horizontalParameterPeriodic v g
  have hS (u : Fin 2 → ℝ) (hu : ∃ i, B < |u i|) : F u = 0 := by
    obtain ⟨i,hi⟩ := hu
    exact mul_eq_zero_of_left (hs u (hi.trans_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i))) _
  have hF := hK w l Lw Ll Nw Nl hw hl hNw hNl hs y hg
  have hχ (u) : ‖χ u‖ ≤ N := hv _
  have hE := parameterResidueSum_error hr ht hrt hB hF hS χ hχ
  let D := ((t : ℂ)^M.homogeneousDimension)⁻¹
  have hEq : M.sampledHorizontalPairRaw t B w l v g = D *
      (((t : ℂ)^2)⁻¹ * ∑ z ∈ wordBox 2 t B,
        χ (fun i => residueDigit r hr (z i))*F (fun i => (z i : ℝ)/t)) := by
    rw [sampledHorizontalPairRaw,← mul_assoc D,mul_comm D,mul_sum,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [sampledProfile,F,horizontalParameterIntegrand,χ,y]
    let a := g*(M.horizontalParameterPoint z)⁻¹
    have hCoord : meshNode (M.profileSpacing t) 0 a.coord =
        (M.scaledRealPoint t g*(M.horizontalParameterPoint (fun i => (z i : ℝ)/t))⁻¹).coord := by
      rw [← M.scaledRealPoint_coord t a]
      dsimp only [a]
      rw [map_mul,map_inv,M.horizontalParameterPoint_scaled]
    change _ * (w _ * (D*l (meshNode (M.profileSpacing t) 0 a.coord) * v (M.reduceIntegerPoint r a))) = _
    rw [hCoord,M.horizontalParameterPeriodic_residue hr v g z]
    ring
  rw [hEq,horizontalPairLift,← mul_sub,norm_mul]
  have hD : ‖D‖ = (t^M.homogeneousDimension)⁻¹ := by
    dsimp only [D]
    rw [norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ t)]
  rw [hD]
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by ring)

theorem horizontalParameterIntegrand_output_support {B R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ T ≥ 1, ∀ (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ),
      (∀ u, B < ‖u‖ → w u = 0) → (∀ x, R < ‖x‖ → l x = 0) →
      ∀ (y : M.Point ℝ), T < ‖y.coord‖ → ∀ u, M.horizontalParameterIntegrand w l y u = 0 := by
  letI := M.finiteIndex
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) B).exists_bound_of_continuousOn
    M.horizontalParameterPoint_contDiff.continuous.continuousOn
  let S := max 1 D
  let T := max 1 ((M.gaugeConstant*(R+S))^d)
  refine ⟨T,le_max_left _ _,?_⟩
  intro w l hw hl y hy u
  by_cases hu : B < ‖u‖
  · exact mul_eq_zero_of_left (hw u hu) _
  · let a := M.horizontalParameterPoint u
    have ha : ‖a.coord‖ ≤ S :=
      (hD u (mem_closedBall_zero_iff.mpr (le_of_not_gt hu))).trans (le_max_right _ _)
    have hOut : R < ‖(y*a⁻¹).coord‖ := by
      by_contra! hClose
      have hG₁ := M.gauge_le_of_coord_norm hR (y*a⁻¹) hClose
      have hG₂ := M.gauge_le_of_coord_norm (le_max_left 1 D) a ha
      have hG₃ := M.gauge_mul (y*a⁻¹) a
      rw [inv_mul_cancel_right] at hG₃
      have hG : 1 ≤ M.gaugeConstant*(R+S) :=
        one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant (by linarith [le_max_left 1 D])
      have hBound := M.coordNorm_le_of_gauge hG y
        (hG₃.trans (mul_le_mul_of_nonneg_left (add_le_add hG₁ hG₂) (zero_le_one.trans M.one_le_gaugeConstant)))
      exact hy.not_ge (hBound.trans (le_max_right _ _))
    exact mul_eq_zero_of_right _ (hl _ hOut)

theorem sampledHorizontalPairRaw_eq_zero {r : ℕ} (B t : ℝ) (w : (Fin 2 → ℝ) → ℂ)
    (l : (M.Index → ℝ) → ℂ) (v : M.Point (ZMod r) → ℂ) (g : M.Point ℤ)
    (hF : ∀ u, M.horizontalParameterIntegrand w l (M.scaledRealPoint t g) u = 0) :
    M.sampledHorizontalPairRaw t B w l v g = 0 := by
  rw [sampledHorizontalPairRaw]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro a _
  let b : M.Point ℤ := g*(M.horizontalParameterPoint a)⁻¹
  let y := M.scaledRealPoint t g
  have hCoord : meshNode (M.profileSpacing t) 0 b.coord =
      (y*(M.horizontalParameterPoint (fun i => (a i : ℝ)/t))⁻¹).coord := by
    rw [← M.scaledRealPoint_coord t b]
    dsimp only [b,y]
    rw [map_mul,map_inv,M.horizontalParameterPoint_scaled]
  change w _ * M.sampledProfile t l (fun a => v (M.reduceIntegerPoint r ⟨a⟩)) b.coord = 0
  rw [sampledProfile,hCoord]
  have hF' := hF (fun i => (a i : ℝ)/t)
  dsimp only [horizontalParameterIntegrand] at hF'
  calc
    _ = ((t : ℂ)^M.homogeneousDimension)⁻¹ *
        (w (fun i => (a i : ℝ)/t)*l (y*(M.horizontalParameterPoint (fun i => (a i : ℝ)/t))⁻¹).coord) *
        v (M.reduceIntegerPoint r b) := by ring
    _ = 0 := by rw [hF',mul_zero,zero_mul]

set_option maxHeartbeats 1500000 in
theorem sampledHorizontalPairRaw_l1 {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ K : ℝ≥0, ∃ C ≥ 0, ∀ (w : (Fin 2 → ℝ) → ℂ) (l : (M.Index → ℝ) → ℂ)
      (Lw Ll Nw Nl N : ℝ≥0), LipschitzWith Lw w → LipschitzWith Ll l →
      (∀ u, ‖w u‖ ≤ Nw) → (∀ x, ‖l x‖ ≤ Nl) → (∀ u, B < ‖u‖ → w u = 0) →
      (∀ x, R < ‖x‖ → l x = 0) →
      ∀ {r : ℕ}, 0 < r → ∀ (v : M.Point (ZMod r) → ℂ), (∀ a, ‖v a‖ ≤ N) →
      ∀ {t : ℝ}, 1 ≤ t → (r : ℝ) ≤ t →
        let E (z : M.Index → ℤ) := ‖M.sampledHorizontalPairRaw t B w l v ⟨z⟩-M.horizontalPairLift t w l v ⟨z⟩‖
        Summable E ∧ (∑' z, E z) ≤ C*N*((Nl*Lw+Nw*Ll*K : ℝ≥0) : ℝ)*r/t := by
  letI := M.finiteIndex
  obtain ⟨T,hT,hOut⟩ := M.horizontalParameterIntegrand_output_support (B := B) hR
  obtain ⟨K,hK⟩ := M.sampledHorizontalPairRaw_error (R := T) hB
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  let A := (2*T+1)^Fintype.card M.Index
  let C := A*(2*(B+1))^2
  refine ⟨K,C,by positivity,?_⟩
  intro w l Lw Ll Nw Nl N hw hl hNw hNl hsw hsl r hr v hv t ht hrt E
  have ht₀ := zero_lt_one.trans_le ht
  let W := (N : ℝ)*((Nl*Lw+Nw*Ll*K : ℝ≥0) : ℝ)*(r/t)*(2*(B+1))^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hErr (z) (hz : z ∈ M.profileGrid T t) : E z ≤ (t^M.homogeneousDimension)⁻¹*W := by
    have hU : ‖(M.scaledRealPoint t ⟨z⟩).coord‖ ≤ T := by
      rw [M.scaledRealPoint_coord]
      exact (M.mem_profileGrid hT₀ ht₀ z).mp hz
    exact (hK w l Lw Ll Nw Nl N hw hl hNw hNl hsw hr v hv ht hrt ⟨z⟩ hU).trans_eq (by dsimp [W]; ring)
  have hZero (z) (hz : z ∉ M.profileGrid T t) : E z = 0 := by
    let y := M.scaledRealPoint t ⟨z⟩
    have hY : T < ‖y.coord‖ := by
      rw [M.scaledRealPoint_coord]
      exact lt_of_not_ge fun h => hz ((M.mem_profileGrid hT₀ ht₀ z).mpr h)
    have hF := hOut w l hsw hsl y hY
    have hRaw := M.sampledHorizontalPairRaw_eq_zero B t w l v ⟨z⟩ hF
    dsimp only [E,horizontalPairLift]
    dsimp only [y] at hF
    simp only [hF,hRaw,integral_zero,zero_mul,mul_zero,sub_zero,norm_zero]
  refine ⟨summable_of_ne_finset_zero hZero,?_⟩
  rw [tsum_eq_sum hZero]
  refine (sum_le_sum hErr).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (A*t^M.homogeneousDimension)*((t^M.homogeneousDimension)⁻¹*W) :=
      mul_le_mul_of_nonneg_right (M.card_profileGrid_le hT₀ ht) (by positivity)
    _ = _ := by dsimp only [W,C]; field_simp <;> ring

set_option maxHeartbeats 1800000 in
/-- The normalized horizontal convolution differs from its real and finite
product by an `ℓ¹` error of order `r/t` for each periodic summand. -/
theorem sampledHorizontal {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hsψ : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ (l : (M.Index → ℝ) → ℂ) (L Nl N : ℝ≥0), LipschitzWith L l →
      (∀ x, ‖l x‖ ≤ Nl) → (∀ x, R < ‖x‖ → l x = 0) →
      ∀ {r : ℕ}, 0 < r → ∀ (v : M.Point (ZMod r) → ℂ), (∀ a, ‖v a‖ ≤ N) →
      ∀ {t : ℝ}, 1 ≤ t → (r : ℝ) ≤ t →
        let E (z : M.Index → ℤ) := ‖M.sampledHorizontalPair ψ B t l v ⟨z⟩-
          M.horizontalPairLift t (horizontalWeight ψ 2) l v ⟨z⟩‖
        Summable E ∧ (∑' z, E z) ≤ C*N*((Nl+L : ℝ≥0) : ℝ)*r/t := by
  letI := M.finiteIndex
  let w := horizontalWeight ψ 2
  have hCpt : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall 0 B) (fun x hx =>
    hsψ x (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)))
  have hInt := realHorizontalMass_pos ψ hd.continuous hCpt hψ h0
  have hSupp (u : Fin 2 → ℝ) (hu : B < ‖u‖) : w u = 0 := by
    apply horizontalWeight_supported hsψ
    by_contra! h
    exact hu.not_ge ((pi_norm_le_iff_of_nonneg hB).mpr fun i => h i)
  obtain ⟨Lw,hw⟩ := horizontalWeight_lipschitz hd hsψ 2
  obtain ⟨D,hD,hMass⟩ := horizontalWeight_sampledMass hB hd hsψ hInt.ne' 2
  obtain ⟨Nw,hNw,hN⟩ := exists_wordDerivativeBound 1 (horizontalWeight_contDiff ψ hd 2)
    (horizontalWeight_supported hsψ)
  let Nw' : ℝ≥0 := ⟨Nw,zero_le_one.trans hNw⟩
  obtain ⟨T,hT,hOut⟩ := M.horizontalParameterIntegrand_output_support (B := B) hR
  obtain ⟨K,A,hA,hRaw⟩ := M.sampledHorizontalPairRaw_l1 hB hR
  let N₀ := (2*T+1)^Fintype.card M.Index
  let K₀ := max (Lw : ℝ) ((Nw' : ℝ)*(K : ℝ))
  have hK₀ : 0 ≤ K₀ := Lw.property.trans (le_max_left _ _)
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  let C := N₀*D+A*K₀
  refine ⟨C,by positivity,?_⟩
  intro l L Nl N hl hNl hSl r hr v hv t ht hrt E
  have ht₀ := zero_lt_one.trans_le ht
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hSample := sampledHorizontalMass_pos ψ hB ht₀.le hψ h0
  let b := ((sampledHorizontalMass ψ B t : ℂ)/((t : ℂ)*(↑(∫ x, ψ x) : ℂ)))^2
  have hb : b ≠ 0 := pow_ne_zero _ (div_ne_zero (by exact_mod_cast hSample.ne')
    (mul_ne_zero (by exact_mod_cast ht₀.ne') (by exact_mod_cast hInt.ne')))
  have hMass' : ‖1-b‖ ≤ D/t := by
    have h := hMass ht
    rwa [horizontalWord_sampledMass_eq] at h
  let P (z : M.Index → ℤ) := M.sampledHorizontalPair ψ B t l v ⟨z⟩
  let U (z : M.Index → ℤ) := M.sampledHorizontalPairRaw t B w l v ⟨z⟩
  let V (z : M.Index → ℤ) := M.horizontalPairLift t w l v ⟨z⟩
  have hEq (z) : U z = b*P z := M.sampledHorizontalPairRaw_eq_mass_mul ψ ht₀.ne' hInt.ne' hSample.ne' l v _
  have hF (z) (hz : z ∉ M.profileGrid T t) : U z = 0 := by
    apply M.sampledHorizontalPairRaw_eq_zero
    have hy : T < ‖(M.scaledRealPoint t ⟨z⟩).coord‖ := by
      rw [M.scaledRealPoint_coord]
      exact lt_of_not_ge fun h => hz ((M.mem_profileGrid hT₀ ht₀ z).mpr h)
    exact hOut w l hSupp hSl _ hy
  let G (z : M.Index → ℤ) := ‖P z-U z‖
  have hDel (z) : G z = ‖1-b‖*‖P z‖ := by
    dsimp only [G]
    rw [hEq,show P z-b*P z = (1-b)*P z by ring,norm_mul]
  have hZero (z) (hz : z ∉ M.profileGrid T t) : G z = 0 := by
    have he : b*P z = 0 := (hEq z).symm.trans (hF z hz)
    simp [G,(mul_eq_zero.mp he).resolve_left hb,hF z hz]
  have hG (z) : G z ≤ (t^M.homogeneousDimension)⁻¹*(D/t*Nl*N) := by
    rw [hDel]
    exact (mul_le_mul hMass' (M.sampledHorizontalPair_point_bound ψ ht₀ hψ hSample l v hNl hv _)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hGS : Summable G := summable_of_ne_finset_zero hZero
  have hGS' : (∑' z, G z) ≤ N₀*D*Nl*N/t := by
    rw [tsum_eq_sum hZero]
    refine (sum_le_sum fun z _ => hG z).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (M.card_profileGrid_le hT₀ ht) (by positivity)).trans_eq ?_
    field_simp <;> ring
  obtain ⟨hUS,hUB⟩ := hRaw w l Lw L Nw' Nl N hw hl (hN.norm_le) hNl hSupp hSl hr v hv ht hrt
  have hDom (z) : E z ≤ G z+‖U z-V z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hE : Summable E := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom (hGS.add hUS)
  refine ⟨hE,(hE.tsum_le_tsum hDom (hGS.add hUS)).trans ?_⟩
  rw [hGS.tsum_add hUS]
  let q := (r : ℝ)/t
  let B' := (Nl : ℝ)+L
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hB' : (Nl : ℝ) ≤ B' := le_add_of_nonneg_right L.property
  have h₁ : N₀*D*(Nl : ℝ)*N/t ≤ N₀*D*(N : ℝ)*q*B' := by
    have hR' : (1 : ℝ)/t ≤ q := div_le_div_of_nonneg_right hr₁ ht₀.le
    calc
      _ = (N₀*D*(N : ℝ))*((1 : ℝ)/t*Nl) := by ring
      _ ≤ (N₀*D*(N : ℝ))*(q*B') := mul_le_mul_of_nonneg_left
        (mul_le_mul hR' hB' Nl.property hq) (by positivity)
      _ = _ := by ring
  have h₂ : ((Nl*Lw+Nw'*L*K : ℝ≥0) : ℝ) ≤ K₀*B' := by
    push_cast
    calc
      _ = (Nl : ℝ)*Lw+(L : ℝ)*((Nw' : ℝ)*(K : ℝ)) := by ring
      _ ≤ (Nl : ℝ)*K₀+(L : ℝ)*K₀ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) Nl.property)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) L.property)
      _ = _ := by dsimp only [B']; ring
  calc
    _ ≤ (N₀*D*(Nl : ℝ)*N/t) + A*N*((Nl*Lw+Nw'*L*K : ℝ≥0) : ℝ)*r/t := add_le_add hGS' hUB
    _ ≤ (N₀*D*(N : ℝ)*q*B') + A*N*q*(K₀*B') := by
      apply add_le_add h₁
      have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A*(N : ℝ)*q by positivity)
      convert h using 1 <;> dsimp only [q] <;> ring
    _ = _ := by dsimp only [q,B',C]; push_cast; ring

set_option maxHeartbeats 1100000 in
theorem sampledHorizontal_list {B R : ℝ} (hB : 0 ≤ B) (hR : 1 ≤ R)
    (ψ : ℝ → ℝ) (hd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    (hsψ : ∀ x, B < |x| → ψ x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {J : Type} [Fintype J] (r : J → ℕ) {P : ℕ},
      (∀ j, 0 < r j ∧ r j ≤ P) →
      ∀ (l : (M.Index → ℝ) → ℂ) (L Nl N : ℝ≥0), LipschitzWith L l →
      (∀ x, ‖l x‖ ≤ Nl) → (∀ x, R < ‖x‖ → l x = 0) →
      ∀ (v : ∀ j, M.Point (ZMod (r j)) → ℂ), (∀ j a, ‖v j a‖ ≤ N) →
      ∀ {t : ℝ}, 1 ≤ t → (P : ℝ) ≤ t →
        let E (z : M.Index → ℤ) := ‖∑ j, (M.sampledHorizontalPair ψ B t l (v j) ⟨z⟩-
          M.horizontalPairLift t (horizontalWeight ψ 2) l (v j) ⟨z⟩)‖
        Summable E ∧ (∑' z, E z) ≤ (Fintype.card J : ℝ)*C*N*((Nl+L : ℝ≥0) : ℝ)*P/t := by
  letI := M.finiteIndex
  obtain ⟨C,hC,hPair⟩ := M.sampledHorizontal hB hR ψ hd hψ h0 hsψ
  refine ⟨C,hC,?_⟩
  intro J hJ r P hr l L Nl N hl hNl hs v hv t ht hPt E
  let W (j : J) (z : M.Index → ℤ) :=
    M.sampledHorizontalPair ψ B t l (v j) ⟨z⟩-M.horizontalPairLift t (horizontalWeight ψ 2) l (v j) ⟨z⟩
  let K := C*N*((Nl+L : ℝ≥0) : ℝ)
  have hA (j : J) : Summable (fun z => ‖W j z‖) ∧ (∑' z, ‖W j z‖) ≤ K*P/t := by
    have hj : (r j : ℝ) ≤ P := by exact_mod_cast (hr j).2
    obtain ⟨hS,hBnd⟩ := hPair l L Nl N hl hNl hs (hr j).1 (v j) (hv j) ht (hj.trans hPt)
    exact ⟨hS,hBnd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity))⟩
  have hSum : Summable (fun z => ∑ j, ‖W j z‖) := summable_sum fun j _ => (hA j).1
  have hDom (z) : E z ≤ ∑ j, ‖W j z‖ := norm_sum_le _ _
  have hE : Summable E := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom hSum
  refine ⟨hE,(hE.tsum_le_tsum hDom hSum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun j _ => (hA j).1)]
  refine (sum_le_sum fun j _ => (hA j).2).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  dsimp [K]
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

/-- A commuting orthogonal projection appears only once in every positive power
of the projected normal operator. -/
theorem projectedNormalPower {A : Type*} [Monoid A] [StarMul A] (U P : A)
    (hP : star P = P) (hIdem : P*P = P) (hU : Commute P U) (hAdj : Commute P (star U))
    {m : ℕ} (hm : m ≠ 0) : (star (U*P)*(U*P))^m = (star U*U)^m*P := by
  have hComm := hAdj.mul_right hU
  have hProd : star (U*P)*(U*P) = (star U*U)*P := by
    calc
      _ = (P*(star U*U))*P := by simp only [star_mul,hP,mul_assoc]
      _ = _ := by rw [hComm.eq,mul_assoc,hIdem]
  have hPow (n : ℕ) : P^(n+1) = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,hIdem]
  rw [hProd,hComm.symm.mul_pow]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [hPow]

theorem finiteLeftSampleOperator_mul {G : Type*} [Group G] [Fintype G]
    (c : ℝ) (k l : G → ℂ) : finiteLeftSampleOperator c k*finiteLeftSampleOperator c l =
      finiteLeftSampleOperator c (finiteSampleConvolution c k l) := by
  apply LinearMap.ext
  intro f
  ext x
  change finiteLeftSampleOperator c k (finiteLeftSampleOperator c l f) x =
    finiteLeftSampleOperator c (finiteSampleConvolution c k l) f x
  rw [finiteLeftSampleOperator_apply,finiteLeftSampleOperator_apply]
  have hF : (⇑(finiteLeftSampleOperator c l f) : G → ℂ) = finiteLeftSample c l f :=
    funext fun y => finiteLeftSampleOperator_apply c l f y
  rw [hF,finiteLeftSample_comp]

def finiteEuclideanOperatorNorm {G : Type*} [Fintype G]
    (U : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G) : ℝ :=
  ‖U.toContinuousLinearMap‖

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable {r : ℕ} [NeZero r]

def finiteOrderProjectionOperator (q : ℕ) :
    letI := M.periodFintype (r := r)
    EuclideanSpace ℂ (M.Point (ZMod r)) →ₗ[ℂ] EuclideanSpace ℂ (M.Point (ZMod r)) :=
  letI := M.periodFintype (r := r)
  finiteLeftSampleOperator ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) (M.orderDelta q)

theorem orderDelta_sampleAdjoint (q : ℕ) : sampleAdjoint (M.orderDelta (r := r) q) = M.orderDelta q := by
  letI := M.finiteIndex
  funext g
  have hInv : (g⁻¹ : M.Point (ZMod r)).coord = -g.coord := rfl
  simp only [sampleAdjoint,orderDelta,orderKernel,hInv,coordinateCharacter_neg,star_sum,star_star]

theorem finiteOrderProjection_star (q : ℕ) :
    letI := M.periodFintype (r := r)
    star (M.finiteOrderProjectionOperator (r := r) q) = M.finiteOrderProjectionOperator q := by
  letI := M.periodFintype (r := r)
  rw [LinearMap.star_eq_adjoint,finiteOrderProjectionOperator,finiteLeftSampleOperator_adjoint,
    M.orderDelta_sampleAdjoint]

theorem finiteOrderProjection_idempotent (q : ℕ) (hq : q ∣ r) :
    letI := M.periodFintype (r := r)
    M.finiteOrderProjectionOperator (r := r) q*M.finiteOrderProjectionOperator q =
      M.finiteOrderProjectionOperator q := by
  letI := M.periodFintype (r := r)
  unfold finiteOrderProjectionOperator
  rw [finiteLeftSampleOperator_mul]
  congr 1
  funext x
  rw [M.orderDelta_convolution q q hq,if_pos rfl]

theorem finiteOrderProjection_commuteSample (q : ℕ) (hq : q ∣ r) (c : ℝ) (k : M.Point (ZMod r) → ℂ) :
    letI := M.periodFintype (r := r)
    Commute (M.finiteOrderProjectionOperator q) (finiteLeftSampleOperator c k) := by
  letI := M.periodFintype (r := r)
  unfold finiteLeftSampleOperator
  apply Commute.sum_right
  intro a _
  apply Commute.smul_right
  show M.finiteOrderProjectionOperator q*leftSampleTranslation a =
    leftSampleTranslation a*M.finiteOrderProjectionOperator q
  apply LinearMap.ext
  intro f
  ext x
  change M.finiteOrderProjectionOperator q (leftSampleTranslation a f) x =
    M.finiteOrderProjectionOperator q f (a*x)
  rw [finiteOrderProjectionOperator,finiteLeftSampleOperator_apply,finiteLeftSampleOperator_apply,
    M.orderProjection_sample q hq,M.orderProjection_sample q hq]
  exact (M.orderSpaceInvariant q hq a (fun y => f y) x).1

theorem finiteOrderProjection_normalPower (q : ℕ) (hq : q ∣ r)
    (c : ℝ) (k : M.Point (ZMod r) → ℂ) {m : ℕ} (hm : m ≠ 0) :
    letI := M.periodFintype (r := r)
    let P := M.finiteOrderProjectionOperator q
    let U := finiteLeftSampleOperator c k
    (star (U*P)*(U*P))^m = (star U*U)^m*P := by
  letI := M.periodFintype (r := r)
  intro P U
  have hAdj : Commute P (star U) := by
    rw [LinearMap.star_eq_adjoint]
    change Commute P ((finiteLeftSampleOperator c k).adjoint)
    rw [finiteLeftSampleOperator_adjoint]
    exact M.finiteOrderProjection_commuteSample q hq c (sampleAdjoint k)
  exact projectedNormalPower U P (M.finiteOrderProjection_star q)
    (M.finiteOrderProjection_idempotent q hq) (M.finiteOrderProjection_commuteSample q hq c k) hAdj hm

def finiteWordOrderDensity {n : ℕ} (w : List (SignedLetter n)) (q : ℕ) (g : M.Point (ZMod r)) : ℂ :=
  letI := M.finiteIndex
  finiteWordOrderTerm (fun z : Fin n → ZMod r => (M.wordPoint w z).coord) q g.coord

set_option maxHeartbeats 1000000 in
/-- In the finite Fourier expansion, the projection kills every term whose
character order differs from the order of the projection. -/
theorem orderProjection_wordOrderDensity {n : ℕ} (w : List (SignedLetter n)) (q l : ℕ)
    (g : M.Point (ZMod r)) :
    M.orderProjection q (M.finiteWordOrderDensity w l) g =
      if q = l then M.finiteWordOrderDensity w l g else 0 := by
  letI := M.finiteIndex
  let T := univ.filter (fun a : M.Index → ZMod r => addOrderOf a = l)
  let F (z : Fin n → ZMod r) := (M.wordPoint w z).coord
  let c (a : M.Index → ZMod r) := completeWordCharacter F a 0
  let W (a : M.Index → ZMod r) := c a • coordinateModeVector (-a)
  have hChar (a z : M.Index → ZMod r) :
      completeWordCharacter F a z = c a*finiteCoordinateCharacter (-a) z := by
    have he : finiteCoordinateCharacter (-a) z = finiteCoordinateCharacter a (-z) := by
      exact prod_congr rfl fun i _ => by simp only [Pi.neg_apply,neg_mul,mul_neg]
    rw [he]
    simp_rw [c,completeWordCharacter,sub_zero,sub_eq_add_neg,finiteCoordinateCharacter_add,← sum_mul]
    ring
  have hSum : (WithLp.toLp 2 (fun z : M.Index → ZMod r => M.finiteWordOrderDensity w l ⟨z⟩) :
      EuclideanSpace ℂ (M.Index → ZMod r)) = ∑ a ∈ T, W a := by
    ext z
    let ev : EuclideanSpace ℂ (M.Index → ZMod r) →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : M.Index → ZMod r => ℂ) z
    change M.finiteWordOrderDensity w l ⟨z⟩ = ev (∑ a ∈ T, W a)
    rw [map_sum]
    change (∑ a ∈ T, completeWordCharacter F a z) = _
    exact sum_congr rfl fun a _ => hChar a z
  rw [M.orderProjection_coordinates,hSum,coordinateOrderProjection_isProjection,map_sum]
  -- Apply the orthogonal projection in the ambient coordinate space.
  simp_rw [← coordinateOrderProjection_isProjection]
  have hProjection (a : M.Index → ZMod r) (ha : a ∈ T) :
      coordinateOrderProjection q (W a) = if q = l then W a else 0 := by
    dsimp only [W]
    rw [coordinateOrderProjection_isProjection,map_smul]
    simp_rw [← coordinateOrderProjection_isProjection,coordinateOrderProjection_mode]
    have hOrder := (mem_filter.mp ha).2
    by_cases h : q = l <;> simp [h,hOrder,eq_comm,addOrderOf_neg]
  rw [sum_congr rfl hProjection]
  split <;> simp [hSum.symm]

theorem finiteWordOrderDensity_eq_canonical {n q : ℕ} (w : List (SignedLetter n)) (hq : q ∣ r)
    (g : M.Point ℤ) :
    M.finiteWordOrderDensity w q (M.reduceIntegerPoint r g) = M.canonicalWordOrderTerm w q g := by
  letI := M.finiteIndex
  have hq₀ : q ≠ 0 := fun e => by subst q; simpa [NeZero.ne r] using hq
  letI : NeZero q := ⟨hq₀⟩
  have he (i : M.Index) : (reduceCoordinates hq M.Index (fun i => (g.coord i : ZMod r))) i =
      (g.coord i : ZMod q) := by
    change ZMod.castHom hq (ZMod q) (g.coord i : ZMod r) = (g.coord i : ZMod q)
    exact map_intCast _ _
  rw [finiteWordOrderDensity,canonicalWordOrderTerm,dif_neg hq₀]
  rw [finiteWordOrderTerm_reduce hq (fun z : Fin n → ZMod r => (M.wordPoint w z).coord)
    (fun z : Fin n → ZMod q => (M.wordPoint w z).coord) (M.wordPoint_reduceCoordinates hq w)]
  exact congrArg (finiteWordOrderTerm (fun z : Fin n → ZMod q => (M.wordPoint w z).coord) q) (funext he)

theorem reduceIntegerPoint_surjective : Function.Surjective (M.reduceIntegerPoint r) := by
  intro g
  refine ⟨⟨fun i => ((g.coord i).val : ℤ)⟩,?_⟩
  ext i
  change (((g.coord i).val : ℤ) : ZMod r) = g.coord i
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem finiteWordOrderDensity_norm {n q : ℕ} (w : List (SignedLetter n)) (hq : q ∣ r)
    {A : ℝ} (hA : ∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm w q z‖ ≤ A)
    (g : M.Point (ZMod r)) : ‖M.finiteWordOrderDensity w q g‖ ≤ A := by
  obtain ⟨x,rfl⟩ := M.reduceIntegerPoint_surjective (r := r) g
  rw [M.finiteWordOrderDensity_eq_canonical w hq]
  exact hA x

def finiteFullWordDensity {n : ℕ} (w : List (SignedLetter n)) (g : M.Point (ZMod r)) : ℂ :=
  letI := M.finiteIndex
  ((r : ℂ)^n)⁻¹*(r : ℂ)^Fintype.card M.Index *
    finiteFiberCard (fun z : Fin n → ZMod r => (M.wordPoint w z).coord) g.coord

theorem finiteFullWordDensity_by_order {n : ℕ} (w : List (SignedLetter n)) (g : M.Point (ZMod r)) :
    M.finiteFullWordDensity w g = ∑ q ∈ r.divisors, M.finiteWordOrderDensity w q g := by
  letI := M.finiteIndex
  have h := finiteWordDensity_by_order
    (fun z : Fin n → ZMod r => (M.wordPoint w z).coord) g.coord
  rw [Fintype.card_fin] at h
  exact h.symm

theorem orderProjection_finiteFullWordDensity {n q : ℕ} (w : List (SignedLetter n))
    (hq : q ∣ r) (g : M.Point (ZMod r)) :
    M.orderProjection q (M.finiteFullWordDensity w) g = M.finiteWordOrderDensity w q g := by
  letI := M.periodFintype (r := r)
  have hLI : M.orderProjection q (M.finiteFullWordDensity w) g =
      ∑ l ∈ r.divisors, M.orderProjection q (M.finiteWordOrderDensity w l) g := by
    simp only [orderProjection,M.finiteFullWordDensity_by_order,mul_sum]
    congr 1
    exact sum_comm
  rw [hLI]
  simp_rw [M.orderProjection_wordOrderDensity]
  have hq' : q ∈ r.divisors := Nat.mem_divisors.mpr ⟨hq,NeZero.ne r⟩
  simp [hq']

theorem finiteLeftSample_wordDensity {n : ℕ} (w : List (SignedLetter n)) (f : M.Point (ZMod r) → ℂ)
    (x : M.Point (ZMod r)) :
    letI := M.periodFintype (r := r)
    finiteLeftSample ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) (M.finiteFullWordDensity w) f x =
      finiteSignedWordAverage M.xAxis M.yAxis (fun _ : ZMod r => (r : ℂ)⁻¹) w f x := by
  letI := M.finiteIndex
  letI := M.periodFintype (r := r)
  let e : (M.Index → ZMod r) ≃ M.Point (ZMod r) := ⟨Point.mk,Point.coord,fun _ => rfl,fun _ => rfl⟩
  have hCard : Fintype.card (M.Point (ZMod r)) = r^Fintype.card M.Index := by
    rw [← Fintype.card_congr e,Fintype.card_fun,ZMod.card]
  let N : ℂ := (r : ℂ)^Fintype.card M.Index
  have hN : N ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne r)
  let D (g : M.Point (ZMod r)) :=
    (finiteFiberCard (fun z : Fin n → ZMod r => (M.wordPoint w z).coord) g.coord : ℂ)
  have hD (g) : D g = ∑ z : Fin n → ZMod r, if M.wordPoint w z = g then 1 else 0 := by
    dsimp only [D,finiteFiberCard]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun s : Finset (Fin n → ZMod r) => (s.card : ℂ))
    ext z
    simp only [mem_filter,mem_univ,true_and]
    have hEq : (M.wordPoint w z).coord = g.coord ↔ M.wordPoint w z = g :=
      ⟨Point.ext,congrArg Point.coord⟩
    exact hEq
  rw [finiteLeftSample,Complex.ofReal_inv,Complex.ofReal_natCast,hCard,Nat.cast_pow]
  change N⁻¹*(∑ g, ((r : ℂ)^n)⁻¹*N*D g*f (g*x)) = _
  have hP : ∑ g : M.Point (ZMod r), ((r : ℂ)^n)⁻¹*N*D g*f (g*x) =
      N*(((r : ℂ)^n)⁻¹*∑ z : Fin n → ZMod r, f (M.wordPoint w z*x)) := by
    let c := ((r : ℂ)^n)⁻¹*N
    calc
      _ = c * ∑ g : M.Point (ZMod r), ∑ z : Fin n → ZMod r,
          if M.wordPoint w z = g then f (g*x) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [hD,mul_assoc,sum_mul]
        congr 1
        exact sum_congr rfl fun _ _ => by simp [ite_mul]
      _ = _ := by
        rw [sum_comm]
        simp only [sum_ite_eq,mem_univ,if_pos]
        dsimp [c]
        ring
  rw [hP,inv_mul_cancel_left₀ hN,finiteSignedWordAverage,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_const,card_univ,Fintype.card_fin,inv_pow]
  rfl

theorem finiteUniformHorizontalDirect (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) :
    horizontalDirectAverage M.xAxis M.yAxis (fun _ : ZMod r => (r : ℂ)⁻¹) f x =
      (r : ℂ)^(-2 : ℤ)*∑ ab : ZMod r × ZMod r, f (M.horizontalPoint ab.1 ab.2*x) := by
  unfold horizontalDirectAverage finiteSignedWordAverage
  rw [← (finTwoArrowEquiv (ZMod r)).symm.sum_comp]
  rw [← (Equiv.prodComm (ZMod r) (ZMod r)).sum_comp]
  rw [mul_sum]
  refine sum_congr rfl fun ⟨a,b⟩ _ => ?_
  rw [prod_const,card_univ,Fintype.card_fin,inv_pow,_root_.zpow_neg]
  simp [horizontalDirectLetters,signedWordValue,SignedLetter.value,horizontalPoint,finTwoArrowEquiv]

theorem finiteUniformHorizontalInverse (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) :
    horizontalInverseAverage M.xAxis M.yAxis (fun _ : ZMod r => (r : ℂ)⁻¹) f x =
      (r : ℂ)^(-2 : ℤ)*∑ ab : ZMod r × ZMod r, f ((M.horizontalPoint ab.1 ab.2)⁻¹*x) := by
  unfold horizontalInverseAverage finiteSignedWordAverage
  rw [← (finTwoArrowEquiv (ZMod r)).symm.sum_comp]
  rw [← (Equiv.prodComm (ZMod r) (ZMod r)).sum_comp]
  rw [mul_sum]
  refine sum_congr rfl fun ⟨a,b⟩ _ => ?_
  rw [prod_const,card_univ,Fintype.card_fin,inv_pow,_root_.zpow_neg,signedWordValue_invert]
  simp [horizontalDirectLetters,signedWordValue,SignedLetter.value,horizontalPoint,finTwoArrowEquiv]

theorem finiteHorizontalDensity_star (g : M.Point (ZMod r)) :
    star (M.finiteHorizontalDensity g) = M.finiteHorizontalDensity g := by
  unfold finiteHorizontalDensity
  have hReal : (starRingEnd ℂ) ((r : ℂ)^(2 : ℤ)) = (r : ℂ)^(2 : ℤ) := by
    have hPow : ((r : ℂ)^(2 : ℤ)) = (r : ℂ)^(2 : ℕ) := rfl
    rw [hPow,map_pow,map_natCast]
  simp only [Complex.star_def,_root_.zpow_neg,map_mul,map_natCast,map_inv₀,
    hReal,map_sum,apply_ite,map_one,map_zero]

theorem finiteHorizontalAdjointSample (f : M.Point (ZMod r) → ℂ) (x : M.Point (ZMod r)) :
    letI := M.periodFintype (r := r)
    finiteLeftSample ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) (sampleAdjoint M.finiteHorizontalDensity) f x =
      (r : ℂ)^(-2 : ℤ)*∑ ab : ZMod r × ZMod r, f ((M.horizontalPoint ab.1 ab.2)⁻¹*x) := by
  letI := M.periodFintype (r := r)
  unfold finiteLeftSample
  rw [← Equiv.sum_comp (Equiv.inv (M.Point (ZMod r))) (fun a : M.Point (ZMod r) =>
    sampleAdjoint M.finiteHorizontalDensity a*f (a*x))]
  simp only [Function.comp_apply,Equiv.inv_apply,sampleAdjoint,inv_inv,M.finiteHorizontalDensity_star,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  exact M.uniformHorizontalDensity_test (fun a => f (a⁻¹*x))

set_option maxHeartbeats 1200000 in
theorem finiteFullWordDensity_normalPower (m : ℕ) :
    letI := M.periodFintype (r := r)
    let c := (Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹
    let U := finiteLeftSampleOperator c (M.finiteHorizontalDensity (r := r))
    (star U*U)^m = finiteLeftSampleOperator c (M.finiteFullWordDensity (horizontalNormalWord m)) := by
  letI := M.periodFintype (r := r)
  intro c U
  let T := horizontalDirectAverage M.xAxis M.yAxis (fun _ : ZMod r => (r : ℂ)⁻¹)
  let P := horizontalInverseAverage M.xAxis M.yAxis (fun _ : ZMod r => (r : ℂ)⁻¹)
  have hU (f : EuclideanSpace ℂ (M.Point (ZMod r))) : (⇑(U f) : M.Point (ZMod r) → ℂ) = T f := by
    funext x
    dsimp only [U,T]
    rw [finiteLeftSampleOperator_apply,M.finiteHorizontalSample,← M.finiteUniformHorizontalDirect]
  have hAdj (f : EuclideanSpace ℂ (M.Point (ZMod r))) : (⇑((star U) f) : M.Point (ZMod r) → ℂ) = P f := by
    funext x
    dsimp only [U,P]
    rw [LinearMap.star_eq_adjoint,finiteLeftSampleOperator_adjoint,finiteLeftSampleOperator_apply,
      M.finiteHorizontalAdjointSample,← M.finiteUniformHorizontalInverse]
  have hPow (j : ℕ) (f : EuclideanSpace ℂ (M.Point (ZMod r))) :
      (⇑(((star U*U)^j) f) : M.Point (ZMod r) → ℂ) = (P ∘ T)^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',Function.iterate_succ_apply']
      change (⇑((star U) (U (((star U*U)^j) f))) : M.Point (ZMod r) → ℂ) = _
      rw [hAdj,hU,ih]
      rfl
  apply LinearMap.ext
  intro f
  ext x
  rw [finiteLeftSampleOperator_apply,M.finiteLeftSample_wordDensity,horizontalNormalWord_average]
  exact congrFun (hPow m f) x

def reindexedNormalWord {m k : ℕ} (h : 4*m = k) : List (SignedLetter k) :=
  (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast h))

theorem finitePower {m k q : ℕ} (h : 4*m = k) (hm : m ≠ 0) (hq : q ∣ r) :
    letI := M.periodFintype (r := r)
    let c := (Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹
    let T := finiteLeftSampleOperator c (M.horizontalOrderDensity (r := r) q)
    (T.adjoint*T)^m = finiteLeftSampleOperator c (M.finiteWordOrderDensity (reindexedNormalWord h) q) := by
  letI := M.periodFintype (r := r)
  subst k
  intro c T
  let U := finiteLeftSampleOperator c (M.finiteHorizontalDensity (r := r))
  let P := M.finiteOrderProjectionOperator (r := r) q
  have hT : T = U*P := by
    unfold T U P finiteOrderProjectionOperator horizontalOrderDensity
    rw [finiteLeftSampleOperator_mul]
  have hW : reindexedNormalWord (rfl : 4*m = 4*m) = horizontalNormalWord m := by
    have hId : SignedLetter.reindex (Fin.cast (rfl : 4*m = 4*m)) = id := by
      funext l
      cases l
      rfl
    rw [reindexedNormalWord,hId,List.map_id]
  rw [hT,← LinearMap.star_eq_adjoint,M.finiteOrderProjection_normalPower q hq c _ hm,
    M.finiteFullWordDensity_normalPower]
  rw [finiteOrderProjectionOperator,finiteLeftSampleOperator_mul,hW]
  congr 1
  funext x
  rw [M.orderProjection_density q hq,M.orderProjection_finiteFullWordDensity _ hq]

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem finitePower_norm {m k q : ℕ} (h : 4*m = k) (hm : m ≠ 0) (hq : q ∣ r)
    {A : ℝ} (hA : ∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm (reindexedNormalWord h) q z‖ ≤ A/(q : ℝ)^4) :
    letI := M.periodFintype (r := r)
    let c := (Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹
    let T := finiteLeftSampleOperator c (M.horizontalOrderDensity (r := r) q)
    finiteEuclideanOperatorNorm ((T.adjoint*T)^m) ≤ A/(q : ℝ)^4 := by
  letI := M.periodFintype (r := r)
  intro c T
  rw [M.finitePower h hm hq]
  refine (finiteLeftSampleOperator_norm c (by positivity) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => M.finiteWordOrderDensity_norm _ hq hA g)
    (by positivity)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hCard : (Fintype.card (M.Point (ZMod r)) : ℝ) ≠ 0 := by
    haveI : Nonempty (M.Point (ZMod r)) := ⟨1⟩
    exact_mod_cast Fintype.card_ne_zero
  change ((Fintype.card (M.Point (ZMod r)) : ℝ)⁻¹) * _ = _
  rw [← mul_assoc,inv_mul_cancel₀ hCard,one_mul]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def localSmoothDifference (μ : Measure (M.Index → ℝ)) (f : (M.Index → ℝ) → ℂ)
    (side : Bool) (x : M.Index → ℝ) : ℂ :=
  ∫ u, f (M.windowProduct side ⟨u⟩ ⟨x⟩).coord-f x ∂μ

set_option maxHeartbeats 1100000 in
/-- Averaging a small group translation of a compactly supported Lipschitz
profile gives a difference of the same order as the size of the translation. -/
theorem localSmoothDifference_bounds {B : ℝ} (hB : 1 ≤ B) :
    letI := M.finiteIndex
    ∃ D ≥ B, ∃ K : ℝ≥0, ∀ (μ : Measure (M.Index → ℝ)) [IsProbabilityMeasure μ],
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → (∀ᵐ u ∂μ, ‖u‖ ≤ ε) →
      ∀ (f : (M.Index → ℝ) → ℂ) (L : ℝ≥0), LipschitzWith L f →
      (∀ x, B < ‖x‖ → f x = 0) →
      ∀ side x, ‖M.localSmoothDifference μ f side x‖ ≤ K*L*ε ∧
        (D < ‖x‖ → M.localSmoothDifference μ f side x = 0) := by
  letI := M.finiteIndex
  obtain ⟨D,hD,hOut⟩ := M.profileTranslation_window B hB
  obtain ⟨K,hK⟩ := M.windowProduct_delta D (hB.trans hD)
  refine ⟨D,hD,K,?_⟩
  intro μ hμ ε hε hε₁ hSize f L hL hS side x
  have hZero (hx : D < ‖x‖) : M.localSmoothDifference μ f side x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hSize] with u hu
    exact hOut f hS side (⟨u⟩ : M.Point ℝ) (⟨x⟩ : M.Point ℝ) (hu.trans hε₁) hx
  refine ⟨?_,hZero⟩
  by_cases hx : ‖x‖ ≤ D
  · have hBound : ∀ᵐ u ∂μ, ‖f (M.windowProduct side ⟨u⟩ ⟨x⟩).coord-f x‖ ≤ (K : ℝ)*L*ε := by
      filter_upwards [hSize] with u hu
      have hMove := hK side (⟨u⟩ : M.Point ℝ) (⟨x⟩ : M.Point ℝ) hx (hu.trans hε₁)
      have h := (hL.norm_sub_le (M.windowProduct side ⟨u⟩ ⟨x⟩).coord x).trans
        (mul_le_mul_of_nonneg_left hMove L.property)
      calc
        _ ≤ (L : ℝ)*((K : ℝ)*‖u‖) := h
        _ ≤ (L : ℝ)*((K : ℝ)*ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu K.property) L.property
        _ = (K : ℝ)*L*ε := by rw [← mul_assoc,mul_comm (L : ℝ) (K : ℝ)]
    simpa [localSmoothDifference] using norm_integral_le_of_norm_le_const (μ := μ) hBound
  · rw [hZero (lt_of_not_ge hx),norm_zero]
    positivity

theorem dilatedProfile_zero_outside_scaled {Q B : ℝ} (hQ : 1 ≤ Q) (hB : 0 ≤ B)
    (ρ : (M.Index → ℝ) → ℝ) (hs : letI := M.finiteIndex; ∀ x, B < ‖x‖ → ρ x = 0) :
    letI := M.finiteIndex
    ∀ x, B/Q < ‖x‖ → M.dilatedProfile Q ρ x = 0 := by
  letI := M.finiteIndex
  intro x hx
  have hQ₀ := zero_lt_one.trans_le hQ
  have hB₀ : 0 ≤ B/Q := div_nonneg hB hQ₀.le
  have hCoord : ∃ i, B/Q < ‖x i‖ := by
    by_contra! h
    exact hx.not_ge ((pi_norm_le_iff_of_nonneg hB₀).mpr h)
  obtain ⟨i,hi⟩ := hCoord
  have hPower : Q ≤ Q^M.weight i := by
    simpa using pow_le_pow_right₀ hQ (Nat.one_le_iff_ne_zero.mpr (M.positive i).ne')
  have hWide : B < ‖M.weightedDilation Q x‖ := by
    apply lt_of_lt_of_le _ (norm_le_pi_norm (M.weightedDilation Q x) i)
    change B < ‖Q^M.weight i*x i‖
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hQ₀.le _)]
    exact ((div_lt_iff₀ hQ₀).mp hi).trans_le (by
      rw [mul_comm ‖x i‖ Q]
      exact mul_le_mul_of_nonneg_right hPower (norm_nonneg _))
  rw [dilatedProfile,hs _ hWide,mul_zero]

theorem dilatedProfile_probability {Q B : ℝ} (hQ : 1 ≤ Q) (hB : 0 ≤ B)
    (ρ : (M.Index → ℝ) → ℝ)
    (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hn : ∀ x, 0 ≤ ρ x)
    (hs : letI := M.finiteIndex; ∀ x, B < ‖x‖ → ρ x = 0)
    (hm : letI := M.finiteIndex; (∫ x, ρ x) = 1) :
    letI := M.finiteIndex
    let μ := volume.withDensity fun x => ENNReal.ofReal (M.dilatedProfile Q ρ x)
    IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ‖x‖ ≤ B/Q) := by
  letI := M.finiteIndex
  intro μ
  let p := M.dilatedProfile Q ρ
  have hp := (M.dilatedProfile_contDiff Q ρ hρ).continuous
  have hp₀ (x) : 0 ≤ p x := mul_nonneg (pow_nonneg (by linarith) _) (hn _)
  have hpS := M.dilatedProfile_zero_outside_scaled hQ hB ρ hs
  have hpK : HasCompactSupport p := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : M.Index → ℝ) (B/Q))
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (hpS x h)
  have hpI : Integrable p volume := hp.integrable_of_hasCompactSupport hpK
  have hm₀ : (∫ x, p x) = 1 :=
    (M.integral_dilatedProfile (zero_lt_one.trans_le hQ) ρ hρ.continuous.measurable).trans hm
  refine ⟨⟨?_⟩,?_⟩
  · change (volume.withDensity fun x => ENNReal.ofReal (p x)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpI (Eventually.of_forall hp₀),hm₀,ENNReal.ofReal_one]
  · change ∀ᵐ x ∂(volume.withDensity fun x => ENNReal.ofReal (p x)), ‖x‖ ≤ B/Q
    apply (ae_withDensity_iff hp.measurable.ennreal_ofReal).mpr
    exact Eventually.of_forall fun x hx => le_of_not_gt fun h => hx (by rw [hpS x h,ENNReal.ofReal_zero])

def residuePointEquiv {q : ℕ} [NeZero q] : (M.Index → Fin q) ≃ M.Point (ZMod q) where
  toFun := M.residuePoint
  invFun x i := ⟨(x.coord i).val,ZMod.val_lt _⟩
  left_inv a := by
    funext i
    apply Fin.ext
    change ((a i).val : ZMod q).val = (a i).val
    exact ZMod.val_natCast_of_lt (a i).isLt
  right_inv x := by
    ext i
    exact ZMod.natCast_zmod_val (x.coord i)

theorem normalizedPeriodProduct_word_order {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (w : List (SignedLetter n)) (g : M.Point ℤ) :
    letI : NeZero r := ⟨hr.ne'⟩
    letI : NeZero s := ⟨hs.ne'⟩
    M.normalizedPeriodProduct (fun a => M.commonPeriodDensity
      (M.finiteWordOrderDensity (r := r) w r) (M.orderDelta (r := s) s)
      (M.reduceIntegerPoint (r*s) g) (M.residuePoint a)) =
        if s = r then M.canonicalWordOrderTerm w r g else 0 := by
  letI := M.finiteIndex
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero s := ⟨hs.ne'⟩
  letI : NeZero (r*s) := ⟨(Nat.mul_pos hr hs).ne'⟩
  letI := M.periodFintype (r := r*s)
  let e := M.residuePointEquiv (q := r*s)
  let z := M.reduceIntegerPoint (r*s) g
  let p := M.finiteWordOrderDensity (r := r*s) w r
  let v := M.orderDelta (r := r*s) s
  have hc : Fintype.card (M.Point (ZMod (r*s))) = (r*s)^Fintype.card M.Index := by
    rw [← Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]
  have hp (a : M.Point (ZMod (r*s))) :
      M.finiteWordOrderDensity (r := r) w r (M.reducePeriod (dvd_mul_right r s) a) = p a := by
    obtain ⟨y,rfl⟩ := M.reduceIntegerPoint_surjective a
    rw [M.reducePeriod_integer,M.finiteWordOrderDensity_eq_canonical w (dvd_refl r)]
    exact (M.finiteWordOrderDensity_eq_canonical w (dvd_mul_right r s) y).symm
  have hχ (a : M.Index → Fin (r*s)) : M.commonPeriodDensity
      (M.finiteWordOrderDensity (r := r) w r) (M.orderDelta (r := s) s) z (M.residuePoint a) =
        p (e a)*v (z*(e a)⁻¹) := by
    change M.finiteWordOrderDensity w r (M.reducePeriod (dvd_mul_right r s) (e a))*
      M.orderDelta s (M.reducePeriod (dvd_mul_left s r) (z*(e a)⁻¹)) = _
    rw [hp,← M.orderDelta_reducePeriod (dvd_mul_left s r)]
  change (((r*s : ℕ) : ℂ)^Fintype.card M.Index)⁻¹*(∑ a : M.Index → Fin (r*s),
    M.commonPeriodDensity (M.finiteWordOrderDensity (r := r) w r) (M.orderDelta (r := s) s)
      z (M.residuePoint a)) = _
  simp_rw [hχ]
  rw [Equiv.sum_comp e (fun a => p a*v (z*a⁻¹))]
  have hcast : (Fintype.card (M.Point (ZMod (r*s))) : ℂ) = (((r*s : ℕ) : ℂ)^Fintype.card M.Index) := by rw [hc,Nat.cast_pow]
  rw [← hcast]
  have he : (Fintype.card (M.Point (ZMod (r*s))) : ℂ)⁻¹*(∑ a, p a*v (z*a⁻¹)) = M.orderProjection s p z := by
    rw [← M.orderProjection_density s (dvd_mul_left s r)]
    simp only [finiteSampleConvolution,Complex.ofReal_inv,Complex.ofReal_natCast]
    rfl
  rw [he,M.orderProjection_wordOrderDensity,M.finiteWordOrderDensity_eq_canonical w (dvd_mul_right r s)]

theorem profileConvolve_density_eq (f : (M.Index → ℝ) → ℂ) (p : (M.Index → ℝ) → ℝ)
    (hf : letI := M.finiteIndex; Measurable f) (hp : letI := M.finiteIndex; Measurable p)
    (h₀ : ∀ a, 0 ≤ p a) (u : M.Point ℝ) :
    letI := M.finiteIndex
    (∫ x, M.profileConvolutionIntegrand f (fun a => (p a : ℂ)) u x) =
      ∫ a, f (M.realRightTranslation u (-a)) ∂(volume.withDensity fun x => ENNReal.ofReal (p x)) := by
  letI := M.finiteIndex
  let T (v : M.Index → ℝ) := M.realLeftTranslation u (-v)
  have hT : MeasurePreserving T volume volume :=
    (M.realLeftTranslation_preserves u).comp (Measure.measurePreserving_neg _)
  let F (a : M.Index → ℝ) := f (M.realRightTranslation u (-a))*(p a : ℂ)
  have hF : Measurable F :=
    (hf.comp ((M.realRightTranslation_preserves u).measurable.comp measurable_neg)).mul
      (Complex.continuous_ofReal.measurable.comp hp)
  have hComp (v : M.Index → ℝ) : F (T v) = M.profileConvolutionIntegrand f (fun a => (p a : ℂ)) u v := by
    have h : (⟨T v⟩ : M.Point ℝ) = u*(⟨v⟩ : M.Point ℝ)⁻¹ := rfl
    have hi : M.realRightTranslation u (-T v) = v := by
      change (((⟨T v⟩ : M.Point ℝ)⁻¹)*u).coord = _
      rw [h,mul_inv_rev,inv_inv,inv_mul_cancel_right]
    simp only [F,hi,profileConvolutionIntegrand,← h]
  simp_rw [← hComp]
  rw [← integral_map hT.measurable.aemeasurable hF.aestronglyMeasurable,hT.map_eq]
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change F x = (ENNReal.ofReal (p x)).toReal • f (M.realRightTranslation u (-x))
    rw [ENNReal.toReal_ofReal (h₀ x)]
    rw [Complex.real_smul]
    dsimp only [F]
    exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem realSmoothingDifference {B R : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R)
    (ρ : (M.Index → ℝ) → ℝ) (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hρS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1) :
    letI := M.finiteIndex
    ∃ D ≥ B, ∃ K : ℝ≥0, ∀ {Q : ℝ}, 1 ≤ Q → R ≤ Q →
      ∀ (f : (M.Index → ℝ) → ℂ) (L N : ℝ≥0), LipschitzWith L f →
      (∀ x, ‖f x‖ ≤ N) → (∀ x, B < ‖x‖ → f x = 0) →
        ∀ x, let E := (∫ y, M.profileConvolutionIntegrand f (fun a => (M.dilatedProfile Q ρ a : ℂ)) ⟨x⟩ y)-f x
        ‖E‖ ≤ K*L*(R/Q) ∧ (D < ‖x‖ → E = 0) := by
  letI := M.finiteIndex
  obtain ⟨D,hD,K,hK⟩ := M.localSmoothDifference_bounds hB
  refine ⟨D,hD,K,?_⟩
  intro Q hQ hRQ f L N hf hN hS x E
  let p := M.dilatedProfile Q ρ
  let μ := volume.withDensity fun a => ENNReal.ofReal (p a)
  obtain ⟨hProb,hSupp⟩ := M.dilatedProfile_probability hQ hR ρ hρ hρ₀ hρS hρM
  letI : IsProbabilityMeasure μ := hProb
  have hNeg : Measurable (Neg.neg : (M.Index → ℝ) → (M.Index → ℝ)) := measurable_neg
  let ν := μ.map Neg.neg
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map Neg.neg))
  have hν : ∀ᵐ a ∂ν, ‖a‖ ≤ R/Q := (ae_map_iff hNeg.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    (hSupp.mono fun a ha => by simpa only [norm_neg] using ha)
  have hK' := hK ν (div_nonneg hR (by linarith)) ((div_le_one (by linarith : 0 < Q)).mpr hRQ) hν f L hf hS true x
  have hfp : Measurable (fun a : M.Index → ℝ => f (M.realRightTranslation ⟨x⟩ a)) :=
    hf.continuous.measurable.comp (M.realRightTranslation_preserves ⟨x⟩).measurable
  have hInt : Integrable (fun a : M.Index → ℝ => f (M.realRightTranslation ⟨x⟩ a)) ν :=
    (integrable_const (N : ℝ)).mono' hfp.aestronglyMeasurable (Eventually.of_forall fun a => hN _)
  have hEq : E = M.localSmoothDifference ν f true x := by
    change (∫ y, M.profileConvolutionIntegrand f (fun a => (p a : ℂ)) ⟨x⟩ y)-f x =
      ∫ a, f (M.realRightTranslation ⟨x⟩ a)-f x ∂ν
    rw [integral_sub hInt (integrable_const _),integral_const,probReal_univ,one_smul,
      M.profileConvolve_density_eq f p hf.continuous.measurable (M.dilatedProfile_contDiff Q ρ hρ).continuous.measurable
        (fun y => mul_nonneg (pow_nonneg (by linarith) _) (hρ₀ _))]
    rw [integral_map hNeg.aemeasurable hfp.aestronglyMeasurable]
  rw [hEq]
  exact hK'

theorem sampledScalar_l1 {D t A P : ℝ} (hD : 0 ≤ D) (ht : 1 ≤ t) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (f : (M.Index → ℝ) → ℂ) (p : (M.Index → ℤ) → ℂ)
    (hf : letI := M.finiteIndex; ∀ x, ‖f x‖ ≤ A)
    (hp : ∀ z, ‖p z‖ ≤ P) (hs : letI := M.finiteIndex; ∀ x, D < ‖x‖ → f x = 0) :
    letI := M.finiteIndex
    let E := fun z => ‖M.sampledProfile t f p z‖
    Summable E ∧ (∑' z, E z) ≤ (2*D+1)^Fintype.card M.Index*A*P := by
  letI := M.finiteIndex
  intro E
  have ht₀ := zero_lt_one.trans_le ht
  let T := M.profileGrid D t
  have hOut (z) (hz : z ∉ T) : E z = 0 := by
    have h := lt_of_not_ge fun h => hz ((M.mem_profileGrid hD ht₀ z).mpr h)
    simp [E,sampledProfile,hs _ h]
  have hPoint (z) : E z ≤ (t^M.homogeneousDimension)⁻¹*(A*P) := by
    dsimp only [E,sampledProfile]
    rw [norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf _) (hp z) (norm_nonneg _) hA) (by positivity)
  refine ⟨summable_of_ne_finset_zero hOut,?_⟩
  rw [tsum_eq_sum hOut]
  refine (sum_le_sum fun z _ => hPoint z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (M.card_profileGrid_le hD ht) (by positivity)).trans_eq ?_
  field_simp

theorem sampledPairLift_word_order {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (w : List (SignedLetter n)) (t : ℝ) (f l : (M.Index → ℝ) → ℂ) (g : M.Point ℤ) :
    letI : NeZero r := ⟨hr.ne'⟩
    letI : NeZero s := ⟨hs.ne'⟩
    letI := M.finiteIndex
    M.sampledPairLift t f l (M.finiteWordOrderDensity (r := r) w r) (M.orderDelta (r := s) s) g =
      if s = r then ((t : ℂ)^M.homogeneousDimension)⁻¹*
        ((∫ v, M.profileConvolutionIntegrand f l (M.scaledRealPoint t g) v)*M.canonicalWordOrderTerm w r g) else 0 := by
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero s := ⟨hs.ne'⟩
  letI := M.finiteIndex
  dsimp only [sampledPairLift]
  rw [M.normalizedPeriodProduct_word_order hr hs w g]
  split <;> simp

def liftedWordOrderSample {n : ℕ} (w : List (SignedLetter n)) (f : (M.Index → ℝ) → ℂ)
    (t : ℝ) (r : ℕ) (z : M.Index → ℤ) : ℂ :=
  M.sampledProfile t f (fun y => M.canonicalWordOrderTerm w r ⟨y⟩) z

theorem liftedWordDensity_eq_sum {n : ℕ} (w : List (SignedLetter n)) (f : (Fin n → ℝ) → ℂ)
    (t : ℝ) (Q : ℕ) (g : M.Point ℤ) :
    M.liftedWordDensity w f t Q g = ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w (M.wordDensity w f) t r g.coord := by
  have hNode : M.scaledEndpoint t g = meshNode (M.profileSpacing t) 0 g.coord := by
    funext i
    simp [scaledEndpoint,meshNode,profileSpacing,div_eq_mul_inv,mul_comm]
  rw [liftedWordDensity,hNode,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold liftedWordOrderSample sampledProfile; ring

set_option maxHeartbeats 2200000 in
theorem sampledPairLift_smoothingError {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (w : List (SignedLetter n)) (f l : (M.Index → ℝ) → ℂ) {t D A P : ℝ}
    (ht : 1 ≤ t) (hD : 0 ≤ D) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hWord : ∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm w r z‖ ≤ P)
    (hReal : letI := M.finiteIndex; ∀ x,
      let E := (∫ v, M.profileConvolutionIntegrand f l ⟨x⟩ v)-f x
      ‖E‖ ≤ A ∧ (D < ‖x‖ → E = 0)) :
    letI : NeZero r := ⟨hr.ne'⟩
    letI : NeZero s := ⟨hs.ne'⟩
    letI := M.finiteIndex
    let E := fun z : M.Index → ℤ => ‖M.sampledPairLift t f l (M.finiteWordOrderDensity (r := r) w r)
      (M.orderDelta (r := s) s) ⟨z⟩ - (if s = r then M.liftedWordOrderSample w f t r z else 0)‖
    Summable E ∧ (∑' z, E z) ≤ if s = r then (2*D+1)^Fintype.card M.Index*A*P else 0 := by
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero s := ⟨hs.ne'⟩
  letI := M.finiteIndex
  intro E
  by_cases h : s = r
  · let F (x : M.Index → ℝ) := (∫ v, M.profileConvolutionIntegrand f l ⟨x⟩ v)-f x
    let p (z : M.Index → ℤ) := M.canonicalWordOrderTerm w r ⟨z⟩
    have hEq (z : M.Index → ℤ) : E z = ‖M.sampledProfile t F p z‖ := by
      dsimp only [E]
      rw [M.sampledPairLift_word_order hr hs,if_pos h,if_pos h]
      have hx : M.scaledRealPoint t (⟨z⟩ : M.Point ℤ) = ⟨meshNode (M.profileSpacing t) 0 z⟩ := by
        ext i
        exact congrFun (M.scaledRealPoint_coord t ⟨z⟩) i
      rw [hx]
      congr 1
      dsimp [liftedWordOrderSample,sampledProfile,F,p]
      ring
    rw [if_pos h]
    have he : E = fun z => ‖M.sampledProfile t F p z‖ := funext hEq
    rw [he]
    have hF (x : M.Index → ℝ) : ‖F x‖ ≤ A := (hReal x).1
    have hS (x : M.Index → ℝ) (hx : D < ‖x‖) : F x = 0 := (hReal x).2 hx
    exact M.sampledScalar_l1 hD ht hA hP F p hF (fun z => hWord ⟨z⟩) hS
  · have hEq (z : M.Index → ℤ) : E z = 0 := by
      dsimp only [E]
      rw [M.sampledPairLift_word_order hr hs,if_neg h,if_neg h,sub_zero,norm_zero]
    rw [if_neg h,show E = 0 from funext hEq]
    exact ⟨summable_zero,by simp⟩


end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def latticeL1 (d : (M.Index → ℤ) → ℂ) (A : ℝ) : Prop :=
  Summable (fun z => ‖d z‖) ∧ (∑' z, ‖d z‖) ≤ A

theorem latticeL1_mono {d : (M.Index → ℤ) → ℂ} {A B : ℝ} (h : M.latticeL1 d A) (hAB : A ≤ B) :
    M.latticeL1 d B := ⟨h.1,h.2.trans hAB⟩

theorem latticeL1_add {f g : (M.Index → ℤ) → ℂ} {A B : ℝ}
    (hf : M.latticeL1 f A) (hg : M.latticeL1 g B) : M.latticeL1 (fun z => f z+g z) (A+B) := by
  have h : Summable (fun z => ‖f z+g z‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => norm_add_le (f z) (g z)) (hf.1.add hg.1)
  refine ⟨h,(h.tsum_le_tsum (fun z => norm_add_le (f z) (g z)) (hf.1.add hg.1)).trans ?_⟩
  rw [hf.1.tsum_add hg.1]
  exact add_le_add hf.2 hg.2

theorem latticeL1_neg {f : (M.Index → ℤ) → ℂ} {A : ℝ} (h : M.latticeL1 f A) :
    M.latticeL1 (fun z => -f z) A := by simpa only [latticeL1,norm_neg] using h

theorem latticeL1_sub {f g : (M.Index → ℤ) → ℂ} {A B : ℝ}
    (hf : M.latticeL1 f A) (hg : M.latticeL1 g B) : M.latticeL1 (fun z => f z-g z) (A+B) := by
  simpa only [sub_eq_add_neg] using M.latticeL1_add hf (M.latticeL1_neg hg)

theorem latticeL1_sum {I : Type*} (U : Finset I) (f : I → (M.Index → ℤ) → ℂ) (N : I → ℝ)
    (h : ∀ i ∈ U, M.latticeL1 (f i) (N i)) : M.latticeL1 (fun z => ∑ i ∈ U, f i z) (∑ i ∈ U, N i) := by
  induction U using Finset.induction_on with
  | empty => simp [latticeL1]
  | insert i U hi ih =>
    simp only [sum_insert hi]
    exact M.latticeL1_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

def sampledPairOrderConvolution {n : ℕ} (w : List (SignedLetter n)) (T t : ℝ)
    (f l : (M.Index → ℝ) → ℂ) (r s : ℕ) (z : M.Index → ℤ) : ℂ :=
  if h : 0 < r ∧ 0 < s then
    letI : NeZero r := ⟨h.1.ne'⟩
    letI : NeZero s := ⟨h.2.ne'⟩
    M.sampledPairConvolution T t f l (M.finiteWordOrderDensity (r := r) w r) (M.orderDelta (r := s) s) ⟨z⟩
  else 0

set_option maxHeartbeats 1000000 in
theorem sampledPairOrderConvolution_error {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ T ≥ R, ∃ K : ℝ≥0, ∃ C ≥ 0, ∀ {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      (w : List (SignedLetter n)) (f l : (M.Index → ℝ) → ℂ) (Lf Ll Nf Nl P : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith Ll l → (∀ z, ‖f z‖ ≤ Nf) → (∀ z, ‖l z‖ ≤ Nl) →
      (∀ z, R < ‖z‖ → f z = 0 ∧ l z = 0) → (∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm w r z‖ ≤ P) →
      ∀ {t D A : ℝ}, 1 ≤ t → (r*s : ℝ) ≤ t → 0 ≤ D → 0 ≤ A →
      (∀ x, let e := (∫ v, M.profileConvolutionIntegrand f l ⟨x⟩ v)-f x
        ‖e‖ ≤ A ∧ (D < ‖x‖ → e = 0)) →
      M.latticeL1 (fun z => M.sampledPairOrderConvolution w T t f l r s z-
        (if s = r then M.liftedWordOrderSample w f t r z else 0))
      (C*P*(s : ℝ)^Fintype.card M.Index*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(r*s : ℝ)/t+
        if s = r then (2*D+1)^Fintype.card M.Index*A*P else 0) := by
  letI := M.finiteIndex
  obtain ⟨T,hT,K,C,hC,hPair⟩ := M.sampledProduct_pair hR
  refine ⟨T,hT,K,C,hC,?_⟩
  intro n r s hr hs w f l Lf Ll Nf Nl P hf hl hNf hNl hS hWord t D A ht hrs hD hA hReal
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero s := ⟨hs.ne'⟩
  let p := M.finiteWordOrderDensity (r := r) w r
  let v := M.orderDelta (r := s) s
  let E (z : M.Index → ℤ) := M.sampledPairLift t f l p v ⟨z⟩
  let U (z : M.Index → ℤ) := M.sampledPairOrderConvolution w T t f l r s z
  let V (z : M.Index → ℤ) := if s = r then M.liftedWordOrderSample w f t r z else 0
  have hPN (x) : ‖p x‖ ≤ P := M.finiteWordOrderDensity_norm w (dvd_refl r) hWord x
  have hVN (x) : ‖v x‖ ≤ (((s : ℝ≥0)^Fintype.card M.Index : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_pow,NNReal.coe_natCast] using M.norm_orderDelta_le s x
  have h₁ := hPair f l Lf Ll Nf Nl hf hl hNf hNl hS hr hs p v P ((s : ℝ≥0)^Fintype.card M.Index) hPN hVN ht hrs
  have h₁' : M.latticeL1 (fun z => U z-E z)
      (C*P*(s : ℝ)^Fintype.card M.Index*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(r*s : ℝ)/t) := by
    simpa only [latticeL1,U,E,sampledPairOrderConvolution,dif_pos (And.intro hr hs),NNReal.coe_pow,NNReal.coe_natCast] using h₁
  have h₂ : M.latticeL1 (fun z => E z-V z) (if s = r then (2*D+1)^Fintype.card M.Index*A*P else 0) :=
    M.sampledPairLift_smoothingError hr hs w f l ht hD hA P.property hWord hReal
  simpa only [sub_add_sub_cancel] using M.latticeL1_add h₁' h₂

def latticeOrderDelta (s : ℕ) (z : M.Index → ℤ) : ℂ :=
  if h : 0 < s then
    letI : NeZero s := ⟨h.ne'⟩
    M.orderDelta (r := s) s (M.reduceIntegerPoint s ⟨z⟩)
  else 0

def sampledProjectedCutoff (t : ℝ) (l : (M.Index → ℝ) → ℂ) (S : ℕ) (z : M.Index → ℤ) : ℂ :=
  M.sampledProfile t l (fun a => ∑ s ∈ Icc 1 S, M.latticeOrderDelta s a) z

def indexedSampleConvolution (k l : (M.Index → ℤ) → ℂ) (g : M.Point ℤ) : ℂ :=
  ∑' z : M.Index → ℤ, k z*l (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord

theorem indexedSampleConvolution_l1 (k l : (M.Index → ℤ) → ℂ) {A B : ℝ}
    (hk : M.latticeL1 k A) (hl : M.latticeL1 l B) :
    M.latticeL1 (fun z => M.indexedSampleConvolution k l ⟨z⟩) (A*B) ∧
      ∀ g : M.Point ℤ, Summable fun z => k z*l (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord := by
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  let F (a z : M.Index → ℤ) := ‖k a‖*‖l ((e z)*(e a)⁻¹).coord‖
  have hF₀ (a z) : 0 ≤ F a z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hRow (a) : Summable (F a) ∧ (∑' z, F a z) = ‖k a‖*(∑' y, ‖l y‖) := by
    let E := (e.trans (Equiv.mulRight (e a)⁻¹)).trans e.symm
    let w (y : M.Index → ℤ) := ‖l y‖
    have h : Summable (w ∘ E) := E.summable_iff.mpr hl.1
    refine ⟨h.mul_left _,?_⟩
    change (∑' z, ‖k a‖*(w ∘ E) z) = _
    rw [tsum_mul_left]
    exact congrArg (‖k a‖ * ·) (E.tsum_eq w)
  have hRows : (fun a => ∑' z, F a z) = fun a => ‖k a‖*(∑' y, ‖l y‖) := funext fun a => (hRow a).2
  have hPair : Summable (Function.uncurry F) := (summable_prod_of_nonneg fun p => hF₀ p.1 p.2).mpr
    ⟨fun a => (hRow a).1,by rw [hRows]; exact hk.1.mul_right _⟩
  have hPair' : Summable (Function.uncurry fun z a => F a z) := (Equiv.prodComm _ _).summable_iff.mpr hPair
  have hColumn := (summable_prod_of_nonneg (f := Function.uncurry fun z a => F a z) fun p => hF₀ p.2 p.1).mp hPair'
  have hCol (z) : Summable fun a => F a z := hColumn.1 z
  have hDom (z) : ‖M.indexedSampleConvolution k l (e z)‖ ≤ ∑' a, F a z := by
    let u (a : M.Index → ℤ) := k a*l ((e z)*(e a)⁻¹).coord
    have h : Summable fun a => ‖u a‖ := by simpa only [u,norm_mul] using hCol z
    change ‖∑' a, u a‖ ≤ ∑' a, F a z
    exact (norm_tsum_le_tsum_norm h).trans_eq (tsum_congr fun a => by simp only [u,F,norm_mul])
  have hSum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom hColumn.2
  have hL₀ : 0 ≤ ∑' y, ‖l y‖ := tsum_nonneg fun _ => norm_nonneg _
  have hA : 0 ≤ A := (tsum_nonneg fun _ => norm_nonneg _).trans hk.2
  refine ⟨⟨hSum,(hSum.tsum_le_tsum hDom hColumn.2).trans ?_⟩,?_⟩
  · calc
      _ = ∑' p : (M.Index → ℤ) × (M.Index → ℤ), F p.2 p.1 := (hPair'.tsum_prod' hColumn.1).symm
      _ = ∑' p : (M.Index → ℤ) × (M.Index → ℤ), F p.1 p.2 := (Equiv.prodComm _ _).tsum_eq (Function.uncurry F)
      _ = ∑' a, ∑' z, F a z := hPair.tsum_prod' fun a => (hRow a).1
      _ ≤ _ := by rw [hRows,tsum_mul_right]; exact mul_le_mul hk.2 hl.2 hL₀ hA
  · intro g
    let z := e.symm g
    have hz : e z = g := e.apply_symm_apply g
    rw [← hz]
    let u (a : M.Index → ℤ) := k a*l ((e z)*(e a)⁻¹).coord
    have h : Summable fun a => ‖u a‖ := by simpa only [u,norm_mul] using hCol z
    exact Summable.of_norm h

theorem indexedSampleConvolution_sub_left (k l v : (M.Index → ℤ) → ℂ) {A B D : ℝ}
    (hk : M.latticeL1 k A) (hl : M.latticeL1 l B) (hv : M.latticeL1 v D) (g : M.Point ℤ) :
    M.indexedSampleConvolution (fun z => k z-l z) v g =
      M.indexedSampleConvolution k v g-M.indexedSampleConvolution l v g := by
  unfold indexedSampleConvolution
  simp only [sub_mul]
  exact ((M.indexedSampleConvolution_l1 k v hk hv).2 g).tsum_sub ((M.indexedSampleConvolution_l1 l v hl hv).2 g)

theorem indexedSampleConvolution_defect_transfer (k l v W : (M.Index → ℤ) → ℂ)
    {A B D E C : ℝ} (hk : M.latticeL1 k A) (hl : M.latticeL1 l B) (hv : M.latticeL1 v D)
    (hE : M.latticeL1 (fun z => k z-l z) E)
    (hC : M.latticeL1 (fun z => M.indexedSampleConvolution l v ⟨z⟩ - W z) C) :
    M.latticeL1 (fun z => M.indexedSampleConvolution k v ⟨z⟩ - W z) (E*D+C) := by
  have h := (M.indexedSampleConvolution_l1 (fun z => k z-l z) v hE hv).1
  simp only [M.indexedSampleConvolution_sub_left k l v hk hl hv] at h
  simpa only [sub_add_sub_cancel] using M.latticeL1_add h hC

theorem indexedSampleConvolution_eq_sum (T : Finset (M.Index → ℤ)) (k l : (M.Index → ℤ) → ℂ)
    (hk : ∀ z ∉ T, k z = 0) (g : M.Point ℤ) :
    M.indexedSampleConvolution k l g = ∑ z ∈ T, k z*l (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord := by
  unfold indexedSampleConvolution
  exact tsum_eq_sum fun z hz => by rw [hk z hz,zero_mul]

theorem latticeOrderDelta_bound (s : ℕ) (z : M.Index → ℤ) :
    letI := M.finiteIndex
    ‖M.latticeOrderDelta s z‖ ≤ (s : ℝ)^Fintype.card M.Index := by
  letI := M.finiteIndex
  by_cases h : 0 < s
  · letI : NeZero s := ⟨h.ne'⟩
    unfold latticeOrderDelta
    rw [dif_pos h]
    exact M.norm_orderDelta_le _ _
  · rw [latticeOrderDelta,dif_neg h,norm_zero]
    positivity

theorem latticeOrderDelta_one (z : M.Index → ℤ) : M.latticeOrderDelta 1 z = 1 := by
  letI := M.finiteIndex
  letI : NeZero (1 : ℕ) := ⟨by decide⟩
  unfold latticeOrderDelta
  rw [dif_pos (by decide : 0 < (1 : ℕ))]
  unfold orderDelta orderKernel
  rw [show (univ.filter (fun a : M.Index → ZMod 1 => addOrderOf a = 1)) = {0} by
    ext a
    exact ⟨fun _ => mem_singleton.mpr (Subsingleton.elim a 0),fun _ =>
      mem_filter.mpr ⟨mem_univ _,by rw [Subsingleton.elim a 0,addOrderOf_zero]⟩⟩]
  rw [sum_singleton]
  simp [finiteCoordinateCharacter]

theorem sampledProjectedCutoff_one (t : ℝ) (l : (M.Index → ℝ) → ℂ) (z : M.Index → ℤ) :
    M.sampledProjectedCutoff t l 1 z = M.sampledProfile t l (fun _ => 1) z := by
  rw [sampledProjectedCutoff,show Icc (1 : ℕ) 1 = {1} from Icc_self _]
  simp only [sum_singleton,M.latticeOrderDelta_one]

theorem sampledProjectedCutoff_l1 (t : ℝ) (l : (M.Index → ℝ) → ℂ) (S : ℕ) {A : ℝ}
    (h : M.latticeL1 (M.sampledProfile t l (fun _ => 1)) A) :
    letI := M.finiteIndex
    M.latticeL1 (M.sampledProjectedCutoff t l S) ((S : ℝ)^(Fintype.card M.Index+1)*A) := by
  letI := M.finiteIndex
  let k := M.sampledProfile t l (fun _ => 1)
  let c := (S : ℝ)^(Fintype.card M.Index+1)
  have hC : 0 ≤ c := by dsimp [c]; positivity
  have hPoint (z) : ‖M.sampledProjectedCutoff t l S z‖ ≤ c*‖k z‖ := by
    have hSum : ‖∑ s ∈ Icc 1 S, M.latticeOrderDelta s z‖ ≤ c := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _s ∈ Icc 1 S, (S : ℝ)^Fintype.card M.Index := sum_le_sum fun s hs =>
          (M.latticeOrderDelta_bound s z).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hs).2) _)
        _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp [c,pow_succ,mul_comm]
    change ‖((t : ℂ)^M.homogeneousDimension)⁻¹*l (meshNode (M.profileSpacing t) 0 z)*_‖ ≤ c*‖k z‖
    rw [norm_mul,mul_comm c]
    change ‖_‖*_ ≤ ‖_ * (1 : ℂ)‖*_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
  have hDom : Summable fun z => c*‖k z‖ := h.1.mul_left c
  have hSum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPoint hDom
  refine ⟨hSum,(hSum.tsum_le_tsum hPoint hDom).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2 hC


end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 750000 in
theorem sampledPairOrderConvolution_eq_terms {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (w : List (SignedLetter n)) (f l : (M.Index → ℝ) → ℂ) (T t : ℝ) (g : M.Point ℤ) :
    M.sampledPairOrderConvolution w T t f l r s g.coord =
      ∑ z ∈ M.profileGrid T t, M.liftedWordOrderSample w f t r z*
        M.sampledProfile t l (M.latticeOrderDelta s) (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord := by
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero s := ⟨hs.ne'⟩
  have hPoint : (⟨g.coord⟩ : M.Point ℤ) = g := by cases g; rfl
  rw [sampledPairOrderConvolution,dif_pos ⟨hr,hs⟩]
  change M.sampledPairConvolution T t f l (M.finiteWordOrderDensity (r := r) w r) (M.orderDelta (r := s) s) ⟨g.coord⟩ = _
  rw [hPoint,sampledPairConvolution]
  have hFirst : (fun a : M.Index → ℤ => M.finiteWordOrderDensity (r := r) w r (M.reduceIntegerPoint r ⟨a⟩)) =
      fun a => M.canonicalWordOrderTerm w r ⟨a⟩ := funext fun a => M.finiteWordOrderDensity_eq_canonical w (dvd_refl r) ⟨a⟩
  have hSecond : (fun a : M.Index → ℤ => M.orderDelta (r := s) s (M.reduceIntegerPoint s ⟨a⟩)) = M.latticeOrderDelta s :=
    funext fun a => by rw [latticeOrderDelta,dif_pos hs]
  rw [hFirst,hSecond]
  rfl

set_option maxHeartbeats 850000 in
theorem indexedSampleConvolution_orders {n : ℕ} (w : List (SignedLetter n)) (f l : (M.Index → ℝ) → ℂ)
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (Q S : ℕ) (g : M.Point ℤ)
    (hF : letI := M.finiteIndex; ∀ x, T < ‖x‖ → f x = 0) :
    M.indexedSampleConvolution (fun z => ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r z)
      (M.sampledProjectedCutoff t l S) g =
      ∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, M.sampledPairOrderConvolution w T t f l r s g.coord := by
  letI := M.finiteIndex
  let J := M.profileGrid T t
  let F (z : M.Index → ℤ) (r : ℕ) := M.liftedWordOrderSample w f t r z
  let P (z : M.Index → ℤ) (s : ℕ) := M.sampledProfile t l (M.latticeOrderDelta s) (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord
  let k (z : M.Index → ℤ) := ∑ r ∈ Icc 1 Q, F z r
  let v := M.sampledProjectedCutoff t l S
  have hOut (z) (hz : z ∉ J) : k z = 0 := by
    have h : T < ‖meshNode (M.profileSpacing t) 0 z‖ := lt_of_not_ge fun h => hz ((M.mem_profileGrid hT ht z).mpr h)
    exact sum_eq_zero fun r _ => by simp only [F,liftedWordOrderSample,sampledProfile,hF _ h,mul_zero,zero_mul]
  have hP (z : M.Index → ℤ) : v (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord = ∑ s ∈ Icc 1 S, P z s := by
    dsimp only [v]
    simp only [sampledProjectedCutoff,sampledProfile,P,mul_sum]
  have hSwap : (∑ z ∈ J, ∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, F z r*P z s) =
      (∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, ∑ z ∈ J, F z r*P z s) := by
    calc
      _ = ∑ r ∈ Icc 1 Q, ∑ z ∈ J, ∑ s ∈ Icc 1 S, F z r*P z s := sum_comm
      _ = _ := sum_congr rfl fun r _ => sum_comm
  change M.indexedSampleConvolution k v g = _
  calc
    _ = ∑ z ∈ J, k z*v (g*(⟨z⟩ : M.Point ℤ)⁻¹).coord := M.indexedSampleConvolution_eq_sum J k v hOut g
    _ = ∑ z ∈ J, ∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, F z r*P z s := by
      refine sum_congr rfl fun z _ => ?_
      rw [hP]
      dsimp only [k]
      rw [sum_mul]
      exact sum_congr rfl fun r _ => mul_sum _ _ _
    _ = ∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, ∑ z ∈ J, F z r*P z s := hSwap
    _ = _ := by
      refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
      exact (M.sampledPairOrderConvolution_eq_terms (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 w f l T t g).symm

theorem sum_matching_orders {A : Type*} [AddCommMonoid A] {S Q : ℕ} (hSQ : S ≤ Q) (b : ℕ → A) :
    (∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, if s = r then b r else 0) = ∑ s ∈ Icc 1 S, b s := by
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hQ : s ∈ Icc 1 Q := mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans hSQ⟩
  rw [sum_eq_single s]
  · simp
  · intro r _ hr
    exact if_neg fun he => hr he.symm
  · exact fun hc => False.elim (hc hQ)

set_option maxHeartbeats 1700000 in
theorem indexedSampleConvolution_defect {R : ℝ} (hR : 1 ≤ R) :
    letI := M.finiteIndex
    ∃ T ≥ R, ∃ K : ℝ≥0, ∃ C ≥ 0, ∀ {n : ℕ} (w : List (SignedLetter n)) (f l : (M.Index → ℝ) → ℂ)
      (Lf Ll Nf Nl : ℝ≥0) (P : ℕ → ℝ≥0), LipschitzWith Lf f → LipschitzWith Ll l →
      (∀ x, ‖f x‖ ≤ Nf) → (∀ x, ‖l x‖ ≤ Nl) → (∀ x, R < ‖x‖ → f x = 0 ∧ l x = 0) →
      (∀ r : ℕ, 0 < r → ∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm w r z‖ ≤ P r) →
      ∀ {Q S : ℕ}, S ≤ Q → ∀ {t D A : ℝ}, 1 ≤ t → (Q : ℝ)^2 ≤ t → 0 ≤ D → 0 ≤ A →
      (∀ x, let e := (∫ v, M.profileConvolutionIntegrand f l ⟨x⟩ v)-f x
        ‖e‖ ≤ A ∧ (D < ‖x‖ → e = 0)) →
      M.latticeL1 (fun z => M.indexedSampleConvolution (fun a => ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r a)
        (M.sampledProjectedCutoff t l S) ⟨z⟩-(∑ s ∈ Icc 1 S, M.liftedWordOrderSample w f t s z))
        ((C*(∑ r ∈ Icc 1 Q, (P r : ℝ)))*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(Q : ℝ)^(Fintype.card M.Index+3)/t+
          (2*D+1)^Fintype.card M.Index*A*(∑ s ∈ Icc 1 S, (P s : ℝ))) := by
  letI := M.finiteIndex
  obtain ⟨T,hT,K,C,hC,hPair⟩ := M.sampledPairOrderConvolution_error hR
  refine ⟨T,hT,K,C,hC,?_⟩
  intro n w f l Lf Ll Nf Nl P hf hl hNf hNl hS hWord Q S hSQ t D A ht hQt hD hA hReal
  let m := Fintype.card M.Index
  let B := (((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ))
  let H := (2*D+1)^m*A
  let F (r s : ℕ) (z : M.Index → ℤ) := M.sampledPairOrderConvolution w T t f l r s z-
    (if s = r then M.liftedWordOrderSample w f t r z else 0)
  let U (r : ℕ) := C*(P r : ℝ)*(Q : ℝ)^m*B*(Q : ℝ)^2/t
  let N (r s : ℕ) := U r+(if s = r then H*P r else 0)
  have hE (r) (hr : r ∈ Icc 1 Q) (s) (hs : s ∈ Icc 1 S) : M.latticeL1 (F r s) (N r s) := by
    have hrQ : (r : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hr).2
    have hsQ : (s : ℝ) ≤ Q := by exact_mod_cast ((mem_Icc.mp hs).2.trans hSQ)
    have hrs : (r*s : ℝ) ≤ (Q : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul hrQ hsQ (by positivity) (by positivity)
    refine M.latticeL1_mono (hPair (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 w f l Lf Ll Nf Nl (P r)
      hf hl hNf hNl hS (hWord r (mem_Icc.mp hr).1) ht (hrs.trans hQt) hD hA hReal) ?_
    change _ ≤ U r+(if s = r then H*(P r : ℝ) else 0)
    refine add_le_add ?_ (by rfl)
    dsimp only [U,B,m]
    gcongr
  have hAll : M.latticeL1 (fun z => ∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, F r s z)
      (∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, N r s) :=
    M.latticeL1_sum _ _ _ fun r hr => M.latticeL1_sum _ _ _ (hE r hr)
  have hK (z : M.Index → ℤ) : M.indexedSampleConvolution
      (fun a => ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r a) (M.sampledProjectedCutoff t l S) ⟨z⟩-
      (∑ s ∈ Icc 1 S, M.liftedWordOrderSample w f t s z) = ∑ r ∈ Icc 1 Q, ∑ s ∈ Icc 1 S, F r s z := by
    rw [M.indexedSampleConvolution_orders w f l (by linarith) (by linarith) Q S _
      (fun x hx => (hS x (hT.trans_lt hx)).1)]
    simp only [F,sum_sub_distrib,sum_matching_orders hSQ]
  simp_rw [hK]
  refine M.latticeL1_mono hAll ?_
  have hSum (r) : (∑ _s ∈ Icc 1 S, U r) ≤ (Q : ℝ)*U r := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    simp only [add_tsub_cancel_right,Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSQ) (by dsimp [U,B]; positivity)
  calc
    _ = (∑ r ∈ Icc 1 Q, ∑ _s ∈ Icc 1 S, U r)+∑ s ∈ Icc 1 S, H*(P s : ℝ) := by
      simp only [N,sum_add_distrib,sum_matching_orders hSQ]
    _ ≤ (∑ r ∈ Icc 1 Q, (Q : ℝ)*U r)+∑ s ∈ Icc 1 S, H*(P s : ℝ) :=
      add_le_add (sum_le_sum fun r _ => hSum r) le_rfl
    _ = _ := by
      have hDiag : (∑ s ∈ Icc 1 S, H*(P s : ℝ)) = H*(∑ s ∈ Icc 1 S, (P s : ℝ)) := by rw [mul_sum]
      rw [hDiag]
      congr 1
      have he (r) : (Q : ℝ)*U r = ((C*B*(Q : ℝ)^(m+3))/t)*(P r : ℝ) := by
        dsimp only [U]
        rw [pow_add]
        ring
      simp only [he,← mul_sum]
      change _ = C*(∑ r ∈ Icc 1 Q, (P r : ℝ))*B*(Q : ℝ)^(m+3)/t
      ring

theorem bound_kernelDefect_fromParts {A : Type*} [NormedRing A]
    (B P D : A) {E K R : ℝ} (hE : ‖B-P‖ ≤ E) (hK : ‖D‖ ≤ K) (hR : ‖P*D‖ ≤ R) :
    ‖B*D‖ ≤ E*K+R := by
  have hEq : B*D = (B-P)*D+P*D := by rw [sub_mul,sub_add_cancel]
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hE hK (norm_nonneg _) ((norm_nonneg _).trans hE))) hR)

theorem indexedSampleConvolution_count (k l : (M.Index → ℤ) → ℂ) {A B : ℝ}
    (hk : M.latticeL1 k A) (hl : M.latticeL1 l B) (g : M.Point ℤ) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    sampleConvolution Measure.count (fun a : M.Point ℤ => k a.coord) (fun a : M.Point ℤ => l a.coord) g =
      M.indexedSampleConvolution k l g := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  letI : Countable (M.Point ℤ) := e.symm.injective.countable
  let u (a : M.Point ℤ) := k a.coord*l (g*a⁻¹).coord
  have hSum : Summable (u ∘ e) := (M.indexedSampleConvolution_l1 k l hk hl).2 g
  have hi : Integrable u Measure.count := integrable_count_iff.mpr (e.summable_iff.mp hSum).norm
  change (∫ a, u a ∂Measure.count) = _
  rw [integral_countable hi]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  exact (e.tsum_eq u).symm

theorem latticeL1_sample_l2_sq (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ∀ f : M.Point ℤ → ℂ, Integrable (fun z => ‖f z‖^2) Measure.count →
      (∫ z, ‖leftSample Measure.count (fun a : M.Point ℤ => k a.coord) f z‖^2 ∂Measure.count) ≤
        A^2*(∫ z, ‖f z‖^2 ∂Measure.count) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  letI : Countable (M.Point ℤ) := e.symm.injective.countable
  letI : MeasurableMul₂ (M.Point ℤ) := ⟨measurable_of_countable _⟩
  letI : MeasurableInv (M.Point ℤ) := ⟨measurable_of_countable _⟩
  intro f hf
  let K (a : M.Point ℤ) := k a.coord
  have hS : Summable fun a => ‖K a‖ := e.summable_iff.mp hk.1
  have hi : Integrable K Measure.count := integrable_count_iff.mpr hS
  have hBound : (∫ a, ‖K a‖ ∂Measure.count) ≤ A := by
    rw [integral_countable hi.norm]
    simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    rw [← e.tsum_eq fun a => ‖K a‖]
    exact hk.2
  have h := (leftSample_l2_sq Measure.count hi (measurable_of_countable K) (measurable_of_countable f) hf).2
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hBound 2)
    (integral_nonneg fun _ => sq_nonneg _))


end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical NNReal ENNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

set_option maxHeartbeats 2600000 in
theorem projectedProfileSmoothing {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (w : List (SignedLetter n))
    (f : (M.Index → ℝ) → ℂ) (ρ : (M.Index → ℝ) → ℝ) (Lf Lρ Nf Nρ : ℝ≥0)
    (hf : letI := M.finiteIndex; LipschitzWith Lf f) (hρL : letI := M.finiteIndex; LipschitzWith Lρ ρ)
    (hρ : letI := M.finiteIndex; ContDiff ℝ 1 ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    (hNf : letI := M.finiteIndex; ∀ x, ‖f x‖ ≤ Nf) (hNρ : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hSupp : letI := M.finiteIndex; ∀ x, R < ‖x‖ → f x = 0 ∧ ρ x = 0)
    (P : ℕ → ℝ≥0) {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hWord : ∀ r : ℕ, 0 < r → ∀ z : M.Point ℤ, ‖M.canonicalWordOrderTerm w r z‖ ≤ P r)
    (hSum : ∀ Q : ℕ, (∑ r ∈ Icc 1 Q, (P r : ℝ)) ≤ P₀) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∃ p : ℕ, ∀ {Q S U : ℕ}, 2 ≤ Q → S ≤ Q → Q ≤ U → U ≤ 2*Q → R ≤ (Q : ℝ) →
      ∀ {t : ℝ}, (Q : ℝ)^p ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile U ρ x : ℂ)
      M.latticeL1 (fun z => M.indexedSampleConvolution (fun a => ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r a)
        (M.sampledProjectedCutoff t l S) ⟨z⟩-(∑ s ∈ Icc 1 S, M.liftedWordOrderSample w f t s z)) (C/(Q : ℝ)) := by
  letI := M.finiteIndex
  obtain ⟨_,_,K,C,hC,hDef⟩ := M.indexedSampleConvolution_defect hR
  obtain ⟨D,hD,J,hReal⟩ := M.realSmoothingDifference hR (zero_le_one.trans hR) ρ hρ hρ₀
    (fun x hx => (hSupp x hx).2) hρM
  let m := Fintype.card M.Index
  let e := M.homogeneousDimension+d
  let E : ℝ := (Nρ : ℝ)*Lf+(Nf : ℝ)*Lρ*K
  let H : ℝ := (2*D+1)^m*((J : ℝ)*Lf*R)*P₀
  let G : ℝ := C*P₀*E*(2 : ℝ)^e
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hD₀ : 0 ≤ D := hR₀.trans hD
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let p := e+m+4
  refine ⟨G+H,add_nonneg hG hH,p,?_⟩
  intro Q S U hQ hSQ hQU hU hRQ t ht l
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQU' : (Q : ℝ) ≤ U := by exact_mod_cast hQU
  have hU₁ := hQ₁.trans hQU'
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht
  have htQ : (Q : ℝ)^2 ≤ t := (pow_le_pow_right₀ hQ₁ (by dsimp [p]; omega)).trans ht
  have hU' : (U : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hU
  let u : ℝ≥0 := U
  have hu : 1 ≤ u := hU₁
  let Ll : ℝ≥0 := u^M.homogeneousDimension*(Lρ*u^d)
  let Nl : ℝ≥0 := u^M.homogeneousDimension*Nρ
  have hL : LipschitzWith Ll l := by
    have h := M.dilatedProfile_lipschitz u hu ρ hρL
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,show l x-l y = ((M.dilatedProfile U ρ x-M.dilatedProfile U ρ y : ℝ) : ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real]
    exact h.norm_sub_le x y
  have hN (x) : ‖l x‖ ≤ Nl := by
    change ‖(M.dilatedProfile U ρ x : ℂ)‖ ≤ _
    rw [Complex.norm_real,dilatedProfile,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hNρ _) (by positivity)
  have hS (x) (hx : R < ‖x‖) : f x = 0 ∧ l x = 0 := by
    refine ⟨(hSupp x hx).1,?_⟩
    change (M.dilatedProfile U ρ x : ℂ) = 0
    rw [M.dilatedProfile_zero_outside hU₁ (by linarith) ρ (fun y hy => (hSupp y hy).2) x hx,Complex.ofReal_zero]
  let A : ℝ := (J : ℝ)*Lf*(R/(U : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hReal' := hReal hU₁ (hRQ.trans hQU') f Lf Nf hf hNf (fun x hx => (hSupp x hx).1)
  have h := hDef w f l Lf Ll Nf Nl P hf hL hNf hN hS hWord hSQ ht₁ htQ hD₀ hA hReal'
  refine M.latticeL1_mono h ?_
  have hQN : 0 < (Q : ℝ) := zero_lt_one.trans_le hQ₁
  have hLscale : ((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ) ≤ E*(2*(Q : ℝ))^e := by
    calc
      _ ≤ E*(U : ℝ)^e := by
        simp only [Nl,Ll,E,e,u,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]
        have hpow : (U : ℝ)^M.homogeneousDimension ≤ (U : ℝ)^M.homogeneousDimension*(U : ℝ)^d :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU₁)
        nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Nρ : ℝ)*Lf by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU' _) hE
  have hSmall : (C*(∑ r ∈ Icc 1 Q, (P r : ℝ)))*((Nl*Lf+Nf*Ll*K : ℝ≥0) : ℝ)*(Q : ℝ)^(m+3)/t ≤ G/Q := by
    calc
      _ ≤ (C*P₀)*(E*(2*(Q : ℝ))^e)*(Q : ℝ)^(m+3)/t := by gcongr; exact hSum Q
      _ = G*(Q : ℝ)^(e+(m+3))/t := by simp only [G,mul_pow,pow_add]; ring
      _ ≤ G*(Q : ℝ)^(e+(m+3))/(Q : ℝ)^p := div_le_div_of_nonneg_left (by positivity) (by positivity) ht
      _ = _ := by
        have hExp : p = e+(m+3)+1 := by dsimp [p]; omega
        rw [hExp,pow_succ]
        field_simp
  have hRealSmall : (2*D+1)^m*A*(∑ s ∈ Icc 1 S, (P s : ℝ)) ≤ H/Q := by
    have hRatio : R/(U : ℝ) ≤ R/(Q : ℝ) := div_le_div_of_nonneg_left (by linarith) hQN hQU'
    calc
      _ ≤ (2*D+1)^m*((J : ℝ)*Lf*(R/(Q : ℝ)))*P₀ := by dsimp only [A]; gcongr; exact hSum S
      _ = _ := by dsimp only [H]; ring
  exact (add_le_add hSmall hRealSmall).trans_eq (add_div _ _ _).symm

theorem projectedCutoff_mass {R : ℝ} (hR : 1 ≤ R) (ρ : (M.Index → ℝ) → ℝ) {L : ℝ≥0}
    (hL : letI := M.finiteIndex; LipschitzWith L ρ) (hρ : ∀ x, 0 ≤ ρ x)
    (hS : letI := M.finiteIndex; ∀ x, R < ‖x‖ → ρ x = 0)
    (hM : letI := M.finiteIndex; (∫ x, ρ x) = 1) :
    letI := M.finiteIndex
    ∃ C ≥ (1 : ℝ), ∀ {U S : ℕ}, 1 ≤ U → ∀ {t : ℝ}, C*(U : ℝ)^(M.homogeneousDimension+d) ≤ t →
      let l (x : M.Index → ℝ) := (M.dilatedProfile U ρ x : ℂ)
      M.latticeL1 (M.sampledProjectedCutoff t l S) ((S : ℝ)^(Fintype.card M.Index+1)*2) := by
  letI := M.finiteIndex
  let A := (2*(R+1))^Fintype.card M.Index
  let C : ℝ := 1+A*L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg hA L.property)
  refine ⟨C,hC,?_⟩
  intro U S hU t ht l
  let u : ℝ≥0 := U
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hu : 1 ≤ u := hU'
  have ht₁ : 1 ≤ t := (one_le_pow₀ hU').trans ((le_mul_of_one_le_left (by positivity) hC).trans ht)
  let f := M.dilatedProfile (U : ℝ) ρ
  let Lq : ℝ≥0 := u^M.homogeneousDimension*(L*u^d)
  have hLip : LipschitzWith Lq f := M.dilatedProfile_lipschitz u hu ρ hL
  have hZero : ∀ x, R < ‖x‖ → f x = 0 := M.dilatedProfile_zero_outside hU' (by linarith) ρ hS
  have hInt : (∫ x, f x) = 1 :=
    (M.integral_dilatedProfile (zero_lt_one.trans_le hU') ρ hL.continuous.measurable).trans hM
  obtain ⟨hSummable,hBound⟩ := M.sampledPositiveProfile_l1 (by linarith : 0 ≤ R) f hLip hZero
    (fun x => mul_nonneg (pow_nonneg (by positivity) _) (hρ _)) hInt ht₁
  have hLq : (Lq : ℝ) = (L : ℝ)*(U : ℝ)^(M.homogeneousDimension+d) := by
    simp only [Lq,u,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,pow_add]; ring
  have hTop : A*(Lq : ℝ) ≤ t := by
    rw [hLq,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show A*(L : ℝ) ≤ C by dsimp [C]; linarith) (by positivity)).trans ht
  have hSmall : (Lq : ℝ)/t*A ≤ 1 := by
    rw [show (Lq : ℝ)/t*A = (A*Lq)/t by ring,div_le_one (zero_lt_one.trans_le ht₁)]
    exact hTop
  apply M.sampledProjectedCutoff_l1
  exact ⟨hSummable,hBound.trans (by change 1+(Lq : ℝ)/t*A ≤ 2; linarith)⟩

theorem poweredKernelDefects {Q : ℕ} {E B₀ A D C₁ C₂ C₃ : ℝ} (k P W σ σ₁ σ₂ : (M.Index → ℤ) → ℂ)
    (hk : M.latticeL1 k A) (hP : M.latticeL1 P A)
    (hσ : M.latticeL1 σ B₀) (hσ₁ : M.latticeL1 σ₁ D) (hσ₂ : M.latticeL1 σ₂ D)
    (hErr : M.latticeL1 (fun z => k z-P z) E)
    (hProj : M.latticeL1 (fun z => M.indexedSampleConvolution P σ ⟨z⟩-P z) (C₁/(Q : ℝ)))
    (hLo : M.latticeL1 (fun z => M.indexedSampleConvolution P σ₁ ⟨z⟩-W z) (C₂/(Q : ℝ)))
    (hHi : M.latticeL1 (fun z => M.indexedSampleConvolution P σ₂ ⟨z⟩-W z) (C₃/(Q : ℝ))) :
    M.latticeL1 (fun z => k z-M.indexedSampleConvolution k σ ⟨z⟩) (E+E*B₀+C₁/(Q : ℝ)) ∧
    M.latticeL1 (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-M.indexedSampleConvolution k σ₁ ⟨z⟩)
      (2*E*D+(C₂+C₃)/(Q : ℝ)) := by
  have h₁ := M.indexedSampleConvolution_defect_transfer k P σ P hk hP hσ hErr hProj
  have h₂ := M.indexedSampleConvolution_defect_transfer k P σ₁ W hk hP hσ₁ hErr hLo
  have h₃ := M.indexedSampleConvolution_defect_transfer k P σ₂ W hk hP hσ₂ hErr hHi
  constructor
  · have h := M.latticeL1_sub hErr h₁
    simp only [sub_sub_sub_cancel_right] at h
    convert h using 1 <;> ring
  · have h := M.latticeL1_sub h₃ h₂
    simp only [sub_sub_sub_cancel_right] at h
    convert h using 1 <;> ring

theorem scaledKernelDefects {Q m : ℕ} (hQ : 1 ≤ Q) {A E C : ℝ} (hE : 0 ≤ E)
    (k P W σ σ₁ σ₂ : (M.Index → ℤ) → ℂ)
    (hk : M.latticeL1 k A) (hP : M.latticeL1 P A)
    (hσ : M.latticeL1 σ ((Q : ℝ)^(m+1)*2)) (hσ₁ : M.latticeL1 σ₁ 2) (hσ₂ : M.latticeL1 σ₂ 2)
    (hErr : M.latticeL1 (fun z => k z-P z) (E/(Q : ℝ)^(m+2)))
    (hProj : M.latticeL1 (fun z => M.indexedSampleConvolution P σ ⟨z⟩-P z) (C/(Q : ℝ)))
    (hLo : M.latticeL1 (fun z => M.indexedSampleConvolution P σ₁ ⟨z⟩-W z) (C/(Q : ℝ)))
    (hHi : M.latticeL1 (fun z => M.indexedSampleConvolution P σ₂ ⟨z⟩-W z) (C/(Q : ℝ))) :
    M.latticeL1 (fun z => k z-M.indexedSampleConvolution k σ ⟨z⟩) ((3*E+C)/(Q : ℝ)) ∧
    M.latticeL1 (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-M.indexedSampleConvolution k σ₁ ⟨z⟩)
      ((4*E+2*C)/(Q : ℝ)) := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ := zero_lt_one.trans_le hQ'
  have hPow : (Q : ℝ) ≤ (Q : ℝ)^(m+2) := by
    simpa using pow_le_pow_right₀ hQ' (show 1 ≤ m+2 by omega)
  have hSmall := div_le_div_of_nonneg_left hE hQ₀ hPow
  have he : E/(Q : ℝ)^(m+2)*((Q : ℝ)^(m+1)*2) = 2*E/(Q : ℝ) := by
    rw [show m+2 = (m+1)+1 by omega,pow_succ]
    field_simp
  obtain ⟨h₁,h₂⟩ := M.poweredKernelDefects k P W σ σ₁ σ₂ hk hP hσ hσ₁ hσ₂ hErr hProj hLo hHi
  constructor
  · rw [he] at h₁
    refine M.latticeL1_mono h₁ ?_
    calc
      _ ≤ E/(Q : ℝ)+2*E/(Q : ℝ)+C/(Q : ℝ) := add_le_add (add_le_add hSmall le_rfl) le_rfl
      _ = _ := by ring
  · refine M.latticeL1_mono h₂ ?_
    calc
      _ ≤ 2*(E/(Q : ℝ))*2+(C+C)/(Q : ℝ) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 3000000 in
/-- The longer horizontal normal word permits the use of counting-measure
kernel bounds for both defects. The word is fixed before the cutoff is chosen. -/
theorem poweredDefect_kernel [M.AxisLaws] [M.BracketLaws]
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (Lρ Nρ : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith Lρ ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {Rρ : ℝ} (hρS : letI := M.finiteIndex; ∀ x, Rρ < ‖x‖ → ρ x = 0) :
    letI := M.finiteIndex
    ∃ (m n : ℕ) (he : 4*m = n+1), (∃ j : ℕ, m = 2^j) ∧
      ∃ C ≥ (1 : ℝ), ∃ p : ℕ, ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
      let k := fun z : M.Index → ℤ => M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩
      let s (u j : ℕ) := M.sampledProjectedCutoff t (fun x => (M.dilatedProfile u ρ x : ℂ)) j
      M.latticeL1 k 1 ∧ M.latticeL1 (s Q Q) ((Q : ℝ)^(Fintype.card M.Index+1)*2) ∧
      M.latticeL1 (s Q 1) 2 ∧ M.latticeL1 (s (2*Q) 1) 2 ∧
      M.latticeL1 (fun z => k z-M.indexedSampleConvolution k (s Q Q) ⟨z⟩) (C/(Q : ℝ)) ∧
      M.latticeL1 (fun z => M.indexedSampleConvolution k (s (2*Q) 1) ⟨z⟩-
        M.indexedSampleConvolution k (s Q 1) ⟨z⟩) (C/(Q : ℝ)) := by
  letI := M.finiteIndex
  let h := Fintype.card M.Index
  let a := h+2
  obtain ⟨m,n,he,hm,hSmooth,hCompact,⟨A,hA,hDecay⟩,E,hE,hApprox⟩ :=
    M.poweredApproximation_kernel_exponent a ψ hψd hψ h0 hB hψS
  let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
  let f := M.wordDensity w (horizontalWeight ψ (n+1))
  have hfC : HasCompactSupport f := hCompact
  have hfD : ContDiff ℝ 1 f := hSmooth
  obtain ⟨R₀,hR₀⟩ := hfC.isCompact.isBounded.exists_norm_le
  let R := max 1 (max Rρ R₀)
  have hR : 1 ≤ R := le_max_left _ _
  have hS (x : M.Index → ℝ) (hx : R < ‖x‖) : f x = 0 ∧ ρ x = 0 := by
    refine ⟨?_,hρS x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)⟩
    by_contra hn
    exact hx.not_ge ((hR₀ x (subset_tsupport _ hn)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Lf,hfL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfC hfD one_ne_zero
  obtain ⟨N,hN⟩ := hfC.exists_bound_of_continuous hfD.continuous
  let Nf : ℝ≥0 := ⟨max N 0,le_max_right _ _⟩
  have hfN (x) : ‖f x‖ ≤ Nf := (hN x).trans (le_max_left _ _)
  let P (r : ℕ) : ℝ≥0 := ⟨A/(r : ℝ)^a,by positivity⟩
  have hPsum : Summable fun r : ℕ => (P r : ℝ) := by
    have hS' := (Real.summable_nat_pow_inv (p := a)).mpr (by dsimp [a]; omega)
    change Summable fun r : ℕ => A/(r : ℝ)^a
    simpa only [div_eq_mul_inv] using hS'.mul_left A
  let P₀ := ∑' r : ℕ, (P r : ℝ)
  have hP₀ : 0 ≤ P₀ := tsum_nonneg fun r => (P r).property
  obtain ⟨C₁,hC₁,p₁,hSmoothCutoff⟩ := M.projectedProfileSmoothing hR w f ρ Lf Lρ Nf Nρ hfL hρL
    hρd hρ hρM hfN hρN hS P hP₀ (fun _ hr z => hDecay hr z)
    (fun Q => hPsum.sum_le_tsum (Icc 1 Q) fun r _ => (P r).property)
  obtain ⟨C₂,hC₂,hMass⟩ := M.projectedCutoff_mass hR ρ hρL hρ (fun x hx => (hS x hx).2) hρM
  let b := M.homogeneousDimension+d
  let p := max (max 4 a) (max p₁ b)
  let C := max (max (1 : ℝ) (C₂*2^b)) (max (max (3*E+C₁) (4*E+2*C₁)) (R*(1+2*R^(h+1)+4)))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨m,n,he,hm,C,hC,p,?_⟩
  intro Q hQ t ht _ k s
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have ht_p : (Q : ℝ)^p ≤ t := ((le_mul_of_one_le_left (by positivity) hC)).trans ht
  have ht₁ : 1 ≤ t := (one_le_pow₀ hQ₁).trans ht_p
  have hSample := sampledHorizontalMass_pos ψ hB (zero_le_one.trans ht₁) hψ h0
  have hk : M.latticeL1 k 1 := by
    obtain ⟨hs,heq⟩ := M.normalizedHorizontalWordFiber_norm_sum w ψ hψ hSample
    exact ⟨hs,heq.le⟩
  have hMassScale (u : ℕ) (hu : u ≤ 2*Q) : C₂*(u : ℝ)^b ≤ t := by
    have hu' : (u : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hu
    calc
      _ ≤ C₂*(2*(Q : ℝ))^b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' _) (by linarith)
      _ = C₂*2^b*(Q : ℝ)^b := by rw [mul_pow,mul_assoc]
      _ ≤ C*(Q : ℝ)^p := mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (pow_le_pow_right₀ hQ₁ ((le_max_right _ _).trans (le_max_right _ _))) (by positivity) (by linarith)
      _ ≤ _ := ht
  have hσ : M.latticeL1 (s Q Q) ((Q : ℝ)^(h+1)*2) :=
    hMass (by omega) (hMassScale Q (by omega))
  have hσ₁ : M.latticeL1 (s Q 1) 2 := by
    simpa only [Nat.cast_one,one_pow,one_mul] using hMass (S := 1) (by omega : 1 ≤ Q) (hMassScale Q (by omega))
  have hσ₂ : M.latticeL1 (s (2*Q) 1) 2 := by
    simpa only [Nat.cast_one,one_pow,one_mul] using hMass (S := 1) (by omega : 1 ≤ 2*Q) (hMassScale (2*Q) le_rfl)
  refine ⟨hk,hσ,hσ₁,hσ₂,?_⟩
  by_cases hRQ : R ≤ (Q : ℝ)
  · let v (z : M.Index → ℤ) := ∑ r ∈ Icc 1 Q, M.liftedWordOrderSample w f t r z
    let W (z : M.Index → ℤ) := ∑ r ∈ Icc 1 1, M.liftedWordOrderSample w f t r z
    let error := E/(Q : ℝ)^a
    have hErr : M.latticeL1 (fun z => k z-v z) error := by
      have h' := hApprox hQ ((pow_le_pow_right₀ hQ₁ (le_max_left _ _)).trans ht_p)
      simpa only [latticeL1,M.liftedWordDensity_eq_sum,w,f,k,v,error] using h'
    have hv : M.latticeL1 v (1+error) := by
      simpa only [sub_sub_cancel] using M.latticeL1_sub hk hErr
    have hError₀ : 0 ≤ error := by dsimp [error]; positivity
    have hk' := M.latticeL1_mono hk (le_add_of_nonneg_right hError₀)
    have ht_smooth : (Q : ℝ)^p₁ ≤ t := (pow_le_pow_right₀ hQ₁
      ((le_max_left _ _).trans (le_max_right _ _))).trans ht_p
    obtain ⟨h₁,h₂⟩ := M.scaledKernelDefects (by omega : 1 ≤ Q) hE k v W (s Q Q) (s Q 1) (s (2*Q) 1)
      hk' hv hσ hσ₁ hσ₂ hErr (hSmoothCutoff hQ le_rfl le_rfl (by omega) hRQ ht_smooth)
      (hSmoothCutoff hQ (by omega) le_rfl (by omega) hRQ ht_smooth)
      (hSmoothCutoff hQ (by omega) (by omega) le_rfl hRQ ht_smooth)
    exact ⟨M.latticeL1_mono h₁ (div_le_div_of_nonneg_right ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity)),
      M.latticeL1_mono h₂ (div_le_div_of_nonneg_right ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))⟩
  · have hQR : (Q : ℝ) ≤ R := le_of_not_ge hRQ
    have hTop : R*(1+2*R^(h+1)+4) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hLimit : 1+2*R^(h+1)+4 ≤ C/(Q : ℝ) := by
      rw [le_div_iff₀ (zero_lt_one.trans_le hQ₁)]
      exact (mul_le_mul_of_nonneg_left hQR (by positivity)).trans (by rwa [mul_comm])
    have hS₀ := (M.indexedSampleConvolution_l1 k (s Q Q) hk hσ).1
    have hS₁ := (M.indexedSampleConvolution_l1 k (s Q 1) hk hσ₁).1
    have hS₂ := (M.indexedSampleConvolution_l1 k (s (2*Q) 1) hk hσ₂).1
    refine ⟨M.latticeL1_mono (M.latticeL1_sub hk hS₀) ?_, M.latticeL1_mono (M.latticeL1_sub hS₂ hS₁) ?_⟩
    · refine le_trans ?_ hLimit
      simp only [one_mul,mul_comm (2 : ℝ) ((Q : ℝ)^(h+1))]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQR (h+1)) (by norm_num : (0 : ℝ) ≤ 2)]
    · exact le_trans (by simp only [one_mul]; linarith [pow_nonneg (zero_le_one.trans hR) (h+1)]) hLimit
end NilpotentActions.GradedModel
end

noncomputable section
open MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem latticeL1_integrable_count (k : (M.Index → ℤ) → ℂ) {A : ℝ} (hk : M.latticeL1 k A) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    Integrable (fun x : M.Point ℤ => k x.coord) Measure.count := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  let e : (M.Index → ℤ) ≃ M.Point ℤ := ⟨fun z => ⟨z⟩,fun z => z.coord,fun _ => rfl,by intro x; cases x; rfl⟩
  letI : Countable (M.Point ℤ) := e.symm.injective.countable
  exact integrable_count_iff.mpr (e.summable_iff.mp hk.1)

theorem countL2_pointwise_bound (f : M.Point ℤ → ℂ) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    Integrable (fun z => ‖f z‖^2) Measure.count → ∀ x,
      ‖f x‖ ≤ Real.sqrt (∫ z, ‖f z‖^2 ∂Measure.count) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : Countable (M.Point ℤ) := (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) by
    intro x y h; cases x; cases y; cases h; rfl).countable
  intro hf x
  have hSum : Summable (fun z => ‖f z‖^2) := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using integrable_count_iff.mp hf
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),integral_countable hf]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  simpa using hSum.sum_le_tsum ({x} : Finset (M.Point ℤ)) (fun z _ => sq_nonneg _)

theorem countKernelPair_integrable (k f : M.Point ℤ → ℂ) {A : ℝ} (g : M.Point ℤ) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    Integrable k Measure.count → (∀ x, ‖f x‖ ≤ A) →
      Integrable (fun x => k x*f (x*g)) Measure.count := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : Countable (M.Point ℤ) := (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) by
    intro x y h; cases x; cases y; cases h; rfl).countable
  intro hk hf
  apply (hk.norm.mul_const A).mono' (measurable_of_countable _).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

set_option maxHeartbeats 1600000 in
theorem latticeL1_defects_to_countL2 (k σ σ₁ σ₂ : (M.Index → ℤ) → ℂ) {U V V₁ V₂ A : ℝ}
    (hk : M.latticeL1 k U) (hσ : M.latticeL1 σ V) (hσ₁ : M.latticeL1 σ₁ V₁) (hσ₂ : M.latticeL1 σ₂ V₂)
    (h₁ : M.latticeL1 (fun z => k z-M.indexedSampleConvolution k σ ⟨z⟩) A)
    (h₂ : M.latticeL1 (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-M.indexedSampleConvolution k σ₁ ⟨z⟩) A) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    let S (l : (M.Index → ℤ) → ℂ) := leftSample Measure.count (fun a : M.Point ℤ => l a.coord)
    ∀ f : M.Point ℤ → ℂ, Integrable (fun z => ‖f z‖^2) Measure.count →
      (∫ z, ‖S k (fun x => f x-S σ f x) z‖^2 ∂Measure.count) ≤ A^2*(∫ z, ‖f z‖^2 ∂Measure.count) ∧
      (∫ z, ‖S k (fun x => S σ₂ f x-S σ₁ f x) z‖^2 ∂Measure.count) ≤ A^2*(∫ z, ‖f z‖^2 ∂Measure.count) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  letI : MeasurableSingletonClass (M.Point ℤ) := ⟨fun _ => trivial⟩
  letI : Countable (M.Point ℤ) := (show Function.Injective (GradedModel.Point.coord : M.Point ℤ → M.Index → ℤ) by
    intro x y h; cases x; cases y; cases h; rfl).countable
  letI : MeasurableMul₂ (M.Point ℤ) := ⟨measurable_of_countable _⟩
  letI : MeasurableInv (M.Point ℤ) := ⟨measurable_of_countable _⟩
  intro S f hf
  let F := Real.sqrt (∫ z, ‖f z‖^2 ∂Measure.count)
  have hF : ∀ z, ‖f z‖ ≤ F := M.countL2_pointwise_bound f hf
  have hkI := M.latticeL1_integrable_count k hk
  have hSBound (l : (M.Index → ℤ) → ℂ) {V : ℝ} (hl : M.latticeL1 l V) (g : M.Point ℤ) :
      ‖S l f g‖ ≤ (∫ x : M.Point ℤ, ‖l x.coord‖ ∂Measure.count)*F :=
    norm_leftSample_le Measure.count _ f (M.latticeL1_integrable_count l hl) hF g
  have hComp (l : (M.Index → ℤ) → ℂ) {V : ℝ} (hl : M.latticeL1 l V) (g : M.Point ℤ) :
      S k (S l f) g = S (fun z => M.indexedSampleConvolution k l ⟨z⟩) f g := by
    have hh := leftSample_comp Measure.count hkI (M.latticeL1_integrable_count l hl)
      (measurable_of_countable f) (Real.sqrt_nonneg _) hF g
    change S k (S l f) g = _ at hh
    rw [hh]
    have hConv : sampleConvolution Measure.count (fun x : M.Point ℤ => k x.coord) (fun x : M.Point ℤ => l x.coord) =
        fun x => M.indexedSampleConvolution k l ⟨x.coord⟩ := by
      funext x
      have hmk : (⟨x.coord⟩ : M.Point ℤ) = x := by cases x; rfl
      rw [hmk,M.indexedSampleConvolution_count k l hk hl]
    rw [hConv]
  have hInputSub (f₁ f₂ : M.Point ℤ → ℂ) {F₁ F₂ : ℝ} (hF₁ : ∀ x, ‖f₁ x‖ ≤ F₁) (hF₂ : ∀ x, ‖f₂ x‖ ≤ F₂)
      (x : M.Point ℤ) : S k (fun z => f₁ z-f₂ z) x = S k f₁ x-S k f₂ x := by
    change (∫ a : M.Point ℤ, k a.coord*(f₁ (a*x)-f₂ (a*x)) ∂Measure.count) = _
    simp only [mul_sub]
    exact integral_sub (M.countKernelPair_integrable _ f₁ x hkI hF₁) (M.countKernelPair_integrable _ f₂ x hkI hF₂)
  have hKernelSub (l v : (M.Index → ℤ) → ℂ) {D E : ℝ} (hl : M.latticeL1 l D) (hv : M.latticeL1 v E)
      (x : M.Point ℤ) : S (fun z => l z-v z) f x = S l f x-S v f x := by
    change (∫ a : M.Point ℤ, (l a.coord-v a.coord)*f (a*x) ∂Measure.count) = _
    simp only [sub_mul]
    exact integral_sub (M.countKernelPair_integrable _ f x (M.latticeL1_integrable_count l hl) hF)
      (M.countKernelPair_integrable _ f x (M.latticeL1_integrable_count v hv) hF)
  have hEq₁ (x : M.Point ℤ) : S k (fun z => f z-S σ f z) x =
      S (fun z => k z-M.indexedSampleConvolution k σ ⟨z⟩) f x := by
    rw [hInputSub _ _ hF (hSBound σ hσ),hComp σ hσ,hKernelSub k _ hk (M.indexedSampleConvolution_l1 k σ hk hσ).1]
  have hEq₂ (x : M.Point ℤ) : S k (fun z => S σ₂ f z-S σ₁ f z) x =
      S (fun z => M.indexedSampleConvolution k σ₂ ⟨z⟩-M.indexedSampleConvolution k σ₁ ⟨z⟩) f x := by
    rw [hInputSub _ _ (hSBound σ₂ hσ₂) (hSBound σ₁ hσ₁),hComp σ₂ hσ₂,hComp σ₁ hσ₁,
      hKernelSub _ _ (M.indexedSampleConvolution_l1 k σ₂ hk hσ₂).1 (M.indexedSampleConvolution_l1 k σ₁ hk hσ₁).1]
  simp only [hEq₁,hEq₂]
  exact ⟨M.latticeL1_sample_l2_sq _ h₁ f hf,M.latticeL1_sample_l2_sq _ h₂ f hf⟩

set_option maxHeartbeats 1800000 in
theorem poweredDefect [M.AxisLaws] [M.BracketLaws]
    (ψ : ℝ → ℝ) (hψd : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ ψ x) (h0 : ψ 0 = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψS : ∀ x, B < |x| → ψ x = 0)
    (ρ : (M.Index → ℝ) → ℝ) (Lρ Nρ : ℝ≥0) (hρd : letI := M.finiteIndex; ContDiff ℝ 1 ρ)
    (hρL : letI := M.finiteIndex; LipschitzWith Lρ ρ) (hρ : ∀ x, 0 ≤ ρ x) (hρN : ∀ x, ‖ρ x‖ ≤ Nρ)
    (hρM : letI := M.finiteIndex; (∫ x, ρ x) = 1)
    {Rρ : ℝ} (hρS : letI := M.finiteIndex; ∀ x, Rρ < ‖x‖ → ρ x = 0) :
    letI := M.finiteIndex
    letI : MeasurableSpace (M.Point ℤ) := ⊤
    ∃ m : ℕ, (∃ j : ℕ, m = 2^j) ∧ ∃ C ≥ (1 : ℝ), ∃ p : ℕ,
      ∀ {Q : ℕ}, 2 ≤ Q → ∀ {t : ℝ}, C*(Q : ℝ)^p ≤ t →
      let Bm := (M.sampledHorizontalInverse ψ B t ∘ M.sampledHorizontalAverage ψ B t)^[m]
      let S (u j : ℕ) := leftSample Measure.count
        (fun a : M.Point ℤ => M.sampledProjectedCutoff t (fun x => (M.dilatedProfile u ρ x : ℂ)) j a.coord)
      ∀ f : M.Point ℤ → ℂ, Integrable (fun z => ‖f z‖^2) Measure.count →
        (∫ z, ‖Bm (fun x => f x-S Q Q f x) z‖^2 ∂Measure.count) ≤ (C/(Q : ℝ))^2*(∫ z, ‖f z‖^2 ∂Measure.count) ∧
        (∫ z, ‖Bm (fun x => S (2*Q) 1 f x-S Q 1 f x) z‖^2 ∂Measure.count) ≤ (C/(Q : ℝ))^2*(∫ z, ‖f z‖^2 ∂Measure.count) := by
  letI := M.finiteIndex
  letI : MeasurableSpace (M.Point ℤ) := ⊤
  obtain ⟨m,n,he,hm,C,hC,p,h⟩ := M.poweredDefect_kernel ψ hψd hψ h0 hB hψS ρ Lρ Nρ hρd hρL hρ hρN hρM hρS
  refine ⟨m,hm,C,hC,p,?_⟩
  intro Q hQ t ht Bm S f hf
  let w := (horizontalNormalWord m).map (SignedLetter.reindex (Fin.cast he))
  let k (z : M.Index → ℤ) := M.normalizedHorizontalWordFiber w ψ t B ⟨z⟩
  let s (u j : ℕ) := M.sampledProjectedCutoff t (fun x => (M.dilatedProfile u ρ x : ℂ)) j
  obtain ⟨hK,hσ,hσ₁,hσ₂,h₁,h₂⟩ := h hQ ht
  have hOp := M.latticeL1_defects_to_countL2 k (s Q Q) (s Q 1) (s (2*Q) 1) hK hσ hσ₁ hσ₂ h₁ h₂ f hf
  have hNorm (v : M.Point ℤ → ℂ) (x : M.Point ℤ) :
      leftSample Measure.count (fun a : M.Point ℤ => k a.coord) v x = Bm v x :=
    M.normalizedHorizontalWordFiber_normalPower he ψ B t v x
  simp only [hNorm] at hOp
  exact hOp

end NilpotentActions.GradedModel
end
