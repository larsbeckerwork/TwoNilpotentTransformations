module

public import Nilpotent.Applications.PolynomialOrbits
public import Nilpotent.Arithmetic.WordDecay

/-!
# Fourier tails
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

variable {ι : Type*} [Fintype ι]

def meshNode (h a : ι → ℝ) (m : ι → ℤ) : ι → ℝ :=
  fun i => a i+h i*(m i : ℝ)

def meshCell (h a : ι → ℝ) (m : ι → ℤ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (meshNode h a m i) (meshNode h a m i+h i))

theorem measurableSet_meshCell (h a : ι → ℝ) (m : ι → ℤ) : MeasurableSet (meshCell h a m) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

theorem meshCell_volume (h a : ι → ℝ) (m : ι → ℤ) (hh : ∀ i, 0 ≤ h i) :
    volume (meshCell h a m) = ENNReal.ofReal (∏ i, h i) := by
  rw [meshCell,Real.volume_pi_Ico,ENNReal.ofReal_prod_of_nonneg (fun i _ => hh i)]
  simp

theorem meshCell_existsUnique (h a : ι → ℝ) (hh : ∀ i, 0 < h i) (x : ι → ℝ) :
    ∃! m : ι → ℤ, x ∈ meshCell h a m := by
  let m (i : ι) := ⌊(x i-a i)/h i⌋
  have hi (i : ι) : x i ∈ Set.Ico (meshNode h a m i) (meshNode h a m i+h i) := by
    have hlo := Int.floor_le ((x i-a i)/h i)
    have hhi := Int.lt_floor_add_one ((x i-a i)/h i)
    have hlo' := (le_div_iff₀ (hh i)).mp hlo
    have hhi' := (div_lt_iff₀ (hh i)).mp hhi
    exact ⟨by dsimp [meshNode,m]; linarith,by dsimp [meshNode,m]; linarith⟩
  refine ⟨m,fun i _ => hi i,?_⟩
  intro u hu
  funext i
  obtain ⟨h₀,h₁⟩ := hu i (Set.mem_univ i)
  change u i = ⌊(x i-a i)/h i⌋
  symm
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ (hh i)).mpr (by dsimp [meshNode] at h₀; linarith),
    (div_lt_iff₀ (hh i)).mpr (by dsimp [meshNode] at h₁; linarith)⟩

theorem meshCell_norm_sub_node (h a : ι → ℝ) (m : ι → ℤ)
    {ε : ℝ} (hε : 0 ≤ ε) (hh : ∀ i, h i ≤ ε) {x : ι → ℝ} (hx : x ∈ meshCell h a m) :
    ‖x-meshNode h a m‖ ≤ ε := by
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro i
  obtain ⟨h₀,h₁⟩ := hx i (Set.mem_univ i)
  change |x i-meshNode h a m i| ≤ ε
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
  exact (sub_lt_iff_lt_add.mpr (by rwa [add_comm] : x i < h i+meshNode h a m i)).le.trans (hh i)

theorem meshCell_lipschitz_error {F : (ι → ℝ) → ℂ} {L : NNReal} (hF : LipschitzWith L F)
    (h a : ι → ℝ) (m : ι → ℤ) (hh₀ : ∀ i, 0 ≤ h i)
    {ε : ℝ} (hε : 0 ≤ ε) (hh : ∀ i, h i ≤ ε) :
    ‖(∫ x in meshCell h a m, F x)-(∏ i, (h i : ℂ))*F (meshNode h a m)‖ ≤
      (L : ℝ)*ε*(∏ i, h i) := by
  let S := meshCell h a m
  have hS : MeasurableSet S := measurableSet_meshCell h a m
  have hvol : volume S = ENNReal.ofReal (∏ i, h i) := meshCell_volume h a m hh₀
  have hfin : volume S < ∞ := hvol.trans_lt ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure ((volume : Measure (ι → ℝ)).restrict S) :=
    ⟨by rwa [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]⟩
  have hInt : IntegrableOn F S := by
    let C := ‖F (meshNode h a m)‖+(L : ℝ)*ε
    apply Integrable.of_bound hF.continuous.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hS] with x hx
    calc
      ‖F x‖ ≤ ‖F (meshNode h a m)‖+‖F x-F (meshNode h a m)‖ := norm_le_insert' _ _
      _ ≤ C := add_le_add_right ((hF.norm_sub_le x _).trans
        (mul_le_mul_of_nonneg_left (meshCell_norm_sub_node h a m hε hh hx) L.coe_nonneg)) _
  have hNode : (∫ _ in S, F (meshNode h a m)) = (∏ i, (h i : ℂ))*F (meshNode h a m) := by
    rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      hvol,ENNReal.toReal_ofReal (prod_nonneg fun i _ => hh₀ i),Complex.real_smul,Complex.ofReal_prod]
  change ‖(∫ x in S, F x)-(∏ i, (h i : ℂ))*F (meshNode h a m)‖ ≤ _
  rw [← hNode,← integral_sub hInt (integrable_const _)]
  refine (norm_setIntegral_le_of_norm_le_const hfin (fun x hx =>
    (hF.norm_sub_le x _).trans
      (mul_le_mul_of_nonneg_left (meshCell_norm_sub_node h a m hε hh hx) L.coe_nonneg))).trans_eq ?_
  rw [Measure.real,hvol,ENNReal.toReal_ofReal (prod_nonneg fun i _ => hh₀ i)]

def meshIndices (h a : ι → ℝ) (B : ℝ) : Finset (ι → ℤ) := by
  classical
  exact Fintype.piFinset (fun i => Icc ⌈(-(B+1)-a i)/h i⌉ ⌊(B-a i)/h i⌋)

theorem mem_meshIndices {h a : ι → ℝ} {m : ι → ℤ} {B : ℝ} (hh : ∀ i, 0 < h i) :
    m ∈ meshIndices h a B ↔ ∀ i, -(B+1) ≤ meshNode h a m i ∧ meshNode h a m i ≤ B := by
  classical
  simp only [meshIndices,Fintype.mem_piFinset,mem_Icc,Int.ceil_le,Int.le_floor]
  exact forall_congr' fun i => by
    rw [div_le_iff₀ (hh i),le_div_iff₀ (hh i)]
    unfold meshNode
    constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith

theorem meshError {F : (ι → ℝ) → ℂ} {L : NNReal} (hF : LipschitzWith L F)
    {B : ℝ} (hB : 0 ≤ B) (hs : ∀ x, (∃ i, B < |x i|) → F x = 0)
    (h a : ι → ℝ) (hh₀ : ∀ i, 0 < h i) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hh₁ : ∀ i, h i ≤ ε) :
    ‖(∫ x, F x)-(∏ i, (h i : ℂ))*∑ m ∈ meshIndices h a B, F (meshNode h a m)‖ ≤
      (L : ℝ)*ε*(2*(B+1))^Fintype.card ι := by
  classical
  let S := meshIndices h a B
  let V : Set (ι → ℝ) := ⋃ m ∈ S, meshCell h a m
  let U : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  let U' : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-(B+1)) (B+1))
  have hV : U ⊆ V := by
    intro x hx
    obtain ⟨m,hm,_⟩ := meshCell_existsUnique h a hh₀ x
    refine Set.mem_iUnion₂.mpr ⟨m,(mem_meshIndices hh₀).mpr fun i => ?_,hm⟩
    have hi := hx i (Set.mem_univ i)
    have hmi := hm i (Set.mem_univ i)
    have hsmall := (hh₁ i).trans hε₁
    exact ⟨by linarith [hi.1,hmi.2],hmi.1.trans hi.2⟩
  have hVU : V ⊆ U' := by
    intro x hx i _
    obtain ⟨m,hm,hxm⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨h₀,h₁⟩ := (mem_meshIndices hh₀).mp hm i
    obtain ⟨hx₀,hx₁⟩ := hxm i (Set.mem_univ i)
    have hsmall := (hh₁ i).trans hε₁
    exact ⟨h₀.trans hx₀,by linarith⟩
  have hzero (x) (hx : x ∉ U) : F x = 0 := by
    apply hs x
    by_contra! hc
    exact hx fun i _ => abs_le.mp (hc i)
  have hUF : Function.support F ⊆ U := fun x hx => not_imp_comm.mp (hzero x) hx
  have hUclosed : IsClosed U := isClosed_set_pi fun _ _ => isClosed_Icc
  have hUcompact : IsCompact U := isCompact_univ_pi fun _ => isCompact_Icc
  have hComp : HasCompactSupport F :=
    hUcompact.of_isClosed_subset isClosed_closure (closure_minimal hUF hUclosed)
  have hInt : Integrable F := hF.continuous.integrable_of_hasCompactSupport hComp
  have hDis : Set.PairwiseDisjoint (↑S) (meshCell h a) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hxI hxJ => hij ?_
    obtain ⟨m,_,hm⟩ := meshCell_existsUnique h a hh₀ x
    exact (hm i hxI).trans (hm j hxJ).symm
  have hMeas (m : ι → ℤ) (_ : m ∈ S) : MeasurableSet (meshCell h a m) := measurableSet_meshCell h a m
  have hIntEquiv : (∫ x, F x) = ∑ m ∈ S, ∫ x in meshCell h a m, F x := by
    rw [← integral_biUnion_finset S hMeas hDis (fun _ _ => hInt.integrableOn)]
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ V)
      (fun x hx => hzero x (fun hx' => hx.2 (hV hx')))
  have hUvol : volume U' = ENNReal.ofReal ((2*(B+1))^Fintype.card ι) := by
    unfold U'
    rw [Set.pi_univ_Icc,Real.volume_Icc_pi]
    simp only [sub_neg_eq_add,← two_mul,prod_const,card_univ]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hVvol : (volume : Measure (ι → ℝ)).real V = (S.card : ℝ)*(∏ i, h i) := by
    dsimp only [V]
    rw [measureReal_biUnion_finset hDis hMeas (fun m _ => by
      rw [meshCell_volume h a m (fun i => (hh₀ i).le)]
      exact ENNReal.ofReal_ne_top)]
    simp only [Measure.real,meshCell_volume h a _ (fun i => (hh₀ i).le),
      ENNReal.toReal_ofReal (prod_nonneg fun i _ => (hh₀ i).le),sum_const,nsmul_eq_mul]
  have hCard : (S.card : ℝ)*(∏ i, h i) ≤ (2*(B+1))^Fintype.card ι := by
    rw [← hVvol,Measure.real,← ENNReal.toReal_ofReal (show 0 ≤ (2*(B+1))^Fintype.card ι by positivity),
      ← hUvol]
    exact ENNReal.toReal_mono (hUvol.trans_ne ENNReal.ofReal_ne_top) (measure_mono hVU)
  change ‖(∫ x, F x)-(∏ i, (h i : ℂ))*∑ m ∈ S, F (meshNode h a m)‖ ≤ _
  rw [hIntEquiv,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ S, ‖(∫ x in meshCell h a m, F x)-(∏ i, (h i : ℂ))*F (meshNode h a m)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _m ∈ S, (L : ℝ)*ε*(∏ i, h i) :=
      sum_le_sum fun m _ => meshCell_lipschitz_error hF h a m (fun i => (hh₀ i).le) hε₀ hh₁
    _ = (L : ℝ)*ε*((S.card : ℝ)*(∏ i, h i)) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCard (by positivity)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
namespace NilpotentActions
open GradedModel

def residueDigit (q : ℕ) (hq : 0 < q) (z : ℤ) : Fin q :=
  ⟨(z % (q : ℤ)).toNat, (Int.toNat_lt_of_ne_zero hq.ne').mpr
    (Int.emod_lt_of_pos z (by exact_mod_cast hq))⟩

theorem residueDigit_cast (q : ℕ) (hq : 0 < q) (z : ℤ) :
    ((residueDigit q hq z).val : ℤ) = z % (q : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))

def residueGridEquiv (q : ℕ) (hq : 0 < q) : Fin q × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ)+p.2*(q : ℤ)
  invFun z := (residueDigit q hq z,z/(q : ℤ))
  right_inv z := by
    change ((residueDigit q hq z).val : ℤ)+z/(q : ℤ)*(q : ℤ) = z
    rw [residueDigit_cast,Int.emod_add_ediv_mul]
  left_inv := by
    rintro ⟨a,m⟩
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have ha₀ : 0 ≤ (a.val : ℤ) := Int.natCast_nonneg _
    have ha₁ : (a.val : ℤ) < q := by exact_mod_cast a.isLt
    apply Prod.ext
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((residueDigit q hq ((a.val : ℤ)+m*(q : ℤ))).val : ℤ) = a.val
      rw [residueDigit_cast,Int.add_mul_emod_self_right,Int.emod_eq_of_lt ha₀ ha₁]
    · change ((a.val : ℤ)+m*(q : ℤ))/(q : ℤ) = m
      rw [Int.add_mul_ediv_right _ _ hqz,Int.ediv_eq_zero_of_lt ha₀ ha₁,zero_add]

def residueGrid (n q : ℕ) (hq : 0 < q) : ((Fin n → Fin q) × (Fin n → ℤ)) ≃ (Fin n → ℤ) where
  toFun p i := residueGridEquiv q hq (p.1 i,p.2 i)
  invFun z := (fun i => ((residueGridEquiv q hq).symm (z i)).1,
    fun i => ((residueGridEquiv q hq).symm (z i)).2)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv z := by funext i; simp

theorem mem_wordBox_iff_abs {n : ℕ} {B t : ℝ} {x : Fin n → ℤ} :
    x ∈ wordBox n t B ↔ ∀ i, |(x i : ℝ)| ≤ B*t := by
  simp only [wordBox,Fintype.mem_piFinset,mem_Icc,← abs_le]
  exact forall_congr' fun i => by rw [Int.le_floor,Int.cast_abs]

def residueOffset {n q : ℕ} (t : ℝ) (a : Fin n → Fin q) : Fin n → ℝ :=
  fun i => (a i).val/t

theorem meshNode_residueGrid {n q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t)
    (a : Fin n → Fin q) (m : Fin n → ℤ) :
    meshNode (fun _ => (q : ℝ)/t) (residueOffset t a) m =
      fun i => ((residueGrid n q hq (a,m) i : ℤ) : ℝ)/t := by
  funext i
  simp only [meshNode,residueOffset,residueGrid,residueGridEquiv,Equiv.coe_fn_mk,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  field_simp
  <;> ring

theorem sum_wordBox_by_residues {n q : ℕ} (hq : 0 < q) {t B : ℝ} (ht : 0 < t)
    (F : (Fin n → ℝ) → ℂ) (hs : ∀ x, (∃ i, B < |x i|) → F x = 0)
    (χ : (Fin n → Fin q) → ℂ) :
    (∑ z ∈ wordBox n t B, χ (fun i => residueDigit q hq (z i))*F (fun i => (z i : ℝ)/t)) =
      ∑ a : Fin n → Fin q, χ a*∑ m ∈ meshIndices (fun _ => (q : ℝ)/t) (residueOffset t a) B,
        F (meshNode (fun _ => (q : ℝ)/t) (residueOffset t a) m) := by
  classical
  let e := residueGrid n q hq
  let h : Fin n → ℝ := fun _ => (q : ℝ)/t
  let I (a : Fin n → Fin q) := meshIndices h (residueOffset t a) B
  let J (a : Fin n → Fin q) := (I a).filter (fun m => e (a,m) ∈ wordBox n t B)
  have hPos (i : Fin n) : 0 < h i := by exact div_pos (by exact_mod_cast hq) ht
  have hj (a : Fin n → Fin q) (m : Fin n → ℤ) :
      m ∈ J a ↔ e (a,m) ∈ wordBox n t B := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    apply (mem_meshIndices hPos).mpr
    rw [meshNode_residueGrid hq ht]
    intro i
    have he : |(e (a,m) i : ℝ)/t| ≤ B := by
      rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
      exact (mem_wordBox_iff_abs.mp h) i
    exact ⟨by linarith [(abs_le.mp he).1],(abs_le.mp he).2⟩
  have hF (a : Fin n → Fin q) :
      (∑ m ∈ J a, F (meshNode h (residueOffset t a) m)) =
        ∑ m ∈ I a, F (meshNode h (residueOffset t a) m) := by
    apply sum_subset (filter_subset _ _)
    intro m _ hm
    apply hs
    have h' : e (a,m) ∉ wordBox n t B := (hj a m).not.mp hm
    rw [mem_wordBox_iff_abs] at h'
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    refine ⟨i,?_⟩
    rw [meshNode_residueGrid hq ht,abs_div,abs_of_pos ht,lt_div_iff₀ ht]
    exact hi
  change _ = ∑ a : Fin n → Fin q, χ a*∑ m ∈ I a, F (meshNode h (residueOffset t a) m)
  simp_rw [← hF,mul_sum]
  rw [sum_sigma' univ J (fun a m => χ a*F (meshNode h (residueOffset t a) m))]
  symm
  apply sum_equiv (Equiv.sigmaEquivProd _ _ |>.trans e)
  · rintro ⟨a,m⟩
    simp only [mem_sigma,mem_univ,true_and]
    change m ∈ J a ↔ e (a,m) ∈ wordBox n t B
    exact hj a m
  · rintro ⟨a,m⟩ _
    have he : (fun i => residueDigit q hq (e (a,m) i)) = a := congrArg Prod.fst (e.symm_apply_apply (a,m))
    rw [meshNode_residueGrid hq ht,show (Equiv.sigmaEquivProd _ _ |>.trans e) ⟨a,m⟩ = e (a,m) from rfl,he]

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def realWordPhase {n : ℕ} (letters : List (SignedLetter n)) (ξ : M.Index → ℝ)
    (x : Fin n → ℝ) : ℂ :=
  letI := M.finiteIndex
  phase (∑ i, ξ i*(M.wordPoint letters x).coord i)

def realWordIntegral {n : ℕ} (letters : List (SignedLetter n)) (w : (Fin n → ℝ) → ℂ)
    (ξ : M.Index → ℝ) : ℂ :=
  ∫ x, w x*M.realWordPhase letters ξ x

def rationalWordFrequency (q : ℕ) (a : M.Index → ℤ) : M.Index → ℝ :=
  fun i => (a i : ℝ)/(q : ℝ)

def completeWordSum {n : ℕ} (letters : List (SignedLetter n)) (q : ℕ) (a : M.Index → ℤ) : ℂ :=
  ((q : ℂ)^n)⁻¹*∑ z : Fin n → Fin q,
    M.wordPhase (M.rationalWordFrequency q a) (M.wordPoint letters (fun i => (z i).val))

theorem wordPhase_rational_residues {n q : ℕ} (hq : 0 < q) (letters : List (SignedLetter n))
    (a : M.Index → ℤ) (z : Fin n → ℤ) :
    M.wordPhase (M.rationalWordFrequency q a) (M.wordPoint letters z) =
      M.wordPhase (M.rationalWordFrequency q a)
        (M.wordPoint letters (fun i => (residueDigit q hq (z i)).val)) := by
  letI := M.finiteIndex
  letI : NeZero q := ⟨hq.ne'⟩
  have hz : (fun i => (z i : ZMod q)) =
      fun i => (((residueDigit q hq (z i)).val : ℤ) : ZMod q) := by
    funext i
    rw [residueDigit_cast,ZMod.intCast_mod]
  have hChar (r : Fin n → ℤ) : M.wordPhase (M.rationalWordFrequency q a) (M.wordPoint letters r) =
      ZMod.stdAddChar (∑ i, (a i : ZMod q)*(M.wordPoint letters (fun j => (r j : ZMod q))).coord i) := by
    unfold wordPhase rationalWordFrequency
    rw [show (∑ i, ((a i : ℝ)/(q : ℝ))*((M.wordPoint letters r).coord i : ℝ)) =
        ((∑ i, a i*(M.wordPoint letters r).coord i : ℤ) : ℝ)/q by
      push_cast
      rw [sum_div]
      exact sum_congr rfl fun i _ => by ring]
    rw [phase_div_intCast]
    congr 1
    push_cast
    exact sum_congr rfl fun i _ => by rw [M.wordPoint_cast_int]
  rw [hChar z,hChar,hz]

theorem wordPhase_dilatedFrequency {n : ℕ} (letters : List (SignedLetter n))
    (ξ : M.Index → ℝ) {t : ℝ} (ht : 0 < t) (z : Fin n → ℤ) :
    M.wordPhase (fun i => ξ i/t^M.weight i) (M.wordPoint letters z) =
      M.realWordPhase letters ξ (fun j => (z j : ℝ)/t) := by
  letI := M.finiteIndex
  unfold wordPhase realWordPhase
  congr 1
  apply sum_congr rfl
  intro i _
  rw [M.wordPoint_cast_int]
  have h := M.wordPoint_scale letters (fun j => (z j : ℝ)/t) t
  rw [show (fun j => t*((z j : ℝ)/t)) = fun j => (z j : ℝ) by funext j; field_simp] at h
  rw [h]
  simp only [dilate]
  field_simp

theorem wordPhase_add_frequency (a b : M.Index → ℝ) (g : M.Point ℤ) :
    M.wordPhase (a+b) g = M.wordPhase a g*M.wordPhase b g := by
  letI := M.finiteIndex
  unfold wordPhase
  simp only [Pi.add_apply,add_mul,sum_add_distrib,phase_add]

theorem wordMeshError_of_residueError {n q : ℕ} (hq : 0 < q) (letters : List (SignedLetter n))
    (a : M.Index → ℤ) (ξ : M.Index → ℝ) (w : (Fin n → ℝ) → ℂ)
    {B t : ℝ} (ht : (q : ℝ) ≤ t)
    (hs : ∀ x, (∃ i, B < |x i|) → w x = 0)
    {E : ℝ}
    (hE : ∀ z : Fin n → Fin q,
      ‖((q : ℂ)/(t : ℂ))^n*(∑ m ∈ meshIndices (fun _ => (q : ℝ)/t) (residueOffset t z) B,
        let x := meshNode (fun _ => (q : ℝ)/t) (residueOffset t z) m
        w x*M.realWordPhase letters ξ x)-M.realWordIntegral letters w ξ‖ ≤ E) :
    ‖M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i)-
        M.completeWordSum letters q a*M.realWordIntegral letters w ξ‖ ≤ E := by
  let h (i : Fin n) := (q : ℝ)/t
  let F (x : Fin n → ℝ) := w x*M.realWordPhase letters ξ x
  let χ (z : Fin n → Fin q) := M.wordPhase (M.rationalWordFrequency q a)
    (M.wordPoint letters (fun i => (z i).val))
  let I := ∫ x, F x
  let A (z : Fin n → Fin q) := ∑ m ∈ meshIndices h (residueOffset t z) B,
    F (meshNode h (residueOffset t z) m)
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht₀ : 0 < t := hq₀.trans_le ht
  have hh : ‖((q : ℂ)^n)⁻¹‖ = ((q : ℝ)^n)⁻¹ := by rw [norm_inv,norm_pow,Complex.norm_natCast]
  have hf (x : Fin n → ℝ) (hx : ∃ i, B < |x i|) : F x = 0 := by simp [F,hs x hx]
  have hWord : M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i) =
      ((t : ℂ)^n)⁻¹*∑ z : Fin n → Fin q, χ z*A z := by
    have hsummand (z : Fin n → ℤ) :
        w (fun i => (z i : ℝ)/t)*
          M.wordPhase (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i) (M.wordPoint letters z) =
          χ (fun i => residueDigit q hq (z i))*F (fun i => (z i : ℝ)/t) := by
      rw [M.wordPhase_add_frequency,M.wordPhase_rational_residues hq letters a,
        M.wordPhase_dilatedFrequency letters ξ ht₀]
      change _ = M.wordPhase _ _*(w _*M.realWordPhase _ _ _)
      ring
    unfold wordSum
    simp_rw [hsummand]
    exact congrArg (((t : ℂ)^n)⁻¹ * ·) (sum_wordBox_by_residues hq ht₀ F hf χ)
  let c : ℂ := ∏ i : Fin n, (h i : ℂ)
  have hc : ((q : ℂ)^n)⁻¹*c = ((t : ℂ)^n)⁻¹ := by
    simp [c,h,Complex.ofReal_div]
    have hn : (q : ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
    field_simp
  have hNorm (z : Fin n → Fin q) : ‖c*A z-I‖ ≤ E := by
    simpa [c,h,Complex.ofReal_div,div_pow,A,F,I,realWordIntegral] using hE z
  have hsum : M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i)-
      M.completeWordSum letters q a*M.realWordIntegral letters w ξ =
      ((q : ℂ)^n)⁻¹*∑ z : Fin n → Fin q, χ z*(c*A z-I) := by
    rw [hWord,completeWordSum,realWordIntegral]
    change ((t : ℂ)^n)⁻¹*(∑ z, χ z*A z)-((((q : ℂ)^n)⁻¹)*∑ z, χ z)*I =
      ((q : ℂ)^n)⁻¹*(∑ z, χ z*(c*A z-I))
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul]
    have he : ∑ z : Fin n → Fin q, χ z*(c*A z) = c*∑ z, χ z*A z := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    rw [he,mul_sub,← mul_assoc,hc,mul_assoc]
  rw [hsum,norm_mul,hh]
  calc
    _ ≤ ((q : ℝ)^n)⁻¹*∑ z : Fin n → Fin q, ‖χ z*(c*A z-I)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((q : ℝ)^n)⁻¹*∑ _z : Fin n → Fin q, E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro z _
      rw [norm_mul,M.norm_wordPhase,one_mul]
      exact hNorm z
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
        ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq₀.ne'),one_mul]

theorem wordMeshError {n q : ℕ} (hq : 0 < q) (letters : List (SignedLetter n))
    (a : M.Index → ℤ) (ξ : M.Index → ℝ) (w : (Fin n → ℝ) → ℂ)
    {B t : ℝ} (hB : 0 ≤ B) (ht : (q : ℝ) ≤ t)
    (hs : ∀ x, (∃ i, B < |x i|) → w x = 0)
    {L : NNReal} (hL : LipschitzWith L (fun x => w x*M.realWordPhase letters ξ x)) :
    ‖M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i)-
        M.completeWordSum letters q a*M.realWordIntegral letters w ξ‖ ≤
      (L : ℝ)*((q : ℝ)/t)*(2*(B+1))^n := by
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht₀ : 0 < t := hq₀.trans_le ht
  apply M.wordMeshError_of_residueError hq letters a ξ w ht hs
  intro z
  have hf (x : Fin n → ℝ) (hx : ∃ i, B < |x i|) : w x*M.realWordPhase letters ξ x = 0 := by
    rw [hs x hx,zero_mul]
  rw [← norm_sub_rev]
  simpa only [Fintype.card_fin,prod_const,card_univ,Complex.ofReal_div,Complex.ofReal_natCast,realWordIntegral] using
    meshError hL hB hf (fun _ => (q : ℝ)/t) (residueOffset t z) (fun _ => div_pos hq₀ ht₀)
      (div_nonneg hq₀.le ht₀.le) ((div_le_one ht₀).mpr ht) (fun _ => le_rfl)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

private theorem differentiable_of_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f := hf.differentiable (by simp)

theorem realWordWeight_lipschitz {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : ContDiff ℝ ∞ w) {B : ℝ}
    (hs : ∀ x, (∃ i, B < |x i|) → w x = 0) :
    letI := M.finiteIndex
    ∃ C : NNReal, ∀ ξ : M.Index → ℝ,
      LipschitzWith (C*(1+‖ξ‖₊)) (fun x => w x*M.realWordPhase letters ξ x) := by
  classical
  letI := M.finiteIndex
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-B) B)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hQc : IsClosed Q := isClosed_set_pi fun _ _ => isClosed_Icc
  obtain ⟨W,hW,hw'⟩ := exists_wordDerivativeBound 1 hw hs
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  let g (i : M.Index) (x : Fin n → ℝ) := (M.wordPoint letters x).coord i
  have hg (i : M.Index) : ContDiff ℝ ∞ (g i) := M.contDiff_wordCoordinate letters i
  have hgb (i : M.Index) :
      ∃ C ≥ 0, ∀ x ∈ Q, ‖fderiv ℝ (g i) x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn ((hg i).continuous_fderiv (by simp)).continuousOn
    exact ⟨max 0 C,le_max_left _ _,fun x hx => (hC x hx).trans (le_max_right _ _)⟩
  choose C hC hCb using hgb
  let G := ∑ i, C i
  let P := ‖fderiv ℝ phase 0‖
  have hG : 0 ≤ G := sum_nonneg fun i _ => hC i
  have hP : 0 ≤ P := norm_nonneg _
  let L : NNReal := ⟨W*(1+P*G),by positivity⟩
  refine ⟨L,fun ξ => ?_⟩
  let p (x : Fin n → ℝ) := ∑ i, ξ i*g i x
  let F (x : Fin n → ℝ) := w x*phase (p x)
  have hp : ContDiff ℝ ∞ p := ContDiff.sum fun i _ => contDiff_const.mul (hg i)
  have hf : Differentiable ℝ F := differentiable_of_smooth (hw.mul (contDiff_phase.comp hp))
  have hFs : tsupport F ⊆ Q := by
    apply closure_minimal _ hQc
    intro x hx
    by_contra h
    apply hx
    have h' : ∃ i, B < |x i| := by
      by_contra! hh
      exact h fun i _ => abs_le.mp (hh i)
    simp [F,hs x h']
  apply lipschitzWith_of_nnnorm_fderiv_le hf
  intro x
  change ‖fderiv ℝ F x‖ ≤ W*(1+P*G)*(1+‖ξ‖)
  by_cases hx : x ∈ Q
  · have hp' : ‖fderiv ℝ p x‖ ≤ G*‖ξ‖ := by
      unfold p
      rw [fderiv_fun_sum (fun i _ => (differentiable_of_smooth (contDiff_const.mul (hg i))) x)]
      refine (norm_sum_le _ _).trans ?_
      unfold G
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [fderiv_const_mul (differentiable_of_smooth (hg i) x),norm_smul]
      exact mul_comm ‖ξ i‖ ‖fderiv ℝ (g i) x‖ ▸
        mul_le_mul (hCb i x hx) (norm_le_pi_norm ξ i) (norm_nonneg _) (hC i)
    have hphase : ‖fderiv ℝ phase (p x)‖ = P := by
      simpa only [P,norm_iteratedFDeriv_one] using
        (norm_iteratedFDeriv_phase 1 (p x)).trans (norm_iteratedFDeriv_phase 1 0).symm
    have hphase' : ‖fderiv ℝ (phase ∘ p) x‖ ≤ P*(G*‖ξ‖) := by
      rw [fderiv_comp x (differentiable_of_smooth contDiff_phase _) (differentiable_of_smooth hp _)]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      rw [hphase]
      exact mul_le_mul_of_nonneg_left hp' hP
    have hw1 : ‖fderiv ℝ w x‖ ≤ W := by
      simpa only [norm_iteratedFDeriv_one] using hw'.2 1 le_rfl x
    change ‖fderiv ℝ (fun x => w x*(phase ∘ p) x) x‖ ≤ _
    rw [fderiv_fun_mul (differentiable_of_smooth hw _)
      ((differentiable_of_smooth contDiff_phase).comp (differentiable_of_smooth hp) _)]
    calc
      _ ≤ ‖w x • fderiv ℝ (phase ∘ p) x‖ + ‖phase (p x) • fderiv ℝ w x‖ := norm_add_le _ _
      _ ≤ W*(P*(G*‖ξ‖))+W := by
        rw [norm_smul,norm_smul,norm_phase,one_mul]
        exact add_le_add (mul_le_mul (hw'.norm_le x) hphase' (norm_nonneg _) hW₀) hw1
      _ ≤ _ := by nlinarith [mul_nonneg hW₀ (mul_nonneg hP hG),mul_nonneg hW₀ (norm_nonneg ξ)]
  · rw [fderiv_of_notMem_tsupport ℝ (fun hx' => hx (hFs hx')),norm_zero]
    positivity

theorem wordMeshError_smooth {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : ContDiff ℝ ∞ w) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x, (∃ i, B < |x i|) → w x = 0) :
    letI := M.finiteIndex
    ∃ C ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ {t : ℝ}, (q : ℝ) ≤ t →
      ∀ (a : M.Index → ℤ) (ξ : M.Index → ℝ),
      ‖M.wordSum letters w t B (M.rationalWordFrequency q a+fun i => ξ i/t^M.weight i)-
          M.completeWordSum letters q a*M.realWordIntegral letters w ξ‖ ≤
        C*((q : ℝ)/t)*(1+‖ξ‖) := by
  letI := M.finiteIndex
  obtain ⟨C,hC⟩ := M.realWordWeight_lipschitz letters hw hs
  refine ⟨(C : ℝ)*(2*(B+1))^n,by positivity,?_⟩
  intro q hq t ht a ξ
  refine (M.wordMeshError hq letters a ξ w hB ht hs (hC ξ)).trans_eq ?_
  push_cast
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

theorem unitCircle_volume_multiple_norm_le {q : ℕ} (hq : 0 < q) (r : ℝ) :
    volume {x : UnitAddCircle | ‖q • x‖ ≤ r} ≤ ENNReal.ofReal (2*r) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmp := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hq'
  have he : {x : UnitAddCircle | ‖q • x‖ ≤ r} =
      (fun x : UnitAddCircle => (q : ℤ) • x) ⁻¹' Metric.closedBall 0 r := by
    ext x
    simp [Metric.mem_closedBall,dist_zero_right]
  rw [he,hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

def torusHeightCandidate (t : ℝ) (θ : M.Index → UnitAddCircle) (q : ℕ) : ℝ :=
  letI := M.finiteIndex
  max (q : ℝ) (univ.sup' ⟨M.xIndex,mem_univ _⟩ (fun i => t^M.weight i*‖q • θ i‖))

def torusWordHeight (t : ℝ) (θ : M.Index → UnitAddCircle) : ℝ :=
  (heightDenominators d t).inf' ⟨1,one_mem_heightDenominators t⟩ (M.torusHeightCandidate t θ)

theorem torusWordHeight_coe (t : ℝ) (θ : M.Index → ℝ) :
    M.torusWordHeight t (fun i => (θ i : UnitAddCircle)) = M.wordHeight t θ := by
  letI := M.finiteIndex
  unfold torusWordHeight wordHeight torusHeightCandidate heightCandidate
  simp only [← AddCircle.coe_nsmul,UnitAddCircle.norm_eq,nsmul_eq_mul,distanceToInteger]

theorem continuous_torusWordHeight (t : ℝ) : Continuous (M.torusWordHeight t) := by
  letI := M.finiteIndex
  unfold torusWordHeight
  apply Continuous.finset_inf'_apply
  intro q _
  unfold torusHeightCandidate
  apply continuous_const.max
  apply Continuous.finset_sup'_apply
  intro i _
  have h : Continuous (fun θ : M.Index → UnitAddCircle => ‖q • θ i‖) :=
    ((continuous_nsmul q).comp (continuous_apply i)).norm
  exact continuous_const.mul h

theorem torusWordHeight_attained (t : ℝ) (θ : M.Index → UnitAddCircle) :
    ∃ q ∈ heightDenominators d t, M.torusWordHeight t θ = M.torusHeightCandidate t θ q := by
  unfold torusWordHeight
  exact exists_mem_eq_inf' ⟨1,one_mem_heightDenominators t⟩ (M.torusHeightCandidate t θ)

theorem torus_heightSublevel (t R : ℝ) (ht : 0 < t) (hR : 1 ≤ R) :
    letI := M.finiteIndex
    volume {θ : M.Index → UnitAddCircle | M.torusWordHeight t θ ≤ R} ≤
      ENNReal.ofReal ((2 : ℝ)^Fintype.card M.Index*R^(Fintype.card M.Index+1)/
        t^(∑ i : M.Index, M.weight i)) := by
  letI := M.finiteIndex
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let P (q : ℕ) (i : M.Index) := {x : UnitAddCircle | ‖q • x‖ ≤ R/t^M.weight i}
  let Q := Icc 1 ⌊R⌋₊
  let A := (2*R)^Fintype.card M.Index/t^(∑ i : M.Index, M.weight i)
  have hA : 0 ≤ A := by unfold A; positivity
  have hcover : {θ : M.Index → UnitAddCircle | M.torusWordHeight t θ ≤ R} ⊆
      ⋃ q ∈ Q, Set.pi Set.univ (P q) := by
    intro θ hθ
    obtain ⟨q,hq,he⟩ := M.torusWordHeight_attained t θ
    have hc : M.torusHeightCandidate t θ q ≤ R := he ▸ hθ
    unfold torusHeightCandidate at hc
    have hqR : q ≤ ⌊R⌋₊ :=
      (Nat.le_floor_iff' (Nat.ne_of_gt (mem_Icc.mp hq).1)).mpr ((le_max_left _ _).trans hc)
    refine Set.mem_iUnion₂.mpr ⟨q,mem_Icc.mpr ⟨(mem_Icc.mp hq).1,hqR⟩,?_⟩
    intro i _
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    rw [mul_comm]
    exact (le_sup' (f := fun k => t^M.weight k*‖q • θ k‖) (mem_univ i)).trans
      ((le_max_right _ _).trans hc)
  have hvol (q : ℕ) (hq : q ∈ Q) : volume (Set.pi Set.univ (P q)) ≤ ENNReal.ofReal A := by
    change Measure.pi (fun _ : M.Index => (volume : Measure UnitAddCircle)) (Set.pi Set.univ (P q)) ≤ _
    rw [Measure.pi_pi]
    have hh := (mem_Icc.mp hq).1
    calc
      _ ≤ ∏ i : M.Index, ENNReal.ofReal (2*(R/t^M.weight i)) :=
        prod_le_prod (fun i _ => unitCircle_volume_multiple_norm_le hh _)
      _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
        simp_rw [← mul_div_assoc]
        rw [prod_div_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]
  have hcard : (Q.card : ℝ) ≤ R := by
    dsimp [Q]
    rw [Nat.card_Icc]
    have he : ⌊R⌋₊+1-1 = ⌊R⌋₊ := by omega
    rw [he]
    exact Nat.floor_le (zero_le_one.trans hR)
  calc
    _ ≤ volume (⋃ q ∈ Q, Set.pi Set.univ (P q)) := measure_mono hcover
    _ ≤ ∑ q ∈ Q, volume (Set.pi Set.univ (P q)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Q, ENNReal.ofReal A := sum_le_sum hvol
    _ = ENNReal.ofReal ((Q.card : ℝ)*A) := by
      rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (R*A) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hA)
    _ = _ := by unfold A; rw [mul_pow,pow_succ]; ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d)

theorem torusWordHeight_of_order {θ : M.Index → UnitAddCircle} {q : ℕ}
    (hq : 0 < q) (hOrder : addOrderOf θ = q) {t : ℝ} (ht : (q : ℝ)^2 ≤ t) :
    M.torusWordHeight t θ = q := by
  letI := M.finiteIndex
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht₁ : 1 ≤ t := (one_le_pow₀ hq₁).trans ht
  have hqq : (q : ℝ) ≤ (q : ℝ)^2 := by
    simpa using pow_le_pow_right₀ hq₁ (by decide : 1 ≤ 2)
  have hqt : (q : ℝ) ≤ t := hqq.trans ht
  have hd : 1 ≤ d := (show 1 ≤ M.weight M.xIndex from M.positive M.xIndex).trans (M.bound M.xIndex)
  have hqMem : q ∈ heightDenominators d t := by
    apply mem_Icc.mpr
    refine ⟨hq,?_⟩
    have hqCeil : q ≤ ⌈t^d⌉₊ := by
      exact_mod_cast hqt.trans ((by simpa using pow_le_pow_right₀ ht₁ hd : t ≤ t^d).trans (Nat.le_ceil _))
    exact hqCeil.trans (le_max_right _ _)
  have hz : q • θ = 0 := hOrder ▸ addOrderOf_nsmul_eq_zero θ
  have hQ : M.torusHeightCandidate t θ q = q := by
    unfold torusHeightCandidate
    have he (i : M.Index) : q • θ i = 0 := congrFun hz i
    apply max_eq_left
    exact sup'_le _ _ fun i _ => by simp [he,zero_le_one.trans hq₁]
  apply le_antisymm
  · rw [← hQ]
    exact inf'_le _ hqMem
  unfold torusWordHeight
  apply le_inf' _ _
  intro k hk
  by_cases h : q ≤ k
  · exact (by exact_mod_cast h : (q : ℝ) ≤ k).trans (le_max_left _ _)
  have hneq : k • θ ≠ 0 := by
    intro hzero
    have hh := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    rw [hOrder] at hh
    exact h (Nat.le_of_dvd (mem_Icc.mp hk).1 hh)
  obtain ⟨i,hi⟩ : ∃ i, k • θ i ≠ 0 := by
    by_contra! hh
    exact hneq (funext hh)
  let u := k • θ i
  have hqu : q • u = 0 := by
    change q • k • θ i = 0
    rw [smul_comm]
    change k • (q • θ) i = 0
    rw [hz]
    simp
  have hdvd : addOrderOf u ∣ q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hqu
  have hu : IsOfFinAddOrder u := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hdvd hq)
  have hmin : 1 ≤ (q : ℝ)*‖u‖ := by
    have hh := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hu hi
    rw [nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_dvd hq hdvd) (norm_nonneg _))
  have hLower : (q : ℝ) ≤ t^M.weight i*‖u‖ := by
    have htW : t ≤ t^M.weight i := by simpa using pow_le_pow_right₀ ht₁ (M.positive i)
    calc
      _ ≤ (q : ℝ)*((q : ℝ)*‖u‖) := le_mul_of_one_le_right (zero_le_one.trans hq₁) hmin
      _ = (q : ℝ)^2*‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht.trans htW) (norm_nonneg _)
  exact hLower.trans ((le_sup' (f := fun j => t^M.weight j*‖k • θ j‖) (mem_univ i)).trans
    (le_max_right _ _))

theorem wordHeight_dilated_real :
    letI := M.finiteIndex
    ∀ (ξ : M.Index → ℝ) {t : ℝ}, 2*(max 1 ‖ξ‖)^2 ≤ t →
      M.wordHeight t (fun i => ξ i/t^M.weight i) = max 1 ‖ξ‖ := by
  letI := M.finiteIndex
  intro ξ t ht
  let B := max 1 ‖ξ‖
  let θ (i : M.Index) := ξ i/t^M.weight i
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have ht₁ : 1 ≤ t := by linarith [one_le_pow₀ hB (n := 2)]
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hSmall (q : ℕ) (hq : (q : ℝ) ≤ B) (i : M.Index) :
      t^M.weight i*distanceToInteger ((q : ℝ)*θ i) = (q : ℝ)*|ξ i| := by
    have htw : t ≤ t^M.weight i := by simpa using pow_le_pow_right₀ ht₁ (M.positive i)
    have harg : |(q : ℝ)*θ i| ≤ 1/2 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),show |θ i| = |ξ i|/t^M.weight i by
        simp [θ,abs_div,abs_of_pos (pow_pos ht₀ _)]]
      rw [← mul_div_assoc,div_le_iff₀ (pow_pos ht₀ _)]
      have hi : |ξ i| ≤ B := (norm_le_pi_norm ξ i).trans (le_max_right _ _)
      have hm := mul_le_mul hq hi (abs_nonneg _) hB₀.le
      nlinarith [ht.trans htw]
    have hnorm := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := (q : ℝ)*θ i) one_ne_zero).mpr
      (by simpa using harg)
    rw [UnitAddCircle.norm_eq] at hnorm
    rw [distanceToInteger,hnorm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold θ
    rw [abs_div,abs_of_pos (pow_pos ht₀ _)]
    field_simp
  apply le_antisymm
  · refine (M.wordHeight_le_candidate ht₁ θ (q := 1) le_rfl).trans ?_
    unfold heightCandidate
    refine max_le (by simpa using hB) (sup'_le _ _ fun i _ => ?_)
    rw [hSmall 1 (by simpa using hB) i,Nat.cast_one,one_mul]
    exact (norm_le_pi_norm ξ i).trans (le_max_right _ _)
  obtain ⟨q,hq,he⟩ := M.wordHeight_attained t θ
  rw [he]
  have hq₁ : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
  by_cases hqB : (q : ℝ) ≤ B
  · unfold heightCandidate
    apply max_le (hq₁.trans (le_max_left _ _))
    apply (pi_norm_le_iff_of_nonneg ((zero_le_one.trans hq₁).trans (le_max_left _ _))).mpr
    intro i
    calc
      ‖ξ i‖ ≤ (q : ℝ)*|ξ i| := le_mul_of_one_le_left (abs_nonneg _) hq₁
      _ = _ := (hSmall q hqB i).symm
      _ ≤ _ := (le_sup' (f := fun i => t^M.weight i*distanceToInteger ((q : ℝ)*θ i))
        (mem_univ i)).trans (le_max_right _ _)
  · exact (le_of_not_ge hqB).trans (le_max_left _ _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem realWordIntegral_zero {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) :
    M.realWordIntegral letters w (fun _ => 0) = ∫ x, w x := by
  simp [realWordIntegral,realWordPhase,phase]

theorem completeWordSum_one {n : ℕ} (letters : List (SignedLetter n)) :
    M.completeWordSum letters 1 (fun _ => 0) = 1 := by
  simp [completeWordSum,rationalWordFrequency,wordPhase,phase]

private theorem norm_le_of_mesh_error (v : ℂ) (B E : ℝ) (u : ℕ → ℂ)
    (hu : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ B ∧ ‖u n-v‖ ≤ E/(n : ℝ)) : ‖v‖ ≤ B := by
  have h := tendsto_const_div_atTop_nhds_zero_nat E
  have hLim : Tendsto (fun n : ℕ => B+E/(n : ℝ)) atTop (𝓝 B) :=
    (by simpa using (tendsto_const_nhds (x := B)).add h)
  apply ge_of_tendsto hLim
  filter_upwards [hu] with n hn
  calc
    _ ≤ ‖u n‖+‖u n-v‖ := by rw [norm_sub_rev]; exact norm_le_insert' _ _
    _ ≤ _ := add_le_add hn.1 hn.2

theorem realWordIntegral_decay_of_wordSum {n : ℕ} (letters : List (SignedLetter n))
    {w : (Fin n → ℝ) → ℂ} (hw : ContDiff ℝ ∞ w) {B A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hs : ∀ x, (∃ i, B < |x i|) → w x = 0) :
    letI := M.finiteIndex
    (∀ {t : ℝ}, 1 ≤ t → ∀ θ, ‖M.wordSum letters w t B θ‖ ≤ C*(M.wordHeight t θ)^(-A)) →
    ∀ ξ, ‖M.realWordIntegral letters w ξ‖ ≤ C*(2 : ℝ)^A*(1+‖ξ‖)^(-A) := by
  letI := M.finiteIndex
  intro hbound ξ
  obtain ⟨E,_,hErr⟩ := M.wordMeshError_smooth letters hw hB hs
  let R := max 1 ‖ξ‖
  let u (t : ℕ) := M.wordSum letters w t B (fun i => ξ i/(t : ℝ)^M.weight i)
  have hR : 1 ≤ R := le_max_left _ _
  have hR' : 1+‖ξ‖ ≤ 2*R := by linarith [le_max_right 1 ‖ξ‖]
  have hFinal : C*R^(-A) ≤ C*(2 : ℝ)^A*(1+‖ξ‖)^(-A) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+‖ξ‖) hR' (neg_nonpos.mpr hA.le)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (zero_le_one.trans hR)] at hpow
    have hmul : (2 : ℝ)^A*(2 : ℝ)^(-A) = 1 := by
      rw [← Real.rpow_add (by norm_num),add_neg_cancel,Real.rpow_zero]
    calc
      _ = C*((2 : ℝ)^A*(2 : ℝ)^(-A))*R^(-A) := by rw [hmul,mul_one]
      _ = C*(2 : ℝ)^A*((2 : ℝ)^(-A)*R^(-A)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  refine (norm_le_of_mesh_error (M.realWordIntegral letters w ξ) (C*R^(-A))
    (E*(1+‖ξ‖)) u ?_).trans hFinal
  filter_upwards [eventually_ge_atTop ⌈2*R^2⌉₊] with t ht
  have htR : 2*R^2 ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have ht1 : (1 : ℝ) ≤ t := by linarith [one_le_pow₀ hR (n := 2)]
  have hH := M.wordHeight_dilated_real ξ htR
  refine ⟨by simpa only [u,hH] using hbound ht1 (fun i => ξ i/(t : ℝ)^M.weight i),?_⟩
  have he := hErr (t := (t : ℝ)) (by decide : 0 < (1 : ℕ)) (by simpa only [Nat.cast_one] using ht1) (fun _ => 0) ξ
  have hzero : M.rationalWordFrequency 1 (fun _ => 0) = 0 := by ext i; simp [rationalWordFrequency]
  rw [hzero,zero_add,M.completeWordSum_one,one_mul] at he
  simpa only [u,Nat.cast_one,one_div,one_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using he

variable [M.AxisLaws] [M.BracketLaws]

theorem wordLimits {A : ℝ} (hA : 0 < A) :
    letI := M.finiteIndex
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {n : ℕ} (letters : List (SignedLetter n)) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      (∃ C ≥ 0, ∀ {q : ℕ}, 0 < q → ∀ a : M.Index → ℤ,
        addOrderOf (fun i => (M.rationalWordFrequency q a i : UnitAddCircle)) = q →
          ‖M.completeWordSum letters q a‖ ≤ C*(q : ℝ)^(-A)) ∧
      (∀ {w : (Fin n → ℝ) → ℂ}, ContDiff ℝ ∞ w → ∀ {B : ℝ}, 0 ≤ B →
        (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
        ∃ C ≥ 0, ∀ ξ : M.Index → ℝ,
          ‖M.realWordIntegral letters w ξ‖ ≤ C*(1+‖ξ‖)^(-A)) := by
  letI := M.finiteIndex
  obtain ⟨s₀,hs₀,hDecay⟩ := M.wordDecay hA
  refine ⟨s₀,hs₀,?_⟩
  intro n letters alts hn hl hc hlen
  constructor
  · let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    let w (x : Fin n → ℝ) : ℂ := φ.normed volume x
    have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp φ.contDiff_normed
    have hw0 (x : Fin n → ℝ) (hx : ∃ i, 2 < |x i|) : w x = 0 := by
      obtain ⟨i,hi⟩ := hx
      have hz : x ∉ Function.support (φ.normed volume) := by
        rw [φ.support_normed_eq,Metric.mem_ball,dist_zero_right]
        exact not_lt_of_ge (hi.le.trans (norm_le_pi_norm x i))
      exact Complex.ofReal_eq_zero.mpr (not_not.mp hz)
    have hI : M.realWordIntegral letters w (fun _ => 0) = 1 := by
      rw [M.realWordIntegral_zero]
      change (∫ x, ((φ.normed volume x : ℝ) : ℂ)) = 1
      rw [integral_complex_ofReal,φ.integral_normed,Complex.ofReal_one]
    have hI₀ : M.realWordIntegral letters w 0 = 1 := hI
    obtain ⟨C,hC,hbound⟩ := hDecay letters alts hn hl hc hlen hw (by norm_num) hw0
    obtain ⟨E,_,hErr⟩ := M.wordMeshError_smooth letters hw (by norm_num) hw0
    refine ⟨C,zero_le_one.trans hC,?_⟩
    intro q hq a hOrder
    let α := M.rationalWordFrequency q a
    apply norm_le_of_mesh_error (u := fun t => M.wordSum letters w t 2 α) (E := E*q)
    filter_upwards [eventually_ge_atTop (q^2 : ℕ)] with t ht
    have hqt : (q : ℝ)^2 ≤ (t : ℝ) := by exact_mod_cast ht
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq2 : (q : ℝ) ≤ (q : ℝ)^2 := by simpa using pow_le_pow_right₀ hq1 (by decide : 1 ≤ 2)
    have h1t : (1 : ℝ) ≤ t := hq1.trans (hq2.trans hqt)
    have hH : M.wordHeight t α = q := by
      rw [← M.torusWordHeight_coe]
      exact M.torusWordHeight_of_order hq hOrder hqt
    refine ⟨by simpa only [hH] using hbound h1t α,?_⟩
    have he := hErr hq (hq2.trans hqt) a (fun _ => 0)
    change ‖M.wordSum letters w t 2 (α+(fun i => 0/(t : ℝ)^M.weight i))-
      M.completeWordSum letters q a*M.realWordIntegral letters w (fun _ => 0)‖ ≤
      E*((q : ℝ)/t)*(1+‖(0 : M.Index → ℝ)‖) at he
    simp only [zero_div,← Pi.zero_def,add_zero,hI₀,mul_one,norm_zero,mul_div_assoc] at he
    simpa only [mul_div_assoc] using he
  · intro w hw B hB hs
    obtain ⟨C,hC,hbound⟩ := hDecay letters alts hn hl hc hlen hw hB hs
    have hC₀ : 0 ≤ C := zero_le_one.trans hC
    exact ⟨C*(2 : ℝ)^A,by positivity,M.realWordIntegral_decay_of_wordSum letters hw hA hC₀ hB hs hbound⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace NilpotentActions

theorem dyadicShell_cover {R x : ℝ} (hR : 0 < R) (hx : R < x) :
    ∃ n : ℕ, (2 : ℝ)^n*R < x ∧ x ≤ (2 : ℝ)^(n+1)*R := by
  have h : ∃ n : ℕ, x ≤ (2 : ℝ)^n*R := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (x/R) (one_lt_two (α := ℝ))
    exact ⟨n,((div_lt_iff₀ hR).mp hn).le⟩
  have hs := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he,pow_zero,one_mul] at hs; exact (hx.not_ge hs).elim
  | succ n =>
    exact ⟨n,lt_of_not_ge (Nat.find_min h (by rw [he]; omega)),by rwa [he] at hs⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

theorem heightTail (t R A C : ℝ) (ht : 0 < t) (hR : 1 ≤ R) (hC : 0 ≤ C) :
    letI := M.finiteIndex
    let N := Fintype.card M.Index
    ∀ (hA : (N : ℝ)+1 < A) (F : (M.Index → UnitAddCircle) → ℂ),
      (∀ θ, ‖F θ‖ ≤ C*(M.torusWordHeight t θ)^(-A)) →
      (∫⁻ θ in {θ | R < M.torusWordHeight t θ}, ENNReal.ofReal ‖F θ‖) ≤
        ENNReal.ofReal (C*((2 : ℝ)^N*(2 : ℝ)^(N+1))*
          R^((N : ℝ)+1-A)/(t^(∑ i : M.Index, M.weight i)*(1-(2 : ℝ)^((N : ℝ)+1-A)))) := by
  letI := M.finiteIndex
  let N := Fintype.card M.Index
  dsimp only
  intro hA F hF
  let U (n : ℕ) := (2 : ℝ)^n*R
  let S (n : ℕ) := {θ | U n < M.torusWordHeight t θ ∧ M.torusWordHeight t θ ≤ U (n+1)}
  let f (θ : M.Index → UnitAddCircle) := ENNReal.ofReal ‖F θ‖
  let q := (2 : ℝ)^((N : ℝ)+1-A)
  let D := C*((2 : ℝ)^N*(2 : ℝ)^(N+1))*R^((N : ℝ)+1-A)/t^(∑ i : M.Index, M.weight i)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hA₀ : 0 < A := by have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
  have hU (n : ℕ) : 1 ≤ U n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
  have hq₀ : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := by
    unfold q
    rw [Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)]
    left
    constructor <;> linarith
  have hD : 0 ≤ D := by unfold D; positivity
  have hcover : {θ | R < M.torusWordHeight t θ} ⊆ ⋃ n, S n := by
    intro θ hθ
    obtain ⟨n,h₀,h₁⟩ := dyadicShell_cover hR₀ hθ
    exact Set.mem_iUnion.mpr ⟨n,h₀,h₁⟩
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_lt measurable_const (M.continuous_torusWordHeight t).measurable).inter
      (measurableSet_le (M.continuous_torusWordHeight t).measurable measurable_const)
  have hShell (n : ℕ) : (∫⁻ θ in S n, f θ) ≤ ENNReal.ofReal (D*q^n) := by
    have hb : ∀ θ ∈ S n, f θ ≤ ENNReal.ofReal (C*(U n)^(-A)) := by
      intro θ hθ
      refine ENNReal.ofReal_le_ofReal ((hF θ).trans (mul_le_mul_of_nonneg_left ?_ hC))
      have hpos : 0 < U n := zero_lt_one.trans_le (hU n)
      exact Real.rpow_le_rpow_of_nonpos hpos hθ.1.le (neg_nonpos.mpr hA₀.le)
    have hμ : volume (S n) ≤ ENNReal.ofReal ((2 : ℝ)^N*(U (n+1))^(N+1)/
        t^(∑ i : M.Index, M.weight i)) :=
      (measure_mono (fun θ (hθ : θ ∈ S n) => hθ.2)).trans
        (M.torus_heightSublevel t (U (n+1)) ht (hU (n+1)))
    calc
      _ ≤ ∫⁻ θ in S n, ENNReal.ofReal (C*(U n)^(-A)) :=
        lintegral_mono_ae (by filter_upwards [ae_restrict_mem (hS n)] with θ hθ using hb θ hθ)
      _ = ENNReal.ofReal (C*(U n)^(-A))*volume (S n) := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      _ ≤ ENNReal.ofReal (C*(U n)^(-A))*ENNReal.ofReal ((2 : ℝ)^N*(U (n+1))^(N+1)/
          t^(∑ i : M.Index, M.weight i)) := by gcongr
      _ = _ := by
        have hUp : U (n+1) = 2*U n := by unfold U; rw [pow_succ]; ring
        have hq : q^n = ((2 : ℝ)^n)^((N : ℝ)+1-A) := by
          unfold q
          rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)),← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),mul_comm]
        have hU' : (U n)^(-A)*(U n)^(N+1) = (U n)^((N : ℝ)+1-A) := by
          rw [← Real.rpow_natCast,← Real.rpow_add (zero_lt_one.trans_le (hU n))]
          push_cast
          ring_nf
        rw [← ENNReal.ofReal_mul (by positivity),hUp,mul_pow]
        congr 1
        calc
          _ = C*((2 : ℝ)^N*(2 : ℝ)^(N+1))*((U n)^(-A)*(U n)^(N+1))/
              t^(∑ i : M.Index, M.weight i) := by ring
          _ = _ := by
            rw [hU',hq]
            unfold D U
            rw [Real.mul_rpow (by positivity) hR₀.le]
            ring
  calc
    _ ≤ ∫⁻ θ in ⋃ n, S n, f θ := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ θ in S n, f θ := lintegral_iUnion_le S f
    _ ≤ ∑' n, ENNReal.ofReal (D*q^n) := ENNReal.tsum_le_tsum hShell
    _ = ENNReal.ofReal (D/(1-q)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hD (pow_nonneg hq₀.le n))
          ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left D),
        tsum_mul_left,tsum_geometric_of_lt_one hq₀.le hq₁,div_eq_mul_inv]
    _ = _ := by unfold D q; rw [div_div]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ENNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def torusWordPhase (u : M.Index → UnitAddCircle) (g : M.Point ℤ) : ℂ :=
  letI := M.finiteIndex
  circleCharacter (∑ i, g.coord i • u i)

def torusWordSum {n : ℕ} (letters : List (SignedLetter n)) (w : (Fin n → ℝ) → ℂ)
    (t B : ℝ) (u : M.Index → UnitAddCircle) : ℂ :=
  ((t : ℂ)^n)⁻¹*∑ z ∈ wordBox n t B,
    w (fun i => (z i : ℝ)/t)*M.torusWordPhase u (M.wordPoint letters z)

theorem torusWordPhase_coe (θ : M.Index → ℝ) (g : M.Point ℤ) :
    M.torusWordPhase (fun i => (θ i : UnitAddCircle)) g = M.wordPhase θ g := by
  letI := M.finiteIndex
  unfold torusWordPhase wordPhase
  have he' (i : M.Index) : g.coord i • (θ i : UnitAddCircle) =
      ((θ i*(g.coord i : ℝ) : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_comm]
  simp_rw [he']
  have he (s : Finset M.Index) :
      (∑ i ∈ s, ((θ i*(g.coord i : ℝ) : ℝ) : UnitAddCircle)) =
        ((∑ i ∈ s, θ i*(g.coord i : ℝ) : ℝ) : UnitAddCircle) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih => rw [sum_insert his,sum_insert his,ih,AddCircle.coe_add]
  rw [he,circleCharacter_coe]

theorem torusWordSum_coe {n : ℕ} (letters : List (SignedLetter n)) (w : (Fin n → ℝ) → ℂ)
    (t B : ℝ) (θ : M.Index → ℝ) :
    M.torusWordSum letters w t B (fun i => (θ i : UnitAddCircle)) = M.wordSum letters w t B θ := by
  simp only [torusWordSum,torusWordPhase_coe,wordSum]

theorem continuous_torusWordSum {n : ℕ} (letters : List (SignedLetter n)) (w : (Fin n → ℝ) → ℂ)
    (t B : ℝ) :
    letI := M.finiteIndex
    Continuous (M.torusWordSum letters w t B) := by
  letI := M.finiteIndex
  apply continuous_const.mul
  apply continuous_finsetSum
  intro z _
  apply continuous_const.mul
  unfold torusWordPhase circleCharacter
  apply continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp _)
  exact continuous_finsetSum _ fun i _ => (continuous_zsmul _).comp (continuous_apply i)

theorem one_le_torusWordHeight (t : ℝ) (θ : M.Index → UnitAddCircle) : 1 ≤ M.torusWordHeight t θ := by
  letI := M.finiteIndex
  unfold torusWordHeight
  apply le_inf' _ _
  intro q hq
  exact (by exact_mod_cast (mem_Icc.mp hq).1 : (1 : ℝ) ≤ q).trans (le_max_left _ _)

theorem heightTail_total (t A C : ℝ) (ht : 0 < t) (hC : 0 ≤ C) :
    letI := M.finiteIndex
    let N := Fintype.card M.Index
    ∀ (hA : (N : ℝ)+1 < A) (F : (M.Index → UnitAddCircle) → ℂ),
      (∀ θ, ‖F θ‖ ≤ C*(M.torusWordHeight t θ)^(-A)) →
      (∫⁻ θ, ENNReal.ofReal ‖F θ‖) ≤ ENNReal.ofReal
        (C*((2 : ℝ)^N+(2 : ℝ)^N*(2 : ℝ)^(N+1)/(1-(2 : ℝ)^((N : ℝ)+1-A)))/
          t^(∑ i : M.Index, M.weight i)) := by
  letI := M.finiteIndex
  let N := Fintype.card M.Index
  dsimp only
  intro hA F hF
  let S := {θ | M.torusWordHeight t θ ≤ 1}
  let T := t^(∑ i : M.Index, M.weight i)
  let q := (2 : ℝ)^((N : ℝ)+1-A)
  have hq : q < 1 := by
    unfold q
    exact (Real.rpow_lt_one_iff_of_pos (by norm_num)).mpr (Or.inl ⟨by norm_num,by linarith⟩)
  have hT : 0 < T := by unfold T; positivity
  have hS : MeasurableSet S := measurableSet_le (M.continuous_torusWordHeight t).measurable measurable_const
  have hLow (θ : M.Index → UnitAddCircle) (hθ : θ ∈ S) : ‖F θ‖ ≤ C := by
    have he : M.torusWordHeight t θ = 1 := le_antisymm hθ (M.one_le_torusWordHeight t θ)
    simpa only [he,Real.one_rpow,mul_one] using hF θ
  have hLowInt : (∫⁻ θ in S, ENNReal.ofReal ‖F θ‖) ≤ ENNReal.ofReal (C*2^N/T) := by
    calc
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal C :=
        lintegral_mono_ae (by filter_upwards [ae_restrict_mem hS] with θ hθ using ENNReal.ofReal_le_ofReal (hLow θ hθ))
      _ = ENNReal.ofReal C*volume S := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      _ ≤ ENNReal.ofReal C*ENNReal.ofReal ((2 : ℝ)^N/T) := by
        have hh := M.torus_heightSublevel t 1 ht le_rfl
        simp only [one_pow,mul_one] at hh
        gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC]; congr 1; ring
  have hHighInt : (∫⁻ θ in Sᶜ, ENNReal.ofReal ‖F θ‖) ≤
      ENNReal.ofReal (C*((2 : ℝ)^N*(2 : ℝ)^(N+1))/(T*(1-q))) := by
    simpa only [S,Set.compl_setOf,not_le,Real.one_rpow,mul_one,T,q] using
      M.heightTail t 1 A C ht le_rfl hC hA F hF
  rw [← lintegral_add_compl _ hS]
  refine (add_le_add hLowInt hHighInt).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change C*2^N/T+C*((2 : ℝ)^N*(2 : ℝ)^(N+1))/(T*(1-q)) =
    C*((2 : ℝ)^N+(2 : ℝ)^N*(2 : ℝ)^(N+1)/(1-q))/T
  field_simp [hT.ne',(sub_pos.mpr hq).ne']
  <;> ring

variable [M.AxisLaws] [M.BracketLaws]

theorem torusWordDecay {A : ℝ} (hA : 0 < A) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∃ m : ℕ,
    ∀ {n : ℕ} (letters : List (SignedLetter n)) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length →
      ∀ {W B : ℝ}, 1 ≤ W → 0 ≤ B →
      ∃ C ≥ 1, ∀ {w : (Fin n → ℝ) → ℂ}, WordDerivativeBound m w W →
      (∀ y : Fin n → ℝ, (∃ k, B < |y k|) → w y = 0) →
      ∀ {t : ℝ}, 1 ≤ t → ∀ θ : M.Index → UnitAddCircle,
        ‖M.torusWordSum letters w t B θ‖ ≤ C*(M.torusWordHeight t θ)^(-A) := by
  obtain ⟨s₀,hs₀,m,h⟩ := M.wordDecay_uniform hA
  refine ⟨s₀,hs₀,m,?_⟩
  intro n letters alts hn hl hc hlen W B hW hB
  obtain ⟨C,hC,hbound⟩ := h letters alts hn hl hc hlen hW hB
  refine ⟨C,hC,?_⟩
  intro w hw hs t ht θ
  have hlift (i : M.Index) : ∃ r : ℝ, (r : UnitAddCircle) = θ i := QuotientAddGroup.mk_surjective (θ i)
  choose r hr using hlift
  rw [← funext hr,M.torusWordSum_coe,M.torusWordHeight_coe]
  exact hbound hw hs ht r

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
namespace NilpotentActions

theorem integral_circleCharacter_zsmul (n : ℤ) :
    (∫ x : UnitAddCircle, circleCharacter (n • x)) = if n = 0 then 1 else 0 := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [← circleHaar_eq_volume,circleHaar]
  simp only [circleCharacter,← fourier_apply]
  split
  · rename_i hz
    simp [hz]
  · rename_i hn
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hn (by norm_num : 0 < (1 : ℝ)))

theorem circleCharacter_sum {ι : Type*} (S : Finset ι) (u : ι → UnitAddCircle) :
    circleCharacter (∑ i ∈ S, u i) = ∏ i ∈ S, circleCharacter (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [circleCharacter]
  | insert i S hi ih => rw [sum_insert hi,prod_insert hi,circleCharacter_add,ih]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d)

theorem norm_torusWordPhase (θ : M.Index → UnitAddCircle) (g : M.Point ℤ) :
    ‖M.torusWordPhase θ g‖ = 1 := norm_circleCharacter _

theorem integral_torusWordPhase_comparison (g h : M.Point ℤ) :
    letI := M.finiteIndex
    open scoped Classical in
    (∫ θ : M.Index → UnitAddCircle, M.torusWordPhase θ g*M.torusWordPhase (-θ) h) =
      if g = h then 1 else 0 := by
  classical
  letI := M.finiteIndex
  have hPhase (θ : M.Index → UnitAddCircle) :
      M.torusWordPhase θ g*M.torusWordPhase (-θ) h =
        ∏ i, circleCharacter ((g.coord i-h.coord i) • θ i) := by
    unfold torusWordPhase
    rw [← circleCharacter_add,← sum_add_distrib,circleCharacter_sum]
    simp only [Pi.neg_apply,zsmul_neg,sub_eq_add_neg,add_zsmul,neg_smul]
  simp_rw [hPhase]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i x => circleCharacter ((g.coord i-h.coord i) • x))]
  simp_rw [integral_circleCharacter_zsmul]
  by_cases he : g = h
  · simp [he]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ : ∃ i, g.coord i ≠ h.coord i := by
      by_contra! hh
      exact he (GradedModel.Point.ext (funext hh))
    exact prod_eq_zero (mem_univ i) (if_neg (sub_ne_zero.mpr hi))

theorem continuous_torusWordPhase (g : M.Point ℤ) :
    letI := M.finiteIndex
    Continuous (fun θ : M.Index → UnitAddCircle => M.torusWordPhase θ g) := by
  letI := M.finiteIndex
  unfold torusWordPhase circleCharacter
  apply continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp _)
  exact continuous_finsetSum _ fun i _ => (continuous_zsmul _).comp (continuous_apply i)

variable [M.ProductLaws]

open scoped Classical in
theorem weightedWordFiberFourier {n : ℕ} (letters : List (SignedLetter n))
    (w : (Fin n → ℝ) → ℂ) (t B : ℝ) (g : M.Point ℤ) :
    letI := M.finiteIndex
    (∫ θ : M.Index → UnitAddCircle, M.torusWordSum letters w t B θ*M.torusWordPhase (-θ) g) =
      ((t : ℂ)^n)⁻¹*∑ z ∈ (wordBox n t B).filter (fun z => M.wordPoint letters z = g),
        w (fun i => (z i : ℝ)/t) := by
  classical
  letI := M.finiteIndex
  let S := wordBox n t B
  have he (θ : M.Index → UnitAddCircle) :
      M.torusWordSum letters w t B θ*M.torusWordPhase (-θ) g =
        ((t : ℂ)^n)⁻¹*∑ z ∈ S, w (fun i => (z i : ℝ)/t)*
          (M.torusWordPhase θ (M.wordPoint letters z)*M.torusWordPhase (-θ) g) := by
    rw [torusWordSum,mul_assoc,sum_mul]
    simp_rw [mul_assoc]
    rfl
  simp_rw [he,integral_const_mul]
  rw [integral_finsetSum]
  · congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    rw [integral_const_mul,M.integral_torusWordPhase_comparison]
    split <;> simp
  · intro z _
    have hc := (M.continuous_torusWordPhase (M.wordPoint letters z)).mul
      ((M.continuous_torusWordPhase g).comp continuous_neg)
    exact (continuous_const.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped ContDiff ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

open scoped Classical in
theorem wordCount :
    letI := M.finiteIndex
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {n : ℕ} (letters : List (SignedLetter n)) (alts : List Bool),
      (letters.map SignedLetter.index).Nodup → List.Sublist alts (letters.map SignedLetter.yAxis) →
      alts.IsChain (· ≠ ·) → s₀ ≤ alts.length → ∀ {B : ℝ}, 0 ≤ B →
      ∃ C ≥ 0, ∀ {t : ℝ}, 1 ≤ t → ∀ g : M.Point ℤ,
        (((wordBox n t B).filter (fun z => M.wordPoint letters z = g)).card : ℝ) ≤
          C*t^n/t^(∑ i : M.Index, M.weight i) := by
  classical
  letI := M.finiteIndex
  let N := Fintype.card M.Index
  let A : ℝ := N+2
  have hA : (N : ℝ)+1 < A := by unfold A; linarith
  have hA₀ : 0 < A := by unfold A; positivity
  obtain ⟨s₀,hs₀,m,hDecay⟩ := M.torusWordDecay hA₀
  refine ⟨s₀,hs₀,?_⟩
  intro n letters alts hn hl hc hlen B hB
  let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨B+1,B+2,by linarith,by linarith⟩
  let w (x : Fin n → ℝ) : ℂ := φ x
  have hw : ContDiff ℝ ∞ w := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hs (x : Fin n → ℝ) (hx : ∃ i, B+2 < |x i|) : w x = 0 := by
    obtain ⟨i,hi⟩ := hx
    have hNo : x ∉ Function.support φ := by
      rw [φ.support_eq,Metric.mem_ball,dist_zero_right]
      exact not_lt_of_ge (hi.le.trans (norm_le_pi_norm x i))
    change ((φ x : ℝ) : ℂ) = 0
    rw [show φ x = 0 from not_not.mp hNo,Complex.ofReal_zero]
  obtain ⟨W,hW,hwD⟩ := exists_wordDerivativeBound m hw hs
  obtain ⟨D,hD,hbound⟩ := hDecay letters alts hn hl hc hlen hW (by linarith : 0 ≤ B+2)
  let q := (2 : ℝ)^((N : ℝ)+1-A)
  have hq : q < 1 := by
    unfold q A
    rw [show (N : ℝ)+1-((N : ℝ)+2) = -1 by ring,Real.rpow_neg_one]
    norm_num
  let C := D*((2 : ℝ)^N+(2 : ℝ)^N*(2 : ℝ)^(N+1)/(1-q))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro t ht g
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  let T := t^(∑ i : M.Index, M.weight i)
  let S := (wordBox n t B).filter (fun z => M.wordPoint letters z = g)
  let S' := (wordBox n t (B+2)).filter (fun z => M.wordPoint letters z = g)
  let x (z : Fin n → ℤ) (i : Fin n) := (z i : ℝ)/t
  have hSmall (z : Fin n → ℤ) (hz : z ∈ S) : ‖x z‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    change |(z i : ℝ)/t| ≤ B
    rw [abs_div,abs_of_pos ht₀,div_le_iff₀ ht₀]
    unfold wordBox at *
    have he := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hz).1 i)
    have ha := (abs_le.mpr he : |z i| ≤ ⌊B*t⌋)
    exact ((by exact_mod_cast ha : |(z i : ℝ)| ≤ (⌊B*t⌋ : ℝ))).trans (Int.floor_le _)
  have hSub : S ⊆ S' := by
    intro z hz
    refine mem_filter.mpr ⟨?_,(mem_filter.mp hz).2⟩
    have hz0 := (mem_filter.mp hz).1
    have hb (b : ℝ) : z ∈ wordBox n t b ↔ ∀ i, |(z i : ℝ)| ≤ b*t := by
      simp only [wordBox,Fintype.mem_piFinset,mem_Icc,← abs_le]
      exact forall_congr' fun i => by rw [Int.le_floor,Int.cast_abs]
    exact (hb (B+2)).mpr fun i =>
      ((hb B).mp hz0 i).trans (mul_le_mul_of_nonneg_right (by linarith) ht₀.le)
  have hOne (z : Fin n → ℤ) (hz : z ∈ S) : φ (x z) = 1 := by
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hSmall z hz).trans (by dsimp [φ]; linarith)
  have hCard : (S.card : ℝ) ≤ ∑ z ∈ S', φ (x z) := calc
    _ = ∑ z ∈ S, φ (x z) := by
      rw [← show (∑ _z ∈ S, (1 : ℝ)) = (S.card : ℝ) by simp]
      exact sum_congr rfl fun z hz => (hOne z hz).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub fun z _ _ => φ.nonneg' (x z)
  let F := M.torusWordSum letters w t (B+2)
  have hNorm : ‖∫ θ : M.Index → UnitAddCircle, F θ*M.torusWordPhase (-θ) g‖ ≤ C/T := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simp_rw [← ofReal_norm,norm_mul,M.norm_torusWordPhase,mul_one]
    exact M.heightTail_total t A D ht₀ (zero_le_one.trans hD) hA F
      (fun θ => hbound hwD hs ht θ)
  have hFiber : (t^n)⁻¹*(∑ z ∈ S', φ (x z)) ≤ C/T := by
    rw [M.weightedWordFiberFourier letters w t (B+2) g] at hNorm
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀.le] at hNorm
    have he : (∑ z ∈ S', w (x z)) = ((∑ z ∈ S', φ (x z) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
    change (t^n)⁻¹*‖∑ z ∈ S', w (x z)‖ ≤ _ at hNorm
    rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun z _ => φ.nonneg' (x z))] at hNorm
    exact hNorm
  have htN : 0 < t^n := pow_pos ht₀ _
  have hUpper := (div_le_iff₀ htN).mp (show (∑ z ∈ S', φ (x z))/t^n ≤ C/T by
    rw [div_eq_mul_inv,mul_comm]
    exact hFiber)
  exact hCard.trans (hUpper.trans_eq (by unfold T; ring))

end NilpotentActions.GradedModel
end
