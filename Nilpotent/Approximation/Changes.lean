module

public import Nilpotent.Approximation.Lists
public import Nilpotent.Geometry.ProductTiles

/-!
# Changes
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {Ω C V : Type*}

/-- At the current level a meeting suffices. Earlier levels require a crossing. -/
def exceptionalListChart (addr : ℕ → Ω → C) (mark : ℕ → C → Prop)
    (k : ℕ) (U : Set Ω) : Prop :=
  (∃ x ∈ U, mark k (addr k x)) ∨
  ∃ j < k, ∃ x ∈ U, ∃ y ∈ U, mark j (addr j x) ∧ addr j y ≠ addr j x

/-- The inherited object may be an entire ordered list of functions. Equality
here holds before evaluating any of those functions at a point. -/
theorem commonList (addr : ℕ → Ω → C) (mark : ℕ → C → Prop) (L : ℕ → C → V) (empty : V)
    (h0 : ∀ x, ¬ mark 0 (addr 0 x) → L 0 (addr 0 x) = empty)
    (hstep : ∀ j x, ¬ mark (j+1) (addr (j+1) x) → L (j+1) (addr (j+1) x) = L j (addr j x))
    (k : ℕ) (U : Set Ω) (h : ¬ exceptionalListChart addr mark k U) :
    ∃ v : V, ∀ x ∈ U, L k (addr k x) = v ∧ (0 < k → L (k-1) (addr (k-1) x) = v) := by
  have hnow (x) (hx : x ∈ U) : ¬ mark k (addr k x) := fun hm => h (.inl ⟨x,hx,hm⟩)
  have same (j : ℕ) (hj : j ≤ k) (x y : Ω) (hx : x ∈ U) (hy : y ∈ U)
      (hm : mark j (addr j x)) : addr j y = addr j x := by
    rcases hj.eq_or_lt with rfl | hj
    · exact (hnow x hx hm).elim
    exact of_not_not fun he => h (.inr ⟨j,hj,x,hx,y,hy,hm,he⟩)
  have hall (j : ℕ) (hj : j ≤ k) : ∃ v : V, ∀ x ∈ U, L j (addr j x) = v := by
    induction j with
    | zero =>
      by_cases hm : ∃ x ∈ U, mark 0 (addr 0 x)
      · obtain ⟨x,hx,hm⟩ := hm
        exact ⟨L 0 (addr 0 x),fun y hy => congrArg (L 0) (same 0 hj x y hx hy hm)⟩
      · exact ⟨empty,fun x hx => h0 x (fun hm' => hm ⟨x,hx,hm'⟩)⟩
    | succ j ih =>
      by_cases hm : ∃ x ∈ U, mark (j+1) (addr (j+1) x)
      · obtain ⟨x,hx,hm⟩ := hm
        exact ⟨L (j+1) (addr (j+1) x),fun y hy => congrArg (L (j+1)) (same _ hj x y hx hy hm)⟩
      · obtain ⟨v,hv⟩ := ih (by omega)
        exact ⟨v,fun x hx => (hstep j x (fun hm' => hm ⟨x,hx,hm'⟩)).trans (hv x hx)⟩
  obtain ⟨v,hv⟩ := hall k le_rfl
  refine ⟨v,fun x hx => ⟨hv x hx,?_⟩⟩
  cases k with
  | zero => simp
  | succ j => exact fun _ => (hstep j x (hnow x hx)).symm.trans (hv x hx)

namespace FrozenIncidenceCell

variable {X Y E : Type*} [Fintype X] [Fintype Y]

theorem commonReportedList (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ)
    (addr : ℕ → Ω → C) (hParent : ∀ j x, parent j (addr (j+1) x) = addr j x)
    (hKeep : ∀ j x, retained j (addr j x) = true → retained (j+1) (addr (j+1) x) = true)
    (k : ℕ) (U : Set Ω) :
    let L j c := (approximationState cell parent retained restarted K hδ R β τ j c).reportedList
    let mark j c := approximationReportChanged cell parent retained restarted K hδ R β τ (j,c)
    ¬ exceptionalListChart addr mark k U →
      ∃ v, ∀ x ∈ U, L k (addr k x) = v ∧ (0 < k → L (k-1) (addr (k-1) x) = v) := by
  intro L mark h
  refine commonList addr mark L [] ?_ ?_ k U h
  · intro x hx
    exact approximationState_outside cell parent retained restarted K hδ R β τ 0 _
      (Bool.eq_false_iff.mpr hx)
  · intro j x hx
    by_cases hc : retained (j+1) (addr (j+1) x) = true
    · have hn : ¬ (retained (j+1) (addr (j+1) x) = true ∧
          L (j+1) (addr (j+1) x) ≠ L j (parent j (addr (j+1) x))) := hx
      rw [hParent] at hn
      exact of_not_not fun hne => hn ⟨hc,hne⟩
    · have hp : retained j (addr j x) = false := Bool.eq_false_iff.mpr fun ht => hc (hKeep j x ht)
      exact (approximationState_outside cell parent retained restarted K hδ R β τ _ _
        (Bool.eq_false_iff.mpr hc)).trans
        (approximationState_outside cell parent retained restarted K hδ R β τ _ _ hp).symm

end FrozenIncidenceCell


namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def digitAddress (n : ℕ) (x : M.Point ℤ) : M.Point ℤ := ((M.cellDivision n).symm x).2

theorem digitAddress_eq_iff (n : ℕ) (x c : M.Point ℤ) :
    M.digitAddress n x = c ↔ x ∈ M.digitCell n c := by
  constructor
  · rintro rfl
    exact ⟨((M.cellDivision n).symm x).1,(M.cellDivision n).apply_symm_apply x⟩
  · rintro ⟨a,rfl⟩
    rw [digitAddress,Equiv.symm_apply_apply]

theorem digitCellUnion_card (n : ℕ) (S : Finset (M.Point ℤ)) :
    ((S.biUnion (M.latticeCellFinset n)).card : ℝ) =
      (S.card : ℝ)*((2 : ℝ)^n)^M.homogeneousDimension := by
  have hd : (S : Set (M.Point ℤ)).PairwiseDisjoint (M.latticeCellFinset n) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro x hp hq
    exact Set.disjoint_left.mp (M.digitCell_disjoint n hpq)
      ((M.mem_latticeCellFinset _ _ _).mp hp) ((M.mem_latticeCellFinset _ _ _).mp hq)
  rw [card_biUnion hd]
  simp [M.card_latticeCellFinset]

/-- A ball around an arbitrary real anchor meets boundedly many lattice
cells. The bound is uniform in the level, including the unit scale. -/
theorem digitCells_meeting {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (g : M.Point ℝ), ∃ S : Finset (M.Point ℤ), (S.card : ℝ) ≤ C ∧
      ∀ p, p ∈ S ↔ ∃ x ∈ M.digitCell n p, M.gaugeDist (M.latticeReal x) g ≤ A*(2 : ℝ)^n := by
  letI := M.finiteIndex
  obtain ⟨D,hD,hDiam⟩ := M.realIncidenceCell_diameter
  let R := 1+M.gaugeConstant*(D+A)
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hR : 1 ≤ R := le_add_of_nonneg_right (mul_nonneg hG (add_nonneg hD hA))
  let C := (3 : ℝ)^(Fintype.card M.Index)*(2*M.gaugeConstant*R)^M.homogeneousDimension
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n g
  let T := {p | ∃ x ∈ M.digitCell n p, M.gaugeDist (M.latticeReal x) g ≤ A*(2 : ℝ)^n}
  have hcard (S : Finset (M.Point ℤ)) (hS : ↑S ⊆ T) : (S.card : ℝ) ≤ C := by
    have hR' := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))
    have hU (y) (hy : y ∈ S.biUnion (M.latticeCellFinset n)) : M.gaugeDist (M.latticeReal y) g ≤ R*(2 : ℝ)^n := by
      obtain ⟨p,hp,hyp⟩ := mem_biUnion.mp hy
      obtain ⟨x,hxp,hx⟩ := hS hp
      have hxy := hDiam n p _ _ ((M.latticeReal_mem_realIncidenceCell n p y).mpr
        ((M.mem_latticeCellFinset n p y).mp hyp)) ((M.latticeReal_mem_realIncidenceCell n p x).mpr hxp)
      refine (M.gaugeDist_triangle _ (M.latticeReal x) _).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hxy hx) hG).trans ?_)
      rw [← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    have hc := M.lattice_count_real_center hR' g _ hU
    rw [M.digitCellUnion_card,← mul_assoc (2*M.gaugeConstant),mul_pow,← mul_assoc] at hc
    exact le_of_mul_le_mul_right hc (by positivity)
  have hfin : T.Finite := by
    by_contra h
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨S,hS,hsize⟩ := Set.Infinite.exists_subset_card_eq h k
    rw [← hsize] at hk
    exact hk.not_ge (hcard S hS)
  exact ⟨hfin.toFinset,hcard _ (fun _ hx => hfin.mem_toFinset.mp hx),fun _ => hfin.mem_toFinset⟩

theorem oldLists_bound {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {m n : ℕ}, m ≤ n → ∀ (g : M.Point ℝ) (L : M.Point ℤ → V),
      ∃ S : Finset V, (S.card : ℝ) ≤ C ∧ ∀ x, M.gaugeDist (M.latticeReal x) g ≤ A*(2 : ℝ)^m →
        L (M.digitAddress n x) ∈ S := by
  obtain ⟨C,hC,h⟩ := M.digitCells_meeting hA
  refine ⟨C,hC,?_⟩
  intro m n hmn g L
  obtain ⟨T,hT,hmem⟩ := h n g
  refine ⟨T.image L,(Nat.cast_le.mpr card_image_le).trans hT,?_⟩
  intro x hx
  exact mem_image_of_mem L ((hmem _).mpr ⟨x,(M.digitAddress_eq_iff n x _).mp rfl,
    hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmn) hA)⟩)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

def vertexWeighted (a : X → ℂ) (b : Y → ℂ) (J : Matrix X Y ℂ) : Matrix X Y ℂ :=
  fun x y => a x*J x y*b y

theorem vertexMul_bound (a : X → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i, ‖a i‖ ≤ A)
    (v : EuclideanSpace ℂ X) :
    ‖(WithLp.toLp 2 (fun i => a i * v i) : EuclideanSpace ℂ X)‖ ≤ A*‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  change ‖a i*v i‖^2 ≤ A^2*‖v i‖^2
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) _) (sq_nonneg _)

theorem vertexWeighted_norm [DecidableEq Y] (a : X → ℂ) (b : Y → ℂ) (J : Matrix X Y ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i, ‖a i‖ ≤ A) (hb : ∀ j, ‖b j‖ ≤ B) :
    ‖(vertexWeighted a b J).toEuclideanLin.toContinuousLinearMap‖ ≤
      A*B*‖J.toEuclideanLin.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let g : EuclideanSpace ℂ Y := WithLp.toLp 2 (fun j => b j * f j)
  have he : (vertexWeighted a b J).toEuclideanLin f =
      WithLp.toLp 2 (fun i => a i * (J.toEuclideanLin g) i) := by
    ext i
    change (∑ j, a i*J i j*b j*f j) = a i*∑ j, J i j*(b j*f j)
    simp only [mul_sum,mul_assoc]
  change ‖(vertexWeighted a b J).toEuclideanLin f‖ ≤ _
  rw [he]
  have hg : ‖g‖ ≤ B*‖f‖ := vertexMul_bound b hB hb f
  refine (vertexMul_bound a hA ha _).trans ?_
  have hJ := (J.toEuclideanLin.toContinuousLinearMap.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hJ hA).trans_eq (by ring)

theorem schur_unit_norm [DecidableEq Y] (J : Matrix X Y ℂ)
    (hr : ∀ i, ∑ j, ‖J i j‖ ≤ 1) (hc : ∀ j, ∑ i, ‖J i j‖ ≤ 1) :
    ‖J.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have h (i : X) : ‖∑ j, J i j*f j‖^2 ≤ ∑ j, ‖J i j‖*‖f j‖^2 := by
    have hu := norm_weighted_sum_sq_le_subprob univ (fun j => ‖J i j‖)
      (fun j => (‖f j‖ : ℂ)) (fun _ _ => norm_nonneg _) (hr i)
    simp only [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hu
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp_rw [norm_mul]
    refine le_trans ?_ hu
    rw [show (∑ j, (‖J i j‖ : ℂ)*(‖f j‖ : ℂ)) = ((∑ j, ‖J i j‖*‖f j‖ : ℝ) : ℂ) by simp,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hc j)


theorem unitFiberSum {E V : Type*} (S : Finset E) (π : E → V) (a : X → V)
    (ha : Function.Injective a) (J : E → ℂ) {s : ℝ} (hs : 0 < s)
    (hc : (S.card : ℝ) ≤ s) (hJ : ∀ e ∈ S, ‖J e‖ ≤ 1) :
    (∑ i, ‖∑ e ∈ S, if π e = a i then J e / (s : ℂ) else 0‖) ≤ 1 := by
  refine (sum_le_sum fun i _ => norm_sum_le S _).trans ?_
  rw [sum_comm]
  have h (e) (he : e ∈ S) :
      (∑ i, ‖if π e = a i then J e / (s : ℂ) else 0‖) ≤ 1/s := by
    by_cases hm : ∃ i, π e = a i
    · obtain ⟨i,hi⟩ := hm
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · rw [ite_eq_left hi,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]
        exact div_le_div_of_nonneg_right (hJ e he) hs.le
      · intro j _ hji
        rw [ite_eq_right (fun hj => hji (ha (hj.symm.trans hi))),norm_zero]
    · push Not at hm
      simp [hm,hs.le]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one hs]
  exact hc

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def incidenceWindow (S : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ) (s : ℝ)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) : Matrix X Y ℂ :=
  fun i j => M.incidenceEntry S R s (x i) (y j)

/-- Unit accuracy allows the empty report. Each lattice row has at most 2ⁿ
edges, and normalization divides all the entries by 2ⁿ. -/
theorem emptyCellResidual [DecidableEq Y] (n : ℕ) (p : M.Point ℤ) (R : M.Point ℤ → ℂ)
    (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) (hx : Function.Injective x)
    (hy : Function.Injective y) (hR : ∀ e ∈ M.latticeCellFinset n p, ‖R e‖ ≤ 1) :
    ‖(M.incidenceWindow (M.latticeCellFinset n p) R ((2 : ℝ)^n) x y).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  letI : DecidableEq M.IncidenceRow := Classical.decEq _
  apply schur_unit_norm
  · intro i
    have hc := M.card_cellRow_le (n := n) p _ _ M.yWeight M.incidenceRowX_opp_injective (x i)
    have h := unitFiberSum ((M.latticeCellFinset n p).filter (fun e => M.incidenceRowX e = x i))
      M.incidenceRowY y hy R (s := (2 : ℝ)^n) (by positivity) (by exact_mod_cast hc)
      (fun e he => hR e (mem_filter.mp he).1)
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun j _ => congrArg norm ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : M.incidenceRowX e = x i <;> by_cases hf : M.incidenceRowY e = y j <;> simp [he,hf]
  · intro j
    have hc := M.card_cellRow_le (n := n) p _ _ M.xWeight M.incidenceRowY_opp_injective (y j)
    have h := unitFiberSum ((M.latticeCellFinset n p).filter (fun e => M.incidenceRowY e = y j))
      M.incidenceRowX x hx R (s := (2 : ℝ)^n) (by positivity) (by exact_mod_cast hc)
      (fun e he => hR e (mem_filter.mp he).1)
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun i _ => congrArg norm ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : M.incidenceRowX e = x i <;> by_cases hf : M.incidenceRowY e = y j <;> simp [he,hf]

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The cell and test chart differ by the scale factor s/t since the two
vertex normalizations cancel. All incident edges of the two windows are used. -/
theorem incidenceEntry_cellSum (n : ℕ) (T S : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ)
    (t : ℝ) (x y : M.IncidenceRow)
    (h : ∀ e, M.incidenceRowX e = x → M.incidenceRowY e = y → e ∈ S ∧ M.digitAddress n e ∈ T) :
    M.incidenceEntry S R t x y = (((2 : ℝ)^n/t : ℝ) : ℂ) *
      ∑ p ∈ T, M.incidenceEntry (M.latticeCellFinset n p) R ((2 : ℝ)^n) x y := by
  by_cases he : ∃ e, M.incidenceRowX e = x ∧ M.incidenceRowY e = y
  · obtain ⟨e,rfl,rfl⟩ := he
    obtain ⟨heS,heT⟩ := h e rfl rfl
    have heC := (M.mem_latticeCellFinset n (M.digitAddress n e) e).mpr
      ((M.digitAddress_eq_iff n e _).mp rfl)
    rw [M.incidenceEntry_eq_nonzero_slot S R t heS,sum_eq_single_of_mem _ heT]
    · rw [M.incidenceEntry_eq_nonzero_slot _ R _ heC,Complex.ofReal_div]
      have hne : (((2 : ℝ)^n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (2 : ℝ)^n ≠ 0 by positivity)
      rw [div_mul_div_comm,mul_comm _ (R e),mul_div_mul_right _ _ hne]
    · intro p _ hp
      apply M.incidenceEntry_eq_zero_of_no_edge
      rintro ⟨u,hu,hx,hy⟩
      have heq := M.incidenceRow_pair_injective (Prod.ext hx hy)
      subst u
      exact hp ((M.digitAddress_eq_iff n e p).mpr ((M.mem_latticeCellFinset _ _ _).mp hu)).symm
  · have h0 (W : Finset (M.Point ℤ)) (s : ℝ) : M.incidenceEntry W R s x y = 0 :=
      M.incidenceEntry_eq_zero_of_no_edge _ _ _ _ _ fun ⟨e,_,hxy⟩ => he ⟨e,hxy⟩
    simp only [h0,sum_const_zero,mul_zero]

theorem vertexWeighted_cellSum (n : ℕ) (T S : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ)
    (t : ℝ) (x : X → M.IncidenceRow) (y : Y → M.IncidenceRow) (a : X → ℂ) (b : Y → ℂ)
    (h : ∀ i j, a i ≠ 0 → b j ≠ 0 → ∀ e, M.incidenceRowX e = x i → M.incidenceRowY e = y j →
      e ∈ S ∧ M.digitAddress n e ∈ T) :
    vertexWeighted a b (M.incidenceWindow S R t x y) =
      (((2 : ℝ)^n/t : ℝ) : ℂ) • ∑ p ∈ T, vertexWeighted a b
        (M.incidenceWindow (M.latticeCellFinset n p) R ((2 : ℝ)^n) x y) := by
  ext i j
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,vertexWeighted,incidenceWindow]
  by_cases hi : a i = 0
  · simp [hi]
  by_cases hj : b j = 0
  · simp [hj]
  rw [M.incidenceEntry_cellSum n T S R t _ _ (h i j hi hj)]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun p _ => by ring

set_option maxHeartbeats 1100000 in
/-- The chart may use a real anchor. The scale ratio is the only dependence
on the final subdivision. Both multipliers are functions of one vertex. -/
theorem chartResidual [DecidableEq Y] {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (g : M.Point ℝ) {t : ℝ}, 0 < t → (2 : ℝ)^n ≤ L*t →
      ∀ (S : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ) (x : X → M.IncidenceRow)
        (y : Y → M.IncidenceRow) (a : X → ℂ) (b : Y → ℂ) {P Q θ : ℝ},
        0 ≤ P → 0 ≤ Q → 0 ≤ θ → (∀ i, ‖a i‖ ≤ P) → (∀ j, ‖b j‖ ≤ Q) →
        (∀ i j, a i ≠ 0 → b j ≠ 0 → ∀ e, M.incidenceRowX e = x i → M.incidenceRowY e = y j →
          e ∈ S ∧ M.gaugeDist (M.latticeReal e) g ≤ A*(2 : ℝ)^n) →
        (∀ p, (∃ e ∈ M.digitCell n p, M.gaugeDist (M.latticeReal e) g ≤ A*(2 : ℝ)^n) →
          ‖(M.incidenceWindow (M.latticeCellFinset n p) R ((2 : ℝ)^n) x y).toEuclideanLin.toContinuousLinearMap‖ ≤ θ) →
        ‖(vertexWeighted a b (M.incidenceWindow S R t x y)).toEuclideanLin.toContinuousLinearMap‖ ≤ C*θ*P*Q := by
  obtain ⟨N,hN,hMeet⟩ := M.digitCells_meeting hA
  refine ⟨L*N,mul_nonneg hL hN,?_⟩
  intro n g t ht hScale S R x y a b P Q θ hP hQ hθ ha hb hWin hLocal
  obtain ⟨T,hT,hmem⟩ := hMeet n g
  rw [M.vertexWeighted_cellSum n T S R t x y a b (fun i j hi hj e hx hy =>
    ⟨(hWin i j hi hj e hx hy).1, (hmem _).mpr ⟨e,(M.digitAddress_eq_iff n e _).mp rfl,
      (hWin i j hi hj e hx hy).2⟩⟩)]
  rw [map_smul,map_sum,map_smul,map_sum,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ p ∈ T, (vertexWeighted a b
      (M.incidenceWindow (M.latticeCellFinset n p) R ((2 : ℝ)^n) x y)).toEuclideanLin.toContinuousLinearMap‖
      ≤ N*(P*Q*θ) := by
    refine (norm_sum_le _ _).trans ?_
    have hOne (p) (hp : p ∈ T) := (vertexWeighted_norm a b
      (M.incidenceWindow (M.latticeCellFinset n p) R ((2 : ℝ)^n) x y) hP hQ ha hb).trans
      (mul_le_mul_of_nonneg_left (hLocal p ((hmem _).mp hp)) (mul_nonneg hP hQ))
    refine (sum_le_sum hOne).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hT (by positivity)
  exact (mul_le_mul ((div_le_iff₀ ht).mpr hScale) hsum (norm_nonneg _) hL).trans_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def subtractReportedLists {X Y : Type*} (A B : List ((X → ℂ) × (Y → ℂ))) : List ((X → ℂ) × (Y → ℂ)) :=
  A ++ B.map fun p => (fun x => -p.1 x,p.2)

theorem subtractReportedLists_sum {X Y : Type*} (A B : List ((X → ℂ) × (Y → ℂ))) (x : X) (y : Y) :
    ((subtractReportedLists A B).map fun p => p.1 x*p.2 y).sum =
      (A.map fun p => p.1 x*p.2 y).sum-(B.map fun p => p.1 x*p.2 y).sum := by
  unfold subtractReportedLists
  rw [List.map_append,List.sum_append,List.map_map,sub_eq_add_neg]
  apply congrArg (_ + ·)
  induction B with
  | nil => simp
  | cons p b ih => simp only [List.map_cons,List.sum_cons,Function.comp_apply,neg_mul,ih]; ring

theorem subtractReportedLists_bounds {X Y : Type*} (A B : List ((X → ℂ) × (Y → ℂ)))
    (ha : ∀ p ∈ A, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1)
    (hb : ∀ p ∈ B, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1) :
    ∀ p ∈ subtractReportedLists A B, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ha p hp
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨fun x => by simpa only [norm_neg] using (hb q hq).1 x,(hb q hq).2⟩

structure ReportedFieldFactor where
  index : ℕ
  second : Bool
  conjugate : Bool

def reportedFieldFactor {X Y : Type*} (q : ReportedFieldFactor) (L : List ((X → ℂ) × (Y → ℂ)))
    (x : X) (y : Y) : ℂ :=
  match L[q.index]? with
  | none => 0
  | some p =>
    let v := if q.second then p.2 y else p.1 x
    if q.conjugate then star v else v

theorem reportedFieldFactor_norm {X Y : Type*} (q : ReportedFieldFactor) (L : List ((X → ℂ) × (Y → ℂ)))
    (hL : ∀ p ∈ L, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1) (x : X) (y : Y) :
    ‖reportedFieldFactor q L x y‖ ≤ 1 := by
  unfold reportedFieldFactor
  split
  · simp
  · rename_i p h
    obtain ⟨hX,hY⟩ := hL p (List.mem_of_getElem? h)
    cases q.second <;> cases q.conjugate <;> simp [hX,hY]

def ReportedFieldTerm (Ω : Type*) := (Ω → ℂ) × List ReportedFieldFactor

def reportedField {Ω X Y : Type*} (terms : List (ReportedFieldTerm Ω))
    (L : List ((X → ℂ) × (Y → ℂ))) (x : X) (y : Y) (ω : Ω) : ℂ :=
  (terms.map fun p => p.1 ω*((p.2.map fun q => reportedFieldFactor q L x y).prod)).sum

theorem reportedField_norm {Ω X Y : Type*} (terms : List (ReportedFieldTerm Ω))
    (L : List ((X → ℂ) × (Y → ℂ))) (x : X) (y : Y) (ω : Ω)
    (hL : ∀ p ∈ L, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1)
    {A : ℝ} (hA : ∀ p ∈ terms, ‖p.1 ω‖ ≤ A) : ‖reportedField terms L x y ω‖ ≤ terms.length*A := by
  have hProduct (P : List ReportedFieldFactor) : ‖(P.map fun q => reportedFieldFactor q L x y).prod‖ ≤ 1 := by
    induction P with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons,List.prod_cons,norm_mul]
      exact (mul_le_mul (reportedFieldFactor_norm q L hL x y) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  induction terms with
  | nil => simp [reportedField]
  | cons q qs ih =>
    unfold reportedField
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun p hp => hA p (List.mem_cons_of_mem _ hp))) |>.trans_eq (add_comm _ _)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hProduct q.2)).trans (hA q List.mem_cons_self)

set_option maxHeartbeats 900000 in
/-- A fixed expression in the ordered lists has no change off the marked
points. The weight of those points is summed over every transition. -/
theorem listFieldVariation {Ω X Y : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (points : Finset Ω) (roots : Finset Ω) (hRoots : roots ⊆ points)
    (mark : ℕ → Finset Ω) (hMark : ∀ k, mark k ⊆ points)
    (x : Ω → X) (y : Ω → Y) (terms : List (ReportedFieldTerm Ω))
    (lists : ℕ → Ω → List ((X → ℂ) × (Y → ℂ))) (n : ℕ) {A V W : ℝ} (hA : 0 ≤ A)
    (hTerms : ∀ ω ∈ points, ∀ p ∈ terms, ‖p.1 ω‖ ≤ A)
    (hLists : ∀ k ω, ∀ p ∈ lists k ω, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1)
    (hOutside : ∀ k ω, ω ∉ roots → lists k ω = [])
    (hChange : ∀ k ω, ω ∉ mark k → lists (k+1) ω = lists k ω)
    (hEmpty : ∀ ω, reportedField terms [] (x ω) (y ω) ω = 0)
    (hV : finiteMass μ roots ≤ V) (hW : (∑ k ∈ range n, finiteMass μ (mark k)) ≤ W) :
    let f k ω := reportedField terms (lists k ω) (x ω) (y ω) ω
    let K := (terms.length : ℝ)*A
    ∀ j, (∑ ω ∈ points, μ ω*‖f j ω‖^2)+(∑ k ∈ range n, ∑ ω ∈ points, μ ω*‖f (k+1) ω-f k ω‖) ≤
      K^2*V+2*K*W := by
  intro f K j
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hA
  have hf (k ω) (hω : ω ∈ points) : ‖f k ω‖ ≤ K :=
    reportedField_norm terms _ _ _ _ (hLists k ω) (hTerms ω hω)
  have hZ (k ω) (hω : ω ∉ roots) : f k ω = 0 := by
    dsimp only [f]
    rw [hOutside k ω hω]
    exact hEmpty ω
  have hD (k ω) (hω : ω ∉ mark k) : f (k+1) ω-f k ω = 0 := by dsimp only [f]; rw [hChange k ω hω,sub_self]
  have hF : (∑ ω ∈ points, μ ω*‖f j ω‖^2) ≤ K^2*V := by
    rw [← sum_subset hRoots (fun ω _ hω => by rw [hZ j ω hω,norm_zero,zero_pow (by decide),mul_zero])]
    refine (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf j ω (hRoots hω)) _) (hμ ω)).trans ?_
    rw [← sum_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
  have hMk (k) : (∑ ω ∈ points, μ ω*‖f (k+1) ω-f k ω‖) ≤ 2*K*finiteMass μ (mark k) := by
    rw [← sum_subset (hMark k) (fun ω _ hω => by rw [hD k ω hω,norm_zero,mul_zero])]
    have hDiff (ω) (hω : ω ∈ mark k) : ‖f (k+1) ω-f k ω‖ ≤ 2*K := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hf _ ω (hMark k hω)) (hf _ ω (hMark k hω)))
    refine (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hDiff ω hω) (hμ ω)).trans_eq ?_
    rw [← sum_mul,mul_comm]
    rfl
  refine add_le_add hF ((sum_le_sum fun k _ => hMk k).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hW (by positivity)

/-- For differences of two approximations, charge an overlap of marked
cells only once. Each family may use its own roots and update times. -/
theorem differenceListFieldVariation {Ω X Y : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (points : Finset Ω) (roots : Bool → Finset Ω) (hRoots : ∀ b, roots b ⊆ points)
    (mark : Bool → ℕ → Finset Ω) (hMark : ∀ b k, mark b k ⊆ points)
    (x : Ω → X) (y : Ω → Y) (terms : List (ReportedFieldTerm Ω))
    (L : Bool → ℕ → Ω → List ((X → ℂ) × (Y → ℂ))) (n : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hTerms : ∀ ω ∈ points, ∀ p ∈ terms, ‖p.1 ω‖ ≤ A)
    (hLists : ∀ b k ω, ∀ p ∈ L b k ω, (∀ x, ‖p.1 x‖ ≤ 1) ∧ ∀ y, ‖p.2 y‖ ≤ 1)
    (hOutside : ∀ b k ω, ω ∉ roots b → L b k ω = [])
    (hChange : ∀ b k ω, ω ∉ mark b k → L b (k+1) ω = L b k ω)
    (hEmpty : ∀ ω, reportedField terms [] (x ω) (y ω) ω = 0)
    (V W : Bool → ℝ) (hV : ∀ b, finiteMass μ (roots b) ≤ V b)
    (hW : ∀ b, (∑ k ∈ range n, finiteMass μ (mark b k)) ≤ W b) :
    let f k ω := reportedField terms (subtractReportedLists (L false k ω) (L true k ω)) (x ω) (y ω) ω
    let K := (terms.length : ℝ)*A
    ∀ j, (∑ ω ∈ points, μ ω*‖f j ω‖^2)+(∑ k ∈ range n, ∑ ω ∈ points, μ ω*‖f (k+1) ω-f k ω‖) ≤
      K^2*(V false+V true)+2*K*(W false+W true) := by
  have hu (s t : Finset Ω) : finiteMass μ (s ∪ t) ≤ finiteMass μ s + finiteMass μ t := by
    unfold finiteMass
    exact (le_add_of_nonneg_right (sum_nonneg (s := s ∩ t) (fun i _ => hμ i))).trans_eq
      (sum_union_inter (s₁ := s) (s₂ := t) (f := μ))
  refine listFieldVariation μ hμ points (roots false ∪ roots true)
    (union_subset (hRoots _) (hRoots _)) (fun k => mark false k ∪ mark true k)
    (fun k => union_subset (hMark _ k) (hMark _ k)) x y terms
    (fun k ω => subtractReportedLists (L false k ω) (L true k ω)) n hA hTerms
    (fun k ω => subtractReportedLists_bounds _ _ (hLists _ k ω) (hLists _ k ω))
    ?_ ?_ hEmpty ((hu _ _).trans (add_le_add (hV _) (hV _))) ?_
  · intro k ω hω
    simp only [mem_union,not_or] at hω
    rw [hOutside false k ω hω.1,hOutside true k ω hω.2]
    rfl
  · intro k ω hω
    simp only [mem_union,not_or] at hω
    rw [hChange false k ω hω.1,hChange true k ω hω.2]
  · refine (sum_le_sum (fun k _ => hu (mark false k) (mark true k))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (hW _) (hW _)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Levels here are the binary exponents of cell sizes. Larger exponents
therefore denote coarser cells. -/
abbrev CellLabel := ℕ × M.Point ℤ

def cellVolume (q : M.CellLabel) : ℝ := ((2 : ℝ)^q.1)^M.homogeneousDimension

omit [M.ProductLaws] in
theorem cellVolume_nonneg (q : M.CellLabel) : 0 ≤ M.cellVolume q := by
  unfold cellVolume
  positivity

def chartTouches (A : ℝ) (n : ℕ) (q : M.CellLabel) (z : M.Point ℤ) : Prop :=
  n ≤ q.1 ∧ (∃ x ∈ M.digitCell q.1 q.2, M.gaugeDist (M.latticeReal x) (M.latticeReal z) < A*2^n) ∧
    (n < q.1 → ∃ y ∉ M.digitCell q.1 q.2, M.gaugeDist (M.latticeReal y) (M.latticeReal z) < A*2^n)

def markNeighborhood {A : ℝ} (hA : 0 < A) (n : ℕ) (q : M.CellLabel) : Finset (M.Point ℤ) :=
  if n ≤ q.1 then
    (M.latticeBoundaryPoints_finite q.1 (show 0 ≤ A*2^n by positivity) q.2).toFinset ∪
      (if n = q.1 then M.latticeCellFinset q.1 q.2 else ∅)
  else ∅

theorem mem_markNeighborhood {A : ℝ} (hA : 0 < A) {n : ℕ} {q : M.CellLabel} {z : M.Point ℤ}
    (hz : M.chartTouches A n q z) : z ∈ M.markNeighborhood hA n q := by
  obtain ⟨hle,hx,hy⟩ := hz
  rw [markNeighborhood,ite_eq_left hle,mem_union,Set.Finite.mem_toFinset]
  rcases hle.eq_or_lt with he | hn
  · rw [ite_eq_left he,M.mem_latticeCellFinset]
    by_cases hm : z ∈ M.digitCell q.1 q.2
    · exact Or.inr hm
    · exact Or.inl ⟨hx,z,hm,by rw [gaugeDist,mul_inv_cancel,(M.gauge_eq_zero_iff 1).mpr rfl]; positivity⟩
  · exact Or.inl ⟨hx,hy hn⟩

theorem markNeighborhood_bound {A : ℝ} (hA : 0 < A) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ K ≥ (0 : ℝ), ∀ n (q : M.CellLabel), n ≤ q.1 →
      ((M.markNeighborhood hA n q).card : ℝ) ≤ K*ρ^(q.1-n)*M.cellVolume q := by
  obtain ⟨ε,hε,h⟩ := M.incidenceBoundary
  obtain ⟨C,hC,hb⟩ := h A hA
  let ρ := ((2 : ℝ)⁻¹)^ε
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  refine ⟨ρ,hρ,hρ₁,C+1,by positivity,?_⟩
  intro n q hn
  have hRatio : ((2 : ℝ)^n/2^q.1)^ε = ρ^(q.1-n) := by
    have he : (2 : ℝ)^n/2^q.1 = (2⁻¹ : ℝ)^(q.1-n) := by
      rw [inv_pow_sub₀ (by norm_num : (2:ℝ) ≠ 0) hn,div_eq_inv_mul]
    rw [he,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm]
    dsimp only [ρ]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have hB := hb q.1 (s := (2 : ℝ)^n) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hn) q.2
  rw [hRatio] at hB
  let F := M.latticeBoundaryPoints_finite q.1 (show 0 ≤ A*2^n by positivity) q.2
  have hF : (F.toFinset.card : ℝ) ≤ C*ρ^(q.1-n)*M.cellVolume q := by
    rw [← Set.ncard_eq_toFinset_card _ F]
    exact hB
  rw [markNeighborhood,ite_eq_left hn]
  by_cases he : n = q.1
  · rw [ite_eq_left he]
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hF le_rfl).trans_eq ?_
    simp only [he,tsub_self,pow_zero,mul_one,M.card_latticeCellFinset,Nat.cast_pow,Nat.cast_ofNat,cellVolume]
    ring
  · rw [ite_eq_right he,union_empty]
    exact hF.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hρ _))
      (M.cellVolume_nonneg _))


theorem markNeighborhood_total {A : ℝ} (hA : 0 < A) :
    ∃ K ≥ (0 : ℝ), ∀ (q : M.CellLabel) (I : Finset ℕ),
      (∑ n ∈ I, ((M.markNeighborhood hA n q).card : ℝ)) ≤ K*M.cellVolume q := by
  obtain ⟨ρ,hρ,hρ₁,C,hC,h⟩ := M.markNeighborhood_bound hA
  have hpos : 0 < 1-ρ := sub_pos.mpr hρ₁
  refine ⟨C*(1-ρ)⁻¹,by positivity,?_⟩
  intro q I
  let J := range (q.1+1)
  have hGeom : (∑ n ∈ J, ρ^(q.1-n)) ≤ (1-ρ)⁻¹ := by
    have hh : (∑ n ∈ J, ρ^(q.1-n)) = ∑ n ∈ J, ρ^n := by
      simpa [J] using sum_range_reflect (fun i => ρ^i) (q.1+1)
    rw [hh]
    exact ((summable_geometric_of_lt_one hρ hρ₁).sum_le_tsum _ (fun k _ => pow_nonneg hρ k)).trans_eq
      (tsum_geometric_of_lt_one hρ hρ₁)
  rw [← sum_subset (inter_subset_left (s₁ := I) (s₂ := J))]
  · refine (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
    refine (sum_le_sum (fun n hn => h n q (Nat.le_of_lt_succ (mem_range.mp hn)))).trans ?_
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGeom hC) (M.cellVolume_nonneg _)
  · intro n hn hn'
    have hx : ¬ n ≤ q.1 := fun h => hn' (mem_inter.mpr ⟨hn,mem_range.mpr (Nat.lt_succ_of_le h)⟩)
    rw [markNeighborhood,ite_eq_right hx,card_empty,Nat.cast_zero]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def markCover {A : ℝ} (hA : 0 < A) (T : Finset M.CellLabel) (n : ℕ) : Finset (M.Point ℤ) :=
  T.biUnion (M.markNeighborhood hA n)

theorem markCover_total {A : ℝ} (hA : 0 < A) :
    ∃ K ≥ (0 : ℝ), ∀ (T : Finset M.CellLabel) (I : Finset ℕ),
      (∑ n ∈ I, ((M.markCover hA T n).card : ℝ)) ≤ K*(∑ q ∈ T, M.cellVolume q) := by
  obtain ⟨K,hK,h⟩ := M.markNeighborhood_total hA
  refine ⟨K,hK,?_⟩
  intro T I
  calc
    _ ≤ ∑ n ∈ I, ∑ q ∈ T, ((M.markNeighborhood hA n q).card : ℝ) := by
      refine sum_le_sum fun n hn => ?_
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ _ := by rw [sum_comm,mul_sum]; exact sum_le_sum fun q _ => h q I

def meetsCell (g : M.Point ℝ) (R : ℝ) (q : M.CellLabel) : Prop :=
  ∃ x ∈ M.digitCell q.1 q.2, M.gaugeDist (M.latticeReal x) g ≤ R

def marksUnder (T : Finset M.CellLabel) (m : ℕ) (p : M.Point ℤ) : Finset M.CellLabel :=
  T.filter fun q => M.digitCell q.1 q.2 ⊆ M.digitCell m p

/-- All scale-m cells meeting a real ball are counted once, even when many
different marks in the ball have the same ancestor. -/
theorem meetingRoots :
    ∃ C ≥ (0 : ℝ), ∀ m : ℕ, ∀ {R : ℝ}, 2^m ≤ R → ∀ g : M.Point ℝ,
      ∃ S : Finset (M.Point ℤ), (S.card : ℝ)*((2 : ℝ)^m)^M.homogeneousDimension ≤
        C*R^M.homogeneousDimension ∧ ∀ p, p ∈ S ↔ M.meetsCell g R (m,p) := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,h⟩ := M.cellRootWeight
  refine ⟨C,hC,?_⟩
  intro m R hR g
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨_,_,hS⟩ := M.digitCells_meeting (A := R/2^m) (by positivity)
  obtain ⟨S,_,hmem⟩ := hS m g
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0)] at hmem
  exact ⟨S,h m hR g S (fun p hp => (hmem p).mp hp),hmem⟩

theorem smallMark_sum {m : ℕ} {R P : ℝ} {g : M.Point ℝ} (T : Finset M.CellLabel)
    (S : Finset (M.Point ℤ)) (hS : ∀ p, M.meetsCell g R (m,p) → p ∈ S)
    (hm : ∀ q ∈ T, q.1 ≤ m) (hT : ∀ q ∈ T, M.meetsCell g R q)
    (hP : ∀ p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension) :
    ∑ q ∈ T, M.cellVolume q ≤ P*((S.card : ℝ)*((2:ℝ)^m)^M.homogeneousDimension) := by
  unfold meetsCell at hT
  choose! w hw hd using hT
  let root (q : M.CellLabel) := M.digitAddress m (w q)
  have hw' (q) : w q ∈ M.digitCell m (root q) := (M.digitAddress_eq_iff m _ _).mp rfl
  have hmap : ∀ q ∈ T, root q ∈ S := fun q hq => hS _ ⟨w q, hw' q, hd q hq⟩
  rw [← sum_fiberwise_of_maps_to hmap M.cellVolume]
  calc
    _ ≤ ∑ _p ∈ S, P*((2:ℝ)^m)^M.homogeneousDimension := by
      refine sum_le_sum fun p _ => le_trans ?_ (hP p)
      apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => M.cellVolume_nonneg q)
      intro q hq
      obtain ⟨hqt,rfl⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqt,(M.digitCell_le_or_disjoint (hm q hqt) _ _).resolve_right
        fun hdj => Set.disjoint_left.mp hdj (hw q hqt) (hw' q)⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The constants are uniform in the ball, the anchor, the number of scales
and the gaps between them. The cover also counts the same-scale charges. -/
theorem smallMarkPacking {A : ℝ} (hA : 0 < A) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) {R P : ℝ}, 2^m ≤ R → 0 ≤ P → ∀ (g : M.Point ℝ)
      (T : Finset M.CellLabel) (I : Finset ℕ),
      (∀ q ∈ T, q.1 ≤ m) → (∀ q ∈ T, M.meetsCell g R q) →
      (∀ p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension) →
      (∑ q ∈ T, M.cellVolume q) + (∑ n ∈ I, ((M.markCover hA T n).card : ℝ)) ≤
        C*P*R^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.meetingRoots
  obtain ⟨K,hK,hK'⟩ := M.markCover_total hA
  refine ⟨(1+K)*C,by positivity,?_⟩
  intro m R P hR hP g T I hm hT hmass
  obtain ⟨S,hS,hmem⟩ := h m hR g
  have hs := (M.smallMark_sum T S (fun p => (hmem p).mpr) hm hT hmass).trans
    (mul_le_mul_of_nonneg_left hS hP)
  refine (add_le_add hs ((hK' T I).trans (mul_le_mul_of_nonneg_left hs hK))).trans_eq ?_
  ring

variable {ι : Type*}

omit [M.ProductLaws] in
theorem cover_window_sum (I : Finset ℕ) (U : ℕ → Finset (M.Point ℤ))
    (S : ℕ → Finset ι) (F : ℕ → ι → Finset (M.Point ℤ))
    (hU : ∀ n ∈ I, ∀ i ∈ S n, F n i ⊆ U n) {B : ℝ}
    (hB : ∀ n ∈ I, ∀ p, (((S n).filter fun i => p ∈ F n i).card : ℝ) ≤ B) :
    (∑ n ∈ I, ∑ i ∈ S n, ((F n i).card : ℝ)) ≤ (∑ n ∈ I, ((U n).card : ℝ))*B := by
  rw [sum_mul]
  exact sum_le_sum fun n hn => boundedOverlap_window_sum (S n) (F n) (U n) (hU n hn) (hB n hn)

omit [M.ProductLaws] in
theorem cover_window_integral [MeasurableSpace ι] (μ : ℕ → Measure ι)
    (I : Finset ℕ) (U : ℕ → Finset (M.Point ℤ))
    (E : ℕ → Set ι) (F : ℕ → ι → Finset (M.Point ℤ))
    (hE : ∀ n ∈ I, MeasurableSet (E n))
    (hm : ∀ n ∈ I, ∀ p, MeasurableSet {i | p ∈ F n i})
    (hU : ∀ n ∈ I, ∀ i ∈ E n, F n i ⊆ U n) {B : ℝ≥0∞}
    (hB : ∀ n ∈ I, ∀ p, μ n {i | p ∈ F n i} ≤ B) :
    (∑ n ∈ I, ∫⁻ i in E n, ((F n i).card : ℝ≥0∞) ∂μ n) ≤
      ENNReal.ofReal (∑ n ∈ I, ((U n).card : ℝ))*B := by
  rw [← Nat.cast_sum,ENNReal.ofReal_natCast,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun n hn => boundedOverlap_window_integral (μ n) (E n) (hE n hn)
    (F n) (U n) (hm n hn) (hU n hn) (hB n hn)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def markCrossing (T : Finset M.CellLabel) (n : ℕ) (U : Set (M.Point ℤ)) : Prop :=
  ∃ q ∈ T, n ≤ q.1 ∧ (∃ x ∈ U, x ∈ M.digitCell q.1 q.2) ∧
    (n < q.1 → ∃ y ∈ U, y ∉ M.digitCell q.1 q.2)

theorem exceptionalListChart_crossing (T : Finset M.CellLabel) (e : ℕ → ℕ)
    (k : ℕ) (he : ∀ j < k, e k ≤ e j) (mark : ℕ → M.Point ℤ → Prop)
    (hm : ∀ j ≤ k, ∀ p, mark j p → (e j,p) ∈ T)
    (U : Set (M.Point ℤ))
    (h : exceptionalListChart (fun j => M.digitAddress (e j)) mark k U) :
    M.markCrossing T (e k) U := by
  rcases h with ⟨x,hx,hmark⟩ | ⟨j,hj,x,hx,y,hy,hmark,hd⟩
  · exact ⟨_,hm k le_rfl _ hmark,le_rfl,⟨x,hx,(M.digitAddress_eq_iff _ _ _).mp rfl⟩,
      fun hlt => (lt_irrefl _ hlt).elim⟩
  · exact ⟨_,hm j hj.le _ hmark,he j hj,⟨x,hx,(M.digitAddress_eq_iff _ _ _).mp rfl⟩,
      fun _ => ⟨y,hy,fun hy' => hd ((M.digitAddress_eq_iff _ _ _).mpr hy')⟩⟩

theorem markCrossing_cover {A : ℝ} (hA : 0 < A) (T : Finset M.CellLabel) (n : ℕ)
    (U : Set (M.Point ℤ)) (h : M.markCrossing T n U) (F : Finset (M.Point ℤ))
    (hd : ∀ z ∈ F, ∀ x ∈ U, M.gaugeDist (M.latticeReal x) (M.latticeReal z) < A*2^n) :
    F ⊆ M.markCover hA T n := by
  obtain ⟨q,hq,hn,⟨x,hx,hx'⟩,hy⟩ := h
  intro z hz
  refine mem_biUnion.mpr ⟨q,hq,M.mem_markNeighborhood hA ⟨hn,⟨x,hx',hd z hz x hx⟩,?_⟩⟩
  intro hlt
  obtain ⟨y,hy,hy'⟩ := hy hlt
  exact ⟨y,hy',hd z hz y hy⟩

def localMarks (T : Finset M.CellLabel) (m : ℕ) (g : M.Point ℝ) (R : ℝ) : Finset M.CellLabel :=
  T.filter fun q => q.1 ≤ m ∧ M.meetsCell g R q

/-- A single generation of nearby roots accounts for all larger ancestors.
The outside witness stays outside the smaller cell by nesting. -/
theorem markCrossing_local (T : Finset M.CellLabel) {m n : ℕ} (hn : n ≤ m)
    (g : M.Point ℝ) (R : ℝ) (S : Finset (M.Point ℤ))
    (hS : ∀ p, M.meetsCell g R (m,p) → p ∈ S)
    (U : Set (M.Point ℤ)) (hU : ∀ x ∈ U, M.gaugeDist (M.latticeReal x) g ≤ R)
    (h : M.markCrossing T n U) :
    M.markCrossing (M.localMarks T m g R ∪ S.image (Prod.mk m)) n U := by
  obtain ⟨q,hq,hnq,⟨x,hx,hx'⟩,hy⟩ := h
  by_cases hle : q.1 ≤ m
  · exact ⟨q,mem_union_left _ (mem_filter.mpr ⟨hq,hle,x,hx',hU x hx⟩),hnq,⟨x,hx,hx'⟩,hy⟩
  have hlt := lt_of_not_ge hle
  let p := M.digitAddress m x
  have hxp : x ∈ M.digitCell m p := (M.digitAddress_eq_iff m x p).mp rfl
  have hp := hS p ⟨x,hxp,hU x hx⟩
  have hsub := (M.digitCell_le_or_disjoint hlt.le p q.2).resolve_right
    fun hd => Set.disjoint_left.mp hd hxp hx'
  obtain ⟨y,hy,hy'⟩ := hy (hn.trans_lt hlt)
  exact ⟨(m,p),mem_union_right _ (mem_image_of_mem (Prod.mk m) hp),hn,⟨x,hx,hxp⟩,
    fun _ => ⟨y,hy,fun hym => hy' (hsub hym)⟩⟩

theorem localMarks_mass (T : Finset M.CellLabel) (m : ℕ) (g : M.Point ℝ) (R : ℝ)
    (S : Finset (M.Point ℤ)) (hS : ∀ p, M.meetsCell g R (m,p) → p ∈ S)
    {P : ℝ} (hP : ∀ p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension) :
    (∑ q ∈ M.localMarks T m g R ∪ S.image (Prod.mk m), M.cellVolume q) ≤
      (P+1)*((S.card : ℝ)*((2:ℝ)^m)^M.homogeneousDimension) := by
  let T' := M.localMarks T m g R
  have hT' : ∀ p, ∑ q ∈ M.marksUnder T' m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension := by
    intro p
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => M.cellVolume_nonneg q)) (hP p)
    intro q hq
    obtain ⟨hq,hsub⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,hsub⟩
  have hs := M.smallMark_sum T' S hS (fun _ h => (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.2) hT'
  have hr : (∑ q ∈ S.image (Prod.mk m), M.cellVolume q) =
      (S.card : ℝ)*((2:ℝ)^m)^M.homogeneousDimension := by
    rw [sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
    simp [cellVolume]
  rw [add_mul,one_mul]
  have h := sum_union_inter (s₁ := T') (s₂ := S.image (Prod.mk m)) (f := M.cellVolume)
  refine (le_of_le_of_eq (le_add_of_nonneg_right (sum_nonneg fun q _ => M.cellVolume_nonneg q)) h).trans ?_
  exact add_le_add hs hr.le

/-- All exceptional charts in a ball are covered simultaneously.
Only roots and marks at or below the root size are charged. -/
theorem exceptionPacking {A : ℝ} (hA : 0 < A) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) {R P : ℝ}, 2^m ≤ R → 0 ≤ P → ∀ (g : M.Point ℝ)
      (T : Finset M.CellLabel) (I : Finset ℕ),
      (∀ p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension) →
      ∃ W : ℕ → Finset (M.Point ℤ),
        (∑ n ∈ I, ((W n).card : ℝ)) ≤ C*(P+1)*R^M.homogeneousDimension ∧
        ∀ n ≤ m, ∀ U : Set (M.Point ℤ), M.markCrossing T n U →
          (∀ x ∈ U, M.gaugeDist (M.latticeReal x) g ≤ R) →
          ∀ F : Finset (M.Point ℤ),
            (∀ z ∈ F, ∀ x ∈ U, M.gaugeDist (M.latticeReal x) (M.latticeReal z) < A*2^n) →
            F ⊆ W n := by
  obtain ⟨C,hC,h⟩ := M.meetingRoots
  obtain ⟨K,hK,hK'⟩ := M.markCover_total hA
  refine ⟨K*C,by positivity,?_⟩
  intro m R P hR hP g T I hmass
  obtain ⟨S,hS,hmem⟩ := h m hR g
  let T' := M.localMarks T m g R ∪ S.image (Prod.mk m)
  refine ⟨M.markCover hA T',?_,?_⟩
  · have hs := (M.localMarks_mass T m g R S (fun p => (hmem p).mpr) hmass).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
    refine ((hK' T' I).trans (mul_le_mul_of_nonneg_left hs hK)).trans_eq ?_
    ring
  · intro n hn U hu hU F hd
    exact M.markCrossing_cover hA T' n U
      (M.markCrossing_local T hn g R S (fun p => (hmem p).mpr) U hU hu) F hd

theorem exceptionPacking_global {ι : Type*} [MeasurableSpace ι] {A : ℝ} (hA : 0 < A) :
    ∃ K ≥ (0 : ℝ), ∀ (T : Finset M.CellLabel) (I : Finset ℕ) {V : ℝ},
      (∑ q ∈ T, M.cellVolume q) ≤ V → ∀ (μ : ℕ → Measure ι)
      (E : ℕ → Set ι) (F : ℕ → ι → Finset (M.Point ℤ)) (U : ℕ → ι → Set (M.Point ℤ)),
      (∀ n ∈ I, MeasurableSet (E n)) →
      (∀ n ∈ I, ∀ p, MeasurableSet {i | p ∈ F n i}) →
      (∀ n ∈ I, ∀ i ∈ E n, M.markCrossing T n (U n i)) →
      (∀ n ∈ I, ∀ i ∈ E n, ∀ z ∈ F n i, ∀ x ∈ U n i,
        M.gaugeDist (M.latticeReal x) (M.latticeReal z) < A*2^n) →
      ∀ B : ℝ≥0∞, (∀ n ∈ I, ∀ p, μ n {i | p ∈ F n i} ≤ B) →
      (∑ n ∈ I, ∫⁻ i in E n, ((F n i).card : ℝ≥0∞) ∂μ n) ≤ ENNReal.ofReal (K*V)*B := by
  obtain ⟨K,hK,h⟩ := M.markCover_total hA
  refine ⟨K,hK,?_⟩
  intro T I V hV μ E F U hE hm hc hd B hB
  refine (M.cover_window_integral μ I (M.markCover hA T) E F hE hm
    (fun n hn i hi => M.markCrossing_cover hA T n (U n i) (hc n hn i hi)
      (F n i) (hd n hn i hi)) hB).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ((h T I).trans
    (mul_le_mul_of_nonneg_left hV hK))) (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- Free real coordinates on the kernel of the horizontal projection. -/
def verticalRealCoordinates : (M.verticalIndices → ℝ) ≃ M.Vertical (R := ℝ) where
  toFun a := ⟨⟨fun i => if h : i ≠ M.xIndex ∧ i ≠ M.yIndex then a ⟨i,h⟩ else 0⟩, by
    change ofAdd ((if h : M.xIndex ≠ M.xIndex ∧ M.xIndex ≠ M.yIndex then a ⟨M.xIndex,h⟩ else 0),
      (if h : M.yIndex ≠ M.xIndex ∧ M.yIndex ≠ M.yIndex then a ⟨M.yIndex,h⟩ else 0)) = 1
    simp⟩
  invFun u i := u.val.coord i.val
  left_inv a := by
    funext i
    exact dite_eq_left i.property
  right_inv u := by
    apply Subtype.ext
    ext i
    have hu : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) := congrArg toAdd u.property
    by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · exact dite_eq_left hi
    · simp only [not_and_or,not_not] at hi
      rcases hi with rfl | rfl
      · simpa using (congrArg Prod.fst hu).symm
      · simpa using (congrArg Prod.snd hu).symm

def verticalTranslate (g : M.Vertical (R := ℝ)) (x : M.verticalIndices → ℝ) :
    M.verticalIndices → ℝ :=
  M.verticalRealCoordinates.symm (M.verticalRealCoordinates x * g)

theorem verticalTranslate_preserves (g : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    MeasurePreserving (M.verticalTranslate g) volume volume := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let e (x : M.verticalIndices → ℝ) := (M.verticalRealCoordinates x).val.coord
  let C (i : M.verticalIndices) (x : M.verticalIndices → ℝ) := g.val.coord i.val+
    (M.correction i.val).eval₂ (Int.castRingHom ℝ) (Sum.elim (e x) g.val.coord)
  have hm (i : M.verticalIndices) : Measurable (C i) := by
    refine measurable_const.add (M.measurable_eval_correction i.val _ ?_)
    intro j
    cases j with
    | inl j =>
      change Measurable fun x : M.verticalIndices → ℝ =>
        if h : j ≠ M.xIndex ∧ j ≠ M.yIndex then x ⟨j,h⟩ else 0
      by_cases hj : j ≠ M.xIndex ∧ j ≠ M.yIndex
      · simp only [dite_eq_left hj]; exact measurable_pi_apply _
      · simp only [dite_eq_right hj]; exact measurable_const
    | inr j => exact measurable_const
  have hl (i : M.verticalIndices) (x y : M.verticalIndices → ℝ)
      (h : ∀ j : M.verticalIndices, M.weight j.val < M.weight i.val → x j = y j) :
      C i x = C i y := by
    refine congrArg (g.val.coord i.val + ·) (M.correction_eval_congr_below i.val ?_)
    intro j hj
    cases j with
    | inl j =>
      change e x j = e y j
      dsimp [e,verticalRealCoordinates]
      split
      · exact h _ hj
      · rfl
    | inr j => rfl
  have he : M.verticalTranslate g = triangularShift univ C := by
    funext x i
    have hx : e x i.val = x i := dite_eq_left i.property
    simp only [triangularShift,mem_univ,ite_true,C]
    change e x i.val+g.val.coord i.val+_ = x i+(g.val.coord i.val+_)
    rw [hx,add_assoc]
  rw [he]
  exact triangularShift_preserves (fun i => M.weight i.val) C hm hl univ

def verticalUnitCube : Set (M.verticalIndices → ℝ) :=
  Set.pi Set.univ fun _ => Set.Ico 0 1

def verticalOriginCube (m : M.Vertical (R := ℤ)) : Set (M.verticalIndices → ℝ) :=
  M.verticalTranslate (M.verticalCoefficientHom (Int.castRingHom ℝ) m)⁻¹ ⁻¹' M.verticalUnitCube

omit [M.ProductLaws] in
theorem measurableSet_verticalUnitCube : MeasurableSet M.verticalUnitCube := by
  let _ := M.finiteIndex
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurableSet_verticalOriginCube (m : M.Vertical (R := ℤ)) :
    MeasurableSet (M.verticalOriginCube m) :=
  M.measurableSet_verticalUnitCube.preimage (M.verticalTranslate_preserves _).measurable

theorem verticalOriginCube_volume (m : M.Vertical (R := ℤ)) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    volume (M.verticalOriginCube m) = 1 := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  rw [verticalOriginCube,(M.verticalTranslate_preserves _).measure_preimage
    M.measurableSet_verticalUnitCube.nullMeasurableSet,verticalUnitCube,volume_pi_pi]
  simp [Real.volume_Ico]

theorem mem_verticalOriginCube (x : M.verticalIndices → ℝ) (m : M.Vertical (R := ℤ)) :
    x ∈ M.verticalOriginCube m ↔ ∃ ρ : M.Vertical (R := ℝ),
      (∀ i, ρ.val.coord i ∈ Set.Ico (0 : ℝ) 1) ∧
      ρ.val*M.latticeReal m.val = (M.verticalRealCoordinates x).val := by
  let u := M.verticalRealCoordinates x * (M.verticalCoefficientHom (Int.castRingHom ℝ) m)⁻¹
  have hu : u.val = (M.verticalRealCoordinates x).val * (M.latticeReal m.val)⁻¹ := rfl
  constructor
  · intro hx
    refine ⟨u,?_,by rw [hu,inv_mul_cancel_right]⟩
    intro i
    by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
    · exact hx ⟨i,hi⟩ (Set.mem_univ _)
    have hz : (u.val.coord M.xIndex,u.val.coord M.yIndex) = (0,0) := congrArg toAdd u.property
    simp only [not_and_or,not_not] at hi
    rcases hi with rfl | rfl
    · rw [show u.val.coord M.xIndex = 0 from congrArg Prod.fst hz]
      exact ⟨le_rfl,zero_lt_one⟩
    · rw [show u.val.coord M.yIndex = 0 from congrArg Prod.snd hz]
      exact ⟨le_rfl,zero_lt_one⟩
  · rintro ⟨ρ,hρ,he⟩
    have he' : u.val = ρ.val := by rw [hu,← he,mul_inv_cancel_right]
    intro i _
    change u.val.coord i.val ∈ _
    rw [he']
    exact hρ i.val

theorem verticalOriginCube_partition (x : M.verticalIndices → ℝ) :
    ∃! m, x ∈ M.verticalOriginCube m := by
  simp_rw [M.mem_verticalOriginCube]
  exact M.cubeVerticalDivision (M.verticalRealCoordinates x)


theorem lintegral_verticalOriginCubes (f : (M.verticalIndices → ℝ) → ℝ≥0∞) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ x, f x) = ∑' m, ∫⁻ x in M.verticalOriginCube m, f x := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let _ : Countable (M.Vertical (R := ℤ)) :=
    Countable.of_equiv (M.verticalIndices → ℤ) M.verticalLatticeCoordinates
  have hU : (⋃ m, M.verticalOriginCube m) = Set.univ := by
    ext x
    rw [Set.mem_iUnion,iff_true_intro (Set.mem_univ x),iff_true]
    exact (M.verticalOriginCube_partition x).exists
  have hd : Pairwise fun i j => Disjoint (M.verticalOriginCube i) (M.verticalOriginCube j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij ((M.verticalOriginCube_partition x).unique hx hy)
  have h := lintegral_iUnion (μ := volume) M.measurableSet_verticalOriginCube hd f
  rwa [hU,Measure.restrict_univ] at h

theorem verticalOriginCube_weight (f : (M.verticalIndices → ℝ) → ℝ≥0∞)
    (w : M.Vertical (R := ℤ) → ℝ≥0∞) (h : ∀ m, ∀ x ∈ M.verticalOriginCube m, f x = w m) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ x, f x) = ∑' m, w m := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  rw [M.lintegral_verticalOriginCubes]
  apply tsum_congr
  intro m
  have he : (∫⁻ x in M.verticalOriginCube m, f x) = ∫⁻ _x in M.verticalOriginCube m, w m :=
    lintegral_congr_ae ((ae_restrict_mem (M.measurableSet_verticalOriginCube m)).mono (h m))
  rw [he,setLIntegral_const,M.verticalOriginCube_volume,mul_one]

theorem verticalOriginCube_bound (f : (M.verticalIndices → ℝ) → ℝ≥0∞)
    (w : M.Vertical (R := ℤ) → ℝ≥0∞) (h : ∀ m, ∀ x ∈ M.verticalOriginCube m, f x ≤ w m) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ x, f x) ≤ ∑' m, w m := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  rw [M.lintegral_verticalOriginCubes]
  refine tsum_le_tsum fun m => ?_
  have he : (∫⁻ x in M.verticalOriginCube m, f x) ≤ ∫⁻ _x in M.verticalOriginCube m, w m :=
    lintegral_mono_ae ((ae_restrict_mem (M.measurableSet_verticalOriginCube m)).mono (h m))
  rwa [setLIntegral_const,M.verticalOriginCube_volume,mul_one] at he

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- For each fixed horizontal anchor, every origin in the same unit cube
has a common integral representative at scale t. -/
theorem shiftedRepresentative (m : M.Vertical (R := ℤ)) (b : M.Point ℤ)
    {t : ℕ} (ht : 0 < t) (ξ : M.verticalIndices → ℝ) (hξ : ξ ∈ M.verticalOriginCube m) :
    let g := M.dilate (t : ℝ) (M.verticalRealCoordinates ξ).val * M.latticeReal b
    let p := (M.verticalLatticeDilate t m).val * b
    M.gaugeDist g (M.latticeReal p) < (t : ℝ) := by
  intro g p
  obtain ⟨ρ,hρ,he⟩ := (M.mem_verticalOriginCube ξ m).mp hξ
  have hρ' : M.gauge ρ.val < 1 := by
    apply (M.gauge_lt_iff _ zero_le_one).mpr
    intro i
    rw [one_pow,abs_of_nonneg (hρ i).1]
    exact (hρ i).2
  have ht' : 0 < (t : ℝ) := by positivity
  dsimp only [g,p,verticalLatticeDilate]
  rw [M.latticeReal_mul,M.gaugeDist_mul_right,M.latticeReal_dilate,Int.cast_natCast,
    ← he,M.dilate_mul_point,gaugeDist,mul_inv_cancel_right,M.gauge_dilate ht']
  exact (mul_lt_mul_of_pos_left hρ' ht').trans_eq (mul_one _)

def representativeNeighborhood (A : ℝ) (n : ℕ) (p : M.Point ℤ) : Set (M.Point ℤ) :=
  {x | M.gaugeDist (M.latticeReal x) (M.latticeReal p) < M.gaugeConstant*(A+1)*2^n}

theorem shiftedNeighborhood (m : M.Vertical (R := ℤ)) (b : M.Point ℤ)
    {t n : ℕ} (ht : 0 < t) (htn : (t : ℝ) ≤ 2^n)
    (ξ : M.verticalIndices → ℝ) (hξ : ξ ∈ M.verticalOriginCube m) {A : ℝ}
    (x : M.Point ℤ) (hx : M.gaugeDist (M.latticeReal x)
      (M.dilate (t : ℝ) (M.verticalRealCoordinates ξ).val * M.latticeReal b) ≤ A*2^n) :
    x ∈ M.representativeNeighborhood A n ((M.verticalLatticeDilate t m).val*b) := by
  have hg := (M.shiftedRepresentative m b ht ξ hξ).trans_le htn
  change M.gaugeDist (M.latticeReal x) (M.latticeReal ((M.verticalLatticeDilate t m).val*b)) <
    M.gaugeConstant*(A+1)*2^n
  refine (M.gaugeDist_triangle _ (M.dilate (t : ℝ) (M.verticalRealCoordinates ξ).val * M.latticeReal b) _).trans_lt ?_
  rw [mul_assoc M.gaugeConstant,add_mul,one_mul]
  exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hx hg) (zero_lt_one.trans_le M.one_le_gaugeConstant)

theorem representativeNeighborhood_diameter {A : ℝ} (n : ℕ) (p : M.Point ℤ)
    {x z : M.Point ℤ} (hx : x ∈ M.representativeNeighborhood A n p)
    (hz : z ∈ M.representativeNeighborhood A n p) :
    M.gaugeDist (M.latticeReal x) (M.latticeReal z) < (2*M.gaugeConstant^2*(A+1))*2^n := by
  change M.gaugeDist (M.latticeReal x) (M.latticeReal p) < M.gaugeConstant*(A+1)*2^n at hx
  change M.gaugeDist (M.latticeReal z) (M.latticeReal p) < M.gaugeConstant*(A+1)*2^n at hz
  refine (M.gaugeDist_triangle _ (M.latticeReal p) _).trans_lt ?_
  rw [M.gaugeDist_symm (M.latticeReal p) (M.latticeReal z)]
  refine (mul_lt_mul_of_pos_left (add_lt_add hx hz) (zero_lt_one.trans_le M.one_le_gaugeConstant)).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

variable {Ω C X Y : Type*}

def reportedValue (L : List ((X → ℂ) × (Y → ℂ))) (x : X) (y : Y) : ℂ :=
  (L.map fun p => p.1 x*p.2 y).sum

/-- A change in the test can occur everywhere. Only the second term needs a
marked neighborhood. The entries of the two lists are evaluated at the
same physical pair of vertices. -/
theorem shiftedListDifference (addr : ℕ → Ω → C) (mark : ℕ → C → Prop)
    (L : ℕ → C → List ((X → ℂ) × (Y → ℂ))) (H : ℕ → Ω → ℂ)
    (x : Ω → X) (y : Ω → Y)
    (h0 : ∀ z, ¬ mark 0 (addr 0 z) → L 0 (addr 0 z) = [])
    (hstep : ∀ j z, ¬ mark (j+1) (addr (j+1) z) → L (j+1) (addr (j+1) z) = L j (addr j z))
    (k : ℕ) (U : Set Ω) (z : Ω) (hz : z ∈ U) :
    let V j := reportedValue (L j (addr j z)) (x z) (y z)
    let D := subtractReportedLists (L k (addr k z)) (L (k-1) (addr (k-1) z))
    (H k z-V k)-(H (k-1) z-V (k-1)) =
      (H k z-H (k-1) z)-reportedValue D (x z) (y z) ∧
    (reportedValue D (x z) (y z) ≠ 0 → exceptionalListChart addr mark k U) := by
  intro V D
  have hD : reportedValue D (x z) (y z) = V k-V (k-1) :=
    subtractReportedLists_sum _ _ _ _
  rw [hD]
  refine ⟨by ring,?_⟩
  intro hne
  by_contra hn
  obtain ⟨v,hv⟩ := commonList addr mark L [] h0 hstep k U hn
  apply hne
  by_cases hk : 0 < k
  · dsimp only [V]
    rw [(hv z hz).1,(hv z hz).2 hk,sub_self]
  · rw [show k-1 = k by omega,sub_self]

theorem shiftedList_test_sum (I : Finset ℕ) (H V : ℕ → ℂ)
    (E : ℕ → Prop) (hE : ∀ k ∈ I, V k ≠ V (k-1) → E k)
    {B : ℝ} (hB : (∑ k ∈ I, ‖H k-H (k-1)‖) ≤ B) :
    (∑ k ∈ I, ‖(H k-V k)-(H (k-1)-V (k-1))‖) ≤
      B + ∑ k ∈ I.filter E, ‖V k-V (k-1)‖ := by
  rw [sum_filter]
  refine le_trans ?_ (add_le_add hB le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [show (H k-V k)-(H (k-1)-V (k-1)) = (H k-H (k-1))-(V k-V (k-1)) by ring]
  split
  · exact norm_sub_le _ _
  · rename_i hn
    rw [of_not_not (fun hne => hn (hE k hk hne)),sub_self,sub_zero,add_zero]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable {ι : Type*}

/-- Several chart indices may share one origin. Integrating over the
corresponding cube charges the sum of their representative weights. -/
theorem representative_window_mass (S : Finset ι) (origin : ι → M.Vertical (R := ℤ))
    (F : ι → Finset (M.Point ℤ)) (f : (M.verticalIndices → ℝ) → ℝ≥0∞)
    (hf : ∀ m, ∀ ξ ∈ M.verticalOriginCube m,
      f ξ ≤ ∑ i ∈ S.filter (fun i => origin i = m), ((F i).card : ℝ≥0∞)) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ ξ, f ξ) ≤ ∑ i ∈ S, ((F i).card : ℝ≥0∞) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  refine (M.verticalOriginCube_bound f _ hf).trans_eq ?_
  rw [tsum_eq_sum (s := S.image origin)]
  · exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem origin hi) _
  · intro m hm
    apply sum_eq_zero
    intro i hi
    obtain ⟨his,hie⟩ := mem_filter.mp hi
    exact (hm (mem_image.mpr ⟨i,his,hie⟩)).elim

theorem shiftedListBounds (I : Finset ℕ) (S : ℕ → Finset ι)
    (origin : ℕ → ι → M.Vertical (R := ℤ))
    (F : ℕ → ι → Finset (M.Point ℤ)) (f : ℕ → (M.verticalIndices → ℝ) → ℝ≥0∞)
    (hf : ∀ n ∈ I, ∀ m, ∀ ξ ∈ M.verticalOriginCube m,
      f n ξ ≤ ∑ i ∈ (S n).filter (fun i => origin n i = m), ((F n i).card : ℝ≥0∞))
    (W : ℕ → Finset (M.Point ℤ)) (hW : ∀ n ∈ I, ∀ i ∈ S n, F n i ⊆ W n)
    {B V : ℝ} (hB : 0 ≤ B) (hov : ∀ n ∈ I, ∀ p, (((S n).filter fun i => p ∈ F n i).card : ℝ) ≤ B)
    (hV : (∑ n ∈ I, ((W n).card : ℝ)) ≤ V) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∑ n ∈ I, ∫⁻ ξ, f n ξ) ≤ ENNReal.ofReal (V*B) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  refine (sum_le_sum fun n hn => M.representative_window_mass (S n) (origin n) (F n) (f n)
    (hf n hn)).trans ?_
  have hs := (M.cover_window_sum I W S F hW hov).trans (mul_le_mul_of_nonneg_right hV hB)
  have he := ENNReal.ofReal_le_ofReal hs
  simpa only [← Nat.cast_sum,ENNReal.ofReal_natCast] using he


/-- At a fixed level every nonempty list has a witness near the support.
A uniform diameter bound puts its whole window in one enlarged ball. -/
theorem shiftedList_level (S : Finset ι) (origin : ι → M.Vertical (R := ℤ))
    (F : ι → Finset (M.Point ℤ)) (f : (M.verticalIndices → ℝ) → ℝ≥0∞)
    (hf : ∀ m, ∀ ξ ∈ M.verticalOriginCube m,
      f ξ ≤ ∑ i ∈ S.filter (fun i => origin i = m), ((F i).card : ℝ≥0∞))
    {A D B : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hov : ∀ p, ((S.filter fun i => p ∈ F i).card : ℝ) ≤ B)
    (g : M.Point ℝ)
    (hw : ∀ i ∈ S, ∃ y : M.Point ℝ, M.gaugeDist y g ≤ A*D ∧
      ∀ z ∈ F i, M.gaugeDist (M.latticeReal z) y ≤ A*D) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (∫⁻ ξ, f ξ) ≤ ENNReal.ofReal
      (M.matrixBallConstant (M.gaugeConstant*(A+A))*D^M.homogeneousDimension*B) := by
  let _ := M.finiteIndex
  let _ : Fintype M.verticalIndices := Fintype.ofFinite _
  let W := S.biUnion F
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hR : 1 ≤ (1+M.gaugeConstant*(A+A))*D :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) hD
  have hmem (z) (hz : z ∈ W) : M.gaugeDist (M.latticeReal z) g ≤ (1+M.gaugeConstant*(A+A))*D := by
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,hzy⟩ := hw i hi
    refine (M.gaugeDist_triangle _ y _).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (hzy z hz) hy) hG).trans ?_
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hD)
  have hcard := M.lattice_count_real_center hR g W hmem
  rw [← mul_assoc (2*M.gaugeConstant),mul_pow,← mul_assoc] at hcard
  have hsum := (boundedOverlap_window_sum S F W
    (fun i hi _ hz => mem_biUnion.mpr ⟨i,hi,hz⟩) hov).trans (mul_le_mul_of_nonneg_right hcard hB)
  refine (M.representative_window_mass S origin F f hf).trans ?_
  simpa only [← Nat.cast_sum,ENNReal.ofReal_natCast,matrixBallConstant] using
    ENNReal.ofReal_le_ofReal hsum


theorem shiftedList_local {A : ℝ} (hA : 0 < A) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) {R P : ℝ}, 2^m ≤ R → 0 ≤ P → ∀ (g : M.Point ℝ)
      (T : Finset M.CellLabel) (I : Finset ℕ), (∀ n ∈ I, n ≤ m) →
      (∀ p, ∑ q ∈ M.marksUnder T m p, M.cellVolume q ≤ P*((2:ℝ)^m)^M.homogeneousDimension) →
      ∀ (S : ℕ → Finset ι) (origin : ℕ → ι → M.Vertical (R := ℤ))
        (F : ℕ → ι → Finset (M.Point ℤ)) (f : ℕ → (M.verticalIndices → ℝ) → ℝ≥0∞)
        (U : ℕ → ι → Set (M.Point ℤ)),
      (∀ n ∈ I, ∀ p, ∀ ξ ∈ M.verticalOriginCube p,
        f n ξ ≤ ∑ i ∈ (S n).filter (fun i => origin n i = p), ((F n i).card : ℝ≥0∞)) →
      (∀ n ∈ I, ∀ i ∈ S n, M.markCrossing T n (U n i)) →
      (∀ n ∈ I, ∀ i ∈ S n, ∀ x ∈ U n i, M.gaugeDist (M.latticeReal x) g ≤ R) →
      (∀ n ∈ I, ∀ i ∈ S n, ∀ z ∈ F n i, ∀ x ∈ U n i,
        M.gaugeDist (M.latticeReal x) (M.latticeReal z) < A*2^n) →
      ∀ B : ℝ, 0 ≤ B → (∀ n ∈ I, ∀ p, (((S n).filter fun i => p ∈ F n i).card : ℝ) ≤ B) →
      letI := M.finiteIndex
      letI : Fintype M.verticalIndices := Fintype.ofFinite _
      (∑ n ∈ I, ∫⁻ ξ, f n ξ) ≤ ENNReal.ofReal (C*(P+1)*R^M.homogeneousDimension*B) := by
  obtain ⟨C,hC,h⟩ := M.exceptionPacking hA
  refine ⟨C,hC,?_⟩
  intro m R P hR hP g T I hn hmass S origin F f U hf hc hu hd B hB ho
  obtain ⟨W,hW,hcover⟩ := h m hR hP g T I hmass
  exact M.shiftedListBounds I S origin F f hf W
    (fun n hi i hS => hcover n (hn n hi) (U n i) (hc n hi i hS) (hu n hi i hS)
      (F n i) (hd n hi i hS)) hB ho hW

end GradedModel
end NilpotentActions
end
