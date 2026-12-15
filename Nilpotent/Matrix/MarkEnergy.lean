module

public import Nilpotent.Matrix.HorizontalCovariance

/-!
# Mark energy
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- State n follows the first n updates. Each positive local charge adds
one mark, independently of its size. -/
def markCount (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if b j = 0 then 0 else 1

@[simp] theorem markCount_zero (b : ℕ → ℕ) : markCount b 0 = 0 := by simp [markCount]

theorem markCount_succ (b : ℕ → ℕ) (n : ℕ) :
    markCount b (n+1) = markCount b n + if b n = 0 then 0 else 1 := sum_range_succ _ _

theorem markCount_mono (b : ℕ → ℕ) : Monotone (markCount b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [markCount_succ]
  omega

theorem markCount_le (b : ℕ → ℕ) (n : ℕ) : markCount b n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [markCount_succ]; split <;> omega

theorem markCount_congr {b b' : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, b j = b' j) :
    markCount b n = markCount b' n :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

theorem markTime_exists (K : ℕ) (b : ℕ → ℕ) (m : ℕ) :
    ∃ n : ℕ, m ≤ markCount b n ∨ K+1 < n := ⟨K+2,Or.inr (Nat.lt_succ_self _)⟩

/-- The state of the m-th mark. The value K+2 denotes an unreached mark. -/
def markTime (K : ℕ) (b : ℕ → ℕ) (m : ℕ) : ℕ := Nat.find (markTime_exists K b m)

theorem markTime_le_iff {K m n : ℕ} (b : ℕ → ℕ) (hn : n ≤ K+1) :
    markTime K b m ≤ n ↔ m ≤ markCount b n := by
  constructor
  · intro h
    have he : m ≤ markCount b (markTime K b m) ∨ K+1 < markTime K b m :=
      Nat.find_spec (markTime_exists K b m)
    exact (he.resolve_right (not_lt.mpr (h.trans hn))).trans (markCount_mono b h)
  · exact fun h => Nat.find_min' (markTime_exists K b m) (Or.inl h)

@[simp] theorem markTime_zero (K : ℕ) (b : ℕ → ℕ) : markTime K b 0 = 0 :=
  Nat.eq_zero_of_le_zero ((markTime_le_iff b (Nat.zero_le _)).mpr (Nat.zero_le _))

theorem markTime_unreached {K m : ℕ} {b : ℕ → ℕ} (h : markCount b (K+1) < m) :
    markTime K b m = K+2 := by
  have hu : markTime K b m ≤ K+2 := Nat.find_min' (markTime_exists K b m) (Or.inr (by omega))
  have hl : ¬markTime K b m ≤ K+1 := fun he => (not_le.mpr h) ((markTime_le_iff b le_rfl).mp he)
  omega

theorem markTime_mono (K : ℕ) (b : ℕ → ℕ) : Monotone (markTime K b) := by
  intro p m hpm
  by_cases h : markTime K b m ≤ K+1
  · rw [markTime_le_iff b h]
    exact hpm.trans ((markTime_le_iff b h).mp le_rfl)
  have hu : markTime K b p ≤ K+2 := Nat.find_min' (markTime_exists K b p) (Or.inr (by omega))
  omega

theorem markTime_succ_iff {K k m : ℕ} (b : ℕ → ℕ) (hk : k ≤ K) :
    markTime K b m = k+1 ↔ markCount b k < m ∧ m ≤ markCount b (k+1) := by
  rw [← not_le,← markTime_le_iff b (Nat.le_succ_of_le hk),
    ← markTime_le_iff b (Nat.succ_le_succ hk)]
  omega

theorem markTime_count {K m : ℕ} {b : ℕ → ℕ} (hm : m ≤ markCount b (K+1)) :
    markCount b (markTime K b m) = m := by
  have h := (markTime_le_iff b (K := K) le_rfl).mpr hm
  cases he : markTime K b m with
  | zero =>
    have hz := (markTime_le_iff b (Nat.zero_le _)).mp he.le
    rw [markCount_zero] at hz ⊢
    omega
  | succ k =>
    obtain ⟨h₁,h₂⟩ := (markTime_succ_iff b (show k ≤ K by omega)).mp he
    rw [markCount_succ] at h₂ ⊢
    by_cases hz : b k = 0
    · rw [ite_eq_left hz] at h₂ ⊢
      omega
    · rw [ite_eq_right hz] at h₂ ⊢
      omega

theorem markTime_congr {K n m : ℕ} {b b' : ℕ → ℕ} (hn : n ≤ K+1)
    (h : ∀ j < n, b j = b' j) (hm : m ≤ markCount b n) :
    markTime K b m = markTime K b' m := by
  have ha := (markTime_le_iff b hn).mpr hm
  have hb := (markTime_le_iff b' hn).mpr (hm.trans_eq (markCount_congr h))
  apply le_antisymm
  · rw [markTime_le_iff b (hb.trans hn),markCount_congr (b' := b') (fun j hj => h j (hj.trans_le hb))]
    exact (markTime_le_iff b' (hb.trans hn)).mp le_rfl
  · rw [markTime_le_iff b' (ha.trans hn),← markCount_congr (b := b) (fun j hj => h j (hj.trans_le ha))]
    exact (markTime_le_iff b (ha.trans hn)).mp le_rfl

theorem markTime_state {E : Type*} {K n : ℕ} (b : ℕ → ℕ) (f : ℕ → E)
    (hf : ∀ k ≤ K, b k = 0 → f (k+1) = f k) (hn : n ≤ K+1) :
    f (markTime K b (markCount b n)) = f n := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases h : b k = 0
    · rw [markCount_succ,ite_eq_left h,add_zero,ih (by omega),hf _ (by omega) h]
    · have he : markTime K b (markCount b (k+1)) = k+1 := by
        refine (markTime_succ_iff b (by omega : k ≤ K)).mpr ⟨?_,le_rfl⟩
        rw [markCount_succ,ite_eq_right h]
        omega
      rw [he]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- A block (p,m] is represented by the indices p,…,m−1 of the differences
from count j to j+1. -/
def countBlock (B : ℕ × ℕ) := Ico B.1 B.2

def completedChange {E : Type*} [AddCommGroup E] (K : ℕ) (b : ℕ → ℕ)
    (f : ℕ → E) (B : ℕ × ℕ) :=
  if B.1 < B.2 ∧ B.2 ≤ markCount b (K+1) then
    f (markTime K b B.2) - f (markTime K b B.1) else 0

theorem completedChange_partition {E : Type*} [AddCommGroup E] {K n : ℕ} (b : ℕ → ℕ)
    (f : ℕ → E) (hf₀ : f 0 = 0) (hf : ∀ k ≤ K, b k = 0 → f (k+1) = f k)
    (hn : n ≤ K+1) (S : Finset (ℕ × ℕ))
    (hd : (S : Set (ℕ × ℕ)).PairwiseDisjoint countBlock)
    (hu : S.biUnion countBlock = range (markCount b n)) :
    (∑ B ∈ S, completedChange K b f B) = f n := by
  let g := fun m => f (markTime K b m)
  have he (B : ℕ × ℕ) (hB : B ∈ S) :
      completedChange K b f B = ∑ m ∈ countBlock B, (g (m+1) - g m) := by
    by_cases h : B.1 < B.2
    · have hm : B.2-1 ∈ S.biUnion countBlock :=
        mem_biUnion.mpr ⟨B,hB,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      rw [hu,mem_range] at hm
      have h' : B.2 ≤ markCount b (K+1) := le_trans (by omega) (markCount_mono b hn)
      rw [completedChange,ite_eq_left ⟨h,h'⟩,countBlock,sum_Ico_eq_sub _ h.le,
        sum_range_sub,sum_range_sub,sub_sub_sub_cancel_right]
    · rw [completedChange,ite_eq_right (fun hh => h hh.1),countBlock,Ico_eq_empty_of_le (not_lt.mp h),
        sum_empty]
  rw [sum_congr rfl he,← sum_biUnion hd,hu,sum_range_sub]
  unfold g
  rw [markTime_zero,hf₀,sub_zero,markTime_state b f hf hn]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}
    (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)

def markProfile (x : M.MatrixEntry) (k : ℕ) :=
  M.bandCharge ℓ A k (M.markAddress ℓ K k x)

def markInterval (R : ℝ) (B : ℕ × ℕ) (x : M.MatrixEntry) :=
  completedChange K (M.markProfile ℓ A x) (fun n => M.covarianceField hL K A.data R n x) B

theorem markProfile_ancestor {k : ℕ} {x y : M.MatrixEntry}
    (he : M.markAddress ℓ K k x = M.markAddress ℓ K k y) :
    ∀ j < k+1, M.markProfile ℓ A x j = M.markProfile ℓ A y j := by
  intro j hj
  rw [markProfile,markProfile,M.markAddress_ancestor (Nat.le_of_lt_succ hj) he]

theorem markInterval_off (R : ℝ) (B : ℕ × ℕ) {x : M.MatrixEntry}
    (hx : x ∉ M.activePoints .P hL K (M.matrixBox N) (K+1)) :
    M.markInterval ℓ A R B x = 0 := by
  have hz {n : ℕ} (hn : n ≤ K+1) : M.covarianceField hL K A.data R n x = 0 :=
    M.covarianceField_off A.run R (fun he =>
      hx (M.activePoints_mono .P hL K (M.matrixBox N) hn he))
  rw [markInterval,completedChange]
  split
  next h =>
    rw [hz ((markTime_le_iff _ le_rfl).mpr h.2),
      hz ((markTime_le_iff _ le_rfl).mpr (h.1.le.trans h.2)),sub_self]
  next => rfl

theorem markInterval_finite (R : ℝ) (B : ℕ × ℕ) :
    (Function.support (M.markInterval ℓ A R B)).Finite := by
  refine (M.activePoints .P hL K (M.matrixBox N) (K+1)).finite_toSet.subset ?_
  intro x hx
  by_contra hn
  exact hx (M.markInterval_off ℓ A R B hn)

/-- Each block field is independent of the state at which it is
tested. A partition of the completed prefix recovers the covariance. -/
theorem markIntervalField (R : ℝ) (x : M.MatrixEntry) {n : ℕ} (hn : n ≤ K+1)
    (S : Finset (ℕ × ℕ)) (hd : (S : Set (ℕ × ℕ)).PairwiseDisjoint countBlock)
    (hu : S.biUnion countBlock = range (markCount (M.markProfile ℓ A x) n)) :
    (∑ B ∈ S, M.markInterval ℓ A R B x) = M.covarianceField hL K A.data R n x := by
  refine completedChange_partition (M.markProfile ℓ A x)
    (fun j => M.covarianceField hL K A.data R j x) ?_ ?_ hn S hd hu
  · have hz : M.listAtU hL K A.data 0 x.2 x.1 = 0 := by
      rw [listAtU,A.run.initial]
      rfl
    ext i j
    simp [covarianceField,hz,clipCoeff,rowCovariance_apply]
  · intro k hk hz
    rw [covarianceField,covarianceField,M.bandCharge_unmarked ℓ A hk hz]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Module Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Replacing the initial projected mass by the terminal one costs the
absolute variation of the full squared norms. -/
theorem terminalProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (R : Submodule ℂ E) (x y : E) (h : x-y ∈ R) :
    ‖x-y‖^2 ≤ 4*‖R.starProjection x‖^2 + 2*|‖x‖^2-‖y‖^2| := by
  have he : Rᗮ.starProjection x = Rᗮ.starProjection y := by
    rw [← sub_eq_zero,← map_sub,Submodule.starProjection_orthogonal',
      sub_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr h,sub_self]
  have hd : x-y = R.starProjection x - R.starProjection y := by
    rw [← map_sub,Submodule.starProjection_eq_self_iff.mpr h]
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (R.starProjection x) (R.starProjection y)) 2
  rw [hd,R.norm_sq_eq_add_norm_sq_starProjection x,R.norm_sq_eq_add_norm_sq_starProjection y,
    he,add_sub_add_right_eq_sub]
  refine ht.trans ?_
  nlinarith [sq_nonneg (‖R.starProjection x‖-‖R.starProjection y‖),
    neg_le_abs (‖R.starProjection x‖^2-‖R.starProjection y‖^2)]

set_option maxHeartbeats 500000 in
theorem projectedAdjointMass {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X J ℂ)
    (R : Submodule ℂ (EuclideanSpace ℂ J)) :
    (∑ x, ‖R.starProjection (rowStar (A x))‖^2) ≤ finrank ℂ R * tileCountingNorm A^2 := by
  have h := projectedMass_le R A.toEuclideanLin.toContinuousLinearMap.adjoint
  rw [columnMass_basis (EuclideanSpace.basisFun X ℂ),ContinuousLinearMap.adjoint.norm_map,
    ← LinearMap.adjoint_toContinuousLinearMap,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h
  have he (x : X) :
      Aᴴ.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single x 1) = rowStar (A x) :=
    rowStar_single A x
  simp only [ContinuousLinearMap.comp_apply,EuclideanSpace.basisFun_apply,he] at h
  exact h

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K : ℕ} {hL : 2 ≤ L} {W : Finset M.MatrixEntry} {D : ℕ → M.FactorData J}
    {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ}

theorem terminalProjection_tile (h : M.FactorRun .P hL K W height P σ D) (hσ : 0 ≤ σ)
    {k : ℕ} (hk : k ≤ K) (i : M.ProductTileIndex) (R : Submodule ℂ (EuclideanSpace ℂ J)) :
    let Q := M.productTile .P (scale L K k) i
    (∑ p ∈ Q, ‖R.starProjection (rowStar (M.listAtU hL K D (k+1) p.2 p.1))‖^2) ≤
      (Q.card:ℝ)*(126*σ)*finrank ℂ R := by
  intro Q
  let s := scale L K k
  let X := M.productTileRows .P s i
  let U := M.tileListU .P L K k i (D (k+1))
  let Z := tileInterval s i.col
  let f := fun p : M.MatrixEntry => ‖R.starProjection (rowStar (M.listAtU hL K D (k+1) p.2 p.1))‖^2
  have he : (∑ p ∈ Q, f p) = (Z.card:ℝ) * ∑ x : X, ‖R.starProjection (rowStar (U x))‖^2 := by
    rw [show Q = X ×ˢ Z from rfl,sum_product,Finset.univ_eq_attach,Finset.mul_sum]
    rw [← sum_attach X]
    refine sum_congr rfl fun x _ => ?_
    have hh (z) (hz : z ∈ Z) : f (x.val,z) = ‖R.starProjection (rowStar (U x))‖^2 := by
      have hx : M.levelAddress .P hL K k (x.val,z) = i :=
        (M.mem_productTile_iff_address .P (truncationScale_pos hL K k) i _ _).mp
          (mem_product.mpr ⟨x.property,hz⟩)
      simp only [f,listAtU,Nat.add_sub_cancel,hx]
      rfl
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  have hu : tileCountingNorm U^2 ≤ (s:ℝ)^M.rowDimension*(126*σ) :=
    (M.run_countingNorm .P hL K W D h hσ (Nat.succ_le_succ hk) i).1
  change (∑ p ∈ Q, f p) ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((projectedAdjointMass U R).trans
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))) (Nat.cast_nonneg _)).trans_eq ?_
  rw [show Q = X ×ˢ Z from rfl,card_product,Nat.cast_mul,show X.card = s^M.rowDimension from
    M.productTileRows_card .P s i,Nat.cast_pow]
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem terminalCell_cover :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ (hL : 2 ≤ L) (K k : ℕ) (c : M.Point ℤ),
      ((M.meetingTiles .P (truncationScale_pos hL K k) (M.markCell ℓ K k c)).card:ℝ) ≤ C := by
  obtain ⟨A,hA,hdiam⟩ := M.realIncidenceCell_diameter
  refine ⟨_,M.windowPackingConstant_nonneg M.productTileDiameter_nonneg hA,?_⟩
  intro ℓ L hbase hL K k c
  have hmem (x) (hx : x ∈ M.markCell ℓ K k c) :
      M.matrixPoint .P x ∈ M.realIncidenceCell (markDepth ℓ K k) c :=
    (M.latticeReal_mem_realIncidenceCell _ _ _).mpr
      ((M.digitAddress_eq_iff _ _ _).mp ((M.mem_markCell _ _ _ _ _).mp hx))
  obtain ⟨x,hx⟩ : (M.markCell ℓ K k c).Nonempty := by
    rw [← card_pos,M.markCell_card hbase]
    exact pow_pos (truncationScale_pos hL K k) _
  refine M.meetingTiles_card .P _ hA (M.matrixPoint .P x) _ ?_
  intro y hy
  have h := hdiam _ _ _ _ (hmem y hy) (hmem x hx)
  rw [← markDepth_scale hbase,Nat.cast_pow,Nat.cast_ofNat]
  exact h

def projectedRowCost {J : Type*} [Fintype J]
    (R : Submodule ℂ (EuclideanSpace ℂ J)) (v : J → ℂ) :=
  ‖R.starProjection (rowStar v)‖^2

theorem terminalProjection_rows {J : Type*} [Fintype J]
    (R : Submodule ℂ (EuclideanSpace ℂ J)) (u v : J → ℂ) (h : rowStar u - rowStar v ∈ R) :
    coeffEnergy (u-v) ≤ 4*projectedRowCost R u + 2*|coeffEnergy u-coeffEnergy v| := by
  have ht := terminalProjection_le R _ _ h
  rw [← rowStar_sub,rowStar_sq,rowStar_sq,rowStar_sq] at ht
  exact ht

set_option maxHeartbeats 800000 in
theorem terminalProjection_cell :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 ≤ σ →
      ∀ k ≤ K, ∀ (c : M.Point ℤ) (R : Submodule ℂ (EuclideanSpace ℂ
        (M.FactorSlot .P hL K (M.matrixBox N)))),
      (∑ p ∈ M.markCell ℓ K k c,
        projectedRowCost R (M.listAtU hL K A.data (k+1) p.2 p.1)) ≤
          C*(M.markCell ℓ K k c).card*σ*finrank ℂ R := by
  obtain ⟨C,hC,hcover⟩ := M.terminalCell_cover
  refine ⟨C*126,by positivity,?_⟩
  intro ℓ L hbase hL K N F σ A hσ k hk c R
  let W := M.markCell ℓ K k c
  let hs := truncationScale_pos hL K k
  let Q := M.productTile .P (scale L K k)
  let T := M.meetingTiles .P hs W
  let f := fun p : M.MatrixEntry =>
    projectedRowCost R (M.listAtU hL K A.data (k+1) p.2 p.1)
  have hsub : W ⊆ T.biUnion Q := by
    intro p hp
    obtain ⟨i,hi,_⟩ := M.productTile_partition .P hs p.1 p.2
    exact mem_biUnion.mpr ⟨i,(M.mem_meetingTiles .P hs W i).mpr ⟨p,hp,hi⟩,hi⟩
  have hd : (T : Set M.ProductTileIndex).PairwiseDisjoint Q :=
    fun _ _ _ _ hij => M.productTile_disjoint .P hs hij
  have hq (i : M.ProductTileIndex) : (Q i).card = W.card := by
    rw [show W = M.markCell ℓ K k c from rfl,M.markCell_card hbase]
    exact M.productTile_card .P _ _
  refine (sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_biUnion hd]
  calc
    _ ≤ ∑ i ∈ T, ((Q i).card:ℝ)*(126*σ)*finrank ℂ R :=
      sum_le_sum fun i _ => M.terminalProjection_tile A.run hσ hk i R
    _ = (T.card:ℝ) * ((W.card:ℝ)*(126*σ)*finrank ℂ R) := by
      simp only [hq,sum_const,nsmul_eq_mul]
    _ ≤ C * ((W.card:ℝ)*(126*σ)*finrank ℂ R) :=
      mul_le_mul_of_nonneg_right (hcover hbase hL K k c) (by positivity)
    _ = _ := by change _ = C*126*W.card*σ*finrank ℂ R; ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

theorem sum_change_Ico {E : Type*} [AddCommGroup E] (u : ℕ → E) {t n : ℕ} (ht : t ≤ n) :
    (∑ i ∈ Ico t n, (u (i+1) - u i)) = u n - u t := by
  rw [sum_Ico_eq_sub _ ht,sum_range_sub,sum_range_sub,sub_sub_sub_cancel_right]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {ℓ L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

def bandRow (A : M.BandFactorization .P hL K N F σ) (n : ℕ) (p : M.MatrixEntry) :=
  M.listAtU hL K A.data n p.2 p.1

/-- All rows on a terminal cell use a common span between two states.
Its dimension is bounded by the charges of the intervening ancestors. -/
theorem markSpan_interval (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    {t k : ℕ} (hk : k ≤ K) (ht : t ≤ k+1) (x : M.MatrixEntry) :
    ∃ R : Submodule ℂ (EuclideanSpace ℂ (M.FactorSlot .P hL K (M.matrixBox N))),
      ∀ y ∈ M.markCell ℓ K k (M.markAddress ℓ K k x),
        rowStar (M.bandRow A (k+1) y) - rowStar (M.bandRow A t y) ∈ R ∧
        (finrank ℂ R:ℝ) ≤ 3 * ∑ i ∈ Ico t (k+1), (M.markProfile ℓ A y i:ℝ) := by
  let S := fun i => M.markSpan ℓ hL K (M.matrixBox N) A.data i (M.markAddress ℓ K i x)
  let T := Ico t (k+1)
  refine ⟨T.sup S,?_⟩
  intro y hy
  have he := (M.mem_markCell _ _ _ _ _).mp hy
  have he' (i : ℕ) (hi : i ∈ T) : M.markAddress ℓ K i y = M.markAddress ℓ K i x :=
    M.markAddress_ancestor (Nat.le_of_lt_succ (mem_Ico.mp hi).2) he
  constructor
  · rw [← sum_change_Ico (fun n => rowStar (M.bandRow A n y)) ht]
    refine Submodule.sum_mem _ fun i hi => ?_
    exact (Finset.le_sup (f := S) hi) (M.markSpan_mem ℓ hL K _ A.data A.run
      ((M.mem_markCell _ _ _ _ _).mpr (he' i hi)))
  · have hr : finrank ℂ (T.sup S : Submodule ℂ _) ≤ 3 * ∑ i ∈ T, M.markProfile ℓ A y i := by
      rw [Finset.mul_sum]
      refine (spanSum_rank T S).trans (sum_le_sum fun i hi => ?_)
      rw [markProfile,he' i hi]
      exact M.markSpan_rank ℓ hL K _ A.data A.run
        ((Nat.le_of_lt_succ (mem_Ico.mp hi).2).trans hk) _
    exact_mod_cast hr

set_option maxHeartbeats 800000 in
/-- The terminal projection alone suffices. The estimate holds
for every earlier state t, in particular the state of any preceding mark. -/
theorem terminalCellCost :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 ≤ σ →
      ∀ {k t : ℕ}, k ≤ K → t ≤ k+1 → ∀ (c : M.Point ℤ),
        (∑ y ∈ M.markCell ℓ K k c, coeffEnergy (M.bandRow A (k+1) y - M.bandRow A t y)) ≤
          ∑ y ∈ M.markCell ℓ K k c,
            (C*σ*(∑ i ∈ Ico t (k+1), (M.markProfile ℓ A y i:ℝ)) +
              2*|coeffEnergy (M.bandRow A (k+1) y) - coeffEnergy (M.bandRow A t y)|) := by
  obtain ⟨C,hC,hproj⟩ := M.terminalProjection_cell
  refine ⟨12*C,by positivity,?_⟩
  intro ℓ L hbase hL K N F σ A hσ k t hk ht c
  let W := M.markCell ℓ K k c
  obtain ⟨x,hx⟩ : W.Nonempty := by
    rw [← card_pos,show W = M.markCell ℓ K k c from rfl,M.markCell_card hbase]
    exact pow_pos (truncationScale_pos hL K k) _
  obtain ⟨R,hR⟩ := M.markSpan_interval ℓ A hk ht x
  rw [(M.mem_markCell _ _ _ _ _).mp hx] at hR
  let f := fun y => projectedRowCost R (M.bandRow A (k+1) y)
  let g := fun y => |coeffEnergy (M.bandRow A (k+1) y) - coeffEnergy (M.bandRow A t y)|
  have hb : (∑ y ∈ W, f y) ≤ C*W.card*σ*finrank ℂ R := hproj hbase A hσ k hk c R
  calc
    _ ≤ ∑ y ∈ W, (4*f y + 2*g y) := by
      refine sum_le_sum fun y hy => ?_
      exact terminalProjection_rows R _ _ (hR y hy).1
    _ ≤ 4*(C*W.card*σ*finrank ℂ R) + 2*∑ y ∈ W, g y := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl
    _ = ∑ y ∈ W, (4*C*σ*finrank ℂ R + 2*g y) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun y hy => add_le_add ?_ le_rfl
      exact (mul_le_mul_of_nonneg_left (hR y hy).2 (by positivity : 0 ≤ 4*C*σ)).trans_eq
        (by ring)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

theorem markProfile_budget :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ)
      (T : Finset M.MatrixEntry), (∑ x ∈ T, ∑ k ∈ range (K+1), (M.markProfile ℓ A x k:ℝ)) ≤
        C*M.bandVolume N/σ^2 := by
  obtain ⟨C,hC,h⟩ := M.markLevelPacking
  refine ⟨C*(5/2),by positivity,?_⟩
  intro ℓ L hbase hL K N F σ A T
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left A.rankBudget hC).trans_eq (by ring))
  rw [sum_comm,totalCharges,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  let a := M.markAddress ℓ K k
  have hmap : ∀ x ∈ T, a x ∈ T.image a := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmap (fun x => (M.markProfile ℓ A x k:ℝ))]
  refine le_trans ?_ (h hbase hL K (M.matrixBox N) _ k (T.image a))
  refine sum_le_sum fun c _ => ?_
  have hsub : T.filter (fun x => a x = c) ⊆ M.markCell ℓ K k c :=
    fun x hx => (M.mem_markCell _ _ _ _ _).mpr (mem_filter.mp hx).2
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans_eq ?_
  have he (x : M.MatrixEntry) (hx : x ∈ M.markCell ℓ K k c) :
      (M.markProfile ℓ A x k:ℝ) = M.bandCharge ℓ A k c := by
    rw [markProfile,(M.mem_markCell _ _ _ _ _).mp hx]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rfl

def markStepCost (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    (C : ℝ) (x : M.MatrixEntry) (k : ℕ) : ℝ :=
  C*σ*M.markProfile ℓ A x k + 2*M.rowVariation .P hL K A.data k x

theorem markStepCost_nonneg (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    {C : ℝ} (hC : 0 ≤ C) (hσ : 0 ≤ σ) (x : M.MatrixEntry) (k : ℕ) :
    0 ≤ M.markStepCost ℓ A C x k := by
  unfold markStepCost rowVariation
  dsimp only
  positivity

theorem markStepCost_budget (L : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ T : Finset M.MatrixEntry,
        (∑ x ∈ T, ∑ k ∈ range (K+1), M.markStepCost ℓ A C x k) ≤ B*M.bandVolume N/σ := by
  obtain ⟨D,hD,h⟩ := M.markProfile_budget
  have hV := M.variationConstant_nonneg L
  refine ⟨C*D+5*M.variationConstant L,by positivity,?_⟩
  intro ℓ hbase hL K N F σ A hσ T
  have hv : (∑ x ∈ T, ∑ k ∈ range (K+1), M.rowVariation .P hL K A.data k x) ≤
      (5/2)*M.variationConstant L*M.bandVolume N/σ := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun k _ => ?_) (M.rowNormVariation .P hL K A hσ)
    have hs : Summable (M.rowVariation .P hL K A.data k) :=
      summable_of_ne_finset_zero (M.rowVariation_off .P hL K _ A.data A.run k)
    exact hs.sum_le_tsum T fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [markStepCost,sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h hbase A T) (mul_nonneg hC hσ.le))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical InnerProductSpace
namespace NilpotentActions

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialCap (r : ℝ) (x : E) := min 1 (r / ‖x‖) • x

private theorem radialCap_le {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖radialCap r x‖ ≤ r := by
  by_cases hx : x = 0
  · simpa [radialCap,hx] using hr
  have ha : 0 ≤ min 1 (r / ‖x‖) := le_min zero_le_one (by positivity)
  rw [radialCap,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp (min_le_right _ _)

private theorem radialCap_variation {r : ℝ} (x y : E) (hy : ‖y‖ ≤ r) :
    ⟪x - radialCap r x,y - radialCap r x⟫_ℝ ≤ 0 := by
  by_cases hx : x = 0
  · simp [radialCap,hx]
  by_cases h : 1 ≤ r / ‖x‖
  · simp [radialCap,min_eq_left h]
  let a := r / ‖x‖
  have ha : a ≤ 1 := le_of_not_ge h
  have he : a * ‖x‖ = r := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
  have hb : ⟪x,y⟫_ℝ ≤ a*(‖x‖*‖x‖) := calc
    _ ≤ ‖x‖*r := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _ = _ := by rw [← mul_assoc,he,mul_comm]
  rw [radialCap,min_eq_right ha,show x-a • x = (1-a) • x by rw [sub_smul,one_smul],
    real_inner_smul_left,inner_sub_right,real_inner_smul_self_right]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hb)

private theorem radialCap_nonexpansive {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    ‖radialCap r x - radialCap r y‖ ≤ ‖x-y‖ := by
  let u := radialCap r x
  let v := radialCap r y
  have hx : ⟪x-u,u-v⟫_ℝ ≥ 0 := by
    have h := radialCap_variation x v (radialCap_le hr y)
    rw [show u-v = -(v-u) by abel,inner_neg_right]
    exact neg_nonneg.mpr h
  have hy : ⟪y-v,u-v⟫_ℝ ≤ 0 := radialCap_variation y u (radialCap_le hr x)
  have he : ‖u-v‖*‖u-v‖ ≤ ‖x-y‖*‖u-v‖ := by
    refine le_trans ?_ (real_inner_le_norm (x-y) (u-v))
    rw [← real_inner_self_eq_norm_mul_norm,inner_sub_left,inner_sub_left]
    rw [inner_sub_left] at hx hy
    linarith
  by_cases h : u = v
  · change ‖u-v‖ ≤ _
    rw [h,sub_self,norm_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr (sub_ne_zero.mpr h))

end Radial

variable {J : Type*} [Fintype J]

theorem clipCoeff_nonexpansive (R : ℝ) (u v : J → ℂ) :
    coeffEnergy (clipCoeff R u - clipCoeff R v) ≤ coeffEnergy (u-v) := by
  let X : (J → ℂ) → EuclideanSpace ℂ J := WithLp.toLp 2
  have hn (w : J → ℂ) : coeffEnergy w = ‖X w‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hc (w : J → ℂ) : X (clipCoeff R w) = radialCap (Real.sqrt R) (X w) := by
    rw [clipCoeff,hn,Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hs (a b : J → ℂ) : X (a-b) = X a-X b := rfl
  rw [hn,hn,hs,hs,hc,hc]
  exact pow_le_pow_left₀ (norm_nonneg _) (radialCap_nonexpansive (Real.sqrt_nonneg _) _ _) _

theorem matrixHSsq_outer (u v : J → ℂ) :
    matrixHSsq (Matrix.vecMulVec (star u) v) = coeffEnergy u * coeffEnergy v := by
  simp only [matrixHSsq,Matrix.vecMulVec_apply,Pi.star_apply,norm_mul,norm_star,mul_pow,
    coeffEnergy,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

theorem covarianceClip_difference {R : ℝ} (hR : 0 ≤ R) (u v : J → ℂ) :
    matrixHSsq (rowCovariance (clipCoeff R u) - rowCovariance (clipCoeff R v)) ≤
      4*R*coeffEnergy (u-v) := by
  let a := clipCoeff R u
  let b := clipCoeff R v
  have he : rowCovariance a - rowCovariance b =
      Matrix.vecMulVec (star (a-b)) a - Matrix.vecMulVec (star b) (b-a) := by
    ext i j
    simp only [Matrix.sub_apply,rowCovariance_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Pi.sub_apply,star_sub]
    ring
  change matrixHSsq (rowCovariance a - rowCovariance b) ≤ _
  rw [he]
  refine (matrixHSsq_sub_le_two _ _).trans ?_
  rw [matrixHSsq_outer,matrixHSsq_outer]
  have hs : coeffEnergy (b-a) = coeffEnergy (a-b) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]
  rw [hs,mul_comm (coeffEnergy b)]
  have hn : 0 ≤ coeffEnergy (a-b) := sum_nonneg fun _ _ => sq_nonneg _
  have ht := add_le_add (mul_le_mul_of_nonneg_left (coeffEnergy_clipCoeff hR u).1 hn)
    (mul_le_mul_of_nonneg_left (coeffEnergy_clipCoeff hR v).1 hn)
  refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (clipCoeff_nonexpansive R u v)
    (by positivity : 0 ≤ 4*R))
  change 2*(coeffEnergy (a-b)*R + coeffEnergy (a-b)*R) ≤ 4*R*coeffEnergy (a-b)
  exact le_of_eq (by ring)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem cellPartition_sum_le {X : Type*} (S : Finset X) (cell : X → Finset X)
    (f g : X → ℝ) (hmem : ∀ x ∈ S, x ∈ cell x)
    (hcell : ∀ x ∈ S, ∀ y ∈ cell x, y ∈ S ∧ cell y = cell x)
    (h : ∀ x ∈ S, (∑ y ∈ cell x, f y) ≤ ∑ y ∈ cell x, g y) :
    (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x := by
  have hmap : ∀ x ∈ S, cell x ∈ S.image cell := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hmap f,← sum_fiberwise_of_maps_to hmap g]
  refine sum_le_sum fun C hC => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
  have he : S.filter (fun y => cell y = cell x) = cell x := by
    ext y
    rw [mem_filter]
    exact ⟨fun hy => hy.2 ▸ hmem y hy.1,hcell x hx y⟩
  rw [he]
  exact h x hx

def markRange (K : ℕ) (b : ℕ → ℕ) (B : ℕ × ℕ) :=
  if B.1 < B.2 ∧ B.2 ≤ markCount b (K+1)
  then Ico (markTime K b B.1) (markTime K b B.2) else ∅

theorem markRange_mem {K i : ℕ} {b : ℕ → ℕ} {B : ℕ × ℕ}
    (hi : i ∈ markRange K b B) : i < K+1 ∧ markCount b i ∈ countBlock B := by
  rw [markRange] at hi
  split at hi
  next h =>
    obtain ⟨hp,hm⟩ := mem_Ico.mp hi
    have hu := hm.trans_le ((markTime_le_iff b le_rfl).mpr h.2)
    exact ⟨hu,mem_Ico.mpr ⟨(markTime_le_iff b hu.le).mp hp,
      lt_of_not_ge fun hle => hm.not_ge ((markTime_le_iff b hu.le).mpr hle)⟩⟩
  next => simp at hi

theorem markRange_sum (K : ℕ) (b : ℕ → ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (S : Finset (ℕ × ℕ)) (hd : (S : Set (ℕ × ℕ)).PairwiseDisjoint countBlock) :
    (∑ B ∈ S, ∑ i ∈ markRange K b B, f i) ≤ ∑ i ∈ range (K+1), f i := by
  have hd' : (S : Set (ℕ × ℕ)).PairwiseDisjoint (markRange K b) := by
    intro B hB D hD hne
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (hd hB hD hne) (markRange_mem hi).2 (markRange_mem hj).2
  rw [← sum_biUnion hd']
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hf i
  intro i hi
  obtain ⟨_,_,he⟩ := mem_biUnion.mp hi
  exact mem_range.mpr (markRange_mem he).1

theorem markTerminal_exists {K : ℕ} {b : ℕ → ℕ} {B : ℕ × ℕ}
    (h : B.1 < B.2 ∧ B.2 ≤ markCount b (K+1)) :
    ∃ k ≤ K, markTime K b B.2 = k+1 ∧ b k ≠ 0 := by
  have hu := (markTime_le_iff b (K := K) le_rfl).mpr h.2
  cases he : markTime K b B.2 with
  | zero =>
    have hm := (markTime_le_iff b (Nat.zero_le _)).mp he.le
    rw [markCount_zero] at hm
    omega
  | succ k =>
    have hk : k ≤ K := by omega
    refine ⟨k,hk,rfl,?_⟩
    obtain ⟨hl,hh⟩ := (markTime_succ_iff b hk).mp he
    intro hz
    rw [markCount_succ,ite_eq_left hz] at hh
    omega

theorem markTerminal_congr {K k : ℕ} {b b' : ℕ → ℕ} {B : ℕ × ℕ}
    (hB : B.1 < B.2) (hk : k ≤ K) (he : markTime K b B.2 = k+1)
    (h : ∀ j < k+1, b j = b' j) :
    B.2 ≤ markCount b' (K+1) ∧ markTime K b' B.2 = k+1 ∧
      markTime K b' B.1 = markTime K b B.1 := by
  have hm := ((markTime_succ_iff b hk).mp he).2
  have ht := Nat.succ_le_succ hk
  exact ⟨(hm.trans_eq (markCount_congr h)).trans (markCount_mono b' ht),
    (markTime_congr ht h hm).symm.trans he,(markTime_congr ht h (hB.le.trans hm)).symm⟩

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

def markDomain (ℓ : ℕ) (hL : 2 ≤ L) (K N : ℕ) :=
  (range (K+1)).biUnion fun k =>
    (M.markCenters ℓ hL K (M.matrixBox N) k).biUnion (M.markCell ℓ K k)

theorem mem_markDomain (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    {B : ℕ × ℕ} {x : M.MatrixEntry}
    (h : B.1 < B.2 ∧ B.2 ≤ markCount (M.markProfile ℓ A x) (K+1)) :
    x ∈ M.markDomain ℓ hL K N := by
  obtain ⟨k,hk,_,hne⟩ := markTerminal_exists h
  refine mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_biUnion.mpr
    ⟨M.markAddress ℓ K k x,?_,(M.mem_markCell _ _ _ _ _).mpr rfl⟩⟩
  exact by_contra fun hc => hne (M.bandCharge_off ℓ A hc)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

theorem bandRow_variation (A : M.BandFactorization .P hL K N F σ)
    (x : M.MatrixEntry) {t n : ℕ} (ht : t ≤ n) :
    |coeffEnergy (M.bandRow A n x) - coeffEnergy (M.bandRow A t x)| ≤
      ∑ i ∈ Ico t n, M.rowVariation .P hL K A.data i x := by
  rw [← sum_change_Ico (fun j => coeffEnergy (M.bandRow A j x)) ht]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem terminalCellStepCost :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 ≤ σ →
      ∀ {k t : ℕ}, k ≤ K → t ≤ k+1 → ∀ (c : M.Point ℤ) {R : ℝ}, 0 ≤ R →
        (∑ y ∈ M.markCell ℓ K k c, matrixHSsq
          (M.covarianceField hL K A.data R (k+1) y - M.covarianceField hL K A.data R t y)) ≤
          ∑ y ∈ M.markCell ℓ K k c,
            (4*R * ∑ i ∈ Ico t (k+1), M.markStepCost ℓ A C y i) := by
  obtain ⟨C,hC,h⟩ := M.terminalCellCost
  refine ⟨C,hC,?_⟩
  intro ℓ L hbase hL K N F σ A hσ k t hk ht c R hR
  have hr : 0 ≤ 4*R := by positivity
  calc
    _ ≤ ∑ y ∈ M.markCell ℓ K k c,
        4*R*coeffEnergy (M.bandRow A (k+1) y - M.bandRow A t y) :=
      sum_le_sum fun y _ => covarianceClip_difference hR _ _
    _ ≤ _ := by
      rw [← mul_sum,← mul_sum]
      refine mul_le_mul_of_nonneg_left ((h hbase A hσ hk ht c).trans ?_) hr
      refine sum_le_sum fun y _ => ?_
      simp only [markStepCost,sum_add_distrib,← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (M.bandRow_variation A y ht) (by norm_num))

/-- The terminal state fixes the entire chain on its cell, including
the earlier endpoint of a completed interval. -/
theorem completedBlockCost :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 ≤ σ →
      ∀ {R : ℝ}, 0 ≤ R → ∀ B : ℕ × ℕ,
        (∑' x, matrixHSsq (M.markInterval ℓ A R B x)) ≤
          ∑ x ∈ M.markDomain ℓ hL K N,
            (4*R * ∑ i ∈ markRange K (M.markProfile ℓ A x) B, M.markStepCost ℓ A C x i) := by
  obtain ⟨C,hC,h⟩ := M.terminalCellStepCost
  refine ⟨C,hC,?_⟩
  intro ℓ L hbase hL K N F σ A hσ R hR B
  let b := M.markProfile ℓ A
  let reached := fun x => B.1 < B.2 ∧ B.2 ≤ markCount (b x) (K+1)
  let S := (M.markDomain ℓ hL K N).filter reached
  let k := fun x => markTime K (b x) B.2 - 1
  let cell := fun x => M.markCell ℓ K (k x) (M.markAddress ℓ K (k x) x)
  let f := fun x => matrixHSsq (M.markInterval ℓ A R B x)
  let g := fun x => 4*R * ∑ i ∈ markRange K (b x) B, M.markStepCost ℓ A C x i
  have hmem (x) : x ∈ S ↔ reached x :=
    ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨M.mem_markDomain ℓ A hx,hx⟩⟩
  have hf (x) (hx : x ∉ S) : f x = 0 := by
    have hne : ¬reached x := mt (hmem x).mpr hx
    unfold f
    rw [markInterval,completedChange,ite_eq_right hne]
    simp [matrixHSsq]
  have hg (x) : 0 ≤ g x := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => M.markStepCost_nonneg ℓ A hC hσ _ _)
  have hk (x) (hx : x ∈ S) : k x ≤ K ∧ markTime K (b x) B.2 = k x + 1 := by
    obtain ⟨j,hj,he,_⟩ := markTerminal_exists ((hmem x).mp hx)
    unfold k
    rw [he,Nat.add_sub_cancel]
    exact ⟨hj,rfl⟩
  have hc (x) (hx : x ∈ S) (y) (hy : y ∈ cell x) :
      reached y ∧ markTime K (b y) B.2 = k x+1 ∧ markTime K (b y) B.1 = markTime K (b x) B.1 := by
    have hl : B.1 < B.2 := ((hmem x).mp hx).1
    have he := (M.mem_markCell _ _ _ _ _).mp hy
    obtain ⟨hm,h₁,h₂⟩ := markTerminal_congr hl (hk x hx).1 (hk x hx).2
      (M.markProfile_ancestor ℓ A he.symm)
    exact ⟨⟨hl,hm⟩,h₁,h₂⟩
  have hp (x) (hx : x ∈ S) (y) (hy : y ∈ cell x) : y ∈ S ∧ cell y = cell x := by
    obtain ⟨hr,he,_⟩ := hc x hx y hy
    have hk' : k y = k x := by change markTime K (b y) B.2 - 1 = _; rw [he,Nat.add_sub_cancel]
    refine ⟨(hmem y).mpr hr,?_⟩
    unfold cell
    rw [hk',(M.mem_markCell _ _ _ _ _).mp hy]
  rw [tsum_eq_sum hf]
  refine le_trans (cellPartition_sum_le S cell f g (fun x _ =>
    (M.mem_markCell _ _ _ _ _).mpr rfl) hp ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun x _ _ => hg x))
  intro x hx
  let t := markTime K (b x) B.1
  have ht : t ≤ k x + 1 :=
    (markTime_mono K (b x) ((hmem x).mp hx).1.le).trans_eq (hk x hx).2
  have he (y) (hy : y ∈ cell x) :
      f y = matrixHSsq (M.covarianceField hL K A.data R (k x+1) y -
        M.covarianceField hL K A.data R t y) ∧
      g y = 4*R * ∑ i ∈ Ico t (k x+1), M.markStepCost ℓ A C y i := by
    obtain ⟨hr,h₁,h₂⟩ := hc x hx y hy
    constructor
    · unfold f
      rw [markInterval,completedChange,ite_eq_left hr,h₁,h₂]
    · unfold g
      rw [markRange,ite_eq_left hr,h₁,h₂]
  rw [sum_congr rfl (fun y hy => (he y hy).1),sum_congr rfl (fun y hy => (he y hy).2)]
  exact h hbase A hσ (hk x hx).1 ht _ hR

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}

theorem markInterval_summable (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)
    (R : ℝ) (B : ℕ × ℕ) : Summable (fun x => matrixHSsq (M.markInterval ℓ A R B x)) := by
  refine summable_of_ne_finset_zero (s := M.activePoints .P hL K (M.matrixBox N) (K+1))
    fun x hx => ?_
  rw [M.markInterval_off ℓ A R B hx]
  simp [matrixHSsq]

theorem markIntervalEnergy_finset (L : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ {R : ℝ}, 0 ≤ R → ∀ S : Finset (ℕ × ℕ), (S : Set (ℕ × ℕ)).PairwiseDisjoint countBlock →
        (∑ B ∈ S, ∑' x, matrixHSsq (M.markInterval ℓ A R B x)) ≤ D*R*M.bandVolume N/σ := by
  obtain ⟨C,hC,h⟩ := M.completedBlockCost
  obtain ⟨D,hD,hbudget⟩ := M.markStepCost_budget L hC
  refine ⟨4*D,by positivity,?_⟩
  intro ℓ hbase hL K N F σ A hσ R hR S hd
  let W := M.markDomain ℓ hL K N
  refine (sum_le_sum fun B _ => h hbase A hσ.le hR B).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ W, 4*R * ∑ i ∈ range (K+1), M.markStepCost ℓ A C x i := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (markRange_sum K (M.markProfile ℓ A x)
        (M.markStepCost ℓ A C x) (M.markStepCost_nonneg ℓ A hC hσ.le x) S hd) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (hbudget hbase A hσ W)
        (by positivity : 0 ≤ 4*R)).trans_eq ?_
      ring

/-- The bound on disjoint count intervals is independent of the
number of updates, the endpoint counts, the clip radius and the band. -/
theorem markIntervalEnergy (L : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ {R : ℝ}, 0 ≤ R → ∀ S : Set (ℕ × ℕ), S.PairwiseDisjoint countBlock →
        let f := fun B : S => ∑' x, matrixHSsq (M.markInterval ℓ A R B.val x)
        Summable f ∧ (∑' B, f B) ≤ D*R*M.bandVolume N/σ := by
  obtain ⟨D,hD,h⟩ := M.markIntervalEnergy_finset L
  refine ⟨D,hD,?_⟩
  intro ℓ hbase hL K N F σ A hσ R hR S hd f
  have hn (B) : 0 ≤ f B := tsum_nonneg fun _ => matrixHSsq_nonneg _
  have hb (T : Finset S) : (∑ B ∈ T, f B) ≤ D*R*M.bandVolume N/σ := by
    have hd' : (↑(T.image Subtype.val) : Set (ℕ × ℕ)).PairwiseDisjoint countBlock := by
      refine hd.subset ?_
      intro B hB
      obtain ⟨u,_,rfl⟩ := mem_image.mp hB
      exact u.property
    have hu := h hbase A hσ hR _ hd'
    rw [sum_image Subtype.val_injective.injOn] at hu
    exact hu
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {a δ : ℝ}

def markedBoundary (ha : 0 < a) (hδ : 0 < δ) (ℓ K k : ℕ) (c : M.Point ℤ) :
    Finset M.MatrixEntry :=
  (M.latticeBoundaryPoints_finite (markDepth ℓ K k)
    (show 0 ≤ 2*a*(δ*(2:ℝ)^markDepth ℓ K k) by positivity) c).toFinset.map
      (M.productTilePoint .P).symm.toEmbedding

theorem markedBoundary_card :
    ∃ ε > (0:ℝ), ∀ {a : ℝ} (ha : 0 < a), ∃ C ≥ (0:ℝ), ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 →
      ∀ (ℓ K k : ℕ) (c : M.Point ℤ), ((M.markedBoundary ha hδ ℓ K k c).card:ℝ) ≤
        C*δ^ε*(M.markCell ℓ K k c).card := by
  obtain ⟨ε,hε,h⟩ := M.incidenceBoundary
  refine ⟨ε,hε,?_⟩
  intro a ha
  obtain ⟨C,hC,hb⟩ := h (2*a) (by positivity)
  refine ⟨C,hC,?_⟩
  intro δ hδ h₁ ℓ K k c
  let n := markDepth ℓ K k
  have ht := hb n (s := δ*(2:ℝ)^n) (by positivity)
    (mul_le_of_le_one_left (by positivity) h₁) c
  rw [mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^n ≠ 0)] at ht
  let F := M.latticeBoundaryPoints_finite n (show 0 ≤ 2*a*(δ*(2:ℝ)^n) by positivity) c
  rw [markedBoundary,card_map,← Set.ncard_eq_toFinset_card _ F,markCell,card_map,
    M.card_latticeCellFinset,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact ht

theorem markedBoundary_hits (ha : 0 < a) (hδ : 0 < δ)
    {ℓ K k : ℕ} {x y : M.MatrixEntry}
    (hd : M.gaugeDist (M.matrixPoint .P y) (M.matrixPoint .P x) ≤
      a*(δ*(2:ℝ)^markDepth ℓ K k))
    (he : M.markAddress ℓ K k x ≠ M.markAddress ℓ K k y) :
    x ∈ M.markedBoundary ha hδ ℓ K k (M.markAddress ℓ K k x) ∧
    x ∈ M.markedBoundary ha hδ ℓ K k (M.markAddress ℓ K k y) := by
  let n := markDepth ℓ K k
  let e := M.productTilePoint .P
  let r := 2*a*(δ*(2:ℝ)^n)
  have hx : M.gaugeDist (M.latticeReal (e x)) (M.latticeReal (e x)) < r := by
    rw [gaugeDist,mul_inv_cancel,(M.gauge_eq_zero_iff 1).mpr rfl]
    unfold r
    positivity
  have hy : M.gaugeDist (M.latticeReal (e y)) (M.latticeReal (e x)) < r := by
    refine hd.trans_lt ?_
    exact mul_lt_mul_of_pos_right (by linarith : a < 2*a) (by positivity)
  have hm (c : M.Point ℤ) (h : e x ∈ M.latticeBoundaryPoints n r c) :
      x ∈ M.markedBoundary ha hδ ℓ K k c := by
    refine mem_map.mpr ⟨e x,?_,e.symm_apply_apply x⟩
    rw [Set.Finite.mem_toFinset]
    exact h
  exact ⟨hm _ ⟨⟨e x,(M.digitAddress_eq_iff _ _ _).mp rfl,hx⟩,
    ⟨e y,fun h => he.symm ((M.digitAddress_eq_iff _ _ _).mpr h),hy⟩⟩,
    hm _ ⟨⟨e y,(M.digitAddress_eq_iff _ _ _).mp rfl,hy⟩,
    ⟨e x,fun h => he ((M.digitAddress_eq_iff _ _ _).mpr h),hx⟩⟩⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem dyadic_mark_limit (l : ℕ) :
    ((2^(4*l) : ℕ) : ℝ)⁻¹ = ((1/2:ℝ)^l)^4 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,one_div,← pow_mul,inv_pow,Nat.mul_comm]

/-- The support constant is absorbed in the constant in the boundary
estimate. A linear lag in the dyadic band index suffices. -/
theorem markLag {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ (l : ℕ) {L : ℕ}, 2 ≤ L → ∃ r : ℕ, 2 ≤ r ∧
      (r:ℝ) ≤ D*((l:ℝ)+1) ∧ (r:ℝ) ≤ D*Real.log (2/((1/2:ℝ)^l)) ∧
      ((1/((L:ℝ)^r))^ε) ≤ ((1/2:ℝ)^l)^4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/ε)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := (n:ℝ)+2
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨max d (d/Real.log 2),hd.trans (le_max_left _ _),?_⟩
  intro l L hL
  let r := n*l+2
  have hr : (r:ℝ) ≤ d*((l:ℝ)+1) := by
    unfold r d
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) l]
  refine ⟨r,by unfold r; omega,
    hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,?_⟩
  · have he : Real.log (2/((1/2:ℝ)^l)) = Real.log 2*((l:ℝ)+1) := by
      rw [Real.log_div (by norm_num) (by positivity),Real.log_pow,one_div,Real.log_inv]
      ring
    rw [he,← mul_assoc]
    exact hr.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hlog).mp (le_max_right _ _)) (by positivity))
  · have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
    have hr' : (l*4:ℕ) ≤ (r:ℝ)*ε := by
      have hu := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hn).le (Nat.cast_nonneg (α := ℝ) l)
      unfold r
      push_cast
      nlinarith
    rw [one_div,Real.inv_rpow (by positivity),one_div,← pow_mul,inv_pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (L:ℝ)),← Real.rpow_natCast (2:ℝ)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr').trans
      (Real.rpow_le_rpow (by norm_num) hl (by positivity))

theorem markScale_separation {L K k i r : ℕ} (hL : 2 ≤ L) (hk : k ≤ K) (hi : i+r ≤ k) :
    (scale L K k:ℝ) ≤ (1/((L:ℝ)^r)) * (scale L K i:ℝ) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),scale,scale,
    Nat.cast_pow,Nat.cast_pow,← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by omega)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a δ : ℝ}
    (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ)

def markOverfull (m : ℕ) :=
  (M.markDomain ℓ hL K N).filter fun x => m < markCount (M.markProfile ℓ A x) (K+1)

theorem markOverfull_mem {m : ℕ} {x : M.MatrixEntry}
    (hx : m < markCount (M.markProfile ℓ A x) (K+1)) : x ∈ M.markOverfull ℓ A m :=
  mem_filter.mpr ⟨M.mem_markDomain ℓ A (B := (m,m+1)) ⟨Nat.lt_succ_self _,hx⟩,hx⟩

theorem markOverfull_card :
    ∃ D ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ)
      (m : ℕ), (m:ℝ)*(M.markOverfull ℓ A m).card ≤ D*M.bandVolume N/σ^2 := by
  obtain ⟨D,hD,h⟩ := M.markProfile_budget
  refine ⟨D,hD,?_⟩
  intro ℓ L hbase hL K N F σ A m
  refine le_trans ?_ (h hbase A (M.markOverfull ℓ A m))
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  have hu : m < markCount (M.markProfile ℓ A x) (K+1) := (mem_filter.mp hx).2
  refine (Nat.cast_le.mpr hu.le).trans ?_
  rw [markCount,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · simp
  next hne => exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr hne)

def markedCenters (k : ℕ) :=
  (M.markCenters ℓ hL K (M.matrixBox N) k).filter (fun c => M.bandCharge ℓ A k c ≠ 0)

def markCrossed (ha : 0 < a) (hδ : 0 < δ) :=
  (range (K+1)).biUnion fun k =>
    (M.markedCenters ℓ A k).biUnion (M.markedBoundary ha hδ ℓ K k)

theorem markCrossed_mem (ha : 0 < a) (hδ : 0 < δ) {k : ℕ} (hk : k ≤ K)
    {c : M.Point ℤ} (hc : M.bandCharge ℓ A k c ≠ 0)
    {x : M.MatrixEntry} (hx : x ∈ M.markedBoundary ha hδ ℓ K k c) :
    x ∈ M.markCrossed ℓ A ha hδ := by
  refine mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),
    mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨?_,hc⟩,hx⟩⟩
  exact by_contra fun hn => hc (M.bandCharge_off ℓ A hn)

theorem markCrossed_card :
    ∃ ε > (0:ℝ), ∀ {a : ℝ} (ha : 0 < a), ∃ B ≥ (0:ℝ),
    ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ} {F : M.EntryKernel}
      {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ 1 →
        ((M.markCrossed ℓ A ha hδ).card:ℝ) ≤ B*δ^ε*M.bandVolume N/σ^2 := by
  obtain ⟨ε,hε,h⟩ := M.markedBoundary_card
  obtain ⟨D,hD,hbudget⟩ := M.markCellSpan
  refine ⟨ε,hε,?_⟩
  intro a ha
  obtain ⟨C,hC,hb⟩ := h ha
  refine ⟨C*D,by positivity,?_⟩
  intro ℓ L hbase hL K N F σ A hσ δ hδ hδ'
  have hq := (hbudget hbase A hσ).1
  have he := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ C*δ^ε)
  refine le_trans ?_ (he.trans_eq (by ring))
  rw [markCrossed]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show M.markedCenters ℓ A k ⊆ M.markCenters ℓ hL K (M.matrixBox N) k from filter_subset _ _)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun c hc => ?_
  have hp : 1 ≤ (M.bandCharge ℓ A k c:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hc).2
  rw [← mul_assoc]
  exact (hb hδ hδ' ℓ K k c).trans (le_mul_of_one_le_right (by positivity) hp)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {ℓ L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a δ : ℝ}

theorem markProfile_nearby (hbase : L = 2^ℓ) (A : M.BandFactorization .P hL K N F σ)
    (ha : 0 < a) (hδ : 0 < δ) {x : M.MatrixEntry} (hx : x ∉ M.markCrossed ℓ A ha hδ)
    {i : ℕ} (hi : i ≤ K) {y : M.MatrixEntry}
    (hd : M.gaugeDist (M.matrixPoint .P y) (M.matrixPoint .P x) ≤ a*(δ*scale L K i)) :
    M.markProfile ℓ A x i = M.markProfile ℓ A y i := by
  unfold markProfile
  by_cases he : M.markAddress ℓ K i x = M.markAddress ℓ K i y
  · rw [he]
  rw [← markDepth_scale hbase,Nat.cast_pow,Nat.cast_ofNat] at hd
  obtain ⟨hx',hy'⟩ := M.markedBoundary_hits ha hδ hd he
  have hzero (c : M.Point ℤ) (hc : x ∈ M.markedBoundary ha hδ ℓ K i c) :
      M.bandCharge ℓ A i c = 0 :=
    by_contra fun hn => hx (M.markCrossed_mem ℓ A ha hδ hi hn hc)
  rw [hzero _ hx',hzero _ hy']

/-- The exceptional set excludes excessive counts and both sides
of every marked boundary. Its complement has constant early mark counts
throughout the closed ball of the testing radius, uniformly in frequency. -/
theorem markBadSet {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {ℓ L : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L}
      {K N l : ℕ} {F : M.EntryKernel}
      (A : M.BandFactorization .P hL K N F ((1/2:ℝ)^l)),
      ∃ r : ℕ, 2 ≤ r ∧ (r:ℝ) ≤ D*((l:ℝ)+1) ∧
        (r:ℝ) ≤ D*Real.log (2/((1/2:ℝ)^l)) ∧
      ∃ T : Finset M.MatrixEntry, (T.card:ℝ) ≤ C*((1/2:ℝ)^l)^2*M.bandVolume N ∧
        ∀ x ∉ T, markCount (M.markProfile ℓ A x) (K+1) ≤ 2^(4*l) ∧
        ∀ k ≤ K, ∀ y, M.gaugeDist (M.matrixPoint .P y) (M.matrixPoint .P x) ≤ a*scale L K k →
          (∀ i, i+r ≤ k → M.markProfile ℓ A x i = M.markProfile ℓ A y i) ∧
          markCount (M.markProfile ℓ A x) (k+1-r) = markCount (M.markProfile ℓ A y) (k+1-r) := by
  obtain ⟨ε,hε,hcross⟩ := M.markCrossed_card
  obtain ⟨C,hC,hb⟩ := hcross ha
  obtain ⟨B,hB,hf⟩ := M.markOverfull_card
  obtain ⟨D,hD,h⟩ := markLag hε
  refine ⟨B+C,add_nonneg hB hC,D,hD,?_⟩
  intro ℓ L hbase hL K N l F A
  obtain ⟨r,hr,hr₁,hr₂,hpow⟩ := h l hL
  let δ := 1/((L:ℝ)^r)
  let σ := (1/2:ℝ)^l
  let m : ℕ := 2^(4*l)
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hδ : 0 < δ := one_div_pos.mpr (zero_lt_one.trans_le (one_le_pow₀ hL'))
  have hδ' : δ ≤ 1 := by
    simpa [δ] using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hL' (n := r))
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  let U := M.markOverfull ℓ A m
  let V := M.markCrossed ℓ A ha hδ
  have hu : (U.card:ℝ) ≤ B*σ^2*M.bandVolume N := by
    have hu' := mul_le_mul_of_nonneg_left (hf hbase A m) (inv_nonneg.mpr hm.le)
    rw [inv_mul_cancel_left₀ hm.ne',show (m:ℝ)⁻¹ = σ^4 from dyadic_mark_limit l] at hu'
    refine hu'.trans_eq ?_
    change σ^4*(B*M.bandVolume N/σ^2) = _
    field_simp
  have hw : (V.card:ℝ) ≤ C*σ^2*M.bandVolume N := by
    refine (hb hbase A hσ hδ hδ').trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hC) hv) (sq_nonneg _)).trans_eq ?_
    change C*σ^4*M.bandVolume N/σ^2 = _
    field_simp
  refine ⟨r,hr,hr₁,hr₂,U ∪ V,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add hu hw).trans_eq (by change _ = (B+C)*σ^2*M.bandVolume N; ring)
  · intro x hx
    rw [mem_union,not_or] at hx
    refine ⟨le_of_not_gt fun he => hx.1 (M.markOverfull_mem ℓ A he),?_⟩
    intro k hk y hd
    have he (i) (hi : i+r ≤ k) : M.markProfile ℓ A x i = M.markProfile ℓ A y i :=
      M.markProfile_nearby hbase A ha hδ hx.2 (by omega)
        (hd.trans (mul_le_mul_of_nonneg_left (markScale_separation hL hk hi) ha.le))
    exact ⟨he,markCount_congr fun i hi => he i (by omega)⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem singleton_mark_partition {E : Type*} [AddCommGroup E] {K n : ℕ} (b : ℕ → ℕ)
    (f : ℕ → E) (hf : ∀ k ≤ K, b k = 0 → f (k+1) = f k)
    (G : E → ℝ) (hG : G 0 = 0) (hn : n ≤ K+1) :
    (∑ i ∈ range n, G (f (i+1)-f i)) =
      ∑ j ∈ range (markCount b n), G (completedChange K b f (j,j+1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih (by omega)]
    by_cases h : b k = 0
    · rw [hf k (by omega) h,sub_self,hG,add_zero,markCount_succ,ite_eq_left h,add_zero]
    · have he : markCount b (k+1) = markCount b k+1 := by
        rw [markCount_succ,ite_eq_right h]
      have hm : markCount b k+1 ≤ markCount b (K+1) := he.ge.trans (markCount_mono b hn)
      rw [he,sum_range_succ,completedChange,ite_eq_left ⟨Nat.lt_succ_self _,hm⟩,
        ← he,markTime_state b f hf hn,markTime_state b f hf (by omega)]

theorem lagWindow_sum {r K : ℕ} (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k ∈ range (K+1), ∑ i ∈ Ico (k+1-r) k, f i) ≤
      r * ∑ i ∈ range (K+1), f i := by
  have he (k) (hk : k ∈ range (K+1)) :
      (∑ i ∈ Ico (k+1-r) k, f i) =
        ∑ i ∈ range (K+1), if i ∈ Ico (k+1-r) k then f i else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    rw [mem_range] at hk
    omega
  rw [sum_congr rfl he,sum_comm,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hf i)
  calc
    _ ≤ (Ico i (i+r)).card := by
      refine card_le_card fun k hk => ?_
      obtain ⟨_,h⟩ := mem_filter.mp hk
      rw [mem_Ico] at h ⊢
      omega
    _ = r := by simp

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ : ℝ}
    (A : M.BandFactorization .P hL K N F σ) (R : ℝ)

def covarianceDelta (k : ℕ) :=
  M.covarianceField hL K A.data R (k+1) - M.covarianceField hL K A.data R k

theorem covarianceField_support {n : ℕ} (hn : n ≤ K+1) {x : M.MatrixEntry}
    (hx : x ∉ M.activePoints .P hL K (M.matrixBox N) (K+1)) :
    M.covarianceField hL K A.data R n x = 0 :=
  M.covarianceField_off A.run R fun h => hx (M.activePoints_mono .P hL K _ hn h)

theorem covarianceDelta_summable {k : ℕ} (hk : k ≤ K) :
    Summable (fun x => matrixHSsq (M.covarianceDelta A R k x)) := by
  refine summable_of_ne_finset_zero (s := M.activePoints .P hL K (M.matrixBox N) (K+1))
    fun x hx => ?_
  rw [covarianceDelta,Pi.sub_apply,M.covarianceField_support A R (n := k+1) (by omega) hx,
    M.covarianceField_support A R (n := k) (by omega) hx,sub_zero]
  simp [matrixHSsq]

theorem covarianceDelta_energy (L : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ {R : ℝ}, 0 ≤ R →
      (∑ k ∈ range (K+1), ∑' x, matrixHSsq (M.covarianceDelta A R k x)) ≤
        D*R*M.bandVolume N/σ := by
  obtain ⟨D,hD,h⟩ := M.markIntervalEnergy_finset L
  refine ⟨D,hD,?_⟩
  intro ℓ hbase hL K N F σ A hσ R hR
  let S := range (K+1)
  let B := fun j : ℕ => (j,j+1)
  have he (x) : (∑ k ∈ S, matrixHSsq (M.covarianceDelta A R k x)) ≤
      ∑ j ∈ S, matrixHSsq (M.markInterval ℓ A R (B j) x) := by
    let b := M.markProfile ℓ A x
    let f := fun n => M.covarianceField hL K A.data R n x
    have hf (k) (hk : k ≤ K) (hz : b k = 0) : f (k+1) = f k := by
      unfold f
      rw [covarianceField,covarianceField,M.bandCharge_unmarked ℓ A hk hz]
    refine (singleton_mark_partition b f hf matrixHSsq (by simp [matrixHSsq]) le_rfl).le.trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (markCount_le b (K+1)))
      (fun _ _ _ => matrixHSsq_nonneg _)
  have hd : (↑(S.image B) : Set (ℕ × ℕ)).PairwiseDisjoint countBlock := by
    intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    refine disjoint_left.mpr fun n hi hj => hne ?_
    have hi' : i ≤ n ∧ n < i+1 := mem_Ico.mp hi
    have hj' : j ≤ n ∧ n < j+1 := mem_Ico.mp hj
    exact congrArg B (by omega)
  have hs (k) (hk : k ∈ S) := M.covarianceDelta_summable A R (Nat.le_of_lt_succ (mem_range.mp hk))
  have ht (j) (_ : j ∈ S) := M.markInterval_summable ℓ A R (B j)
  have hu := h hbase A hσ hR _ hd
  rw [sum_image (show Set.InjOn B S from fun _ _ _ _ he => congrArg Prod.fst he)] at hu
  have hb := (summable_sum hs).tsum_le_tsum he (summable_sum ht)
  rw [Summable.tsum_finsetSum hs,Summable.tsum_finsetSum ht] at hb
  exact hb.trans hu

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions

theorem hsPeak_sq_le {J : Type*} [Fintype J] (S : Finset ℕ) (F : ℕ → Matrix J J ℂ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ∈ S, matrixHSsq (F k) ≤ B) :
    (variationPeak S F)^2 ≤ B := by
  have hp : variationPeak S F ≤ Real.sqrt B := by
    refine variationPeak_le (Real.sqrt_nonneg _) fun k hk => Real.le_sqrt_of_sq_le ?_
    rw [← matrixHSsq_norm_sq]
    exact h k hk
  exact (pow_le_pow_left₀ (variationPeak_nonneg S F) hp 2).trans_eq (Real.sq_sqrt hB)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}
    (A : M.BandFactorization .P hL K N F σ) (R : ℝ)

def recentField (r k : ℕ) :=
  M.covarianceField hL K A.data R k - M.covarianceField hL K A.data R (k+1-r)

theorem recentField_finite {r k : ℕ} (hk : k ≤ K) :
    (Function.support (M.recentField A R r k)).Finite := by
  refine (M.activePoints .P hL K (M.matrixBox N) (K+1)).finite_toSet.subset ?_
  intro x hx
  by_contra hn
  apply hx
  rw [recentField,Pi.sub_apply,M.covarianceField_support A R (n := k) (by omega) hn,
    M.covarianceField_support A R (n := k+1-r) (by omega) hn,sub_zero]

theorem recentField_energy {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ K) :
    (∑' x, matrixHSsq (M.recentField A R r k x)) ≤
      (r:ℝ)*∑ i ∈ Ico (k+1-r) k, ∑' x, matrixHSsq (M.covarianceDelta A R i x) := by
  let S := Ico (k+1-r) k
  have hcard : S.card ≤ r := by unfold S; rw [Nat.card_Ico]; omega
  have he (x) : matrixHSsq (M.recentField A R r k x) ≤
      (r:ℝ) * ∑ i ∈ S, matrixHSsq (M.covarianceDelta A R i x) := by
    have ht : M.recentField A R r k x = ∑ i ∈ S, M.covarianceDelta A R i x :=
      (sum_change_Ico (fun n => M.covarianceField hL K A.data R n x)
        (by omega : k+1-r ≤ k)).symm
    rw [ht]
    have h := matrixHSsq_sum_le S (fun i => M.covarianceDelta A R i x)
      (w := fun _ => 1) (fun _ _ => zero_lt_one)
    simp only [sum_const,nsmul_eq_mul,mul_one,div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (sum_nonneg fun _ _ => matrixHSsq_nonneg _))
  have hs (i) (hi : i ∈ S) := M.covarianceDelta_summable A R
    ((mem_Ico.mp hi).2.le.trans hk)
  have hg := (summable_sum hs).mul_left (r:ℝ)
  have hf := hg.of_nonneg_of_le (fun _ => matrixHSsq_nonneg _) he
  have hu := hf.tsum_le_tsum he hg
  rw [tsum_mul_left,Summable.tsum_finsetSum hs] at hu
  exact hu

set_option maxHeartbeats 850000 in
theorem recentMaxCost (L : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ {R : ℝ}, 0 ≤ R → ∀ {r : ℕ}, 1 ≤ r → ∀ {a H : ℝ}
        (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H),
      let V := fun x => (variationPeak (range (K+1))
        (fun k => T.op k (M.recentField A R r k) x))^2
      Summable V ∧ (∑' x, V x) ≤ D*H^2*(r:ℝ)^2*R*M.bandVolume N/σ := by
  obtain ⟨D,hD,h⟩ := M.covarianceDelta_energy L
  refine ⟨D,hD,?_⟩
  intro ℓ hbase hL K N F σ A hσ R hR r hr a H T V
  let S := range (K+1)
  let f := fun k x => matrixHSsq (T.op k (M.recentField A R r k) x)
  let g := fun i => ∑' x, matrixHSsq (M.covarianceDelta A R i x)
  have htest (k) (hk : k ∈ S) : Summable (f k) ∧
      (∑' x, f k x) ≤ H^2*((r:ℝ)*∑ i ∈ Ico (k+1-r) k, g i) := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    obtain ⟨U,_,hu,hb,he⟩ := T.majorant (M.recentField A R r k) (M.recentField_finite A R hk')
    have hf : Summable (f k) := hu.of_nonneg_of_le (fun _ => matrixHSsq_nonneg _) (he k hk')
    exact ⟨hf,((hf.tsum_le_tsum (he k hk') hu).trans hb).trans
      (mul_le_mul_of_nonneg_left (M.recentField_energy A R hr hk') (sq_nonneg _))⟩
  have hs (k) (hk : k ∈ S) := (htest k hk).1
  have hv (x) : V x ≤ ∑ k ∈ S, f k x := hsPeak_sq_le S
    (fun k => T.op k (M.recentField A R r k) x)
    (sum_nonneg fun _ _ => matrixHSsq_nonneg _) fun _ hk =>
      single_le_sum (f := fun k => f k x) (fun _ _ => matrixHSsq_nonneg _) hk
  have hsum := summable_sum hs
  have hV : Summable V := hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hv
  refine ⟨hV,(hV.tsum_le_tsum hv hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum hs]
  refine (sum_le_sum fun k hk => (htest k hk).2).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hw := lagWindow_sum (K := K) (r := r) g fun _ => tsum_nonneg fun _ => matrixHSsq_nonneg _
  have hb := hw.trans (mul_le_mul_of_nonneg_left (h hbase A hσ hR) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
    (sq_nonneg H)).trans_eq ?_
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- At resolution a the aligned intervals have length 2^a. -/
def alignedCountBlock (a j : ℕ) : ℕ × ℕ := (j*2^a,(j+1)*2^a)

def countResolution (w a : ℕ) :=
  (range (2^w / 2^a)).image (alignedCountBlock a)

/-- The endpoint after the larger binary digits of m have been used. -/
def prefixEnd (m a : ℕ) := m / 2^a * 2^a

def prefixBlock (m a : ℕ) : ℕ × ℕ := (prefixEnd m (a+1),prefixEnd m a)

theorem countResolution_disjoint (w a : ℕ) :
    (↑(countResolution w a) : Set (ℕ × ℕ)).PairwiseDisjoint countBlock := by
  intro B hB D hD hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hB
  obtain ⟨j,_,rfl⟩ := mem_image.mp hD
  refine disjoint_left.mpr fun n hi hj => ?_
  have h₁ : i*2^a ≤ n ∧ n < (i+1)*2^a := mem_Ico.mp hi
  have h₂ : j*2^a ≤ n ∧ n < (j+1)*2^a := mem_Ico.mp hj
  rcases lt_trichotomy i j with hij|hij|hij
  · exact h₁.2.not_ge ((Nat.mul_le_mul_right _ hij).trans h₂.1)
  · exact hne (congrArg _ hij)
  · exact h₂.2.not_ge ((Nat.mul_le_mul_right _ hij).trans h₁.1)

theorem prefixBlock_aligned {m w : ℕ} (hm : m ≤ 2^w) (a : ℕ) :
    (prefixBlock m a).1 = (prefixBlock m a).2 ∨ prefixBlock m a ∈ countResolution w a := by
  let q := m / 2^a
  let j := q/2*2
  have he : prefixEnd m (a+1) = j*2^a := by
    rw [prefixEnd,pow_succ,← Nat.div_div_eq_div_mul]
    change q/2*(2^a*2) = q/2*2*2^a
    rw [Nat.mul_comm (2^a),Nat.mul_assoc]
  have hq : q ≤ 2^w / 2^a := Nat.div_le_div_right hm
  by_cases h : j = q
  · exact Or.inl (he.trans (congrArg (· * 2^a) h))
  · have hj : j+1 = q := by unfold j at *; omega
    refine Or.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),?_⟩)
    rw [alignedCountBlock,prefixBlock,he,hj]
    rfl

theorem prefixBlock_mono (m a : ℕ) : prefixEnd m (a+1) ≤ prefixEnd m a := by
  rw [prefixEnd,prefixEnd,pow_succ,← Nat.div_div_eq_div_mul,
    Nat.mul_comm (2^a) 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ 2)

theorem prefixBlock_empty {E : Type*} [AddCommGroup E] (K : ℕ) (b : ℕ → ℕ)
    (f : ℕ → E) {m a : ℕ} (he : (prefixBlock m a).1 = (prefixBlock m a).2) :
    completedChange K b f (prefixBlock m a) = 0 :=
  ite_eq_right fun h => h.1.ne he

theorem prefixBlock_sum {E : Type*} [AddCommGroup E] {K n w : ℕ} (b : ℕ → ℕ)
    (f : ℕ → E) (hf₀ : f 0 = 0) (hf : ∀ k ≤ K, b k = 0 → f (k+1) = f k)
    (hn : n ≤ K+1) (hm : markCount b n ≤ 2^w) :
    (∑ a ∈ range (w+1), completedChange K b f (prefixBlock (markCount b n) a)) = f n := by
  let m := markCount b n
  let g := fun a => f (markTime K b (prefixEnd m a))
  have he (a : ℕ) (_ : a ∈ range (w+1)) :
      completedChange K b f (prefixBlock m a) = -(g (a+1)-g a) := by
    rw [neg_sub,completedChange]
    rcases (prefixBlock_mono m a).eq_or_lt with h|h
    · unfold g
      rw [h,sub_self]
      exact ite_eq_right fun hh => hh.1.ne h
    · exact ite_eq_left ⟨h,(Nat.div_mul_le_self m _).trans (markCount_mono b hn)⟩
  have htop : prefixEnd m (w+1) = 0 := by
    have ht : m < 2^(w+1) := hm.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
    rw [prefixEnd,Nat.div_eq_of_lt ht,zero_mul]
  have hz : prefixEnd m 0 = m := by simp [prefixEnd]
  change (∑ a ∈ range (w+1), completedChange K b f (prefixBlock m a)) = _
  rw [sum_congr rfl he,sum_neg_distrib,sum_range_sub]
  unfold g
  rw [htop,markTime_zero,hf₀,hz,zero_sub,neg_neg]
  exact markTime_state b f hf hn

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}
    (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ) (R : ℝ)

def earlyCounts (a : ℝ) (r w : ℕ) (E : Finset M.MatrixEntry) : Prop :=
  ∀ x ∉ E, ∀ k ≤ K,
    markCount (M.markProfile ℓ A x) (k+1-r) ≤ 2^w ∧
    ∀ y, M.gaugeDist (M.matrixPoint .P y) (M.matrixPoint .P x) ≤ a*scale L K k →
      markCount (M.markProfile ℓ A x) (k+1-r) = markCount (M.markProfile ℓ A y) (k+1-r)

theorem prefixCovariance {n w : ℕ} (hn : n ≤ K+1) (x : M.MatrixEntry)
    (hm : markCount (M.markProfile ℓ A x) n ≤ 2^w) :
    (∑ j ∈ range (w+1), M.markInterval ℓ A R
      (prefixBlock (markCount (M.markProfile ℓ A x) n) j) x) = M.covarianceField hL K A.data R n x := by
  refine prefixBlock_sum (M.markProfile ℓ A x) (fun i => M.covarianceField hL K A.data R i x)
    ?_ ?_ hn hm
  · have hz : M.listAtU hL K A.data 0 x.2 x.1 = 0 := by
      rw [listAtU,A.run.initial]
      rfl
    ext i j
    simp [covarianceField,hz,clipCoeff,rowCovariance_apply]
  · intro k hk hz
    rw [covarianceField,covarianceField,M.bandCharge_unmarked ℓ A hk hz]

omit [M.AxisLaws] in
theorem prefixEmpty {m j : ℕ} (he : (prefixBlock m j).1 = (prefixBlock m j).2) :
    M.markInterval ℓ A R (prefixBlock m j) = 0 := by
  funext x
  exact prefixBlock_empty K (M.markProfile ℓ A x)
    (fun n => M.covarianceField hL K A.data R n x) he

/-- The same prefix partition works everywhere on the kernel ball.
Each scale contributes one aligned block or the zero field. -/
theorem localPrefix {r w : ℕ} {E : Finset M.MatrixEntry} (he : M.earlyCounts ℓ A a r w E)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H)
    {x : M.MatrixEntry} (hx : x ∉ E) {k : ℕ} (hk : k ≤ K) :
    let m := markCount (M.markProfile ℓ A x) (k+1-r)
    T.op k (M.covarianceField hL K A.data R (k+1-r)) x =
      ∑ j ∈ range (w+1), T.op k (M.markInterval ℓ A R (prefixBlock m j)) x := by
  intro m
  let f := fun j => M.markInterval ℓ A R (prefixBlock m j)
  have hs : T.op k (M.covarianceField hL K A.data R (k+1-r)) x =
      T.op k (∑ j ∈ range (w+1), f j) x := by
    refine T.localize k hk x _ _ fun y hy => ?_
    obtain ⟨hm,hcount⟩ := he x hx k hk
    have ht : m = markCount (M.markProfile ℓ A y) (k+1-r) := hcount y hy
    rw [Finset.sum_apply]
    unfold f
    rw [ht]
    exact (M.prefixCovariance ℓ A R (by omega : k+1-r ≤ K+1) y
      ((hcount y hy).symm.le.trans hm)).symm
  rw [hs,map_sum,Finset.sum_apply]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.Frobenius
namespace NilpotentActions

theorem hsSquare_sum_card {J I : Type*} [Fintype J] (S : Finset I) (F : I → Matrix J J ℂ) :
    matrixHSsq (∑ j ∈ S, F j) ≤ (S.card:ℝ) * ∑ j ∈ S, matrixHSsq (F j) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,div_one] using
    matrixHSsq_sum_le S F (w := fun _ => 1) (fun _ _ => zero_lt_one)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
    {L K N : ℕ} {hL : 2 ≤ L} {F : M.EntryKernel} {σ a H : ℝ}
    {J : Type*} [Fintype J]

def fixedPeakSq (T : M.MovingKernel J L K a H) (f : M.MatrixEntry → Matrix J J ℂ)
    (x : M.MatrixEntry) := (variationPeak (range (K+1)) (fun k => T.op k f x))^2

omit [M.AxisLaws] in
theorem fixedPeakSq_bound (T : M.MovingKernel J L K a H) (f : M.MatrixEntry → Matrix J J ℂ)
    (hf : (Function.support f).Finite) (S : Finset M.MatrixEntry) :
    (∑ x ∈ S, M.fixedPeakSq T f x) ≤ H^2 * ∑' x, matrixHSsq (f x) := by
  obtain ⟨V,hV,hS,h,hb⟩ := T.majorant f hf
  refine (sum_le_sum fun x _ => ?_).trans ((hS.sum_le_tsum S (fun x _ => hV x)).trans h)
  exact hsPeak_sq_le _ _ (hV x) fun k hk => hb k (Nat.le_of_lt_succ (mem_range.mp hk)) x

omit [M.AxisLaws] in
theorem hsSquare_le_fixedPeakSq (T : M.MovingKernel J L K a H)
    (f : M.MatrixEntry → Matrix J J ℂ) {k : ℕ} (hk : k ≤ K) (x : M.MatrixEntry) :
    matrixHSsq (T.op k f x) ≤ M.fixedPeakSq T f x := by
  rw [matrixHSsq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_variationPeak (mem_range.mpr (Nat.lt_succ_of_le hk)) (fun i => T.op i f x)) _

variable (ℓ : ℕ) (A : M.BandFactorization .P hL K N F σ) (R : ℝ)

def earlyPeakSq (r : ℕ) (E : Finset M.MatrixEntry)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H) (x : M.MatrixEntry) :=
  if x ∈ E then 0 else (variationPeak (range (K+1))
    (fun k => T.op k (M.covarianceField hL K A.data R (k+1-r)) x))^2

set_option maxHeartbeats 750000 in
theorem earlyPeakSq_point {r w : ℕ} {E : Finset M.MatrixEntry} (he : M.earlyCounts ℓ A a r w E)
    (T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H)
    (x : M.MatrixEntry) :
    M.earlyPeakSq A R r E T x ≤ ((w:ℝ)+1)*∑ j ∈ range (w+1),
      ∑ B ∈ countResolution w j, M.fixedPeakSq T (M.markInterval ℓ A R B) x := by
  have hn : 0 ≤ ((w:ℝ)+1)*∑ j ∈ range (w+1),
      ∑ B ∈ countResolution w j, M.fixedPeakSq T (M.markInterval ℓ A R B) x :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [earlyPeakSq]
  split
  next => exact hn
  next hx =>
    refine hsPeak_sq_le _ _ hn fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [M.localPrefix ℓ A R he T hx hk']
    let m := markCount (M.markProfile ℓ A x) (k+1-r)
    let f := fun j => T.op k (M.markInterval ℓ A R (prefixBlock m j)) x
    refine (hsSquare_sum_card (range (w+1)) f).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
    rcases prefixBlock_aligned (he x hx k hk').1 j with h|h
    · unfold f
      rw [M.prefixEmpty ℓ A R h,map_zero,Pi.zero_apply]
      have hz : matrixHSsq (0 : Matrix (M.FactorSlot .P hL K (M.matrixBox N))
          (M.FactorSlot .P hL K (M.matrixBox N)) ℂ) = 0 := by simp [matrixHSsq]
      rw [hz]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · refine (M.hsSquare_le_fixedPeakSq T (M.markInterval ℓ A R (prefixBlock m j)) hk' x).trans ?_
      exact single_le_sum (f := fun B => M.fixedPeakSq T (M.markInterval ℓ A R B) x)
        (fun _ _ => sq_nonneg _) h

/-- Each resolution uses the fixed-input bound on every aligned
block, once. The sum of the input energies is uniform in that resolution. -/
theorem earlyMaxCost (L : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ {ℓ : ℕ}, L = 2^ℓ → ∀ {hL : 2 ≤ L} {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (A : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ {R : ℝ}, 0 ≤ R → ∀ {a H : ℝ} {r w : ℕ} {E : Finset M.MatrixEntry},
        M.earlyCounts ℓ A a r w E →
      ∀ T : M.MovingKernel (M.FactorSlot .P hL K (M.matrixBox N)) L K a H,
        Summable (M.earlyPeakSq A R r E T) ∧
        (∑' x, M.earlyPeakSq A R r E T x) ≤ D*H^2*((w:ℝ)+1)^2*R*M.bandVolume N/σ := by
  obtain ⟨D,hD,h⟩ := M.markIntervalEnergy_finset L
  refine ⟨D,hD,?_⟩
  intro ℓ hbase hL K N F σ A hσ R hR a H r w E he T
  let f := M.markInterval ℓ A R
  have hn (x) : 0 ≤ M.earlyPeakSq A R r E T x := by
    rw [earlyPeakSq]
    split <;> positivity
  have hb (S : Finset M.MatrixEntry) :
      (∑ x ∈ S, M.earlyPeakSq A R r E T x) ≤ D*H^2*((w:ℝ)+1)^2*R*M.bandVolume N/σ := by
    refine (sum_le_sum fun x _ => M.earlyPeakSq_point ℓ A R he T x).trans ?_
    rw [← mul_sum,sum_comm]
    have hc (j : ℕ) (_ : j ∈ range (w+1)) :
        (∑ x ∈ S, ∑ B ∈ countResolution w j, M.fixedPeakSq T (f B) x) ≤
          H^2 * (D*R*M.bandVolume N/σ) := by
      rw [sum_comm]
      refine (sum_le_sum fun B _ => M.fixedPeakSq_bound T (f B)
        (M.markInterval_finite ℓ A R B) S).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h hbase A hσ hR _ (countResolution_disjoint w j)) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hc)
      (by positivity : 0 ≤ (w:ℝ)+1)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

end GradedModel
end NilpotentActions
end
