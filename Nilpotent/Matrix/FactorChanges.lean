module

public import Nilpotent.Geometry.PolynomialBoundary
public import Nilpotent.Matrix.Factorization

/-!
# Factor changes
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem matrixSumRank {ι R J : Type*} [Fintype R] [Fintype J] (S : Finset ι)
    (f : ι → Matrix R J ℂ) : (∑ i ∈ S, f i).rank ≤ ∑ i ∈ S, (f i).rank := by
  simpa only [tileLinearRank_eq_rank] using tileLinearRank_sum_le S f

theorem matrixRestrictRank {J : Type*} [Fintype J] (Z : Finset ℤ) (f : ℤ → J → ℂ) :
    (Matrix.of (fun z : Z => f z.val) : Matrix Z J ℂ).rank ≤
      (Matrix.of f : Matrix ℤ J ℂ).rank :=
  (Matrix.of f : Matrix ℤ J ℂ).rank_submatrix_le Subtype.val id

theorem matrixRankNeg {R J : Type*} [Fintype R] [Fintype J] (A : Matrix R J ℂ) :
    (-A).rank = A.rank := by
  simpa only [tileLinearRank_eq_rank] using tileLinearRank_neg A

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable {J : Type*} [Fintype J] (W : Finset M.MatrixEntry)
variable (V : ℕ → M.ProductTileIndex → ℤ → J → ℂ)

/-- The old values read at a fixed row, with columns restricted to Z. -/
def readRightMatrix (n : ℕ) (Z : Finset ℤ) (r : M.IncidenceRow) : Matrix Z J ℂ :=
  Matrix.of fun z => V n (M.levelAddress side hL K (n-1) (r,z.val)) z.val

def changeRightMatrix (L K k : ℕ) (i j : M.ProductTileIndex) (Z : Finset ℤ)
    (r : M.IncidenceRow) : Matrix Z J ℂ :=
  if r ∈ M.changeRows side L K k i j then
    Matrix.of fun z => M.rightChange V L K k i j z.val
  else 0

theorem readRightMatrix_expand (h₀ : ∀ i z, V 0 i z = 0)
    (hV : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0)
    (n : ℕ) (Z : Finset ℤ) (r : M.IncidenceRow) :
    M.readRightMatrix side hL K V n Z r =
      ∑ k ∈ range n, ∑ i ∈ M.activeTiles side hL K W k, ∑ j ∈ M.patchIndices side hL K k i,
        M.changeRightMatrix side V L K k i j Z r := by
  ext z e
  have h := (M.listPatchExpansion side hL K W (E := J → ℂ) (fun _ _ _ => 0) V
    (fun _ _ => rfl) h₀ (fun _ _ _ _ => rfl) hV n (r,z.val)).2
  have he := congrFun h e
  simp only [readRightMatrix,Matrix.of_apply,Matrix.sum_apply]
  simp only [Finset.sum_apply] at he
  refine he.trans ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hr : r ∈ M.changeRows side L K k i j <;> simp [changeRightMatrix,hr]

theorem changeRightMatrix_rank (L K k : ℕ) (i j : M.ProductTileIndex) (Z : Finset ℤ)
    (r r' : M.IncidenceRow) :
    (M.changeRightMatrix side V L K k i j Z r -
      M.changeRightMatrix side V L K k i j Z r').rank ≤
      (Matrix.of (M.rightChange V L K k i j) : Matrix ℤ J ℂ).rank := by
  have h := matrixRestrictRank Z (M.rightChange V L K k i j)
  by_cases hr : r ∈ M.changeRows side L K k i j <;>
    by_cases hr' : r' ∈ M.changeRows side L K k i j <;>
    simp only [changeRightMatrix,hr,hr',ite_true,ite_false,sub_self,sub_zero,zero_sub,
      matrixRankNeg,Matrix.rank_zero,Nat.zero_le,h]

theorem changeRightMatrix_eq_of_disjoint (L K k : ℕ) (i j : M.ProductTileIndex) (Z : Finset ℤ)
    (r : M.IncidenceRow) (hZ : Disjoint Z (tileInterval (scale L K k) i.col)) :
    M.changeRightMatrix side V L K k i j Z r = 0 := by
  by_cases hr : r ∈ M.changeRows side L K k i j
  · ext z e
    have hz := disjoint_left.mp hZ z.property
    simp [changeRightMatrix,hr,rightChange,hz]
  · simp [changeRightMatrix,hr]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable {J : Type*} [Fintype J] (W : Finset M.MatrixEntry)
variable (V : ℕ → M.ProductTileIndex → ℤ → J → ℂ)

/-- Sum only the costs of the preceding patches that can distinguish the
two chosen rows. The condition for a nonzero cost is supplied separately. -/
theorem readRightMatrix_diff (h₀ : ∀ i z, V 0 i z = 0)
    (hV : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0)
    (n : ℕ) (Z : Finset ℤ) (r r' : M.IncidenceRow)
    (cost : ℕ → M.ProductTileIndex → M.ProductTileIndex → ℕ)
    (hc : ∀ k ∈ range n, ∀ i ∈ M.activeTiles side hL K W k, ∀ j ∈ M.patchIndices side hL K k i,
      (M.changeRightMatrix side V L K k i j Z r -
        M.changeRightMatrix side V L K k i j Z r').rank ≤ cost k i j) :
    (M.readRightMatrix side hL K V n Z r - M.readRightMatrix side hL K V n Z r').rank ≤
      ∑ k ∈ range n, ∑ i ∈ M.activeTiles side hL K W k, ∑ j ∈ M.patchIndices side hL K k i,
        cost k i j := by
  rw [M.readRightMatrix_expand side hL K W V h₀ hV,M.readRightMatrix_expand side hL K W V h₀ hV,
    ← sum_sub_distrib]
  refine (matrixSumRank _ _).trans (sum_le_sum fun k hk => ?_)
  rw [← sum_sub_distrib]
  refine (matrixSumRank _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib]
  exact (matrixSumRank _ _).trans (sum_le_sum (hc k hk i hi))

def patchComparison (L K n : ℕ) (b j : M.ProductTileIndex) :
    Matrix (tileInterval (scale L K n) b.col) J ℂ :=
  Matrix.of fun z => V n j z.val

theorem readRightMatrix_on_patch {n : ℕ} {b j : M.ProductTileIndex}
    (hj : j ∈ M.patchIndices side hL K n b) {r : M.IncidenceRow}
    (hr : r ∈ M.changeRows side L K n b j) :
    M.readRightMatrix side hL K V n (tileInterval (scale L K n) b.col) r =
      M.patchComparison V L K n b j := by
  ext z e
  have ha := ((M.patch_membership side hL K hj (r,z.val)).mp ⟨hr,z.property⟩).2
  simp only [readRightMatrix,Matrix.of_apply,ha,patchComparison]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)

/-- The fine tile b contains a point close to the real boundary of patch
(i,j) of the older level k. -/
def chargeHit (L K n k : ℕ) (b i j : M.ProductTileIndex) : Prop :=
  let t := scale L K n
  let s := scale L K k
  let u := scale L K (k-1)
  ∃ p ∈ M.productTile side t b,
    M.nearPatch side s (M.productTileAnchor side s i) ((s:ℝ)/u)
      (M.patchShift side s u i j) (M.productTileDiameter*t) (M.productTilePoint side p)

theorem chargeHit_of_separation {n k : ℕ} {b i j : M.ProductTileIndex}
    (hj : j ∈ M.patchIndices side hL K k i) {r r' : M.IncidenceRow}
    (hr : r ∈ M.productTileRows side (scale L K n) b)
    (hr' : r' ∈ M.productTileRows side (scale L K n) b)
    (hr₁ : r ∈ M.changeRows side L K k i j)
    (hr₂ : r' ∉ M.changeRows side L K k i j)
    {z : ℤ} (hz : z ∈ tileInterval (scale L K n) b.col)
    (hz' : z ∈ tileInterval (scale L K k) i.col) :
    M.chargeHit side L K n k b i j := by
  have hp : (r,z) ∈ M.productTile side (scale L K n) b := mem_product.mpr ⟨hr,hz⟩
  have hq : (r',z) ∈ M.productTile side (scale L K n) b := mem_product.mpr ⟨hr',hz⟩
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  have he := (M.patchColumns side (truncationScale_pos hL K (k-1)) hd i j hj).2.2
  refine ⟨_,hp,M.patchCrossing side (truncationScale_pos hL K k) (truncationScale_pos hL K n)
    (truncationScale_pos hL K (k-1)) i j b hp hq ?_ ?_⟩
  · rw [he]
    exact mem_product.mpr ⟨hr₁,hz'⟩
  · rw [he]
    exact fun h => hr₂ (mem_product.mp h).1

variable {J : Type*} [Fintype J] (V : ℕ → M.ProductTileIndex → ℤ → J → ℂ)

theorem changeRightMatrix_charge {n k : ℕ} {b i j : M.ProductTileIndex}
    (hj : j ∈ M.patchIndices side hL K k i) {r r' : M.IncidenceRow}
    (hr : r ∈ M.productTileRows side (scale L K n) b)
    (hr' : r' ∈ M.productTileRows side (scale L K n) b) {m : ℕ}
    (hV : (Matrix.of (M.rightChange V L K k i j) : Matrix ℤ J ℂ).rank ≤ 3*m) :
    let Z := tileInterval (scale L K n) b.col
    (M.changeRightMatrix side V L K k i j Z r -
      M.changeRightMatrix side V L K k i j Z r').rank ≤
      if M.chargeHit side L K n k b i j then 3*m else 0 := by
  intro Z
  split
  · exact (M.changeRightMatrix_rank side V L K k i j Z r r').trans hV
  next hn =>
    have he : M.changeRightMatrix side V L K k i j Z r =
        M.changeRightMatrix side V L K k i j Z r' := by
      by_cases hd : Disjoint Z (tileInterval (scale L K k) i.col)
      · rw [M.changeRightMatrix_eq_of_disjoint side V L K k i j Z r hd,
          M.changeRightMatrix_eq_of_disjoint side V L K k i j Z r' hd]
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hd
      have ha : r ∈ M.changeRows side L K k i j ↔ r' ∈ M.changeRows side L K k i j :=
        ⟨fun h => by_contra fun h' => hn
          (M.chargeHit_of_separation side hL K hj hr hr' h h' hz hz'),
         fun h => by_contra fun h' => hn
          (M.chargeHit_of_separation side hL K hj hr' hr h h' hz hz')⟩
      simp only [changeRightMatrix,ha]
    rw [he,sub_self,Matrix.rank_zero]

theorem patch_row_exists {n : ℕ} {b j : M.ProductTileIndex}
    (hj : j ∈ M.patchIndices side hL K n b) :
    (M.changeRows side L K n b j).Nonempty :=
  (M.patchColumns side (truncationScale_pos hL K (n-1))
    (pow_dvd_pow L (show K+1-n ≤ K+1-(n-1) by omega)) b j hj).2.1

def patchDisagreement (n : ℕ) (b a : M.ProductTileIndex) : ℕ :=
  ∑ j ∈ M.patchIndices side hL K n b,
    (M.patchComparison V L K n b j - M.patchComparison V L K n b a).rank

theorem patchDisagreement_le (W : Finset M.MatrixEntry) (m : ℕ → M.ProductTileIndex → ℕ)
    (h₀ : ∀ i z, V 0 i z = 0)
    (hV : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0)
    (n : ℕ) (hrank : ∀ k < n, ∀ i ∈ M.activeTiles side hL K W k, ∀ j ∈ M.patchIndices side hL K k i,
      (Matrix.of (M.rightChange V L K k i j) : Matrix ℤ J ℂ).rank ≤ 3*m k i)
    (b a : M.ProductTileIndex) (ha : a ∈ M.patchIndices side hL K n b) :
    M.patchDisagreement side hL K V n b a ≤
      (M.patchIndices side hL K n b).card *
        (∑ k ∈ range n, ∑ i ∈ M.activeTiles side hL K W k, ∑ j ∈ M.patchIndices side hL K k i,
          if M.chargeHit side L K n k b i j then 3*m k i else 0) := by
  obtain ⟨r',hr'⟩ := M.patch_row_exists side hL K ha
  rw [patchDisagreement,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun l hl => ?_
  obtain ⟨r,hr⟩ := M.patch_row_exists side hL K hl
  rw [← M.readRightMatrix_on_patch side hL K V hl hr,← M.readRightMatrix_on_patch side hL K V ha hr']
  exact M.readRightMatrix_diff side hL K W V h₀ hV n _ r r' _
    (fun k hk i hi j hj => M.changeRightMatrix_charge side hL K V hj
      (mem_inter.mp hr).1 (mem_inter.mp hr').1 (hrank k (mem_range.mp hk) i hi j hj))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

/-- Contribution of all coarser scales, before multiplying by the
boundary constant. State zero has an empty sum. -/
def olderCharges (B : ℝ) (D : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range n, (B⁻¹)^(n-k)*D k

theorem olderCharges_step {B : ℝ} (hB : 0 < B) (D : ℕ → ℝ) (n : ℕ) :
    B*olderCharges B D (n+1) = olderCharges B D n + D n := by
  rw [olderCharges,olderCharges,sum_range_succ,mul_add,mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [show n+1-k=n-k+1 by omega,pow_succ',← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ hB.ne',one_mul]
  · rw [show n+1-n=1 by omega,pow_one,← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul]

theorem olderCharges_total {B : ℝ} (hB : 0 < B) (D : ℕ → ℝ) (N : ℕ) :
    (B-1)*(∑ n ∈ range N, olderCharges B D n) + B*olderCharges B D N =
      ∑ n ∈ range N, D n := by
  induction N with
  | zero => simp [olderCharges]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,olderCharges_step hB]
    linarith

theorem olderCharges_budget {B C : ℝ} (hB : 1 < B)
    (hBC : 4*C ≤ B-1) (D E : ℕ → ℝ) (hD : ∀ k, 0 ≤ D k)
    (N : ℕ) (hE : ∀ n < N, E n ≤ C*olderCharges B D n) :
    4*(∑ n ∈ range N, E n) ≤ ∑ n ∈ range N, D n := by
  have hB' : 0 < B := zero_lt_one.trans hB
  have hp (n) : 0 ≤ olderCharges B D n :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (hD k)
  calc
    _ ≤ 4*(∑ n ∈ range N, C*olderCharges B D n) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => hE n (mem_range.mp hn)) (by norm_num)
    _ = 4*C*(∑ n ∈ range N, olderCharges B D n) := by rw [← mul_sum,mul_assoc]
    _ ≤ (B-1)*(∑ n ∈ range N, olderCharges B D n) :=
      mul_le_mul_of_nonneg_right hBC (sum_nonneg fun n _ => hp n)
    _ ≤ _ := (le_add_of_nonneg_right (mul_nonneg hB'.le (hp N))).trans_eq
      (olderCharges_total hB' D N)

theorem chargeScale {L K n k : ℕ} (hL : 2 ≤ L) (hkn : k ≤ n) (hn : n ≤ K) (a : ℝ) :
    ((scale L K n:ℝ) / (scale L K k:ℝ)) ^ a = (((L:ℝ)^a)⁻¹)^(n-k) := by
  have hp : 0 < (L:ℝ) := by positivity
  have he : (scale L K n:ℝ) / (scale L K k:ℝ) = ((L:ℝ)^(n-k))⁻¹ := by
    unfold scale
    push_cast
    rw [show K+1-k = K+1-n+(n-k) by omega,pow_add]
    field_simp
  rw [he,Real.inv_rpow (by positivity),inv_pow,← Real.rpow_natCast_mul hp.le,
    ← Real.rpow_mul_natCast hp.le,mul_comm]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Reorder the finite sum from current tiles b to older patches (i,j).
The number of current comparisons and the number of older patches are
both bounded by P. Each older patch is charged at most T in volume. -/
theorem sumBoundaryHits {ι : Type*} (S U : Finset ι) (J : ι → Finset ι) (m : ι → ℕ)
    (H : ι → ι → ι → Prop) {v P T : ℝ} (hT : 0 ≤ T)
    (hJ : ∀ i ∈ U, ((J i).card:ℝ) ≤ P)
    (hH : ∀ i ∈ U, ∀ j ∈ J i, ((S.filter fun b => H b i j).card:ℝ)*v ≤ T) :
    (∑ b ∈ S, v * ∑ i ∈ U, ∑ j ∈ J i, (if H b i j then 3*(m i:ℝ) else 0)) ≤
      3*P*T*(∑ i ∈ U, (m i:ℝ)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ J i, T * (3*(m i:ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      simp only [mul_ite,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hH i hi j hj) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hJ i hi) (by positivity : 0 ≤ T * (3*(m i:ℝ)))).trans_eq ?_
      ring

theorem sumBoundaryLevels {ι : Type*} (S : Finset ι) (n : ℕ)
    (c ρ : ι → ℕ) (U : ℕ → Finset ι) (J : ℕ → ι → Finset ι)
    (m : ℕ → ι → ℕ) (H : ι → ℕ → ι → ι → Prop) (V : ℕ → ℝ)
    {v P C B : ℝ} (hv : 0 ≤ v) (hV : ∀ k, 0 ≤ V k) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hB : 0 < B)
    (hc : ∀ b ∈ S, (c b:ℝ) ≤ P)
    (hJ : ∀ k ∈ range n, ∀ i ∈ U k, ((J k i).card:ℝ) ≤ P)
    (hH : ∀ k ∈ range n, ∀ i ∈ U k, ∀ j ∈ J k i,
      ((S.filter fun b => H b k i j).card:ℝ)*v ≤ C*(B⁻¹)^(n-k)*V k)
    (hρ : ∀ b ∈ S, ρ b ≤ c b * (∑ k ∈ range n, ∑ i ∈ U k, ∑ j ∈ J k i,
      if H b k i j then 3*m k i else 0)) :
    (∑ b ∈ S, v * (ρ b:ℝ)) ≤ 3*P^2*C*olderCharges B
      (fun k => V k * (∑ i ∈ U k, (m k i:ℝ))) n := by
  let f (b : ι) (k : ℕ) := ∑ i ∈ U k, ∑ j ∈ J k i,
    if H b k i j then 3*(m k i:ℝ) else 0
  have hf (b k) : 0 ≤ f b k :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> positivity
  calc
    _ ≤ ∑ b ∈ S, P*(∑ k ∈ range n, v*f b k) := by
      refine sum_le_sum fun b hb => ?_
      have h := Nat.cast_le (α := ℝ) |>.mpr (hρ b hb)
      push_cast at h
      have hr : (ρ b:ℝ) ≤ (c b:ℝ)*(∑ k ∈ range n, f b k) := h
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right (hc b hb)
        (sum_nonneg fun k _ => hf b k))) hv
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,olderCharges,mul_sum,mul_sum]
      refine sum_le_sum fun k hk => ?_
      have h := sumBoundaryHits S (U k) (J k) (m k) (fun b i j => H b k i j)
        (hT := show 0 ≤ C*(B⁻¹)^(n-k)*V k by have := hV k; positivity) (hJ k hk) (hH k hk)
      refine (mul_le_mul_of_nonneg_left h hP).trans_eq ?_
      ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def patchCountBound := M.windowPackingConstant M.productTileDiameter M.productTileRadius

theorem patchCountBound_nonneg : 0 ≤ M.patchCountBound :=
  M.windowPackingConstant_nonneg M.productTileDiameter_nonneg M.productTileRadius_nonneg

theorem patchCountBound_le (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K k : ℕ)
    (b : M.ProductTileIndex) :
    ((M.patchIndices side hL K k b).card:ℝ) ≤ M.patchCountBound :=
  (M.patchRows_partition side (truncationScale_pos hL K (k-1)) (truncationScale_pos hL K k)
    (pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)) b).1

theorem chargeHit_volume (side : ProductTileSide) :
    ∃ C > (0:ℝ), ∀ {L : ℕ}, 2 ≤ L → ∀ K n, n ≤ K → ∀ k ∈ range n,
      ∀ (i j : M.ProductTileIndex) (S : Finset M.ProductTileIndex),
      ((S.filter fun b => M.chargeHit side L K n k b i j).card:ℝ)*
        (scale L K n:ℝ)^M.homogeneousDimension ≤
      C*(((L:ℝ)^(1/(M.faceDegree side:ℝ)))⁻¹)^(n-k)*
        (scale L K k:ℝ)^M.homogeneousDimension := by
  obtain ⟨C,hC,h⟩ := M.patchBoundary_tiles side
  refine ⟨C,hC,?_⟩
  intro L hL K n hn k hk i j S
  have hkn := (mem_range.mp hk).le
  have hd : scale L K n ∣ scale L K k :=
    pow_dvd_pow L (show K+1-n ≤ K+1-k by omega)
  have hs := truncationScale_pos hL K k
  have hu := truncationScale_pos hL K (k-1)
  rw [← chargeScale hL hkn hn]
  exact h (truncationScale_pos hL K n) (Nat.le_of_dvd hs hd)
    (M.productTileAnchor side (scale L K k) i)
    (r := (scale L K k:ℝ)/scale L K (k-1)) (by positivity)
    (M.patchShift side (scale L K k) (scale L K (k-1)) i j)
    (S.filter fun b => M.chargeHit side L K n k b i j) (fun b hb => (mem_filter.mp hb).2)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Filter
open scoped Classical
namespace NilpotentActions

theorem olderCharges_bound {B C : ℝ} (hB : 1 < B) (hC : 0 ≤ C)
    (D E : ℕ → ℝ) (hD : ∀ k, 0 ≤ D k) (N : ℕ)
    (hE : ∀ n < N, E n ≤ C*olderCharges B D n) :
    (∑ n ∈ range N, E n) ≤ C/(B-1)*(∑ n ∈ range N, D n) := by
  have hb : 0 < B-1 := by linarith
  have hp : 0 ≤ olderCharges B D N :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (hD k)
  refine (sum_le_sum (fun n hn => hE n (mem_range.mp hn))).trans ?_
  rw [← mul_sum,div_mul_eq_mul_div,le_div_iff₀ hb,mul_assoc,mul_comm _ (B-1)]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (mul_nonneg (by linarith : 0 ≤ B) hp)).trans_eq
      (olderCharges_total (by linarith : 0 < B) D N)) hC

theorem charge_threshold {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → C/((L:ℝ)^a-1) ≤ 1/4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4*C+1)))
  refine ⟨max 2 N,le_max_left _ _,fun L hL => ?_⟩
  have h : 4*C+1 ≤ (L:ℝ)^a := hN L ((le_max_right _ _).trans hL)
  rw [div_le_iff₀ (by linarith : 0 < (L:ℝ)^a-1)]
  linarith

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def patchLevelCost (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (m : ℕ → M.ProductTileIndex → ℕ) (n : ℕ) :=
  (scale L K n:ℝ)^M.homogeneousDimension *
    (∑ i ∈ M.activeTiles side hL K W n, (m n i:ℝ))

theorem patchLevelCost_nonneg (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (m : ℕ → M.ProductTileIndex → ℕ) (n : ℕ) :
    0 ≤ M.patchLevelCost side hL K W m n := by
  unfold patchLevelCost
  positivity

set_option maxHeartbeats 800000 in
theorem rightDisagreementSum (side : ProductTileSide) :
    ∃ C > (0:ℝ), ∃ a > (0:ℝ), ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L → C/((L:ℝ)^a-1) ≤ 1/4) ∧
    ∀ {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry) {J : Type*} [Fintype J]
      (V : ℕ → M.ProductTileIndex → ℤ → J → ℂ) (m : ℕ → M.ProductTileIndex → ℕ)
      (b : ℕ → M.ProductTileIndex → M.ProductTileIndex),
      (∀ i z, V 0 i z = 0) →
      (∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0) →
      (∀ k ≤ K, ∀ i ∈ M.activeTiles side hL K W k, b k i ∈ M.patchIndices side hL K k i) →
      (∀ k ≤ K, ∀ i ∈ M.activeTiles side hL K W k, ∀ j ∈ M.patchIndices side hL K k i,
        (Matrix.of (M.rightChange V L K k i j) : Matrix ℤ J ℂ).rank ≤ 3*m k i) →
      let ρ := fun n i => M.patchDisagreement side hL K V n i (b n i)
      (∑ n ∈ range (K+1), M.patchLevelCost side hL K W ρ n) ≤
        C/((L:ℝ)^a-1) * (∑ n ∈ range (K+1), M.patchLevelCost side hL K W m n) := by
  obtain ⟨C,hC,hvol⟩ := M.chargeHit_volume side
  let a := 1/(M.faceDegree side:ℝ)
  have ha : 0 < a := one_div_pos.mpr (Nat.cast_pos.mpr (M.faceDegree_pos side))
  let P := max 1 M.patchCountBound
  have hP : 0 < P := zero_lt_one.trans_le (le_max_left _ _)
  have hC' : 0 < 3*P^2*C := by positivity
  obtain ⟨L₀,h₀,hsmall⟩ := charge_threshold ha hC'
  refine ⟨_,hC',a,ha,L₀,h₀,hsmall,?_⟩
  intro L hL K W J _ V m b hzero hV hb hrank ρ
  have hB : 1 < (L:ℝ)^a :=
    Real.one_lt_rpow (by exact_mod_cast (show 1 < L from hL)) ha
  refine olderCharges_bound hB hC'.le _ _ (M.patchLevelCost_nonneg side hL K W m) _ ?_
  intro n hn
  have hn' : n ≤ K := Nat.le_of_lt_succ hn
  have hJ (k i) : ((M.patchIndices side hL K k i).card:ℝ) ≤ P :=
    (M.patchCountBound_le side hL K k i).trans (le_max_right _ _)
  rw [patchLevelCost,mul_sum]
  refine sumBoundaryLevels (M.activeTiles side hL K W n) n
    (fun i => (M.patchIndices side hL K n i).card) (ρ n) (M.activeTiles side hL K W)
    (M.patchIndices side hL K) m (fun b k i j => M.chargeHit side L K n k b i j)
    (fun k => (scale L K k:ℝ)^M.homogeneousDimension)
    (by positivity) (fun k => by positivity) hP.le hC.le (zero_lt_one.trans hB)
    (fun i _ => hJ n i) (fun k _ i _ => hJ k i)
    (fun k hk i _ j _ => hvol hL K n hn' k hk i j _) ?_
  intro i hi
  exact M.patchDisagreement_le side hL K V W m hzero hV n
    (fun k hk => hrank k (hk.le.trans hn')) i _ (hb n hn' i hi)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)

/-- Slots are fixed for the entire construction, before choosing the
singular directions. W contains the initial support. -/
abbrev FactorSlot :=
  M.PatchSlot side hL K (M.activePoints side hL K W (K+1))

def slotHeight (j : M.FactorSlot side hL K W) : ℕ := j.1.val

theorem active_final {k : ℕ} (hk : k ≤ K) {i : M.ProductTileIndex}
    (hi : i ∈ M.activeTiles side hL K W k) :
    i ∈ M.meetingTiles side (truncationScale_pos hL K k) (M.activePoints side hL K W (K+1)) := by
  obtain ⟨p,hp,h⟩ := (M.mem_meetingTiles side _ _ _).mp hi
  exact (M.mem_meetingTiles side _ _ _).mpr ⟨p,
    M.activePoints_mono side hL K W (hk.trans (Nat.le_succ K)) hp,h⟩

def factorBlock {k : ℕ} (hk : k ≤ K) {i : M.ProductTileIndex}
    (hi : i ∈ M.activeTiles side hL K W k) :
    Fin (Fintype.card (tileInterval (scale L K k) i.col)) ↪ M.FactorSlot side hL K W :=
  (finCongr (by simp : Fintype.card (tileInterval (scale L K k) i.col) = scale L K k)).toEmbedding.trans
    (M.freshPatchSlot side hL K _ ⟨k,Nat.lt_succ_of_le hk⟩ ⟨i,M.active_final side hL K W hk hi⟩)

theorem factorBlock_height {k : ℕ} (hk : k ≤ K) {i : M.ProductTileIndex}
    (hi : i ∈ M.activeTiles side hL K W k)
    (j : Fin (Fintype.card (tileInterval (scale L K k) i.col))) :
    M.slotHeight side hL K W (M.factorBlock side hL K W hk hi j) = k := rfl

/-- The choice and the number of cut directions describe the update
that produced these lists. At state zero their values are immaterial. -/
structure FactorData (J : Type*) where
  U : M.ProductTileIndex → M.IncidenceRow → J → ℂ
  V : M.ProductTileIndex → ℤ → J → ℂ
  cuts : M.ProductTileIndex → ℕ
  chosen : M.ProductTileIndex → M.ProductTileIndex

def emptyFactor (J : Type*) : M.FactorData J := ⟨0,0,0,id⟩

variable {J : Type*} [Fintype J]

def factorValue (n : ℕ) (X : M.FactorData J) (p : M.MatrixEntry) : ℂ :=
  let i := M.levelAddress side hL K (n-1) p
  ∑ l, X.U i p.1 l * star (X.V i p.2 l)

def FactorReady (height : J → ℕ) (A : M.EntryKernel) (n : ℕ) (X : M.FactorData J) : Prop :=
  (∀ p, A p = M.factorValue side hL K n X p) ∧
  ∀ l, n ≤ height l → ∀ i, (∀ r, X.U i r l = 0) ∧ (∀ z, X.V i z l = 0)

theorem emptyFactor_ready (height : J → ℕ) :
    M.FactorReady side hL K height 0 0 (M.emptyFactor J) := by
  constructor
  · intro p
    simp [factorValue,emptyFactor]
  · intro l _ i
    exact ⟨fun _ => rfl,fun _ => rfl⟩

def tileListU (L K k : ℕ) (i : M.ProductTileIndex) (X : M.FactorData J) :
    Matrix (M.productTileRows side (scale L K k) i) J ℂ :=
  Matrix.of fun x => X.U i x.val

def tileListV (L K k : ℕ) (i : M.ProductTileIndex) (X : M.FactorData J) :
    Matrix (tileInterval (scale L K k) i.col) J ℂ :=
  Matrix.of fun z => X.V i z.val

def oldAddress (k : ℕ) (i : M.ProductTileIndex)
    (x : M.productTileRows side (scale L K k) i) :=
  M.patchAddress side (truncationScale_pos hL K (k-1)) (scale L K k) i x.val

def oldListU (k : ℕ) (i : M.ProductTileIndex) (X : M.FactorData J) :
    Matrix (M.productTileRows side (scale L K k) i) J ℂ :=
  Matrix.of fun x => X.U (M.oldAddress side hL K k i x) x.val

def oldListV (L K k : ℕ) (i : M.ProductTileIndex) (X : M.FactorData J)
    (j : M.ProductTileIndex) : Matrix (tileInterval (scale L K k) i.col) J ℂ :=
  Matrix.of fun z => X.V j z.val

theorem oldAddress_mem (k : ℕ) (i : M.ProductTileIndex)
    (x : M.productTileRows side (scale L K k) i) :
    M.oldAddress side hL K k i x ∈ M.patchIndices side hL K k i :=
  (M.patchAddress_mem side (truncationScale_pos hL K (k-1))
    (truncationScale_pos hL K k) i x.property).1

theorem oldAddress_eq (k : ℕ) (i : M.ProductTileIndex)
    (x : M.productTileRows side (scale L K k) i) (z : tileInterval (scale L K k) i.col) :
    M.levelAddress side hL K (k-1) (x.val,z.val) = M.oldAddress side hL K k i x :=
  ((M.patch_membership side hL K (M.oldAddress_mem side hL K k i x) (x.val,z.val)).mp
    ⟨(M.patchAddress_mem side (truncationScale_pos hL K (k-1))
      (truncationScale_pos hL K k) i x.property).2,z.property⟩).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Module Matrix
open scoped Classical
namespace NilpotentActions

variable {R Z J : Type*} [Fintype R] [Fintype Z] [Fintype J] [DecidableEq J] [DecidableEq Z]

/-- Uniform probability on the rows and counting measure on the coefficient slots. -/
def listOp (U : Matrix R J ℂ) : EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ R :=
  ((Real.sqrt (Fintype.card R) : ℂ)⁻¹) • U.toEuclideanLin.toContinuousLinearMap

/-- Uniform probability on both index sets of a tile. -/
def probOp (A : Matrix R Z ℂ) : EuclideanSpace ℂ Z →L[ℂ] EuclideanSpace ℂ R :=
  (tileRoot R Z : ℂ)⁻¹ • A.toEuclideanLin.toContinuousLinearMap

private theorem scaledMatrix_bijective {c : ℂ} (hc : c ≠ 0) :
    Function.Bijective fun A : Matrix R J ℂ => c • A.toEuclideanLin.toContinuousLinearMap := by
  constructor
  · intro A B h
    exact Matrix.toEuclideanLin.injective (LinearMap.toContinuousLinearMap.injective
      (smul_right_injective _ hc h))
  · intro T
    refine ⟨Matrix.toEuclideanLin.symm (c⁻¹ • T).toLinearMap,?_⟩
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    change c • (c⁻¹ • T) = T
    exact smul_inv_smul₀ hc T

private theorem scaledMatrix_rank (A : Matrix R J ℂ) {c : ℂ} (hc : c ≠ 0) :
    factorRank (c • A.toEuclideanLin.toContinuousLinearMap) = A.rank := by
  change finrank ℂ (c • A.toEuclideanLin).range = A.rank
  rw [LinearMap.range_smul _ _ hc, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin]

theorem listOp_surjective [Nonempty R] : Function.Surjective (listOp (R := R) (J := J)) :=
  (scaledMatrix_bijective (R := R) (J := J)
    (c := (Real.sqrt (Fintype.card R) : ℂ)⁻¹) (by simp [Fintype.card_ne_zero])).2

theorem listOp_injective [Nonempty R] : Function.Injective (listOp (R := R) (J := J)) :=
  (scaledMatrix_bijective (R := R) (J := J)
    (c := (Real.sqrt (Fintype.card R) : ℂ)⁻¹) (by simp [Fintype.card_ne_zero])).1

theorem probOp_injective [Nonempty R] [Nonempty Z] :
    Function.Injective (probOp (R := R) (Z := Z)) :=
  (scaledMatrix_bijective (R := R) (J := Z)
    (c := (tileRoot R Z : ℂ)⁻¹) (by simp [(tileRoot_pos (R := R) (Z := Z)).ne'])).1

theorem listOp_add (U V : Matrix R J ℂ) : listOp (U+V) = listOp U + listOp V := by
  simp only [listOp,map_add,smul_add]

theorem listOp_sub (U V : Matrix R J ℂ) : listOp (U-V) = listOp U - listOp V := by
  simp only [listOp,map_sub,smul_sub]

@[simp] theorem listOp_zero : listOp (0 : Matrix R J ℂ) = 0 := by
  simpa only [sub_self] using listOp_sub (0 : Matrix R J ℂ) 0

theorem probOp_add (A B : Matrix R Z ℂ) : probOp (A+B) = probOp A + probOp B := by
  simp only [probOp,map_add,smul_add]

theorem probOp_sub (A B : Matrix R Z ℂ) : probOp (A-B) = probOp A - probOp B := by
  simp only [probOp,map_sub,smul_sub]

@[simp] theorem probOp_zero : probOp (0 : Matrix R Z ℂ) = 0 := by
  simpa only [sub_self] using probOp_sub (0 : Matrix R Z ℂ) 0

theorem factorRank_listOp [Nonempty R] (U : Matrix R J ℂ) : factorRank (listOp U) = U.rank :=
  scaledMatrix_rank U (c := (Real.sqrt (Fintype.card R) : ℂ)⁻¹) (by simp [Fintype.card_ne_zero])

theorem factorRank_probOp [Nonempty R] [Nonempty Z] (A : Matrix R Z ℂ) :
    factorRank (probOp A) = A.rank :=
  scaledMatrix_rank A (c := (tileRoot R Z : ℂ)⁻¹)
    (by simp [(tileRoot_pos (R := R) (Z := Z)).ne'])

theorem norm_probOp (A : Matrix R Z ℂ) : ‖probOp A‖ = tileProbabilityNorm A := by
  rw [tileProbabilityNorm_eq,tileCountingNorm,probOp,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ tileRoot R Z from Real.sqrt_nonneg _),div_eq_inv_mul]

theorem columnMass_listOp (U : Matrix R J ℂ) : columnMass (listOp U) = listEnergy U := by
  rw [columnMass_basis (EuclideanSpace.basisFun J ℂ)]
  change _ = matrixHSsq U / Fintype.card R
  rw [matrixHSsq_eq_sum_column_norms,div_eq_inv_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.basisFun_apply,listOp,_root_.smul_apply,norm_smul,
    mul_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

theorem listOp_basis_apply (U : Matrix R J ℂ) (j : J) (x : R) :
    listOp U (EuclideanSpace.basisFun J ℂ j) x = (Real.sqrt (Fintype.card R) : ℂ)⁻¹ * U x j := by
  rw [EuclideanSpace.basisFun_apply,listOp,_root_.smul_apply]
  change (Real.sqrt (Fintype.card R) : ℂ)⁻¹ *
    (U.toEuclideanLin (EuclideanSpace.single j 1)) x = _
  simp [Matrix.toLpLin_apply,PiLp.ofLp_single,Matrix.mulVec_single]

theorem listOp_basis_eq_zero_iff (U : Matrix R J ℂ) (j : J) :
    listOp U (EuclideanSpace.basisFun J ℂ j) = 0 ↔ ∀ x, U x j = 0 := by
  constructor
  · intro h x
    let : Nonempty R := ⟨x⟩
    have he := listOp_basis_apply U j x
    rw [h] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by simp [Fintype.card_ne_zero])
  · intro h
    ext x
    rw [listOp_basis_apply,h,mul_zero]
    rfl

theorem listOp_comp_adjoint (U : Matrix R J ℂ) (V : Matrix Z J ℂ) :
    (listOp U).comp (listOp V).adjoint = probOp (U * Vᴴ) := by
  have hroot : (tileRoot R Z : ℂ) =
      (Real.sqrt (Fintype.card R) : ℂ) * (Real.sqrt (Fintype.card Z) : ℂ) := by
    rw [tileRoot,Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul]
  have hcomp : U.toEuclideanLin.toContinuousLinearMap.comp
      Vᴴ.toEuclideanLin.toContinuousLinearMap = (U*Vᴴ).toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change U.toEuclideanLin (Vᴴ.toEuclideanLin v) = (U*Vᴴ).toEuclideanLin v
    simp only [Matrix.toLpLin_apply,Matrix.mulVec_mulVec]
  rw [listOp,listOp,probOp,map_smulₛₗ,← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,smul_smul,hcomp,hroot,mul_inv]
  simp

end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ F] in
theorem freshList_annihilate {ι : Type*} [Fintype ι] (e : ι → G) (v : ι → F)
    (a : ι → ℝ) (x : G) (hx : ∀ i, inner ℂ (e i) x = 0) :
    freshList e v a x = 0 := by
  rw [freshList_apply]
  exact sum_eq_zero fun i _ => by rw [hx i,mul_zero,zero_smul]

/- One update, with a common coefficient space. Directions orthogonal to
the allocated block remain available for later levels. -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
theorem factorHilbertStep (A : E →L[ℂ] F) (U : G →L[ℂ] F) (V : G →L[ℂ] E)
    {σ : ℝ} (hσ : 0 ≤ σ) (hA : ‖A‖ ≤ 3*σ) {n : ℕ}
    (hn : factorRank (A-U.comp V.adjoint) ≤ n)
    (f : SingularIndex E → G) (hf : Orthonormal ℂ f)
    (hU : ∀ i, U (f i) = 0) (hV : ∀ i, V (f i) = 0) :
    ∃ (r : ℕ) (X : G →L[ℂ] F) (Y : G →L[ℂ] E),
      X.comp Y.adjoint = A ∧ ‖X‖^2 ≤ 126*σ ∧ ‖Y‖^2 ≤ 126*σ ∧
      columnMass X + columnMass Y ≤
        columnMass U + columnMass V - 120*σ*r + 12*σ*(n+r:ℕ) ∧
      factorRank (X-U) ≤ 3*(n+r) ∧
      (∀ W : G →L[ℂ] E, factorRank (V-W) ≤ n → factorRank (Y-W) ≤ 3*(n+r)) ∧
      ∀ x, U x = 0 → V x = 0 → (∀ i, inner ℂ (f i) x = 0) → X x = 0 ∧ Y x = 0 := by
  let R := (A-U.comp V.adjoint).toLinearMap.range
  let U' := (1-R.starProjection).comp U
  let S := gramCutSpace U' (120*σ)
  let T := gramCutSpace V (120*σ)
  let r := finrank ℂ S + finrank ℂ T
  let D := A-(cutList U' σ).comp (cutList V σ).adjoint
  obtain ⟨_,hd,hD,hu,hv⟩ := factorCutDefect A U V hσ hA hn
  have hd' : factorRank D ≤ n+r := hd
  have hD' : ‖D‖ ≤ 6*σ := hD
  let e (i : PositiveSingularIndex D.toLinearMap) := f i.val
  have he : Orthonormal ℂ e := hf.comp _ Subtype.val_injective
  have hU' (i) : cutList U' σ (e i) = 0 := by simp [cutList,U',e,hU]
  have hV' (i) : cutList V σ (e i) = 0 := by simp [cutList,e,hV]
  let X := cutList U' σ + appendLeft D e
  let Y := cutList V σ + appendRight D e
  obtain ⟨hp,hX,hY,hL,hR⟩ := appendBalancedSvd D he (cutList U' σ) (cutList V σ)
    hU' hV' hu hv hD'
  have hR' : finrank ℂ R ≤ n+r := hn.trans (Nat.le_add_right n r)
  have hS : finrank ℂ S ≤ n+r := (Nat.le_add_right _ _).trans (Nat.le_add_left r n)
  have hT : finrank ℂ T ≤ n+r := (Nat.le_add_left _ _).trans (Nat.le_add_left r n)
  have hchange (W : G →L[ℂ] E) (hw : factorRank (V-W) ≤ n) :
      factorRank (X-U) ≤ 3*(n+r) ∧ factorRank (Y-W) ≤ 3*(n+r) := by
    have hc := patchChangeRanks U V W R S T (appendLeft D e) (appendRight D e) hR' hS hT
      (hw.trans (Nat.le_add_right _ _)) (hL.trans hd') (hR.trans hd') 1 1
    exact hc
  have hvv : factorRank (V-V) ≤ n := by
    rw [sub_self]
    change finrank ℂ (0 : G →ₗ[ℂ] E).range ≤ n
    rw [LinearMap.range_zero,finrank_bot]
    exact Nat.zero_le _
  refine ⟨r,X,Y,?_,hX,hY,?_,(hchange V hvv).1,fun W hw =>
    (hchange W hw).2,?_⟩
  · exact hp.trans (by dsimp only [D]; abel)
  · exact listMassStep U V R D he (fun i => hU i.val) (fun i => hV i.val) hD' hd' le_rfl
  · intro x hx hy ho
    have he' : ∀ i, inner ℂ (e i) x = 0 := fun i => ho i.val
    constructor
    · simp only [X,add_apply,appendLeft,freshList_annihilate _ _ _ x he',
        cutList,ContinuousLinearMap.comp_apply,U',hx,map_zero,add_zero]
    · simp only [Y,add_apply,appendRight,freshList_annihilate _ _ _ x he',
        cutList,ContinuousLinearMap.comp_apply,hy,map_zero,add_zero]

end NilpotentActions
end

noncomputable section
open Finset Matrix Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {R Z J : Type*} [Fintype R] [Fintype Z] [Fintype J]
  [Nonempty R] [Nonempty Z] [DecidableEq R] [DecidableEq Z] [DecidableEq J]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem factorMatrixStep (A : Matrix R Z ℂ) (U : Matrix R J ℂ) (V : Matrix Z J ℂ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hA : tileProbabilityNorm A ≤ 3*σ) {n : ℕ}
    (hn : (A-U*Vᴴ).rank ≤ n)
    (f : Fin (Fintype.card Z) ↪ J)
    (hU : ∀ i x, U x (f i) = 0) (hV : ∀ i z, V z (f i) = 0) :
    ∃ (r : ℕ) (X : Matrix R J ℂ) (Y : Matrix Z J ℂ),
      X*Yᴴ = A ∧ ‖listOp X‖^2 ≤ 126*σ ∧ ‖listOp Y‖^2 ≤ 126*σ ∧
      listEnergy X + listEnergy Y ≤
        listEnergy U + listEnergy V - 120*σ*r + 12*σ*(n+r:ℕ) ∧
      (X-U).rank ≤ 3*(n+r) ∧
      (∀ W : Matrix Z J ℂ, (V-W).rank ≤ n → (Y-W).rank ≤ 3*(n+r)) ∧
      ∀ j ∉ Set.range f, (∀ x, U x j = 0) → (∀ z, V z j = 0) →
        (∀ x, X x j = 0) ∧ (∀ z, Y z j = 0) := by
  let b := EuclideanSpace.basisFun J ℂ
  let c : SingularIndex (EuclideanSpace ℂ Z) ≃ Fin (Fintype.card Z) := finCongr (by simp)
  let e := c.toEmbedding.trans f
  have hA' : ‖probOp A‖ ≤ 3*σ := by rw [norm_probOp]; exact hA
  have hn' : factorRank (probOp A - (listOp U).comp (listOp V).adjoint) ≤ n := by
    rw [listOp_comp_adjoint,← probOp_sub,factorRank_probOp]
    exact hn
  have hu (i) : listOp U (b (e i)) = 0 :=
    (listOp_basis_eq_zero_iff U (f (c i))).mpr (hU (c i))
  have hv (i) : listOp V (b (e i)) = 0 :=
    (listOp_basis_eq_zero_iff V (f (c i))).mpr (hV (c i))
  obtain ⟨r,X',Y',hp,hX,hY,hm,hl,hr,hzero⟩ := factorHilbertStep
    (probOp A) (listOp U) (listOp V) hσ hA' hn' (b ∘ e)
    (b.orthonormal.comp _ e.injective) hu hv
  obtain ⟨X,rfl⟩ := listOp_surjective X'
  obtain ⟨Y,rfl⟩ := listOp_surjective Y'
  rw [listOp_comp_adjoint] at hp
  rw [columnMass_listOp,columnMass_listOp,columnMass_listOp,columnMass_listOp] at hm
  rw [← listOp_sub,factorRank_listOp] at hl
  refine ⟨r,X,Y,probOp_injective hp,hX,hY,hm,hl,?_,?_⟩
  · intro W hw
    have h := hr (listOp W) (by rw [← listOp_sub,factorRank_listOp]; exact hw)
    rwa [← listOp_sub,factorRank_listOp] at h
  · intro j hj hju hjv
    have ho (i) : inner ℂ ((b ∘ e) i) (b j) = 0 :=
      b.orthonormal.inner_eq_zero (show e i ≠ j from fun h => hj ⟨c i,h⟩)
    have h := hzero (b j) ((listOp_basis_eq_zero_iff U j).mpr hju)
      ((listOp_basis_eq_zero_iff V j).mpr hjv) ho
    exact ⟨(listOp_basis_eq_zero_iff X j).mp h.1,(listOp_basis_eq_zero_iff Y j).mp h.2⟩

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {R Z J I : Type*} [Fintype R] [Fintype Z] [Fintype J]
  [Nonempty R] [Nonempty Z] [DecidableEq R] [DecidableEq Z] [DecidableEq J]

def rightRowAverage (a : R → I) (V : I → Matrix Z J ℂ) :=
  (∑ x : R, listEnergy (V (a x))) / Fintype.card R

def rightRankSum (S : Finset I) (V : I → Matrix Z J ℂ) (b : I) :=
  ∑ j ∈ S, (V j - V b).rank

omit [Nonempty Z] [DecidableEq R] [DecidableEq Z] [DecidableEq J] in
theorem chooseRightList (S : Finset I) (a : R → I) (ha : ∀ x, a x ∈ S)
    (V : I → Matrix Z J ℂ) :
    ∃ b ∈ S, listEnergy (V b) ≤ rightRowAverage a V := by
  obtain ⟨b,hb,h,_⟩ := patchMinimum S a ha (fun i => listEnergy (V i))
  refine ⟨b,hb,?_⟩
  rw [rightRowAverage,le_div_iff₀ (by positivity : 0 < (Fintype.card R:ℝ))]
  calc
    _ = ∑ _x : R, listEnergy (V b) := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun x _ => h _ (ha x)

omit [Nonempty Z] [DecidableEq Z] [DecidableEq J] in
theorem rightRankSum_symm_le (S : Finset I) (V : I → Matrix Z J ℂ) (b j : I) (hj : j ∈ S) :
    (V b - V j).rank ≤ rightRankSum S V b := by
  rw [← neg_sub (V j),matrixRankNeg]
  exact single_le_sum (f := fun i => (V i - V b).rank) (fun _ _ => Nat.zero_le _) hj

set_option maxHeartbeats 1000000 in
theorem factorPartitionStep (S : Finset I) (a : R → I) (ha : ∀ x, a x ∈ S)
    (A P : Matrix R Z ℂ) (U : Matrix R J ℂ) (V : I → Matrix Z J ℂ)
    (hP : ∀ x z, P x z = (U * (V (a x))ᴴ) x z)
    {σ : ℝ} (hσ : 0 ≤ σ) (hA : tileProbabilityNorm A ≤ 3*σ)
    (f : Fin (Fintype.card Z) ↪ J)
    (hU : ∀ i x, U x (f i) = 0) (hV : ∀ j ∈ S, ∀ i z, V j z (f i) = 0) :
    ∃ b ∈ S, ∃ (r : ℕ) (X : Matrix R J ℂ) (Y : Matrix Z J ℂ),
      let d := (A-P).rank + rightRankSum S V b + r
      X*Yᴴ = A ∧ ‖listOp X‖^2 ≤ 126*σ ∧ ‖listOp Y‖^2 ≤ 126*σ ∧
      listEnergy X + listEnergy Y ≤
        listEnergy U + rightRowAverage a V - 120*σ*r + 12*σ*d ∧
      (X-U).rank ≤ 3*d ∧
      (∀ j ∈ S, (Y-V j).rank ≤ 3*d) ∧
      ∀ l ∉ Set.range f, (∀ x, U x l = 0) → (∀ j ∈ S, ∀ z, V j z l = 0) →
        (∀ x, X x l = 0) ∧ (∀ z, Y z l = 0) := by
  obtain ⟨b,hb,hmin⟩ := chooseRightList S a ha V
  have hn : (A - U*(V b)ᴴ).rank ≤ (A-P).rank + rightRankSum S V b := by
    simpa only [tileLinearRank_eq_rank,rightRankSum] using
      (oldProductDefect S a ha U V (V b) A P hP).1
  obtain ⟨r,X,Y,hprod,hX,hY,hm,hu,hv,hf⟩ :=
    factorMatrixStep A U (V b) hσ hA hn f hU (hV b hb)
  refine ⟨b,hb,r,X,Y,hprod,hX,hY,hm.trans ?_,hu,?_,?_⟩
  · exact add_le_add (sub_le_sub (add_le_add le_rfl hmin) le_rfl) le_rfl
  · intro j hj
    exact hv (V j) ((rightRankSum_symm_le S V b j hj).trans (Nat.le_add_left _ _))
  · intro l hl hu₀ hv₀
    exact hf l hl hu₀ (hv₀ b hb)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem oldList_product {P : M.EntryKernel} {k : ℕ} {height : J → ℕ} {X : M.FactorData J}
    (hX : M.FactorReady side hL K height P k X) (i : M.ProductTileIndex) :
    ∀ x z, M.tileMatrix side (scale L K k) i P x z =
      (M.oldListU side hL K k i X *
        (M.oldListV L K k i X (M.oldAddress side hL K k i x))ᴴ) x z := by
  intro x z
  change P (x.val,z.val) = _
  rw [hX.1,factorValue,Matrix.mul_apply]
  simp only [M.oldAddress_eq side hL K k i x z,oldListU,oldListV,
    Matrix.of_apply,Matrix.conjTranspose_apply]

theorem tileUpdateRank (L K : ℕ) (P : ℕ → M.EntryKernel) (k : ℕ) (i : M.ProductTileIndex) :
    (M.tileMatrix side (scale L K k) i (P (k+1)) -
      M.tileMatrix side (scale L K k) i (P k)).rank = M.updateRank side L K P k i := by
  rw [updateRank,M.tileMatrix_sub,tileLinearRank,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin]

def tileDisagreement (k : ℕ) (i : M.ProductTileIndex) (X Y : M.FactorData J) :=
  rightRankSum (M.patchIndices side hL K k i) (M.oldListV L K k i X) (Y.chosen i)

def tileChangeCost (P : ℕ → M.EntryKernel) (k : ℕ) (i : M.ProductTileIndex)
    (X Y : M.FactorData J) :=
  M.updateRank side L K P k i + M.tileDisagreement side hL K k i X Y + Y.cuts i

def newRowMass (L K k : ℕ) (i : M.ProductTileIndex) (Y : M.FactorData J) :=
  listEnergy (M.tileListU side L K k i Y) + listEnergy (M.tileListV L K k i Y)

def oldRowMass (k : ℕ) (i : M.ProductTileIndex) (X : M.FactorData J) :=
  listEnergy (M.oldListU side hL K k i X) +
    rightRowAverage (M.oldAddress side hL K k i) (M.oldListV L K k i X)

/-- The update on one active tile, in the probabilities of its two vertices. -/
structure TileUpdate (height : J → ℕ) (P : ℕ → M.EntryKernel) (σ : ℝ) (k : ℕ)
    (i : M.ProductTileIndex) (X Y : M.FactorData J) : Prop where
  selected : Y.chosen i ∈ M.patchIndices side hL K k i
  product : M.tileListU side L K k i Y * (M.tileListV L K k i Y)ᴴ =
    M.tileMatrix side (scale L K k) i (P (k+1))
  normU : ‖listOp (M.tileListU side L K k i Y)‖^2 ≤ 126*σ
  normV : ‖listOp (M.tileListV L K k i Y)‖^2 ≤ 126*σ
  mass : M.newRowMass side L K k i Y ≤ M.oldRowMass side hL K k i X -
    120*σ*Y.cuts i + 12*σ*M.tileChangeCost side hL K P k i X Y
  rankU : (M.tileListU side L K k i Y - M.oldListU side hL K k i X).rank ≤
    3*M.tileChangeCost side hL K P k i X Y
  rankV : ∀ j ∈ M.patchIndices side hL K k i,
    (M.tileListV L K k i Y - M.oldListV L K k i X j).rank ≤
      3*M.tileChangeCost side hL K P k i X Y
  fresh : ∀ l, k+1 ≤ height l → (∀ r, Y.U i r l = 0) ∧ (∀ z, Y.V i z l = 0)

def extendRows {T : Type*} (S : Finset T) (A : Matrix S J ℂ) (x : T) : J → ℂ :=
  if h : x ∈ S then A ⟨x,h⟩ else 0

omit [Fintype J] [DecidableEq J] in
theorem extendRows_apply {T : Type*} (S : Finset T) (A : Matrix S J ℂ) (x : S) :
    extendRows S A x.val = A x := by
  simp only [extendRows,dite_eq_left x.property]

omit [Fintype J] [DecidableEq J] in
theorem extendRows_zero {T : Type*} (S : Finset T) (A : Matrix S J ℂ) (l : J)
    (h : ∀ x, A x l = 0) (x : T) : extendRows S A x l = 0 := by
  unfold extendRows
  split
  · exact h _
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem tileUpdate_exists (height : J → ℕ) (P : ℕ → M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (k : ℕ) (i : M.ProductTileIndex) (X : M.FactorData J)
    (hX : M.FactorReady side hL K height (P k) k X)
    (hA : tileProbabilityNorm (M.tileMatrix side (scale L K k) i (P (k+1))) ≤ 3*σ)
    (f : Fin (Fintype.card (tileInterval (scale L K k) i.col)) ↪ J) (hf : ∀ p, height (f p) = k) :
    ∃ Y, M.TileUpdate side hL K height P σ k i X Y := by
  let R := M.productTileRows side (scale L K k) i
  let Z := tileInterval (scale L K k) i.col
  let : Nonempty (R : Type _) := M.productTileRows_nonempty side (truncationScale_pos hL K k) i
  let : Nonempty (Z : Type _) := tileInterval_nonempty (truncationScale_pos hL K k) _
  let U := M.oldListU side hL K k i X
  let V := M.oldListV L K k i X
  have hu (p) (x : R) : U x (f p) = 0 :=
    (hX.2 _ (hf p).ge (M.oldAddress side hL K k i x)).1 x.val
  have hv (j) (p) (z : Z) : V j z (f p) = 0 :=
    (hX.2 _ (hf p).ge j).2 z.val
  obtain ⟨b,hb,r,A,B,hp,h₁,h₂,hm,hr₁,hr₂,hzero⟩ :=
    factorPartitionStep (M.patchIndices side hL K k i) (M.oldAddress side hL K k i)
      (M.oldAddress_mem side hL K k i) _ _ U V (M.oldList_product side hL K hX i)
      hσ hA f hu (fun j _ => hv j)
  let Y : M.FactorData J := ⟨fun _ => extendRows R A,fun _ => extendRows Z B,fun _ => r,fun _ => b⟩
  have hU : M.tileListU side L K k i Y = A := by
    ext x l
    exact congrFun (extendRows_apply R A x) l
  have hV : M.tileListV L K k i Y = B := by
    ext z l
    exact congrFun (extendRows_apply Z B z) l
  rw [M.tileUpdateRank] at hm hr₁ hr₂
  refine ⟨Y,hb,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hU,hV]; exact hp
  · rw [hU]; exact h₁
  · rw [hV]; exact h₂
  · rw [newRowMass,hU,hV]; exact hm
  · rw [hU]; exact hr₁
  · rw [hV]; exact hr₂
  · intro l hl
    have hl' : l ∉ Set.range f := by
      rintro ⟨p,rfl⟩
      rw [hf] at hl
      omega
    obtain ⟨ha,hb'⟩ := hzero l hl'
      (fun x => (hX.2 l (Nat.le_of_succ_le hl) (M.oldAddress side hL K k i x)).1 x.val)
      (fun j _ z => (hX.2 l (Nat.le_of_succ_le hl) j).2 z.val)
    exact ⟨extendRows_zero R A l ha,extendRows_zero Z B l hb'⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]

def mergeFactors (Y : M.ProductTileIndex → M.FactorData J) : M.FactorData J :=
  ⟨fun i => (Y i).U i,fun i => (Y i).V i,fun i => (Y i).cuts i,fun i => (Y i).chosen i⟩

structure LevelUpdate (height : J → ℕ) (P : ℕ → M.EntryKernel) (σ : ℝ) (k : ℕ)
    (X Y : M.FactorData J) : Prop where
  active : ∀ i ∈ M.activeTiles side hL K W k, M.TileUpdate side hL K height P σ k i X Y
  inactive : ∀ i ∉ M.activeTiles side hL K W k, Y.U i = 0 ∧ Y.V i = 0 ∧ Y.cuts i = 0

variable (height : J → ℕ) (P : ℕ → M.EntryKernel) {σ : ℝ}

theorem levelUpdate_exists (hσ : 0 ≤ σ) (k : ℕ) (X : M.FactorData J)
    (hX : M.FactorReady side hL K height (P k) k X)
    (hA : ∀ i, tileProbabilityNorm (M.tileMatrix side (scale L K k) i (P (k+1))) ≤ 3*σ)
    (hf : ∀ i ∈ M.activeTiles side hL K W k,
      ∃ f : Fin (Fintype.card (tileInterval (scale L K k) i.col)) ↪ J, ∀ p, height (f p) = k) :
    ∃ Y, M.LevelUpdate side hL K W height P σ k X Y := by
  have hloc (i : M.ProductTileIndex) : ∃ Y : M.FactorData J,
      (i ∈ M.activeTiles side hL K W k → M.TileUpdate side hL K height P σ k i X Y) ∧
      (i ∉ M.activeTiles side hL K W k → Y.U i = 0 ∧ Y.V i = 0 ∧ Y.cuts i = 0) := by
    by_cases hi : i ∈ M.activeTiles side hL K W k
    · obtain ⟨f,hf⟩ := hf i hi
      obtain ⟨Y,hY⟩ := M.tileUpdate_exists side hL K height P hσ k i X hX (hA i) f hf
      exact ⟨Y,fun _ => hY,fun h => (h hi).elim⟩
    · exact ⟨M.emptyFactor J,fun h => (hi h).elim,fun _ => ⟨rfl,rfl,rfl⟩⟩
  choose Y hY using hloc
  refine ⟨M.mergeFactors Y,?_,fun i hi => (hY i).2 hi⟩
  intro i hi
  have h := (hY i).1 hi
  exact ⟨h.selected,h.product,h.normU,h.normV,h.mass,h.rankU,h.rankV,h.fresh⟩

theorem levelUpdate_ready {k : ℕ} {X Y : M.FactorData J}
    (hs : M.entrySupported (M.activePoints side hL K W (k+1)) (P (k+1)))
    (h : M.LevelUpdate side hL K W height P σ k X Y) :
    M.FactorReady side hL K height (P (k+1)) (k+1) Y := by
  constructor
  · intro p
    let i := M.levelAddress side hL K k p
    have hp : p ∈ M.productTile side (scale L K k) i :=
      (M.mem_productTile_iff_address side (truncationScale_pos hL K k) i p.1 p.2).mpr rfl
    change P (k+1) p = ∑ l, Y.U i p.1 l * star (Y.V i p.2 l)
    by_cases hi : i ∈ M.activeTiles side hL K W k
    · let x : M.productTileRows side (scale L K k) i := ⟨p.1,(mem_product.mp hp).1⟩
      let z : tileInterval (scale L K k) i.col := ⟨p.2,(mem_product.mp hp).2⟩
      have he := congrArg (fun A => A x z) (h.active i hi).product.symm
      simpa only [tileMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        tileListU,tileListV,x,z] using he
    · have hz : P (k+1) p = 0 := by
        by_contra hn
        exact hi ((M.activePoints_iff side hL K W hp).mp (hs _ hn))
      rw [hz,(h.inactive i hi).1]
      simp
  · intro l hl i
    by_cases hi : i ∈ M.activeTiles side hL K W k
    · exact (h.active i hi).fresh l hl
    · rw [(h.inactive i hi).1,(h.inactive i hi).2.1]
      exact ⟨fun _ => rfl,fun _ => rfl⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem finite_update_chain {E : Type*} (K : ℕ) (e : E) (R : ℕ → E → Prop)
    (S : ℕ → E → E → Prop) (he : R 0 e)
    (hs : ∀ k ≤ K, ∀ x, R k x → ∃ y, S k x y ∧ R (k+1) y) :
    ∃ F : ℕ → E, F 0 = e ∧ (∀ k ≤ K+1, R k (F k)) ∧
      (∀ k ≤ K, S k (F k) (F (k+1))) ∧ ∀ k > K, F (k+1) = e := by
  have h (k : ℕ) (x : E) : ∃ y, (k ≤ K → R k x → S k x y ∧ R (k+1) y) ∧ (K < k → y = e) := by
    by_cases ha : k ≤ K ∧ R k x
    · obtain ⟨y,hy⟩ := hs k ha.1 x ha.2
      exact ⟨y,fun _ _ => hy,fun hk => (hk.not_ge ha.1).elim⟩
    · exact ⟨e,fun hk hr => (ha ⟨hk,hr⟩).elim,fun _ => rfl⟩
  choose f hf using h
  let F : ℕ → E := Nat.rec e f
  have hr (k : ℕ) (hk : k ≤ K+1) : R k (F k) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      exact ((hf k (F k)).1 (by omega) (ih (by omega))).2
  exact ⟨F,rfl,hr,fun k hk => ((hf k (F k)).1 hk (hr k (by omega))).1,
    fun k hk => (hf k (F k)).2 hk⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]

structure FactorRun (height : J → ℕ) (P : ℕ → M.EntryKernel) (σ : ℝ)
    (D : ℕ → M.FactorData J) : Prop where
  initial : D 0 = M.emptyFactor J
  ready : ∀ k ≤ K+1, M.FactorReady side hL K height (P k) k (D k)
  step : ∀ k ≤ K, M.LevelUpdate side hL K W height P σ k (D k) (D (k+1))
  later : ∀ k > K, D (k+1) = M.emptyFactor J

theorem factorRun_exists (P : ℕ → M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ)
    (hp : P 0 = 0)
    (hs : ∀ k ≤ K, M.entrySupported (M.activePoints side hL K W (k+1)) (P (k+1)))
    (hA : ∀ k ≤ K, ∀ i, tileProbabilityNorm (M.tileMatrix side (scale L K k) i (P (k+1))) ≤ 3*σ) :
    ∃ D, M.FactorRun side hL K W (M.slotHeight side hL K W) P σ D := by
  let height := M.slotHeight side hL K W
  have he : M.FactorReady side hL K height (P 0) 0 (M.emptyFactor _) := by
    rw [hp]
    exact M.emptyFactor_ready side hL K height
  have hstep (k : ℕ) (hk : k ≤ K) (X) (hX : M.FactorReady side hL K height (P k) k X) :
      ∃ Y, M.LevelUpdate side hL K W height P σ k X Y ∧
        M.FactorReady side hL K height (P (k+1)) (k+1) Y := by
    obtain ⟨Y,hY⟩ := M.levelUpdate_exists side hL K W height P hσ k X hX (hA k hk)
      (fun _ hi => ⟨M.factorBlock side hL K W hk hi,M.factorBlock_height side hL K W hk hi⟩)
    exact ⟨Y,hY,M.levelUpdate_ready side hL K W height P (hs k hk) hY⟩
  obtain ⟨D,h₀,h₁,h₂,h₃⟩ := finite_update_chain K (M.emptyFactor _)
    (fun k X => M.FactorReady side hL K height (P k) k X)
    (M.LevelUpdate side hL K W height P σ) he hstep
  exact ⟨D,h₀,h₁,h₂,h₃⟩

variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} {D : ℕ → M.FactorData J}

theorem factorRun_off (h : M.FactorRun side hL K W height P σ D) (k : ℕ) (i : M.ProductTileIndex)
    (hi : i ∉ M.activeTiles side hL K W k) :
    (D (k+1)).U i = 0 ∧ (D (k+1)).V i = 0 ∧ (D (k+1)).cuts i = 0 := by
  by_cases hk : k ≤ K
  · exact (h.step k hk).inactive i hi
  · rw [h.later k (lt_of_not_ge hk)]
    exact ⟨rfl,rfl,rfl⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {J : Type*} [Fintype J]

/-- The right list may vary with the row but is fixed across the columns in that row. -/
private theorem listMass_rectangle {X Z : Type*} (A : Finset X) (B : Finset Z)
    (hA : Nonempty (A : Type _)) (hB : Nonempty (B : Type _))
    (f : X × Z → ℝ) (P : Matrix A J ℂ) (Q : A → Matrix B J ℂ)
    (h : ∀ x : A, ∀ z : B, f (x.val,z.val) = (∑ j, ‖P x j‖^2) + ∑ j, ‖Q x z j‖^2) :
    (∑ p ∈ A ×ˢ B, f p) = ((A ×ˢ B).card : ℝ) *
      (listEnergy P + (∑ x : A, listEnergy (Q x)) / Fintype.card A) := by
  have ha : (A.card : ℝ) ≠ 0 := by rw [← Fintype.card_coe]; positivity
  have hb : (B.card : ℝ) ≠ 0 := by rw [← Fintype.card_coe]; positivity
  have row (x : A) : (∑ z ∈ B, f (x.val,z)) =
      (B.card : ℝ) * ((∑ j, ‖P x j‖^2) + listEnergy (Q x)) := by
    rw [← sum_attach B (fun z => f (x.val,z)),← univ_eq_attach]
    simp_rw [h x]
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,listEnergy,
      Fintype.card_coe,mul_div_cancel₀ _ hb]
  rw [sum_product,← sum_attach A (fun x => ∑ z ∈ B, f (x,z)),← univ_eq_attach]
  simp_rw [row]
  rw [← mul_sum,sum_add_distrib,card_product,Nat.cast_mul,listEnergy,← add_div,
    Fintype.card_coe,mul_comm (A.card : ℝ),mul_assoc,mul_div_cancel₀ _ ha]

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable (U : ℕ → M.ProductTileIndex → M.IncidenceRow → J → ℂ)
variable (V : ℕ → M.ProductTileIndex → ℤ → J → ℂ)

/-- Squared norms of the two lists read at a physical entry after n updates. -/
def listFieldMass (n : ℕ) (p : M.MatrixEntry) : ℝ :=
  let a := M.levelAddress side hL K (n-1) p
  (∑ j, ‖U n a p.1 j‖^2) + ∑ j, ‖V n a p.2 j‖^2

theorem listFieldMass_nonneg (n : ℕ) (p : M.MatrixEntry) :
    0 ≤ M.listFieldMass side hL K U V n p :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem listFieldMass_new (k : ℕ) (i : M.ProductTileIndex) :
    (∑ p ∈ M.productTile side (scale L K k) i, M.listFieldMass side hL K U V (k+1) p) =
      ((M.productTile side (scale L K k) i).card : ℝ) *
        (listEnergy (Matrix.of fun x : M.productTileRows side (scale L K k) i => U (k+1) i x.val) +
          listEnergy (Matrix.of fun z : tileInterval (scale L K k) i.col => V (k+1) i z.val)) := by
  let A := M.productTileRows side (scale L K k) i
  let B := tileInterval (scale L K k) i.col
  let : Nonempty (A : Type _) := M.productTileRows_nonempty side (truncationScale_pos hL K k) i
  let Q : Matrix B J ℂ := Matrix.of fun z => V (k+1) i z.val
  have hQ : (∑ _x : A, listEnergy Q) / Fintype.card A = listEnergy Q := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  rw [← hQ]
  apply listMass_rectangle A B inferInstance (tileInterval_nonempty (truncationScale_pos hL K k) i.col)
    _ _ (fun _ => Q)
  intro x z
  have hi : M.levelAddress side hL K k (x.val,z.val) = i :=
    (M.mem_productTile_iff_address side (truncationScale_pos hL K k) i _ _).mp
      (mem_product.mpr ⟨x.property,z.property⟩)
  simp only [listFieldMass,Nat.add_sub_cancel,hi,Q,Matrix.of_apply]

theorem listFieldMass_old (k : ℕ) (i : M.ProductTileIndex) :
    let a := fun x : M.productTileRows side (scale L K k) i =>
      M.patchAddress side (truncationScale_pos hL K (k-1)) (scale L K k) i x.val
    (∑ p ∈ M.productTile side (scale L K k) i, M.listFieldMass side hL K U V k p) =
      ((M.productTile side (scale L K k) i).card : ℝ) *
        (listEnergy (Matrix.of fun x => U k (a x) x.val) +
          (∑ x, listEnergy (M.patchComparison V L K k i (a x))) /
            Fintype.card (M.productTileRows side (scale L K k) i)) := by
  intro a
  apply listMass_rectangle _ _ (M.productTileRows_nonempty side (truncationScale_pos hL K k) i)
    (tileInterval_nonempty (truncationScale_pos hL K k) i.col) _ _
    (fun x => M.patchComparison V L K k i (a x))
  intro x z
  obtain ⟨hj,hx⟩ := M.patchAddress_mem side (truncationScale_pos hL K (k-1))
    (truncationScale_pos hL K k) i x.property
  have hi : M.levelAddress side hL K (k-1) (x.val,z.val) = a x :=
    ((M.patch_membership side hL K (k := k) (i := i) hj (x.val,z.val)).mp ⟨hx,z.property⟩).2
  simp only [listFieldMass,hi,patchComparison,Matrix.of_apply]

variable (W : Finset M.MatrixEntry)

theorem listFieldMass_off
    (hU₀ : ∀ i x, U 0 i x = 0) (hV₀ : ∀ i z, V 0 i z = 0)
    (hU : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ x, U (k+1) i x = 0)
    (hV : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0)
    {k : ℕ} {p : M.MatrixEntry} (hp : p ∉ M.activePoints side hL K W k) :
    M.listFieldMass side hL K U V k p = 0 := by
  cases k with
  | zero => simp [listFieldMass,hU₀,hV₀]
  | succ k =>
    have hmem : p ∈ M.productTile side (scale L K k) (M.levelAddress side hL K k p) :=
      (M.mem_productTile_iff_address side (truncationScale_pos hL K k) _ _ _).mpr rfl
    have hi : M.levelAddress side hL K k p ∉ M.activeTiles side hL K W k :=
      fun h => hp ((M.activePoints_iff side hL K W hmem).mpr h)
    simp [listFieldMass,hU k _ hi,hV k _ hi]

theorem sum_listFieldMass_active (k n : ℕ) :
    (∑ i ∈ M.activeTiles side hL K W k, ∑ p ∈ M.productTile side (scale L K k) i,
      M.listFieldMass side hL K U V n p) =
      ∑ p ∈ M.activePoints side hL K W (k+1), M.listFieldMass side hL K U V n p := by
  rw [M.activePoints_succ,sum_biUnion]
  exact fun _ _ _ _ hij => M.productTile_disjoint side (truncationScale_pos hL K k) hij

theorem sum_listFieldMass_new (k : ℕ) :
    (∑ i ∈ M.activeTiles side hL K W k, ∑ p ∈ M.productTile side (scale L K k) i,
      M.listFieldMass side hL K U V (k+1) p) =
      ∑ p ∈ M.activePoints side hL K W (k+1), M.listFieldMass side hL K U V (k+1) p :=
  M.sum_listFieldMass_active side hL K U V W k (k+1)

theorem sum_listFieldMass_old
    (hU₀ : ∀ i x, U 0 i x = 0) (hV₀ : ∀ i z, V 0 i z = 0)
    (hU : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ x, U (k+1) i x = 0)
    (hV : ∀ k i, i ∉ M.activeTiles side hL K W k → ∀ z, V (k+1) i z = 0)
    (k : ℕ) :
    (∑ i ∈ M.activeTiles side hL K W k, ∑ p ∈ M.productTile side (scale L K k) i,
      M.listFieldMass side hL K U V k p) =
      ∑ p ∈ M.activePoints side hL K W k, M.listFieldMass side hL K U V k p := by
  rw [M.sum_listFieldMass_active]
  symm
  exact sum_subset (M.activePoints_mono side hL K W (Nat.le_succ k))
    (fun _ _ hp => M.listFieldMass_off side hL K U V W hU₀ hV₀ hU hV hp)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

/-- A is the update rank cost, P is the disagreement cost, R is the
dimension discarded by the cuts, and D is their sum. Each is already
weighted by tile volume. Mass at state zero is zero. -/
theorem factorBudget {σ B : ℝ} (hσ : 0 < σ) {N : ℕ} (A P R D M : ℕ → ℝ)
    (h0 : M 0 = 0) (hM : ∀ n, 0 ≤ M n) (hR : ∀ n, 0 ≤ R n) (hD : ∀ n, 0 ≤ D n)
    (hdef : ∀ n < N, D n = A n + P n + R n)
    (hstep : ∀ n < N, M (n+1) ≤ M n - 120*σ*R n + 12*σ*D n)
    (hP : (∑ n ∈ range N, P n) ≤ (1/4:ℝ) * (∑ n ∈ range N, D n))
    (hA : (∑ n ∈ range N, A n) ≤ B/σ^2) :
    (∑ n ∈ range N, D n) ≤ 2*B/σ^2 ∧ ∀ n ≤ N, M n ≤ 24*B/σ := by
  have ht (n : ℕ) (hn : n ≤ N) : M n + 120*σ*(∑ k ∈ range n, R k) ≤
      12*σ*(∑ k ∈ range n, D k) := by
    have hh (k : ℕ) (hk : k ∈ range n) :
        M (k+1)-M k ≤ 12*σ*D k - 120*σ*R k := by
      linarith only [hstep k ((mem_range.mp hk).trans_le hn)]
    have h := sum_le_sum hh
    rw [sum_range_sub,h0,sub_zero,sum_sub_distrib,← mul_sum,← mul_sum] at h
    exact le_sub_iff_add_le.mp h
  have hR' : 10*(∑ k ∈ range N, R k) ≤ ∑ k ∈ range N, D k := by
    apply le_of_mul_le_mul_left _ (show 0 < 12*σ by positivity)
    linarith only [ht N le_rfl,hM N]
  have hd : (∑ k ∈ range N, D k) =
      (∑ k ∈ range N, A k) + (∑ k ∈ range N, P k) + ∑ k ∈ range N, R k := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun k hk => hdef k (mem_range.mp hk)
  have hD' := sum_nonneg (s := range N) (fun k _ => hD k)
  have hb : (∑ k ∈ range N, D k) ≤ 2*B/σ^2 := by
    rw [mul_div_assoc]
    linarith only [hP,hR',hd,hA,hD']
  refine ⟨hb,fun n hn => ?_⟩
  have hDn : (∑ k ∈ range n, D k) ≤ ∑ k ∈ range N, D k :=
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun k _ _ => hD k)
  calc
    _ ≤ M n + 120*σ*(∑ k ∈ range n, R k) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg (fun k _ => hR k)))
    _ ≤ 12*σ*(∑ k ∈ range n, D k) := ht n hn
    _ ≤ 12*σ*(2*B/σ^2) := mul_le_mul_of_nonneg_left (hDn.trans hb) (by positivity)
    _ = _ := by field_simp; ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

def fieldTotal (k : ℕ) :=
  ∑ p ∈ M.activePoints side hL K W k, M.listFieldMass side hL K (fun n => (D n).U)
    (fun n => (D n).V) k p

def factorCharges (P : ℕ → M.EntryKernel) (k : ℕ) (i : M.ProductTileIndex) :=
  M.tileChangeCost side hL K P k i (D k) (D (k+1))

def factorRho (k : ℕ) (i : M.ProductTileIndex) :=
  M.tileDisagreement side hL K k i (D k) (D (k+1))

theorem fieldTotal_nonneg (k : ℕ) : 0 ≤ M.fieldTotal side hL K W D k :=
  sum_nonneg fun p _ => M.listFieldMass_nonneg side hL K _ _ k p

theorem fieldTotal_zero (h : M.FactorRun side hL K W height P σ D) :
    M.fieldTotal side hL K W D 0 = 0 := by
  simp [fieldTotal,listFieldMass,h.initial,emptyFactor]

theorem fieldTotal_after (k : ℕ) :
    M.fieldTotal side hL K W D (k+1) =
      (scale L K k:ℝ)^M.homogeneousDimension *
        ∑ i ∈ M.activeTiles side hL K W k, M.newRowMass side L K k i (D (k+1)) := by
  rw [fieldTotal,← M.sum_listFieldMass_new side hL K _ _ W k,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [M.listFieldMass_new,M.productTile_card,Nat.cast_pow]
  rfl

theorem fieldTotal_before (h : M.FactorRun side hL K W height P σ D) (k : ℕ) :
    M.fieldTotal side hL K W D k =
      (scale L K k:ℝ)^M.homogeneousDimension *
        ∑ i ∈ M.activeTiles side hL K W k, M.oldRowMass side hL K k i (D k) := by
  have hU₀ : ∀ i x, (D 0).U i x = 0 := by rw [h.initial]; exact fun _ _ => rfl
  have hV₀ : ∀ i z, (D 0).V i z = 0 := by rw [h.initial]; exact fun _ _ => rfl
  have he := M.sum_listFieldMass_old side hL K (fun n => (D n).U) (fun n => (D n).V)
    W hU₀ hV₀ (fun n i hi => by rw [(M.factorRun_off side hL K W h n i hi).1]; exact fun _ => rfl)
    (fun n i hi => by rw [(M.factorRun_off side hL K W h n i hi).2.1]; exact fun _ => rfl) k
  rw [fieldTotal,← he,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [M.listFieldMass_old,M.productTile_card,Nat.cast_pow]
  rfl

theorem factorCharges_sum (k : ℕ) :
    M.patchLevelCost side hL K W (M.factorCharges side hL K D P) k =
      M.patchLevelCost side hL K W (M.updateRank side L K P) k +
      M.patchLevelCost side hL K W (M.factorRho side hL K D) k +
      M.patchLevelCost side hL K W (fun n => (D (n+1)).cuts) k := by
  simp only [patchLevelCost,factorCharges,tileChangeCost,factorRho,Nat.cast_add,
    sum_add_distrib,mul_add]

theorem fieldTotal_step (h : M.FactorRun side hL K W height P σ D) {k : ℕ} (hk : k ≤ K) :
    M.fieldTotal side hL K W D (k+1) ≤ M.fieldTotal side hL K W D k -
      120*σ*M.patchLevelCost side hL K W (fun n => (D (n+1)).cuts) k +
      12*σ*M.patchLevelCost side hL K W (M.factorCharges side hL K D P) k := by
  have hs := sum_le_sum fun i hi => ((h.step k hk).active i hi).mass
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hs
  rw [M.fieldTotal_after,M.fieldTotal_before side hL K W D h]
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (scale L K k:ℝ)^M.homogeneousDimension)).trans_eq ?_
  dsimp only [patchLevelCost,factorCharges]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable {J : Type*} [Fintype J] (D : ℕ → M.FactorData J)

theorem tileDisagreement_eq_patchDisagreement (k : ℕ) (i : M.ProductTileIndex) :
    M.tileDisagreement side hL K k i (D k) (D (k+1)) =
      M.patchDisagreement side hL K (fun n => (D n).V) k i ((D (k+1)).chosen i) := rfl

/-- Restrict the row difference to one patch, where the old address is constant.
The column interval is already common to all the patches of the tile. -/
theorem factorChangeRanks [DecidableEq J] {height : J → ℕ} {P : ℕ → M.EntryKernel}
    {σ : ℝ} {k : ℕ} {i j : M.ProductTileIndex}
    (h : M.TileUpdate side hL K height P σ k i (D k) (D (k+1)))
    (hj : j ∈ M.patchIndices side hL K k i) :
    (Matrix.of (M.leftChange side (fun n => (D n).U) L K k i j) : Matrix M.IncidenceRow J ℂ).rank ≤
      3*M.tileChangeCost side hL K P k i (D k) (D (k+1)) ∧
    (Matrix.of (M.rightChange (fun n => (D n).V) L K k i j) : Matrix ℤ J ℂ).rank ≤
      3*M.tileChangeCost side hL K P k i (D k) (D (k+1)) := by
  refine M.patchExtensionRanks side L K k i j (fun n => (D n).U) (fun n => (D n).V)
    ?_ (h.rankV j hj)
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  let e : M.changeRows side L K k i j → M.productTileRows side (scale L K k) i :=
    fun x => ⟨x.val,(mem_inter.mp x.property).1⟩
  have ha (x : M.changeRows side L K k i j) : M.oldAddress side hL K k i (e x) = j :=
    ((M.mem_patchRows_iff side (truncationScale_pos hL K (k-1))
      (truncationScale_pos hL K k) hd i j hj x.val).mp x.property).2
  let A := M.tileListU side L K k i (D (k+1)) - M.oldListU side hL K k i (D k)
  have he : (Matrix.of (fun x : M.changeRows side L K k i j =>
      (D (k+1)).U i x.val - (D k).U j x.val) : Matrix _ J ℂ) = A.submatrix e id := by
    ext x l
    change (D (k+1)).U i x.val l - (D k).U j x.val l =
      (D (k+1)).U i x.val l - (D k).U (M.oldAddress side hL K k i (e x)) x.val l
    rw [ha]
  rw [he]
  exact (A.rank_submatrix_le e id).trans h.rankU

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Sum of the tile volumes times their integer costs. -/
def totalCharges (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (m : ℕ → M.ProductTileIndex → ℕ) :=
  ∑ n ∈ range (K+1), M.patchLevelCost side hL K W m n

theorem factorRun_budget (side : ProductTileSide) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
      ∀ (K : ℕ) (W : Finset M.MatrixEntry) {J : Type*} [Fintype J] [DecidableEq J]
        {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ B : ℝ} (D : ℕ → M.FactorData J),
      M.FactorRun side hL K W height P σ D → 0 < σ →
      M.totalCharges side hL K W (M.updateRank side L K P) ≤ B/σ^2 →
      M.totalCharges side hL K W (M.factorCharges side hL K D P) ≤ 2*B/σ^2 ∧
        ∀ n ≤ K+1, M.fieldTotal side hL K W D n ≤ 24*B/σ := by
  obtain ⟨C,hC,a,ha,L₀,hL₀,hsmall,hcost⟩ := M.rightDisagreementSum side
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl K W J _ _ height P σ B D h hσ hA
  let m := M.factorCharges side hL K D P
  have hrho : M.totalCharges side hL K W (M.factorRho side hL K D) ≤
      1/4 * M.totalCharges side hL K W m := by
    have hV : ∀ i z, (D 0).V i z = 0 := by rw [h.initial]; exact fun _ _ => rfl
    have hp := hcost hL K W (fun n => (D n).V) m (fun n => (D (n+1)).chosen) hV
      (fun k i hi => by rw [(M.factorRun_off side hL K W h k i hi).2.1]; exact fun _ => rfl)
      (fun k hk i hi => ((h.step k hk).active i hi).selected)
      (fun k hk i hi j hj => (M.factorChangeRanks side hL K D ((h.step k hk).active i hi) hj).2)
    exact hp.trans (mul_le_mul_of_nonneg_right (hsmall L hl)
      (sum_nonneg fun n _ => M.patchLevelCost_nonneg side hL K W m n))
  exact factorBudget hσ (M.patchLevelCost side hL K W (M.updateRank side L K P))
    (M.patchLevelCost side hL K W (M.factorRho side hL K D))
    (M.patchLevelCost side hL K W (fun n => (D (n+1)).cuts))
    (M.patchLevelCost side hL K W m) (M.fieldTotal side hL K W D)
    (M.fieldTotal_zero side hL K W D h) (M.fieldTotal_nonneg side hL K W D)
    (M.patchLevelCost_nonneg side hL K W _) (M.patchLevelCost_nonneg side hL K W m)
    (fun k _ => M.factorCharges_sum side hL K W D k)
    (fun _ hk => M.fieldTotal_step side hL K W D h (Nat.le_of_lt_succ hk)) hrho hA

theorem totalCharges_le (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (W : Finset M.MatrixEntry) (P : ℕ → M.EntryKernel)
    (h : ∀ k ≤ K, Summable (M.updateWeight side L K P k)) :
    M.totalCharges side hL K W (M.updateRank side L K P) ≤
      ∑ k ∈ range (K+1), ∑' i, M.updateWeight side L K P k i := by
  refine sum_le_sum fun k hk => ?_
  rw [patchLevelCost,mul_sum]
  refine le_trans ?_ ((h k (Nat.le_of_lt_succ (mem_range.mp hk))).sum_le_tsum
    (M.activeTiles side hL K W k) (fun i _ => M.updateWeight_nonneg side L K P k i))
  exact le_of_eq (sum_congr rfl fun i _ => by rw [updateWeight,M.productTile_card,Nat.cast_pow])

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def bandVolume (D : ℕ) :=
  M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension

/-- The band factors for one side, chosen without any reference to the test
functions or the translated test grids. The bound on each squared list
norm is 126σ. The cuts and the selected old patches are part of the data. -/
structure BandFactorization (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K D : ℕ)
    (F : M.EntryKernel) (σ : ℝ) where
  data : ℕ → M.FactorData (M.FactorSlot side hL K (M.matrixBox D))
  run : M.FactorRun side hL K (M.matrixBox D) (M.slotHeight side hL K (M.matrixBox D))
    (M.tileBand side hL K F σ) σ data
  rankBudget : M.totalCharges side hL K (M.matrixBox D)
    (M.factorCharges side hL K data (M.tileBand side hL K F σ)) ≤ (5/2)*M.bandVolume D / σ^2
  massBudget : ∀ n ≤ K+1, M.fieldTotal side hL K (M.matrixBox D) data n ≤ 30*M.bandVolume D/σ

theorem factorWithChanges_side (side : ProductTileSide) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
      ∀ {K D : ℕ}, scale L K 0 ≤ D → ∀ (F : M.EntryKernel),
      M.entrySupported (M.matrixBox D) F → (∀ p, ‖F p‖ ≤ 1) →
      ∀ {σ : ℝ}, 0 < σ → Nonempty (M.BandFactorization side hL K D F σ) := by
  obtain ⟨L₀,h₀,h⟩ := M.factorRun_budget side
  refine ⟨L₀,h₀,?_⟩
  intro L hL hl K D hD F hF hmax σ hσ
  obtain ⟨hp,hn,hs,ht⟩ := M.bandUpdateRank side hL hD F hF hmax hσ
  let P := M.tileBand side hL K F σ
  let W := M.matrixBox D
  obtain ⟨X,hX⟩ := M.factorRun_exists side hL K W P hσ.le hp
    (fun k _ => M.tileBand_active side hL K W hF σ (k+1)) (fun k _ => hn k)
  have hu := (M.totalCharges_le side hL K W P hs).trans ht
  obtain ⟨hr,hm⟩ := h hL hl K W X hX hσ (B := (5/4)*M.bandVolume D) hu
  refine ⟨X,hX,hr.trans_eq ?_,fun n hN => (hm n hN).trans_eq ?_⟩ <;> ring

theorem factorWithChanges :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
      ∀ (side : ProductTileSide) {K D : ℕ}, scale L K 0 ≤ D → ∀ (F : M.EntryKernel),
      M.entrySupported (M.matrixBox D) F → (∀ p, ‖F p‖ ≤ 1) →
      ∀ {σ : ℝ}, 0 < σ → Nonempty (M.BandFactorization side hL K D F σ) := by
  obtain ⟨P,hP,h₁⟩ := M.factorWithChanges_side .P
  obtain ⟨S,_,h₂⟩ := M.factorWithChanges_side .S
  refine ⟨max P S,hP.trans (le_max_left _ _),?_⟩
  intro L hL hl side
  cases side with
  | P => exact h₁ hL ((le_max_left _ _).trans hl)
  | S => exact h₂ hL ((le_max_right _ _).trans hl)

end NilpotentActions.GradedModel
end
