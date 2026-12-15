module

public import Nilpotent.Incidence.WindowBounds
public import Nilpotent.Matrix.FactorChanges

/-!
# Row samples
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {R J T : Type*} [Fintype R] [Fintype J] [DecidableEq J] [Fintype T]

theorem tileCountingNorm_rows (A : Matrix R J ℂ) (e : T ↪ R) :
    tileCountingNorm (A.submatrix e id) ≤ tileCountingNorm A := by
  let U := A.toEuclideanLin.toContinuousLinearMap
  let V := (A.submatrix e id).toEuclideanLin.toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound V (norm_nonneg U) fun x => ?_
  refine le_trans ?_ (U.le_opNorm x)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have he (t : T) : (V x) t = (U x) (e t) := by
    simp [V,U,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct]
  simp_rw [he]
  rw [← sum_map univ e (fun i => ‖U x i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [DecidableEq J] [Fintype T] in
theorem rank_restrictRows {X : Type*} (A : X → J → ℂ) (e : T → X) :
    (Matrix.of (fun t => A (e t)) : Matrix T J ℂ).rank ≤ (Matrix.of A : Matrix X J ℂ).rank :=
  (Matrix.of A : Matrix X J ℂ).rank_submatrix_le e id

theorem countingNorm_rows_bound {X : Type*} (f : X → J → ℂ) (S P : Finset X) (h : S ⊆ P) :
    tileCountingNorm (Matrix.of (fun x : S => f x.val)) ≤
      tileCountingNorm (Matrix.of (fun x : P => f x.val)) := by
  let e : S ↪ P := ⟨fun x => ⟨x.val,h x.property⟩,fun x y he => Subtype.ext (congrArg (fun z : P => z.val) he)⟩
  exact tileCountingNorm_rows (Matrix.of (fun x : P => f x.val)) e

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace NilpotentActions

theorem horizontalSign_norm (d t i : ℕ) : ‖sign d t i‖ = 1 := by
  simp [sign,norm_prod]

theorem horizontalSign_conj (d t i : ℕ) : conj (sign d t i) = sign d t i := by
  simp [sign]

variable {ν E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sampleMean (t : ℕ) (χ : ℕ → ℂ) (u : ℕ → E) : E :=
  (t:ℂ)⁻¹ • ∑ i ∈ range t, χ i • u i

/-- Physical counting on v, with the outer weight t² and the y probability 1/t. -/
def sampleEnergy (V : Finset ν) (t : ℕ) (χ : ℕ → ℂ) (u : ℕ × ν → ℕ → E) : ℝ :=
  (t:ℝ) * ∑ p ∈ range t ×ˢ V, ‖sampleMean t χ (u p)‖^2

theorem sampleEnergy_nonneg (V : Finset ν) (t : ℕ) (χ : ℕ → ℂ) (u : ℕ × ν → ℕ → E) :
    0 ≤ sampleEnergy V t χ u :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

def samplePairing (V : Finset ν) (d t : ℕ) (u v : ℕ × ν → ℕ → E) : ℂ :=
  (t:ℂ)⁻¹ * ∑ p ∈ range t ×ˢ V, sign 1 t p.1 *
    ∑ i ∈ range t, ∑ l ∈ range t, sign d t i * sign 1 t l * ⟪u p i,v p l⟫_ℂ

theorem samplePairing_eq (V : Finset ν) (d : ℕ) {t : ℕ} (ht : 0 < t)
    (u v : ℕ × ν → ℕ → E) :
    samplePairing V d t u v =
      (t:ℂ) * ∑ p ∈ range t ×ˢ V, sign 1 t p.1 *
        ⟪sampleMean t (sign d t) (u p),sampleMean t (sign 1 t) (v p)⟫_ℂ := by
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [samplePairing,sampleMean,inner_smul_left,inner_smul_right,
    map_inv₀,map_natCast,sum_inner,inner_sum,horizontalSign_conj,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  field_simp

theorem samplePairing_le (V : Finset ν) (d : ℕ) {t : ℕ} (ht : 0 < t)
    (u v : ℕ × ν → ℕ → E) :
    ‖samplePairing V d t u v‖ ≤
      Real.sqrt (sampleEnergy V t (sign d t) u)*Real.sqrt (sampleEnergy V t (sign 1 t) v) := by
  let a (p) := sampleMean t (sign d t) (u p)
  let b (p) := sampleMean t (sign 1 t) (v p)
  rw [samplePairing_eq V d ht,norm_mul,Complex.norm_natCast,sampleEnergy,sampleEnergy,
    Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _),
    mul_mul_mul_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt (range t ×ˢ V) (fun p => ‖a p‖) (fun p => ‖b p‖))
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul,horizontalSign_norm,one_mul]
  exact norm_inner_le_norm _ _

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem sum_child_blocks {E : Type*} [AddCommMonoid E] (L s : ℕ) (f : ℕ → E) :
    (∑ i ∈ range (L*s), f i) =
      ∑ b ∈ range L, ∑ i ∈ range s, f (b*s+i) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ L]

theorem horizontalSign_zero {d L : ℕ} (hd : 0 < d) (hL : 0 < L) (h : 2^d ∣ L) :
    ∑ i ∈ range L, sign d L i = 0 := by
  have he := gridSignMoment_cast hL d 0
  rw [((signMoments d).2 hL h).1 0 hd] at he
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simpa [hn,div_eq_zero_iff] using he.symm

theorem horizontalSign_child {d L s b i : ℕ} (h : 2^d ∣ L)
    (hb : b < L) (hi : i < s) : sign d (L*s) (b*s+i) = sign d L b := by
  have hL : 0 < L := by omega
  have hs : 0 < s := by omega
  have hhi : b*s+i < L*s := calc
    _ < (b+1)*s := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right s hb
  rw [← realDyadicSign_sample (Nat.mul_pos hL hs) hhi]
  apply realDyadicSign_constant_on_cell hL hb h
  push_cast
  have hL' : (0:ℝ) < L := by positivity
  have hs' : (0:ℝ) < s := by positivity
  constructor <;> field_simp
  · linarith [Nat.cast_nonneg (α := ℝ) i]
  · have : (i:ℝ) < s := by exact_mod_cast hi
    linarith

end NilpotentActions
end

noncomputable section
open Finset Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem normSqChange_projection (R : Submodule ℂ F) (x y : F) (h : x-y ∈ R) :
    |‖x‖^2-‖y‖^2| ≤ ‖R.starProjection x‖^2 + ‖R.starProjection y‖^2 := by
  have he : Rᗮ.starProjection x = Rᗮ.starProjection y := by
    rw [← sub_eq_zero,← map_sub,Submodule.starProjection_orthogonal',
      sub_apply,one_apply_eq_self,Submodule.starProjection_eq_self_iff.mpr h,sub_self]
  rw [R.norm_sq_eq_add_norm_sq_starProjection x,R.norm_sq_eq_add_norm_sq_starProjection y,
    he,add_sub_add_right_eq_sub]
  exact abs_sub_le_iff.mpr ⟨by linarith [sq_nonneg (‖R.starProjection y‖)],
    by linarith [sq_nonneg (‖R.starProjection x‖)]⟩

theorem projectedMass_le (R : Submodule ℂ F) (A : E →L[ℂ] F) :
    columnMass (R.starProjection.comp A) ≤ finrank ℂ R * ‖A‖^2 := by
  refine (columnMass_le_rank _).trans (mul_le_mul (Nat.cast_le.mpr
    ((factorRank_comp_left _ _).trans_eq (factorRank_starProjection R))) ?_
    (sq_nonneg _) (Nat.cast_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) ((R.starProjection.opNorm_comp_le A).trans
    (mul_le_of_le_one_left (norm_nonneg _) R.starProjection_norm_le)) _

theorem sum_normSqChange_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (A B : E →L[ℂ] F) :
    ∑ i, |‖A (b i)‖^2-‖B (b i)‖^2| ≤ factorRank (A-B) * (‖A‖^2 + ‖B‖^2) := by
  let R := (A-B).toLinearMap.range
  have he (i : ι) : A (b i) - B (b i) ∈ R := ⟨b i,rfl⟩
  refine (sum_le_sum fun i _ => normSqChange_projection R _ _ (he i)).trans ?_
  rw [sum_add_distrib,mul_add]
  have hA := projectedMass_le R A
  have hB := projectedMass_le R B
  rw [columnMass_basis b] at hA hB
  exact add_le_add hA hB

variable {R J : Type*} [Fintype R] [Fintype J] [DecidableEq R] [DecidableEq J]

def coeffEnergy (v : J → ℂ) : ℝ := ∑ j, ‖v j‖^2

theorem matrixRowVariation (A B : Matrix R J ℂ) :
    (∑ r, |coeffEnergy (A r)-coeffEnergy (B r)|) ≤
      (A-B).rank * (tileCountingNorm A ^ 2 + tileCountingNorm B ^ 2) := by
  let U := A.toEuclideanLin.toContinuousLinearMap
  let V := B.toEuclideanLin.toContinuousLinearMap
  have h := sum_normSqChange_le (EuclideanSpace.basisFun R ℂ) U.adjoint V.adjoint
  have hr : factorRank (U.adjoint - V.adjoint) = (A-B).rank := by
    rw [← map_sub]
    refine (LinearMap.finrank_range_adjoint (U-V).toLinearMap).trans ?_
    change finrank ℂ (A.toEuclideanLin-B.toEuclideanLin).range = _
    rw [← map_sub,Matrix.toEuclideanLin_eq_toLin_orthonormal,← Matrix.rank_eq_finrank_range_toLin]
  rw [hr,ContinuousLinearMap.adjoint.norm_map,ContinuousLinearMap.adjoint.norm_map] at h
  simpa only [coeffEnergy,rowEnergy_eq_adjoint,EuclideanSpace.basisFun_apply,tileCountingNorm,U,V] using h

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X J : Type*} [Fintype J] [DecidableEq J]

theorem patchRowVariation [DecidableEq X] (S P Q : Finset X) (f g : X → J → ℂ)
    (hP : S ⊆ P) (hQ : S ⊆ Q) {A B : ℝ}
    (hf : tileCountingNorm (Matrix.of (fun x : P => f x.val))^2 ≤ A)
    (hg : tileCountingNorm (Matrix.of (fun x : Q => g x.val))^2 ≤ B)
    {m : ℕ} (hr : (Matrix.of (fun x => if x ∈ S then f x - g x else 0) : Matrix X J ℂ).rank ≤ 3*m) :
    (∑ x ∈ S, |coeffEnergy (f x) - coeffEnergy (g x)|) ≤ 3*(m:ℝ)*(A+B) := by
  let U : Matrix S J ℂ := Matrix.of (fun x => f x.val)
  let V : Matrix S J ℂ := Matrix.of (fun x => g x.val)
  let H (x : X) := if x ∈ S then f x - g x else 0
  have he : U-V = Matrix.of (fun x : S => H x.val) := by
    ext x j
    simp [U,V,H]
  have hd : (U-V).rank ≤ 3*m := by
    rw [he]
    exact (rank_restrictRows H (fun x : S => x.val)).trans hr
  rw [← sum_attach S (fun x => |coeffEnergy (f x) - coeffEnergy (g x)|),← Finset.univ_eq_attach]
  have hA : tileCountingNorm U^2 ≤ A :=
    (pow_le_pow_left₀ (norm_nonneg _) (countingNorm_rows_bound f S P hP) 2).trans hf
  have hB : tileCountingNorm V^2 ≤ B :=
    (pow_le_pow_left₀ (norm_nonneg _) (countingNorm_rows_bound g S Q hQ) 2).trans hg
  exact (matrixRowVariation U V).trans (mul_le_mul (by exact_mod_cast hd) (add_le_add hA hB)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

theorem tileCountingNorm_of_listOp {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] [Nonempty X] (U : Matrix X J ℂ) {A : ℝ}
    (h : ‖listOp U‖^2 ≤ A) :
    tileCountingNorm U^2 ≤ Fintype.card X * A := by
  have hX : 0 < (Fintype.card X:ℝ) := by positivity
  rw [listOp,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hX.le,
    ← div_eq_inv_mul,div_le_iff₀ hX,mul_comm A] at h
  exact h

theorem variationScaleCost {L s t b m : ℕ} (ht : t ≤ L*s) {σ : ℝ} (hσ : 0 ≤ σ) :
    3*(m:ℝ)*((s:ℝ)^b*(126*σ) + (t:ℝ)^b*(126*σ)) ≤
      378*(1+(L:ℝ)^b)*σ*(s:ℝ)^b*m := by
  calc
    _ ≤ 3*(m:ℝ)*((s:ℝ)^b*(126*σ) + ((L:ℝ)*s)^b*(126*σ)) := by
      have h : (t:ℝ) ≤ (L:ℝ)*s := by exact_mod_cast ht
      gcongr
    _ = _ := by rw [mul_pow]; ring

theorem scale_prev_le {L K k : ℕ} (hL : 2 ≤ L) (hk : k ≤ K) :
    scale L K (k-1) ≤ L * scale L K k := by
  cases k with
  | zero => exact Nat.le_mul_of_pos_left _ (by omega)
  | succ k => exact (scale_succ_mul (L := L) (show k < K from hk)).le

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

theorem run_vertexNorm (h : M.FactorRun side hL K W height P σ D) (hσ : 0 ≤ σ)
    {n : ℕ} (hn : n ≤ K+1) (i : M.ProductTileIndex) :
    ‖listOp (M.tileListU side L K (n-1) i (D n))‖^2 ≤ 126*σ ∧
    ‖listOp (M.tileListV L K (n-1) i (D n))‖^2 ≤ 126*σ := by
  have hz (k : ℕ) (X : M.FactorData J) (hu : X.U i = 0) (hv : X.V i = 0) :
      ‖listOp (M.tileListU side L K k i X)‖^2 ≤ 126*σ ∧
      ‖listOp (M.tileListV L K k i X)‖^2 ≤ 126*σ := by
    have h₁ : M.tileListU side L K k i X = 0 := by ext; simp [tileListU,hu]
    have h₂ : M.tileListV L K k i X = 0 := by ext; simp [tileListV,hv]
    rw [h₁,h₂,listOp_zero,listOp_zero,norm_zero,norm_zero]
    constructor <;> norm_num <;> positivity
  cases n with
  | zero => rw [h.initial]; exact hz _ _ rfl rfl
  | succ n =>
    by_cases hi : i ∈ M.activeTiles side hL K W n
    · have ht := ((h.step n (by omega)).active i hi)
      exact ⟨ht.normU,ht.normV⟩
    · obtain ⟨hu,hv,_⟩ := M.factorRun_off side hL K W h n i hi
      exact hz n _ hu hv

theorem run_countingNorm (h : M.FactorRun side hL K W height P σ D) (hσ : 0 ≤ σ)
    {n : ℕ} (hn : n ≤ K+1) (i : M.ProductTileIndex) :
    let s := scale L K (n-1)
    tileCountingNorm (M.tileListU side L K (n-1) i (D n))^2 ≤
      (s:ℝ)^M.rowDimension*(126*σ) ∧
    tileCountingNorm (M.tileListV L K (n-1) i (D n))^2 ≤ (s:ℝ)*(126*σ) := by
  intro s
  have hs := truncationScale_pos hL K (n-1)
  let : Nonempty (M.productTileRows side s i : Type _) := M.productTileRows_nonempty side hs i
  let : Nonempty (tileInterval s i.col : Type _) := tileInterval_nonempty hs i.col
  obtain ⟨hu,hv⟩ := M.run_vertexNorm side hL K W D h hσ hn i
  constructor
  · simpa only [Fintype.card_coe,M.productTileRows_card,Nat.cast_pow,s] using
      tileCountingNorm_of_listOp _ hu
  · simpa only [Fintype.card_coe,tileInterval_card,s] using tileCountingNorm_of_listOp _ hv

def leftChangeSize (L K k : ℕ) (i j : M.ProductTileIndex) :=
  ∑ x ∈ M.changeRows side L K k i j,
    |coeffEnergy ((D (k+1)).U i x) - coeffEnergy ((D k).U j x)|

def rightChangeSize (L K k : ℕ) (i j : M.ProductTileIndex) :=
  ∑ z ∈ tileInterval (scale L K k) i.col,
    |coeffEnergy ((D (k+1)).V i z) - coeffEnergy ((D k).V j z)|

def rowChangeConstant (L : ℕ) : ℝ := 378*(1+(L:ℝ)^M.rowDimension) + 378*(1+(L:ℝ))

set_option maxHeartbeats 1200000 in
theorem variation_on_patch (h : M.FactorRun side hL K W height P σ D) (hσ : 0 ≤ σ)
    {k : ℕ} (hk : k ≤ K) {i j : M.ProductTileIndex}
    (hi : i ∈ M.activeTiles side hL K W k) (hj : j ∈ M.patchIndices side hL K k i) :
    let s := scale L K k
    let m := M.tileChangeCost side hL K P k i (D k) (D (k+1))
    (s:ℝ)*M.leftChangeSize side D L K k i j +
      ((M.changeRows side L K k i j).card:ℝ)*M.rightChangeSize D L K k i j ≤
      M.rowChangeConstant L * σ * (s:ℝ)^M.homogeneousDimension * m := by
  intro s m
  let t := scale L K (k-1)
  have ht : t ≤ L*s := scale_prev_le hL hk
  have hs : 0 < s := truncationScale_pos hL K k
  have ht' : 0 < t := truncationScale_pos hL K (k-1)
  have hd : s ∣ t := pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  have hcol := (M.patchColumns side ht' hd i j hj).1
  obtain ⟨hu,hv⟩ := M.run_countingNorm side hL K W D h hσ (n := k+1) (by omega) i
  obtain ⟨hu',hv'⟩ := M.run_countingNorm side hL K W D h hσ (n := k) (by omega) j
  obtain ⟨hr,hr'⟩ := M.factorChangeRanks side hL K D ((h.step k hk).active i hi) hj
  have h₁ : M.leftChangeSize side D L K k i j ≤
      378*(1+(L:ℝ)^M.rowDimension)*σ*(s:ℝ)^M.rowDimension*m := by
    have hsub₁ : M.changeRows side L K k i j ⊆ M.productTileRows side s i := inter_subset_left
    have hsub₂ : M.changeRows side L K k i j ⊆ M.productTileRows side t j := inter_subset_right
    exact (patchRowVariation (m := m) _ _ _ ((D (k+1)).U i) ((D k).U j)
      hsub₁ hsub₂ hu hu' hr).trans (variationScaleCost (m := m) (b := M.rowDimension) ht hσ)
  have h₂ : M.rightChangeSize D L K k i j ≤ 378*(1+(L:ℝ))*σ*(s:ℝ)*m := by
    refine (patchRowVariation (m := m) _ _ _ ((D (k+1)).V i) ((D k).V j) (Subset.refl _)
      hcol hv hv' hr').trans ?_
    simpa only [pow_one,s,t,Nat.add_sub_cancel] using variationScaleCost (b := 1) (m := m) ht hσ
  have hcard : ((M.changeRows side L K k i j).card:ℝ) ≤ (s:ℝ)^M.rowDimension := by
    have h : (M.changeRows side L K k i j).card ≤ s^M.rowDimension :=
      (card_le_card (show M.changeRows side L K k i j ⊆ M.productTileRows side s i from
        inter_subset_left)).trans_eq (M.productTileRows_card side s i)
    exact_mod_cast h
  have he : (s:ℝ)^M.homogeneousDimension = (s:ℝ)^M.rowDimension*s := by
    have hcard := M.productTile_card side s i
    rw [productTile,card_product,M.productTileRows_card,tileInterval_card] at hcard
    exact_mod_cast hcard.symm
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (mul_le_mul hcard h₂ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))).trans_eq ?_
  rw [he,rowChangeConstant]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

def rowVariation (k : ℕ) (p : M.MatrixEntry) : ℝ :=
  let i := M.levelAddress side hL K k p
  let j := M.levelAddress side hL K (k-1) p
  |coeffEnergy ((D (k+1)).U i p.1)-coeffEnergy ((D k).U j p.1)| +
  |coeffEnergy ((D (k+1)).V i p.2)-coeffEnergy ((D k).V j p.2)|

def patchVariation (L K k : ℕ) (i j : M.ProductTileIndex) : ℝ :=
  (scale L K k:ℝ)*M.leftChangeSize side D L K k i j +
    ((M.changeRows side L K k i j).card:ℝ)*M.rightChangeSize D L K k i j

theorem rowVariation_patch {k : ℕ} {i j : M.ProductTileIndex}
    (hj : j ∈ M.patchIndices side hL K k i) :
    (∑ r ∈ M.changeRows side L K k i j, ∑ z ∈ tileInterval (scale L K k) i.col,
      M.rowVariation side hL K D k (r,z)) = M.patchVariation side D L K k i j := by
  let u (r) := |coeffEnergy ((D (k+1)).U i r)-coeffEnergy ((D k).U j r)|
  let v (z) := |coeffEnergy ((D (k+1)).V i z)-coeffEnergy ((D k).V j z)|
  calc
    _ = ∑ r ∈ M.changeRows side L K k i j, ∑ z ∈ tileInterval (scale L K k) i.col,
        (u r + v z) := by
      refine sum_congr rfl fun r hr => sum_congr rfl fun z hz => ?_
      obtain ⟨ha,hb⟩ := (M.patch_membership side hL K hj (r,z)).mp ⟨hr,hz⟩
      rw [rowVariation,ha,hb]
    _ = _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,tileInterval_card,
        patchVariation,leftChangeSize,rightChangeSize,u,v,← mul_sum]

theorem rowVariation_tile (k : ℕ) (i : M.ProductTileIndex) :
    (∑ p ∈ M.productTile side (scale L K k) i, M.rowVariation side hL K D k p) =
      ∑ j ∈ M.patchIndices side hL K k i, M.patchVariation side D L K k i j := by
  have hd : scale L K k ∣ scale L K (k-1) :=
    pow_dvd_pow L (show K+1-k ≤ K+1-(k-1) by omega)
  obtain ⟨_,he,hdj⟩ := M.patchRows_partition side (truncationScale_pos hL K (k-1))
    (truncationScale_pos hL K k) hd i
  rw [productTile,sum_product,← he,sum_biUnion hdj]
  exact sum_congr rfl fun j hj => M.rowVariation_patch side hL K D hj

def variationConstant (L : ℕ) := M.patchCountBound * M.rowChangeConstant L

theorem rowVariation_total (k : ℕ) :
    (∑ p ∈ M.activePoints side hL K W (k+1), M.rowVariation side hL K D k p) =
    ∑ i ∈ M.activeTiles side hL K W k,
      ∑ j ∈ M.patchIndices side hL K k i, M.patchVariation side D L K k i j := by
  rw [M.activePoints_succ,sum_biUnion]
  · exact sum_congr rfl fun i _ => M.rowVariation_tile side hL K D k i
  · exact fun _ _ _ _ hij => M.productTile_disjoint side (truncationScale_pos hL K k) hij

theorem rowVariation_single (h : M.FactorRun side hL K W height P σ D) (hσ : 0 ≤ σ)
    {k : ℕ} (hk : k ≤ K) :
    (∑ p ∈ M.activePoints side hL K W (k+1), M.rowVariation side hL K D k p) ≤
      M.variationConstant L*σ*
        M.patchLevelCost side hL K W (M.factorCharges side hL K D P) k := by
  rw [M.rowVariation_total,patchLevelCost,← mul_assoc,mul_sum]
  refine sum_le_sum fun i hi => ?_
  let d₀ := M.factorCharges side hL K D P k i
  let T := M.rowChangeConstant L*σ*(scale L K k:ℝ)^M.homogeneousDimension*d₀
  have hT : 0 ≤ T := by unfold T rowChangeConstant; positivity
  refine (sum_le_sum (g := fun _ => T) fun j hj =>
    M.variation_on_patch side hL K W D h hσ hk hi hj).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (M.patchCountBound_le side hL K k i) hT).trans_eq ?_
  dsimp only [T,d₀,variationConstant]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

theorem factorRun_zero_at (h : M.FactorRun side hL K W height P σ D) {n : ℕ} {p : M.MatrixEntry}
    (hp : p ∉ M.activePoints side hL K W n) :
    let i := M.levelAddress side hL K (n-1) p
    (D n).U i p.1 = 0 ∧ (D n).V i p.2 = 0 := by
  cases n with
  | zero => rw [h.initial]; exact ⟨rfl,rfl⟩
  | succ k =>
    let i := M.levelAddress side hL K k p
    have hm : p ∈ M.productTile side (scale L K k) i :=
      (M.mem_productTile_iff_address side (truncationScale_pos hL K k) i p.1 p.2).mpr rfl
    obtain ⟨hu,hv,_⟩ := M.factorRun_off side hL K W h k i
      (fun hi => hp ((M.activePoints_iff side hL K W hm).mpr hi))
    exact ⟨congrFun hu p.1,congrFun hv p.2⟩

theorem rowVariation_off (h : M.FactorRun side hL K W height P σ D)
    (k : ℕ) (p : M.MatrixEntry) (hp : p ∉ M.activePoints side hL K W (k+1)) :
    M.rowVariation side hL K D k p = 0 := by
  have hp' : p ∉ M.activePoints side hL K W k :=
    fun he => hp (M.activePoints_mono side hL K W (Nat.le_succ _) he)
  obtain ⟨h₁,h₂⟩ := M.factorRun_zero_at side hL K W D h hp
  obtain ⟨h₃,h₄⟩ := M.factorRun_zero_at side hL K W D h hp'
  simp only [Nat.add_sub_cancel] at h₁ h₂
  simp [rowVariation,h₁,h₂,h₃,h₄]

theorem rowVariation_sum (h : M.FactorRun side hL K W height P σ D) (hσ : 0 ≤ σ) :
    (∑ k ∈ range (K+1), ∑' p, M.rowVariation side hL K D k p) ≤
      M.variationConstant L*σ*M.totalCharges side hL K W (M.factorCharges side hL K D P) := by
  rw [totalCharges,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [tsum_eq_sum (s := M.activePoints side hL K W (k+1))
    (M.rowVariation_off side hL K W D h k)]
  exact M.rowVariation_single side hL K W D h hσ (Nat.le_of_lt_succ (mem_range.mp hk))

theorem variationConstant_nonneg (L : ℕ) : 0 ≤ M.variationConstant L := by
  unfold variationConstant rowChangeConstant
  exact mul_nonneg M.patchCountBound_nonneg (by positivity)


/-- Summed variation of squared row norms, with state zero the zero lists. -/
theorem rowNormVariation {N : ℕ} {F : M.EntryKernel}
    (A : M.BandFactorization side hL K N F σ) (hσ : 0 < σ) :
    (∑ k ∈ range (K+1), ∑' p, M.rowVariation side hL K A.data k p) ≤
      (5/2)*M.variationConstant L*M.bandVolume N / σ := by
  refine (M.rowVariation_sum side hL K (M.matrixBox N) A.data A.run hσ.le).trans ?_
  refine (mul_le_mul_of_nonneg_left A.rankBudget
    (mul_nonneg (M.variationConstant_nonneg L) hσ.le)).trans_eq ?_
  field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def enlargedColumn (R s : ℕ) (i : ℤ) : Finset ℤ :=
  Ico (i*s-(R:ℤ)*s) ((i+1)*s+(R:ℤ)*s)

@[simp] theorem enlargedColumn_card (R s : ℕ) (i : ℤ) :
    (enlargedColumn R s i).card = (1+2*R)*s := by
  rw [enlargedColumn, Int.card_Ico,
    show (i+1)*(s:ℤ)+R*s-(i*s-R*s) = (↑((1+2*R)*s : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

theorem mem_enlargedColumn {s t : ℕ} {i z w : ℤ} {C : ℝ} (ht : t ≤ s)
    (hz : z ∈ tileInterval s i) (h : |(z:ℝ)-w| ≤ C*t) :
    w ∈ enlargedColumn ⌈C⌉₊ s i := by
  have hh : |(z:ℝ)-w| ≤ (⌈C⌉₊:ℝ)*s := h.trans (mul_le_mul (Nat.le_ceil _)
    (Nat.cast_le.mpr ht) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hi : |z-w| ≤ (⌈C⌉₊:ℤ)*s := by exact_mod_cast hh
  rw [abs_le] at hi
  rw [tileInterval,mem_Ico] at hz
  rw [enlargedColumn,mem_Ico]
  omega

theorem sumControl_add {α β : Type*} {S : Finset β} {f : β → α → ℝ} {B : β → ℝ}
    (h : ∀ i ∈ S, Summable (f i) ∧ (∑' a, f i a) ≤ B i) :
    Summable (fun a => ∑ i ∈ S, f i a) ∧
      (∑' a, ∑ i ∈ S, f i a) ≤ ∑ i ∈ S, B i := by
  have hs (i) (hi : i ∈ S) := (h i hi).1
  refine ⟨summable_sum hs,?_⟩
  rw [Summable.tsum_finsetSum hs]
  exact sum_le_sum fun i hi => (h i hi).2

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

/-- State n reads the factors after n updates, with both lists zero initially. -/
def rowEnergy (left : Bool) (n : ℕ) (p : M.MatrixEntry) : ℝ :=
  let i := M.levelAddress side hL K (n-1) p
  if left then coeffEnergy ((D n).U i p.1) else coeffEnergy ((D n).V i p.2)

theorem rowEnergy_nonneg (left : Bool) (n : ℕ) (p : M.MatrixEntry) :
    0 ≤ M.rowEnergy side hL K D left n p := by
  cases left <;> simp only [rowEnergy,Bool.false_eq_true,ite_false,ite_true] <;>
    exact sum_nonneg (fun _ _ => sq_nonneg _)

def runningRowMax (left : Bool) (p : M.MatrixEntry) : ℝ :=
  (range (K+2)).sup' (nonempty_range_iff.mpr (by omega))
    (fun n => M.rowEnergy side hL K D left n p)

theorem rowEnergy_le_running (left : Bool) {n : ℕ} (hn : n ≤ K+1) (p : M.MatrixEntry) :
    M.rowEnergy side hL K D left n p ≤ M.runningRowMax side hL K D left p :=
  le_sup' (fun n => M.rowEnergy side hL K D left n p) (mem_range.mpr (by omega : n < K+2))

theorem running_le_changes (h : M.FactorRun side hL K W height P σ D)
    (left : Bool) (p : M.MatrixEntry) :
    M.runningRowMax side hL K D left p ≤ ∑ k ∈ range (K+1), M.rowVariation side hL K D k p := by
  let f (n) := M.rowEnergy side hL K D left n p
  have h₀ : f 0 = 0 := by simp [f,rowEnergy,h.initial,emptyFactor,coeffEnergy]
  have hle (k : ℕ) : f (k+1) - f k ≤ M.rowVariation side hL K D k p := by
    cases left
    · simp only [f,rowEnergy,Bool.false_eq_true,ite_false,Nat.add_sub_cancel,rowVariation]
      exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · simp only [f,rowEnergy,ite_true,Nat.add_sub_cancel,rowVariation]
      exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  apply sup'_le
  intro n hn
  have hn' : n ≤ K+1 := Nat.le_of_lt_succ (mem_range.mp hn)
  calc
    f n = ∑ k ∈ range n, (f (k+1) - f k) := by rw [sum_range_sub,h₀,sub_zero]
    _ ≤ ∑ k ∈ range n, M.rowVariation side hL K D k p := sum_le_sum fun k _ => hle k
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn') fun k _ _ =>
      add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem runningRowMax_bound {N : ℕ} {F : M.EntryKernel}
    (A : M.BandFactorization side hL K N F σ) (hσ : 0 < σ) (left : Bool) :
    Summable (M.runningRowMax side hL K A.data left) ∧
      (∑' p, M.runningRowMax side hL K A.data left p) ≤
        (5/2)*M.variationConstant L*M.bandVolume N / σ := by
  have hs (k : ℕ) (_ : k ∈ range (K+1)) :
      Summable (M.rowVariation side hL K A.data k) :=
    summable_of_ne_finset_zero (M.rowVariation_off side hL K (M.matrixBox N) A.data A.run k)
  have hdom := M.running_le_changes side hL K (M.matrixBox N) A.data A.run left
  have h₀ (p) : 0 ≤ M.runningRowMax side hL K A.data left p :=
    (M.rowEnergy_nonneg side hL K A.data left 0 p).trans
      (M.rowEnergy_le_running side hL K A.data left (Nat.zero_le _) p)
  have hm := summable_sum hs
  have h := Summable.of_nonneg_of_le h₀ hdom hm
  refine ⟨h,(h.tsum_le_tsum hdom hm).trans ?_⟩
  rw [Summable.tsum_finsetSum hs]
  exact M.rowNormVariation side hL K A hσ

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

/-- An earlier change at scale s can be seen by any finer sample within
distance Cs of its column. Here p.2 is the center of sampling. -/
def sampledChange (R k : ℕ) (i j : M.ProductTileIndex) (p : M.MatrixEntry) : ℝ :=
  if p.1 ∈ M.changeRows side L K k i j ∧ p.2 ∈ enlargedColumn R (scale L K k) i.col
  then |coeffEnergy ((D (k+1)).U i p.1) - coeffEnergy ((D k).U j p.1)| else 0

theorem sampledChange_nonneg (R k : ℕ) (i j : M.ProductTileIndex) (p : M.MatrixEntry) :
    0 ≤ M.sampledChange side (L := L) K D R k i j p := by
  unfold sampledChange
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem sampledChange_sum (R k : ℕ) (i j : M.ProductTileIndex) :
    Summable (M.sampledChange side (L := L) K D R k i j) ∧
      (∑' p, M.sampledChange side (L := L) K D R k i j p) ≤
        (1+2*(R:ℝ)) * M.patchVariation side D L K k i j := by
  let S := M.changeRows side L K k i j
  let T := enlargedColumn R (scale L K k) i.col
  have hz (p : M.MatrixEntry) (hp : p ∉ S ×ˢ T) :
      M.sampledChange side (L := L) K D R k i j p = 0 :=
    ite_eq_right (fun h => hp (mem_product.mpr h))
  refine ⟨summable_of_ne_finset_zero hz,?_⟩
  rw [tsum_eq_sum hz,sum_product]
  calc
    _ = ∑ r ∈ S, ∑ _z ∈ T,
        |coeffEnergy ((D (k+1)).U i r) - coeffEnergy ((D k).U j r)| := by
      refine sum_congr rfl fun r hr => sum_congr rfl fun z hz => ?_
      exact ite_eq_left ⟨hr,hz⟩
    _ = (1+2*(R:ℝ))*((scale L K k:ℝ)*M.leftChangeSize side D L K k i j) := by
      simp only [sum_const,nsmul_eq_mul,T,enlargedColumn_card,← mul_sum,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_assoc,leftChangeSize,S]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => abs_nonneg _))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

def sampledLayer (R k : ℕ) (p : M.MatrixEntry) : ℝ :=
  ∑ i ∈ M.activeTiles side hL K W k, ∑ j ∈ M.patchIndices side hL K k i,
    M.sampledChange side (L := L) K D R k i j p

def sampledEnvelope (R : ℕ) (p : M.MatrixEntry) : ℝ :=
  ∑ k ∈ range (K+1), M.sampledLayer side hL K W D R k p

theorem sampledLayer_nonneg (R k : ℕ) (p : M.MatrixEntry) :
    0 ≤ M.sampledLayer side hL K W D R k p :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => M.sampledChange_nonneg side K D R k i j p

theorem sampledLayer_sum (h : M.FactorRun side hL K W height P σ D) (R k : ℕ) :
    Summable (M.sampledLayer side hL K W D R k) ∧
      (∑' p, M.sampledLayer side hL K W D R k p) ≤
        (1+2*(R:ℝ)) * ∑' p, M.rowVariation side hL K D k p := by
  rw [tsum_eq_sum (M.rowVariation_off side hL K W D h k),M.rowVariation_total]
  simp only [mul_sum]
  unfold sampledLayer
  apply sumControl_add
  intro i _
  exact sumControl_add fun j _ => M.sampledChange_sum side K D R k i j

theorem sampledEnvelope_sum (h : M.FactorRun side hL K W height P σ D) (R : ℕ) :
    Summable (M.sampledEnvelope side hL K W D R) ∧
      (∑' p, M.sampledEnvelope side hL K W D R p) ≤
        (1+2*(R:ℝ)) * ∑ k ∈ range (K+1), ∑' p, M.rowVariation side hL K D k p := by
  rw [mul_sum]
  exact sumControl_add fun k _ => M.sampledLayer_sum side hL K W D h R k

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

theorem sample_le_envelope (h : M.FactorRun side hL K W height P σ D)
    {C : ℝ} {n : ℕ} (hn : n ≤ K) {z : ℤ} (p : M.MatrixEntry)
    (hz : |(z:ℝ)-p.2| ≤ C*scale L K n) :
    M.rowEnergy side hL K D true (n+1) (p.1,z) ≤ M.sampledEnvelope side hL K W D ⌈C⌉₊ p := by
  let f (a : ℕ) (i : M.ProductTileIndex) (q : M.MatrixEntry) := coeffEnergy ((D a).U i q.1)
  have h₀ : ∀ i q, f 0 i q = 0 := by simp [f,h.initial,emptyFactor,coeffEnergy]
  have hf (k : ℕ) (i : M.ProductTileIndex) (hi : i ∉ M.activeTiles side hL K W k)
      (q : M.MatrixEntry) : f (k+1) i q = 0 := by
    simp [f,(M.factorRun_off side hL K W h k i hi).1,coeffEnergy]
  change M.readList side hL K f (n+1) (p.1,z) ≤ _
  rw [M.listPatchExpansion_aux side hL K W f h₀ hf]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun k =>
    M.sampledLayer side hL K W D ⌈C⌉₊ k p) (range_mono (Nat.succ_le_succ hn))
    (fun k _ _ => M.sampledLayer_nonneg side hL K W D ⌈C⌉₊ k p))
  refine sum_le_sum fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs : scale L K n ≤ scale L K k :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by omega : K+1-n ≤ K+1-k)
  unfold sampledLayer
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  next hm =>
    unfold sampledChange
    rw [ite_eq_left (And.intro hm.1 (mem_enlargedColumn hs hm.2 hz))]
    exact le_abs_self _
  next => exact M.sampledChange_nonneg side K D ⌈C⌉₊ k i j p

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ) (W : Finset M.MatrixEntry)
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {height : J → ℕ} {P : ℕ → M.EntryKernel} {σ : ℝ} (D : ℕ → M.FactorData J)

/-- At fixed row (x,u), replace the y variable by the center -x-y. -/
def samplingCenter : M.MatrixEntry ≃ M.MatrixEntry where
  toFun p := (p.1,-p.1.1-p.2)
  invFun p := (p.1,-p.1.1-p.2)
  left_inv p := by simp
  right_inv p := by simp

def sampleValues (C : ℝ) (p : M.MatrixEntry) : Set ℝ :=
  insert 0 {a | ∃ n ≤ K, ∃ z : ℤ, |(z:ℝ)+p.1.1+p.2| ≤ C*scale L K n ∧
    a = M.rowEnergy side hL K D true (n+1) (p.1,z)}

def displacedRowMax (C : ℝ) (p : M.MatrixEntry) : ℝ :=
  sSup (M.sampleValues side hL K D C p)

theorem sampleValues_bound (h : M.FactorRun side hL K W height P σ D) (C : ℝ)
    (p : M.MatrixEntry) :
    M.sampledEnvelope side hL K W D ⌈C⌉₊ (M.samplingCenter p) ∈
      upperBounds (M.sampleValues side hL K D C p) := by
  rintro a (rfl|⟨n,hn,z,hz,rfl⟩)
  · exact sum_nonneg fun k _ => M.sampledLayer_nonneg side hL K W D _ k _
  · apply M.sample_le_envelope side hL K W D h hn (z := z) (M.samplingCenter p)
    change |(z:ℝ)-↑(-p.1.1-p.2)| ≤ _
    push_cast
    rwa [show (z:ℝ)-(-↑p.1.1-↑p.2) = (z:ℝ)+p.1.1+p.2 by ring]

theorem rowEnergy_le_displaced (h : M.FactorRun side hL K W height P σ D)
    {C : ℝ} (p : M.MatrixEntry) {n : ℕ} (hn : n ≤ K) {z : ℤ}
    (hz : |(z:ℝ)+p.1.1+p.2| ≤ C*scale L K n) :
    M.rowEnergy side hL K D true (n+1) (p.1,z) ≤ M.displacedRowMax side hL K D C p := by
  refine le_csSup ⟨_,M.sampleValues_bound side hL K W D h C p⟩ ?_
  exact Set.mem_insert_of_mem _ ⟨n,hn,z,hz,rfl⟩

theorem displacedRowMax_bound {N : ℕ} {F : M.EntryKernel}
    (A : M.BandFactorization side hL K N F σ) (hσ : 0 < σ) (C : ℝ) :
    Summable (M.displacedRowMax side hL K A.data C) ∧
      (∑' p, M.displacedRowMax side hL K A.data C p) ≤
        (1+2*(⌈C⌉₊:ℝ))*((5/2)*M.variationConstant L*M.bandVolume N / σ) := by
  let W := M.matrixBox N
  let g := M.sampledEnvelope side hL K W A.data ⌈C⌉₊
  have h := M.sampleValues_bound side hL K W A.data A.run C
  have h₀ (p) : 0 ≤ M.displacedRowMax side hL K A.data C p :=
    le_csSup ⟨_,h p⟩ (Set.mem_insert _ _)
  have hp (p) : M.displacedRowMax side hL K A.data C p ≤ g (M.samplingCenter p) :=
    csSup_le ⟨0,Set.mem_insert _ _⟩ (h p)
  obtain ⟨hs,hb⟩ := M.sampledEnvelope_sum side hL K W A.data A.run ⌈C⌉₊
  have he := hs.comp_injective M.samplingCenter.injective
  have hm := Summable.of_nonneg_of_le h₀ hp he
  refine ⟨hm,(hm.tsum_le_tsum hp he).trans ?_⟩
  rw [M.samplingCenter.tsum_eq g]
  exact hb.trans (mul_le_mul_of_nonneg_left (M.rowNormVariation side hL K A hσ) (by positivity))

/-- The maximal estimate for the rows (ord:rowlemma). The list at scale
sₖ is the state after k+1 updates. The scale and the displaced column may
both be chosen separately at each point. -/
theorem sampledRowMax {N : ℕ} {F : M.EntryKernel}
    (A : M.BandFactorization side hL K N F σ) (hσ : 0 < σ) (C : ℝ) :
    let B := (5/2)*M.variationConstant L*M.bandVolume N / σ
    (∀ left, Summable (M.runningRowMax side hL K A.data left) ∧
      (∑' p, M.runningRowMax side hL K A.data left p) ≤ B) ∧
    Summable (M.displacedRowMax side hL K A.data C) ∧
      (∑' p, M.displacedRowMax side hL K A.data C p) ≤ (1+2*(⌈C⌉₊:ℝ))*B :=
  ⟨M.runningRowMax_bound side hL K A hσ, M.displacedRowMax_bound side hL K A hσ C⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace NilpotentActions

abbrev ReferenceList (ν : Type) (J : Type*) := ℤ → ℤ → ν → J → ℂ

variable {ν : Type} {J : Type*} [Fintype J] (w : ℤ → ℤ → ν → ν)
variable (a : Origins) (F S : Kernel ν) (U V : ReferenceList ν J)

/-- Hold y,v fixed. The two inputs to the inner averages depend only on x
and z, respectively. The function w sends (x,y,v) to κ(x,y)⁻¹v. -/
def referenceX (p : ℕ × ν) (i : ℕ) : EuclideanSpace ℂ J :=
  let x := a.1 + i
  let y := a.2.1 + p.1
  let u := w x y p.2
  conj (F x y u) • WithLp.toLp 2 (U x a.2.2 u)

def referenceZ (p : ℕ × ν) (l : ℕ) : EuclideanSpace ℂ J :=
  let y := a.2.1 + p.1
  let z := a.2.2 + l
  S y z p.2 • WithLp.toLp 2 (V a.1 z (w a.1 y p.2))

theorem reference_inner (p : ℕ × ν) (i l : ℕ) :
    let x := a.1 + i
    let y := a.2.1 + p.1
    let z := a.2.2 + l
    let u := w x y p.2
    ⟪referenceX w a F U p i, referenceZ w a S V p l⟫_ℂ =
      (∑ b, star (U x a.2.2 u b) * V a.1 z (w a.1 y p.2) b) * F x y u * S y z p.2 := by
  simp only [referenceX,referenceZ,inner_smul_left,inner_smul_right,starRingEnd_self_apply,
    PiLp.inner_apply,RCLike.inner_apply']
  simp only [starRingEnd_apply]
  ring

def referenceForm (W : Finset ν) (d t : ℕ) : ℂ :=
  (t:ℂ)⁻¹ * ∑ j ∈ range t, ∑ v ∈ W, ∑ i ∈ range t, ∑ l ∈ range t,
    let x := a.1 + i
    let y := a.2.1 + j
    let z := a.2.2 + l
    let u := w x y v
    (∑ b, star (U x a.2.2 u b) * V a.1 z (w a.1 y v) b) * F x y u * S y z v *
      sign d t i * sign 1 t j * sign 1 t l

theorem referenceForm_eq (W : Finset ν) (d t : ℕ) :
    referenceForm w a F S U V W d t =
      samplePairing W d t (referenceX w a F U) (referenceZ w a S V) := by
  rw [referenceForm,samplePairing,sum_product]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  simp only [reference_inner]
  ring

theorem referenceForm_le (W : Finset ν) (d : ℕ) {t : ℕ} (ht : 0 < t) :
    ‖referenceForm w a F S U V W d t‖ ≤
      Real.sqrt (sampleEnergy W t (sign d t) (referenceX w a F U)) *
      Real.sqrt (sampleEnergy W t (sign 1 t) (referenceZ w a S V)) := by
  rw [referenceForm_eq]
  exact samplePairing_le W d ht _ _

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

abbrev TestPair := ℕ × ℤ × ℤ
def xPair (p : Triple) : TestPair := (p.1,p.2.1,p.2.2.1)
def zPair (p : Triple) : TestPair := (p.1,p.2.2.1,p.2.2.2)

def xTriple (q : ℕ → ℤ) (p : TestPair) : Triple :=
  (p.1,p.2.1,p.2.2,q p.1 - p.2.1 - p.2.2)
def zTriple (q : ℕ → ℤ) (p : TestPair) : Triple :=
  (p.1,q p.1 - p.2.1 - p.2.2,p.2.1,p.2.2)

def InTestFamily (q : ℕ → ℤ) (p : Triple) : Prop :=
  p.2.1 + p.2.2.1 + p.2.2.2 = q p.1

theorem xTriple_xPair {q : ℕ → ℤ} {p : Triple} (hp : InTestFamily q p) :
    xTriple q (xPair p) = p := by
  rcases p with ⟨k,i,j,l⟩
  simp only [InTestFamily] at hp
  simp only [xTriple,xPair,Prod.mk.injEq,true_and]
  omega

theorem zTriple_zPair {q : ℕ → ℤ} {p : Triple} (hp : InTestFamily q p) :
    zTriple q (zPair p) = p := by
  rcases p with ⟨k,i,j,l⟩
  simp only [InTestFamily] at hp
  simp only [zTriple,zPair,Prod.mk.injEq,true_and,and_true]
  omega

theorem testPairSum (R : Finset Triple) {q : ℕ → ℤ} (hq : ∀ p ∈ R, InTestFamily q p)
    (f : Triple → ℝ) :
    (∑ p ∈ R.image xPair, f (xTriple q p)) = ∑ p ∈ R, f p ∧
    (∑ p ∈ R.image zPair, f (zTriple q p)) = ∑ p ∈ R, f p := by
  have hx : Set.LeftInvOn (xTriple q) xPair (R : Set Triple) :=
    fun p hp => xTriple_xPair (hq p hp)
  have hz : Set.LeftInvOn (zTriple q) zPair (R : Set Triple) :=
    fun p hp => zTriple_zPair (hq p hp)
  rw [sum_image hx.injOn,sum_image hz.injOn]
  exact ⟨sum_congr rfl fun p hp => congrArg f (hx hp),
    sum_congr rfl fun p hp => congrArg f (hz hp)⟩

variable {ν : Type} {J : Type*} [Fintype J] (w : ℤ → ℤ → ν → ν)
variable (γ : Origins) (L K d : ℕ) (W : Finset ν) (F S : ℕ → Kernel ν)
variable (U V : ℕ → ReferenceList ν J)

def referenceXEnergy (signed : Bool) (p : Triple) : ℝ :=
  let t := scale L K p.1
  sampleEnergy W t (if signed then sign d t else fun _ => 1)
    (referenceX w (grid γ t p) (F p.1) (U p.1))

def referenceZEnergy (signed : Bool) (p : Triple) : ℝ :=
  let t := scale L K p.1
  sampleEnergy W t (if signed then sign 1 t else fun _ => 1)
    (referenceZ w (grid γ t p) (S p.1) (V p.1))

def referenceTest (p : Triple) : ℂ :=
  let t := scale L K p.1
  referenceForm w (grid γ t p) (F p.1) (S p.1) (U p.1) (V p.1) W d t

/-- Each (I,J) and each (J,K) occurs once. The index sum q may vary
from level to level and the intervals need not nest. -/
theorem separateSamples (hL : 0 < L) (R : Finset Triple) {q : ℕ → ℤ}
    (hq : ∀ p ∈ R, InTestFamily q p) :
    (∑ p ∈ R, ‖referenceTest w γ L K d W F S U V p‖) ≤
      Real.sqrt (∑ p ∈ R.image xPair, referenceXEnergy w γ L K d W F U true (xTriple q p)) *
      Real.sqrt (∑ p ∈ R.image zPair, referenceZEnergy w γ L K W S V true (zTriple q p)) := by
  let A := referenceXEnergy w γ L K d W F U true
  let B := referenceZEnergy w γ L K W S V true
  have hA (p) : 0 ≤ A p := sampleEnergy_nonneg _ _ _ _
  have hB (p) : 0 ≤ B p := sampleEnergy_nonneg _ _ _ _
  rw [(testPairSum R hq A).1,(testPairSum R hq B).2]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le R hA hB)
  refine sum_le_sum fun p _ => ?_
  exact referenceForm_le w _ _ _ _ _ W d (pow_pos hL _)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
variable {J : Type*} [Fintype J] (D : ℕ → M.FactorData J)

def referenceU (k : ℕ) : ReferenceList (M.Vertical (R := ℤ)) J :=
  fun x z u => (D (k+1)).U (M.levelAddress side hL K k ((x,u),z)) (x,u)

def referenceV (k : ℕ) : ReferenceList (M.Vertical (R := ℤ)) J :=
  fun x z u => (D (k+1)).V (M.levelAddress side hL K k ((x,u),z)) z

def referenceShift (x y : ℤ) (v : M.Vertical (R := ℤ)) :=
  (M.verticalShift (x,y)).symm v

theorem referenceShift_apply (x y : ℤ) (v : M.Vertical (R := ℤ)) :
    M.referenceShift x y v = (M.rowSwitchFactor (x,y))⁻¹ * v := rfl

variable {N : ℕ} {P : M.EntryKernel} {σ : ℝ}

theorem bandFactorization_reference (A : M.BandFactorization side hL K N P σ)
    {k : ℕ} (hk : k ≤ K) (x z : ℤ) (u : M.Vertical (R := ℤ)) :
    star (M.tileBand side hL K P σ (k+1) ((x,u),z)) =
      ∑ j, star (M.referenceU side hL K A.data k x z u j) *
        M.referenceV side hL K A.data k x z u j := by
  rw [(A.run.ready (k+1) (Nat.succ_le_succ hk)).1 ((x,u),z)]
  simp only [factorValue,referenceU,referenceV,Nat.add_sub_cancel,star_sum,star_mul,star_star]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- The bound on the form after substituting the first band's two
reference rows. No hypothesis on the test kernel F is needed here. -/
theorem separateSamples_band (A : M.BandFactorization .P hL K N P σ)
    (γ : Origins) (W : Finset (M.Vertical (R := ℤ)))
    (F S : ℕ → Kernel (M.Vertical (R := ℤ)))
    (R : Finset Triple) {q : ℕ → ℤ} (hq : ∀ p ∈ R, InTestFamily q p) :
    let U := M.referenceU .P hL K A.data
    let V := M.referenceV .P hL K A.data
    (∑ p ∈ R, ‖referenceTest M.referenceShift γ L K d W F S U V p‖) ≤
      Real.sqrt (∑ p ∈ R.image xPair,
        referenceXEnergy M.referenceShift γ L K d W F U true (xTriple q p)) *
      Real.sqrt (∑ p ∈ R.image zPair,
        referenceZEnergy M.referenceShift γ L K W S V true (zTriple q p)) :=
  separateSamples M.referenceShift γ L K d W F S _ _ (by omega) R hq

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def simpleMean (t : ℕ) (f : ℕ → E) := sampleMean t (fun _ => 1) f

theorem simpleMean_mul {L : ℕ} (hL : 0 < L) (m : ℕ → E) :
    (L:ℂ) • simpleMean L m = ∑ i ∈ range L, m i := by
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [simpleMean,sampleMean,one_smul,smul_inv_smul₀ h]

theorem sampleMean_bound {L : ℕ} (hL : 0 < L) (m : ℕ → E)
    (χ : ℕ → ℂ) (hχ : ∀ i, ‖χ i‖ = 1) :
    (L:ℝ)*‖sampleMean L χ m‖^2 ≤ ∑ i ∈ range L, ‖m i‖^2 := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  have hs : ‖∑ i ∈ range L, χ i • m i‖ ≤ ∑ i ∈ range L, ‖m i‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by rw [norm_smul,hχ,one_mul])
  have hb := (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    (sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i => ‖m i‖))
  rw [card_range] at hb
  rw [sampleMean,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
  field_simp
  exact hb

theorem simpleMean_variance {L : ℕ} (hL : 0 < L) (m : ℕ → E) :
    (∑ i ∈ range L, ‖m i - simpleMean L m‖^2) =
      (∑ i ∈ range L, ‖m i‖^2) - (L:ℝ)*‖simpleMean L m‖^2 := by
  let a := simpleMean L m
  have he : (∑ i ∈ range L, (⟪m i, a⟫_ℂ).re) = (L:ℝ)*‖a‖^2 := by
    rw [← Complex.re_sum,← sum_inner,← simpleMean_mul hL m,inner_smul_left,map_natCast]
    simp [a,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  simp_rw [norm_sub_sq (𝕜 := ℂ)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  change _ - 2*(∑ i ∈ range L, (⟪m i,a⟫_ℂ).re) + _ = _
  rw [he]
  unfold a
  ring

theorem signedMean_variance {L : ℕ} (hL : 0 < L) (m : ℕ → E)
    (χ : ℕ → ℂ) (hχ : ∀ i, ‖χ i‖ = 1) (hz : ∑ i ∈ range L, χ i = 0) :
    (L:ℝ)*‖sampleMean L χ m‖^2 ≤
      (∑ i ∈ range L, ‖m i‖^2) - (L:ℝ)*‖simpleMean L m‖^2 := by
  have he : sampleMean L χ (fun i => m i - simpleMean L m) = sampleMean L χ m := by
    simp only [sampleMean,smul_sub,sum_sub_distrib,← sum_smul,hz,zero_smul,sub_zero]
  rw [← he,← simpleMean_variance hL m]
  exact sampleMean_bound hL _ χ hχ

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def meanOnChild (s : ℕ) (f : ℕ → E) (b : ℕ) : E :=
  simpleMean s (fun i => f (b*s+i))

theorem sampleMean_child {L s : ℕ} (f : ℕ → E) (χ ψ : ℕ → ℂ)
    (h : ∀ b < L, ∀ i < s, χ (b*s+i) = ψ b) :
    sampleMean (L*s) χ f = sampleMean L ψ (meanOnChild s f) := by
  simp only [sampleMean,meanOnChild,simpleMean,one_smul,Nat.cast_mul,mul_inv]
  rw [sum_child_blocks, mul_smul,smul_sum (s := range L) (r := (s:ℂ)⁻¹)]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [smul_comm (ψ b),smul_sum (s := range s) (r := ψ b)]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h b (mem_range.mp hb) i (mem_range.mp hi)]

theorem signedChildVariance {d L s : ℕ} (hL : 0 < L) (hd : 0 < d) (h : 2^d ∣ L)
    (f : ℕ → E) :
    (L:ℝ)*‖sampleMean (L*s) (sign d (L*s)) f‖^2 ≤
      (∑ i ∈ range L, ‖meanOnChild s f i‖^2) - (L:ℝ)*‖simpleMean (L*s) f‖^2 := by
  rw [sampleMean_child f _ (sign d L) (fun _ hb _ hi => horizontalSign_child h hb hi),
    simpleMean,sampleMean_child f _ (fun _ => 1) (fun _ _ _ _ => rfl)]
  exact signedMean_variance hL _ _ (horizontalSign_norm d L) (horizontalSign_zero hd hL h)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ν E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Restrict the data on the parent to the two children with offsets a
in the y interval and b in the interval of the inner mean. -/
def frozenPair (s a b : ℕ) (u : ℕ × ν → ℕ → E) (p : ℕ × ν) (i : ℕ) :=
  u (a*s+p.1,p.2) (b*s+i)

def frozenPairEnergy (W : Finset ν) (L s : ℕ) (u : ℕ × ν → ℕ → E) : ℝ :=
  ∑ a ∈ range L, ∑ b ∈ range L, sampleEnergy W s (fun _ => 1) (frozenPair s a b u)

theorem frozenPairEnergy_eq (W : Finset ν) (L s : ℕ) (u : ℕ × ν → ℕ → E) :
    frozenPairEnergy W L s u =
      (s:ℝ) * ∑ p ∈ range (L*s) ×ˢ W, ∑ b ∈ range L, ‖meanOnChild s (u p) b‖^2 := by
  simp only [frozenPairEnergy,sampleEnergy,← mul_sum,sum_product]
  rw [sum_child_blocks]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  rfl

theorem frozenPairVariance (W : Finset ν) {d L s : ℕ} (hL : 0 < L)
    (hd : 0 < d) (h : 2^d ∣ L) (u : ℕ × ν → ℕ → E) :
    sampleEnergy W (L*s) (sign d (L*s)) u ≤
      frozenPairEnergy W L s u - sampleEnergy W (L*s) (fun _ => 1) u := by
  rw [frozenPairEnergy_eq,sampleEnergy,sampleEnergy,Nat.cast_mul,mul_comm (L:ℝ) (s:ℝ),
    mul_assoc,mul_assoc,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun p _ => signedChildVariance hL hd h (u p)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem scale_final_step {L K k : ℕ} (hk : k ≤ K) :
    scale L K k = L * scale L K (k+1) := by
  unfold scale
  rw [show K + 1 - k = K + 1 - (k + 1) + 1 by omega,pow_succ']

theorem frozenTelescope (K : ℕ) (A B G : ℕ → ℝ) (h₀ : 0 ≤ A 0)
    (h : ∀ k ≤ K, G k ≤ B k - A k) :
    (∑ k ∈ range (K+1), G k) ≤ B K + ∑ k ∈ range K, |B k - A (k+1)| := by
  refine (sum_le_sum fun k hk => h k (Nat.le_of_lt_succ (mem_range.mp hk))).trans ?_
  calc
    _ = B K - A 0 + ∑ k ∈ range K, (B k - A (k+1)) := by
      rw [sum_sub_distrib,sum_range_succ B,sum_range_succ' A,sum_sub_distrib]
      ring
    _ ≤ _ := add_le_add (sub_le_self _ h₀) (sum_le_sum fun _ _ => le_abs_self _)

variable {ν E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (W : Finset ν) (L K : ℕ) (P : ℕ → Finset ι) (u : ℕ → ι → ℕ × ν → ℕ → E)

def pairLevelEnergy (d k : ℕ) : ℝ :=
  ∑ p ∈ P k, sampleEnergy W (scale L K k) (sign d (scale L K k)) (u k p)

def frozenLevelEnergy (k : ℕ) : ℝ :=
  ∑ p ∈ P k, frozenPairEnergy W L (scale L K (k+1)) (u k p)

theorem pairLevelEnergy_zero (k : ℕ) :
    pairLevelEnergy W L K P u 0 k =
      ∑ p ∈ P k, sampleEnergy W (scale L K k) (fun _ => 1) (u k p) := by
  have he (t : ℕ) : sign 0 t = fun _ => 1 := by funext i; simp [sign]
  rw [pairLevelEnergy,he]

theorem frozenLevelVariance {d k : ℕ} (hL : 0 < L) (hd : 0 < d) (h : 2^d ∣ L)
    (hk : k ≤ K) :
    pairLevelEnergy W L K P u d k ≤ frozenLevelEnergy W L K P u k -
      pairLevelEnergy W L K P u 0 k := by
  rw [pairLevelEnergy_zero,pairLevelEnergy,frozenLevelEnergy,
    scale_final_step hk,← sum_sub_distrib]
  exact sum_le_sum fun i _ => frozenPairVariance W hL hd h (u k i)

/-- The frozen value indexed by k is evaluated on the children of the
level-k pairs. At k = K these are singletons, including when K = 0. -/
theorem frozenVariance {d : ℕ} (hL : 0 < L) (hd : 0 < d) (h : 2^d ∣ L) :
    (∑ k ∈ range (K+1), pairLevelEnergy W L K P u d k) ≤
      (∑ p ∈ P K, frozenPairEnergy W L 1 (u K p)) +
      ∑ k ∈ range K, |frozenLevelEnergy W L K P u k - pairLevelEnergy W L K P u 0 (k+1)| := by
  have ht : frozenLevelEnergy W L K P u K =
      ∑ p ∈ P K, frozenPairEnergy W L 1 (u K p) := by simp [frozenLevelEnergy,scale]
  rw [← ht]
  exact frozenTelescope K _ _ _ (sum_nonneg fun _ _ => sampleEnergy_nonneg _ _ _ _)
    fun _ hk => frozenLevelVariance W L K P u hL hd h hk

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ν : Type} {J : Type*} [Fintype J]
variable (w : ℤ → ℤ → ν → ν) (γ : Origins) (L K d : ℕ) (q : ℕ → ℤ)

/-- The x mean moves both x and y, keeping the old left endpoint c of K. -/
theorem frozenPair_X (s a b : ℕ) (p : Origins) (F : Kernel ν) (U : ReferenceList ν J) :
    frozenPair s a b (referenceX w p F U) =
      referenceX w (p.1+↑(b*s),p.2.1+↑(a*s),p.2.2) F U := by
  funext r i
  simp [frozenPair,referenceX,add_assoc]

/-- The z mean moves both y and z, keeping the old left endpoint of I. -/
theorem frozenPair_Z (s a b : ℕ) (p : Origins) (S : Kernel ν) (V : ReferenceList ν J) :
    frozenPair s a b (referenceZ w p S V) =
      referenceZ w (p.1,p.2.1+↑(a*s),p.2.2+↑(b*s)) S V := by
  funext r i
  simp [frozenPair,referenceZ,add_assoc]

variable (W : Finset ν) (F S : ℕ → Kernel ν) (U V : ℕ → ReferenceList ν J)

def xPairData (k : ℕ) (p : ℤ × ℤ) :=
  referenceX w (grid γ (scale L K k) (xTriple q (k,p))) (F k) (U k)

def zPairData (k : ℕ) (p : ℤ × ℤ) :=
  referenceZ w (grid γ (scale L K k) (zTriple q (k,p))) (S k) (V k)

theorem frozenVariance_X (hL : 0 < L) (hd : 0 < d) (h : 2^d ∣ L)
    (P : ℕ → Finset (ℤ × ℤ)) :
    let u := xPairData w γ L K q F U
    (∑ k ∈ range (K+1), ∑ p ∈ P k,
      referenceXEnergy w γ L K d W F U true (xTriple q (k,p))) ≤
      (∑ p ∈ P K, frozenPairEnergy W L 1 (u K p)) +
      ∑ k ∈ range K, |frozenLevelEnergy W L K P u k -
        ∑ p ∈ P (k+1), referenceXEnergy w γ L K d W F U false (xTriple q (k+1,p))| := by
  intro u
  have he := frozenVariance W L K P u hL hd h
  simp_rw [pairLevelEnergy_zero] at he
  exact he

theorem frozenVariance_Z (hL : 0 < L) (h : 2 ∣ L)
    (P : ℕ → Finset (ℤ × ℤ)) :
    let u := zPairData w γ L K q S V
    (∑ k ∈ range (K+1), ∑ p ∈ P k,
      referenceZEnergy w γ L K W S V true (zTriple q (k,p))) ≤
      (∑ p ∈ P K, frozenPairEnergy W L 1 (u K p)) +
      ∑ k ∈ range K, |frozenLevelEnergy W L K P u k -
        ∑ p ∈ P (k+1), referenceZEnergy w γ L K W S V false (zTriple q (k+1,p))| := by
  intro u
  have he := frozenVariance W L K P u hL (by decide : 0 < 1) (by simpa using h)
  simp_rw [pairLevelEnergy_zero] at he
  exact he

end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def sampleBase (a b : ℤ) : M.Point ℤ := M.xAxis a * M.yAxis b

def sampleAnchor (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) : M.Point ℤ :=
  (M.verticalLatticeDilate t m).val * M.sampleBase a b

def sampleWindow (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) : Finset M.IncidenceRow :=
  (Ico (0:ℤ) t ×ˢ M.verticalGridBox t).map
    (M.recenterRowsY (M.sampleAnchor t a b m)).symm.toEmbedding

theorem sampleAnchor_horizontal (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) :
    (M.horizontalHom (M.sampleAnchor t a b m)).toAdd = (a,b) := by
  rw [sampleAnchor,map_mul,(M.verticalLatticeDilate t m).property,one_mul]
  simp [sampleBase,map_mul]

theorem mem_sampleWindow (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) (r : M.IncidenceRow) :
    r ∈ M.sampleWindow t a b m ↔
      r.1-b ∈ Ico (0:ℤ) t ∧
      (M.recenterRowsY (M.sampleAnchor t a b m) r).2 ∈ M.verticalGridBox t := by
  rw [sampleWindow,mem_map_equiv,Equiv.symm_symm,mem_product]
  have hr : (M.recenterRowsY (M.sampleAnchor t a b m) r).1 = r.1-b := by
    change r.1 - (M.horizontalHom (M.sampleAnchor t a b m)).toAdd.2 = _
    rw [M.sampleAnchor_horizontal]
  rw [hr]

theorem sampleWindow_partition {t : ℕ} (ht : 0 < t) (a b : ℤ) (r : M.IncidenceRow)
    (hr : r.1-b ∈ Ico (0:ℤ) t) : ∃! m, r ∈ M.sampleWindow t a b m := by
  have he (m : M.Vertical (R := ℤ)) :
      r ∈ M.sampleWindow t a b m ↔
        (M.recenterRowsY (M.sampleBase a b) r).2 ∈ M.translatedVerticalGridBox t m := by
    rw [M.mem_sampleWindow,and_iff_right hr,M.mem_translatedVerticalGridBox]
    change (M.tileRecenter .S ((M.verticalLatticeDilate t m).val*M.sampleBase a b) r).2 ∈ _ ↔ _
    rw [M.tileRecenter_vertical]
    rfl
  simp_rw [he]
  exact M.verticalGridBox_partition ht _

theorem sampleWindow_card (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) :
    (M.sampleWindow t a b m).card = t^M.rowDimension := by
  rw [← M.productTileRows_card .S t ⟨0,0,m⟩,sampleWindow,productTileRows,card_map,card_map]

def sampleMap : ℤ × M.IncidenceRow ≃ M.Point ℤ :=
  (Equiv.prodAssoc _ _ _).symm.trans M.rowXY

def sampleChart (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) : Finset (M.Point ℤ) :=
  ((Ico a (a+t)) ×ˢ M.sampleWindow t a b m).map M.sampleMap.toEmbedding

theorem sampleChart_card (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) :
    (M.sampleChart t a b m).card = t^M.homogeneousDimension := by
  rw [← M.productTile_card .S t ⟨0,0,m⟩,sampleChart,card_map,card_product,M.sampleWindow_card,
    Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,productTile,card_product,
    M.productTileRows_card,tileInterval_card,mul_comm]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem sampleGridBox_subset {t : ℕ} (ht : 0 < t) {v : M.Vertical (R := ℤ)}
    (hv : v ∈ M.verticalGridBox t) : v ∈ M.integerVerticalBox t := by
  apply (M.mem_integerVerticalBox t v).mpr
  intro j
  have hj := (M.mem_verticalGridBox ht v).mp hv j
  rw [abs_of_nonneg hj.1]
  exact hj.2.le

theorem sampleAxis_bound {t : ℕ} {x : ℤ} (hx : x ∈ Ico (0:ℤ) t) :
    |(x:ℝ)| ≤ (t:ℝ) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  exact_mod_cast (show |x| ≤ (t:ℤ) by rw [abs_of_nonneg h₁]; exact h₂.le)

theorem sampleXY_bound [M.AxisLaws] {t : ℕ} (ht : 0 < t) {x y : ℤ}
    {v : M.Vertical (R := ℤ)} (hx : x ∈ Ico (0:ℤ) t) (hy : y ∈ Ico (0:ℤ) t)
    (hv : v ∈ M.verticalGridBox t) :
    M.latticeGauge (M.rowXY ((x,y),v)) ≤ M.productTileRadius*t := by
  have hc := zero_le_one.trans M.one_le_gaugeConstant
  have hb := M.latticeGauge_mul (M.xAxis x) (M.yAxis y)
  rw [M.latticeGauge_coordinateAxis _ M.xWeight,M.latticeGauge_coordinateAxis _ M.yWeight] at hb
  have hh : |(x:ℝ)|+|(y:ℝ)| ≤ 3*t := by
    linarith [sampleAxis_bound hx,sampleAxis_bound hy,Nat.cast_nonneg (α := ℝ) t]
  have hu := M.latticeGauge_le_of_verticalBox (M.sampleGridBox_subset ht hv)
  refine (M.latticeGauge_mul (M.xAxis x*M.yAxis y) v.val).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hh hc)) hu) hc).trans_eq ?_
  unfold productTileRadius
  ring

variable [M.AxisLaws]

theorem sampleWindow_recenter {t : ℕ} {a b x : ℤ} {m : M.Vertical (R := ℤ)}
    {r : M.IncidenceRow} :
    M.sampleMap (x,r) * (M.sampleAnchor t a b m)⁻¹ =
      M.rowXY ((x-a,r.1-b),(M.recenterRowsY (M.sampleAnchor t a b m) r).2) := by
  have h := M.rowXY_recenter (M.sampleAnchor t a b m) x r.1 r.2
  rw [M.sampleAnchor_horizontal] at h
  exact h.symm

theorem sampleChart_radius {t : ℕ} (ht : 0 < t) {a b : ℤ} {m : M.Vertical (R := ℤ)}
    {g : M.Point ℤ} (hg : g ∈ M.sampleChart t a b m) :
    M.gaugeDist (M.latticeReal g) (M.latticeReal (M.sampleAnchor t a b m)) ≤
      M.productTileRadius*t := by
  obtain ⟨⟨x,r⟩,hp,rfl⟩ := mem_map.mp hg
  obtain ⟨hx,hr⟩ := mem_product.mp hp
  obtain ⟨hy,hv⟩ := (M.mem_sampleWindow _ _ _ _ r).mp hr
  have hx' : x-a ∈ Ico (0:ℤ) t := by rw [mem_Ico] at hx ⊢; omega
  rw [M.gaugeDist_latticeReal,Equiv.toEmbedding_apply,M.sampleWindow_recenter]
  exact M.sampleXY_bound ht hx' hy hv

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def sampleWidth : ℕ :=
  ⌈M.gaugeConstant * (2*M.gaugeConstant + M.productTileRadius)⌉₊

def sampleRectangle (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) : Finset M.IncidenceRow :=
  (Ico (0:ℤ) t ×ˢ M.integerVerticalBox (M.sampleWidth*t)).map
    (M.recenterRowsX (M.sampleAnchor t a b m)).symm.toEmbedding

theorem mem_sampleRectangle (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) (r : M.IncidenceRow) :
    r ∈ M.sampleRectangle t a b m ↔
      r.1-a ∈ Ico (0:ℤ) t ∧
      (M.recenterRowsX (M.sampleAnchor t a b m) r).2 ∈ M.integerVerticalBox (M.sampleWidth*t) := by
  rw [sampleRectangle,mem_map_equiv,Equiv.symm_symm,mem_product]
  have hr : (M.recenterRowsX (M.sampleAnchor t a b m) r).1 = r.1-a := by
    change r.1 - (M.horizontalHom (M.sampleAnchor t a b m)).toAdd.1 = _
    rw [M.sampleAnchor_horizontal]
  rw [hr]

theorem sampleGauge_inv (g : M.Point ℤ) : M.latticeGauge g⁻¹ = M.latticeGauge g := by
  change M.gauge (M.coefficientHom (Int.castRingHom ℝ) g⁻¹) = _
  rw [map_inv,M.gauge_inv]
  rfl

variable [M.AxisLaws]

theorem sampleVertical_bound {t : ℕ} {x y : ℤ} {u : M.Vertical (R := ℤ)}
    (hx : x ∈ Ico (0:ℤ) t) (hy : y ∈ Ico (0:ℤ) t)
    (hg : M.latticeGauge (M.rowYX ((x,y),u)) ≤ M.productTileRadius*t) :
    u ∈ M.integerVerticalBox (M.sampleWidth*t) := by
  have hc := zero_le_one.trans M.one_le_gaugeConstant
  have hb := M.latticeGauge_mul (M.yAxis y) (M.xAxis x)
  rw [M.latticeGauge_coordinateAxis _ M.yWeight,M.latticeGauge_coordinateAxis _ M.xWeight] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (sampleAxis_bound hy) (sampleAxis_bound hx)) hc)
  have he := M.latticeGauge_mul (M.yAxis y*M.xAxis x)⁻¹ (M.yAxis y*M.xAxis x*u.val)
  rw [inv_mul_cancel_left,M.sampleGauge_inv] at he
  apply M.mem_verticalBox_of_latticeGauge_le
  rw [Nat.cast_mul,sampleWidth]
  refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add hh hg) hc).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

theorem sampleWindow_left {t : ℕ} (ht : 0 < t) {a b x y : ℤ} {m v : M.Vertical (R := ℤ)}
    (hx : x ∈ Ico a (a+t)) (hr : (y,v) ∈ M.sampleWindow t a b m) :
    (x,(M.verticalShift (x,y)).symm v) ∈ M.sampleRectangle t a b m := by
  let u := (M.verticalShift (x,y)).symm v
  have he : M.rowYX ((x,y),u) = M.sampleMap (x,(y,v)) := by
    rw [← M.rowXY_verticalShift]
    unfold u
    rw [Equiv.apply_symm_apply]
    rfl
  have hp : M.rowYX ((x,y),u) ∈ M.sampleChart t a b m := by
    rw [he]
    exact mem_map.mpr ⟨(x,(y,v)),mem_product.mpr ⟨hx,hr⟩,rfl⟩
  have hg := M.sampleChart_radius ht hp
  rw [M.gaugeDist_latticeReal,← M.rowYX_recenter,M.sampleAnchor_horizontal] at hg
  have hx' : x-a ∈ Ico (0:ℤ) t := by rw [mem_Ico] at hx ⊢; omega
  have hy : y-b ∈ Ico (0:ℤ) t := ((M.mem_sampleWindow t a b m _).mp hr).1
  exact (M.mem_sampleRectangle _ _ _ _ _).mpr ⟨hx',M.sampleVertical_bound hx' hy hg⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def sampleBaseRadius (C : ℕ) : ℝ :=
  M.gaugeConstant*(M.gaugeConstant*(4*C) + (M.sampleWidth:ℝ) + 1)

def sampleBallRadius (C : ℕ) : ℝ :=
  1 + M.gaugeConstant*(4*C + M.sampleBaseRadius C)

theorem sampleBaseRadius_nonneg (C : ℕ) : 0 ≤ M.sampleBaseRadius C := by
  unfold sampleBaseRadius
  positivity [M.one_le_gaugeConstant]

theorem sampleBaseRadius_lt (C : ℕ) : M.sampleBaseRadius C < M.sampleBallRadius C := by
  have h := M.sampleBaseRadius_nonneg C
  have hn : 0 ≤ (4:ℝ)*C := by positivity
  unfold sampleBallRadius
  have hu := le_mul_of_one_le_left (add_nonneg hn h) M.one_le_gaugeConstant
  linarith only [hn,hu]

theorem sample_horiz {t C : ℕ} {x y a b : ℤ} (hx : |x-a| ≤ (C:ℤ)*t)
    (hy : |y-b| ≤ 3*((C:ℤ)*t)) :
    |((x-a:ℤ):ℝ)| + |((y-b:ℤ):ℝ)| ≤ 4*(C:ℝ)*t := by
  exact_mod_cast (show |x-a|+|y-b| ≤ 4*(C:ℤ)*t by rw [mul_assoc]; omega)

theorem sampleGauge_bound {t C : ℕ} {g h u : M.Point ℤ}
    (hh : M.latticeGauge g + M.latticeGauge h ≤ 4*(C:ℝ)*t)
    (hu : M.latticeGauge u ≤ ((M.sampleWidth:ℝ)+1)*t) :
    M.latticeGauge (g*h*u) ≤ M.sampleBaseRadius C*t := by
  have hc := zero_le_one.trans M.one_le_gaugeConstant
  have hb := (M.latticeGauge_mul g h).trans (mul_le_mul_of_nonneg_left hh hc)
  refine (M.latticeGauge_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hb hu) hc).trans_eq ?_)
  unfold sampleBaseRadius
  ring

theorem sample_offset_le {t C : ℕ} (hC : 1 ≤ C) {u : ℤ} (hu : u ∈ Ico (0:ℤ) t) :
    |u| ≤ (C:ℤ)*t := by
  have ht : (t:ℤ) ≤ (C:ℤ)*t :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hC)
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
  rw [abs_of_nonneg h₁]
  exact h₂.le.trans ht

variable [M.AxisLaws]

theorem sampleRectangle_eval {t C : ℕ} (hC : 1 ≤ C) {a b c z : ℤ}
    {m : M.Vertical (R := ℤ)} {r : M.IncidenceRow}
    (h : |a+b+c| ≤ (C:ℤ)*t) (hr : r ∈ M.sampleRectangle t a b m)
    (hz : |z-c| ≤ (C:ℤ)*t) :
    M.gaugeDist (M.matrixPoint .P (r,z)) (M.latticeReal (M.sampleAnchor t a b m)) ≤
      M.sampleBaseRadius C*t := by
  obtain ⟨hx,hu⟩ := (M.mem_sampleRectangle t a b m _).mp hr
  have hx' := sample_offset_le hC hx
  have hy : |-r.1-z-b| ≤ 3*((C:ℤ)*t) := by
    rw [abs_le] at hx' hz h ⊢
    omega
  rw [matrixPoint,M.gaugeDist_latticeReal]
  change M.latticeGauge (M.rowYX ((r.1,-r.1-z),r.2) * _) ≤ _
  rw [← M.rowYX_recenter,M.sampleAnchor_horizontal]
  refine M.sampleGauge_bound (g := M.yAxis (-r.1-z-b)) (h := M.xAxis (r.1-a))
    (u := (M.recenterRowsX (M.sampleAnchor t a b m) r).2.val) ?_ ?_
  · rw [M.latticeGauge_coordinateAxis _ M.yWeight,M.latticeGauge_coordinateAxis _ M.xWeight,
      add_comm]
    exact sample_horiz hx' hy
  · refine (M.latticeGauge_le_of_verticalBox hu).trans ?_
    rw [Nat.cast_mul]
    gcongr
    linarith

theorem sampleWindow_eval {t C : ℕ} (ht : 0 < t) (hC : 1 ≤ C) {a b x : ℤ}
    {m : M.Vertical (R := ℤ)} {r : M.IncidenceRow} (hr : r ∈ M.sampleWindow t a b m)
    (hx : |x-a| ≤ 3*((C:ℤ)*t)) :
    M.gaugeDist (M.latticeReal (M.sampleMap (x,r))) (M.latticeReal (M.sampleAnchor t a b m)) ≤
      M.sampleBaseRadius C*t := by
  obtain ⟨hy,hv⟩ := (M.mem_sampleWindow t a b m _).mp hr
  rw [M.gaugeDist_latticeReal,M.sampleWindow_recenter]
  refine M.sampleGauge_bound (g := M.xAxis (x-a)) (h := M.yAxis (r.1-b))
    (u := (M.recenterRowsY (M.sampleAnchor t a b m) r).2.val) ?_ ?_
  · rw [M.latticeGauge_coordinateAxis _ M.xWeight,M.latticeGauge_coordinateAxis _ M.yWeight,
      add_comm]
    exact sample_horiz (sample_offset_le hC hy) hx
  · refine (M.latticeGauge_le_of_verticalBox (M.sampleGridBox_subset ht hv)).trans ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable [M.AxisLaws]

theorem sample_eval_shift (x z : ℤ) (r : M.IncidenceRow) :
    M.productTilePoint .P ((x,(M.verticalShift (x,r.1)).symm r.2),z) =
      M.yAxis (-x-r.1-z) * M.sampleMap (x,r) := by
  let u := (M.verticalShift (x,r.1)).symm r.2
  have he : M.sampleMap (x,r) = M.rowYX ((x,r.1),u) := by
    rw [← M.rowXY_verticalShift]
    unfold u
    rw [Equiv.apply_symm_apply]
    rfl
  rw [he]
  change M.yAxis (-x-z)*M.xAxis x*u.val = M.yAxis (-x-r.1-z)*(M.yAxis r.1*M.xAxis x*u.val)
  rw [← mul_assoc,← mul_assoc,← M.yAxis_add,show -x-r.1-z+r.1 = -x-z by ring]

theorem sampleWindow_S {t C : ℕ} (ht : 0 < t) (hC : 1 ≤ C) {a b c z : ℤ}
    {m : M.Vertical (R := ℤ)} {r : M.IncidenceRow}
    (h : |a+b+c| ≤ (C:ℤ)*t) (hr : r ∈ M.sampleWindow t a b m)
    (hz : |z-c| ≤ (C:ℤ)*t) :
    M.gaugeDist (M.matrixPoint .S (r,z)) (M.latticeReal (M.sampleAnchor t a b m)) ≤
      M.sampleBaseRadius C*t := by
  have hy := sample_offset_le hC ((M.mem_sampleWindow t a b m _).mp hr).1
  have hx : |-r.1-z-a| ≤ 3*((C:ℤ)*t) := by
    rw [abs_le] at hy hz h ⊢
    omega
  exact M.sampleWindow_eval ht hC hr hx

theorem sampleWindow_P {t C : ℕ} (ht : 0 < t) (hC : 1 ≤ C) {a b c x z : ℤ}
    {m : M.Vertical (R := ℤ)} {r : M.IncidenceRow}
    (h : |a+b+c| ≤ (C:ℤ)*t) (hr : r ∈ M.sampleWindow t a b m)
    (hx : |x-a| ≤ (C:ℤ)*t) (hz : |z-c| ≤ (C:ℤ)*t) :
    M.gaugeDist (M.matrixPoint .P ((x,(M.verticalShift (x,r.1)).symm r.2),z))
        (M.latticeReal (M.sampleAnchor t a b m)) < M.sampleBallRadius C*t := by
  have hy := sample_offset_le hC ((M.mem_sampleWindow t a b m _).mp hr).1
  have hs : |-x-r.1-z| ≤ 4*(C:ℤ)*t := by
    rw [mul_assoc]
    rw [abs_le] at hx hy hz h ⊢
    omega
  have hc := zero_le_one.trans M.one_le_gaugeConstant
  have he := M.sampleWindow_eval ht hC hr (x := x)
    (hx.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  rw [M.gaugeDist_latticeReal] at he
  rw [matrixPoint,M.gaugeDist_latticeReal,M.sample_eval_shift,mul_assoc]
  refine (M.latticeGauge_mul _ _).trans_lt ?_
  rw [M.latticeGauge_coordinateAxis _ M.yWeight]
  have hs' : |((-x-r.1-z:ℤ):ℝ)| ≤ 4*(C:ℝ)*t := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_left (add_le_add hs' he) hc).trans_lt ?_
  unfold sampleBallRadius
  have : (0:ℝ) < t := by exact_mod_cast ht
  linarith only [this]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable (t : ℕ) (γ : ℤ × ℤ)

def sampleGrid (i : M.OriginChartIndex) :=
  M.sampleChart t (γ.1+i.1.1*t) (γ.2+i.1.2*t) i.2

def sampleGridAnchor (i : M.OriginChartIndex) :=
  M.sampleAnchor t (γ.1+i.1.1*t) (γ.2+i.1.2*t) i.2

theorem mem_sampleGrid (x : ℤ) (r : M.IncidenceRow) (i : M.OriginChartIndex) :
    M.sampleMap (x,r) ∈ M.sampleGrid t γ i ↔
      x-γ.1 ∈ tileInterval t i.1.1 ∧
      r ∈ M.sampleWindow t (γ.1+i.1.1*t) (γ.2+i.1.2*t) i.2 := by
  rw [sampleGrid,sampleChart,mem_map_equiv,Equiv.symm_apply_apply,mem_product]
  refine and_congr ?_ Iff.rfl
  simp only [mem_Ico,tileInterval,add_mul,one_mul]
  omega

theorem sampleGrid_partition {t : ℕ} (ht : 0 < t) (g : M.Point ℤ) :
    ∃! i, g ∈ M.sampleGrid t γ i := by
  obtain ⟨⟨x,r⟩,rfl⟩ := M.sampleMap.surjective g
  let u := (x-γ.1)/(t:ℤ)
  let v := (r.1-γ.2)/(t:ℤ)
  have hx : x-γ.1 ∈ tileInterval t u := (mem_tileInterval_iff ht _ _).mpr rfl
  have hy (j : ℤ) : r.1-(γ.2+j*t) ∈ Ico (0:ℤ) t ↔ v = j := by
    rw [← sub_sub,tileInterval_offset,mem_tileInterval_iff ht]
  obtain ⟨m,hm,hu⟩ := M.sampleWindow_partition ht (γ.1+u*t) (γ.2+v*t) r ((hy v).mpr rfl)
  refine ⟨((u,v),m),(M.mem_sampleGrid t γ x r _).mpr ⟨hx,hm⟩,?_⟩
  rintro ⟨⟨i,j⟩,n⟩ hn
  obtain ⟨hi,hj⟩ := (M.mem_sampleGrid t γ x r _).mp hn
  have hi' : u = i := (mem_tileInterval_iff ht _ _).mp hi
  have hj' : v = j := (hy j).mp ((M.mem_sampleWindow _ _ _ _ _).mp hj).1
  subst i j
  rw [hu n hj]

theorem sampleGrid_disjoint {t : ℕ} (ht : 0 < t) {i j : M.OriginChartIndex}
    (hne : i ≠ j) : Disjoint (M.sampleGrid t γ i) (M.sampleGrid t γ j) :=
  disjoint_left.mpr fun g hi hj => hne ((M.sampleGrid_partition γ ht g).unique hi hj)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable [M.AxisLaws]

def sampleOverlap (A : ℝ) :=
  M.matrixBallConstant (M.gaugeConstant*(M.productTileRadius + A))

theorem sampleGrid_overlap {t : ℕ} (ht : 0 < t) (γ : ℤ × ℤ) {A : ℝ} (hA : 0 ≤ A)
    (g : M.Point ℝ) (S : Finset M.OriginChartIndex)
    (hs : ∀ i ∈ S, M.gaugeDist (M.latticeReal (M.sampleGridAnchor t γ i)) g ≤ A*t) :
    (S.card:ℝ) ≤ M.sampleOverlap A := by
  let R := M.gaugeConstant*(M.productTileRadius + A)
  let W := S.biUnion (M.sampleGrid t γ)
  have hc := zero_le_one.trans M.one_le_gaugeConstant
  have hR : 0 ≤ R := mul_nonneg hc (add_nonneg M.productTileRadius_nonneg hA)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hw (p) (hp : p ∈ W) : M.gaugeDist (M.latticeReal p) g ≤ R*t := by
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    refine (M.gaugeDist_triangle _ (M.latticeReal (M.sampleGridAnchor t γ i)) _).trans ?_
    rw [show R*(t:ℝ) = M.gaugeConstant*(M.productTileRadius*t + A*t) by unfold R; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (M.sampleChart_radius ht hp) (hs i hi)) hc

  have hu := M.matrixWindow_card .P ht' hR g
    (W.map (M.productTilePoint .P).symm.toEmbedding) (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      rw [matrixPoint,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
      exact hw q hq)
  have hd : Set.PairwiseDisjoint (↑S : Set M.OriginChartIndex) (M.sampleGrid t γ) :=
    fun _ _ _ _ hij => M.sampleGrid_disjoint γ ht hij
  rw [card_map,show W.card = S.card*t^M.homogeneousDimension by
    rw [show W = S.biUnion (M.sampleGrid t γ) from rfl,card_biUnion hd]
    simp only [sampleGrid,M.sampleChart_card,sum_const,smul_eq_mul],
    Nat.cast_mul,Nat.cast_pow] at hu
  exact le_of_mul_le_mul_right hu (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
namespace NilpotentActions

def parentOffset (C L : ℕ) := (C+2)*(L+1)

theorem parentOffset_ge (C L : ℕ) : 1 ≤ parentOffset C L ∧ C ≤ parentOffset C L := by
  have hh := Nat.le_mul_of_pos_right (C+2) (Nat.succ_pos L)
  exact ⟨(by omega : 1 ≤ C+2).trans hh,(by omega : C ≤ C+2).trans hh⟩

theorem parent_ref_near {a b c A B R : ℤ} {C L t : ℕ}
    (h : |a+b+c| ≤ (C:ℤ)*t)
    (ha : a ∈ Ico A (A+↑(L*t))) (hb : b ∈ Ico B (B+↑(L*t)))
    (hr : |A+B+R| ≤ (C:ℤ)*↑(L*t)) :
    |R-c| ≤ (parentOffset C L:ℤ)*t := by
  rw [abs_le] at h hr ⊢
  rw [mem_Ico] at ha hb
  unfold parentOffset
  push_cast at ha hb hr ⊢
  have ht : (0:ℤ) ≤ t := Int.natCast_nonneg _
  constructor <;> linarith

theorem parent_ref_near_both {a b c A B B' C' a₀ c₀ : ℤ} {C L t : ℕ}
    (h : |a+b+c| ≤ (C:ℤ)*t)
    (ha : a ∈ Ico A (A+↑(L*t))) (hb : b ∈ Ico B (B+↑(L*t)))
    (hb' : b ∈ Ico B' (B'+↑(L*t))) (hc : c ∈ Ico C' (C'+↑(L*t)))
    (hc₀ : |A+B+c₀| ≤ (C:ℤ)*↑(L*t)) (ha₀ : |a₀+B'+C'| ≤ (C:ℤ)*↑(L*t)) :
    |c₀-c| ≤ (parentOffset C L:ℤ)*t ∧ |a₀-a| ≤ (parentOffset C L:ℤ)*t := by
  refine ⟨parent_ref_near h ha hb hc₀,parent_ref_near ?_ hb' hc ?_⟩
  · rwa [show b+c+a = a+b+c by ring]
  · rwa [show B'+C'+a₀ = a₀+B'+C' by ring]

end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

variable [M.AxisLaws]

def sampleBall (t C : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) : Set (M.Point ℝ) :=
  {g | M.gaugeDist g (M.latticeReal (M.sampleAnchor t a b m)) < M.sampleBallRadius C*t}

/-- The whole left rectangle and the whole right window use one ball.
The bounds allow any old reference within Ct of the current endpoint. -/
structure SampleWindowBounds (t C : ℕ) (a b c : ℤ) (m : M.Vertical (R := ℤ)) : Prop where
  leftRow : ∀ x ∈ Ico a (a+t), ∀ r ∈ M.sampleWindow t a b m,
    (x,(M.verticalShift (x,r.1)).symm r.2) ∈ M.sampleRectangle t a b m
  leftPoint : ∀ r ∈ M.sampleRectangle t a b m, ∀ z : ℤ, |z-c| ≤ (C:ℤ)*t →
    M.matrixPoint .P (r,z) ∈ M.sampleBall t C a b m
  rightPoint : ∀ r ∈ M.sampleWindow t a b m, ∀ z : ℤ, |z-c| ≤ (C:ℤ)*t →
    M.matrixPoint .S (r,z) ∈ M.sampleBall t C a b m
  reference : ∀ r ∈ M.sampleWindow t a b m, ∀ x z : ℤ, |x-a| ≤ (C:ℤ)*t → |z-c| ≤ (C:ℤ)*t →
    M.matrixPoint .P ((x,(M.verticalShift (x,r.1)).symm r.2),z) ∈ M.sampleBall t C a b m

theorem sampleWindow_bounds {t C : ℕ} (ht : 0 < t) (hC : 1 ≤ C) {a b c : ℤ}
    (h : |a+b+c| ≤ (C:ℤ)*t) (m : M.Vertical (R := ℤ)) :
    M.SampleWindowBounds t C a b c m := by
  have hlt := mul_lt_mul_of_pos_right (M.sampleBaseRadius_lt C)
    (show (0:ℝ) < t by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · rintro x hx ⟨y,v⟩ hr
    exact M.sampleWindow_left ht hx hr
  · exact fun r hr z hz => (M.sampleRectangle_eval hC h hr hz).trans_lt hlt
  · exact fun r hr z hz => (M.sampleWindow_S ht hC h hr hz).trans_lt hlt
  · exact fun r hr x z hx hz => M.sampleWindow_P ht hC h hr hx hz

theorem sampleWindow_probability {t : ℕ} (ht : 0 < t) (a b : ℤ) (m : M.Vertical (R := ℤ)) :
    (∑ _r ∈ M.sampleWindow t a b m, ((t:ℝ)^M.rowDimension)⁻¹) = 1 ∧
    (∑ _g ∈ M.sampleChart t a b m, ((t:ℝ)^M.homogeneousDimension)⁻¹) = 1 ∧
    ∀ c : ℤ, (∑ _z ∈ Ico c (c+t), (t:ℝ)⁻¹) = 1 := by
  refine ⟨?_,?_,fun c => ?_⟩
  · rw [sum_const,nsmul_eq_mul,M.sampleWindow_card,Nat.cast_pow,mul_inv_cancel₀]
    positivity
  · rw [sum_const,nsmul_eq_mul,M.sampleChart_card,Nat.cast_pow,mul_inv_cancel₀]
    positivity
  · rw [sum_const,nsmul_eq_mul,Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,mul_inv_cancel₀]
    positivity

theorem sampleWindowPartition {t : ℕ} (ht : 0 < t) (γ : ℤ × ℤ) (C L : ℕ) :
    (∀ g, ∃! i, g ∈ M.sampleGrid t γ i) ∧
    (∀ i, (M.sampleGrid t γ i).card = t^M.homogeneousDimension) ∧
    (∀ a b : ℤ, ∀ r : M.IncidenceRow, r.1-b ∈ Ico (0:ℤ) t →
      ∃! m, r ∈ M.sampleWindow t a b m) ∧
    (∀ a b c : ℤ, |a+b+c| ≤ (C:ℤ)*t →
      ∀ m, M.SampleWindowBounds t (parentOffset C L) a b c m) ∧
    ∀ A : ℝ, 0 ≤ A → ∀ (g : M.Point ℝ) (S : Finset M.OriginChartIndex),
      (∀ i ∈ S, M.gaugeDist (M.latticeReal (M.sampleGridAnchor t γ i)) g ≤ A*t) →
        (S.card:ℝ) ≤ M.sampleOverlap A := by
  obtain ⟨h₁,h₂⟩ := parentOffset_ge C L
  refine ⟨M.sampleGrid_partition γ ht, fun i => M.sampleChart_card t _ _ _,
    M.sampleWindow_partition ht,?_,fun _ hA => M.sampleGrid_overlap ht γ hA⟩
  intro a b c h
  exact M.sampleWindow_bounds ht h₁ (h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h₂)
    (Int.natCast_nonneg _)))

end NilpotentActions.GradedModel
end
