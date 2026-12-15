module

public import Nilpotent.Matrix.RowSamples
public import Nilpotent.Quartic.MixedPairings

/-!
# Testing windows
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- The same right translation implements the column displacement in
both charts. Its action on the row label is independent of the column. -/
def testOrigin (a : ℤ) : M.Slice a := M.sliceYX a (0,1)

def testSlice (a : ℤ) : M.Slice (0:ℤ) ≃ M.Slice a where
  toFun u := ⟨u.val*(M.testOrigin a).val,by
    simp [M.horizontalSum_mul,u.property,(M.testOrigin a).property]⟩
  invFun v := ⟨v.val*(M.testOrigin a).val⁻¹,by
    simp [M.horizontalSum_mul,M.horizontalSum_inv,v.property,(M.testOrigin a).property]⟩
  left_inv u := Subtype.ext (mul_inv_cancel_right _ _)
  right_inv v := Subtype.ext (inv_mul_cancel_right _ _)

def testRow (side : ProductTileSide) (a : ℤ) : Equiv.Perm M.IncidenceRow :=
  ((M.observationChart side 0).trans (M.testSlice a)).trans (M.observationChart side a).symm

def testEntry (side : ProductTileSide) (a : ℤ) : Equiv.Perm M.MatrixEntry :=
  Equiv.prodCongr (M.testRow side a) (Equiv.addRight a)

def testPullback (side : ProductTileSide) (a : ℤ) (F : ℕ → M.EntryKernel) :
    ℕ → M.EntryKernel := fun k => F k ∘ M.testEntry side a

theorem testRow_origin (side : ProductTileSide) (a : ℤ) (r : M.IncidenceRow) :
    (M.observationChart side a (M.testRow side a r)).val =
      (M.observationChart side 0 r).val * (M.testOrigin a).val := by
  rw [testRow,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

variable [M.AxisLaws]

theorem chartTranslate (side : ProductTileSide) (c z : ℤ) (r : M.IncidenceRow) :
    (M.observationChart side (z+c) r).val =
      (match side with | .P => M.yAxis (-z) | .S => M.xAxis (-z)) *
        (M.observationChart side c r).val := by
  rcases r with ⟨x,u⟩
  cases side with
  | P =>
    change (M.sliceYX (z+c) (x,u)).val = M.yAxis (-z) * (M.sliceYX c (x,u)).val
    rw [M.sliceYX_left_shift x (-x-c) (z+c) u,show -(x+(-x-c)+(z+c)) = -z by ring]
    rfl
  | S =>
    change (M.sliceXY (z+c) (x,u)).val = M.xAxis (-z) * (M.sliceXY c (x,u)).val
    rw [M.sliceXY_left_shift (-x-c) x (z+c) u,show -(-x-c+x+(z+c)) = -z by ring]
    rfl

theorem testEntry_point (side : ProductTileSide) (a : ℤ) (p : M.MatrixEntry) :
    M.matrixPoint side (M.testEntry side a p) =
      M.matrixPoint side p * M.latticeReal (M.testOrigin a).val := by
  obtain ⟨r,z⟩ := p
  change M.matrixPoint side (M.testRow side a r,z+a) = _
  have he := M.chartTranslate side 0 z r
  rw [add_zero] at he
  rw [matrixPoint,matrixPoint,← M.observationChart_val,← M.observationChart_val,
    M.chartTranslate,he,M.testRow_origin,← mul_assoc,M.latticeReal_mul]

theorem testEntry_dist (side other : ProductTileSide) (a : ℤ) (p q : M.MatrixEntry) :
    M.gaugeDist (M.matrixPoint side (M.testEntry side a p))
      (M.matrixPoint other (M.testEntry other a q)) =
    M.gaugeDist (M.matrixPoint side p) (M.matrixPoint other q) := by
  rw [M.testEntry_point,M.testEntry_point,M.gaugeDist_mul_right]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

/-- The target cost uses the ambient row volume V for both matrices.
At probability normalization use the respective cardinalities instead. -/
def productHSCost {R : Type*} (U W : Finset R) (J : Finset ℤ) (V V' : ℝ)
    (F G : R × ℤ → ℂ) (w : ℤ → ℂ) :=
  let D : Matrix J J ℂ := Matrix.diagonal (fun z : J => w z.val)
  matrixHSsq (rowOperator W J V' G * D * (rowOperator U J V F)ᴴ)

theorem productHSCost_nonneg {R : Type*} (U W : Finset R) (J : Finset ℤ) (V V' : ℝ)
    (F G : R × ℤ → ℂ) (w : ℤ → ℂ) :
    0 ≤ productHSCost U W J V V' F G w := matrixHSsq_nonneg _

theorem quarticVolume_bound {R : Type*} (U W : Finset R)
    {V t q a b c : ℝ} (hV : 0 < V) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (hU : c*V ≤ (U.card:ℝ)) (hW : c*V ≤ (W.card:ℝ))
    (f : R × R → ℝ) (h : ∀ z ∈ U ×ˢ W, b/V * (t*(a^2*q)) ≤ f z) :
    V*t*q ≤ (c^2*b*a^2)⁻¹ * ∑ z ∈ U ×ˢ W, f z := by
  rw [le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul hU hW (by positivity) (by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

namespace GradedModel
variable {d : ℕ} (M : GradedModel d)

theorem quarticVolume (t : ℝ) :
    t^M.homogeneousDimension = t^M.rowDimension * t := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  rw [← pow_succ,rowDimension,Nat.sub_add_cancel hq]

def targetCost [M.ProductLaws] (L K : ℕ) (F G : ℕ → M.EntryKernel) (w : ℕ → ℤ → ℤ → ℂ) (k : ℕ) (j : ℤ)
    (U W : Finset M.IncidenceRow) :=
  let t := (scale L K k:ℝ)
  let V := t^M.rowDimension
  t^M.homogeneousDimension * productHSCost U W (parentColumn L K k j) V V (F k) (G k) (w k j)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions

variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]

def quarticTrace (A B D : Matrix Z Z ℂ) : ℝ := (A * Dᴴ * B * D).trace.re

theorem quarticTrace_cycle (P : Matrix I Z ℂ) (S : Matrix J Z ℂ) (D : Matrix Z Z ℂ) :
    quarticTrace (Pᴴ*P) (Sᴴ*S) D = matrixHSsq (S*D*Pᴴ) := by
  rw [quarticTrace,matrixHSsq_trace,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Pᴴ]
  simp only [Matrix.mul_assoc]

theorem quarticTrace_nonneg {A B : Matrix Z Z ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (D : Matrix Z Z ℂ) : 0 ≤ quarticTrace A B D := by
  unfold quarticTrace
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ]
  exact mixedTrace_nonneg hA (hB.conjTranspose_mul_mul_same D)

open scoped Matrix.Norms.Frobenius in
theorem matrixHSsq_signedMean (T : I → Matrix Z Z ℂ) (D : Matrix Z Z ℂ)
    (d : I → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1)
    (he : ∑ i, d i • T i = (Fintype.card I:ℝ) • D) :
    (Fintype.card I:ℝ) * matrixHSsq D ≤ ∑ i, matrixHSsq (T i) := by
  by_cases h : (Fintype.card I:ℝ) = 0
  · rw [h,zero_mul]
    exact sum_nonneg fun _ _ => matrixHSsq_nonneg _
  have hp := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)
  have hb := matrixHSsq_sum_le univ (fun i => d i • T i) (w := fun _ => 1)
    (fun _ _ => zero_lt_one)
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one,div_one,
    matrixHSsq_norm_sq,norm_smul,Real.norm_of_nonneg hp.le,mul_pow] at hb
  rw [sq (Fintype.card I:ℝ),mul_assoc] at hb
  simp only [matrixHSsq_norm_sq]
  refine (le_of_mul_le_mul_left hb hp).trans (sum_le_sum fun i _ => ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hd i))

variable [DecidableEq Z]

theorem quarticTrace_mask (A B M : Matrix Z Z ℂ) (hM : Mᴴ = M) :
    quarticTrace A B (M^2) = (M*A*M * (M*B*M)).trace.re := by
  rw [quarticTrace,pow_two,Matrix.conjTranspose_mul,hM]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm M]
  simp only [Matrix.mul_assoc]

/-- The sum over children of the mixed traces exceeds the parent term
by the sum of squared centered matrix norms. A bounded complex sign
with zero sum selects one part of that variance. -/
theorem columnSignGain_sum (A B : Matrix Z Z ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (M : I → Matrix Z Z ℂ) (hM : ∀ i, (M i)ᴴ = M i)
    (hsum : ∑ i, (M i)^2 = (Fintype.card I:ℝ) • (1 : Matrix Z Z ℂ))
    (d : I → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) (hzero : ∑ i, d i = 0)
    (D : Matrix Z Z ℂ) (he : ∑ i, d i • (M i)^2 = (Fintype.card I:ℝ) • D) :
    (Fintype.card I:ℝ) * ((A*B).trace.re + quarticTrace A B D) ≤
      ∑ i, (M i*A*M i * (M i*B*M i)).trace.re := by
  obtain ⟨P,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨S,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  simp only [Matrix.star_eq_conjTranspose]
  let T := fun i => S*(M i)^2*Pᴴ
  let U := S*Pᴴ
  have ht : ∑ i, T i = (Fintype.card I:ℝ) • U := by
    unfold T U
    rw [← Finset.sum_mul,← Finset.mul_sum,hsum,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have hu : ∑ i, d i • (T i - U) = (Fintype.card I:ℝ) • (S*D*Pᴴ) := by
    simp only [smul_sub,sum_sub_distrib,← Finset.sum_smul,hzero,zero_smul,sub_zero]
    have hf (i) : d i • T i = S*(d i • (M i)^2)*Pᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [hf]
    rw [← Finset.sum_mul,← Finset.mul_sum,he,Matrix.mul_smul,Matrix.smul_mul]
  have hv := matrixHSsq_variance T U ht
  have hw := matrixHSsq_signedMean (fun i => T i - U) (S*D*Pᴴ) d hd hu
  have h₁ : ((Pᴴ*P) * (Sᴴ*S)).trace.re = matrixHSsq U := by
    simpa only [U,quarticTrace,Matrix.conjTranspose_one,Matrix.mul_one]
      using quarticTrace_cycle P S (1 : Matrix Z Z ℂ)
  have h₂ (i) := (quarticTrace_mask (Pᴴ*P) (Sᴴ*S) (M i) (hM i)).symm.trans
    (quarticTrace_cycle P S _)
  simp only [h₁,h₂,quarticTrace_cycle,mul_add]
  exact (add_le_add le_rfl hw).trans_eq hv.symm

theorem columnSignGain [Nonempty I] (A B : Matrix Z Z ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (M : I → Matrix Z Z ℂ) (hM : ∀ i, (M i)ᴴ = M i)
    (hsum : ∑ i, (M i)^2 = (Fintype.card I:ℝ) • (1 : Matrix Z Z ℂ))
    (d : I → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) (hzero : ∑ i, d i = 0)
    (D : Matrix Z Z ℂ) (he : ∑ i, d i • (M i)^2 = (Fintype.card I:ℝ) • D) :
    quarticTrace A B D ≤ (Fintype.card I:ℝ)⁻¹ *
      (∑ i, (M i*A*M i * (M i*B*M i)).trace.re) - (A*B).trace.re := by
  rw [le_sub_iff_add_le,add_comm,le_inv_mul_iff₀ (by positivity)]
  exact columnSignGain_sum A B hA hB M hM hsum d hd hzero D he

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

abbrev ColumnWeight := ℕ → ℤ → ℤ → ℂ

/-- Multipliers on the physical column intervals. At the final level
the sign only needs the modulus bound. -/
structure ColumnCancellation (L K : ℕ) (w : ColumnWeight) : Prop where
  bound : ∀ k ≤ K, ∀ j, ∀ z ∈ parentColumn L K k j, ‖w k j z‖ ≤ 1
  mean : ∀ k < K, ∀ j, ∑ z ∈ parentColumn L K k j, w k j z = 0
  constant : ∀ k < K, ∀ j, ∃ d : ChildOffset L → ℂ,
    ∀ i, ∀ z ∈ childColumn K k j i, w k j z = d i

def columnDiagonal (L K : ℕ) (w : ColumnWeight) (k : ℕ) (j : ℤ) :
    Matrix (parentColumn L K k j) (parentColumn L K k j) ℂ :=
  Matrix.diagonal fun z => w k j z.val

variable {L K k : ℕ} {w : ColumnWeight}

theorem childColumn_unique (hL : 2 ≤ L) (hk : k < K) (j : ℤ) {z : ℤ}
    (hz : z ∈ parentColumn L K k j) : ∃! i : ChildOffset L, z ∈ childColumn K k j i := by
  obtain ⟨i,hi⟩ := (parentColumn_iff hL hk j z).mp hz
  refine ⟨i,hi,?_⟩
  intro u hu
  have h₁ := (mem_tileInterval_iff (truncationScale_pos hL K (k+1)) _ _).mp hi
  have h₂ := (mem_tileInterval_iff (truncationScale_pos hL K (k+1)) _ _).mp hu
  exact Subtype.ext (add_left_cancel (show j*L + u.val = j*L + i.val from h₂.symm.trans h₁))

theorem columnSign_zero (hL : 2 ≤ L) (hk : k < K) (j : ℤ) (hw : ColumnCancellation L K w)
    {d : ChildOffset L → ℂ} (hd : ∀ i, ∀ z ∈ childColumn K k j i, w k j z = d i) :
    ∑ i, d i = 0 := by
  have he (z) (hz : z ∈ parentColumn L K k j) :
      w k j z = ∑ i : ChildOffset L, if z ∈ childColumn K k j i then d i else 0 := by
    obtain ⟨i,hi,hu⟩ := childColumn_unique hL hk j hz
    rw [sum_eq_single i]
    · rw [ite_eq_left hi,hd i z hi]
    · exact fun u _ h => ite_eq_right fun h' => h (hu u h')
    · exact fun h => (h (mem_univ i)).elim
  have hp (i : ChildOffset L) :
      (∑ z ∈ parentColumn L K k j, if z ∈ childColumn K k j i then d i else 0) =
        (scale L K (k+1):ℂ) * d i := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (childColumn_subset hL hk j i),
      sum_const,nsmul_eq_mul,childColumn,tileInterval_card]
  have h := hw.mean k hk j
  rw [sum_congr rfl he,sum_comm] at h
  simp only [hp,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (truncationScale_pos hL K (k+1)).ne')

theorem columnSign_matrix (hL : 2 ≤ L) (hk : k < K) (j : ℤ)
    {d : ChildOffset L → ℂ} (hd : ∀ i, ∀ z ∈ childColumn K k j i, w k j z = d i) :
    (∑ i, d i • (gridChildMask hL hk j i)^2) = (L:ℝ) • columnDiagonal L K w k j := by
  ext z y
  rw [Matrix.sum_apply,Matrix.smul_apply,columnDiagonal]
  simp only [Matrix.smul_apply,smul_eq_mul,gridChildMask,pow_two,childMultiplier_diagonal,
    Matrix.diagonal_mul_diagonal,columnInclusion_range]
  by_cases h : z = y
  · subst y
    simp only [Matrix.diagonal_apply_eq,Complex.real_smul]
    obtain ⟨i,hi,hu⟩ := childColumn_unique hL hk j z.property
    rw [sum_eq_single i]
    · rw [ite_eq_left hi,hd i _ hi,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),mul_comm]
    · intro u _ h
      rw [ite_eq_right (fun h' => h (hu u h')),zero_mul,mul_zero]
    · exact fun h => (h (mem_univ i)).elim
  · simp [Matrix.diagonal_apply_ne _ h]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder
namespace NilpotentActions

/-- The diagonal trace bound with the child masks of the truncation grid. The parent
length multiplies the trace on the left and the child length each
summand on the right. -/
theorem gridColumnSignGain {L K k : ℕ} {w : ColumnWeight}
    (hL : 2 ≤ L) (hk : k < K) (j : ℤ) (hw : ColumnCancellation L K w)
    (A B : Matrix (parentColumn L K k j) (parentColumn L K k j) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (scale L K k:ℝ) * ((A*B).trace.re + quarticTrace A B (columnDiagonal L K w k j)) ≤
      ∑ i, (scale L K (k+1):ℝ) *
        (gridChildMask hL hk j i*A*gridChildMask hL hk j i *
          (gridChildMask hL hk j i*B*gridChildMask hL hk j i)).trace.re := by
  obtain ⟨d,hd⟩ := hw.constant k hk j
  have hb (i) : ‖d i‖ ≤ 1 := by
    have hz : _ ∈ childColumn K k j i :=
      tileInterval_left (truncationScale_pos hL K (k+1)) (childColumnIndex j i)
    rw [← hd i _ hz]
    exact hw.bound k hk.le j _ (childColumn_subset hL hk j i hz)
  have h := columnSignGain_sum A B hA hB (gridChildMask hL hk j)
    (fun _ => childMultiplier_adjoint _ _)
    (by rw [childOffset_card]; exact gridChildMask_sum hL hk j)
    d hb (columnSign_zero hL hk j hw hd) (columnDiagonal L K w k j)
    (by rw [childOffset_card]; exact columnSign_matrix hL hk j hd)
  rw [childOffset_card] at h
  rw [← Finset.mul_sum,scale_succ_mul hk,Nat.cast_mul,mul_comm (L:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The final level uses only the contraction property of the sign. -/
theorem quarticTrace_diagonal_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A B : Matrix Z Z ℂ) {u : Z → ℂ} (hu : ∀ z, ‖u z‖ ≤ 1) :
    quarticTrace A B (Matrix.diagonal u) ≤ matrixHSsq A + matrixHSsq B := by
  let D := Matrix.diagonal u
  have hb : matrixHSsq (Dᴴ * B * D) ≤ matrixHSsq B := by
    unfold matrixHSsq D
    refine sum_le_sum fun z _ => sum_le_sum fun y _ => ?_
    rw [Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,norm_mul,
      norm_mul,Pi.star_apply,norm_star]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ ‖u z‖ * ‖B z y‖) (hu y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu z))
  change (A * Dᴴ * B * D).trace.re ≤ _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ]
  exact (Complex.re_le_norm _).trans ((mixedTrace_norm A _).trans (add_le_add le_rfl hb))

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
open RowObservation

/-- The last observation has the current label law, even after retaining
only those labels in a prescribed event. -/
theorem historyWeight_lastEvent {R : Type*} (P : ℕ → RowObservation R)
    (k : ℕ) (r : R) (E : R → Prop) :
    HasSum (fun m : Fin (k+1) → R => if E (m (Fin.last k)) then historyWeight P (k+1) r m else 0)
      (∑' u, if E u then (P k).density r u else 0) := by
  let f := fun u => if E u then (P k).density r u else 0
  have hp (u) : 0 ≤ f u := by unfold f; split; exact ((P k).pos _ _).le; exact le_rfl
  have hs : Summable f := ((P k).labels r).summable.of_nonneg_of_le hp (by
    intro u
    unfold f
    split
    · exact le_rfl
    · exact ((P k).pos _ _).le)
  have hi := historyWeight_labels P k r
  have ht := hs.hasSum.mul hi (hs.mul_of_nonneg hi.summable hp (fun x => (historyWeight_pos P k r x).le))
  rw [mul_one] at ht
  let e := Fin.snocEquiv (fun _ : Fin (k+1) => R)
  apply e.hasSum_iff.mp
  convert ht using 1
  funext z
  change (if E (Fin.snoc (α := fun _ : Fin (k+1) => R) z.2 z.1 (Fin.last k)) then
    historyWeight P (k+1) r (Fin.snoc z.2 z.1)
    else 0) = f z.1 * historyWeight P k r z.2
  rw [Fin.snoc_last,historyWeight_snoc,mul_comm]
  simp only [f,ite_mul,zero_mul]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem observationLaw_ball :
    ∃ b : ℝ, 0 < b ∧ ∀ (side : ProductTileSide) (c : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (r : M.IncidenceRow),
      b ≤ ∑' u, if M.observationDistance side c r u ≤ t then
        (M.observationLaw side c ht).density r u else 0 := by
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  obtain ⟨A,hA,ha⟩ := M.smoothGauge_upper
  obtain ⟨B,hB,hb⟩ := M.observationZ_upper
  refine ⟨Real.exp (-A)/B,by positivity,?_⟩
  intro side c t ht r
  have ht₀ := zero_lt_one.trans_le ht
  let p := M.observationLaw side c ht
  let e := M.observationChart side c
  let f := fun u => if M.observationDistance side c r u ≤ t then p.density r u else 0
  have hn (u) : 0 ≤ f u := by unfold f; split; exact (p.pos _ _).le; exact le_rfl
  have hs : Summable f := (p.labels r).summable.of_nonneg_of_le hn (by
    intro u
    unfold f
    split
    · exact le_rfl
    · exact (p.pos _ _).le)
  have hfin := M.fiberBall_finite (e r) ht₀.le
  have hcard := (M.fiberBallCount (e r) ht).1
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  have he (u) (hu : u ∈ hfin.toFinset) : M.observationDistance side c r (e.symm u) ≤ t := by
    rw [M.observationDistance_symm,observationDistance,matrixPoint,matrixPoint,
      ← M.observationChart_val,← M.observationChart_val]
    change M.gaugeDist (M.latticeReal (e (e.symm u)).val) _ ≤ t
    rw [e.apply_symm_apply]
    exact hfin.mem_toFinset.mp hu
  have hu (u) (hu : u ∈ hfin.toFinset) :
      Real.exp (-A)/(B*t^M.rowDimension) ≤ f (e.symm u) := by
    unfold f p
    rw [ite_eq_left (he u hu),observationLaw_density]
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (M.observationZ_pos ht) (hb ht).2).trans
      (div_le_div_of_nonneg_right (Real.exp_monotone ?_) (M.observationZ_pos ht).le)
    rw [le_div_iff₀ ht₀,neg_mul,neg_le_neg_iff]
    exact (ha _).trans (mul_le_mul_of_nonneg_left (he u hu) (by positivity))
  change _ ≤ ∑' u, f u
  rw [← e.symm.tsum_eq f]
  calc
    _ = t^M.rowDimension * (Real.exp (-A)/(B*t^M.rowDimension)) := by field_simp
    _ ≤ (hfin.toFinset.card:ℝ) * (Real.exp (-A)/(B*t^M.rowDimension)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _ ∈ hfin.toFinset, Real.exp (-A)/(B*t^M.rowDimension) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ hfin.toFinset, f (e.symm u) := sum_le_sum hu
    _ ≤ _ := (e.symm.summable_iff.mpr hs).sum_le_tsum _ (fun _ _ => hn _)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R Z I : Type*}

theorem psd_smul_mono {A : Matrix Z Z ℂ} (hA : A.PosSemidef)
    {a b : ℝ} (h : a ≤ b) : a • A ≤ b • A := by
  rw [Matrix.le_iff,← sub_smul]
  exact hA.smul (sub_nonneg.mpr h)

theorem psd_smul_le {A B : Matrix Z Z ℂ} (h : A ≤ B)
    {a : ℝ} (ha : 0 ≤ a) : a • A ≤ a • B := by
  rw [Matrix.le_iff,← smul_sub]
  exact (Matrix.le_iff.mp h).smul ha

def targetGram (U : Finset R) (J : Finset ℤ) (V : ℝ) (F : R × ℤ → ℂ) :=
  (rowOperator U J V F)ᴴ * rowOperator U J V F

theorem targetGram_pos (U : Finset R) (J : Finset ℤ) (V : ℝ) (F : R × ℤ → ℂ) :
    (targetGram U J V F).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

theorem targetGram_eq (U : Finset R) (J : Finset ℤ) {V : ℝ} (hV : 0 < V)
    (F : R × ℤ → ℂ) :
    targetGram U J V F = ∑ r ∈ U, V⁻¹ • rowGram (columnData F J r) := by
  have he : rowDensityMatrix U V (fun _ => V⁻¹) = 1 := by
    simp only [rowDensityMatrix,mul_inv_cancel₀ hV.ne',Complex.ofReal_one,Matrix.diagonal_one]
  rw [rowGram_block U J hV (fun _ => V⁻¹),he,Matrix.mul_one]
  rfl

theorem conditionalGram_lower (P : ℕ → RowObservation R) {k : ℕ}
    (m : Fin (k+1) → R) (U : Finset R) (J : Finset ℤ) {V : ℝ} (hV : 0 < V)
    {F : R × ℤ → ℂ} (hF : Summable (fun x => ‖F x‖^2)) {a : ℝ}
    (hp : ∀ r ∈ U, a ≤ V * posterior P m r) :
    a • targetGram U J V F ≤ conditionalGram P m (columnData F J) := by
  have hs := (conditionalGram_summable P m (columnData_energy hF J)).of_norm
  rw [targetGram_eq U J hV,Finset.smul_sum]
  refine le_trans ?_ (hs.sum_le_tsum U (fun r _ =>
    ((rowGram_pos _).smul (posterior_pos P m r).le).nonneg))
  refine sum_le_sum fun r hr => ?_
  rw [smul_smul,← div_eq_mul_inv]
  exact psd_smul_mono (rowGram_pos _) ((div_le_iff₀ hV).mpr ((hp r hr).trans_eq (mul_comm _ _)))

/-- Lower bounds on a label event pass to the physical Gram with the
probability of that event. The histories outside it contribute positive terms. -/
theorem labelEvent_lower [Fintype Z] {p : I → ℝ} (hp : 0 ≤ p) {A : I → Matrix Z Z ℂ}
    (ha : ∀ m, (A m).PosSemidef) (hs : Summable (fun m => p m • A m))
    (E : I → Prop) {c b : ℝ} (hb : b ≤ c)
    (he : HasSum (fun m => if E m then p m else 0) c)
    {T : Matrix Z Z ℂ} (ht : T.PosSemidef) (hu : ∀ m, E m → T ≤ A m) :
    b • T ≤ ∑' m, p m • A m := by
  have hv := he.smul_const T
  refine (psd_smul_mono ht hb).trans (hv.tsum_eq.symm.trans_le (hv.summable.tsum_le_tsum ?_ hs))
  intro m
  split
  · exact psd_smul_le (hu m ‹E m›) (hp m)
  · rw [zero_smul]
    exact ((ha m).smul (hp m)).nonneg

theorem physicalGram_lower (P : ℕ → RowObservation R) {k : ℕ} (r : R)
    (U : Finset R) (J : Finset ℤ) {V : ℝ} (hV : 0 < V)
    {F : R × ℤ → ℂ} (hF : Summable (fun x => ‖F x‖^2))
    (hs : Summable (fun m => historyWeight P (k+1) r m • conditionalGram P m (columnData F J)))
    (E : R → Prop) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ ∑' u, if E u then (P k).density r u else 0)
    (hp : ∀ m : Fin (k+1) → R, E (m (Fin.last k)) → ∀ u ∈ U, a ≤ V * posterior P m u) :
    (b*a) • targetGram U J V F ≤ physicalGram P J F k r := by
  rw [mul_smul]
  exact labelEvent_lower (fun m => (historyWeight_pos P (k+1) r m).le)
    (fun m => conditionalGram_pos P m (columnData F J)) hs (fun m => E (m (Fin.last k))) hb
    (historyWeight_lastEvent P k r E) ((targetGram_pos U J V F).smul ha)
    (fun m hm => conditionalGram_lower P m U J hV hF (hp m hm))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions

theorem quarticTrace_mono {Z : Type*} [Fintype Z] {A B A' B' : Matrix Z Z ℂ}
    (hA : A.PosSemidef) (hB' : B'.PosSemidef) (ha : A ≤ A') (hb : B ≤ B')
    (D : Matrix Z Z ℂ) :
    quarticTrace A B D ≤ quarticTrace A' B' D := by
  have h₁ := quarticTrace_nonneg hA (Matrix.le_iff.mp hb) D
  have h₂ := quarticTrace_nonneg (Matrix.le_iff.mp ha) hB' D
  simp only [quarticTrace,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] at h₁ h₂
  exact (sub_nonneg.mp h₁).trans (sub_nonneg.mp h₂)

theorem quarticTrace_smul {Z : Type*} [Fintype Z] (A B D : Matrix Z Z ℂ) (a : ℝ) :
    quarticTrace (a • A) (a • B) D = a^2 * quarticTrace A B D := by
  simp only [quarticTrace,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem targetGram_transfer {R : Type*} (U W : Finset R) (J : Finset ℤ) (V : ℝ)
    (F G : R × ℤ → ℂ) (w : ℤ → ℂ) {a : ℝ} (ha : 0 ≤ a)
    {A B : Matrix J J ℂ} (hB : B.PosSemidef)
    (hU : a • targetGram U J V F ≤ A) (hW : a • targetGram W J V G ≤ B) :
    a^2 * productHSCost U W J V V F G w ≤ quarticTrace A B (Matrix.diagonal fun z => w z.val) := by
  dsimp only [productHSCost]
  rw [← quarticTrace_cycle]
  refine le_trans ?_ (quarticTrace_mono ((targetGram_pos U J V F).smul ha) hB hU hW _)
  rw [quarticTrace_smul]
  exact le_rfl

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

theorem conditionalGram_energy_le {R Z : Type*} [Fintype Z]
    (P : ℕ → RowObservation R) {k : ℕ} (m : Fin (k+1) → R)
    {v : R → Z → ℂ} (hv : Summable (fun r => rowGramEnergy (v r))) :
    ‖conditionalGram P m v‖ ≤ ∑' r, rowGramEnergy (v r) := by
  have hs := conditionalGram_summable P m hv
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ?_ hv)
  intro r
  rw [norm_smul,Real.norm_of_nonneg (posterior_pos P m r).le,rowGram_norm]
  have hp := posterior_hasSum P m
  exact mul_le_of_le_one_left (rowGramEnergy_nonneg _) ((hp.summable.le_tsum r
    (fun _ _ => (posterior_pos P m _).le)).trans_eq hp.tsum_eq)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- Every target containing the physical row and of diameter ≤ At
contributes a fixed proportion of its Gram in ambient row measure.
The target need not be part of a grid partition. -/
theorem targetGramLower_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ A : ℝ, ∃ a : ℝ, 0 < a ∧ ∀ (side : ProductTileSide) {L K k : ℕ} (hL : 2 ≤ L),
    L₀ ≤ L → k ≤ K → ∀ (j : ℤ) (F : ℕ → M.EntryKernel), Summable (fun x => ‖F k x‖^2) →
    ∀ U : Finset M.IncidenceRow, ∀ r ∈ U,
    (∀ u ∈ U, M.observationDistance side (j*scale L K k) u r ≤ A*scale L K k) →
    a • targetGram U (parentColumn L K k j) ((scale L K k:ℝ)^M.rowDimension) (F k) ≤
      M.gridPhysicalGram side hL K F k j r := by
  obtain ⟨L₀,_,hL₀,_,hv⟩ := M.posteriorLocal
  refine ⟨L₀,hL₀,?_⟩
  intro A
  obtain ⟨b,hb,hprob⟩ := M.observationLaw_ball
  obtain ⟨a,ha,hpost⟩ := hv (M.gaugeConstant*(A+1))
  refine ⟨b*a,mul_pos hb ha,?_⟩
  intro side L K k hL hl hk j F hF U r _ hU
  let c := j * (scale L K k:ℤ)
  let t := (scale L K k:ℝ)
  let p := observationColumn L K c
  let P := M.gridObservations side hL K k j
  let J := parentColumn L K k j
  let E := fun u => M.observationDistance side c r u ≤ t
  obtain ⟨ht,hpath⟩ := observationColumnPath hL hk c
  have ht₀ : 0 < t := zero_lt_one.trans_le (ht k)
  have hc : p k = c := observationColumn_left hL K k j
  have he : P k = M.observationLaw side c (ht k) := by
    change M.observationLaw side (p k) (ht k) = _
    rw [hc]
  have hs := (physicalGram_norm P J (F k) k
    (fun m => conditionalGram_energy_le P m (columnData_energy hF J)) r).1
  refine physicalGram_lower P r U J (pow_pos ht₀ _) hF hs E ha.le (b := b) ?_ ?_
  · rw [he]
    exact hprob side c (ht k) r
  · intro m hm u hu
    refine (hpost side p ht hl k hpath m u).2 ?_
    rw [hc,div_le_iff₀ ht₀]
    refine (M.gaugeDist_triangle _ (M.matrixPoint side (r,c)) _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hU u hu) hm)
        (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq ?_)
    unfold t
    ring

theorem targetGramLower (A : ℝ) :
    ∃ L₀ a : ℝ, 2 ≤ L₀ ∧ 0 < a ∧ ∀ (side : ProductTileSide) {L K k : ℕ} (hL : 2 ≤ L),
    L₀ ≤ L → k ≤ K → ∀ (j : ℤ) (F : ℕ → M.EntryKernel), Summable (fun x => ‖F k x‖^2) →
    ∀ U : Finset M.IncidenceRow, ∀ r ∈ U,
    (∀ u ∈ U, M.observationDistance side (j*scale L K k) u r ≤ A*scale L K k) →
    a • targetGram U (parentColumn L K k j) ((scale L K k:ℝ)^M.rowDimension) (F k) ≤
      M.gridPhysicalGram side hL K F k j r := by
  obtain ⟨L₀,hL₀,h⟩ := M.targetGramLower_uniform
  obtain ⟨a,ha,hu⟩ := h A
  exact ⟨L₀,a,hL₀,ha,hu⟩

theorem truncateLevels_targetGramLower (A : ℝ) :
    ∃ L₀ a : ℝ, 2 ≤ L₀ ∧ 0 < a ∧ ∀ (side : ProductTileSide) {D L K k : ℕ} (hL : 2 ≤ L),
    L₀ ≤ L → k ≤ K → scale L K 0 ≤ D → ∀ (j : ℤ) (F : M.EntryKernel),
    M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) → ∀ {σ : ℝ}, 0 < σ →
    ∀ U : Finset M.IncidenceRow, ∀ r ∈ U,
    (∀ u ∈ U, M.observationDistance side (j*scale L K k) u r ≤ A*scale L K k) →
    let G := M.gramTileKernel side hL K F σ
    a • targetGram U (parentColumn L K k j) ((scale L K k:ℝ)^M.rowDimension) (G k) ≤
      M.gridPhysicalGram side hL K G k j r := by
  obtain ⟨L₀,a,hL₀,ha,h⟩ := M.targetGramLower A
  refine ⟨L₀,a,hL₀,ha,?_⟩
  intro side D L K k hL hl hk hD j F hF hf σ hσ U r hr hU
  exact h side hL hl hk j (M.gramTileKernel side hL K F σ)
    (M.truncateLevels_gramEnergy side hL hD F hF hf hσ _ (Nat.succ_le_succ hk)).1 U r hr hU

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {H R S : Type*}

/-- Push counting probability on a finite set of shifts forward along
the row-dependent bijection from shifts to second rows. -/
def shiftMass (U : Finset H) (e : S ≃ H) (s : S) :=
  if e s ∈ U then (U.card:ℝ)⁻¹ else 0

theorem shiftMass_nonneg (U : Finset H) (e : S ≃ H) (s : S) : 0 ≤ shiftMass U e s := by
  unfold shiftMass
  split <;> positivity

theorem shiftMass_sum (U : Finset H) (e : S ≃ H) (f : S → ℝ) :
    HasSum (fun s => shiftMass U e s * f s) ((U.card:ℝ)⁻¹ * ∑ h ∈ U, f (e.symm h)) := by
  apply e.symm.hasSum_iff.mp
  change HasSum (fun h => shiftMass U e (e.symm h) * f (e.symm h)) _
  simp only [shiftMass,Equiv.apply_symm_apply,ite_mul,zero_mul]
  rw [Finset.mul_sum]
  let a := fun h => if h ∈ U then (U.card:ℝ)⁻¹ * f (e.symm h) else 0
  have he : ∑ h ∈ U, a h = ∑ h ∈ U, (U.card:ℝ)⁻¹ * f (e.symm h) :=
    sum_congr rfl fun _ hh => ite_eq_left hh
  rw [← he]
  have ht : HasSum a (∑ h ∈ U, a h) :=
    hasSum_sum_of_ne_finset_zero (f := a) (s := U) (fun _ hh => ite_eq_right hh)
  exact ht

/-- Columnwise maximization dominates the average by one admissible
choice of shifts, uniformly over all columns, including infinite grids. -/
theorem shiftMass_average (U : Finset H) (hU : U.Nonempty)
    (e : R → S ≃ H) (f : R → S → ℝ)
    (hs : ∀ h, Summable (fun r => f r ((e r).symm h))) :
    let g := fun r s => shiftMass U (e r) s * f r s
    (∀ r, Summable (g r)) ∧ Summable (fun r => ∑' s, g r s) ∧
      (∑' r, ∑' s, g r s) = (U.card:ℝ)⁻¹ * ∑ h ∈ U, ∑' r, f r ((e r).symm h) ∧
      ∃ h ∈ U, (∑' r, ∑' s, g r s) ≤ ∑' r, f r ((e r).symm h) := by
  intro g
  let a := fun h r => f r ((e r).symm h)
  let b := fun h => ∑' r, a h r
  have ha := hasSum_sum (s := U) (f := a) (a := b) (fun h _ => (hs h).hasSum)
  have hb := ha.mul_left (U.card:ℝ)⁻¹
  have he : (fun r => ∑' s, g r s) = fun r => (U.card:ℝ)⁻¹ * ∑ h ∈ U, a h r :=
    funext fun r => (shiftMass_sum U (e r) (f r)).tsum_eq
  refine ⟨fun r => (shiftMass_sum U (e r) (f r)).summable,?_⟩
  rw [he]
  refine ⟨hb.summable,hb.tsum_eq,?_⟩
  obtain ⟨h,hh,hmax⟩ := exists_max_image U b hU
  refine ⟨h,hh,hb.tsum_eq.trans_le ?_⟩
  have hc : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  rw [inv_mul_le_iff₀ hc]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const,nsmul_eq_mul])

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def shiftBall (R : ℝ) : Finset (M.Slice (0:ℤ)) :=
  (M.fiberBall_finite M.zeroFiberOrigin (le_max_left 0 R)).toFinset

theorem mem_shiftBall {R : ℝ} (hR : 0 ≤ R) (h : M.Slice (0:ℤ)) :
    h ∈ M.shiftBall R ↔ M.latticeGauge h.val ≤ R := by
  rw [shiftBall,Set.Finite.mem_toFinset]
  change M.gaugeDist (M.latticeReal h.val) (M.latticeReal 1) ≤ max 0 R ↔ _
  rw [gaugeDist_latticeReal,inv_one,mul_one,max_eq_right hR]

theorem shiftBall_size :
    ∃ B : ℝ, 0 < B ∧ ∀ {R : ℝ}, 1 ≤ R →
    (M.shiftBall R).Nonempty ∧ ((M.shiftBall R).card:ℝ) ≤ B*R^M.rowDimension := by
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  refine ⟨3^(Fintype.card M.sliceIndices),by positivity,?_⟩
  intro R hR
  have he := M.fiberBallCount M.zeroFiberOrigin hR
  have hb := M.fiberBall_finite M.zeroFiberOrigin (le_max_left 0 R)
  have hc := Set.ncard_eq_toFinset_card _ hb
  change (M.fiberBall M.zeroFiberOrigin (max 0 R)).ncard = (M.shiftBall R).card at hc
  rw [max_eq_right (zero_le_one.trans hR)] at hc
  rw [hc] at he
  exact ⟨card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < R^M.rowDimension).trans_le he.1)),he.2⟩

/-- Holding the first row fixed, the shift producing the second row is
the quotient of the two row points in the shared fiber. -/
def rowToShift (c : ℤ) (r : M.IncidenceRow) : M.IncidenceRow ≃ M.Slice (0:ℤ) :=
  (M.sliceXY c).trans (M.sliceDifferenceRows (M.sliceYX c r))

theorem rowToShift_symm (c : ℤ) (r : M.IncidenceRow) (h : M.Slice (0:ℤ)) :
    (M.rowToShift c r).symm h = M.rowIdentification c h r := rfl

def rowSeparation (c : ℤ) (r s : M.IncidenceRow) :=
  M.gaugeDist (M.matrixPoint .P (r,c)) (M.matrixPoint .S (s,c))

theorem rowSeparation_eq (c : ℤ) (r s : M.IncidenceRow) :
    M.rowSeparation c r s = M.latticeGauge (M.rowToShift c r s).val := by
  change M.gaugeDist (M.latticeReal (M.sliceYX c r).val)
    (M.latticeReal (M.sliceXY c s).val) = _
  rw [gaugeDist_symm,gaugeDist_latticeReal]
  rfl

def shiftPairMass (C t : ℝ) (c : ℤ) (r s : M.IncidenceRow) :=
  shiftMass (M.shiftBall ((C+1)*t)) (M.rowToShift c r) s

theorem shiftPairMass_nonneg (C t : ℝ) (c : ℤ) (r s : M.IncidenceRow) :
    0 ≤ M.shiftPairMass C t c r s := shiftMass_nonneg _ _ _

theorem shiftPairMass_lower {C : ℝ} (hC : 0 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ (c : ℤ) (r s : M.IncidenceRow),
      M.rowSeparation c r s ≤ C*t → b / t^M.rowDimension ≤ M.shiftPairMass C t c r s := by
  obtain ⟨B,hB,h⟩ := M.shiftBall_size
  refine ⟨(B*(C+1)^M.rowDimension)⁻¹,by positivity,?_⟩
  intro t ht c r s hd
  have hR : 1 ≤ (C+1)*t := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hC) ht
  obtain ⟨hn,hq⟩ := h hR
  rw [M.rowSeparation_eq] at hd
  have hu := (M.mem_shiftBall (zero_le_one.trans hR) (M.rowToShift c r s)).mpr
    (hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
  rw [shiftPairMass,shiftMass,ite_eq_left hu,div_eq_mul_inv,← mul_inv]
  rw [mul_pow,← mul_assoc] at hq
  simpa only [one_div] using one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos.mpr hn)) hq

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Integrate the sign gain after moving the child index to the last coordinate. -/
theorem columnGain_sum {I X R : Type*} [Fintype I]
    {f g : X × R → ℝ} {b : (X × I) × R → ℝ}
    (hf : Summable f) (hg : Summable g) (hb : Summable b)
    (h : ∀ j r, f (j,r) + g (j,r) ≤ ∑ i, b ((j,i),r)) :
    (∑' z, f z) + (∑' z, g z) ≤ ∑' z, b z := by
  let e : (X × R) × I ≃ (X × I) × R := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  have he := e.summable_iff.mpr hb
  rw [← hf.tsum_add hg]
  refine ((hf.add hg).tsum_le_tsum ?_ he.prod).trans_eq (he.tsum_prod.symm.trans (e.tsum_eq b))
  rintro ⟨j,r⟩
  rw [tsum_fintype]
  exact h j r

/-- Telescope over all nonterminal levels and bound the final level separately. -/
theorem columnGain_telescope {K : ℕ} {a q b c : ℕ → ℝ} {B H : ℝ}
    (h₀ : 0 ≤ a 0) (ha : a K ≤ B) (hq : q K ≤ B)
    (hu : ∀ k < K, a k + q k ≤ c k)
    (h : (∑ k ∈ range K, (|a (k+1) - b k| + |b k - c k|)) ≤ H) :
    (∑ k ∈ range (K+1), q k) ≤ 2*B + H := by
  have hs : (∑ k ∈ range K, q k) ≤
      ∑ k ∈ range K, ((a (k+1) - a k) + (|a (k+1) - b k| + |b k - c k|)) := by
    refine sum_le_sum fun k hk => ?_
    linarith only [hu k (mem_range.mp hk),neg_le_abs (a (k+1) - b k),neg_le_abs (b k - c k)]
  rw [sum_add_distrib,sum_range_sub] at hs
  rw [sum_range_succ]
  linarith only [hs,h₀,ha,hq,h]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
  {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E : ℝ} {w : ColumnWeight}

def quarticRow (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (k : ℕ) (j : ℤ) (r s : M.IncidenceRow) :=
  (scale L K k:ℝ) * quarticTrace (M.gridPhysicalGram .P hL K F k j r)
    (M.gridPhysicalGram .S hL K G k j s) (columnDiagonal L K w k j)

theorem quarticRow_nonneg (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (w : ColumnWeight) (k : ℕ) (j : ℤ) (r s : M.IncidenceRow) :
    0 ≤ M.quarticRow hL K F G w k j r s :=
  mul_nonneg (Nat.cast_nonneg _) (quarticTrace_nonneg
    (M.gridPhysicalGram_pos .P hL K F k j r) (M.gridPhysicalGram_pos .S hL K G k j s) _)

def mixedQuarticLayer (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (e : M.GridRelabel) (k : ℕ) (z : ℤ × M.IncidenceRow) :=
  M.quarticRow hL K F G w k z.1 z.2 (e k z.1 z.2)

theorem mixedQuarticLayer_bound (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (hw : ColumnCancellation L K w)
    (e : M.GridRelabel) (hk : k ≤ K) :
    Summable (M.mixedQuarticLayer hL K F G w e k) ∧
      (∑' z, M.mixedQuarticLayer hL K F G w e k z) ≤ 2*C*σ^2*V := by
  obtain ⟨ha,ha'⟩ := M.gridPhysicalGram_square hf hk
  obtain ⟨hb,hb'⟩ := M.gridPhysicalGram_square hg hk
  let T := Equiv.prodCongrRight (e k)
  let A := physicalSquare (M.gridPhysicalGram .P hL K F k) (scale L K k)
  let B := physicalSquare (M.gridPhysicalGram .S hL K G k) (scale L K k)
  have hs := (T.summable_iff (f := B)).mpr hb
  have hu (z : ℤ × M.IncidenceRow) :
      M.mixedQuarticLayer hL K F G w e k z ≤ A z + B (T z) := by
    unfold A B physicalSquare
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (quarticTrace_diagonal_le _ _
      (fun i => hw.bound k hk z.1 _ i.property)) (Nat.cast_nonneg _)
  have ht := (ha.add hs).of_nonneg_of_le (fun _ => M.quarticRow_nonneg _ _ _ _ _ _ _ _ _) hu
  refine ⟨ht,(ht.tsum_le_tsum hu (ha.add hs)).trans ?_⟩
  refine (ha.tsum_add hs).trans_le ?_
  exact (add_le_add ha' ((T.tsum_eq B).trans_le hb')).trans_eq (by ring)

theorem mixedQuarticLayer_gain (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (hw : ColumnCancellation L K w)
    (e : M.GridRelabel) (hk : k < K) :
    M.mixedEnergy hL K F G e k + (∑' z, M.mixedQuarticLayer hL K F G w e k z) ≤
      M.mixedComparison hL K F G (M.comparisonMinus L e) k := by
  refine columnGain_sum (M.mixedEnergy_bound hf hg e hk.le).2.1
    (M.mixedQuarticLayer_bound hf hg hw e hk.le).1
    (M.mixedComparison_bound hf hg (M.comparisonMinus L e) hk).2.1 ?_
  intro j r
  simp only [mixedEnergyLayer,mixedTrace,mixedQuarticLayer,quarticRow,comparisonLayer,
    dite_eq_left hk,← mul_add]
  exact gridColumnSignGain hL hk j hw _ _ (M.gridPhysicalGram_pos .P _ _ _ _ _ _)
    (M.gridPhysicalGram_pos .S _ _ _ _ _ _)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- The mixed quartic bound. The sign gain on the
nonterminal levels telescopes up to the two mixed pairing errors.
The bound on squared Grams also covers grids with only one level. -/
theorem mixedQuartic_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ D : ℝ, 0 ≤ D → ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let a := M.mixedQuarticLayer hL K F G w (M.gridRowMap L K h)
    (∀ k ≤ K, Summable (a k)) ∧
      (∑ k ∈ range (K+1), ∑' z, a k z) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.mixedPairingChange_uniform
  refine ⟨L₀,hL₀,?_⟩
  intro D hD L hL hl C E hC hE
  obtain ⟨H,hH,hb⟩ := h D hD hL hl hC hE
  refine ⟨4*C+H,by positivity,?_⟩
  intro K F G σ V hf hg w hw h hh a
  let e := M.gridRowMap L K h
  have hu (k) (hk : k ≤ K) := M.mixedQuarticLayer_bound hf hg hw e hk
  refine ⟨fun k hk => (hu k hk).1,?_⟩
  refine (columnGain_telescope (a := M.mixedEnergy hL K F G e)
    (b := M.mixedComparison hL K F G (M.comparisonPlus L e))
    (c := M.mixedComparison hL K F G (M.comparisonMinus L e))
    (q := fun k => ∑' z, a k z)
    (M.mixedEnergy_bound hf hg e (Nat.zero_le K)).2.2.1
    (M.mixedEnergy_bound hf hg e le_rfl).2.2.2 (hu K le_rfl).2
    (fun _ hk => M.mixedQuarticLayer_gain hf hg hw e hk) (hb hf hg hh)).trans_eq ?_
  ring

theorem mixedQuartic {D : ℝ} (hD : 0 ≤ D) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {h : M.GridShift}, M.ShiftBound L K D h →
    let a := M.mixedQuarticLayer hL K F G w (M.gridRowMap L K h)
    (∀ k ≤ K, Summable (a k)) ∧
      (∑ k ∈ range (K+1), ∑' z, a k z) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.mixedQuartic_uniform
  exact ⟨L₀,hL₀,h D hD⟩

theorem truncateLevels_mixedQuartic {A : ℝ} (hA : 0 ≤ A) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {h : M.GridShift}, M.ShiftBound L K A h →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let a := M.mixedQuarticLayer hL K P S w (M.gridRowMap L K h)
    (∀ k ≤ K, Summable (a k)) ∧
      (∑ k ∈ range (K+1), ∑' z, a k z) ≤ H*σ^2*V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.truncateLevels_gramEstimates
  obtain ⟨L₂,_,h₂⟩ := M.mixedQuartic hA
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hb⟩ := h₂ hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro D K hD F G hF hf hG hg σ hσ w hw h hh
  exact hb (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ) hw hh

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {L K k : ℕ} {hL : 2 ≤ L} {F G : ℕ → M.EntryKernel} {σ V C E D : ℝ} {w : ColumnWeight}

def shiftQuarticLayer (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (w : ColumnWeight) (D : ℝ) (k : ℕ) (z : ℤ × M.IncidenceRow × M.IncidenceRow) :=
  M.shiftPairMass D (scale L K k) (z.1*scale L K k) z.2.1 z.2.2 *
    M.quarticRow hL K F G w k z.1 z.2.1 z.2.2

theorem shiftQuarticLayer_nonneg (hL : 2 ≤ L) (K : ℕ) (F G : ℕ → M.EntryKernel)
    (w : ColumnWeight) (D : ℝ) (k : ℕ) : 0 ≤ M.shiftQuarticLayer hL K F G w D k :=
  fun _ => mul_nonneg (M.shiftPairMass_nonneg _ _ _ _ _) (M.quarticRow_nonneg _ _ _ _ _ _ _ _ _)

/-- At a fixed column the sum over pairs is the uniform average over
all admissible shifts. One of those shifts dominates the average. -/
theorem shiftQuarticColumn_bound (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (hw : ColumnCancellation L K w)
    (hD : 0 ≤ D) (hk : k ≤ K) (j : ℤ) :
    let t := scale L K k
    let U := M.shiftBall ((D+1)*t)
    let f := fun z => M.shiftQuarticLayer hL K F G w D k (j,z)
    let g := fun h r => M.quarticRow hL K F G w k j r (M.rowIdentification (j*t) h r)
    Summable f ∧ (∑' z, f z) = (U.card:ℝ)⁻¹ * ∑ h ∈ U, ∑' r, g h r ∧
      ∃ h ∈ U, (∑' z, f z) ≤ ∑' r, g h r := by
  intro t U f g
  have ht : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr (truncationScale_pos hL K k)
  obtain ⟨_,_,hball⟩ := M.shiftBall_size
  have hn : U.Nonempty := (hball (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hD) ht)).1
  have hs (h) : Summable (g h) :=
    (M.mixedQuarticLayer_bound hf hg hw (fun _ _ => M.rowIdentification (j*t) h) hk).1.prod_factor j
  obtain ⟨hr,hs',he,hu⟩ := shiftMass_average U hn (M.rowToShift (j*t))
    (M.quarticRow hL K F G w k j) hs
  have hp : Summable f := (summable_prod_of_nonneg
    (show 0 ≤ f from fun _ => M.shiftQuarticLayer_nonneg _ _ _ _ _ _ _ _)).mpr ⟨hr,hs'⟩
  obtain ⟨h,hh,hb⟩ := hu
  exact ⟨hp,hp.tsum_prod.trans he,h,hh,hp.tsum_prod.trans_le hb⟩

/-- Choose a maximizing shift independently in every column. Only
the size condition must hold across different columns. -/
theorem shiftQuarticLayer_bound (hf : M.GramGridEstimates .P hL K F σ V C E)
    (hg : M.GramGridEstimates .S hL K G σ V C E) (hw : ColumnCancellation L K w)
    (hD : 0 ≤ D) :
    ∃ h : M.GridShift, M.ShiftBound L K (D+1) h ∧
    ∀ k ≤ K, Summable (M.shiftQuarticLayer hL K F G w D k) ∧
      (∑' z, M.shiftQuarticLayer hL K F G w D k z) ≤
        ∑' z, M.mixedQuarticLayer hL K F G w (M.gridRowMap L K h) k z := by
  have hu (k) (hk : k ≤ K) (j) := M.shiftQuarticColumn_bound hf hg hw hD hk j
  let h : M.GridShift := fun k j => if hk : k ≤ K then (hu k hk j).2.2.choose else M.zeroFiberOrigin
  have hh (k) (hk : k ≤ K) (j) :
      h k j ∈ M.shiftBall ((D+1)*scale L K k) ∧
      (∑' z, M.shiftQuarticLayer hL K F G w D k (j,z)) ≤
        ∑' r, M.quarticRow hL K F G w k j r (M.rowIdentification (j*scale L K k) (h k j) r) := by
    simp only [h,dite_eq_left hk]
    exact (hu k hk j).2.2.choose_spec
  refine ⟨h,fun k hk j => (M.mem_shiftBall (by positivity) _).mp (hh k hk j).1,?_⟩
  intro k hk
  have hs := (M.mixedQuarticLayer_bound hf hg hw (M.gridRowMap L K h) hk).1
  rw [hs.tsum_prod]
  exact sumCost_product (M.shiftQuarticLayer_nonneg _ _ _ _ _ _ _) hs.prod
    (fun j => ⟨(hu k hk j).1,(hh k hk j).2⟩)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- For shifts of radius (D+1)t the transported probability is
at least b / t^rowDimension on pairs at distance ≤ Dt. The corresponding
average has the same bound as any admissible system in (rq:mixed). -/
theorem shiftAverageLower_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ D : ℝ, 0 ≤ D → ∃ b : ℝ, 0 < b ∧
    (∀ {t : ℝ}, 1 ≤ t → ∀ (c : ℤ) (r s : M.IncidenceRow),
      M.rowSeparation c r s ≤ D*t → b / t^M.rowDimension ≤ M.shiftPairMass D t c r s) ∧
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    let a := M.shiftQuarticLayer hL K F G w D
    (∀ k ≤ K, Summable (a k)) ∧
      (∑ k ∈ range (K+1), ∑' z, a k z) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.mixedQuartic_uniform
  refine ⟨L₀,hL₀,?_⟩
  intro D hD
  obtain ⟨b,hb,hp⟩ := M.shiftPairMass_lower hD
  refine ⟨b,hb,hp,?_⟩
  intro L hL hl C E hC hE
  obtain ⟨H,hH,hu⟩ := h _ (add_nonneg hD zero_le_one) hL hl hC hE
  refine ⟨H,hH,?_⟩
  intro K F G σ V hf hg w hw a
  obtain ⟨h,hh,ha⟩ := M.shiftQuarticLayer_bound hf hg hw hD
  refine ⟨fun k hk => (ha k hk).1,le_trans ?_ (hu hf hg hw hh).2⟩
  exact sum_le_sum fun k hk => (ha k (Nat.le_of_lt_succ (mem_range.mp hk))).2

theorem shiftAverageLower {D : ℝ} (hD : 0 ≤ D) :
    ∃ L₀ b : ℝ, 2 ≤ L₀ ∧ 0 < b ∧
    (∀ {t : ℝ}, 1 ≤ t → ∀ (c : ℤ) (r s : M.IncidenceRow),
      M.rowSeparation c r s ≤ D*t → b / t^M.rowDimension ≤ M.shiftPairMass D t c r s) ∧
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    let a := M.shiftQuarticLayer hL K F G w D
    (∀ k ≤ K, Summable (a k)) ∧
      (∑ k ∈ range (K+1), ∑' z, a k z) ≤ H*σ^2*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.shiftAverageLower_uniform
  obtain ⟨b,hb,hu⟩ := h D hD
  exact ⟨L₀,b,hL₀,hb,hu⟩

theorem truncateLevels_shiftAverageLower {A : ℝ} (hA : 0 ≤ A) :
    ∃ L₀ b : ℝ, 2 ≤ L₀ ∧ 0 < b ∧
    (∀ {t : ℝ}, 1 ≤ t → ∀ (c : ℤ) (r s : M.IncidenceRow),
      M.rowSeparation c r s ≤ A*t → b / t^M.rowDimension ≤ M.shiftPairMass A t c r s) ∧
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let a := M.shiftQuarticLayer hL K P S w A
    (∀ k ≤ K, Summable (a k)) ∧
      (∑ k ∈ range (K+1), ∑' z, a k z) ≤ H*σ^2*V := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.truncateLevels_gramEstimates
  obtain ⟨L₂,b,_,hb,hp,h₂⟩ := M.shiftAverageLower hA
  refine ⟨max L₁ L₂,b,hL₁.trans (le_max_left _ _),hb,hp,?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hv⟩ := h₂ hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro D K hD F G hF hf hG hg σ hσ w hw
  exact hv (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ) hw

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions.GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

structure TargetProduct (t : ℝ) (j : ℤ) (A c D : ℝ) (U W : Finset M.IncidenceRow) : Prop where
  first_size : c*t^M.rowDimension ≤ (U.card:ℝ)
  second_size : c*t^M.rowDimension ≤ (W.card:ℝ)
  first_diam : ∀ r ∈ U, ∀ r' ∈ U, M.observationDistance .P j r' r ≤ A*t
  second_diam : ∀ s ∈ W, ∀ s' ∈ W, M.observationDistance .S j s' s ≤ A*t
  separation : ∀ r ∈ U, ∀ s ∈ W, M.rowSeparation j r s ≤ D*t

/-- Passing from the row average to one target product costs the inverse
of two Gram lower bounds, the shift density and the two size bounds. -/
theorem targetCost_le {L K k : ℕ} (hL : 2 ≤ L) (j : ℤ) (F G : ℕ → M.EntryKernel)
    (w : ColumnWeight) {D a b c A : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hshift : ∀ r s, M.rowSeparation (j*scale L K k) r s ≤ D*scale L K k →
      b / (scale L K k:ℝ)^M.rowDimension ≤
        M.shiftPairMass D (scale L K k) (j*scale L K k) r s)
    {U W : Finset M.IncidenceRow}
    (hU : M.TargetProduct (scale L K k) (j*scale L K k) A c D U W)
    (hF : ∀ r ∈ U, a • targetGram U (parentColumn L K k j) ((scale L K k:ℝ)^M.rowDimension)
      (F k) ≤ M.gridPhysicalGram .P hL K F k j r)
    (hG : ∀ s ∈ W, a • targetGram W (parentColumn L K k j) ((scale L K k:ℝ)^M.rowDimension)
      (G k) ≤ M.gridPhysicalGram .S hL K G k j s) :
    M.targetCost L K F G w k j U W ≤
      (c^2*b*a^2)⁻¹ * ∑ z ∈ U ×ˢ W, M.shiftQuarticLayer hL K F G w D k (j,z) := by
  let t := (scale L K k:ℝ)
  let V := t^M.rowDimension
  let J := parentColumn L K k j
  have ht : 0 < t := Nat.cast_pos.mpr (truncationScale_pos hL K k)
  have hV : 0 < V := pow_pos ht _
  unfold targetCost
  dsimp only
  rw [M.quarticVolume]
  refine quarticVolume_bound U W hV ht.le (productHSCost_nonneg _ _ _ _ _ _ _ _) hb hc ha
    hU.first_size hU.second_size _ ?_
  rintro ⟨r,s⟩ hz
  obtain ⟨hr,hs⟩ := mem_product.mp hz
  have h₁ := hshift r s (hU.separation r hr s hs)
  have h₂ := targetGram_transfer U W J V (F k) (G k) (w k j) ha.le
    (M.gridPhysicalGram_pos .S hL K G k j s) (hF r hr) (hG s hs)
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ ht.le)
    (mul_nonneg ht.le (mul_nonneg (sq_nonneg _) (productHSCost_nonneg _ _ _ _ _ _ _ _)))
    (M.shiftPairMass_nonneg _ _ _ _ _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def testDiameter (A : ℝ) := M.gaugeConstant * (A + A)

theorem testDiameter_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ M.testDiameter A :=
  mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant) (add_nonneg hA hA)

theorem testDiameter_bound {A t : ℝ} {p q g : M.Point ℝ}
    (hp : M.gaugeDist p g ≤ A*t) (hq : M.gaugeDist q g ≤ A*t) :
    M.gaugeDist p q ≤ M.testDiameter A*t := by
  rw [M.gaugeDist_symm q] at hq
  rw [testDiameter,mul_assoc,add_mul]
  exact (M.gaugeDist_triangle _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add hp hq) (zero_le_one.trans M.one_le_gaugeConstant))

def testRowPreimage (side : ProductTileSide) (a : ℤ) (U : Finset M.IncidenceRow) :=
  U.map (M.testRow side a).symm.toEmbedding

theorem mem_testRowPreimage (side : ProductTileSide) (a : ℤ) (U : Finset M.IncidenceRow)
    (r : M.IncidenceRow) :
    r ∈ M.testRowPreimage side a U ↔ M.testRow side a r ∈ U := by
  rw [testRowPreimage,mem_map_equiv,Equiv.symm_symm]

theorem map_testRowPreimage (side : ProductTileSide) (a : ℤ) (U : Finset M.IncidenceRow) :
    (M.testRowPreimage side a U).map (M.testRow side a).toEmbedding = U := by
  ext r
  rw [mem_map_equiv,M.mem_testRowPreimage,Equiv.apply_symm_apply]

def CommonCenter (t A : ℝ) (j : ℤ) (U W : Finset M.IncidenceRow) : Prop :=
  ∃ g : M.Point ℝ, (∀ r ∈ U, M.gaugeDist (M.matrixPoint .P (r,j)) g ≤ A*t) ∧
    ∀ s ∈ W, M.gaugeDist (M.matrixPoint .S (s,j)) g ≤ A*t

variable [M.AxisLaws]

theorem commonCenter_target {t A c : ℝ} {j a : ℤ} {U W : Finset M.IncidenceRow}
    (hU : c*t^M.rowDimension ≤ (U.card:ℝ)) (hW : c*t^M.rowDimension ≤ (W.card:ℝ))
    (h : M.CommonCenter t A (j+a) U W) :
    M.TargetProduct t j (M.testDiameter A) c (M.testDiameter A)
      (M.testRowPreimage .P a U) (M.testRowPreimage .S a W) := by
  obtain ⟨g,hu,hw⟩ := h
  refine ⟨by simpa only [testRowPreimage,card_map] using hU,
    by simpa only [testRowPreimage,card_map] using hW,?_,?_,?_⟩
  · intro r hr u hx
    rw [observationDistance,← M.testEntry_dist .P .P a]
    exact M.testDiameter_bound (hu _ ((M.mem_testRowPreimage _ _ _ _).mp hx))
      (hu _ ((M.mem_testRowPreimage _ _ _ _).mp hr))
  · intro s hs u hx
    rw [observationDistance,← M.testEntry_dist .S .S a]
    exact M.testDiameter_bound (hw _ ((M.mem_testRowPreimage _ _ _ _).mp hx))
      (hw _ ((M.mem_testRowPreimage _ _ _ _).mp hs))
  · intro r hr s hs
    rw [rowSeparation,← M.testEntry_dist .P .S a]
    exact M.testDiameter_bound (hu _ ((M.mem_testRowPreimage _ _ _ _).mp hr))
      (hw _ ((M.mem_testRowPreimage _ _ _ _).mp hs))

/-- At an incidence the two row points are left translates by the
horizontal axes with parameter −(x+y+j). -/
theorem commonCenter_incidence {t A : ℝ} {j x y : ℤ} {U W : Finset M.IncidenceRow}
    {u v : M.Vertical (R := ℤ)} (hr : (x,u) ∈ U) (hs : (y,v) ∈ W)
    (he : M.rowYX ((x,y),u) = M.rowXY ((x,y),v)) (hw : |((x+y+j:ℤ):ℝ)| ≤ A*t)
    (hU : ∀ r ∈ U, ∀ r' ∈ U, M.observationDistance .P j r r' ≤ A*t)
    (hW : ∀ s ∈ W, ∀ s' ∈ W, M.observationDistance .S j s s' ≤ A*t) :
    M.CommonCenter t (M.testDiameter A) j U W := by
  let g := M.latticeReal (M.rowYX ((x,y),u))
  have hp : M.gaugeDist g (M.matrixPoint .P ((x,u),j)) ≤ A*t := by
    rw [M.gaugeDist_symm]
    change M.gaugeDist (M.latticeReal (M.sliceYX j (x,u)).val)
      (M.latticeReal (M.rowYX ((x,y),u))) ≤ _
    rw [M.gaugeDist_latticeReal,M.sliceYX_left_shift x y j u,mul_inv_cancel_right,
      M.latticeGauge_coordinateAxis _ M.yWeight,Int.cast_neg,abs_neg]
    exact hw
  have hq : M.gaugeDist g (M.matrixPoint .S ((y,v),j)) ≤ A*t := by
    rw [M.gaugeDist_symm]
    change M.gaugeDist (M.latticeReal (M.sliceXY j (y,v)).val)
      (M.latticeReal (M.rowYX ((x,y),u))) ≤ _
    rw [he,M.gaugeDist_latticeReal,M.sliceXY_left_shift x y j v,mul_inv_cancel_right,
      M.latticeGauge_coordinateAxis _ M.xWeight,Int.cast_neg,abs_neg]
    exact hw
  exact ⟨g,fun r h => M.testDiameter_bound (hU r h _ hr) hp,
    fun s h => M.testDiameter_bound (hW s h _ hs) hq⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {R X Z Y : Type*}

def mappedWindowEquiv (e : Equiv.Perm R) (U : Finset R) : U ≃ U.map e.toEmbedding where
  toFun r := ⟨e r.val,mem_map.mpr ⟨r.val,r.property,rfl⟩⟩
  invFun s := ⟨e.symm s.val,by
    obtain ⟨r,hr,he⟩ := mem_map.mp s.property
    rw [← he,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    exact hr⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

theorem mappedWindow_apply (e : Equiv.Perm R) (U : Finset R) (r : U) :
    (mappedWindowEquiv e U r).val = e r.val := rfl

theorem entryMatrix_pullback (e : Equiv.Perm R) (z : Equiv.Perm ℤ) (U : Finset R)
    (J : Finset ℤ) (F : R × ℤ → ℂ) :
    entryMatrix U J (F ∘ Equiv.prodCongr e z) =
      (entryMatrix (U.map e.toEmbedding) (J.map z.toEmbedding) F).submatrix
        (mappedWindowEquiv e U) (mappedWindowEquiv z J) := rfl

theorem tileCountingNorm_pullback [Fintype R] [Fintype X] [Fintype Z] [Fintype Y]
    [DecidableEq R] [DecidableEq Z] [DecidableEq Y] (A : Matrix R Z ℂ)
    (e : X ≃ R) (z : Y ≃ Z) :
    tileCountingNorm (A.submatrix e z) ≤ tileCountingNorm A := by
  refine (tileCountingNorm_rows (A.submatrix id z) e.toEmbedding).trans ?_
  change ‖A.submatrix id z‖ ≤ ‖A‖
  rw [← Matrix.l2_opNorm_conjTranspose,← Matrix.l2_opNorm_conjTranspose A]
  exact tileCountingNorm_rows Aᴴ z.toEmbedding

theorem tileProbabilityNorm_pullback (e : Equiv.Perm R) (z : Equiv.Perm ℤ) (U : Finset R)
    (J : Finset ℤ) (F : R × ℤ → ℂ) :
    tileProbabilityNorm (entryMatrix U J (F ∘ Equiv.prodCongr e z)) ≤
      tileProbabilityNorm (entryMatrix (U.map e.toEmbedding) (J.map z.toEmbedding) F) := by
  rw [tileProbabilityNorm_entryMatrix,tileProbabilityNorm_entryMatrix,card_product,card_product,
    card_map,card_map,entryMatrix_pullback]
  exact div_le_div_of_nonneg_right (tileCountingNorm_pullback _ _ _) (Real.sqrt_nonneg _)

private theorem rank_explicit {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℂ) : tileLinearRank A = A.rank := by
  rw [tileLinearRank,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin]

theorem gramChangeRank_pullback (e : Equiv.Perm R) (z : Equiv.Perm ℤ) (U : Finset R)
    (J : Finset ℤ) (F G : R × ℤ → ℂ) :
    gramChangeRank J (F ∘ Equiv.prodCongr e z) (G ∘ Equiv.prodCongr e z) U =
      (tileLinearRank (entryMatrix (U.map e.toEmbedding) (J.map z.toEmbedding) (G-F)) : ℝ) := by
  let A := entryMatrix (U.map e.toEmbedding) (J.map z.toEmbedding) (G-F)
  rw [gramChangeRank,rank_explicit,rank_explicit]
  exact congrArg (fun n : ℕ => (n:ℝ)) (A.rank_submatrix (mappedWindowEquiv e U) (mappedWindowEquiv z J))

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def testTileRows (side : ProductTileSide) (a : ℤ) (s : ℕ) (i : M.ProductTileIndex) :=
  (M.productTileRows side s i).map (M.testRow side a).toEmbedding

def testTileCols (a : ℤ) (s : ℕ) (i : M.ProductTileIndex) :=
  (tileInterval s i.col).map (Equiv.addRight a).toEmbedding

def testTile (side : ProductTileSide) (a : ℤ) (s : ℕ) (i : M.ProductTileIndex) :=
  M.testTileRows side a s i ×ˢ M.testTileCols a s i

theorem mem_testTile (side : ProductTileSide) (a : ℤ) (s : ℕ)
    (i : M.ProductTileIndex) (p : M.MatrixEntry) :
    p ∈ M.testTile side a s i ↔ (M.testEntry side a).symm p ∈ M.productTile side s i := by
  simp only [testTile,testTileRows,testTileCols,mem_product,mem_map_equiv,productTile]
  rfl

theorem testTile_card (side : ProductTileSide) (a : ℤ) (s : ℕ) (i : M.ProductTileIndex) :
    (M.testTile side a s i).card = s^M.homogeneousDimension := by
  rw [testTile,card_product,testTileRows,testTileCols,card_map,card_map]
  exact (card_product _ _).symm.trans (M.productTile_card side s i)

theorem testTile_overlap (side : ProductTileSide) (a : ℤ) {s : ℕ} (hs : 0 < s)
    (S : Finset (ℤ × M.GramTileLabel)) (p : M.MatrixEntry) :
    ((S.filter fun z => p ∈ M.testTile side a s (M.gramTileEquiv z)).card:ℝ) ≤ 1 := by
  let x := (M.testEntry side a).symm p
  obtain ⟨i,_,hi⟩ := M.productTile_partition side hs x.1 x.2
  apply Nat.cast_le_one.mpr
  refine card_le_one.mpr fun u hu v hv => M.gramTileEquiv.injective ?_
  exact (hi _ ((M.mem_testTile _ _ _ _ _).mp (mem_filter.mp hu).2)).trans
    (hi _ ((M.mem_testTile _ _ _ _ _).mp (mem_filter.mp hv).2)).symm

variable [M.AxisLaws]

theorem testTile_point_bound (side : ProductTileSide) (a : ℤ) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (p : M.MatrixEntry) (hp : p ∈ M.testTile side a s i) :
    M.gaugeDist (M.matrixPoint side p)
      (M.latticeReal (M.productTileAnchor side s i) * M.latticeReal (M.testOrigin a).val) ≤
      M.productTileRadius*s := by
  have ht := M.productTile_point_bound side hs i ((M.mem_testTile _ _ _ _ _).mp hp)
  have he := M.testEntry_point side a ((M.testEntry side a).symm p)
  rw [Equiv.apply_symm_apply] at he
  rw [he,M.gaugeDist_mul_right]
  exact ht

theorem testTile_diameter (side : ProductTileSide) (a : ℤ) {s : ℕ} (hs : 0 < s)
    (i : M.ProductTileIndex) (p : M.MatrixEntry) (hp : p ∈ M.testTile side a s i)
    (q : M.MatrixEntry) (hq : q ∈ M.testTile side a s i) :
    M.gaugeDist (M.matrixPoint side p) (M.matrixPoint side q) ≤ M.productTileDiameter*s := by
  have he := M.testEntry_dist side side a ((M.testEntry side a).symm p) ((M.testEntry side a).symm q)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at he
  exact he.trans_le (M.productTile_diameter side hs i ((M.mem_testTile _ _ _ _ _).mp hp)
    ((M.mem_testTile _ _ _ _ _).mp hq))

def testOpConstant := max 1 (M.productWindowNormConstant M.productTileRadius 1)

theorem testTile_norm (side : ProductTileSide) (a : ℤ) {L : ℕ} (hL : 2 ≤ L)
    (K k : ℕ) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 ≤ σ) (j : ℤ) (i : M.GramTileLabel) :
    ‖rowOperator (M.gramTileRows side L K k j i) (parentColumn L K k j)
      ((scale L K k:ℝ)^M.rowDimension)
      (M.testPullback side a (M.gramTileKernel side hL K F σ) k)‖ ≤ M.testOpConstant*σ := by
  let s := scale L K k
  let l := M.gramTileEquiv (j,i)
  let U := M.productTileRows side s l
  let J := tileInterval s l.col
  let G := M.gramTileKernel side hL K F σ k
  have hc : (s:ℝ)^M.rowDimension = (U.card:ℝ) := by rw [← Nat.cast_pow,M.productTileRows_card]
  change ‖rowOperator U J ((s:ℝ)^M.rowDimension)
    (G ∘ Equiv.prodCongr (M.testRow side a) (Equiv.addRight a))‖ ≤ M.testOpConstant*σ
  rw [hc,rowOperator_probability]
  refine (tileProbabilityNorm_pullback (M.testRow side a) (Equiv.addRight a) U J G).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 _) hσ)
  refine M.truncateLevels_window_norm side hL K k F hσ (M.testTileRows side a s l)
    (M.testTileCols a s l) M.productTileRadius_nonneg zero_lt_one _
    (M.testTile_point_bound side a (truncationScale_pos hL K k) l) ?_
  change 1 * (s:ℝ)^M.homogeneousDimension ≤ ((M.testTile side a s l).card:ℝ)
  rw [one_mul,M.testTile_card,Nat.cast_pow]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I J : Type*}

/-- An input satisfies the partition operator bound, the per-level energy
bound and the summed update-rank bound. The two partitions are independent. -/
structure QuarticInput (side : ProductTileSide) (L K : ℕ) (A a σ V : ℝ)
    (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel) : Prop where
  family : M.GramGridFamily side L K A a σ U F
  ranks : ∀ k < K, Summable (M.gramRankLayer L K U F k)
  energy : ∀ k ≤ K, (∑' x, ‖F k x‖^2) ≤ V
  budget : (∑ k ∈ range K, ∑' z, M.gramRankLayer L K U F k z) ≤ V/σ^2

theorem gramGridEstimates_mono {side : ProductTileSide} {L K : ℕ} {hL : 2 ≤ L}
    {F : ℕ → M.EntryKernel} {σ V C E C' E' : ℝ}
    (hf : M.GramGridEstimates side hL K F σ V C E)
    (hC : C ≤ C') (hE : E ≤ E') : M.GramGridEstimates side hL K F σ V C' E' := by
  have hc := mul_le_mul_of_nonneg_right hC (sq_nonneg σ)
  refine ⟨hf.positive,hf.Cpos.trans_le hC,hf.Epos.trans_le hE,hf.energy,?_,?_,?_⟩
  · exact fun k hk h j x => (hf.norm k hk h j x).trans hc
  · intro k hk h
    exact ⟨(hf.lag k hk h).1,(hf.lag k hk h).2.trans
      (mul_le_mul_of_nonneg_right hc hf.positive)⟩
  · exact fun h => ⟨(hf.mean h).1,(hf.mean h).2.trans
      (mul_le_mul_of_nonneg_right hE hf.positive)⟩

variable [M.AxisLaws]

theorem quarticInput_estimates {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
    ∀ {K : ℕ} {σ V : ℝ}, 0 < σ →
    ∀ {U : ℕ → ℤ → I → Finset M.IncidenceRow} {W : ℕ → ℤ → J → Finset M.IncidenceRow}
      {F G : ℕ → M.EntryKernel},
    M.QuarticInput .P L K A a σ V U F → M.QuarticInput .S L K A a σ V W G →
    M.GramGridEstimates .P hL K F σ V C E ∧ M.GramGridEstimates .S hL K G σ V C E := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.gramGridEstimates (I := I) hA ha
  obtain ⟨L₂,_,h₂⟩ := M.gramGridEstimates (I := J) hA ha
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨C',E',_,_,hv⟩ := h₂ hL (max_le_iff.mp hl).2
  refine ⟨max C C',max E E',hC.trans_le (le_max_left _ _),hE.trans_le (le_max_left _ _),?_⟩
  intro K σ V hσ U W F G hf hg
  exact ⟨M.gramGridEstimates_mono (hu .P K hσ U F hf.family hf.ranks hf.energy hf.budget)
      (le_max_left _ _) (le_max_left _ _),
    M.gramGridEstimates_mono (hv .S K hσ W G hg.family hg.ranks hg.energy hg.budget)
      (le_max_right _ _) (le_max_right _ _)⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def testRankConstant := max 1 (M.windowPackingConstant M.productTileDiameter M.productTileRadius)

def testBudgetConstant := M.testRankConstant * M.testOpConstant^2

theorem testOpConstant_one : 1 ≤ M.testOpConstant := le_max_left _ _
theorem testRankConstant_one : 1 ≤ M.testRankConstant := le_max_left _ _
theorem testBudgetConstant_one : 1 ≤ M.testBudgetConstant :=
  one_le_mul_of_one_le_of_one_le M.testRankConstant_one (one_le_pow₀ M.testOpConstant_one)

theorem testRank_sum (side : ProductTileSide) (a : ℤ) {L : ℕ} (hL : 2 ≤ L)
    (K k : ℕ) (F : M.EntryKernel) (σ : ℝ) {W : Finset M.MatrixEntry}
    (hF : M.entrySupported W (M.truncateLevels side hL K F σ (k+1))) :
    let G := M.testPullback side a (M.gramTileKernel side hL K F σ)
    let b := M.gramRankLayer L K (M.gramTileRows side L K) G k
    Summable b ∧ (∑' z, b z) ≤ M.testRankConstant *
      M.layerRankCost side (truncationScale_pos hL K (k+1)) W
        (M.truncateLevels side hL K F σ (k+1)) σ := by
  intro G b
  let s := scale L K (k+1)
  have hs := truncationScale_pos hL K (k+1)
  let T := M.truncateLevels side hL K F σ
  let B := fun z => M.testTileRows side a s (M.gramTileEquiv z)
  let J := fun z => M.testTileCols a s (M.gramTileEquiv z)
  let H := M.layerRankCost side hs W (T (k+1)) σ
  have hn : 0 ≤ b := fun _ => mul_nonneg (by positivity) (gramChangeRank_nonneg _ _ _ _)
  have he (z) : b z = ((B z ×ˢ J z).card:ℝ) *
      M.productUpdateRank (B z) (J z) (T (k+1)) (M.truncateLayer side hs (T (k+1)) σ) := by
    change (s:ℝ)^M.homogeneousDimension *
      gramChangeRank (tileInterval s z.1)
        (T (k+1+1) ∘ Equiv.prodCongr (M.testRow side a) (Equiv.addRight a))
        (T (k+1) ∘ Equiv.prodCongr (M.testRow side a) (Equiv.addRight a))
        (M.productTileRows side s (M.gramTileEquiv z)) =
      ((M.testTile side a s (M.gramTileEquiv z)).card:ℝ) * _
    rw [M.testTile_card,Nat.cast_pow,gramChangeRank_pullback]
    unfold T
    rw [M.truncateLevels_succ side hL K F σ (k+1)]
    rfl
  have hu (S : Finset (ℤ × M.GramTileLabel)) : (∑ z ∈ S, b z) ≤ M.testRankConstant * H := by
    have h := M.truncateLayer_rank_sum S side hs hF σ B J M.productTileDiameter_nonneg zero_le_one
      (fun z => M.testTile_diameter side a hs (M.gramTileEquiv z))
      (M.testTile_overlap side a hs S)
    rw [mul_one] at h
    exact (sum_congr rfl (fun z _ => he z)).trans_le
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (M.layerRankCost_nonneg _ _ _ _ _)))
  exact ⟨summable_of_sum_le hn hu,Real.tsum_le_of_sum_le hn hu⟩

/-- The two partitions of the translated grid inherit the global energy,
operator and update-rank bounds of the fixed truncation grid. -/
theorem testQuarticInput (side : ProductTileSide) (a : ℤ) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ x, ‖F x‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    let G := M.testPullback side a (M.gramTileKernel side hL K F σ)
    M.QuarticInput side L K M.productTileDiameter 1 (M.testOpConstant*σ)
      (M.testBudgetConstant*V) (M.gramTileRows side L K) G := by
  intro V G
  have he (k) (hk : k ≤ K) := M.truncateLevels_gramEnergy side hL hD F hF hmax hσ
    (k+1) (Nat.succ_le_succ hk)
  obtain ⟨_,_,ht⟩ := M.truncate_levels
  have hb := (ht side hL hD F hF hmax hσ).1
  have hr (k) (hk : k < K) := M.testRank_sum side a hL K k F σ (hb (k+1) (by omega)).1
  have hv : 0 ≤ V := (tsum_nonneg (fun x => sq_nonneg _)).trans (he K le_rfl).2
  let e := M.testEntry side a
  refine ⟨⟨?_,(M.gramTileFamily side hL hD F hF hmax hσ).partition,?_⟩,
    fun k hk => (hr k hk).1,?_,?_⟩
  · exact fun k hk => e.summable_iff.mpr (he k hk).1
  · exact fun k _ j i => M.testTile_norm side a hL K k F hσ.le j i
  · intro k hk
    exact (e.tsum_eq (fun x => ‖M.gramTileKernel side hL K F σ k x‖^2)).trans_le
      ((he k hk).2.trans (le_mul_of_one_le_left hv M.testBudgetConstant_one))
  · refine (sum_le_sum fun k hk => (hr k (mem_range.mp hk)).2).trans ?_
    rw [← Finset.mul_sum]
    have hu := (hb (K+1) le_rfl).2.2
    rw [sum_range_succ'] at hu
    have hn := zero_le_one.trans M.testRankConstant_one
    refine (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (M.layerRankCost_nonneg _ _ _ _ _)).trans hu) hn).trans_eq ?_
    have hp := zero_lt_one.trans_le M.testOpConstant_one
    change M.testRankConstant * (V/σ^2) = _
    unfold testBudgetConstant
    field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace NilpotentActions

variable {R : Type*}

theorem rowOperator_pullback (e : Equiv.Perm R) (z : Equiv.Perm ℤ) (U : Finset R)
    (J : Finset ℤ) (V : ℝ) (F : R × ℤ → ℂ) :
    rowOperator U J V (F ∘ Equiv.prodCongr e z) =
      (rowOperator (U.map e.toEmbedding) (J.map z.toEmbedding) V F).submatrix
        (mappedWindowEquiv e U) (mappedWindowEquiv z J) := by
  simp only [rowOperator,weightedKernelMatrix_const,card_map,entryMatrix_pullback,Matrix.submatrix_smul]
  rfl

theorem matrixHSsq_relabel {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    (A : Matrix R Z ℂ) (e : X ≃ R) (z : Y ≃ Z) :
    matrixHSsq (A.submatrix e z) = matrixHSsq A := by
  unfold matrixHSsq
  rw [← e.sum_comp (fun r => ∑ j, ‖A r j‖^2)]
  exact sum_congr rfl fun i _ => z.sum_comp (fun j => ‖A (e i) j‖^2)

theorem productHSCost_pullback (e f : Equiv.Perm R) (z : Equiv.Perm ℤ) (U W : Finset R)
    (J : Finset ℤ) (V V' : ℝ) (F G : R × ℤ → ℂ) (w : ℤ → ℂ) :
    productHSCost U W J V V' (F ∘ Equiv.prodCongr e z) (G ∘ Equiv.prodCongr f z) (w ∘ z) =
      productHSCost (U.map e.toEmbedding) (W.map f.toEmbedding)
        (J.map z.toEmbedding) V V' F G w := by
  have he : Matrix.diagonal (fun j : J => (w ∘ z) j.val) =
      (Matrix.diagonal (fun j : J.map z.toEmbedding => w j.val)).submatrix
        (mappedWindowEquiv z J) (mappedWindowEquiv z J) :=
    (Matrix.submatrix_diagonal_equiv (fun j : J.map z.toEmbedding => w j.val)
      (mappedWindowEquiv z J)).symm
  dsimp only [productHSCost]
  rw [rowOperator_pullback,rowOperator_pullback,he,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,matrixHSsq_relabel]

theorem productHSCost_gram (U W : Finset R) (J : Finset ℤ) (V V' : ℝ)
    (F G : R × ℤ → ℂ) (w : ℤ → ℂ) :
    productHSCost U W J V V' F G w =
      quarticTrace (targetGram U J V F) (targetGram W J V' G)
        (Matrix.diagonal fun z => w z.val) :=
  (quarticTrace_cycle (rowOperator U J V F) (rowOperator W J V' G) _).symm

theorem targetGram_probability_le (U : Finset R) (J : Finset ℤ) {V c : ℝ}
    (hV : 0 < V) (hc : 0 < c) (hU : c*V ≤ (U.card:ℝ)) (F : R × ℤ → ℂ) :
    targetGram U J U.card F ≤ c⁻¹ • targetGram U J V F := by
  rw [targetGram_eq _ _ ((mul_pos hc hV).trans_le hU),targetGram_eq _ _ hV,Finset.smul_sum]
  apply sum_le_sum
  intro r _
  rw [smul_smul,← mul_inv]
  exact psd_smul_mono (rowGram_pos _) (by
    simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hc hV) hU)

theorem productHSCost_probability_le (U W : Finset R) (J : Finset ℤ) {V c : ℝ}
    (hV : 0 < V) (hc : 0 < c) (hU : c*V ≤ (U.card:ℝ)) (hW : c*V ≤ (W.card:ℝ))
    (F G : R × ℤ → ℂ) (w : ℤ → ℂ) :
    productHSCost U W J U.card W.card F G w ≤ (c⁻¹)^2 * productHSCost U W J V V F G w := by
  rw [productHSCost_gram,productHSCost_gram,← quarticTrace_smul]
  exact quarticTrace_mono (targetGram_pos _ _ _ _)
    ((targetGram_pos _ _ _ _).smul (inv_nonneg.mpr hc.le))
    (targetGram_probability_le U J hV hc hU F) (targetGram_probability_le W J hV hc hW G) _

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

/-- Charge each target to a summable nonnegative cost on its points.
Only the membership events of the windows need to be measurable. -/
theorem quarticOverlap_integral {X I : Type*} [Countable X] [MeasurableSpace I]
    (μ : Measure I) (W : I → Finset X) (g : I → ℝ) {f : X → ℝ}
    (hf : 0 ≤ f) (hs : Summable f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : ∀ x, MeasurableSet {i | x ∈ W i})
    (ho : ∀ x, μ {i | x ∈ W i} ≤ ENNReal.ofReal B)
    (hg : ∀ᵐ i ∂μ, g i ≤ A * ∑ x ∈ W i, f x) :
    (∫⁻ i, ENNReal.ofReal (g i) ∂μ) ≤ ENNReal.ofReal (A*B * ∑' x, f x) := by
  let a := fun x => ({i | x ∈ W i} : Set I).indicator (fun _ => ENNReal.ofReal (A*f x))
  have hmeas (x) : Measurable (a x) := measurable_const.indicator (hm x)
  have he : ∀ᵐ i ∂μ, ENNReal.ofReal (g i) ≤ ∑' x, a x i := by
    refine hg.mono fun i hi => (ENNReal.ofReal_le_ofReal hi).trans_eq ?_
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg hA (hf x)),
      tsum_eq_sum (s := W i) (fun x hx => Set.indicator_of_notMem (show i ∉ {i | x ∈ W i} from hx) _)]
    exact sum_congr rfl fun x hx =>
      (Set.indicator_of_mem (show i ∈ {i | x ∈ W i} from hx)
        (fun _ => ENNReal.ofReal (A*f x))).symm
  have hu (x) : (∫⁻ i, a x i ∂μ) ≤ ENNReal.ofReal (A*B*f x) := by
    unfold a
    rw [lintegral_indicator (hm x),setLIntegral_const,
      mul_right_comm A B,ENNReal.ofReal_mul (mul_nonneg hA (hf x))]
    exact mul_le_mul_right (ho x) _
  refine (lintegral_mono_ae he).trans ?_
  rw [lintegral_tsum (fun x => (hmeas x).aemeasurable)]
  refine (tsum_le_tsum (f := fun x => ∫⁻ i, a x i ∂μ)
    (g := fun x => ENNReal.ofReal (A*B*f x)) hu).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (mul_nonneg hA hB) (hf x))
    (hs.mul_left (A*B)),tsum_mul_left]

theorem quarticColumns_sum {J X : Type*} {K : ℕ} {f : ℕ → J × X → ℝ}
    (hf : ∀ k ≤ K, 0 ≤ f k) (hs : ∀ k ≤ K, Summable (f k))
    {A B : ℝ} (hA : 0 ≤ A) (hb : (∑ k ∈ range (K+1), ∑' z, f k z) ≤ B)
    (g : ℕ → J → ℝ≥0∞)
    (hg : ∀ k ≤ K, ∀ j, g k j ≤ ENNReal.ofReal (A*∑' x, f k (j,x))) :
    (∑ k ∈ range (K+1), ∑' j, g k j) ≤ ENNReal.ofReal (A*B) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb hA))
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun k hk => mul_nonneg hA (tsum_nonneg (hf k (Nat.le_of_lt_succ (mem_range.mp hk)))))]
  refine sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  refine (tsum_le_tsum (f := g k) (g := fun j => ENNReal.ofReal (A*∑' x, f k (j,x)))
    (hg k hk')).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hA
    (tsum_nonneg (fun x => hf k hk' (j,x)))) ((hs k hk').prod.mul_left A),
    tsum_mul_left,(hs k hk').tsum_prod]

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal MatrixOrder
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*} [MeasurableSpace I]

/-- At fixed level k and column j the overlap condition counts parameters
whose product contains a given pair of rows. -/
structure TargetWindows (L K : ℕ) (A c D R : ℝ) (μ : ℕ → ℤ → Measure I)
    (U W : ℕ → ℤ → I → Finset M.IncidenceRow) : Prop where
  size : ∀ k ≤ K, ∀ j, ∀ᵐ i ∂μ k j,
    M.TargetProduct (scale L K k) (j*scale L K k) A c D (U k j i) (W k j i)
  measurable : ∀ k ≤ K, ∀ j, ∀ z, MeasurableSet {i | z ∈ U k j i ×ˢ W k j i}
  overlap : ∀ k ≤ K, ∀ j, ∀ z, μ k j {i | z ∈ U k j i ×ˢ W k j i} ≤ ENNReal.ofReal R

def quarticCost (L K : ℕ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (μ : ℕ → ℤ → Measure I) (U W : ℕ → ℤ → I → Finset M.IncidenceRow) :=
  ∑ k ∈ range (K+1), ∑' j, ∫⁻ i,
    ENNReal.ofReal (M.targetCost L K F G w k j (U k j i) (W k j i)) ∂μ k j

variable [M.AxisLaws]

/-- The product overlap estimate converts the measured target sum
to the averaged mixed pairing with no dependence on the parameter space. -/
theorem quartic_estimates_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ A c D R : ℝ, 0 < c → 0 ≤ D → 0 < R →
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TargetWindows L K A c D R μ U W →
      M.quarticCost L K F G w μ U W ≤ ENNReal.ofReal (H*σ^2*V) := by
  obtain ⟨L₁,hL₁,hg'⟩ := M.targetGramLower_uniform
  obtain ⟨L₂,_,hs'⟩ := M.shiftAverageLower_uniform
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro A c D R hc hD hR L hL hl C E hC hE
  obtain ⟨a,ha,hg⟩ := hg' A
  obtain ⟨b,hb,hshift,hs⟩ := hs' D hD
  obtain ⟨H,hH,hu⟩ := hs hL (max_le_iff.mp hl).2 hC hE
  let T := (c^2*b*a^2)⁻¹
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T*R*H,by positivity,?_⟩
  intro K F G σ V hf hg' w hw μ U W ht
  let f := M.shiftQuarticLayer hL K F G w D
  obtain ⟨hsum,hvol⟩ := hu hf hg' hw
  have hg₀ {k : ℕ} := hg .P (K := K) (k := k) hL (max_le_iff.mp hl).1
  have hg₁ {k : ℕ} := hg .S (K := K) (k := k) hL (max_le_iff.mp hl).1
  unfold quarticCost
  rw [show T*R*H*σ^2*V = T*R*(H*σ^2*V) by ring]
  refine quarticColumns_sum (f := f) (fun _ _ => M.shiftQuarticLayer_nonneg _ _ _ _ _ _ _)
    hsum (mul_nonneg hT.le hR.le) hvol _ ?_
  intro k hk j
  let := M.countable_incidenceRow
  refine quarticOverlap_integral (μ k j) (fun i => U k j i ×ˢ W k j i) _
    (fun z => M.shiftQuarticLayer_nonneg hL K F G w D k (j,z)) ((hsum k hk).prod_factor j)
    hT.le hR.le (ht.measurable k hk j) (ht.overlap k hk j) ?_
  refine (ht.size k hk j).mono fun i hi => M.targetCost_le hL j F G w ha hb hc
    (hshift (Nat.one_le_cast.mpr (truncationScale_pos hL K k)) _) hi ?_ ?_
  · exact fun r hr => hg₀ hk j F (hf.energy k hk) (U k j i) r hr (hi.first_diam r hr)
  · exact fun s hs => hg₁ hk j G (hg'.energy k hk) (W k j i) s hs (hi.second_diam s hs)

theorem quartic_estimates {A c D R : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hR : 0 < R) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L →
    ∀ {C E : ℝ}, 0 < C → 0 < E → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {F G : ℕ → M.EntryKernel} {σ V : ℝ},
    M.GramGridEstimates .P hL K F σ V C E → M.GramGridEstimates .S hL K G σ V C E →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TargetWindows L K A c D R μ U W →
      M.quarticCost L K F G w μ U W ≤ ENNReal.ofReal (H*σ^2*V) := by
  obtain ⟨L₀,hL₀,h⟩ := M.quartic_estimates_uniform (I := I)
  exact ⟨L₀,hL₀,h A c D R hc hD hR⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]
    {X Y I : Type*} [MeasurableSpace I]

theorem quarticCost_count [MeasurableSingletonClass I] [Countable I] (L K : ℕ)
    (F G : ℕ → M.EntryKernel) (w : ColumnWeight) (U W : ℕ → ℤ → I → Finset M.IncidenceRow) :
    M.quarticCost L K F G w (fun _ _ => Measure.count) U W =
      ∑ k ∈ range (K+1), ∑' j, ∑' i,
        ENNReal.ofReal (M.targetCost L K F G w k j (U k j i) (W k j i)) := by
  simp only [quarticCost,lintegral_count]

variable [M.AxisLaws]

/-- The quartic estimate. Each input has operator scale σ,
energy budget V and volume-weighted rank budget V/σ². Neither the target
windows nor the parameter measures need agree at different columns. -/
theorem quartic_uniform {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ T c D R : ℝ, 0 < c → 0 ≤ D → 0 < R →
    ∀ {L : ℕ}, 2 ≤ L → L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {σ V : ℝ}, 0 < σ →
    ∀ {P : ℕ → ℤ → X → Finset M.IncidenceRow} {S : ℕ → ℤ → Y → Finset M.IncidenceRow}
      {F G : ℕ → M.EntryKernel},
    M.QuarticInput .P L K A a σ V P F → M.QuarticInput .S L K A a σ V S G →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TargetWindows L K T c D R μ U W →
      M.quarticCost L K F G w μ U W ≤ ENNReal.ofReal (H*σ^2*V) := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.quarticInput_estimates (I := X) (J := Y) hA ha
  obtain ⟨L₂,_,h₂⟩ := M.quartic_estimates_uniform (I := I)
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro T c D R hc hD hR L hL hl
  obtain ⟨C,E,hC,hE,h⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hu⟩ := h₂ T c D R hc hD hR hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro K σ V hσ P S F G hf hg w hw μ U W ht
  obtain ⟨ha,hb⟩ := h hσ hf hg
  exact hu ha hb hw ht

theorem quartic {A a T c D R : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hc : 0 < c)
    (hD : 0 ≤ D) (hR : 0 < R) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ}, 2 ≤ L → L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {K : ℕ} {σ V : ℝ}, 0 < σ →
    ∀ {P : ℕ → ℤ → X → Finset M.IncidenceRow} {S : ℕ → ℤ → Y → Finset M.IncidenceRow}
      {F G : ℕ → M.EntryKernel},
    M.QuarticInput .P L K A a σ V P F → M.QuarticInput .S L K A a σ V S G →
    ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TargetWindows L K T c D R μ U W →
      M.quarticCost L K F G w μ U W ≤ ENNReal.ofReal (H*σ^2*V) := by
  obtain ⟨L₀,hL₀,h⟩ := M.quartic_uniform (I := I) (X := X) (Y := Y) hA ha
  exact ⟨L₀,hL₀,h T c D R hc hD hR⟩

theorem truncateLevels_quartic {T c A R : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hR : 0 < R) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ {w : ColumnWeight}, ColumnCancellation L K w →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TargetWindows L K T c A R μ U W →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let V := M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension
    M.quarticCost L K P S w μ U W ≤ ENNReal.ofReal (H*σ^2*V) := by
  obtain ⟨L₁,hL₁,h₁⟩ := M.truncateLevels_gramEstimates
  obtain ⟨L₂,_,h₂⟩ := M.quartic_estimates (I := I) (A := T) hc hA hR
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L hL hl
  obtain ⟨C,E,hC,hE,hu⟩ := h₁ hL (max_le_iff.mp hl).1
  obtain ⟨H,hH,hv⟩ := h₂ hL (max_le_iff.mp hl).2 hC hE
  refine ⟨H,hH,?_⟩
  intro D K hD F G hF hf hG hg σ hσ w hw μ U W ht
  exact hv (hu .P hD F hF hf hσ) (hu .S hD G hG hg hσ) hw ht

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

def shiftedTestColumn (L K : ℕ) (a : ℤ) (k : ℕ) (j : ℤ) :=
  (parentColumn L K k j).map (Equiv.addRight a).toEmbedding

def testSign (a : ℤ) (w : ColumnWeight) : ColumnWeight :=
  fun k j => w k j ∘ Equiv.addRight a

theorem mem_shiftedTestColumn {L K k : ℕ} {a j z : ℤ} :
    z ∈ shiftedTestColumn L K a k j ↔ z - a ∈ parentColumn L K k j := by
  rw [shiftedTestColumn,mem_map_equiv]
  rfl

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*} [MeasurableSpace I]
    {L K : ℕ} {a : ℤ} {A c R : ℝ} {μ : ℕ → ℤ → Measure I}
    {U W : ℕ → ℤ → I → Finset M.IncidenceRow}

structure TestingWindows (L K : ℕ) (a : ℤ) (A c R : ℝ) (μ : ℕ → ℤ → Measure I)
    (U W : ℕ → ℤ → I → Finset M.IncidenceRow) : Prop where
  size : ∀ k ≤ K, ∀ j, ∀ᵐ i ∂μ k j,
    let t := scale L K k
    c*(t:ℝ)^M.rowDimension ≤ ((U k j i).card:ℝ) ∧
    c*(t:ℝ)^M.rowDimension ≤ ((W k j i).card:ℝ) ∧
    M.CommonCenter t A (j*t+a) (U k j i) (W k j i)
  measurable : ∀ k ≤ K, ∀ j, ∀ z, MeasurableSet {i | z ∈ U k j i ×ˢ W k j i}
  overlap : ∀ k ≤ K, ∀ j, ∀ z, μ k j {i | z ∈ U k j i ×ˢ W k j i} ≤ ENNReal.ofReal R

def testWindowsPreimage (side : ProductTileSide) (a : ℤ)
    (U : ℕ → ℤ → I → Finset M.IncidenceRow) :=
  fun k j i => M.testRowPreimage side a (U k j i)

theorem testWindows_transfer [M.AxisLaws] (h : M.TestingWindows L K a A c R μ U W) :
    M.TargetWindows L K (M.testDiameter A) c (M.testDiameter A) R μ
      (M.testWindowsPreimage .P a U) (M.testWindowsPreimage .S a W) := by
  have he (k j) (z : M.IncidenceRow × M.IncidenceRow) :
      {i | z ∈ M.testWindowsPreimage .P a U k j i ×ˢ M.testWindowsPreimage .S a W k j i} =
      {i | (M.testRow .P a z.1,M.testRow .S a z.2) ∈ U k j i ×ˢ W k j i} := by
    ext i
    simp only [testWindowsPreimage,Set.mem_setOf_eq,mem_product,M.mem_testRowPreimage]
  refine ⟨fun k hk j => (h.size k hk j).mono fun i hi =>
    M.commonCenter_target hi.1 hi.2.1 hi.2.2,?_,?_⟩
  · intro k hk j z
    rw [he]
    exact h.measurable k hk j _
  · intro k hk j z
    rw [he]
    exact h.overlap k hk j _

def testingCost (L K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (k : ℕ) (j : ℤ) (U W : Finset M.IncidenceRow) :=
  (scale L K k:ℝ)^M.homogeneousDimension *
    productHSCost U W (shiftedTestColumn L K a k j) U.card W.card (F k) (G k) (w k j)

def testingQuarticCost (L K : ℕ) (a : ℤ) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (μ : ℕ → ℤ → Measure I) (U W : ℕ → ℤ → I → Finset M.IncidenceRow) :=
  ∑ k ∈ range (K+1), ∑' j, ∫⁻ i,
    ENNReal.ofReal (M.testingCost L K a F G w k j (U k j i) (W k j i)) ∂μ k j

theorem testingCost_le (hL : 2 ≤ L) (k : ℕ) (j a : ℤ) (F G : ℕ → M.EntryKernel)
    (w : ColumnWeight) (U W : Finset M.IncidenceRow) (hc : 0 < c)
    (hU : c*(scale L K k:ℝ)^M.rowDimension ≤ (U.card:ℝ))
    (hW : c*(scale L K k:ℝ)^M.rowDimension ≤ (W.card:ℝ)) :
    M.testingCost L K a F G w k j U W ≤ (c⁻¹)^2 *
      M.targetCost L K (M.testPullback .P a F) (M.testPullback .S a G) (testSign a w) k j
        (M.testRowPreimage .P a U) (M.testRowPreimage .S a W) := by
  dsimp only [testingCost,targetCost,testPullback,testEntry,testSign]
  rw [productHSCost_pullback,M.map_testRowPreimage,M.map_testRowPreimage,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (productHSCost_probability_le U W _
    (pow_pos (Nat.cast_pos.mpr (truncationScale_pos hL K k)) _) hc hU hW _ _ _) (by positivity)

theorem testingQuarticCost_le (hL : 2 ≤ L) (F G : ℕ → M.EntryKernel) (w : ColumnWeight)
    (hc : 0 < c) (h : M.TestingWindows L K a A c R μ U W) :
    M.testingQuarticCost L K a F G w μ U W ≤ ENNReal.ofReal ((c⁻¹)^2) *
      M.quarticCost L K (M.testPullback .P a F) (M.testPullback .S a G) (testSign a w)
        μ (M.testWindowsPreimage .P a U) (M.testWindowsPreimage .S a W) := by
  rw [testingQuarticCost,quarticCost,Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((h.size k hk' j).mono fun i hi => ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (M.testingCost_le hL k j a F G w _ _ hc hi.1 hi.2.1)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
  {I : Type*} [MeasurableSpace I]

/-- Translate the entire test grid by any integer a. At level k
the j-th column starts at j*t+a. With probability masses on the two
testing windows and the column, the quartic bound is uniform in a. -/
theorem quarticTestingWindows_uniform :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ A c R : ℝ, 0 ≤ A → 0 < c → 0 < R →
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (a : ℤ) {w : ColumnWeight}, ColumnCancellation L K (testSign a w) →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TestingWindows L K a A c R μ U W →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    M.testingQuarticCost L K a P S w μ U W ≤ ENNReal.ofReal (H*σ^2*M.bandVolume D) := by
  obtain ⟨L₀,hL₀,h⟩ := M.quartic_uniform (I := I) (X := M.GramTileLabel) (Y := M.GramTileLabel)
    M.productTileDiameter_nonneg zero_lt_one
  refine ⟨L₀,hL₀,?_⟩
  intro A c R hA hc hR L hL hl
  obtain ⟨H,hH,hb⟩ := h (M.testDiameter A) c (M.testDiameter A) R hc
    (M.testDiameter_nonneg hA) hR hL hl
  have hO := M.testOpConstant_one
  have hB := M.testBudgetConstant_one
  refine ⟨(c⁻¹)^2*H*M.testOpConstant^2*M.testBudgetConstant,by positivity,?_⟩
  intro D K hD F G hF hf hG hg σ hσ a w hw μ U W ht P S
  have hv := hb (mul_pos (zero_lt_one.trans_le hO) hσ)
    (M.testQuarticInput .P a hL hD F hF hf hσ)
    (M.testQuarticInput .S a hL hD G hG hg hσ) hw (M.testWindows_transfer ht)
  refine (M.testingQuarticCost_le hL P S w hc ht).trans ((mul_le_mul_right hv _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  unfold bandVolume
  congr 1
  ring

theorem quarticTestingWindows {A c R : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hR : 0 < R) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (a : ℤ) {w : ColumnWeight}, ColumnCancellation L K (testSign a w) →
    ∀ {μ : ℕ → ℤ → Measure I} {U W : ℕ → ℤ → I → Finset M.IncidenceRow},
    M.TestingWindows L K a A c R μ U W →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    M.testingQuarticCost L K a P S w μ U W ≤ ENNReal.ofReal (H*σ^2*M.bandVolume D) := by
  obtain ⟨L₀,hL₀,h⟩ := M.quarticTestingWindows_uniform (I := I)
  exact ⟨L₀,hL₀,h A c R hA hc hR⟩

end NilpotentActions.GradedModel
end
