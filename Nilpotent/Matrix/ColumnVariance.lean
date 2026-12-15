module

public import Nilpotent.Matrix.WindowRanks
public import Nilpotent.Quartic.ConditionalGram

/-!
# Column variance
-/

@[expose] public section

noncomputable section
open Module
open scoped Classical InnerProductSpace
namespace NilpotentActions

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem factorRank_adjoint (A : E →L[ℂ] F) : factorRank A.adjoint = factorRank A :=
  LinearMap.finrank_range_adjoint A.toLinearMap

theorem gramChangeRank_le (B C : E →L[ℂ] F) {r : ℕ} (hr : factorRank (B-C) ≤ r) :
    factorRank (B.adjoint.comp B - C.adjoint.comp C) ≤ 2*r := by
  have he : B.adjoint.comp B - C.adjoint.comp C =
      (B-C).adjoint.comp B + C.adjoint.comp (B-C) := by
    rw [map_sub,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
    abel
  rw [he,two_mul]
  refine (factorRank_add _ _).trans (Nat.add_le_add ?_ ((factorRank_comp_right _ _).trans hr))
  exact (factorRank_comp_left _ _).trans ((factorRank_adjoint _).trans_le hr)

theorem gramChangeRank_opposite (B C : E →L[ℂ] F) {r : ℕ} (hr : factorRank (B-C) ≤ r) :
    factorRank (B.comp B.adjoint - C.comp C.adjoint) ≤ 2*r := by
  have ha : factorRank (B.adjoint-C.adjoint) ≤ r := by
    rwa [← map_sub,factorRank_adjoint]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using gramChangeRank_le B.adjoint C.adjoint ha

/-- Each Gram has norm at most M². The difference has at most 2r nonzero singular values. -/
theorem gramChangeTrace (B C : E →L[ℂ] F) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : factorRank (B-C) ≤ r) :
    nuclearNorm (B.adjoint.comp B - C.adjoint.comp C).toLinearMap ≤ 4*(r:ℝ)*M^2 := by
  let A := B.adjoint.comp B - C.adjoint.comp C
  have hn : ‖A‖ ≤ 2*M^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_adjoint_comp_self,ContinuousLinearMap.norm_adjoint_comp_self,
      ← sq,← sq,two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hB _) (pow_le_pow_left₀ (norm_nonneg _) hC _)
  have hk : (factorRank A : ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast gramChangeRank_le B C hr
  calc
    _ ≤ (factorRank A : ℝ) * ‖A‖ := nuclearNorm_le_rank_mul_norm A.toLinearMap
    _ ≤ 2*(r:ℝ) * (2*M^2) := mul_le_mul hk hn (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem gramChangeTrace_opposite (B C : E →L[ℂ] F) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : factorRank (B-C) ≤ r) :
    nuclearNorm (B.comp B.adjoint - C.comp C.adjoint).toLinearMap ≤ 4*(r:ℝ)*M^2 := by
  have ha : factorRank (B.adjoint-C.adjoint) ≤ r := by
    rwa [← map_sub,factorRank_adjoint]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    gramChangeTrace B.adjoint C.adjoint ((LinearIsometryEquiv.norm_map _ _).trans_le hB)
      ((LinearIsometryEquiv.norm_map _ _).trans_le hC) ha

theorem norm_trace_comp_le_nuclear (A : E →L[ℂ] F) (D : F →L[ℂ] E) :
    ‖LinearMap.trace ℂ E (D.comp A).toLinearMap‖ ≤ ‖D‖ * nuclearNorm A.toLinearMap := by
  have h := norm_trace_adjoint_comp_le A.toLinearMap D.toLinearMap.adjoint
  rw [LinearMap.adjoint_adjoint,LinearMap.adjoint_toContinuousLinearMap,
    LinearIsometryEquiv.norm_map] at h
  exact h

theorem gramChangePairing (B C : E →L[ℂ] F) (D : E →L[ℂ] E) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : factorRank (B-C) ≤ r) :
    ‖LinearMap.trace ℂ E (D.comp (B.adjoint.comp B - C.adjoint.comp C)).toLinearMap‖ ≤
      ‖D‖ * (4*(r:ℝ)*M^2) :=
  (norm_trace_comp_le_nuclear _ D).trans
    (mul_le_mul_of_nonneg_left (gramChangeTrace B C hB hC hr) (norm_nonneg _))

theorem gramChangePairing_opposite (B C : E →L[ℂ] F) (D : F →L[ℂ] F) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : factorRank (B-C) ≤ r) :
    ‖LinearMap.trace ℂ F (D.comp (B.comp B.adjoint - C.comp C.adjoint)).toLinearMap‖ ≤
      ‖D‖ * (4*(r:ℝ)*M^2) :=
  (norm_trace_comp_le_nuclear _ D).trans
    (mul_le_mul_of_nonneg_left (gramChangeTrace_opposite B C hB hC hr) (norm_nonneg _))

section Matrix

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]

theorem factorRank_toEuclideanLin (A : Matrix X Z ℂ) :
    factorRank A.toEuclideanLin.toContinuousLinearMap = A.rank := by
  change finrank ℂ A.toEuclideanLin.range = A.rank
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,← Matrix.rank_eq_finrank_range_toLin]

omit [Fintype X] in
theorem toEuclideanLin_mul {Y : Type*} [Fintype Y] [DecidableEq Y]
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  Matrix.toLpLin_mul_same 2 A B

theorem matrixTraceNuclear (D A : Matrix Z Z ℂ) :
    ‖(D*A).trace‖ ≤ ‖D‖ * nuclearNorm A.toEuclideanLin := by
  have he : LinearMap.trace ℂ (EuclideanSpace ℂ Z) ((D*A).toEuclideanLin) = (D*A).trace :=
    Matrix.trace_toLin_eq (D*A) (EuclideanSpace.basisFun Z ℂ).toBasis
  rw [← he,toEuclideanLin_mul]
  exact norm_trace_comp_le_nuclear A.toEuclideanLin.toContinuousLinearMap
    D.toEuclideanLin.toContinuousLinearMap

private theorem matrixChangeFactorRank (B C : Matrix X Z ℂ) {r : ℕ} (hr : (B-C).rank ≤ r) :
    factorRank (B.toEuclideanLin.toContinuousLinearMap - C.toEuclideanLin.toContinuousLinearMap) ≤ r := by
  rwa [← map_sub,← map_sub,factorRank_toEuclideanLin]

variable [DecidableEq X]

theorem matrixGramChangeRank (B C : Matrix X Z ℂ) {r : ℕ} (hr : (B-C).rank ≤ r) :
    (Bᴴ*B - Cᴴ*C).rank ≤ 2*r := by
  rw [← factorRank_toEuclideanLin,map_sub,toEuclideanLin_mul,toEuclideanLin_mul,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact gramChangeRank_le _ _ (matrixChangeFactorRank B C hr)

theorem matrixGramChangeRank_opposite (B C : Matrix X Z ℂ) {r : ℕ} (hr : (B-C).rank ≤ r) :
    (B*Bᴴ - C*Cᴴ).rank ≤ 2*r := by
  have ha : (Bᴴ-Cᴴ).rank ≤ r := by rwa [← conjTranspose_sub,rank_conjTranspose]
  simpa only [conjTranspose_conjTranspose] using matrixGramChangeRank Bᴴ Cᴴ ha

theorem matrixGramChangeTrace (B C : Matrix X Z ℂ) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : (B-C).rank ≤ r) :
    nuclearNorm (Bᴴ*B - Cᴴ*C).toEuclideanLin ≤ 4*(r:ℝ)*M^2 := by
  rw [map_sub,toEuclideanLin_mul,toEuclideanLin_mul,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact gramChangeTrace B.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
    hB hC (matrixChangeFactorRank B C hr)

theorem matrixGramChangeTrace_opposite (B C : Matrix X Z ℂ) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : (B-C).rank ≤ r) :
    nuclearNorm (B*Bᴴ - C*Cᴴ).toEuclideanLin ≤ 4*(r:ℝ)*M^2 := by
  have ha : (Bᴴ-Cᴴ).rank ≤ r := by rwa [← conjTranspose_sub,rank_conjTranspose]
  simpa only [conjTranspose_conjTranspose] using
    matrixGramChangeTrace Bᴴ Cᴴ ((l2_opNorm_conjTranspose B).trans_le hB)
      ((l2_opNorm_conjTranspose C).trans_le hC) ha

theorem matrixGramChangePairing (B C : Matrix X Z ℂ) (D : Matrix Z Z ℂ) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : (B-C).rank ≤ r) :
    ‖(D * (Bᴴ*B - Cᴴ*C)).trace‖ ≤ ‖D‖ * (4*(r:ℝ)*M^2) :=
  (matrixTraceNuclear D _).trans
    (mul_le_mul_of_nonneg_left (matrixGramChangeTrace B C hB hC hr) (norm_nonneg _))

theorem matrixGramChangePairing_opposite (B C : Matrix X Z ℂ) (D : Matrix X X ℂ) {M : ℝ} {r : ℕ}
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ M) (hr : (B-C).rank ≤ r) :
    ‖(D * (B*Bᴴ - C*Cᴴ)).trace‖ ≤ ‖D‖ * (4*(r:ℝ)*M^2) :=
  (matrixTraceNuclear D _).trans
    (mul_le_mul_of_nonneg_left (matrixGramChangeTrace_opposite B C hB hC hr) (norm_nonneg _))

end Matrix

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq J]

/-- The rectangular trace estimate in counting coordinates. -/
theorem sampleTrace_bound (F B : Matrix X Z ℂ) :
    ‖(Fᴴ * B).trace‖ ≤ ‖B‖ * ((F.rank:ℝ)*‖F‖) := by
  rw [← norm_star,← Matrix.trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  have he : LinearMap.trace ℂ (EuclideanSpace ℂ Z) ((Bᴴ*F).toEuclideanLin) = (Bᴴ*F).trace :=
    Matrix.trace_toLin_eq (Bᴴ*F) (EuclideanSpace.basisFun Z ℂ).toBasis
  rw [← he,toEuclideanLin_mul,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have h := (norm_trace_adjoint_comp_le F.toEuclideanLin B.toEuclideanLin).trans
    (mul_le_mul_of_nonneg_left (nuclearNorm_le_rank_mul_norm F.toEuclideanLin) (norm_nonneg _))
  rw [← factorRank_toEuclideanLin]
  exact h

theorem sampleProduct_rank (U U' : Matrix X J ℂ) (V V' : Matrix Z J ℂ) {r : ℕ}
    (hu : (U-U').rank ≤ r) (hv : (V-V').rank ≤ r) :
    (U*Vᴴ - U'*V'ᴴ).rank ≤ 2*r := by
  have he : U*Vᴴ - U'*V'ᴴ = (U-U')*Vᴴ + U'*(V-V')ᴴ := by
    rw [Matrix.sub_mul,conjTranspose_sub,Matrix.mul_sub]
    abel
  rw [he,two_mul]
  have h := tileLinearRank_add ((U-U')*Vᴴ) (U'*(V-V')ᴴ)
  simp only [tileLinearRank_eq_rank] at h
  exact h.trans (Nat.add_le_add ((rank_mul_le_left _ _).trans hu)
    ((rank_mul_le_right _ _).trans ((rank_conjTranspose _).le.trans hv)))

omit [DecidableEq X] in
theorem sampleProduct_norm (U U' : Matrix X J ℂ) (V V' : Matrix Z J ℂ) {a b : ℝ}
    (hu : ‖U‖ ≤ a) (hu' : ‖U'‖ ≤ a) (hv : ‖V‖ ≤ b) (hv' : ‖V'‖ ≤ b) :
    ‖U*Vᴴ - U'*V'ᴴ‖ ≤ 2*(a*b) := by
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (l2_opNorm_mul U Vᴴ).trans
      (mul_le_mul hu ((l2_opNorm_conjTranspose V).trans_le hv) (norm_nonneg _) ((norm_nonneg _).trans hu))
  · exact (l2_opNorm_mul U' V'ᴴ).trans
      (mul_le_mul hu' ((l2_opNorm_conjTranspose V').trans_le hv') (norm_nonneg _) ((norm_nonneg _).trans hu'))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq J]

theorem sampleDiagonal_norm (s : X → ℂ) (hs : ∀ x, ‖s x‖ ≤ 1) :
    ‖Matrix.diagonal s‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hs

omit [DecidableEq X] in
theorem sampleCut_norm {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (T : Matrix X Y ℂ) (e : R ↪ X) (f : C ↪ Y) : ‖T.submatrix e f‖ ≤ ‖T‖ := by
  have ha : ‖T.submatrix e id‖ ≤ ‖T‖ := tileCountingNorm_rows T e
  have hb : ‖(T.submatrix e id)ᴴ.submatrix f id‖ ≤ ‖(T.submatrix e id)ᴴ‖ :=
    tileCountingNorm_rows _ f
  change ‖(T.submatrix e f)ᴴ‖ ≤ _ at hb
  rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose] at hb
  exact hb.trans ha

def signedSampleProduct (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :=
  Matrix.diagonal u * T * Matrix.diagonal v * S * Matrix.diagonal w

theorem norm_sample_diagonal_right (U : Matrix X Y ℂ) (f : Y → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖U*Matrix.diagonal f‖ ≤ ‖U‖ :=
  (l2_opNorm_mul U (Matrix.diagonal f)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (sampleDiagonal_norm f hf))

set_option maxHeartbeats 600000 in
theorem signedSample_norm (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    {u : X → ℂ} {v : Y → ℂ} {w : Z → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hv : ∀ y, ‖v y‖ ≤ 1) (hw : ∀ z, ‖w z‖ ≤ 1) :
    ‖signedSampleProduct T S u v w‖ ≤ ‖T‖*‖S‖ := by
  let B := Matrix.diagonal u * T
  let D := B * Matrix.diagonal v
  have hB : ‖B‖ ≤ ‖T‖ := (l2_opNorm_mul (Matrix.diagonal u) T).trans
    (mul_le_of_le_one_left (norm_nonneg _) (sampleDiagonal_norm u hu))
  have hD : ‖D‖ ≤ ‖T‖ := (norm_sample_diagonal_right B v hv).trans hB
  exact (norm_sample_diagonal_right (D*S) w hw).trans
    ((l2_opNorm_mul D S).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))

/-- The outer restrictions act on the two indices of F. The third
restriction acts on the index summed out between T and S. -/
theorem signedSample_trace (F : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :
    (Fᴴ * signedSampleProduct T S u v w).trace =
      ∑ z, ∑ x, ∑ y, star (F x z) * (u x * T x y * v y * S y z * w z) := by
  simp only [trace,diag_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply,signedSampleProduct,Matrix.mul_diagonal,Matrix.mul_apply,sum_mul,mul_sum]
  exact sum_congr rfl fun y _ => by rw [Matrix.mul_diagonal,Matrix.diagonal_mul]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq J]

def replacementPiece (F : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) (s t : ℝ) : ℂ :=
  (∑ z, ∑ x, ∑ y, star (F x z) * (u x * T x y * v y * S y z * w z)) /
    ((Real.sqrt s * Real.sqrt t : ℝ) : ℂ)

theorem sampleCap_sqrt {a σ s : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (U : Matrix X J ℂ) (h : tileCountingNorm U ^ 2 ≤ a*σ*s) :
    ‖U‖ ≤ Real.sqrt a * Real.sqrt σ * Real.sqrt s := by
  rw [← Real.sqrt_mul ha,← Real.sqrt_mul (mul_nonneg ha hσ)]
  exact Real.le_sqrt_of_sq_le h

theorem replacementPiece_bound (U U' : Matrix X J ℂ) (V V' : Matrix Z J ℂ)
    (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ) {u : X → ℂ} {v : Y → ℂ} {w : Z → ℂ}
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) (hw : ∀ z, ‖w z‖ ≤ 1)
    {a b s t θ σ C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t)
    (hσ : 0 ≤ σ) (hT : ‖T‖ ≤ θ) (hS : ‖S‖ ≤ C*σ)
    (hU : tileCountingNorm U ^ 2 ≤ a*σ*s) (hU' : tileCountingNorm U' ^ 2 ≤ a*σ*s)
    (hV : tileCountingNorm V ^ 2 ≤ b*σ*t) (hV' : tileCountingNorm V' ^ 2 ≤ b*σ*t)
    {r : ℕ} (hr : (U-U').rank ≤ r) (hr' : (V-V').rank ≤ r) :
    ‖replacementPiece (U*Vᴴ - U'*V'ᴴ) T S u v w s t‖ ≤
      4 * Real.sqrt a * Real.sqrt b * C * θ * σ^2 * r := by
  have hd : 0 < Real.sqrt s * Real.sqrt t := by positivity
  rw [replacementPiece,← signedSample_trace,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,
    div_le_iff₀ hd]
  have hp := (signedSample_norm T S hu hv hw).trans
    (mul_le_mul hT hS (norm_nonneg _) ((norm_nonneg _).trans hT))
  have hf := sampleProduct_norm U U' V V' (sampleCap_sqrt ha hσ U hU)
    (sampleCap_sqrt ha hσ U' hU') (sampleCap_sqrt hb hσ V hV) (sampleCap_sqrt hb hσ V' hV')
  have hq := sampleProduct_rank U U' V V' hr hr'
  refine (sampleTrace_bound _ _).trans ((mul_le_mul hp
    (mul_le_mul (Nat.cast_le.mpr hq) hf (norm_nonneg _) (Nat.cast_nonneg _))
    (by positivity) ((norm_nonneg _).trans hp)).trans_eq ?_)
  push_cast
  linear_combination 4 * Real.sqrt a * Real.sqrt b * C * θ * σ * r * Real.sqrt s * Real.sqrt t *
    Real.sq_sqrt hσ

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z J : Type*} [Fintype J] [DecidableEq J]

theorem sampleEntryNorm_subset [DecidableEq Y] (T : X × Y → ℂ) {B R : Finset X} {D W : Finset Y}
    (hB : B ⊆ R) (hD : D ⊆ W) :
    tileCountingNorm (entryMatrix B D T) ≤ tileCountingNorm (entryMatrix R W T) := by
  let i : B ↪ R :=
    ⟨fun x => ⟨x.val,hB x.property⟩,fun _ _ e => Subtype.ext (congrArg (fun x : R => x.val) e)⟩
  let j : D ↪ W :=
    ⟨fun x => ⟨x.val,hD x.property⟩,fun _ _ e => Subtype.ext (congrArg (fun x : W => x.val) e)⟩
  exact sampleCut_norm (entryMatrix R W T) i j

def replacementSum (R : Finset X) (W : Finset Y) (D : Finset Z)
    (E : Z → X → Y → ℂ) (T : X × Y → ℂ) (S : Y × Z → ℂ)
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) (s t : ℝ) :=
  (∑ z ∈ D, ∑ x ∈ R, ∑ y ∈ W,
      star (E z x y) * (u x * T (x,y) * v y * S (y,z) * w z)) /
    ((Real.sqrt s * Real.sqrt t : ℝ) : ℂ)

def sampleFactorEntry (U V : J → ℂ) := ∑ j, U j * star (V j)

omit [DecidableEq J] in
theorem replacementSum_eq (R : Finset X) (W : Finset Y) (D : Finset Z)
    (E : Z → X → Y → ℂ) (T : X × Y → ℂ) (S : Y × Z → ℂ)
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) (s t : ℝ)
    (U U' : X → J → ℂ) (V V' : Z → J → ℂ)
    (h : ∀ z ∈ D, ∀ x ∈ R, ∀ y ∈ W, E z x y =
      sampleFactorEntry (U x) (V z) - sampleFactorEntry (U' x) (V' z)) :
    replacementSum R W D E T S u v w s t =
    replacementPiece (sampleMatrix R U*(sampleMatrix D V)ᴴ -
      sampleMatrix R U'*(sampleMatrix D V')ᴴ) (entryMatrix R W T) (entryMatrix W D S)
      (fun i => u i.val) (fun i => v i.val) (fun i => w i.val) s t := by
  unfold replacementSum replacementPiece
  congr 1
  simp only [univ_eq_attach]
  rw [← sum_attach D]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_attach R]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_attach W]
  refine sum_congr rfl fun y _ => ?_
  rw [h z.val z.property x.val x.property y.val y.property]
  simp only [sampleFactorEntry,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    sampleMatrix,entryMatrix,Matrix.of_apply]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {n : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


variable (h : M.FactorRun .P hL K W height P σ D) (hn : n ≤ K)


def factorSampleError (P : ℕ → M.EntryKernel) (n : ℕ) (a c : ℤ)
    (z : ℤ) (x y : M.IncidenceRow) :=
  P (n+1) (x,z) - sampleFactorEntry (M.listAtU hL K D (n+1) c x)
    (M.listAtV hL K D (n+1) (M.referenceRow a y) z)

include h hn in
/-- The actual factor uses the column and row of the matrix entry.
On the three pieces, each of its two lists can be evaluated at a
representative of a different piece. -/
theorem factorSampleError_eq {a c j z z₀ : ℤ} {x x₀ y y₀ : M.IncidenceRow}
    (hz : z ∈ sampleColumns (scale L K n) c j)
    (hz₀ : z₀ ∈ sampleColumns (scale L K n) c j)
    (hx : M.sampleLeftLabels hL K n c c x = M.sampleLeftLabels hL K n c c x₀)
    (hy : M.sampleRightLabels hL K n a a c y = M.sampleRightLabels hL K n a a c y₀) :
    M.factorSampleError hL K D P n a c z x y =
      sampleFactorEntry (M.listAtU hL K D (n+1) z₀ x) (M.listAtV hL K D (n+1) x₀ z) -
      sampleFactorEntry (M.listAtU hL K D (n+1) c x)
        (M.listAtV hL K D (n+1) (M.referenceRow a y₀) z) := by
  have h₁ : P (n+1) (x,z) =
      sampleFactorEntry (M.listAtU hL K D (n+1) z x) (M.listAtV hL K D (n+1) x z) :=
    (h.ready (n+1) (Nat.succ_le_succ hn)).1 (x,z)
  have h₂ : M.listAtV hL K D (n+1) (M.referenceRow a y) z =
      M.listAtV hL K D (n+1) (M.referenceRow a y₀) z :=
    M.sampleReferenceV_fixed hL K n D hy false (mem_inter.mp hz).1
  rw [factorSampleError,h₁,M.sampleActualU_fixed hL K n D x hz hz₀,
    M.sampleActualV_fixed hL K n D hx (mem_inter.mp hz).1,h₂]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem sampleCap_nonneg (L C b : ℕ) : 0 ≤ M.sampleCap L C b := by
  have hb : 0 ≤ M.sampleLabelBound C :=
    M.windowPackingConstant_nonneg M.productTileDiameter_nonneg
      ((M.sampleBaseRadius_nonneg C).trans (M.sampleBaseRadius_lt C).le)
  unfold sampleCap
  positivity

/-- T and S include the change to counting coordinates on the whole
window. The signs have modulus at most one, including off the support. -/
structure SampleOperators where
  T : M.IncidenceRow × M.IncidenceRow → ℂ
  S : M.IncidenceRow × ℤ → ℂ
  u : M.IncidenceRow → ℂ
  v : M.IncidenceRow → ℂ
  w : ℤ → ℂ
  left : ∀ x, ‖u x‖ ≤ 1
  middle : ∀ y, ‖v y‖ ≤ 1
  right : ∀ z, ‖w z‖ ≤ 1

def SampleOperators.Bounded {M : GradedModel d} [M.ProductLaws] (G : M.SampleOperators)
    (t : ℕ) (a b c : ℤ) (m : M.Vertical (R := ℤ)) (θ τ : ℝ) : Prop :=
  tileCountingNorm (entryMatrix (M.sampleRectangle t a b m) (M.sampleWindow t a b m) G.T) ≤ θ ∧
  tileCountingNorm (entryMatrix (M.sampleWindow t a b m) (Ico c (c+t)) G.S) ≤ τ

def samplePieceRate (L C : ℕ) (A : ℝ) :=
  4 * Real.sqrt (M.sampleCap L C M.rowDimension) * Real.sqrt (M.sampleCap L C 1) * A

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {n : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


variable (h : M.FactorRun .P hL K W height P σ D) (hn : n ≤ K)

set_option maxHeartbeats 1500000 in
include h hn in
theorem replacementLists_bound {C : ℕ} (hC : 1 ≤ C) {a b c : ℤ} {m : M.Vertical (R := ℤ)}
    (H : M.SampleWindowBounds (scale L K n) C a b c m) (hσ : 0 ≤ σ)
    {G : M.SampleOperators} {θ A : ℝ} (hg : G.Bounded (scale L K n) a b c m θ (A*σ))
    {B Y : Finset M.IncidenceRow} {Z : Finset ℤ}
    (hB : B ⊆ M.sampleRectangle (scale L K n) a b m)
    (hY : Y ⊆ M.sampleWindow (scale L K n) a b m)
    (hZ : Z ⊆ Ico c (c+scale L K n))
    {z₀ : ℤ} (hz : |z₀-c| ≤ (C:ℤ)*scale L K n)
    {r s : M.IncidenceRow} (hr : M.SampledRow (scale L K n) C a b m r)
    (hs : M.SampledRow (scale L K n) C a b m s)
    (E : ℤ → M.IncidenceRow → M.IncidenceRow → ℂ)
    (he : ∀ z ∈ Z, ∀ x ∈ B, ∀ y ∈ Y, E z x y =
      sampleFactorEntry (M.listAtU hL K D (n+1) z₀ x) (M.listAtV hL K D (n+1) r z) -
      sampleFactorEntry (M.listAtU hL K D (n+1) c x) (M.listAtV hL K D (n+1) s z))
    {q : ℕ}
    (hU : (sampleMatrix B (M.listAtU hL K D (n+1) z₀) -
      sampleMatrix B (M.listAtU hL K D (n+1) c)).rank ≤ q)
    (hV : (sampleMatrix Z (M.listAtV hL K D (n+1) r) -
      sampleMatrix Z (M.listAtV hL K D (n+1) s)).rank ≤ q) :
    ‖replacementSum B Y Z E G.T G.S G.u G.v G.w
      ((scale L K n:ℝ)^M.rowDimension) (scale L K n)‖ ≤
      M.samplePieceRate L C A * θ * σ^2 * q := by
  have ht : 0 < (scale L K n:ℝ) := Nat.cast_pos.mpr (truncationScale_pos hL K n)
  have hc : |c-c| ≤ (C:ℤ)*scale L K n := by rw [sub_self,abs_zero]; positivity
  rw [replacementSum_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he]
  exact replacementPiece_bound (sampleMatrix B (M.listAtU hL K D (n+1) z₀))
    (sampleMatrix B (M.listAtU hL K D (n+1) c))
    (sampleMatrix Z (M.listAtV hL K D (n+1) r))
    (sampleMatrix Z (M.listAtV hL K D (n+1) s))
    (entryMatrix B Y G.T) (entryMatrix Y Z G.S)
    (u := fun x => G.u x.val) (v := fun y => G.v y.val) (w := fun z => G.w z.val)
    (fun x => G.left x.val)
    (fun y => G.middle y.val) (fun z => G.right z.val)
    (M.sampleCap_nonneg L C M.rowDimension) (M.sampleCap_nonneg L C 1)
    (pow_pos ht M.rowDimension) ht hσ
    ((sampleEntryNorm_subset G.T hB hY).trans hg.1) ((sampleEntryNorm_subset G.S hY hZ).trans hg.2)
    (M.sampleU_cap hL K n D hn false h hσ H hz hB)
    (M.sampleU_cap hL K n D hn false h hσ H hc hB)
    (M.sampledRow_cap hL K n D hn false h hσ hC H hr hZ)
    (M.sampledRow_cap hL K n D hn false h hσ hC H hs hZ) hU hV

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

private theorem splitDiv {L : Type*} (S : Finset L) (g : L → ℂ) (c : ℂ) :
    (∑ j ∈ S, g j) / c = ∑ j ∈ S, g j / c := by
  simp only [div_eq_mul_inv,sum_mul]

private theorem norm_box_sum {L : Type*} (S : Finset L) (g : L → ℂ) (v : ℝ)
    (hg : ∀ x ∈ S, ‖g x‖ ≤ v) : ‖∑ x ∈ S, g x‖ ≤ S.card*v := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hg).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem sampleBox_bound {X Y Z I J K : Type*}
    (R : I → Finset X) (W : J → Finset Y) (D : K → Finset Z)
    (A : Finset I) (B : Finset J) (C : Finset K)
    (ha : (A : Set I).PairwiseDisjoint R) (hb : (B : Set J).PairwiseDisjoint W)
    (hc : (C : Set K).PairwiseDisjoint D)
    (f : Z → X → Y → ℂ) (c : ℂ) (H : ℝ)
    (h : ∀ k ∈ C, ∀ i ∈ A, ∀ j ∈ B,
      ‖(∑ z ∈ D k, ∑ x ∈ R i, ∑ y ∈ W j, f z x y) / c‖ ≤ H) :
    ‖(∑ z ∈ C.biUnion D, ∑ x ∈ A.biUnion R, ∑ y ∈ B.biUnion W, f z x y) / c‖ ≤
      C.card*(A.card*(B.card*H)) := by
  have he : (∑ z ∈ C.biUnion D, ∑ x ∈ A.biUnion R, ∑ y ∈ B.biUnion W, f z x y) =
      ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, ∑ z ∈ D k, ∑ x ∈ R i, ∑ y ∈ W j, f z x y := by
    simp only [sum_biUnion hc,sum_biUnion ha,sum_biUnion hb]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_comm
  rw [he,splitDiv]
  refine norm_box_sum _ _ _ fun k hk => ?_
  rw [splitDiv]
  refine norm_box_sum _ _ _ fun i hi => ?_
  rw [splitDiv]
  exact norm_box_sum _ _ _ (h k hk i hi)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem replacementSum_cover {X Y Z I J K : Type*}
    (R : Finset X) (W : Finset Y) (D : Finset Z)
    (P : I → Finset X) (Q : J → Finset Y) (L : K → Finset Z)
    (A : Finset I) (B : Finset J) (C : Finset K)
    (ha : A.biUnion P = R) (hb : B.biUnion Q = W) (hc : C.biUnion L = D)
    (hP : (A : Set I).PairwiseDisjoint P) (hQ : (B : Set J).PairwiseDisjoint Q)
    (hL : (C : Set K).PairwiseDisjoint L)
    (E : Z → X → Y → ℂ) (T : X × Y → ℂ) (S : Y × Z → ℂ)
    (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) (s t : ℝ) {H M : ℝ}
    (hH : 0 ≤ H) (hA : (A.card:ℝ) ≤ M) (hB : (B.card:ℝ) ≤ M) (hC : C.card ≤ 2)
    (h : ∀ k ∈ C, ∀ i ∈ A, ∀ j ∈ B, ‖replacementSum (P i) (Q j) (L k) E T S u v w s t‖ ≤ H) :
    ‖replacementSum R W D E T S u v w s t‖ ≤ 2*(M*(M*H)) := by
  rw [← ha,← hb,← hc]
  have hM := (Nat.cast_nonneg _).trans hA
  have hC' : (C.card:ℝ) ≤ 2 := by exact_mod_cast hC
  refine (sampleBox_bound P Q L A B C hP hQ hL
    (fun z x y => star (E z x y) * (u x * T (x,y) * v y * S (y,z) * w z))
    _ H h).trans ?_
  gcongr

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {L : ℕ} (hL : 2 ≤ L) (K : ℕ) {n : ℕ}
variable {J : Type*} [Fintype J] [DecidableEq J] (D : ℕ → M.FactorData J)
variable {P : ℕ → M.EntryKernel} {W : Finset M.MatrixEntry} {height : J → ℕ} {σ : ℝ}


variable (h : M.FactorRun .P hL K W height P σ D) (hn : n ≤ K)


def sampleWindowRate (L C : ℕ) (A : ℝ) :=
  let B := (2*M.sampleLabelBound C)^4
  2*(B*(B*M.samplePieceRate L C A))*M.sampleRankFactor

theorem sampleWindowRate_nonneg (L C : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ M.sampleWindowRate L C A := by
  unfold sampleWindowRate samplePieceRate
  dsimp
  positivity

def replacementError (P : ℕ → M.EntryKernel) (n : ℕ) (a b c : ℤ) (m : M.Vertical (R := ℤ))
    (G : M.SampleOperators) :=
  let t := scale L K n
  replacementSum (M.sampleRectangle t a b m) (M.sampleWindow t a b m) (Ico c (c+t))
    (M.factorSampleError hL K D P n a c) G.T G.S G.u G.v G.w ((t:ℝ)^M.rowDimension) t

private theorem fiber_mem {X I : Type*} {S : Finset X} {f : X → I} {i : I} {x : X}
    (h : x ∈ sampleFiber S f i) : x ∈ S ∧ f x = i := mem_filter.mp h

set_option maxHeartbeats 1200000 in
include h hn in
theorem replacementError_bound {C : ℕ} (hC : 1 ≤ C) (γ : ℤ × ℤ) (b : M.OriginChartIndex)
    (c : ℤ) (hσ : 0 ≤ σ) {θ A : ℝ} (hθ : 0 ≤ θ) (hA : 0 ≤ A) (G : M.SampleOperators)
    (H : M.SampleWindowBounds (scale L K n) C
      (γ.1+b.1.1*scale L K n) (γ.2+b.1.2*scale L K n) c b.2)
    (hg : G.Bounded (scale L K n)
      (γ.1+b.1.1*scale L K n) (γ.2+b.1.2*scale L K n) c b.2 θ (A*σ)) :
    let t := scale L K n
    ‖M.replacementError hL K D P n (γ.1+b.1.1*t) (γ.2+b.1.2*t) c b.2 G‖ ≤
      M.sampleWindowRate L C A * θ * σ^2 *
        M.windowFactorRank .P γ hL K W (M.factorCharges .P hL K D P) (M.sampleBallRadius C) n b := by
  intro t
  let a := γ.1+b.1.1*t
  let y := γ.2+b.1.2*t
  let R := M.sampleRectangle t a y b.2
  let V := M.sampleWindow t a y b.2
  let f := M.sampleLeftLabels hL K n c c
  let g := M.sampleRightLabels hL K n a a c
  let q := M.sampleBudget γ hL K D P W (M.sampleBallRadius C) n b
  have ht : 0 < t := truncationScale_pos hL K n
  have hc : |c-c| ≤ (C:ℤ)*t := by rw [sub_self,abs_zero]; positivity
  have ha : |a-a| ≤ (C:ℤ)*t := by rw [sub_self,abs_zero]; positivity
  obtain ⟨hl,hr⟩ := M.sampleLabels_bound hL K n hC H ha hc
  obtain ⟨hR,hRd,hRn⟩ := sampleFiber_partition R f
  obtain ⟨hV,hVd,hVn⟩ := sampleFiber_partition V g
  obtain ⟨hD,hDd⟩ := sampleColumns_partition ht c
  have hpos : 0 ≤ M.samplePieceRate L C A * θ * σ^2 * q := by
    unfold samplePieceRate
    positivity
  refine (replacementSum_cover R V (Ico c (c+t)) _ _ _ _ _ _
    hR hV (by convert hD using 1; congr 1; funext x y; exact Subsingleton.elim _ _) hRd hVd hDd
    (M.factorSampleError hL K D P n a c) G.T G.S G.u G.v G.w ((t:ℝ)^M.rowDimension) t
    (M := (2*M.sampleLabelBound C)^4) hpos
    (by convert hl using 1; congr 3; funext x y; exact Subsingleton.elim _ _)
    (by convert hr using 1; congr 3; funext x y; exact Subsingleton.elim _ _)
    (sampleColumnLabels_card t c) ?_).trans_eq ?_
  · intro j hj i hi l hl'
    obtain ⟨x₀,hx₀⟩ := hRn i hi
    obtain ⟨y₀,hy₀⟩ := hVn l hl'
    obtain ⟨e,he⟩ := sampleColumns_end ht hj
    have hB : sampleFiber R f i ⊆ R := fun _ h => (fiber_mem h).1
    have hY : sampleFiber V g l ⊆ V := fun _ h => (fiber_mem h).1
    have hZ : sampleColumns t c j ⊆ Ico c (c+t) := inter_subset_left
    have hx : M.SampledRow t C a y b.2 x₀ := Or.inl (hB hx₀)
    have hy : M.SampledRow t C a y b.2 (M.referenceRow a y₀) :=
      Or.inr ⟨y₀,hY hy₀,a,ha,rfl⟩
    have hz := sampleEnd_bound ht hC c e
    obtain ⟨hU,hV'⟩ := M.compareSamples hL K D h hn hC c false (γ := γ) (b := b) H
    refine M.replacementLists_bound hL K D h hn hC H hσ hg hB hY hZ hz hx hy _ ?_
      (hU _ hB _ _ hz hc) (hV' _ hZ _ _ hx hy)
    intro z hzo x hxo r hro
    exact M.factorSampleError_eq hL K D h hn hzo he
      ((fiber_mem hxo).2.trans (fiber_mem hx₀).2.symm)
      ((fiber_mem hro).2.trans (fiber_mem hy₀).2.symm)
  · unfold q sampleBudget sampleWindowRate
    dsimp only
    rw [Nat.cast_mul]
    ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L)

/-- A uniform constant for the passage from any local absolute estimate
to the sum over all levels and a finite family of translated windows. -/
theorem factorWindowCost_bound {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
      (B : M.BandFactorization .P hL K N F σ)
      (S : ℕ → Finset M.OriginChartIndex) (E : ℕ → M.OriginChartIndex → ℝ)
      {a : ℝ}, 0 ≤ a →
      (∀ k ≤ K, ∀ b ∈ S k, E k b ≤ a*M.factorWindowCost .P γ hL A B k b) →
      (∑ k ∈ range (K+1), ∑ b ∈ S k, (scale L K k:ℝ)^M.homogeneousDimension*E k b) ≤
        C*a*M.bandVolume N/σ^2 := by
  obtain ⟨C,hC,h⟩ := M.windowFactorRank_sum .P hL hA
  refine ⟨C*(5/2),by positivity,?_⟩
  intro γ K N F σ B S E a ha hE
  have hr := (h γ K (M.matrixBox N)
    (M.factorCharges .P hL K B.data (M.tileBand .P hL K F σ)) S).trans
    (mul_le_mul_of_nonneg_left B.rankBudget hC)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hr ha).trans_eq (by ring))
  simp only [rankWindowSum,mul_sum]
  refine sum_le_sum fun k hk => sum_le_sum fun b hb => ?_
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (hE k (Nat.le_of_lt_succ (mem_range.mp hk)) b hb) (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L)

/-- The cost of replacing the two factors in the first band. T and S
are the matrices on the two pairs of windows in counting coordinates,
with local bounds θ and Aσ. The constant is uniform in the grid origin,
the kernel, the truncation thresholds and the number of levels. -/
theorem replaceSampleCost {C : ℕ} (hC : 1 ≤ C) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ θ : ℝ},
      0 < σ → 0 ≤ θ → ∀ (U : M.BandFactorization .P hL K N F σ)
      (V : ℕ → Finset M.OriginChartIndex) (c : ℕ → M.OriginChartIndex → ℤ)
      (G : ℕ → M.OriginChartIndex → M.SampleOperators),
      (∀ k ≤ K, ∀ b ∈ V k,
        let t := scale L K k
        let x := γ.1+b.1.1*t
        let y := γ.2+b.1.2*t
        |x+y+c k b| ≤ (C:ℤ)*t ∧ (G k b).Bounded t x y (c k b) b.2 θ (A*σ)) →
      (∑ k ∈ range (K+1), ∑ b ∈ V k,
        let t := scale L K k
        (t:ℝ)^M.homogeneousDimension *
          ‖M.replacementError hL K U.data (M.tileBand .P hL K F σ) k
            (γ.1+b.1.1*t) (γ.2+b.1.2*t) (c k b) b.2 (G k b)‖) ≤ B*θ*M.bandVolume N := by
  have hR := (M.sampleBaseRadius_nonneg C).trans (M.sampleBaseRadius_lt C).le
  obtain ⟨B,hB,h⟩ := M.factorWindowCost_bound hL hR
  have hc := M.sampleWindowRate_nonneg L C hA
  refine ⟨B*M.sampleWindowRate L C A,mul_nonneg hB hc,?_⟩
  intro γ K N F σ θ hσ hθ U V c G hG
  let E := fun k (b : M.OriginChartIndex) =>
    ‖M.replacementError hL K U.data (M.tileBand .P hL K F σ) k
      (γ.1+b.1.1*scale L K k) (γ.2+b.1.2*scale L K k) (c k b) b.2 (G k b)‖
  refine (h γ U V E (a := M.sampleWindowRate L C A * θ * σ^2) (by positivity) ?_).trans_eq ?_
  · intro k hk b hb
    obtain ⟨hz,hg⟩ := hG k hk b hb
    exact M.replacementError_bound hL K U.data U.run hk hC γ b (c k b) hσ.le hθ hA
      (G k b) (M.sampleWindow_bounds (truncationScale_pos hL K k) hC hz b.2) hg
  · field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Each window reads a subset of the same nonnegative field. No
injectivity across distinct windows is required. -/
theorem sum_of_sampled_mass {I X P : Type*} [DecidableEq P] (U : Finset I) (V : Finset P)
    (S : I → Finset X) (e : I → X → P) (mass : P → ℝ) (E : I → X → ℝ)
    (hm : ∀ p, 0 ≤ mass p) (hoff : ∀ p ∉ V, mass p = 0)
    (he : ∀ i ∈ U, Set.InjOn (e i) (S i))
    (hE : ∀ i ∈ U, ∀ x ∈ S i, E i x ≤ mass (e i x))
    {C : ℝ} (hc : ∀ p ∈ V, ((U.filter fun i => p ∈ (S i).image (e i)).card:ℝ) ≤ C) :
    (∑ i ∈ U, ∑ x ∈ S i, E i x) ≤ C * ∑ p ∈ V, mass p := by
  let F := fun i => (S i).image (e i)
  have hw (i) (hi : i ∈ U) : (∑ x ∈ S i, E i x) ≤ ∑ p ∈ V, if p ∈ F i then mass p else 0 := by
    refine (sum_le_sum (hE i hi)).trans_eq ?_
    rw [← sum_image (he i hi),← sum_filter]
    symm
    apply sum_subset
    · exact fun _ hp => (mem_filter.mp hp).2
    · intro p hp hh
      exact hoff p (fun h => hh (mem_filter.mpr ⟨h,hp⟩))
  refine (sum_le_sum hw).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc p hp) (hm p)

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem sampleUnit_overlap {X : Type*} (γ : ℤ × ℤ) {A : ℝ} (hA : 0 ≤ A)
    (U : Finset M.OriginChartIndex) (S : M.OriginChartIndex → Finset X)
    (e : M.OriginChartIndex → X → M.MatrixEntry)
    (h : ∀ b ∈ U, ∀ x ∈ S b, M.gaugeDist (M.matrixPoint .P (e b x))
      (M.latticeReal (M.sampleGridAnchor 1 γ b)) ≤ A*↑(1:ℕ)) (p : M.MatrixEntry) :
    ((U.filter fun i => p ∈ (S i).image (e i)).card:ℝ) ≤ M.sampleOverlap A := by
  refine M.sampleGrid_overlap (t := 1) (by decide) γ hA (M.matrixPoint .P p) _ ?_
  intro b hb
  obtain ⟨hbU,hp⟩ := mem_filter.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rw [M.gaugeDist_symm]
  exact h b hbU x hx

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y J : Type*} [Fintype J]

theorem matrixHSsq_sampleMatrix (S : Finset X) (U : X → J → ℂ) :
    matrixHSsq (sampleMatrix S U) = ∑ x ∈ S, ∑ j, ‖U x j‖^2 := by
  rw [matrixHSsq,← sum_attach S (fun x => ∑ j, ‖U x j‖^2),univ_eq_attach]
  exact sum_congr rfl fun _ _ => rfl

theorem sampleHS_trace [Fintype X] [Fintype Y] (T : Matrix X Y ℂ) (U : Matrix X J ℂ) :
    matrixHSsq (Tᴴ*U) = (U*Uᴴ*(T*Tᴴ)).trace.re := by
  rw [matrixHSsq_trace,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc U Uᴴ,Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

theorem sampleHS_bound [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq J]
    (T : Matrix X Y ℂ) (U : Matrix X J ℂ) {θ : ℝ} (ht : ‖T‖ ≤ θ) :
    matrixHSsq (Tᴴ*U) ≤ θ^2*matrixHSsq U := by
  refine (matrixHSsq_mul_le Tᴴ U).trans (mul_le_mul_of_nonneg_right ?_ (matrixHSsq_nonneg U))
  change ‖Tᴴ‖^2 ≤ θ^2
  rw [l2_opNorm_conjTranspose]
  exact pow_le_pow_left₀ (norm_nonneg _) ht _

theorem sampleHS_right_trace [Fintype X] [Fintype Y] (S : Matrix X Y ℂ) (V : Matrix Y J ℂ) :
    matrixHSsq (S*V) = (V*Vᴴ*(Sᴴ*S)).trace.re := by
  simpa only [conjTranspose_conjTranspose] using sampleHS_trace Sᴴ V

theorem sampleHS_right_bound [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq J]
    (S : Matrix X Y ℂ) (V : Matrix Y J ℂ) {τ : ℝ} (hs : ‖S‖ ≤ τ) :
    matrixHSsq (S*V) ≤ τ^2*matrixHSsq V :=
  (matrixHSsq_mul_le S V).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hs _) (matrixHSsq_nonneg _))

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
variable (B : M.BandFactorization .P hL K N F σ)
variable (γ : ℤ × ℤ) (U : Finset M.OriginChartIndex)

def terminalMass (p : M.MatrixEntry) :=
  M.listFieldMass .P hL K (fun n => (B.data n).U) (fun n => (B.data n).V) (K+1) p

theorem terminalMass_off {p : M.MatrixEntry} (hp : p ∉ M.activePoints .P hL K (M.matrixBox N) (K+1)) :
    M.terminalMass hL B p = 0 := by
  have h := B.run
  refine M.listFieldMass_off .P hL K _ _ (M.matrixBox N) ?_ ?_ ?_ ?_ hp
  · intro i x
    rw [h.initial]
    rfl
  · intro i z
    rw [h.initial]
    rfl
  · exact fun k i hi x => congrFun (M.factorRun_off .P hL K _ h k i hi).1 x
  · exact fun k i hi z => congrFun (M.factorRun_off .P hL K _ h k i hi).2.1 z

set_option maxHeartbeats 1000000 in
theorem terminalSample_mass {X : Type*} {A : ℝ} (hA : 0 ≤ A)
    (S : M.OriginChartIndex → Finset X) (e : M.OriginChartIndex → X → M.MatrixEntry)
    (f : M.OriginChartIndex → X → M.FactorSlot .P hL K (M.matrixBox N) → ℂ)
    (he : ∀ i ∈ U, Set.InjOn (e i) (S i))
    (hc : ∀ i ∈ U, ∀ x ∈ S i, M.gaugeDist (M.matrixPoint .P (e i x))
      (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤ A*↑(1:ℕ))
    (hf : ∀ i ∈ U, ∀ x ∈ S i, (∑ j, ‖f i x j‖^2) ≤ M.terminalMass hL B (e i x)) :
    (∑ i ∈ U, matrixHSsq (sampleMatrix (S i) (f i))) ≤
      M.sampleOverlap A * (30*M.bandVolume N/σ) := by
  have ha : 0 ≤ M.sampleOverlap A :=
    M.matrixBallConstant_nonneg (mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant)
      (add_nonneg M.productTileRadius_nonneg hA))
  simp only [matrixHSsq_sampleMatrix]
  refine (sum_of_sampled_mass U (M.activePoints .P hL K (M.matrixBox N) (K+1))
    S e (M.terminalMass hL B) (fun i x => ∑ j, ‖f i x j‖^2) ?_ ?_ he hf
    (fun p _ => M.sampleUnit_overlap γ hA U S e hc p)).trans
      (mul_le_mul_of_nonneg_left (B.massBudget _ le_rfl) ha)
  · exact M.listFieldMass_nonneg .P hL K (fun n => (B.data n).U) (fun n => (B.data n).V) (K+1)
  · exact fun p hp => M.terminalMass_off hL B hp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
variable (B : M.BandFactorization .P hL K N F σ)
variable (γ : ℤ × ℤ) (U : Finset M.OriginChartIndex)

theorem terminalLeft_mass {A : ℝ} (hA : 0 ≤ A)
    (R : M.OriginChartIndex → Finset M.IncidenceRow) (z : M.OriginChartIndex → ℤ)
    (hc : ∀ i ∈ U, ∀ r ∈ R i, M.gaugeDist (M.matrixPoint .P (r,z i))
      (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤ A*↑(1:ℕ)) :
    (∑ i ∈ U, matrixHSsq (sampleMatrix (R i) (M.listAtU hL K B.data (K+1) (z i)))) ≤
      M.sampleOverlap A * (30*M.bandVolume N/σ) := by
  refine M.terminalSample_mass hL B γ U hA R (fun i x => (x,z i))
    (fun i => M.listAtU hL K B.data (K+1) (z i)) ?_ hc ?_
  · exact fun i _ _ _ _ _ he => congrArg Prod.fst he
  · intro i hi x hx
    unfold terminalMass listFieldMass
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem terminalRight_mass {A : ℝ} (hA : 0 ≤ A)
    (R : M.OriginChartIndex → Finset ℤ) (z : M.OriginChartIndex → M.IncidenceRow)
    (hc : ∀ i ∈ U, ∀ r ∈ R i, M.gaugeDist (M.matrixPoint .P (z i,r))
      (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤ A*↑(1:ℕ)) :
    (∑ i ∈ U, matrixHSsq (sampleMatrix (R i) (M.listAtV hL K B.data (K+1) (z i)))) ≤
      M.sampleOverlap A * (30*M.bandVolume N/σ) := by
  refine M.terminalSample_mass hL B γ U hA R (fun i x => (z i,x))
    (fun i => M.listAtV hL K B.data (K+1) (z i)) ?_ hc ?_
  · exact fun i _ _ _ _ _ he => congrArg Prod.snd he
  · intro i hi x hx
    unfold terminalMass listFieldMass
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

open Matrix
open scoped Matrix.Norms.L2Operator

def terminalRectangle (γ : ℤ × ℤ) (i : M.OriginChartIndex) :=
  M.sampleRectangle 1 (γ.1+i.1.1) (γ.2+i.1.2) i.2

def terminalWindow (γ : ℤ × ℤ) (i : M.OriginChartIndex) :=
  M.sampleWindow 1 (γ.1+i.1.1) (γ.2+i.1.2) i.2

theorem terminalWindow_single (γ : ℤ × ℤ) (i : M.OriginChartIndex) :
    ∃ w, M.terminalWindow γ i = {w} := by
  apply card_eq_one.mp
  simp [terminalWindow,M.sampleWindow_card]

def terminalColumn (c : ℤ) := Ico c (c+1)

variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
variable (B : M.BandFactorization .P hL K N F σ)
variable (γ : ℤ × ℤ) (U : Finset M.OriginChartIndex)

variable (c z : M.OriginChartIndex → ℤ) (r : M.OriginChartIndex → M.IncidenceRow)
variable (G : M.OriginChartIndex → M.SampleOperators)

def terminalLeftEnergy (i : M.OriginChartIndex) :=
  matrixHSsq ((entryMatrix (M.terminalRectangle γ i) (M.terminalWindow γ i) (G i).T)ᴴ *
    sampleMatrix (M.terminalRectangle γ i) (M.listAtU hL K B.data (K+1) (z i)))

def terminalRightEnergy (i : M.OriginChartIndex) :=
  matrixHSsq (entryMatrix (M.terminalWindow γ i) (terminalColumn (c i)) (G i).S *
    sampleMatrix (terminalColumn (c i)) (M.listAtV hL K B.data (K+1) (r i)))

set_option maxHeartbeats 1000000 in
theorem terminalEnergy_le {A θ τ : ℝ} (hA : 0 ≤ A)
    (hg : ∀ i ∈ U, (G i).Bounded 1 (γ.1+i.1.1) (γ.2+i.1.2) (c i) i.2 θ τ)
    (hLft : ∀ i ∈ U, ∀ x ∈ M.terminalRectangle γ i, M.gaugeDist (M.matrixPoint .P (x,z i))
      (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤ A*↑(1:ℕ))
    (hRgt : ∀ i ∈ U, ∀ w ∈ terminalColumn (c i), M.gaugeDist (M.matrixPoint .P (r i,w))
      (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤ A*↑(1:ℕ)) :
    (∑ i ∈ U, M.terminalLeftEnergy hL B γ z G i) ≤
      θ^2*(M.sampleOverlap A * (30*M.bandVolume N/σ)) ∧
    (∑ i ∈ U, M.terminalRightEnergy hL B γ c r G i) ≤
      τ^2*(M.sampleOverlap A * (30*M.bandVolume N/σ)) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (M.terminalLeft_mass hL B γ U hA (M.terminalRectangle γ) z hLft) (sq_nonneg θ))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    exact sampleHS_bound (entryMatrix (M.terminalRectangle γ i) (M.terminalWindow γ i) (G i).T)
      _ (hg i hi).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (M.terminalRight_mass hL B γ U hA (fun i => terminalColumn (c i)) r hRgt) (sq_nonneg τ))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    exact sampleHS_right_bound (entryMatrix (M.terminalWindow γ i) (terminalColumn (c i)) (G i).S)
      _ (hg i hi).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
variable (B : M.BandFactorization .P hL K N F σ)
variable (γ : ℤ × ℤ) (U : Finset M.OriginChartIndex)

variable (c z : M.OriginChartIndex → ℤ) (r : M.OriginChartIndex → M.IncidenceRow)
variable (G : M.OriginChartIndex → M.SampleOperators)

/-- At t = 1 the column interval and the right window are singletons.
The old column z may vary with the window, and r may be the reference
row at any old horizontal endpoint within the prescribed distance. -/
theorem terminalFrozenEnergy {C : ℕ} (hC : 1 ≤ C) (hσ : 0 < σ)
    {θ A : ℝ}
    (hg : ∀ i ∈ U, (G i).Bounded 1 (γ.1+i.1.1) (γ.2+i.1.2) (c i) i.2 θ (A*σ))
    (hh : ∀ i ∈ U,
      let a := γ.1+i.1.1
      let b := γ.2+i.1.2
      |a+b+c i| ≤ (C:ℤ) ∧ |z i-c i| ≤ (C:ℤ) ∧ M.SampledRow 1 C a b i.2 (r i)) :
    let D := M.sampleOverlap (M.sampleBallRadius C)*30
    (∑ i ∈ U, M.terminalLeftEnergy hL B γ z G i) ≤ D*θ^2*M.bandVolume N/σ ∧
    (∑ i ∈ U, M.terminalRightEnergy hL B γ c r G i) ≤ D*A^2*σ*M.bandVolume N := by
  intro D
  have hR := (M.sampleBaseRadius_nonneg C).trans (M.sampleBaseRadius_lt C).le
  have hw (i) (hi : i ∈ U) : M.SampleWindowBounds 1 C (γ.1+i.1.1)
      (γ.2+i.1.2) (c i) i.2 := by
    apply M.sampleWindow_bounds (by decide) hC
    simpa only [Nat.cast_one,mul_one] using (hh i hi).1
  have hin (i : M.OriginChartIndex) (p : M.MatrixEntry)
      (h : M.matrixPoint .P p ∈ M.sampleBall 1 C (γ.1+i.1.1) (γ.2+i.1.2) i.2) :
      M.gaugeDist (M.matrixPoint .P p) (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤
        M.sampleBallRadius C*↑(1:ℕ) := by
    rw [sampleGridAnchor,Nat.cast_one,mul_one,mul_one]
    exact le_of_lt h
  have hl (i) (hi : i ∈ U) (x) (hx : x ∈ M.terminalRectangle γ i) :=
    hin i (x,z i) ((hw i hi).leftPoint x hx (z i)
      (by simpa only [Nat.cast_one,mul_one] using (hh i hi).2.1))
  have hr (i) (hi : i ∈ U) (w) (hw' : w ∈ terminalColumn (c i)) :
      M.gaugeDist (M.matrixPoint .P (r i,w)) (M.latticeReal (M.sampleGridAnchor 1 γ i)) ≤
        M.sampleBallRadius C*↑(1:ℕ) := by
    have he := mem_Ico.mp hw'
    exact hin i _ (M.sampledRow_ball (hw i hi) (hh i hi).2.2
      (sample_offset_le hC (mem_Ico.mpr (by omega))))
  obtain ⟨ha,hb⟩ := M.terminalEnergy_le hL B γ U c z r G hR hg hl hr
  exact ⟨ha.trans_eq (by unfold D; ring),hb.trans_eq (by unfold D; field_simp)⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) (K N : ℕ)

private theorem rank_explicit {R Z : Type*} [Fintype R] [Fintype Z] [DecidableEq Z]
    (A : Matrix R Z ℂ) : tileLinearRank A = A.rank := by
  rw [tileLinearRank,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.rank_eq_finrank_range_toLin]

/-- At each positive transition, every tile contributing to the change
of the second operator meets the ball about the window anchor. -/
theorem companionRank_window {G : M.EntryKernel} (hG : M.entrySupported (M.matrixBox N) G)
    (τ : ℝ) {k : ℕ} (hk : k ≠ 0) {A : ℝ} {b : M.OriginChartIndex}
    (Y : Finset M.IncidenceRow) (Z : Finset ℤ)
    (hp : ∀ p ∈ Y ×ˢ Z, M.gaugeDist (M.matrixPoint .S p)
      (M.latticeReal (M.sampleGridAnchor (scale L K k) γ b)) ≤ A*scale L K k) :
    let S := M.truncateLevels .S hL K G τ
    (entryMatrix Y Z (S (k+1)) - entryMatrix Y Z (S k)).rank ≤
      M.companionWindowCost .S γ hL A N K G τ k b := by
  intro S
  have h := M.productWindow_update_rank .S (truncationScale_pos hL K k) Y Z
    (M.truncateLevels_active .S hL K (M.matrixBox N) hG τ k) τ
  have he : entryMatrix Y Z (S (k+1)) - entryMatrix Y Z (S k) =
      -entryMatrix Y Z (S k - M.truncateLayer .S (truncationScale_pos hL K k) (S k) τ) := by
    ext y z
    simp [entryMatrix,S,M.truncateLevels_succ]
  rw [he,matrixRankNeg,companionWindowCost,windowChangeRank,
    if_neg hk,windowCurrent,hitWeight]
  have h₁ : (entryMatrix Y Z (S k - M.truncateLayer .S (truncationScale_pos hL K k) (S k) τ)).rank ≤
      ∑ i ∈ M.activeTiles .S hL K (M.matrixBox N) k,
        if i ∈ M.meetingTiles .S (truncationScale_pos hL K k) (Y ×ˢ Z)
          then M.deletedTileRank .S (scale L K k) i (S k) τ else 0 := by
    rw [rank_explicit] at h
    exact h
  refine h₁.trans (sum_le_sum fun i _ => ?_)
  by_cases hi : i ∈ M.meetingTiles .S (truncationScale_pos hL K k) (Y ×ˢ Z)
  · obtain ⟨p,hp',hi'⟩ := (M.mem_meetingTiles .S _ _ i).mp hi
    have hh : M.windowTileHit .S γ A (scale L K k) b i := ⟨p,hi',hp p hp'⟩
    rw [if_pos hi,if_pos hh,M.updateRank_truncate]
  · rw [if_neg hi]
    exact Nat.zero_le _

end NilpotentActions.GradedModel
end

noncomputable section
open Matrix Finset
open scoped Classical
namespace NilpotentActions

variable {Y Z : Type*}

theorem sampleRank_scaled (W : Finset Y) (D : Finset Z) (S S' : Y × Z → ℂ)
    (a : ℂ) :
    (entryMatrix W D (a • S) - entryMatrix W D (a • S')).rank ≤
      (entryMatrix W D S - entryMatrix W D S').rank := by
  have he : entryMatrix W D (a • S) - entryMatrix W D (a • S') =
      a • (entryMatrix W D S - entryMatrix W D S') := by
    ext i j
    simp [entryMatrix,mul_sub]
  rw [he]
  by_cases h : a = 0
  · simp [h]
  · exact (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h)).le

end NilpotentActions
end

noncomputable section
open Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

theorem sampleEnergy_change_op (S S' : Matrix X Y ℂ) (V : Matrix Y J ℂ)
    {a : ℝ} {r : ℕ} (hs : ‖S‖ ≤ a) (hs' : ‖S'‖ ≤ a) (hr : (S-S').rank ≤ r) :
    |matrixHSsq (S*V) - matrixHSsq (S'*V)| ≤ ‖V‖^2 * (4*(r:ℝ)*a^2) := by
  have h := matrixGramChangePairing S S' (V*Vᴴ) hs hs' hr
  rw [Matrix.mul_sub,trace_sub] at h
  rw [sampleHS_right_trace,sampleHS_right_trace,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  exact (l2_opNorm_mul V Vᴴ).trans_eq (by rw [l2_opNorm_conjTranspose,sq])

theorem sampleEnergy_change_list (S : Matrix X Y ℂ) (V V' : Matrix Y J ℂ)
    {b : ℝ} {q : ℕ} (hv : ‖V‖^2 ≤ b) (hv' : ‖V'‖^2 ≤ b) (hq : (V-V').rank ≤ q) :
    |matrixHSsq (S*V) - matrixHSsq (S*V')| ≤ ‖S‖^2 * (4*(q:ℝ)*b) := by
  have h := matrixGramChangePairing_opposite V V' (Sᴴ*S)
    (Real.le_sqrt_of_sq_le hv) (Real.le_sqrt_of_sq_le hv') hq
  rw [Matrix.mul_sub,trace_sub,Matrix.trace_mul_comm (Sᴴ*S) (V*Vᴴ),
    Matrix.trace_mul_comm (Sᴴ*S) (V'*V'ᴴ),Real.sq_sqrt ((sq_nonneg _).trans hv)] at h
  rw [sampleHS_right_trace,sampleHS_right_trace,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (by positivity) ((sq_nonneg _).trans hv))))
  exact (l2_opNorm_mul Sᴴ S).trans_eq (by rw [l2_opNorm_conjTranspose,sq])

end NilpotentActions
end

noncomputable section
open Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

theorem rightEnergy_change (S S' : Matrix X Y ℂ) (V V' : Matrix Y J ℂ)
    {t C A σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ)
    (hs : ‖S‖ ≤ A*σ) (hs' : ‖S'‖ ≤ A*σ)
    (hv : ‖V‖^2 ≤ C*σ*t) (hv' : ‖V'‖^2 ≤ C*σ*t)
    {r q : ℕ} (hr : (S-S').rank ≤ r) (hq : (V-V').rank ≤ q) :
    |matrixHSsq (S*V)/t - matrixHSsq (S'*V')/t| ≤
      4*C*A^2*σ^3*((r:ℝ)+q) := by
  have h₁ := (sampleEnergy_change_op S S' V' hs hs' hr).trans
    (mul_le_mul_of_nonneg_right hv' (by positivity))
  have h₂ := (sampleEnergy_change_list S V V' hv hv' hq).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2)
      (mul_nonneg (by positivity) ((sq_nonneg _).trans hv)))
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  ring

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {Y Z J : Type*} [Fintype J]

def rowSampleEnergy (W : Finset Y) (D : Finset Z) (S : Y × Z → ℂ)
    (V : Y → Z → J → ℂ) (t : ℝ) :=
  (∑ y ∈ W, ∑ j, ‖∑ z ∈ D, S (y,z)*V y z j‖^2)/t

theorem rowSampleEnergy_fixed (W : Finset Y) (D : Finset Z) (S : Y × Z → ℂ)
    (V : Y → Z → J → ℂ) (t : ℝ) (v : Z → J → ℂ)
    (hv : ∀ y ∈ W, ∀ z ∈ D, V y z = v z) :
    rowSampleEnergy W D S V t = matrixHSsq (entryMatrix W D S * sampleMatrix D v)/t := by
  unfold rowSampleEnergy matrixHSsq
  congr 1
  rw [← sum_attach W,← univ_eq_attach]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  rw [← sum_attach D,← univ_eq_attach,Matrix.mul_apply]
  congr 2
  exact sum_congr rfl fun z _ => by rw [hv y.val y.property z.val z.property]; rfl

theorem rowSampleEnergy_partition {I : Type*} (W : Finset Y) (D : Finset Z) (S : Y × Z → ℂ)
    (V : Y → Z → J → ℂ) (t : ℝ) (g : Y → I) :
    rowSampleEnergy W D S V t =
      ∑ i ∈ W.image g, rowSampleEnergy (sampleFiber W g i) D S V t := by
  obtain ⟨he,hd,_⟩ := sampleFiber_partition W g
  unfold rowSampleEnergy
  rw [← sum_div,← sum_biUnion hd,he]

theorem rowSampleEnergy_compare {I : Type*} (W : Finset Y) (D : Finset Z) (S S' : Y × Z → ℂ)
    (V V' : Y → Z → J → ℂ) (t : ℝ) (g : Y → I) {H : ℝ}
    (h : ∀ i ∈ W.image g, |rowSampleEnergy (sampleFiber W g i) D S V t -
      rowSampleEnergy (sampleFiber W g i) D S' V' t| ≤ H) :
    |rowSampleEnergy W D S V t - rowSampleEnergy W D S' V' t| ≤ (W.image g).card*H := by
  rw [rowSampleEnergy_partition W D S V t g,rowSampleEnergy_partition W D S' V' t g,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X Z J I : Type*} [Fintype J] [DecidableEq J] [DecidableEq Z]

theorem rowSample_change (W : Finset X) (D : Finset Z) (S S' : X × Z → ℂ)
    (V V' : X → Z → J → ℂ) (g : X → I) {t C A σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ)
    (hs : tileCountingNorm (entryMatrix W D S) ≤ A*σ)
    (hs' : tileCountingNorm (entryMatrix W D S') ≤ A*σ)
    (hv : ∀ y ∈ W, tileCountingNorm (sampleMatrix D (V y))^2 ≤ C*σ*t)
    (hv' : ∀ y ∈ W, tileCountingNorm (sampleMatrix D (V' y))^2 ≤ C*σ*t)
    {r q : ℕ} (hr : (entryMatrix W D S - entryMatrix W D S').rank ≤ r)
    (hq : ∀ y ∈ W, (sampleMatrix D (V y) - sampleMatrix D (V' y)).rank ≤ q)
    (hfix : ∀ y y', g y = g y' → ∀ z ∈ D, V y z = V y' z ∧ V' y z = V' y' z) :
    |rowSampleEnergy W D S V t - rowSampleEnergy W D S' V' t| ≤
      (W.image g).card*(4*C*A^2*σ^3*((r:ℝ)+q)) := by
  apply rowSampleEnergy_compare
  intro i hi
  obtain ⟨y,hy,he⟩ := mem_image.mp hi
  let B := sampleFiber W g i
  have hB : B ⊆ W := filter_subset _ _
  have h (x) (hx : x ∈ B) := hfix x y ((mem_filter.mp hx).2.trans he.symm)
  rw [rowSampleEnergy_fixed B D S V t (V y) (fun x hx z hz => (h x hx z hz).1),
    rowSampleEnergy_fixed B D S' V' t (V' y) (fun x hx z hz => (h x hx z hz).2)]
  let e : B → W := fun x => ⟨x.val,hB x.property⟩
  have hr' : (entryMatrix B D S - entryMatrix B D S').rank ≤ r :=
    ((entryMatrix W D S - entryMatrix W D S').rank_submatrix_le e id).trans hr
  exact rightEnergy_change (entryMatrix B D S) (entryMatrix B D S')
    (sampleMatrix D (V y)) (sampleMatrix D (V' y)) ht hσ
    ((sampleEntryNorm_subset S hB (Subset.refl D)).trans hs)
    ((sampleEntryNorm_subset S' hB (Subset.refl D)).trans hs')
    (hv y hy) (hv' y hy) hr' (hq y hy)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F G : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def columnScale (t : ℕ) : ℂ := (↑(Real.sqrt ((t:ℝ)^M.rowDimension)⁻¹ * Real.sqrt (t:ℝ)⁻¹) : ℂ)

def columnKernel (K : ℕ) (G : M.EntryKernel) (τ : ℝ) (k : ℕ) (old : Bool) :=
  M.columnScale (scale L K k) • M.truncateLevels .S hL K G τ (sampleState k old)

def columnList (k : ℕ) (old : Bool) (x : ℤ) (r : M.IncidenceRow) :=
  M.listAtV hL K B.data (sampleState k old) (M.referenceRow x r)

def columnEnergy (G : M.EntryKernel) (τ : ℝ) (k : ℕ) (b : M.OriginChartIndex)
    (c x : ℤ) (old : Bool) :=
  let t := scale L K k
  rowSampleEnergy (M.sampleWindow t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2)
    (Ico c (c+t)) (M.columnKernel hL K G τ k old) (M.columnList hL B k old x) t

def ColumnBound (K : ℕ) (G : M.EntryKernel) (τ : ℝ) (k : ℕ) (b : M.OriginChartIndex)
    (c : ℤ) (a : ℝ) : Prop :=
  let t := scale L K k
  ∀ old : Bool, tileCountingNorm (entryMatrix
    (M.sampleWindow t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2)
    (Ico c (c+t)) (M.columnKernel hL K G τ k old)) ≤ a

theorem columnRank_bound (hG : M.entrySupported (M.matrixBox N) G) (τ : ℝ)
    {k : ℕ} (hk : k ≠ 0) {C : ℕ} (hC : 1 ≤ C) (b : M.OriginChartIndex) (c : ℤ)
    (H : M.SampleWindowBounds (scale L K k) C (γ.1+b.1.1*scale L K k)
      (γ.2+b.1.2*scale L K k) c b.2) :
    let t := scale L K k
    let W := M.sampleWindow t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2
    let Z := Ico c (c+t)
    (entryMatrix W Z (M.columnKernel hL K G τ k false) -
      entryMatrix W Z (M.columnKernel hL K G τ k true)).rank ≤
        M.companionWindowCost .S γ hL (M.sampleBallRadius C) N K G τ k b := by
  intro t W Z
  let S := M.truncateLevels .S hL K G τ
  refine (sampleRank_scaled W Z (S (k+1)) (S k) (M.columnScale t)).trans
    (M.companionRank_window γ hL K N hG τ hk W Z ?_)
  rintro ⟨r,z⟩ hp
  obtain ⟨hr,hz⟩ := mem_product.mp hp
  have hv := mem_Ico.mp hz
  exact le_of_lt (H.rightPoint r hr z (sample_offset_le hC (mem_Ico.mpr (by omega))))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F G : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def columnRate (L C : ℕ) (A : ℝ) :=
  (2*M.sampleLabelBound C)^4 * (4*M.sampleCap L C 1*A^2) * (1+M.sampleRankFactor)

theorem columnRate_nonneg (L C : ℕ) (A : ℝ) : 0 ≤ M.columnRate L C A := by
  have h := M.sampleCap_nonneg L C 1
  unfold columnRate
  positivity

theorem columnRate_bound {L C : ℕ} (A σ : ℝ) (hσ : 0 ≤ σ) (m r q : ℕ)
    (hm : (m:ℝ) ≤ (2*M.sampleLabelBound C)^4) :
    (m:ℝ) * (4*M.sampleCap L C 1*A^2*σ^3*((r:ℝ)+↑(M.sampleRankFactor*q))) ≤
      M.columnRate L C A * σ^3 * ↑(q+r) := by
  have h := M.sampleCap_nonneg L C 1
  have hr : (r:ℝ)+↑(M.sampleRankFactor*q) ≤ (1+(M.sampleRankFactor:ℝ))*↑(q+r) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M.sampleRankFactor) (Nat.cast_nonneg (α := ℝ) r)]
  refine (mul_le_mul hm (mul_le_mul_of_nonneg_left hr (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold columnRate
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F G : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

set_option maxHeartbeats 1200000 in
theorem columnWindow_change {C : ℕ} (hC : 1 ≤ C) (hσ : 0 ≤ σ)
    (hG : M.entrySupported (M.matrixBox N) G) (τ : ℝ)
    {k : ℕ} (hk : k ≤ K) (hk₀ : k ≠ 0) (b : M.OriginChartIndex) (c a₀ : ℤ) {A : ℝ}
    (H : M.SampleWindowBounds (scale L K k) C (γ.1+b.1.1*scale L K k)
      (γ.2+b.1.2*scale L K k) c b.2)
    (ha₀ : |a₀-(γ.1+b.1.1*scale L K k)| ≤ (C:ℤ)*scale L K k)
    (hs : M.ColumnBound γ hL K G τ k b c (A*σ)) :
    |M.columnEnergy γ hL B G τ k b c (γ.1+b.1.1*scale L K k) false -
      M.columnEnergy γ hL B G τ k b c a₀ true| ≤
      M.columnRate L C A * σ^3 *
        ↑(M.factorWindowCost .P γ hL (M.sampleBallRadius C) B k b +
          M.companionWindowCost .S γ hL (M.sampleBallRadius C) N K G τ k b) := by
  let t := scale L K k
  let a := γ.1+b.1.1*t
  let y := γ.2+b.1.2*t
  let W := M.sampleWindow t a y b.2
  let Z := Ico c (c+t)
  let g := M.sampleRightLabels hL K k a a₀ c
  have hz : |c-c| ≤ (C:ℤ)*t := by rw [sub_self,abs_zero]; positivity
  have ha : |a-a| ≤ (C:ℤ)*t := by rw [sub_self,abs_zero]; positivity
  have hR := M.columnRank_bound γ hL hG τ hk₀ hC b c H
  have hq := (M.compareSamples γ hL K B.data B.run hk hC c true (b := b) H).2 Z
    (Subset.refl _)
  have hcard := (M.sampleLabels_bound hL K k hC H ha₀ hz).2
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr (truncationScale_pos hL K k)
  refine (rowSample_change W Z (M.columnKernel hL K G τ k false) (M.columnKernel hL K G τ k true)
    (M.columnList hL B k false a) (M.columnList hL B k true a₀) g
    (C := M.sampleCap L C 1)
    (q := M.sampleRankFactor*M.factorWindowCost .P γ hL (M.sampleBallRadius C) B k b)
    ht hσ (hs false) (hs true) ?_ ?_ hR ?_ ?_).trans ?_
  · exact fun r hr => M.sampleV_cap hL K k B.data hk false B.run hσ hC H hr ha (Subset.refl _)
  · exact fun r hr => M.sampleV_cap hL K k B.data hk true B.run hσ hC H hr ha₀ (Subset.refl _)
  · intro r hr
    exact hq (M.referenceRow a r) (M.referenceRow a₀ r)
      (Or.inr ⟨r,hr,a,ha,rfl⟩) (Or.inr ⟨r,hr,a₀,ha₀,rfl⟩)
  · intro r s he z h
    exact ⟨M.sampleReferenceV_fixed hL K k B.data he false h,
      M.sampleReferenceV_fixed hL K k B.data he true h⟩
  · refine M.columnRate_bound A σ hσ _ _ _ ?_
    convert hcard using 1
    congr 3
    funext x y
    exact Subsingleton.elim _ _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def windowEnergy (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex)
    (E : ℕ → M.OriginChartIndex → ℝ) (k : ℕ) :=
  ∑ b ∈ V k, (scale L K k:ℝ)^M.homogeneousDimension * E k b

/-- Transition k in the frozen telescope compares two readings on the
same family of finer windows at level k+1. There is no transition at 0. -/
theorem windowTransition_le (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex)
    (E E' : ℕ → M.OriginChartIndex → ℝ) (r : ℕ → M.OriginChartIndex → ℕ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ k ≤ K, k ≠ 0 → ∀ b ∈ V k, |E k b-E' k b| ≤ a*r k b) :
    (∑ j ∈ range K, |M.windowEnergy L K V E' (j+1) - M.windowEnergy L K V E (j+1)|) ≤
      a*M.rankWindowSum V L K r := by
  rw [rankWindowSum,sum_range_succ',mul_add]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ha
    (sum_nonneg fun _ _ => by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [windowEnergy,windowEnergy,abs_sub_comm,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (scale L K (j+1):ℝ)^M.homogeneousDimension),
    mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (h (j+1) (mem_range.mp hj) (Nat.succ_ne_zero _) b hb)
    (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F G : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def columnLevelEnergy (G : M.EntryKernel) (τ : ℝ) (V : ℕ → Finset M.OriginChartIndex)
    (c a₀ : ℕ → M.OriginChartIndex → ℤ) (old : Bool) :=
  M.windowEnergy L K V fun k b => M.columnEnergy γ hL B G τ k b (c k b)
    (if old then a₀ k b else γ.1+b.1.1*scale L K k) old

def ColumnCharts (K : ℕ) (G : M.EntryKernel) (τ A σ : ℝ) (C : ℕ)
    (V : ℕ → Finset M.OriginChartIndex) (c a₀ : ℕ → M.OriginChartIndex → ℤ) : Prop :=
  ∀ k ≤ K, k ≠ 0 → ∀ b ∈ V k,
    let t := scale L K k
    let x := γ.1+b.1.1*t
    let y := γ.2+b.1.2*t
    |x+y+c k b| ≤ (C:ℤ)*t ∧ |a₀ k b-x| ≤ (C:ℤ)*t ∧
      M.ColumnBound γ hL K G τ k b (c k b) (A*σ)

theorem columnChanges {C : ℕ} (hC : 1 ≤ C) (A : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ}, scale L K 0 ≤ N →
      ∀ {F G : M.EntryKernel} {σ τ : ℝ} (B : M.BandFactorization .P hL K N F σ),
        M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) → 0 < σ → σ ≤ τ →
        ∀ (V : ℕ → Finset M.OriginChartIndex) (c a₀ : ℕ → M.OriginChartIndex → ℤ),
          M.ColumnCharts γ hL K G τ A σ C V c a₀ →
          (∑ j ∈ range K,
            |M.columnLevelEnergy γ hL B G τ V c a₀ true (j+1) -
             M.columnLevelEnergy γ hL B G τ V c a₀ false (j+1)|) ≤
            D*σ*M.bandVolume N := by
  have hR := (M.sampleBaseRadius_nonneg C).trans (M.sampleBaseRadius_lt C).le
  obtain ⟨D,hD,h⟩ := M.windowRanks .P hL hR
  have hr := M.columnRate_nonneg L C A
  refine ⟨M.columnRate L C A * D, mul_nonneg hr hD,?_⟩
  intro γ K N hN F G σ τ B hG hg hσ hτ V c a₀ hh
  have h₁ := h γ .S hN B G hG hg hσ hτ V
  let E := fun (old : Bool) (k : ℕ) (b : M.OriginChartIndex) =>
    M.columnEnergy γ hL B G τ k b (c k b)
      (if old then a₀ k b else γ.1+b.1.1*scale L K k) old
  have ha : 0 ≤ M.columnRate L C A * σ^3 := by positivity
  refine (M.windowTransition_le L K V (E false) (E true)
    (fun k b => M.factorWindowCost .P γ hL (M.sampleBallRadius C) B k b +
      M.companionWindowCost .S γ hL (M.sampleBallRadius C) N K G τ k b) ha ?_).trans
    ((mul_le_mul_of_nonneg_left h₁ ha).trans_eq ?_)
  · intro k hk hk₀ b hb
    obtain ⟨hx,hy,hs⟩ := hh k hk hk₀ b hb
    exact M.columnWindow_change γ hL B hC hσ.le hG τ hk hk₀ b (c k b) (a₀ k b)
      (M.sampleWindow_bounds (truncationScale_pos hL K k) hC hx b.2) hy hs
  · field_simp
    <;> ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem sum_sample_interval {E : Type*} [AddCommMonoid E] (t : ℕ) (c : ℤ) (f : ℤ → E) :
    (∑ z ∈ Ico c (c+t), f z) = ∑ i ∈ range t, f (c+i) := by
  symm
  refine sum_bij (fun i _ => c+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i _ j _ he
    omega
  · intro z hz
    rw [mem_Ico] at hz
    exact ⟨(z-c).toNat,mem_range.mpr (by omega),by omega⟩

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem columnScale_norm {t : ℕ} (ht : 0 < t) :
    (t:ℝ)^M.homogeneousDimension * ‖M.columnScale t‖^2 = 1 := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  have he : M.homogeneousDimension = M.rowDimension+1 := (Nat.sub_add_cancel hq).symm
  rw [columnScale,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  conv_lhs => lhs; rw [he,pow_succ]
  field_simp

variable {J : Type*} [Fintype J]

def columnVector (S : M.EntryKernel) (V : M.IncidenceRow → ℤ → J → ℂ)
    (c : ℤ) (r : M.IncidenceRow) (l : ℕ) : EuclideanSpace ℂ J :=
  S (r,c+l) • WithLp.toLp 2 (V r (c+l))

theorem columnVector_energy {t : ℕ} (ht : 0 < t)
    (W : Finset M.IncidenceRow) (c : ℤ) (S : M.EntryKernel)
    (V : M.IncidenceRow → ℤ → J → ℂ) :
    (t:ℝ)^M.homogeneousDimension *
      rowSampleEnergy W (Ico c (c+t)) (M.columnScale t • S) V t =
      ∑ r ∈ W, (t:ℝ)*‖simpleMean t (M.columnVector S V c r)‖^2 := by
  rw [rowSampleEnergy,sum_div,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [simpleMean,sampleMean,norm_smul,mul_pow,norm_inv,Complex.norm_natCast,
    EuclideanSpace.norm_sq_eq,sum_div,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_sample_interval,Pi.smul_apply,smul_eq_mul,one_smul,
    columnVector,PiLp.smul_apply,WithLp.ofLp_toLp,mul_assoc,← mul_sum]
  rw [norm_mul,mul_pow,← mul_div_assoc,← mul_assoc, M.columnScale_norm ht]
  field_simp
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul]

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {R I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def columnRows (V : Finset I) (W : I → Finset R) := V.sigma W

def columnSquareSum (V : Finset I) (W : I → Finset R)
    (t : ℕ) (χ : ℕ → ℂ) (u : I → R → ℕ → E) :=
  ∑ b ∈ V, ∑ r ∈ W b, (t:ℝ)*‖sampleMean t χ (u b r)‖^2

/-- Each row and child interval has one location in the finer family.
That location retains the parent data until the update. -/
structure ColumnRefinement (V V' : Finset I) (W W' : I → Finset R)
    (L s : ℕ) (u v : I → R → ℕ → E) where
  next : ((Σ _ : I, R) × ℕ) → (Σ _ : I, R)
  mem : ∀ p ∈ (columnRows V W) ×ˢ range L, next p ∈ columnRows V' W'
  inj : Set.InjOn next ↑((columnRows V W) ×ˢ range L)
  frozen : ∀ p ∈ (columnRows V W) ×ˢ range L, ∀ i < s,
    v (next p).1 (next p).2 i = u p.1.1 p.1.2 (p.2*s+i)

theorem columnSquareSum_eq (V : Finset I) (W : I → Finset R)
    (t : ℕ) (χ : ℕ → ℂ) (u : I → R → ℕ → E) :
    columnSquareSum V W t χ u =
      ∑ p ∈ columnRows V W, (t:ℝ)*‖sampleMean t χ (u p.1 p.2)‖^2 := by
  rw [columnRows,sum_sigma]
  rfl

theorem windowChild_variance {V V' : Finset I} {W W' : I → Finset R}
    {L s d : ℕ} {u v : I → R → ℕ → E} (hL : 0 < L) (hd : 0 < d) (h : 2^d ∣ L)
    (D : ColumnRefinement V V' W W' L s u v) :
    columnSquareSum V W (L*s) (sign d (L*s)) u ≤
      columnSquareSum V' W' s (fun _ => 1) v - columnSquareSum V W (L*s) (fun _ => 1) u := by
  rw [columnSquareSum_eq,columnSquareSum_eq,columnSquareSum_eq,le_sub_iff_add_le,← sum_add_distrib]
  let A := columnRows V W ×ˢ range L
  let f := fun p : (Σ _ : I, R) => (s:ℝ)*‖simpleMean s (v p.1 p.2)‖^2
  have sub : A.image D.next ⊆ columnRows V' W' := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact D.mem p hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => by
    unfold f; positivity))
  rw [sum_image D.inj,sum_product]
  refine sum_le_sum fun p hp => ?_
  have hv := signedChildVariance (s := s) hL hd h (u p.1 p.2)
  have he (j) (hj : j ∈ range L) :
      f (D.next (p,j)) = (s:ℝ)*‖meanOnChild s (u p.1 p.2) j‖^2 := by
    unfold f meanOnChild simpleMean sampleMean
    have hh := D.frozen (p,j) (mem_product.mpr ⟨hp,hj⟩)
    have hsum : (∑ i ∈ range s, v (D.next (p,j)).1 (D.next (p,j)).2 i) =
        ∑ i ∈ range s, u p.1 p.2 (j*s+i) :=
      sum_congr rfl fun i hi => hh i (mem_range.mp hi)
    simp only [one_smul,hsum]
  rw [sum_congr rfl he,← mul_sum,Nat.cast_mul,mul_comm (L:ℝ),mul_assoc,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hv) (by positivity)

theorem columnChild_variance {V V' : Finset I} {W W' : I → Finset R}
    {L s : ℕ} {u v : I → R → ℕ → E} (hL : 0 < L) (h : 2 ∣ L)
    (D : ColumnRefinement V V' W W' L s u v) :
    columnSquareSum V W (L*s) (sign 1 (L*s)) u ≤
      columnSquareSum V' W' s (fun _ => 1) v - columnSquareSum V W (L*s) (fun _ => 1) u :=
  windowChild_variance hL (by decide : 0 < 1) (by simpa using h) D

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F G : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def gridColumnRows (L K k : ℕ) (b : M.OriginChartIndex) :=
  let t := scale L K k
  M.sampleWindow t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2

variable (G : M.EntryKernel) (τ : ℝ) (V : ℕ → Finset M.OriginChartIndex)
variable (c a₀ : ℕ → M.OriginChartIndex → ℤ)

def columnInput (old : Bool) (k : ℕ) (b : M.OriginChartIndex) :=
  let x := if old then a₀ k b else γ.1+b.1.1*scale L K k
  M.columnVector (M.truncateLevels .S hL K G τ (sampleState k old))
    (M.columnList hL B k old x) (c k b)

theorem columnLevelEnergy_eq (old : Bool) (k : ℕ) :
    M.columnLevelEnergy γ hL B G τ V c a₀ old k =
      columnSquareSum (V k) (M.gridColumnRows γ L K k) (scale L K k)
        (fun _ => 1) (M.columnInput γ hL B G τ c a₀ old k) := by
  refine sum_congr rfl fun b _ => ?_
  exact M.columnVector_energy (truncationScale_pos hL K k) (M.gridColumnRows γ L K k b)
    (c k b) (M.truncateLevels .S hL K G τ (sampleState k old))
    (M.columnList hL B k old (if old then a₀ k b else γ.1+b.1.1*scale L K k))

/-- Record where a physical row and a child column interval occur at
the next level. The row stays fixed. The new interval starts at the
parent endpoint plus the child offset, and the old horizontal reference
is the parent's left endpoint. -/
structure ColumnPlacement (L K k : ℕ) where
  next : ((Σ _ : M.OriginChartIndex, M.IncidenceRow) × ℕ) →
    (Σ _ : M.OriginChartIndex, M.IncidenceRow)
  mem : ∀ p ∈ columnRows (V k) (M.gridColumnRows γ L K k) ×ˢ range L,
    next p ∈ columnRows (V (k+1)) (M.gridColumnRows γ L K (k+1))
  inj : Set.InjOn next ↑(columnRows (V k) (M.gridColumnRows γ L K k) ×ˢ range L)
  align : ∀ p ∈ columnRows (V k) (M.gridColumnRows γ L K k) ×ˢ range L,
    (next p).2 = p.1.2 ∧
    c (k+1) (next p).1 = c k p.1.1 + ↑(p.2 * scale L K (k+1)) ∧
    a₀ (k+1) (next p).1 = γ.1+p.1.1.1.1*scale L K k

def columnRefinement (k : ℕ) (P : M.ColumnPlacement γ V c a₀ L K k) :
    ColumnRefinement (V k) (V (k+1)) (M.gridColumnRows γ L K k)
      (M.gridColumnRows γ L K (k+1)) L (scale L K (k+1))
      (M.columnInput γ hL B G τ c a₀ false k) (M.columnInput γ hL B G τ c a₀ true (k+1)) := by
  refine ⟨P.next,P.mem,P.inj,?_⟩
  intro p hp i _
  obtain ⟨hr,hc,ha⟩ := P.align p hp
  simp only [columnInput,columnList,columnVector,sampleState,if_true,Bool.false_eq_true,if_false,
    hr,hc,ha,Nat.cast_add,add_assoc]

def signedColumnEnergy (k : ℕ) :=
  columnSquareSum (V k) (M.gridColumnRows γ L K k) (scale L K k)
    (sign 1 (scale L K k)) (M.columnInput γ hL B G τ c a₀ false k)

theorem columnTelescope (h : 2 ∣ L)
    (hp : ∀ k ≤ K, Nonempty (M.ColumnPlacement γ V c a₀ L K k)) :
    (∑ k ∈ range (K+1), M.signedColumnEnergy γ hL B G τ V c a₀ k) ≤
      M.columnLevelEnergy γ hL B G τ V c a₀ true (K+1) +
      ∑ k ∈ range K, |M.columnLevelEnergy γ hL B G τ V c a₀ true (k+1) -
        M.columnLevelEnergy γ hL B G τ V c a₀ false (k+1)| := by
  refine frozenTelescope K (M.columnLevelEnergy γ hL B G τ V c a₀ false)
    (fun k => M.columnLevelEnergy γ hL B G τ V c a₀ true (k+1))
    (M.signedColumnEnergy γ hL B G τ V c a₀) ?_ ?_
  · rw [M.columnLevelEnergy_eq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  · intro k hk
    obtain ⟨P⟩ := hp k hk
    rw [signedColumnEnergy,M.columnLevelEnergy_eq,M.columnLevelEnergy_eq]
    have hv := columnChild_variance (by omega : 0 < L) h
      (M.columnRefinement γ hL B G τ V c a₀ k P)
    rw [← scale_final_step hk] at hv
    exact hv

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F G : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

def lastColumnOp (K : ℕ) (G : M.EntryKernel) (τ : ℝ) : M.SampleOperators :=
  ⟨0, M.columnKernel hL K G τ (K+1) true, 0, 0, 0,
    fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

variable (G : M.EntryKernel) (τ : ℝ) (V : ℕ → Finset M.OriginChartIndex)
variable (c a₀ : ℕ → M.OriginChartIndex → ℤ)

def lastReference (K : ℕ) (b : M.OriginChartIndex) :=
  M.referenceRow (a₀ (K+1) b) (M.terminalWindow_single γ b).choose

theorem lastReference_mem {C : ℕ} (b : M.OriginChartIndex)
    (ha : |a₀ (K+1) b - (γ.1+b.1.1)| ≤ (C:ℤ)) :
    M.SampledRow 1 C (γ.1+b.1.1) (γ.2+b.1.2) b.2 (M.lastReference γ a₀ K b) := by
  refine Or.inr ⟨(M.terminalWindow_single γ b).choose,?_,a₀ (K+1) b,by simpa using ha,rfl⟩
  change _ ∈ M.terminalWindow γ b
  have hmem {W : Finset M.IncidenceRow} {x : M.IncidenceRow} (h : W = {x}) : x ∈ W := by
    rw [h]
    exact mem_singleton_self _
  exact hmem (M.terminalWindow_single γ b).choose_spec

theorem lastColumn_eq :
    M.columnLevelEnergy γ hL B G τ V c a₀ true (K+1) =
    ∑ b ∈ V (K+1), M.terminalRightEnergy hL B γ (c (K+1)) (M.lastReference γ a₀ K)
      (fun _ => M.lastColumnOp hL K G τ) b := by
  unfold columnLevelEnergy windowEnergy columnEnergy
  have ht : scale L K (K+1) = 1 := by simp [scale]
  simp only [ht,Nat.cast_one,mul_one,one_pow,one_mul,if_true]
  refine sum_congr rfl fun b _ => ?_
  have hrow (y) (hy : y ∈ M.terminalWindow γ b) :
      y = (M.terminalWindow_single γ b).choose :=
    mem_singleton.mp ((M.terminalWindow_single γ b).choose_spec ▸ hy)
  rw [rowSampleEnergy_fixed _ _ _ _ _
    (M.listAtV hL K B.data (K+1) (M.lastReference γ a₀ K b)) ?_,div_one]
  · rfl
  · intro y hy z _
    rw [hrow y hy]
    rfl

def FinalColumnCharts (K : ℕ) (A σ : ℝ) (C : ℕ) : Prop :=
  ∀ b ∈ V (K+1), let x := γ.1+b.1.1
                 let y := γ.2+b.1.2
                 |x+y+c (K+1) b| ≤ (C:ℤ) ∧ |a₀ (K+1) b-x| ≤ (C:ℤ) ∧
                   tileCountingNorm (entryMatrix (M.terminalWindow γ b)
                     (terminalColumn (c (K+1) b)) (M.columnKernel hL K G τ (K+1) true)) ≤ A*σ

theorem columnTerminal_bound {C : ℕ} (hC : 1 ≤ C) (hσ : 0 < σ) {A : ℝ}
    (hh : M.FinalColumnCharts γ hL G τ V c a₀ K A σ C) :
    M.columnLevelEnergy γ hL B G τ V c a₀ true (K+1) ≤
      M.sampleOverlap (M.sampleBallRadius C)*30*A^2*σ*M.bandVolume N := by
  rw [M.lastColumn_eq]
  have hg (b) (hb : b ∈ V (K+1)) :
      (M.lastColumnOp hL K G τ).Bounded 1 (γ.1+b.1.1) (γ.2+b.1.2) (c (K+1) b) b.2 0 (A*σ) := by
    refine ⟨?_,(hh b hb).2.2⟩
    simp [lastColumnOp,tileCountingNorm,entryMatrix]
    rfl
  exact (M.terminalFrozenEnergy hL B γ (V (K+1)) (c (K+1)) (c (K+1))
    (M.lastReference γ a₀ K) (fun _ => M.lastColumnOp hL K G τ) hC hσ hg
    (fun b hb => ⟨(hh b hb).1,by rw [sub_self,abs_zero]; positivity,
      M.lastReference_mem γ a₀ b (hh b hb).2.1⟩)).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L)

/-- The column variance bound (ord:bvar). The families may contain
extra rows on the finer levels. The placement condition only requires
each parent row and child interval to occur once with the old reference.
Both endpoint ranges and the operator bounds are uniform in the level. -/
theorem columnVariance (h : 2 ∣ L) {C : ℕ} (hC : 1 ≤ C) (A : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ}, scale L K 0 ≤ N →
      ∀ {F G : M.EntryKernel} {σ τ : ℝ} (B : M.BandFactorization .P hL K N F σ),
        M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) → 0 < σ → σ ≤ τ →
        ∀ (V : ℕ → Finset M.OriginChartIndex) (c a₀ : ℕ → M.OriginChartIndex → ℤ),
          M.ColumnCharts γ hL K G τ A σ C V c a₀ →
          M.FinalColumnCharts γ hL G τ V c a₀ K A σ C →
          (∀ k ≤ K, Nonempty (M.ColumnPlacement γ V c a₀ L K k)) →
          (∑ k ∈ range (K+1), M.signedColumnEnergy γ hL B G τ V c a₀ k) ≤
            D*σ*M.bandVolume N := by
  obtain ⟨D,hD,hc⟩ := M.columnChanges hL hC A
  have hR := (M.sampleBaseRadius_nonneg C).trans (M.sampleBaseRadius_lt C).le
  have ho : 0 ≤ M.sampleOverlap (M.sampleBallRadius C) :=
    M.matrixBallConstant_nonneg (mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant)
      (add_nonneg M.productTileRadius_nonneg hR))
  refine ⟨M.sampleOverlap (M.sampleBallRadius C)*30*A^2+D,by positivity,?_⟩
  intro γ K N hN F G σ τ B hG hg hσ hτ V c a₀ hw he hp
  refine (M.columnTelescope γ hL B G τ V c a₀ h hp).trans ?_
  refine (add_le_add (M.columnTerminal_bound γ hL B G τ V c a₀ hC hσ he)
    (hc γ hN B hG hg hσ hτ V c a₀ hw)).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end
