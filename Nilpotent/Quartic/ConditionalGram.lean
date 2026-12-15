module

public import Nilpotent.Matrix.Factorization
public import Nilpotent.Quartic.RowObservations

/-!
# Conditional gram
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {Z : Type*} [Fintype Z]

/-- In the normalized point basis the row Gram has entries
`conj(v z) * v w / card Z`. -/
def rowGram (v : Z → ℂ) : Matrix Z Z ℂ :=
  (Fintype.card Z:ℝ)⁻¹ • Matrix.vecMulVec (star v) v

def rowGramEnergy (v : Z → ℂ) : ℝ :=
  (Fintype.card Z:ℝ)⁻¹ * ∑ z, ‖v z‖^2

theorem rowGramEnergy_nonneg (v : Z → ℂ) : 0 ≤ rowGramEnergy v := by
  unfold rowGramEnergy
  positivity

theorem rowGram_apply (v : Z → ℂ) (z w : Z) :
    rowGram v z w = (Fintype.card Z:ℝ)⁻¹ • (star (v z) * v w) := rfl

theorem rowGram_mulVec (v f : Z → ℂ) (z : Z) :
    (rowGram v *ᵥ f) z = star (v z) * ((Fintype.card Z:ℝ)⁻¹ • ∑ w, v w * f w) := by
  simp only [Matrix.mulVec,dotProduct,rowGram_apply,smul_mul_assoc,mul_assoc,
    ← Finset.smul_sum,← Finset.mul_sum,mul_smul_comm]

theorem rowGram_pos (v : Z → ℂ) : (rowGram v).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_star_self v).smul
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card Z)))

theorem rowGram_rank (v : Z → ℂ) : (rowGram v).rank ≤ 1 := by
  have he : rowGram v = Matrix.vecMulVec ((Fintype.card Z:ℝ)⁻¹ • star v) v := by
    ext i j
    simp [rowGram,Matrix.vecMulVec,mul_assoc]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

theorem rowGram_trace (v : Z → ℂ) : (rowGram v).trace = (rowGramEnergy v : ℂ) := by
  unfold rowGramEnergy
  rw [Matrix.trace,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  rw [Matrix.diag_apply,rowGram_apply,Complex.real_smul,mul_comm (star _),Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem rowGram_norm (v : Z → ℂ) : ‖rowGram v‖ = rowGramEnergy v := by
  let A := Matrix.replicateRow Unit v
  have hA : Aᴴ * A = Matrix.vecMulVec (star v) v := by
    ext i j
    simp [A,Matrix.mul_apply,Matrix.vecMulVec]
  have hB : A*Aᴴ = Matrix.diagonal (fun _ => ((∑ z, ‖v z‖^2 : ℝ) : ℂ)) := by
    ext i j
    rw [Subsingleton.elim j i,Matrix.diagonal_apply_eq,Matrix.mul_apply,Complex.ofReal_sum]
    apply sum_congr rfl
    intro z _
    simp [A,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hnorm : ‖Aᴴ * A‖ = ‖A*Aᴴ‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
    rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h
    exact (Matrix.l2_opNorm_conjTranspose_mul_self A).trans h.symm
  rw [rowGram,← hA,norm_smul,hnorm,hB,Matrix.l2_opNorm_diagonal]
  have hsum : 0 ≤ ∑ z, ‖v z‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (by positivity),pi_norm_const,Complex.norm_real,Real.norm_of_nonneg hsum]
  rfl

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions.RowObservation

variable {R Z : Type*} [Fintype Z] (P : ℕ → RowObservation R) {n : ℕ}

/-- Average the Gram of the physical row over its posterior given the observed labels. -/
def conditionalGram (m : Fin n → R) (v : R → Z → ℂ) : Matrix Z Z ℂ :=
  ∑' r, posterior P m r • rowGram (v r)

theorem conditionalGram_pos (m : Fin (n+1) → R) (v : R → Z → ℂ) :
    (conditionalGram P m v).PosSemidef := by
  unfold conditionalGram
  exact _root_.PosSemidef.tsum fun r => (rowGram_pos _).smul (posterior_pos P m r).le

theorem conditionalGram_summable (m : Fin (n+1) → R) {v : R → Z → ℂ}
    (hv : Summable (fun r => rowGramEnergy (v r))) :
    Summable (fun r => ‖posterior P m r • rowGram (v r)‖) := by
  refine hv.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro r
  have hp := posterior_hasSum P m
  have h₁ : posterior P m r ≤ 1 :=
    (hp.summable.le_tsum r (fun _ _ => (posterior_pos P m _).le)).trans_eq hp.tsum_eq
  rw [norm_smul,Real.norm_of_nonneg (posterior_pos P m r).le,rowGram_norm]
  exact mul_le_of_le_one_left (rowGramEnergy_nonneg _) h₁

theorem conditionalGram_trace (m : Fin (n+1) → R) {v : R → Z → ℂ}
    (hv : Summable (fun r => rowGramEnergy (v r))) :
    (conditionalGram P m v).trace = ((∑' r, posterior P m r * rowGramEnergy (v r) : ℝ) : ℂ) := by
  have hs := (conditionalGram_summable P m hv).of_norm
  rw [conditionalGram,Matrix.trace_tsum hs,Complex.ofReal_tsum]
  apply tsum_congr
  intro r
  rw [Matrix.trace_smul,rowGram_trace,Complex.real_smul,Complex.ofReal_mul]

theorem conditionalGram_trace_re (m : Fin (n+1) → R) {v : R → Z → ℂ}
    (hv : Summable (fun r => rowGramEnergy (v r))) :
    (conditionalGram P m v).trace.re = ∑' r, posterior P m r * rowGramEnergy (v r) := by
  rw [conditionalGram_trace P m hv,Complex.ofReal_re]

theorem conditionalGram_trace_nonneg (m : Fin (n+1) → R) {v : R → Z → ℂ}
    (hv : Summable (fun r => rowGramEnergy (v r))) :
    0 ≤ (conditionalGram P m v).trace.re := by
  rw [conditionalGram_trace_re P m hv]
  exact tsum_nonneg fun _ => mul_nonneg (posterior_pos P m _).le (rowGramEnergy_nonneg _)

theorem conditionalGram_trace_mass (m : Fin (n+1) → R) {v : R → Z → ℂ}
    (hv : Summable (fun r => rowGramEnergy (v r))) :
    historyMass P m * (conditionalGram P m v).trace.re =
      ∑' r, historyWeight P (n+1) r m * rowGramEnergy (v r) := by
  rw [conditionalGram_trace_re P m hv,← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [posterior,← mul_assoc,mul_div_cancel₀ _ (historyMass_pos P m).ne']

theorem conditionalGram_trace_labels (n : ℕ) {v : R → Z → ℂ}
    (hv : Summable (fun r => rowGramEnergy (v r))) :
    HasSum (fun m : Fin (n+1) → R => historyMass P m * (conditionalGram P m v).trace.re)
      (∑' r, rowGramEnergy (v r)) := by
  let F := fun z : R × (Fin (n+1) → R) =>
    historyWeight P (n+1) z.1 z.2 * rowGramEnergy (v z.1)
  have hrow (r : R) : HasSum (fun m => F (r,m)) (rowGramEnergy (v r)) := by
    simpa only [one_mul] using (historyWeight_labels P (n+1) r).mul_right (rowGramEnergy (v r))
  have hpos : 0 ≤ F := fun _ => mul_nonneg (historyWeight_pos P _ _ _).le (rowGramEnergy_nonneg _)
  have hs : Summable F := by
    refine (summable_prod_of_nonneg hpos).mpr ⟨fun r => (hrow r).summable,?_⟩
    simp_rw [(hrow _).tsum_eq]
    exact hv
  have htot : HasSum F (∑' r, rowGramEnergy (v r)) := by
    apply hs.hasSum_iff.mpr
    rw [hs.tsum_prod]
    exact tsum_congr fun r => (hrow r).tsum_eq
  have hs' := (Equiv.prodComm _ _).hasSum_iff.mpr htot
  refine hs'.prod_fiberwise ?_
  intro m
  rw [conditionalGram_trace_mass P m hv]
  exact (hs.prod_symm.prod_factor m).hasSum

end NilpotentActions.RowObservation
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {R : Type*}

def columnData (F : R × ℤ → ℂ) (K : Finset ℤ) (r : R) (z : K) : ℂ := F (r,z.val)

theorem columnData_summable {F : R × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖^2))
    (K : Finset ℤ) : Summable (fun p : R × K => ‖columnData F K p.1 p.2‖^2) := by
  let e := fun p : R × K => (p.1,p.2.val)
  have he : Function.Injective e := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    exact Prod.ext h₁ (Subtype.ext h₂)
  exact hF.comp_injective he

theorem columnData_energy {F : R × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖^2))
    (K : Finset ℤ) : Summable (fun r => rowGramEnergy (columnData F K r)) := by
  have hs := (columnData_summable hF K).prod
  simp only [tsum_fintype] at hs
  exact hs.mul_left _

def columnFiberEquiv (R : Type*) {t : ℕ} (ht : 0 < t) (i : ℤ) :
    (R × (tileInterval t i)) ≃ ((fun p : R × ℤ => p.2 / (t:ℤ)) ⁻¹' {i}) where
  toFun z := ⟨(z.1,z.2.val),(mem_tileInterval_iff ht _ _).mp z.2.property⟩
  invFun p := (p.val.1,⟨p.val.2,(mem_tileInterval_iff ht _ _).mpr p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem columnData_total {F : R × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖^2))
    {t : ℕ} (ht : 0 < t) :
    HasSum (fun i : ℤ => (t:ℝ) * ∑' r, rowGramEnergy (columnData F (tileInterval t i) r))
      (∑' p, ‖F p‖^2) := by
  let g := fun p : R × ℤ => p.2 / (t:ℤ)
  have he (i : ℤ) : (∑' p : g ⁻¹' {i}, ‖F p.val‖^2) =
      (t:ℝ) * ∑' r, rowGramEnergy (columnData F (tileInterval t i) r) := by
    let K := tileInterval t i
    rw [← (columnFiberEquiv R ht i).tsum_eq]
    change (∑' p : R × K, ‖columnData F K p.1 p.2‖^2) = _
    rw [(columnData_summable hF K).tsum_prod,← tsum_mul_left]
    apply tsum_congr
    intro r
    rw [tsum_fintype,rowGramEnergy,Fintype.card_coe,tileInterval_card,← mul_assoc,
      mul_inv_cancel₀ (by positivity : (t:ℝ) ≠ 0),one_mul]
  have h := hF.hasSum.tsum_fiberwise g
  simp_rw [he] at h
  exact h

namespace RowObservation

private theorem hasSum_nonneg_prod {X Y : Type*} (f : X × Y → ℝ) {g : X → ℝ} {a : ℝ}
    (hpos : 0 ≤ f) (hrow : ∀ i, HasSum (fun m => f (i,m)) (g i))
    (hall : HasSum g a) : HasSum f a := by
  have hs : Summable f := by
    refine (summable_prod_of_nonneg hpos).mpr ⟨fun i => (hrow i).summable,?_⟩
    simp_rw [(hrow _).tsum_eq]
    exact hall.summable
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  exact (tsum_congr fun i => (hrow i).tsum_eq).trans hall.tsum_eq

def columnGramCost (P : ℤ → ℕ → RowObservation R) (n : ℕ)
    (F : R × ℤ → ℂ) (t : ℕ) (z : ℤ × (Fin (n+1) → R)) : ℝ :=
  (t:ℝ) * (historyMass (P z.1) z.2 *
    (conditionalGram (P z.1) z.2 (columnData F (tileInterval t z.1))).trace.re)

theorem columnGramCost_nonneg (P : ℤ → ℕ → RowObservation R) (n : ℕ)
    {F : R × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖^2)) (t : ℕ) :
    0 ≤ columnGramCost P n F t := by
  rintro ⟨i,m⟩
  exact mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (historyMass_pos (P i) m).le
    (conditionalGram_trace_nonneg (P i) m (columnData_energy hF (tileInterval t i))))

theorem columnGramCost_sum (P : ℤ → ℕ → RowObservation R) (n : ℕ)
    {F : R × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖^2)) (t : ℕ) (i : ℤ) :
    HasSum (fun m => columnGramCost P n F t (i,m))
      ((t:ℝ) * ∑' r, rowGramEnergy (columnData F (tileInterval t i) r)) :=
  (conditionalGram_trace_labels (P i) n (columnData_energy hF (tileInterval t i))).mul_left (t:ℝ)

/-- The column weights and history weights recover the entire physical kernel
energy. The observation laws may depend on the column. The formula applies
unchanged to a preceding kernel evaluated on current columns. -/
theorem conditionalGramTrace (P : ℤ → ℕ → RowObservation R) (n : ℕ)
    {F : R × ℤ → ℂ} (hF : Summable (fun p => ‖F p‖^2)) {t : ℕ} (ht : 0 < t) :
    (∀ i (m : Fin (n+1) → R),
      (conditionalGram (P i) m (columnData F (tileInterval t i))).PosSemidef) ∧
    HasSum (columnGramCost P n F t) (∑' p, ‖F p‖^2) :=
  ⟨fun i m => conditionalGram_pos (P i) m (columnData F (tileInterval t i)),
    hasSum_nonneg_prod (columnGramCost P n F t) (columnGramCost_nonneg P n hF t)
      (columnGramCost_sum P n hF t) (columnData_total hF ht)⟩

end RowObservation
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {R : Type*}

/-- The matrix of the restricted kernel in the normalized point bases. The
row point mass is `V⁻¹` and the column point mass is `|K|⁻¹`. -/
def rowOperator (U : Finset R) (K : Finset ℤ) (V : ℝ) (F : R × ℤ → ℂ) : Matrix U K ℂ :=
  weightedKernelMatrix (fun _ => V⁻¹) (fun _ => (K.card:ℝ)⁻¹) (entryMatrix U K F)

theorem rowOperator_norm (U : Finset R) (K : Finset ℤ) {V : ℝ} (hV : 0 ≤ V)
    (F : R × ℤ → ℂ) :
    ‖rowOperator U K V F‖ = tileCountingNorm (entryMatrix U K F) / Real.sqrt (V * K.card) := by
  rw [rowOperator,weightedKernelMatrix_const,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.sqrt_inv,Real.sqrt_inv,← mul_inv,← Real.sqrt_mul hV,div_eq_inv_mul]
  rfl

theorem rowOperator_probability (U : Finset R) (K : Finset ℤ) (F : R × ℤ → ℂ) :
    ‖rowOperator U K (U.card:ℝ) F‖ = tileProbabilityNorm (entryMatrix U K F) := by
  rw [rowOperator_norm U K (Nat.cast_nonneg _),tileProbabilityNorm_entryMatrix,
    card_product,Nat.cast_mul]

def rowDensityMatrix (U : Finset R) (V : ℝ) (p : R → ℝ) : Matrix U U ℂ :=
  Matrix.diagonal (fun r => ((V*p r.val:ℝ):ℂ))

theorem rowDensityMatrix_norm (U : Finset R) {V D : ℝ} (p : R → ℝ) (hD : 0 ≤ D)
    (hp : ∀ r ∈ U, 0 ≤ V*p r ∧ V*p r ≤ D) :
    ‖rowDensityMatrix U V p‖ ≤ D := by
  rw [rowDensityMatrix,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro r
  rw [Complex.norm_real,Real.norm_of_nonneg (hp r.val r.property).1]
  exact (hp r.val r.property).2

theorem rowGram_block (U : Finset R) (K : Finset ℤ) {V : ℝ} (hV : 0 < V)
    (p : R → ℝ) (F : R × ℤ → ℂ) :
    (∑ r ∈ U, p r • rowGram (columnData F K r)) =
      (rowOperator U K V F)ᴴ * rowDensityMatrix U V p * rowOperator U K V F := by
  let a := Real.sqrt V⁻¹ * Real.sqrt (K.card:ℝ)⁻¹
  have ha : a*a*V = (K.card:ℝ)⁻¹ := by
    unfold a
    rw [← sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have he : rowOperator U K V F = (a:ℂ) • entryMatrix U K F :=
    weightedKernelMatrix_const _ _ _
  ext z w
  rw [he,Matrix.sum_apply,Matrix.mul_apply,rowDensityMatrix]
  rw [← sum_attach U (fun r => (p r • rowGram (columnData F K r)) z w)]
  simp only [Finset.univ_eq_attach]
  apply sum_congr rfl
  intro r _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.smul_apply,rowGram_apply,Fintype.card_coe,← ha]
  simp only [Complex.real_smul,smul_eq_mul,star_mul',Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul,entryMatrix,Matrix.of_apply,columnData]
  ring

theorem rowGram_block_norm (U : Finset R) (K : Finset ℤ) {V σ D : ℝ} (hV : 0 < V)
    (p : R → ℝ) (F : R × ℤ → ℂ) (hD : 0 ≤ D) (hp : ∀ r ∈ U, 0 ≤ V*p r ∧ V*p r ≤ D)
    (hF : ‖rowOperator U K V F‖ ≤ σ) :
    ‖∑ r ∈ U, p r • rowGram (columnData F K r)‖ ≤ D * σ^2 := by
  let T := rowOperator U K V F
  let H := rowDensityMatrix U V p
  rw [rowGram_block U K hV]
  refine (Matrix.l2_opNorm_mul (Tᴴ*H) T).trans ?_
  refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Tᴴ H) (norm_nonneg _)).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,mul_comm ‖T‖,mul_assoc,← sq]
  exact mul_le_mul (rowDensityMatrix_norm U p hD hp) (pow_le_pow_left₀ (norm_nonneg _) hF _)
    (sq_nonneg _) hD

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Z : Type*} [Fintype X] [Fintype Z]

def matrixNuclear (A : Matrix X Z ℂ) : ℝ := nuclearNorm A.toEuclideanLin

theorem matrixNuclear_nonneg (A : Matrix X Z ℂ) : 0 ≤ matrixNuclear A :=
  nuclearNorm_nonneg _

theorem matrixNuclear_rank_le (A : Matrix X Z ℂ) :
    matrixNuclear A ≤ (A.rank : ℝ) * ‖A‖ := by
  rw [← tileLinearRank_eq_rank]
  exact nuclearNorm_le_rank_mul_norm A.toEuclideanLin

/-- Duality tests the sum against a single contraction, even for an infinite partition. -/
theorem matrixNuclear_hasSum {I : Type*} {f : I → Matrix X Z ℂ} {A : Matrix X Z ℂ}
    (hf : HasSum f A) {b : I → ℝ} (hb : Summable b)
    (hle : ∀ i, matrixNuclear (f i) ≤ b i) :
    matrixNuclear A ≤ ∑' i, b i := by
  obtain ⟨B,hB,he⟩ := (trace_duality A.toEuclideanLin).1
  let T : Matrix X Z ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun U => LinearMap.trace ℂ _ (B.adjoint ∘ₗ U.toEuclideanLin)
      map_add' := by intro U V; rw [map_add,LinearMap.comp_add,map_add]
      map_smul' := by intro a U; simp [LinearMap.comp_smul] }
  have h (i) : ‖T (f i)‖ ≤ b i := by
    refine (norm_trace_adjoint_comp_le _ B).trans ?_
    exact (mul_le_of_le_one_left (nuclearNorm_nonneg _) hB).trans (hle i)
  have hs : HasSum (fun i => T (f i)) (T A) := hf.map T T.continuous_of_finiteDimensional
  have hs' := hb.of_nonneg_of_le (fun i => norm_nonneg (T (f i))) h
  change matrixNuclear A = ‖T A‖ at he
  rw [he,← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum h hb)

theorem gram_difference_rank (A B : Matrix X Z ℂ) (H : Matrix X X ℂ) :
    (Aᴴ*H*A - Bᴴ*H*B).rank ≤ (B-A).rank + (B-A).rank := by
  have he : Aᴴ*H*A - Bᴴ*H*B = -((B-A)ᴴ*H*A + Bᴴ*H*(B-A)) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he,← tileLinearRank_eq_rank,tileLinearRank_neg]
  refine (tileLinearRank_add _ _).trans ?_
  rw [tileLinearRank_eq_rank,tileLinearRank_eq_rank]
  exact Nat.add_le_add (((rank_mul_le_left _ _).trans (rank_mul_le_left _ _)).trans_eq
    (rank_conjTranspose _)) (rank_mul_le_right _ _)

theorem rowOperator_rank_sub {R : Type*} (U : Finset R) (K : Finset ℤ)
    (V : ℝ) (F G : R × ℤ → ℂ) :
    (rowOperator U K V G - rowOperator U K V F).rank ≤
      tileLinearRank (entryMatrix U K G - entryMatrix U K F) := by
  refine le_trans ?_ (tileLinearRank_eq_rank (entryMatrix U K G - entryMatrix U K F)).symm.le
  rw [rowOperator,rowOperator,weightedKernelMatrix_const,
    weightedKernelMatrix_const,← smul_sub]
  generalize (↑(Real.sqrt V⁻¹ * Real.sqrt (K.card:ℝ)⁻¹) : ℂ) = a
  by_cases ha : a = 0
  · rw [ha,zero_smul,rank_zero]; exact Nat.zero_le _
  · exact (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha)).le

/-- The two terms in the Gram difference have rank at most the rank of the
change of kernel. This allows the trace estimate to use the two operator bounds. -/
theorem rowGram_change_rank {R : Type*} (U : Finset R) (K : Finset ℤ)
    (p : R → ℝ) (F G : R × ℤ → ℂ) :
    let f := fun r => p r • rowGram (columnData F K r)
    let g := fun r => p r • rowGram (columnData G K r)
    let n := tileLinearRank (entryMatrix U K G - entryMatrix U K F)
    matrixNuclear ((∑ r ∈ U, f r) - ∑ r ∈ U, g r) ≤
      2 * (n:ℝ) * (‖∑ r ∈ U, f r‖ + ‖∑ r ∈ U, g r‖) := by
  intro f g n
  refine (matrixNuclear_rank_le _).trans (mul_le_mul ?_ (norm_sub_le _ _) (norm_nonneg _)
    (by positivity))
  dsimp only [f,g]
  rw [rowGram_block U K zero_lt_one,rowGram_block U K zero_lt_one,two_mul,← Nat.cast_add]
  exact Nat.cast_le.mpr ((gram_difference_rank _ _ _).trans
    (Nat.add_le_add (rowOperator_rank_sub _ _ _ _ _) (rowOperator_rank_sub _ _ _ _ _)))

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem sumCost_product {I J : Type*} {f : I × J → ℝ} {b : I → ℝ} (hf : 0 ≤ f)
    (hb : Summable b)
    (h : ∀ i, Summable (fun j => f (i,j)) ∧ (∑' j, f (i,j)) ≤ b i) :
    Summable f ∧ (∑' z, f z) ≤ ∑' i, b i := by
  have h₁ := hb.of_nonneg_of_le (fun i => tsum_nonneg (fun j => hf (i,j))) (fun i => (h i).2)
  have hs := (summable_prod_of_nonneg hf).mpr ⟨fun i => (h i).1,h₁⟩
  exact ⟨hs,hs.tsum_prod.trans_le (h₁.tsum_le_tsum (fun i => (h i).2) hb)⟩

/-- Sum the trace cost over a partition, then over histories of positive mass. -/
theorem matrixNuclear_cost {I J Z : Type*} [Fintype Z] (p : J → ℝ) (hp : ∀ j, 0 < p j)
    (A : J → Matrix Z Z ℂ) (F : I → J → Matrix Z Z ℂ)
    (hA : ∀ j, HasSum (fun i => F i j) (A j)) {b : I → ℝ} (hb : Summable b)
    (h : ∀ i, Summable (fun j => p j * matrixNuclear (F i j)) ∧
      (∑' j, p j * matrixNuclear (F i j)) ≤ b i) :
    Summable (fun j => p j * matrixNuclear (A j)) ∧
      (∑' j, p j * matrixNuclear (A j)) ≤ ∑' i, b i := by
  let g := fun z : I × J => p z.2 * matrixNuclear (F z.1 z.2)
  have hg : 0 ≤ g := fun z => mul_nonneg (hp z.2).le (matrixNuclear_nonneg _)
  obtain ⟨hs,hu⟩ := sumCost_product hg hb h
  let q := fun j => ∑' i, g (i,j)
  have hq : Summable q := hs.prod_symm.prod
  have hj (j) : p j * matrixNuclear (A j) ≤ q j := by
    have ht : Summable (fun i => g (i,j)) := hs.prod_symm.prod_factor j
    have hn : Summable (fun i => matrixNuclear (F i j)) := by
      simpa only [g,mul_div_cancel_left₀ _ (hp j).ne'] using ht.div_const (p j)
    dsimp only [q,g]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (matrixNuclear_hasSum (hA j) hn (fun _ => le_rfl)) (hp j).le
  have hs' := hq.of_nonneg_of_le (fun j => mul_nonneg (hp j).le (matrixNuclear_nonneg _)) hj
  refine ⟨hs',(hs'.tsum_le_tsum hj hq).trans ?_⟩
  exact hs.prod_symm.tsum_prod.symm.trans_le (((Equiv.prodComm J I).tsum_eq g).trans_le hu)

namespace RowObservation
variable {R : Type*} (P : ℕ → RowObservation R)

/-- A function of the last label is integrated against counting measure. -/
theorem historyCost_last (n : ℕ) {f : R → ℝ} (h : 0 ≤ f) (hs : Summable f) :
    HasSum (fun m : Fin (n+1) → R => historyMass P m * f (m (Fin.last n))) (∑' l, f l) := by
  let e := Fin.snocEquiv (fun _ : Fin (n+1) => R)
  let g := fun z : R × (Fin n → R) => historyMass P (n := n+1) (Fin.snoc z.2 z.1) * f z.1
  have hg : 0 ≤ g := fun z => mul_nonneg (historyMass_pos P _).le (h z.1)
  have hrow (l) : HasSum (fun m => g (l,m)) (f l) := by
    simpa only [one_mul] using (historyMass_fixed_last P n l).mul_right (f l)
  have hs' := (sumCost_product hg hs (fun l => ⟨(hrow l).summable,(hrow l).tsum_eq.le⟩)).1
  apply e.hasSum_iff.mp
  have he : (fun m : Fin (n+1) → R => historyMass P m * f (m (Fin.last n))) ∘ e = g := by
    funext z
    change historyMass P (n := n+1) (Fin.snoc z.2 z.1) *
      f ((Fin.snoc z.2 z.1 : Fin (n+1) → R) (Fin.last n)) = _
    rw [Fin.snoc_last]
  rw [he]
  apply hs'.hasSum_iff.mpr
  rw [hs'.tsum_prod]
  exact tsum_congr fun l => (hrow l).tsum_eq

end RowObservation
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

/-- The labels can vary with the column. Each physical row belongs to one
finite set, and the number of labels need not be finite. -/
structure RowPartition {R I : Type*} (U : I → Finset R) : Prop where
  partition : ∀ r, ∃! i, r ∈ U i

namespace RowPartition

variable {R I : Type*} {U : I → Finset R} (h : RowPartition U)

def label (r : R) : I := (h.partition r).choose

theorem mem (r : R) : r ∈ U (h.label r) := (h.partition r).choose_spec.1

theorem label_iff (i : I) (r : R) : h.label r = i ↔ r ∈ U i := by
  constructor
  · rintro rfl
    exact h.mem r
  · intro hi
    exact (h.partition r).unique (h.mem r) hi

include h in
theorem disjoint {i j : I} (hij : i ≠ j) : Disjoint (U i) (U j) :=
  Finset.disjoint_left.mpr fun r hi hj => hij ((h.partition r).unique hi hj)

include h in
theorem sum_blocks {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : R → E) (hf : Summable f) :
    HasSum (fun i => ∑ r ∈ U i, f r) (∑' r, f r) := by
  have he (i : I) : (∑' r : h.label ⁻¹' {i}, f r.val) = ∑ r ∈ U i, f r := by
    let e : (U i : Type _) ≃ (h.label ⁻¹' {i}) :=
      { toFun := fun r => ⟨r.val,(h.label_iff i r.val).mpr r.property⟩
        invFun := fun r => ⟨r.val,(h.label_iff i r.val).mp r.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.tsum_eq,tsum_fintype,Finset.univ_eq_attach]
    exact sum_attach (U i) f
  have h₁ := hf.hasSum.tsum_fiberwise h.label
  simp_rw [he] at h₁
  exact h₁

include h in
theorem sum_norm_of_row_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : R → E} (hf : Summable f) {w : R → ℝ} (hw : Summable w)
    {a V D C : ℝ} (ha : 0 < a) (hV : 0 < V) (hD : 0 ≤ D)
    (hs : (∑' r, w r) ≤ C*V) (hvol : ∀ i, a*V ≤ (U i).card)
    (hb : ∀ i, ∀ r ∈ U i, ‖∑ x ∈ U i, f x‖ ≤ D*w r) :
    ‖∑' r, f r‖ ≤ D*C/a := by
  let g := fun i => ∑ r ∈ U i, f r
  let W := fun i => ∑ r ∈ U i, w r
  have hg : HasSum g (∑' r, f r) := h.sum_blocks f hf
  have hW : HasSum W (∑' r, w r) := h.sum_blocks w hw
  have hi (i : I) : ‖g i‖ ≤ D/(a*V) * W i := by
    have hsum : (U i).card * ‖g i‖ ≤ D * W i := by
      unfold W
      rw [mul_sum]
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := U i) (fun r hr => hb i r hr))
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos ha hV),mul_comm]
    exact (mul_le_mul_of_nonneg_right (hvol i) (norm_nonneg _)).trans hsum
  have hsG := hW.summable.mul_left (D/(a*V))
  have hgN := hsG.of_nonneg_of_le (fun i => norm_nonneg (g i)) hi
  rw [← hg.tsum_eq]
  refine (norm_tsum_le_tsum_norm hgN).trans ((hgN.tsum_le_tsum hi hsG).trans ?_)
  rw [tsum_mul_left,hW.tsum_eq]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ D/(a*V))).trans_eq ?_
  field_simp

end RowPartition

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*}

structure ObservationPartition (side : ProductTileSide) (c : ℤ) (t A a : ℝ)
    (U : I → Finset M.IncidenceRow) : Prop extends RowPartition U where
  volume : ∀ i, a*t^M.rowDimension ≤ (U i).card
  diameter : ∀ i, ∀ r ∈ U i, ∀ s ∈ U i, M.observationDistance side c r s ≤ A*t

theorem observationExponentialSum {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (side : ProductTileSide) (c : ℤ) {t : ℝ}, 1 ≤ t →
      ∀ u : M.IncidenceRow,
      let w := fun r => Real.exp (-β * (M.observationDistance side c r u / t))
      Summable w ∧ (∑' r, w r) ≤ C*t^M.rowDimension := by
  obtain ⟨C,hC,h⟩ := M.fiberExponentialSum hβ
  refine ⟨C,hC,?_⟩
  intro side c t ht u w
  let e := M.observationChart side c
  let f := fun x : M.Slice c => Real.exp
    (-β*(M.gaugeDist (M.latticeReal x.val) (M.latticeReal (e u).val) / t))
  have he : w = f ∘ e := by
    funext r
    dsimp [w,f,observationDistance,matrixPoint,e]
    rw [M.observationChart_val,M.observationChart_val]
  obtain ⟨hs,hu⟩ := h (e u) ht f (fun _ => (Real.exp_pos _).le) (fun _ => le_rfl)
  rw [he]
  exact ⟨e.summable_iff.mpr hs,(e.tsum_eq f).trans_le hu⟩

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace NilpotentActions

variable {R X Z : Type*} [Fintype X] [Fintype Z]

theorem matrixHSsq_nonneg (A : Matrix X Z ℂ) : 0 ≤ matrixHSsq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem matrixHSsq_trace (A : Matrix X Z ℂ) :
    matrixHSsq A = (Aᴴ * A).trace.re := by
  rw [matrixHSsq,sum_comm,Matrix.trace,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem matrixHSsq_le_op_trace {A : Matrix Z Z ℂ} (h : A.PosSemidef) :
    matrixHSsq A ≤ ‖A‖ * A.trace.re := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  rw [hB,Matrix.l2_opNorm_conjTranspose_mul_self,← matrixHSsq_trace,← sq,
    ← Matrix.l2_opNorm_conjTranspose B]
  exact matrixHSsq_mul_le Bᴴ B

namespace RowObservation

variable (P : ℕ → RowObservation R) {n : ℕ}

/-- Conditioning the Gram on a shorter history retains the same physical
kernel and column. Only the posterior changes. -/
theorem conditionalGram_prefix (hn : 0 < n) (m : Fin n → R) (h : ℕ)
    {v : R → Z → ℂ} (hv : Summable (fun r => rowGramEnergy (v r))) :
    HasSum (fun x : Fin h → R => suffixProbability P m x •
      conditionalGram P (Fin.append m x) v) (conditionalGram P m v) := by
  let C := ∑' r, rowGramEnergy (v r)
  have hj := conditionalJoint_hasSum P hn m h
  have hf : Summable (fun z => conditionalJoint P m h z • rowGram (v z.1)) := by
    refine (hj.summable.mul_right C).of_norm_bounded ?_
    intro z
    have hp := (conditionalJoint_pos P hn m h z).le
    rw [norm_smul,Real.norm_of_nonneg hp,rowGram_norm]
    exact mul_le_mul_of_nonneg_left (hv.le_tsum _ fun _ _ => rowGramEnergy_nonneg _) hp
  change HasSum _ (∑' r, posterior P m r • rowGram (v r))
  rw [← conditionalMean_row P m h (fun r => rowGram (v r)) hf,conditionalMean,
    ← (Equiv.prodComm (Fin h → R) R).tsum_eq]
  refine hf.prod_symm.hasSum.prod_fiberwise ?_
  intro x
  have hs : (∑' r, conditionalJoint P m h (r,x) • rowGram (v r)) =
      suffixProbability P m x • conditionalGram P (Fin.append m x) v := by
    rw [conditionalGram,← tsum_const_smul'']
    apply tsum_congr
    intro r
    have hp := historyMass_positive P (show 0 < n+h by omega) (Fin.append m x)
    rw [← mul_smul,suffixProbability,posterior,conditionalJoint]
    dsimp only
    rw [div_mul_div_comm,mul_comm (historyMass P (Fin.append m x)),mul_div_mul_right _ _ hp.ne']
  exact hs ▸ (hf.prod_symm.prod_factor x).hasSum

theorem conditionalGram_prefix_norm (hn : 0 < n) (m : Fin n → R) (h : ℕ)
    {v : R → Z → ℂ} (hv : Summable (fun r => rowGramEnergy (v r))) {D : ℝ}
    (hD : ∀ x : Fin h → R, ‖conditionalGram P (Fin.append m x) v‖ ≤ D) :
    ‖conditionalGram P m v‖ ≤ D := by
  have hs := conditionalGram_prefix P hn m h hv
  have ht := (suffixProbability_hasSum P hn m h).mul_right D
  have hle (x : Fin h → R) :
      ‖suffixProbability P m x • conditionalGram P (Fin.append m x) v‖ ≤
        suffixProbability P m x * D := by
    have hp : 0 ≤ suffixProbability P m x := div_nonneg
      (historyMass_positive P (show 0 < n+h by omega) _).le (historyMass_positive P hn _).le
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hD _) hp
  have hnorm := ht.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum hle ht.summable).trans_eq (ht.tsum_eq.trans (one_mul D)))

def gramSquareCost (Q : ℤ → ℕ → RowObservation R) (n : ℕ)
    (F : R × ℤ → ℂ) (t : ℕ) (z : ℤ × (Fin (n+1) → R)) : ℝ :=
  (t:ℝ) * (historyMass (Q z.1) z.2 *
    matrixHSsq (conditionalGram (Q z.1) z.2 (columnData F (tileInterval t z.1))))

/-- The integrated Hilbert–Schmidt estimate for histories of length `n+1`.
A bound on the Grams with any additional `h` labels suffices. -/
theorem conditionalGramSquare (Q : ℤ → ℕ → RowObservation R) (n h : ℕ)
    {F : R × ℤ → ℂ} (hF : Summable (fun x => ‖F x‖^2)) {t : ℕ} (ht : 0 < t) {D : ℝ}
    (hD : ∀ (j : ℤ) (m : Fin (n+1+h) → R),
      ‖conditionalGram (Q j) m (columnData F (tileInterval t j))‖ ≤ D) :
    Summable (gramSquareCost Q n F t) ∧
      (∑' z, gramSquareCost Q n F t z) ≤ D * ∑' x, ‖F x‖^2 := by
  have he := (conditionalGramTrace Q n hF ht).2.mul_left D
  have hpos : 0 ≤ gramSquareCost Q n F t := fun _ => mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (historyMass_pos _ _).le (matrixHSsq_nonneg _))
  have hle (z) : gramSquareCost Q n F t z ≤ D * columnGramCost Q n F t z := by
    have hv := columnData_energy hF (tileInterval t z.1)
    have hu := conditionalGram_prefix_norm (Q z.1) (Nat.succ_pos n) z.2 h hv
      (fun x => hD z.1 (Fin.append z.2 x))
    rw [gramSquareCost,columnGramCost,mul_left_comm D,mul_left_comm D]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (historyMass_pos _ _).le) (Nat.cast_nonneg _)
    exact (matrixHSsq_le_op_trace (conditionalGram_pos _ _ _)).trans
      (mul_le_mul_of_nonneg_right hu (conditionalGram_trace_nonneg _ _ hv))
  have hs := he.summable.of_nonneg_of_le hpos hle
  exact ⟨hs,(hs.tsum_le_tsum hle he.summable).trans_eq he.tsum_eq⟩

end RowObservation
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace NilpotentActions.RowObservation

variable {R Z : Type*} [Fintype Z] {n N k : ℕ}

/-- Integrating a function of the first `n` labels against the full history
law agrees with integrating against the prefix marginal, column by column. -/
theorem historyCost_prefix (P : ℤ → ℕ → RowObservation R) (hn : 0 < n) (h : n ≤ N)
    (f : ℤ × (Fin n → R) → ℝ) (hf : 0 ≤ f) {B : ℝ}
    (hs : HasSum (fun z : ℤ × (Fin n → R) => historyMass (P z.1) z.2 * f z) B) :
    HasSum (fun z : ℤ × (Fin N → R) => historyMass (P z.1) z.2 *
      f (z.1,fun i => z.2 (Fin.castLE h i))) B := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  let e : (ℤ × (Fin n → R)) × (Fin l → R) ≃ ℤ × (Fin (n+l) → R) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv n l))
  let g := fun z : (ℤ × (Fin n → R)) × (Fin l → R) =>
    historyMass (P z.1.1) (Fin.append z.1.2 z.2) * f z.1
  have hg : 0 ≤ g := fun z => mul_nonneg (historyMass_positive _ (show 0 < n+l by omega) _).le
    (hf _)
  have ht (x : ℤ × (Fin n → R)) : HasSum (fun y => g (x,y)) (historyMass (P x.1) x.2 * f x) :=
    (historyMass_marginal (P x.1) hn x.2 l).mul_right (f x)
  have hs' := (sumCost_product hg hs.summable (fun x => ⟨(ht x).summable,(ht x).tsum_eq.le⟩)).1
  apply e.hasSum_iff.mp
  have he : (fun z : ℤ × (Fin (n+l) → R) => historyMass (P z.1) z.2 *
      f (z.1,fun i => z.2 (Fin.castLE h i))) ∘ e = g := by
    funext z
    have hpre : (fun i : Fin n => Fin.append z.1.2 z.2 (Fin.castAdd l i)) = z.1.2 := by
      funext i
      rw [Fin.append_left]
    change historyMass _ (Fin.append z.1.2 z.2) *
      f (z.1.1,fun i => Fin.append z.1.2 z.2 (Fin.castAdd l i)) = _
    rw [hpre]
    rfl
  rw [he]
  apply hs'.hasSum_iff.mpr
  rw [hs'.tsum_prod]
  exact (tsum_congr fun x => (ht x).tsum_eq).trans hs.tsum_eq

/-- The lagged Gram on the full label space. At lag `k+1` it is set to zero. -/
def gramLag (P : ℕ → RowObservation R) (m : Fin (k+1) → R) (v : R → Z → ℂ) (h : ℕ) :
    Matrix Z Z ℂ :=
  if h ≤ k then conditionalGram P
    (fun i : Fin (k-h+1) => m (Fin.castLE (by omega) i)) v else 0

theorem gramLag_current (P : ℕ → RowObservation R) (m : Fin (k+1) → R) (v : R → Z → ℂ) :
    gramLag P m v 0 = conditionalGram P m v := by
  rw [gramLag,ite_eq_left (Nat.zero_le k)]
  rfl

theorem gramLag_zero (P : ℕ → RowObservation R) (m : Fin (k+1) → R) (v : R → Z → ℂ) :
    gramLag P m v (k+1) = 0 := by
  simp [gramLag]

theorem gramLag_pos (P : ℕ → RowObservation R) (m : Fin (k+1) → R) (v : R → Z → ℂ) (h : ℕ) :
    (gramLag P m v h).PosSemidef := by
  unfold gramLag
  split
  · exact conditionalGram_pos _ _ _
  · exact PosSemidef.zero

theorem gramLag_norm (P : ℕ → RowObservation R) (m : Fin (k+1) → R)
    {v : R → Z → ℂ} (hv : Summable (fun r => rowGramEnergy (v r))) {D : ℝ}
    (hD : ∀ y : Fin (k+1) → R, ‖conditionalGram P y v‖ ≤ D) (h : ℕ) :
    ‖gramLag P m v h‖ ≤ D := by
  unfold gramLag
  split
  · rename_i hk
    have hu : ∀ y : Fin (k-h+1+h) → R, ‖conditionalGram P y v‖ ≤ D := by
      rw [show k-h+1+h = k+1 by omega]
      exact hD
    exact conditionalGram_prefix_norm P (Nat.succ_pos _) _ h hv (fun _ => hu _)
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hD m)

def gramLagSquare (P : ℤ → ℕ → RowObservation R) (k h : ℕ)
    (F : R × ℤ → ℂ) (t : ℕ) (z : ℤ × (Fin (k+1) → R)) : ℝ :=
  (t:ℝ) * (historyMass (P z.1) z.2 *
    matrixHSsq (gramLag (P z.1) z.2 (columnData F (tileInterval t z.1)) h))

/-- The squared norm is integrated on the full current history space, also
when the Gram itself sees only the prefix up to level `k-h`. -/
theorem gramLag_square (P : ℤ → ℕ → RowObservation R) (k h : ℕ)
    {F : R × ℤ → ℂ} (hF : Summable (fun x => ‖F x‖^2)) {t : ℕ} (ht : 0 < t) {D : ℝ}
    (hD : ∀ (j : ℤ) (m : Fin (k+1) → R),
      ‖conditionalGram (P j) m (columnData F (tileInterval t j))‖ ≤ D) (h₀ : 0 ≤ D) :
    Summable (gramLagSquare P k h F t) ∧
      (∑' z, gramLagSquare P k h F t z) ≤ D * ∑' x, ‖F x‖^2 := by
  by_cases hk : h ≤ k
  · have hu : ∀ (j : ℤ) (m : Fin (k-h+1+h) → R),
        ‖conditionalGram (P j) m (columnData F (tileInterval t j))‖ ≤ D := by
      rw [show k-h+1+h = k+1 by omega]
      exact hD
    obtain ⟨hs,he⟩ := conditionalGramSquare P (k-h) h hF ht hu
    let f := fun z : ℤ × (Fin (k-h+1) → R) => (t:ℝ) *
      matrixHSsq (conditionalGram (P z.1) z.2 (columnData F (tileInterval t z.1)))
    have hf : 0 ≤ f := fun _ => mul_nonneg (Nat.cast_nonneg _) (matrixHSsq_nonneg _)
    have hs' : HasSum (fun z : ℤ × (Fin (k-h+1) → R) => historyMass (P z.1) z.2 * f z)
        (∑' z, gramSquareCost P (k-h) F t z) := by
      convert hs.hasSum using 1
      funext z
      rw [gramSquareCost,mul_left_comm (t:ℝ)]
    have hall := historyCost_prefix P (Nat.succ_pos _) (by omega : k-h+1 ≤ k+1) f hf hs'
    have hh : HasSum (gramLagSquare P k h F t) (∑' z, gramSquareCost P (k-h) F t z) := by
      convert hall using 1
      funext z
      rw [gramLagSquare,gramLag,ite_eq_left hk,mul_left_comm (t:ℝ)]
    exact ⟨hh.summable,hh.tsum_eq.trans_le he⟩
  · have he : gramLagSquare P k h F t = 0 := by
      funext z
      simp [gramLagSquare,gramLag,hk,matrixHSsq]
    rw [he]
    exact ⟨summable_zero,by simpa using mul_nonneg h₀ (tsum_nonneg (fun x => sq_nonneg ‖F x‖))⟩

end NilpotentActions.RowObservation
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- In the normalized point bases, the isometry of the child into the
parent has one unit entry per column. -/
def childInclusion (e : X ↪ Z) : Matrix Z X ℂ :=
  Matrix.of fun z i => if e i = z then 1 else 0

def childEmbed (e : X ↪ Z) (A : Matrix X X ℂ) : Matrix Z Z ℂ :=
  childInclusion e * A * (childInclusion e)ᴴ

def childMultiplier (e : X ↪ Z) (L : ℝ) : Matrix Z Z ℂ :=
  Real.sqrt L • (childInclusion e * (childInclusion e)ᴴ)

variable (e : X ↪ Z)

omit [Fintype Z] in
theorem childInclusion_apply (f : X → ℂ) (i : X) :
    (childInclusion e *ᵥ f) (e i) = f i := by
  simp [childInclusion,Matrix.mulVec,dotProduct,e.injective.eq_iff]

omit [Fintype Z] in
theorem childInclusion_zero (f : X → ℂ) (z : Z) (hz : z ∉ Set.range e) :
    (childInclusion e *ᵥ f) z = 0 := by
  simp only [childInclusion,Matrix.mulVec,dotProduct,Matrix.of_apply]
  exact sum_eq_zero (fun i _ => by rw [ite_eq_right (fun h => hz ⟨i,h⟩),zero_mul])

omit [Fintype X] in
theorem childInclusion_adjoint_apply (f : Z → ℂ) (i : X) :
    ((childInclusion e)ᴴ *ᵥ f) i = f (e i) := by
  simp [childInclusion,Matrix.mulVec,dotProduct]

omit [Fintype X] in
theorem childInclusion_isometry :
    (childInclusion e)ᴴ * childInclusion e = 1 := by
  ext i j
  simp [Matrix.mul_apply,childInclusion,Matrix.one_apply,e.injective.eq_iff,eq_comm]

theorem childMultiplier_apply (L : ℝ) (f : Z → ℂ) (z : Z) :
    (childMultiplier e L *ᵥ f) z = if z ∈ Set.range e then Real.sqrt L • f z else 0 := by
  rw [childMultiplier,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Pi.smul_apply]
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    rw [childInclusion_apply,childInclusion_adjoint_apply]
  · rename_i h
    rw [childInclusion_zero e _ z h,smul_zero]

theorem childEmbed_restrict (A : Matrix X X ℂ) :
    (childInclusion e)ᴴ * childEmbed e A * childInclusion e = A := by
  rw [childEmbed,← Matrix.mul_assoc,← Matrix.mul_assoc,childInclusion_isometry,
    Matrix.one_mul,Matrix.mul_assoc,childInclusion_isometry,Matrix.mul_one]

theorem childEmbed_mul (A B : Matrix X X ℂ) :
    childEmbed e A * childEmbed e B = childEmbed e (A*B) := by
  simp only [childEmbed,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (childInclusion e)ᴴ,childInclusion_isometry,Matrix.mul_one]

omit [Fintype Z] in
theorem childEmbed_adjoint (A : Matrix X X ℂ) :
    (childEmbed e A)ᴴ = childEmbed e Aᴴ := by
  simp [childEmbed,Matrix.mul_assoc]

theorem childEmbed_trace (A : Matrix X X ℂ) :
    (childEmbed e A).trace = A.trace := by
  rw [childEmbed,Matrix.trace_mul_comm,← Matrix.mul_assoc,childInclusion_isometry,Matrix.one_mul]

theorem childGram_restrict {L : ℝ} (hL : 0 < L)
    (hcard : (Fintype.card Z:ℝ) = L * Fintype.card X) (v : Z → ℂ) :
    rowGram (v ∘ e) = L • ((childInclusion e)ᴴ * rowGram v * childInclusion e) := by
  have he : (childInclusion e)ᴴ * rowGram v * childInclusion e =
      (rowGram v).submatrix e e := by
    ext i j
    simp [childInclusion,Matrix.mul_apply]
  rw [he]
  ext i j
  rw [Matrix.smul_apply,Matrix.submatrix_apply,rowGram_apply,rowGram_apply,← mul_smul,
    hcard,mul_inv,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  rfl

/-- Formula (rq:embed) holds for every physical row, before taking any
conditional mean. The factor `L` compensates for the child point masses. -/
theorem childGramEmbed {L : ℝ} (hL : 0 < L)
    (hcard : (Fintype.card Z:ℝ) = L * Fintype.card X) (v : Z → ℂ) :
    childEmbed e (rowGram (v ∘ e)) = childMultiplier e L * rowGram v * childMultiplier e L := by
  rw [childGram_restrict e hL hcard,childEmbed,childMultiplier]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Real.mul_self_sqrt hL.le,
    Matrix.mul_assoc]

/-- The child embedding for nested grid intervals. -/
def columnInclusion {K J : Finset ℤ} (h : K ⊆ J) : K ↪ J :=
  ⟨fun z => ⟨z.val,h z.property⟩,fun _ _ he =>
    Subtype.ext (congrArg (fun z : J => z.val) he)⟩

theorem childGramEmbed_column {R : Type*} {K J : Finset ℤ} (h : K ⊆ J)
    {L : ℝ} (hL : 0 < L) (hcard : (J.card:ℝ) = L*K.card) (F : R × ℤ → ℂ) (r : R) :
    let e := columnInclusion h
    childEmbed e (rowGram (columnData F K r)) =
      childMultiplier e L * rowGram (columnData F J r) * childMultiplier e L := by
  intro e
  exact childGramEmbed e hL (by simpa only [Fintype.card_coe] using hcard) (columnData F J r)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Z : Type*} [Fintype X] [Fintype Z]

def matrixPositiveSingularValues (A : Matrix Z Z ℂ) : Multiset ℝ :=
  (univ.val.map (fun i : SingularIndex (EuclideanSpace ℂ Z) =>
    A.toEuclideanLin.singularValues i.val)).filter (0 < ·)

theorem matrixNuclear_eq_sum (A : Matrix Z Z ℂ) :
    matrixNuclear A = (matrixPositiveSingularValues A).sum := by
  rw [matrixPositiveSingularValues,Multiset.filter_map]
  let f := fun i : SingularIndex (EuclideanSpace ℂ Z) => A.toEuclideanLin.singularValues i.val
  change matrixNuclear A = ∑ i ∈ univ.filter (fun i => 0 < f i), f i
  rw [← sum_subtype_eq_sum_filter,subtype_univ]
  rfl

def rootSingularValues (s : Multiset ℂ) : Multiset ℝ :=
  (s.map (fun x => Real.sqrt x.re)).filter (0 < ·)

private theorem rootSingularValues_add_zero (n : ℕ) (s : Multiset ℂ) :
    rootSingularValues (n • {0} + s) = rootSingularValues s := by
  unfold rootSingularValues
  rw [Multiset.map_add,Multiset.filter_add,Multiset.nsmul_singleton,Multiset.map_replicate,
    ← Multiset.nsmul_singleton,Multiset.filter_nsmul]
  simp

private theorem matrixPositiveSingularValues_roots (A : Matrix Z Z ℂ) :
    matrixPositiveSingularValues A = rootSingularValues (Aᴴ*A).charpoly.roots := by
  let T := A.toEuclideanLin
  have h : (Aᴴ*A).charpoly = (T.adjoint ∘ₗ T).charpoly := by
    have he : (Aᴴ*A).toEuclideanLin = T.adjoint ∘ₗ T := by
      unfold T
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext1 x
      simp only [LinearMap.comp_apply,Matrix.toLpLin_apply,Matrix.mulVec_mulVec]
    rw [← he,Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.charpoly_toLin]
  rw [h,T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues rfl,
    rootSingularValues,Multiset.map_map,matrixPositiveSingularValues]
  congr 2
  funext i
  exact T.singularValues_fin rfl i

/-- The normalized zero extension preserves the multiplicities of all
positive singular values. The two Gram characteristic polynomials differ
only by powers of the indeterminate. -/
theorem childEmbed_singularValues (e : X ↪ Z) (A : Matrix X X ℂ) :
    matrixPositiveSingularValues (childEmbed e A) = matrixPositiveSingularValues A := by
  rw [matrixPositiveSingularValues_roots,matrixPositiveSingularValues_roots,
    childEmbed_adjoint,childEmbed_mul]
  let T := Aᴴ*A
  let J := childInclusion e
  have he := Matrix.charpoly_mul_comm' (J*T) Jᴴ
  have hJ : Jᴴ * J = 1 := childInclusion_isometry e
  rw [← Matrix.mul_assoc Jᴴ J T,hJ,Matrix.one_mul] at he
  have hr := congrArg (fun p : Polynomial ℂ => p.roots) he
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow,Polynomial.roots_X_pow] at hr
  have hs := congrArg rootSingularValues hr
  rw [rootSingularValues_add_zero,rootSingularValues_add_zero] at hs
  exact hs

theorem childEmbed_nuclear (e : X ↪ Z) (A : Matrix X X ℂ) :
    matrixNuclear (childEmbed e A) = matrixNuclear A := by
  rw [matrixNuclear_eq_sum,matrixNuclear_eq_sum,childEmbed_singularValues]

theorem childEmbed_HSsq (e : X ↪ Z) (A : Matrix X X ℂ) :
    matrixHSsq (childEmbed e A) = matrixHSsq A := by
  rw [matrixHSsq_trace,childEmbed_adjoint,childEmbed_mul,childEmbed_trace,
    ← matrixHSsq_trace]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

private theorem comparison_exponential {A G t x y : ℝ} (hG : 0 < G) (ht : 0 < t)
    (h : y ≤ G*(A*t+x)) :
    Real.exp (-(1/2:ℝ)*(x/t)) ≤ Real.exp (A/2) * Real.exp (-(2*G)⁻¹*(y/t)) := by
  rw [← Real.exp_add]
  apply Real.exp_monotone
  field_simp
  linarith only [h]

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*}

/-- On each partition piece one can use any of its rows as the representative.
The loss in the decay exponent depends only on the quasi-triangle constant. -/
theorem posteriorRowBlock {side : ProductTileSide} {c : ℤ} {t A a B : ℝ} (ht : 1 ≤ t)
    (hB : 0 ≤ B) {U : I → Finset M.IncidenceRow} (hU : M.ObservationPartition side c t A a U)
    (u : M.IncidenceRow) (p : M.IncidenceRow → ℝ) (hp : ∀ r, 0 ≤ p r)
    (hdecay : ∀ r, t^M.rowDimension*p r ≤ B *
      Real.exp (-(1/2:ℝ)*(M.observationDistance side c r u / t)))
    (F : M.EntryKernel) (K : Finset ℤ) {σ : ℝ} (i : I)
    (hF : ‖rowOperator (U i) K (t^M.rowDimension) F‖ ≤ σ)
    (s : M.IncidenceRow) (hs : s ∈ U i) :
    ‖∑ r ∈ U i, p r • rowGram (columnData F K r)‖ ≤
      B * Real.exp (A/2) * σ^2 *
        Real.exp (-(2*M.gaugeConstant)⁻¹*(M.observationDistance side c s u / t)) := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  have ht₀ := zero_lt_one.trans_le ht
  rw [mul_right_comm _ (σ^2)]
  refine rowGram_block_norm _ _ (pow_pos ht₀ _) p F (by positivity) ?_ hF
  intro r hr
  refine ⟨mul_nonneg (pow_nonneg ht₀.le _) (hp _),(hdecay r).trans ?_⟩
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  apply comparison_exponential hG ht₀
  exact (M.gaugeDist_triangle _ (M.matrixPoint side (r,c)) _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hU.diameter i s hs r hr) le_rfl) hG.le)

theorem conditionalGramOp_decay {A a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (side : ProductTileSide) (c : ℤ) {t : ℝ}, 1 ≤ t →
      ∀ (U : I → Finset M.IncidenceRow), M.ObservationPartition side c t A a U →
      ∀ (u : M.IncidenceRow) (P : ℕ → RowObservation M.IncidenceRow) (n : ℕ)
        (m : Fin (n+1) → M.IncidenceRow),
      (∀ r, t^M.rowDimension * posterior P m r ≤ B *
        Real.exp (-(1/2:ℝ)*(M.observationDistance side c r u / t))) →
      ∀ (F : M.EntryKernel), Summable (fun x => ‖F x‖^2) →
      ∀ (K : Finset ℤ) (σ : ℝ), (∀ i, ‖rowOperator (U i) K (t^M.rowDimension) F‖ ≤ σ) →
        ‖conditionalGram P m (columnData F K)‖ ≤ C * σ^2 := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  obtain ⟨D,hD,hshell⟩ := M.observationExponentialSum
    (by positivity : 0 < (2*M.gaugeConstant)⁻¹)
  refine ⟨B * Real.exp (A/2) * D / a,by positivity,?_⟩
  intro side c t ht U hU u P n m hdecay F hF K σ hOp
  obtain ⟨hw,hw'⟩ := hshell side c ht u
  have hsum := (conditionalGram_summable P m (columnData_energy hF K)).of_norm
  have h := hU.toRowPartition.sum_norm_of_row_bound hsum hw ha
    (pow_pos (zero_lt_one.trans_le ht) M.rowDimension)
    (by positivity : 0 ≤ B * Real.exp (A/2) * σ^2) hw' hU.volume
    (fun i => M.posteriorRowBlock ht hB.le hU u (posterior P m)
      (fun r => (posterior_pos P m r).le) hdecay F K i (hOp i))
  exact h.trans_eq (by ring)

variable [M.AxisLaws]

/-- A single bound for either kernel on the current row partition. The observation
column and the partition are allowed to change with the level. -/
theorem conditionalGramOp {A a : ℝ} (ha : 0 < a) :
    ∃ L₀ C : ℝ, 2 ≤ L₀ ∧ 0 < C ∧
      ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j) {L : ℝ},
      L₀ ≤ L → ∀ k, ObservationAncestors c t L k →
      ∀ (U : I → Finset M.IncidenceRow), M.ObservationPartition side (c k) (t k) A a U →
      ∀ (m : Fin (k+1) → M.IncidenceRow) (F : M.EntryKernel), Summable (fun x => ‖F x‖^2) →
      ∀ (K : Finset ℤ) (σ : ℝ), (∀ i, ‖rowOperator (U i) K ((t k)^M.rowDimension) F‖ ≤ σ) →
        ‖conditionalGram (M.observationSequence side c ht) m (columnData F K)‖ ≤ C * σ^2 := by
  obtain ⟨L₀,B,hL₀,hB,h⟩ := M.posteriorLocal
  obtain ⟨_,_,hpost⟩ := h 1
  obtain ⟨C,hC,hbound⟩ := M.conditionalGramOp_decay (I := I) (A := A) ha hB
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro side c t ht L hL k hpath U hU m F hF K σ hOp
  exact hbound side (c k) (ht k) U hU (m (Fin.last k)) (M.observationSequence side c ht) k m
    (fun r => (hpost side c ht hL k hpath m r).1) F hF K σ hOp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

namespace RowPartition
variable {R I : Type*} {V : I → Finset R} (h : RowPartition V)

theorem restriction_sum (U : Finset R) {K J : Finset ℤ} (hK : K ⊆ J) (F : R × ℤ → ℂ) :
    entryMatrix U K F = ∑ i ∈ U.image h.label, overlapMatrix U K (V i) J F := by
  ext r z
  have hi : h.label r.val ∈ U.image h.label := mem_image_of_mem h.label r.property
  rw [Matrix.sum_apply,sum_eq_single_of_mem _ hi]
  · change F _ = if (r.val,z.val) ∈ V (h.label r.val) ×ˢ J then F _ else 0
    exact (ite_eq_left (mem_product.mpr ⟨h.mem r.val,hK z.property⟩)).symm
  · intro j _ hj
    change (if (r.val,z.val) ∈ V j ×ˢ J then F _ else 0) = 0
    exact ite_eq_right fun hp => hj ((h.label_iff j _).mpr (mem_product.mp hp).1).symm

theorem restriction_norm (U : Finset R) {K J : Finset ℤ} (hK : K ⊆ J)
    (F : R × ℤ → ℂ) {σ T : ℝ} (hT : 1 ≤ T) (b : ℕ)
    (hF : ∀ i, ‖rowOperator (V i) J (T^b) F‖ ≤ σ) (hJ : (J.card:ℝ) = T) :
    tileCountingNorm (entryMatrix U K F) ≤
      ((U.image h.label).card:ℝ) * (σ * Real.sqrt (T^b * T)) := by
  rw [h.restriction_sum U hK]
  refine (tileCountingNorm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have ht := zero_lt_one.trans_le hT
  have hi := hF i
  rw [rowOperator_norm _ _ (pow_nonneg ht.le b),hJ,div_le_iff₀ (by positivity)] at hi
  exact (overlapMatrix_countingNorm_le U K (V i) J F).trans hi

end RowPartition

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*}

def parentRowRadius (A : ℝ) : ℝ :=
  max 1 (M.gaugeConstant * (A+M.gaugeConstant*(M.gaugeConstant*(1+A)+1)))

def parentRowCount (A a : ℝ) : ℝ :=
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  (3:ℝ)^(Fintype.card M.sliceIndices) * (M.parentRowRadius A)^M.rowDimension / a

omit [M.ProductLaws] in
theorem parentRowCount_pos (A : ℝ) {a : ℝ} (ha : 0 < a) : 0 < M.parentRowCount A a := by
  have hr : 0 < M.parentRowRadius A := zero_lt_one.trans_le (le_max_left _ _)
  unfold parentRowCount
  positivity

variable [M.AxisLaws]

private theorem parentRow_near {side : ProductTileSide} {c b : ℤ} {t T A : ℝ}
    (hA : 0 ≤ A) (hT : t ≤ T) (hb : |(c:ℝ)-b| ≤ T)
    {r s p : M.IncidenceRow} (hr : M.observationDistance side b r s ≤ A*T)
    (hs : M.observationDistance side c s p ≤ A*t) :
    M.observationDistance side b r p ≤ M.parentRowRadius A * T := by
  obtain ⟨g,hg,h⟩ := M.observationChart_shift side c b
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hT₀ := (abs_nonneg _).trans hb
  have hg' := hg.le.trans hb
  have hmid : M.observationDistance side b s p ≤
      M.gaugeConstant*(M.gaugeConstant*(1+A)+1)*T := by
    let x := M.matrixPoint side (s,c)
    let y := M.matrixPoint side (p,c)
    rw [observationDistance,h,h,gaugeDist]
    change M.gauge (g*x*(g*y)⁻¹) ≤ _
    rw [show g*x*(g*y)⁻¹ = g*(x*y⁻¹)*g⁻¹ by group,mul_assoc M.gaugeConstant,add_mul,one_mul,
      mul_assoc M.gaugeConstant,add_mul,one_mul]
    refine (M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hG)
    · exact (M.gauge_mul _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add hg' (hs.trans (mul_le_mul_of_nonneg_left hT hA))) hG)
    · rw [M.gauge_inv]
      exact hg'
  refine (M.gaugeDist_triangle _ (M.matrixPoint side (s,b)) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hT₀)
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hr hmid) hG

/-- A current block meets a uniformly bounded number of parent blocks. Count
their disjoint rows in one ball with the parent column endpoint held fixed. -/
theorem parentRows_meeting {side : ProductTileSide} {c b : ℤ} {t T A a : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hT : 1 ≤ T) (ht : t ≤ T) (hb : |(c:ℝ)-b| ≤ T)
    {V : I → Finset M.IncidenceRow} (hV : M.ObservationPartition side b T A a V)
    (U : Finset M.IncidenceRow) (hU : U.Nonempty)
    (hdiam : ∀ s ∈ U, ∀ p ∈ U, M.observationDistance side c s p ≤ A*t) :
    ((U.image hV.toRowPartition.label).card:ℝ) ≤ M.parentRowCount A a := by
  let := M.finiteIndex
  let : Fintype M.sliceIndices := Fintype.ofFinite _
  obtain ⟨p,hp⟩ := hU
  let S := U.image hV.toRowPartition.label
  let X := S.biUnion V
  let e := M.observationChart side b
  have hD : 1 ≤ M.parentRowRadius A * T := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hT
  have hf := M.fiberBall_finite (e p) (zero_le_one.trans hD)
  have hsub : X.map e.toEmbedding ⊆ hf.toFinset := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hy
    obtain ⟨i,hi,hri⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,hsi⟩ := mem_image.mp hi
    have hne := M.parentRow_near hA ht hb
      (hV.diameter i r hri s ((hV.toRowPartition.label_iff _ _).mp hsi)) (hdiam s hs p hp)
    rw [Set.Finite.mem_toFinset]
    unfold observationDistance matrixPoint at hne
    rw [← M.observationChart_val,← M.observationChart_val] at hne
    exact hne
  have hc := (M.fiberBallCount (e p) hD).2
  rw [Set.ncard_eq_toFinset_card _ hf,mul_pow,← mul_assoc] at hc
  have hdis : Set.PairwiseDisjoint (↑S : Set I) V :=
    fun _ _ _ _ hij => hV.toRowPartition.disjoint hij
  unfold parentRowCount
  apply (le_div_iff₀ ha).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le hT) M.rowDimension)).mp
  calc
    _ = ∑ _i ∈ S, a*T^M.rowDimension := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ i ∈ S, ((V i).card:ℝ) := sum_le_sum fun i _ => hV.volume i
    _ = ((X.map e.toEmbedding).card:ℝ) := by unfold X; rw [card_map,card_biUnion hdis,Nat.cast_sum]
    _ ≤ (hf.toFinset.card:ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := hc

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator

namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] {I I' : Type*}

def precedingRowConstant (A a L : ℝ) : ℝ :=
  M.parentRowCount A a * Real.sqrt (L^(M.rowDimension+1))

private theorem volume_root {t T L : ℝ} (hL : 1 ≤ L) (hT : T = L*t) (b : ℕ) :
    Real.sqrt (T^b*T) = Real.sqrt (L^(b+1)) * Real.sqrt (t^b*t) := by
  rw [← Real.sqrt_mul (by positivity),hT,mul_pow,pow_succ]
  ring_nf

/-- Restrict the preceding kernel to the child column and current row set.
The change of measures costs the square root of the parent to child volume ratio. -/
theorem precedingRowOperator {side : ProductTileSide} {c b : ℤ} {t T A a L σ : ℝ}
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hT : T = L*t) (hb : |(c:ℝ)-b| ≤ T)
    (hA : 0 ≤ A) (ha : 0 < a) (hσ : 0 ≤ σ)
    {U : I → Finset M.IncidenceRow} (hU : M.ObservationPartition side c t A a U)
    {V : I' → Finset M.IncidenceRow} (hV : M.ObservationPartition side b T A a V)
    {K J : Finset ℤ} (hK : (K.card:ℝ) = t) (hJ : (J.card:ℝ) = T) (hKJ : K ⊆ J)
    (F : M.EntryKernel) (hF : ∀ j, ‖rowOperator (V j) J (T^M.rowDimension) F‖ ≤ σ) (i : I) :
    ‖rowOperator (U i) K (t^M.rowDimension) F‖ ≤ M.precedingRowConstant A a L * σ := by
  have ht₀ := zero_lt_one.trans_le ht
  have htT : t ≤ T := hT.symm ▸ le_mul_of_one_le_left ht₀.le hL
  have hne : (U i).Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos ha (pow_pos ht₀ _)).trans_le (hU.volume i)))
  have hcount := M.parentRows_meeting hA ha (ht.trans htT) htT hb hV (U i) hne (hU.diameter i)
  have hres := hV.toRowPartition.restriction_norm (U i) hKJ F (ht.trans htT)
    M.rowDimension hF hJ
  rw [rowOperator_norm _ _ (pow_nonneg ht₀.le _),hK,div_le_iff₀ (by positivity)]
  refine hres.trans ((mul_le_mul_of_nonneg_right hcount (by positivity :
    0 ≤ σ * Real.sqrt (T^M.rowDimension * T))).trans_eq ?_)
  rw [volume_root hL hT,precedingRowConstant]
  ring

/-- The two estimates at a positive level use the same current history. The
kernel `F` is controlled on current blocks, and `G` on parent blocks. -/
theorem conditionalGramOp_pair {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ C : ℝ, 2 ≤ L₀ ∧ 0 < C ∧
      ∀ (side : ProductTileSide) (c : ℕ → ℤ) {t : ℕ → ℝ} (ht : ∀ j, 1 ≤ t j) {L : ℝ},
      L₀ ≤ L → ∀ k, ObservationAncestors c t L (k+1) → t k = L*t (k+1) →
      ∀ (U : I → Finset M.IncidenceRow),
        M.ObservationPartition side (c (k+1)) (t (k+1)) A a U →
      ∀ (V : I' → Finset M.IncidenceRow), M.ObservationPartition side (c k) (t k) A a V →
      ∀ (K J : Finset ℤ), (K.card:ℝ) = t (k+1) → (J.card:ℝ) = t k → K ⊆ J →
      ∀ (m : Fin (k+1+1) → M.IncidenceRow) (F G : M.EntryKernel),
        Summable (fun x => ‖F x‖^2) → Summable (fun x => ‖G x‖^2) →
      ∀ (σ : ℝ), 0 ≤ σ →
        (∀ i, ‖rowOperator (U i) K ((t (k+1))^M.rowDimension) F‖ ≤ σ) →
        (∀ j, ‖rowOperator (V j) J ((t k)^M.rowDimension) G‖ ≤ σ) →
      let P := M.observationSequence side c ht
      let D := M.precedingRowConstant A a L
      (∀ i, ‖rowOperator (U i) K ((t (k+1))^M.rowDimension) G‖ ≤ D * σ) ∧
        ‖conditionalGram P m (columnData F K)‖ ≤ C * σ^2 ∧
        ‖conditionalGram P m (columnData G K)‖ ≤ C * (D*σ)^2 := by
  obtain ⟨L₀,C,hL₀,hC,h⟩ := M.conditionalGramOp (I := I) (A := A) ha
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro side c t ht L hL k hpath hT U hU V hV K J hK hJ hKJ m F G hF hG σ hσ hf hg P D
  have hL₁ : 1 ≤ L := (by norm_num : (1:ℝ) ≤ 2).trans (hL₀.trans hL)
  have hprev := M.precedingRowOperator (ht (k+1)) hL₁ hT
    (hpath.endpoint k (Nat.le_succ _)) hA ha hσ hU hV hK hJ hKJ G hg
  have hcur := h side c ht hL (k+1) hpath U hU m
  exact ⟨hprev,hcur F hF K σ hf,hcur G hG K (D*σ) hprev⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

abbrev ColumnTileLabel (j : ℤ) := {i : M.ProductTileIndex // i.col = j}

def columnTileRows (side : ProductTileSide) (s : ℕ) (j : ℤ)
    (i : M.ColumnTileLabel j) : Finset M.IncidenceRow :=
  M.productTileRows side s i.val

/-- On the column with index `j`, the rows of the actual truncation tiles
form an admissible partition at the column's left endpoint. -/
theorem columnTilePartition (side : ProductTileSide) {s : ℕ} (hs : 0 < s) (j : ℤ) :
    M.ObservationPartition side (j*s) s M.productTileDiameter 1 (M.columnTileRows side s j) := by
  have hz : j*s ∈ tileInterval s j := by
    rw [← tileInterval_offset,sub_self,mem_Ico]
    exact ⟨le_rfl,by exact_mod_cast hs⟩
  have hcol (i : M.ColumnTileLabel j) : j*s ∈ tileInterval s i.val.col := i.property.symm ▸ hz
  refine ⟨⟨?_⟩,?_,?_⟩
  · intro r
    obtain ⟨i,hi,hu⟩ := M.productTile_partition side hs r (j*s)
    have hij : i.col = j :=
      ((mem_tileInterval_iff hs _ _).mp (mem_product.mp hi).2).symm.trans
        ((mem_tileInterval_iff hs _ _).mp hz)
    refine ⟨⟨i,hij⟩,(mem_product.mp hi).1,?_⟩
    exact fun l hl => Subtype.ext (hu l.val (mem_product.mpr ⟨hl,hcol l⟩))
  · intro i
    rw [columnTileRows,M.productTileRows_card,one_mul,Nat.cast_pow]
  · intro i r hr u hu
    exact M.productTile_diameter side hs i.val (mem_product.mpr ⟨hr,hcol i⟩)
      (mem_product.mpr ⟨hu,hcol i⟩)

omit [M.AxisLaws] in
theorem columnTileOperator_norm (side : ProductTileSide) (s : ℕ) {j : ℤ}
    (i : M.ColumnTileLabel j) (F : M.EntryKernel) :
    ‖rowOperator (M.columnTileRows side s j i) (tileInterval s j)
        ((s:ℝ)^M.rowDimension) F‖ = tileProbabilityNorm (M.tileMatrix side s i.val F) := by
  rcases i with ⟨i,rfl⟩
  rw [columnTileRows,← Nat.cast_pow,← M.productTileRows_card side s i,rowOperator_probability]
  rfl

omit [M.AxisLaws] in
theorem entrySupported_summable {W : Finset M.MatrixEntry} {F : M.EntryKernel}
    (hF : M.entrySupported W F) : Summable (fun x => ‖F x‖^2) := by
  apply summable_of_ne_finset_zero (s := W)
  intro x hx
  have h : F x = 0 := Classical.byContradiction fun he => hx (hF x he)
  simp [h]

theorem truncateLevels_gramEnergy (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ x, ‖F x‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (hn : n ≤ K+1) :
    let G := M.truncateLevels side hL K F σ n
    Summable (fun x => ‖G x‖^2) ∧
      (∑' x, ‖G x‖^2) ≤ M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨_,_,h⟩ := M.truncate_levels
  obtain ⟨hs,hu,_⟩ := (h side hL hD F hF hmax hσ).1 n hn
  exact ⟨M.entrySupported_summable hs,(M.entryEnergy_tsum hs).trans_le hu⟩

/-- The integrated trace bound for either the current or the preceding
truncation state, with all histories and all columns included. -/
theorem truncateLevels_gramTrace (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ x, ‖F x‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (hn : n ≤ K+1)
    (P : ℤ → ℕ → RowObservation M.IncidenceRow) (k : ℕ) :
    let G := M.truncateLevels side hL K F σ n
    let f := columnGramCost P k G (scale L K k)
    Summable f ∧ (∑' z, f z) ≤
      M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension := by
  obtain ⟨hs,hu⟩ := M.truncateLevels_gramEnergy side hL hD F hF hmax hσ n hn
  have hg := (conditionalGramTrace P k hs (truncationScale_pos hL K k)).2
  exact ⟨hg.summable,hg.tsum_eq.trans_le hu⟩

/-- Specialize the operator estimate to the column containing `z`, with
its ancestor labels and current truncation state. -/
theorem truncateLevels_gramOp :
    ∃ L₀ C : ℝ, 2 ≤ L₀ ∧ 0 < C ∧
    ∀ (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L), L₀ ≤ L → scale L K 0 ≤ D →
      ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      ∀ {σ : ℝ}, 0 < σ → ∀ k, k ≤ K → ∀ z : ℤ, ∀ m : Fin (k+1) → M.IncidenceRow,
      let s := scale L K k
      let P := M.observationSequence side (observationColumn L K z)
        (t := fun i => (scale L K i:ℝ)) (fun i => Nat.one_le_cast.mpr (truncationScale_pos hL K i))
      let G := M.truncateLevels side hL K F σ (k+1)
      ‖conditionalGram P m (columnData G (tileInterval s (z/s)))‖ ≤ C*σ^2 := by
  let I := ℤ × M.Vertical (R := ℤ)
  obtain ⟨L₀,C,hL₀,hC,h⟩ := M.conditionalGramOp (I := I)
    (A := M.productTileDiameter) zero_lt_one
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro side D L K hL hlarge hD F hF hmax σ hσ k hk z m s P G
  let j := z / (s:ℤ)
  let e : I ≃ M.ColumnTileLabel j :=
    { toFun := fun p => ⟨⟨p.1,j,p.2⟩,rfl⟩
      invFun := fun i => (i.val.row,i.val.vertical)
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨x,y,u⟩,hy⟩; change y = j at hy; subst y; rfl }
  let U := M.columnTileRows side s j
  have hU := M.columnTilePartition side (truncationScale_pos hL K k) j
  have hU' : M.ObservationPartition side (j*s) s M.productTileDiameter 1 (U ∘ e) := by
    refine ⟨⟨?_⟩,fun i => hU.volume (e i),fun i => hU.diameter (e i)⟩
    intro r
    obtain ⟨i,hi,hu⟩ := hU.partition r
    refine ⟨e.symm i,?_,?_⟩
    · change r ∈ U (e (e.symm i))
      rw [e.apply_symm_apply]
      exact hi
    · exact fun l hl => e.injective ((hu _ hl).trans (e.apply_symm_apply i).symm)
  have hpath := observationColumnPath hL hk z
  have hsum := (M.truncateLevels_gramEnergy side hL hD F hF hmax hσ (k+1)
    (Nat.succ_le_succ hk)).1
  refine h side (observationColumn L K z) hpath.1 hlarge k hpath.2 (U ∘ e) hU'
    m G hsum (tileInterval s j) σ ?_
  intro i
  change ‖rowOperator (M.columnTileRows side s j (e i)) (tileInterval s j)
    ((s:ℝ)^M.rowDimension) G‖ ≤ σ
  rw [M.columnTileOperator_norm]
  exact M.truncateLevels_norm side hL K F hσ.le k (e i).val

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

variable {R : Type*} {n : ℕ}

def gramKernelChange (P : ℕ → RowObservation R) (K : Finset ℤ)
    (F G : R × ℤ → ℂ) (m : Fin (n+1) → R) : Matrix K K ℂ :=
  conditionalGram P m (columnData F K) - conditionalGram P m (columnData G K)

def gramBlockChange (P : ℕ → RowObservation R) (K : Finset ℤ)
    (F G : R × ℤ → ℂ) (U : Finset R) (m : Fin (n+1) → R) : Matrix K K ℂ :=
  (∑ r ∈ U, posterior P m r • rowGram (columnData F K r)) -
    ∑ r ∈ U, posterior P m r • rowGram (columnData G K r)

def gramChangeRank (K : Finset ℤ) (F G : R × ℤ → ℂ) (U : Finset R) : ℝ :=
  tileLinearRank (entryMatrix U K G - entryMatrix U K F)

theorem gramChangeRank_nonneg (K : Finset ℤ) (F G : R × ℤ → ℂ) (U : Finset R) :
    0 ≤ gramChangeRank K F G U := Nat.cast_nonneg _

theorem gramChange_blocks {I : Type*} {U : I → Finset R} (hU : RowPartition U)
    (P : ℕ → RowObservation R) (K : Finset ℤ) (F G : R × ℤ → ℂ)
    (hF : Summable (fun x => ‖F x‖^2)) (hG : Summable (fun x => ‖G x‖^2))
    (m : Fin (n+1) → R) :
    HasSum (fun i => gramBlockChange P K F G (U i) m) (gramKernelChange P K F G m) :=
  (hU.sum_blocks _ (conditionalGram_summable P m (columnData_energy hF K)).of_norm).sub
    (hU.sum_blocks _ (conditionalGram_summable P m (columnData_energy hG K)).of_norm)

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*}

def gramBlockConstant (A B D : ℝ) : ℝ := 2*(B * Real.exp (A/2))*(1+D^2)

theorem gramBlockConstant_pos {A B D : ℝ} (hB : 0 < B) : 0 < gramBlockConstant A B D := by
  unfold gramBlockConstant
  positivity

theorem conditionalGramChange_block {side : ProductTileSide} {c : ℤ} {t A a B D σ : ℝ}
    (ht : 1 ≤ t) (hB : 0 < B) {U : I → Finset M.IncidenceRow}
    (hU : M.ObservationPartition side c t A a U)
    (P : ℕ → RowObservation M.IncidenceRow) (m : Fin (n+1) → M.IncidenceRow)
    (hp : ∀ r, t^M.rowDimension * posterior P m r ≤ B *
      Real.exp (-(1/2:ℝ)*(M.observationDistance side c r (m (Fin.last n)) / t)))
    (K : Finset ℤ) (F G : M.EntryKernel) (i : I)
    (hF : ‖rowOperator (U i) K (t^M.rowDimension) F‖ ≤ σ)
    (hG : ‖rowOperator (U i) K (t^M.rowDimension) G‖ ≤ D*σ)
    (s : M.IncidenceRow) (hs : s ∈ U i) :
    matrixNuclear (gramBlockChange P K F G (U i) m) ≤
      gramBlockConstant A B D * σ^2 * gramChangeRank K F G (U i) *
        Real.exp (-(2*M.gaugeConstant)⁻¹*(M.observationDistance side c (m (Fin.last n)) s / t)) := by
  have h := M.posteriorRowBlock ht hB.le hU (m (Fin.last n)) (posterior P m)
    (fun r => (posterior_pos P m r).le) hp
  refine (rowGram_change_rank (U i) K (posterior P m) F G).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (h F K i hF s hs) (h G K i hG s hs))
    (by positivity)).trans_eq ?_
  rw [M.observationDistance_symm side c s]
  unfold gramBlockConstant gramChangeRank
  ring

def gramColumnCost (P : ℕ → RowObservation M.IncidenceRow) (K : Finset ℤ)
    (F G : M.EntryKernel) (m : Fin (n+1) → M.IncidenceRow) : ℝ :=
  historyMass P m * matrixNuclear (gramKernelChange P K F G m)

theorem gramColumnCost_nonneg (P : ℕ → RowObservation M.IncidenceRow) (K : Finset ℤ)
    (F G : M.EntryKernel) (m : Fin (n+1) → M.IncidenceRow) :
    0 ≤ M.gramColumnCost P K F G m :=
  mul_nonneg (historyMass_pos P m).le (matrixNuclear_nonneg _)

/-- The preceding kernel is already restricted to the current partition.
The current history is used for both conditional Grams. -/
theorem conditionalGramChange_column {A B D : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (side : ProductTileSide) (c : ℤ) {t a σ : ℝ}, 1 ≤ t → 0 < a →
    ∀ (U : I → Finset M.IncidenceRow), M.ObservationPartition side c t A a U →
    ∀ (P : ℕ → RowObservation M.IncidenceRow) (n : ℕ),
    (∀ (m : Fin (n+1) → M.IncidenceRow) r, t^M.rowDimension * posterior P m r ≤ B *
      Real.exp (-(1/2:ℝ)*(M.observationDistance side c r (m (Fin.last n)) / t))) →
    ∀ (K : Finset ℤ) (F G : M.EntryKernel),
    Summable (fun x => ‖F x‖^2) → Summable (fun x => ‖G x‖^2) →
    (∀ i, ‖rowOperator (U i) K (t^M.rowDimension) F‖ ≤ σ) →
    (∀ i, ‖rowOperator (U i) K (t^M.rowDimension) G‖ ≤ D*σ) →
    Summable (fun i => gramChangeRank K F G (U i)) →
    let f := fun m : Fin (n+1) → M.IncidenceRow => M.gramColumnCost P K F G m
    Summable f ∧ (∑' m, f m) ≤ C*σ^2*t^M.rowDimension * ∑' i, gramChangeRank K F G (U i) := by
  have hG := zero_lt_one.trans_le M.one_le_gaugeConstant
  obtain ⟨H,hH,h⟩ := M.observationExponentialSum
    (by positivity : 0 < (2*M.gaugeConstant)⁻¹)
  have hC := gramBlockConstant_pos (A := A) (D := D) hB
  refine ⟨gramBlockConstant A B D * H,by positivity,?_⟩
  intro side c t a σ ht ha U hU P n hp K F G hf hg hF hG' hn f
  have ht₀ := zero_lt_one.trans_le ht
  rw [← tsum_mul_left]
  refine matrixNuclear_cost (fun m : Fin (n+1) → M.IncidenceRow => historyMass P m)
    (historyMass_pos P) (gramKernelChange P K F G)
    (fun i => gramBlockChange P K F G (U i))
    (gramChange_blocks hU.toRowPartition P K F G hf hg) (hn.mul_left _) ?_
  intro i
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos ha (pow_pos ht₀ _)).trans_le (hU.volume i)))
  let w := fun r => Real.exp (-(2*M.gaugeConstant)⁻¹*(M.observationDistance side c r s / t))
  let E := gramBlockConstant A B D * σ^2 * gramChangeRank K F G (U i)
  have hE := gramChangeRank_nonneg K F G (U i)
  have hE₀ : 0 ≤ E := by unfold E; positivity
  obtain ⟨hw,hu⟩ := h side c ht s
  have he := (historyCost_last P n (f := w) (fun _ => (Real.exp_pos _).le) hw).mul_left E
  have hle (m : Fin (n+1) → M.IncidenceRow) :
      historyMass P m * matrixNuclear (gramBlockChange P K F G (U i) m) ≤
        E * (historyMass P m * w (m (Fin.last n))) := by
    rw [mul_left_comm E]
    exact mul_le_mul_of_nonneg_left
      (M.conditionalGramChange_block ht hB hU P m (hp m) K F G i (hF i) (hG' i) s hs)
      (historyMass_pos P m).le
  have hsum := he.summable.of_nonneg_of_le
    (fun m => mul_nonneg (historyMass_pos P m).le (matrixNuclear_nonneg _)) hle
  refine ⟨hsum,(hsum.tsum_le_tsum hle he.summable).trans (he.tsum_eq.trans_le ?_)⟩
  refine (mul_le_mul_of_nonneg_left hu hE₀).trans_eq ?_
  unfold E
  ring

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

theorem tileInterval_left {s : ℕ} (hs : 0 < s) (j : ℤ) : j*s ∈ tileInterval s j := by
  rw [← tileInterval_offset,sub_self,mem_Ico]
  exact ⟨le_rfl,by exact_mod_cast hs⟩

theorem observationColumn_left {L : ℕ} (hL : 2 ≤ L) (K n : ℕ) (j : ℤ) :
    observationColumn L K (j * scale L K n) n = j * scale L K n := by
  have hs := truncationScale_pos hL K n
  rw [observationColumn,(mem_tileInterval_iff hs _ _).mp (tileInterval_left hs j)]

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] {I : Type*}

def gridObservations (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K n : ℕ)
    (j : ℤ) : ℕ → RowObservation M.IncidenceRow :=
  M.observationSequence side (observationColumn L K (j * scale L K n))
    (t := fun l => (scale L K l:ℝ)) (fun l => Nat.one_le_cast.mpr (truncationScale_pos hL K l))

/-- The admissible row partition can depend on both the level and the column. -/
structure GramGridFamily (side : ProductTileSide) (L K : ℕ) (A a σ : ℝ)
    (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel) : Prop where
  energy : ∀ n ≤ K, Summable (fun x => ‖F n x‖^2)
  partition : ∀ n ≤ K, ∀ j, M.ObservationPartition side (j * scale L K n)
    (scale L K n) A a (U n j)
  op : ∀ n ≤ K, ∀ j i, ‖rowOperator (U n j i) (tileInterval (scale L K n) j)
    ((scale L K n:ℝ)^M.rowDimension) (F n)‖ ≤ σ

def gramRankLayer (L K : ℕ) (U : ℕ → ℤ → I → Finset M.IncidenceRow)
    (F : ℕ → M.EntryKernel) (k : ℕ) (z : ℤ × I) : ℝ :=
  let s := scale L K (k+1)
  (s:ℝ)^M.homogeneousDimension *
    gramChangeRank (tileInterval s z.1) (F (k+1)) (F k) (U (k+1) z.1 z.2)

def gramChangeCost (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : ℕ → M.EntryKernel) (k : ℕ) (z : ℤ × (Fin (k+1+1) → M.IncidenceRow)) : ℝ :=
  let s := scale L K (k+1)
  (s:ℝ) * M.gramColumnCost (M.gridObservations side hL K (k+1) z.1) (tileInterval s z.1)
    (F (k+1)) (F k) z.2

variable [M.AxisLaws]

theorem gramGrid_preceding {side : ProductTileSide} {L K : ℕ} (hL : 2 ≤ L) {A a σ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hσ : 0 ≤ σ)
    {U : ℕ → ℤ → I → Finset M.IncidenceRow} {F : ℕ → M.EntryKernel}
    (h : M.GramGridFamily side L K A a σ U F) {k : ℕ} (hk : k < K) (j : ℤ) (i : I) :
    let s := scale L K (k+1)
    ‖rowOperator (U (k+1) j i) (tileInterval s j) ((s:ℝ)^M.rowDimension) (F k)‖ ≤
      M.precedingRowConstant A a L * σ := by
  intro s
  let T := scale L K k
  let z := j * (s:ℤ)
  let l := z / (T:ℤ)
  have hs := truncationScale_pos hL K (k+1)
  have hT : (T:ℝ) = L*(s:ℝ) := by exact_mod_cast (scale_succ_mul (L := L) hk)
  have hb : |(z:ℝ) - ((l*(T:ℤ):ℤ):ℝ)| ≤ T := by
    have hh := (observationColumnPath hL hk z).2.endpoint k (Nat.le_succ k)
    dsimp only [z,s] at hh
    rw [observationColumn_left hL] at hh
    exact hh
  have hKJ : tileInterval s j ⊆ tileInterval T l :=
    productTileColumns_nested (Nat.le_succ k) (tileInterval_left hs j)
      (observationColumn_mem hL K z k)
  exact M.precedingRowOperator (Nat.one_le_cast.mpr hs)
    (Nat.one_le_cast.mpr (by omega : 1 ≤ L)) hT hb hA ha hσ (h.partition _ hk j)
    (h.partition _ hk.le l) (by simp [s]) (by simp [T]) hKJ (F k) (h.op _ hk.le l) i

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
open RowObservation

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] {I : Type*}

omit [M.ProductLaws] [M.AxisLaws] in
private theorem volume_id (s : ℕ) :
    (s:ℝ)^M.homogeneousDimension = (s:ℝ)^M.rowDimension * s := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  rw [← pow_succ,rowDimension,Nat.sub_add_cancel hq]

/-- The estimate for a change from level `k` to `k+1` is uniform in the
grid length. Both Grams use the latter column and the latter history. -/
theorem conditionalGramChange_layer {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (side : ProductTileSide) (K : ℕ) {σ : ℝ}, 0 ≤ σ →
    ∀ (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel),
      M.GramGridFamily side L K A a σ U F → ∀ k, k < K →
      Summable (M.gramRankLayer L K U F k) →
      Summable (M.gramChangeCost side hL K F k) ∧
      (∑' z, M.gramChangeCost side hL K F k z) ≤ C*σ^2 * ∑' z, M.gramRankLayer L K U F k z := by
  obtain ⟨L₀,B,hL₀,hB,hpost⟩ := M.posteriorLocal
  obtain ⟨_,_,hp⟩ := hpost 1
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hlarge
  obtain ⟨C,hC,h⟩ := M.conditionalGramChange_column (I := I)
    (A := A) (D := M.precedingRowConstant A a L) hB
  refine ⟨C,hC,?_⟩
  intro side K σ hσ U F hF k hk hs
  let s := scale L K (k+1)
  have hs₀ : 0 < s := truncationScale_pos hL K _
  let r := fun z : ℤ × I => gramChangeRank (tileInterval s z.1) (F (k+1)) (F k)
    (U (k+1) z.1 z.2)
  have hr : Summable r := by
    have he : M.gramRankLayer L K U F k = fun z => (s:ℝ)^M.homogeneousDimension * r z := rfl
    rw [he] at hs
    have hn : (s:ℝ)^M.homogeneousDimension ≠ 0 := by positivity
    simpa only [mul_div_cancel_left₀ _ hn] using hs.div_const ((s:ℝ)^M.homogeneousDimension)
  have hpos : 0 ≤ M.gramChangeCost side hL K F k :=
    fun _ => mul_nonneg (Nat.cast_nonneg _) (M.gramColumnCost_nonneg _ _ _ _ _)
  rw [hs.tsum_prod,← tsum_mul_left]
  refine sumCost_product hpos (hs.prod.mul_left _) ?_
  intro j
  let z := j * (s:ℤ)
  let P := M.gridObservations side hL K (k+1) j
  have hpath := observationColumnPath hL hk z
  have hdecay (m : Fin (k+1+1) → M.IncidenceRow) (x) :
      (s:ℝ)^M.rowDimension * posterior P m x ≤ B *
        Real.exp (-(1/2:ℝ)*(M.observationDistance side z x (m (Fin.last (k+1))) / s)) := by
    have hd := (hp side (observationColumn L K z) hpath.1 hlarge (k+1) hpath.2 m x).1
    have hc : observationColumn L K z (k+1) = z := observationColumn_left hL K _ j
    rw [hc] at hd
    exact hd
  obtain ⟨hsum,hu⟩ := h side z (Nat.one_le_cast.mpr hs₀) ha (U (k+1) j) (hF.partition _ hk j)
    P (k+1) hdecay (tileInterval s j) (F (k+1)) (F k) (hF.energy _ hk)
    (hF.energy _ hk.le) (hF.op _ hk j) (M.gramGrid_preceding hL hA ha hσ hF hk j) (hr.prod_factor j)
  refine ⟨hsum.mul_left (s:ℝ),?_⟩
  change (∑' m : Fin (k+1+1) → M.IncidenceRow, (s:ℝ) * M.gramColumnCost P (tileInterval s j)
    (F (k+1)) (F k) m) ≤ C*σ^2 * ∑' i, (s:ℝ)^M.homogeneousDimension * r (j,i)
  rw [tsum_mul_left,tsum_mul_left,M.volume_id]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg s)).trans_eq ?_
  change (s:ℝ) * (C*σ^2*(s:ℝ)^M.rowDimension * ∑' i, r (j,i)) = _
  ring

/-- Sum the trace cost over all positive levels and their columns and
histories. The bound is uniform in the kernel and depends on the scale ratio. -/
theorem conditionalGramChange {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (side : ProductTileSide) (K : ℕ) {σ : ℝ}, 0 < σ →
    ∀ (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel),
      M.GramGridFamily side L K A a σ U F →
      (∀ k < K, Summable (M.gramRankLayer L K U F k)) → ∀ {V : ℝ},
      (∑ k ∈ range K, ∑' z, M.gramRankLayer L K U F k z) ≤ V/σ^2 →
      (∀ k < K, Summable (M.gramChangeCost side hL K F k)) ∧
      (∑ k ∈ range K, ∑' z, M.gramChangeCost side hL K F k z) ≤ C*V := by
  obtain ⟨L₀,hL₀,h⟩ := M.conditionalGramChange_layer (I := I) hA ha
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,hC,hbound⟩ := h hL hl
  refine ⟨C,hC,?_⟩
  intro side K σ hσ U F hF hs V hv
  have hu (k) (hk : k < K) := hbound side K hσ.le U F hF k hk (hs k hk)
  refine ⟨fun k hk => (hu k hk).1,?_⟩
  refine (sum_le_sum (s := range K) (fun k hk => (hu k (mem_range.mp hk)).2)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*σ^2)).trans_eq ?_
  field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev GramTileLabel := ℤ × M.Vertical (R := ℤ)

def gramTileEquiv : (ℤ × M.GramTileLabel) ≃ M.ProductTileIndex where
  toFun z := ⟨z.2.1,z.1,z.2.2⟩
  invFun i := (i.col,i.row,i.vertical)
  left_inv _ := rfl
  right_inv _ := rfl

def gramTileRows (side : ProductTileSide) (L K n : ℕ) (j : ℤ)
    (i : M.GramTileLabel) : Finset M.IncidenceRow :=
  M.productTileRows side (scale L K n) (M.gramTileEquiv (j,i))

def gramTileKernel (side : ProductTileSide) {L : ℕ} (hL : 2 ≤ L) (K : ℕ)
    (F : M.EntryKernel) (σ : ℝ) (n : ℕ) : M.EntryKernel :=
  M.truncateLevels side hL K F σ (n+1)

theorem gramTileRank_sum (side : ProductTileSide) {L K : ℕ} (hL : 2 ≤ L) (F : M.EntryKernel)
    (σ : ℝ) (k : ℕ) {W : Finset M.MatrixEntry}
    (hF : M.entrySupported W (M.truncateLevels side hL K F σ (k+1))) :
    HasSum (M.gramRankLayer L K (M.gramTileRows side L K) (M.gramTileKernel side hL K F σ) k)
      (M.layerRankCost side (truncationScale_pos hL K (k+1)) W
        (M.truncateLevels side hL K F σ (k+1)) σ) := by
  let s := scale L K (k+1)
  let G := M.truncateLevels side hL K F σ (k+1)
  let f := fun i => ((M.productTile side s i).card : ℝ) * M.deletedTileRank side s i G σ
  have he : M.gramRankLayer L K (M.gramTileRows side L K) (M.gramTileKernel side hL K F σ) k =
      f ∘ M.gramTileEquiv := by
    funext z
    change (s:ℝ)^M.homogeneousDimension *
      gramChangeRank _ _ _ _ = ((M.productTile side s (M.gramTileEquiv z)).card : ℝ) *
        M.deletedTileRank side s (M.gramTileEquiv z) G σ
    rw [M.productTile_card,Nat.cast_pow]
    exact congrArg (fun n : ℕ => (s:ℝ)^M.homogeneousDimension * n)
      (M.truncateLevels_rank side hL K F σ (k+1) (M.gramTileEquiv z))
  rw [he,M.gramTileEquiv.hasSum_iff]
  have hs := truncationScale_pos hL K (k+1)
  have h : Summable f := by
    refine summable_of_ne_finset_zero (s := M.meetingTiles side hs W) ?_
    intro i hi
    dsimp only [f,G,s]
    rw [M.deletedTileRank_eq_zero side hs i hF hi σ,Nat.cast_zero,mul_zero]
  exact h.hasSum_iff.mpr (M.layerRankCost_tsum side hs hF σ)

variable [M.AxisLaws]

set_option maxHeartbeats 500000 in
theorem gramTileFamily (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L)
    (hD : scale L K 0 ≤ D) (F : M.EntryKernel) (hF : M.entrySupported (M.matrixBox D) F)
    (hmax : ∀ x, ‖F x‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    M.GramGridFamily side L K M.productTileDiameter 1 σ
      (M.gramTileRows side L K) (M.gramTileKernel side hL K F σ) := by
  refine ⟨fun n hn => (M.truncateLevels_gramEnergy side hL hD F hF hmax hσ (n+1)
    (Nat.succ_le_succ hn)).1,?_,?_⟩
  · intro n hn j
    let e : M.GramTileLabel ≃ M.ColumnTileLabel j :=
      { toFun := fun p => ⟨⟨p.1,j,p.2⟩,rfl⟩
        invFun := fun i => (i.val.row,i.val.vertical)
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨x,y,u⟩,hy⟩; change y = j at hy; subst y; rfl }
    have hU := M.columnTilePartition side (truncationScale_pos hL K n) j
    refine ⟨⟨?_⟩,fun i => hU.volume (e i),fun i => hU.diameter (e i)⟩
    intro r
    obtain ⟨i,hi,hu⟩ := hU.partition r
    refine ⟨e.symm i,?_,?_⟩
    · change r ∈ M.columnTileRows side (scale L K n) j (e (e.symm i))
      rw [e.apply_symm_apply]
      exact hi
    · exact fun l hl => e.injective ((hu (e l) hl).trans (e.apply_symm_apply i).symm)
  · intro n hn j i
    let l : M.ColumnTileLabel j := ⟨M.gramTileEquiv (j,i),rfl⟩
    change ‖rowOperator (M.columnTileRows side (scale L K n) j l)
      (tileInterval (scale L K n) j) ((scale L K n:ℝ)^M.rowDimension)
      (M.truncateLevels side hL K F σ (n+1))‖ ≤ σ
    rw [M.columnTileOperator_norm]
    exact M.truncateLevels_norm side hL K F hσ.le n l.val

/-- The deletion budget bounds the changes on the two physical tile families.
The initial update is absent because there is no preceding Gram at level zero. -/
theorem truncateLevels_gramChange :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (side : ProductTileSide) {D K : ℕ}, scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ →
    let P := M.gramTileKernel side hL K F σ
    (∀ k < K, Summable (M.gramChangeCost side hL K P k)) ∧
    (∑ k ∈ range K, ∑' z, M.gramChangeCost side hL K P k z) ≤
      C * (M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension) := by
  obtain ⟨L₀,hL₀,h⟩ := M.conditionalGramChange (I := M.GramTileLabel)
    M.productTileDiameter_nonneg zero_lt_one
  refine ⟨L₀,hL₀,?_⟩
  intro L hL hl
  obtain ⟨C,hC,hbound⟩ := h hL hl
  refine ⟨C,hC,?_⟩
  intro side D K hD F hF hmax σ hσ P
  obtain ⟨B,_,ht⟩ := M.truncate_levels
  have hb := (ht side hL hD F hF hmax hσ).1
  have hr (k) (hk : k < K) := M.gramTileRank_sum side hL F σ k (hb (k+1) (by omega)).1
  refine hbound side K hσ _ _ (M.gramTileFamily side hL hD F hF hmax hσ)
    (fun k hk => (hr k hk).summable) ?_
  refine le_trans (le_of_eq (sum_congr rfl (fun k hk => (hr k (mem_range.mp hk)).tsum_eq))) ?_
  have hu := (hb (K+1) le_rfl).2.2
  rw [sum_range_succ'] at hu
  exact (le_add_of_nonneg_right (M.layerRankCost_nonneg _ _ _ _ _)).trans hu

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
open RowObservation

theorem RowObservation.gramLag_trace {R : Type*} (P : ℤ → ℕ → RowObservation R)
    {k h : ℕ} (hk : h ≤ k) {F : R × ℤ → ℂ} (hF : Summable (fun x => ‖F x‖^2))
    {t : ℕ} (ht : 0 < t) :
    HasSum (fun z : ℤ × (Fin (k+1) → R) => (t:ℝ) * (historyMass (P z.1) z.2 *
      (gramLag (P z.1) z.2 (columnData F (tileInterval t z.1)) h).trace.re))
      (∑' x, ‖F x‖^2) := by
  let f := fun z : ℤ × (Fin (k-h+1) → R) => (t:ℝ) *
    (conditionalGram (P z.1) z.2 (columnData F (tileInterval t z.1))).trace.re
  have hf : 0 ≤ f := fun z => mul_nonneg (Nat.cast_nonneg _)
    (conditionalGram_trace_nonneg _ _ (columnData_energy hF _))
  have hs : HasSum (fun z : ℤ × (Fin (k-h+1) → R) => historyMass (P z.1) z.2 * f z)
      (∑' x, ‖F x‖^2) := by
    convert (conditionalGramTrace P (k-h) hF ht).2 using 1
    funext z
    dsimp only [f,columnGramCost]
    rw [mul_left_comm (t:ℝ)]
  convert historyCost_prefix P (Nat.succ_pos _) (by omega : k-h+1 ≤ k+1) f hf hs using 1
  funext z
  dsimp only [f]
  rw [gramLag,ite_eq_left hk,mul_left_comm (t:ℝ)]

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Change from normalized coordinates back to function values. The child
isometry multiplies by the square root of the scale ratio on its image. -/
theorem childInclusion_physical (e : X ↪ Z) {L : ℝ} (hL : 0 < L)
    (hX : 0 < Fintype.card X) (hcard : (Fintype.card Z:ℝ) = L * Fintype.card X)
    (f : X → ℂ) (i : X) :
    Real.sqrt (Fintype.card Z) •
        (childInclusion e *ᵥ ((Real.sqrt (Fintype.card X))⁻¹ • f)) (e i) =
      Real.sqrt L • f i := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hX : (0:ℝ) < Fintype.card X)
  rw [childInclusion_apply,Pi.smul_apply,← mul_smul,hcard,Real.sqrt_mul hL.le,
    mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]

theorem childInclusion_adjoint_physical (e : X ↪ Z) {L : ℝ} (hL : 0 < L)
    (hX : 0 < Fintype.card X) (hcard : (Fintype.card Z:ℝ) = L * Fintype.card X)
    (f : Z → ℂ) (i : X) :
    Real.sqrt (Fintype.card X) •
        ((childInclusion e)ᴴ *ᵥ ((Real.sqrt (Fintype.card Z))⁻¹ • f)) i =
      (Real.sqrt L)⁻¹ • f (e i) := by
  have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hX : (0:ℝ) < Fintype.card X)
  rw [childInclusion_adjoint_apply,Pi.smul_apply,← mul_smul,hcard,Real.sqrt_mul hL.le,
    mul_inv,mul_left_comm,mul_inv_cancel₀ hs.ne',mul_one]

theorem childGramEmbed_grid {R : Type*} {L K k : ℕ} (hL : 2 ≤ L) (hk : k < K)
    (z : ℤ) (F : R × ℤ → ℂ) (r : R) :
    let J := tileInterval (scale L K k) (z / (scale L K k:ℤ))
    let U := tileInterval (scale L K (k+1)) (z / (scale L K (k+1):ℤ))
    let e := columnInclusion (productTileColumns_nested (Nat.le_succ k)
      (observationColumn_mem hL K z (k+1)) (observationColumn_mem hL K z k))
    childEmbed e (rowGram (columnData F U r)) =
      childMultiplier e L * rowGram (columnData F J r) * childMultiplier e L := by
  intro J U e
  have hcard : (J.card:ℝ) = L * U.card := by
    rw [show J.card = scale L K k from tileInterval_card _ _,
      show U.card = scale L K (k+1) from tileInterval_card _ _]
    exact_mod_cast scale_succ_mul (L := L) hk
  exact childGramEmbed_column _ (by positivity) hcard F r

namespace GradedModel
variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws] {I : Type*}

/-- Uniform in the lag, the integrated squared Hilbert–Schmidt norm
is bounded by the operator bound times the physical energy. -/
theorem gramGridSquare {A a : ℝ} (ha : 0 < a) :
    ∃ L₀ C : ℝ, 2 ≤ L₀ ∧ 0 < C ∧
    ∀ (side : ProductTileSide) {L K : ℕ} (hL : 2 ≤ L), L₀ ≤ L → ∀ {σ : ℝ},
    ∀ (U : ℕ → ℤ → I → Finset M.IncidenceRow) (F : ℕ → M.EntryKernel),
    M.GramGridFamily side L K A a σ U F → ∀ k, k ≤ K → ∀ h,
    let s := scale L K k
    let P := M.gridObservations side hL K k
    (∀ j (m : Fin (k+1) → M.IncidenceRow),
      ‖gramLag (P j) m (columnData (F k) (tileInterval s j)) h‖ ≤ C*σ^2) ∧
    Summable (gramLagSquare P k h (F k) s) ∧
      (∑' z, gramLagSquare P k h (F k) s z) ≤ C*σ^2 * ∑' x, ‖F k x‖^2 := by
  obtain ⟨L₀,C,hL₀,hC,hu⟩ := M.conditionalGramOp (I := I) (A := A) ha
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro side L K hL hl σ U F hF k hk h s P
  have hbound (j : ℤ) (m : Fin (k+1) → M.IncidenceRow) :
      ‖conditionalGram (P j) m (columnData (F k) (tileInterval s j))‖ ≤ C*σ^2 := by
    let z := j * (s:ℤ)
    have hpath := observationColumnPath hL hk z
    have hp : M.ObservationPartition side (observationColumn L K z k) s A a (U k j) := by
      rw [show observationColumn L K z k = z from observationColumn_left hL K k j]
      exact hF.partition k hk j
    exact hu side (observationColumn L K z) hpath.1 hl k hpath.2 (U k j) hp m (F k)
      (hF.energy k hk) (tileInterval s j) σ (hF.op k hk j)
  exact ⟨fun j m => gramLag_norm _ m (columnData_energy (hF.energy k hk) _) (hbound j) h,
    gramLag_square P k h (hF.energy k hk) (truncationScale_pos hL K k) hbound (by positivity)⟩

theorem truncateLevels_gramSquare :
    ∃ L₀ C : ℝ, 2 ≤ L₀ ∧ 0 < C ∧
    ∀ (side : ProductTileSide) {D L K : ℕ} (hL : 2 ≤ L), L₀ ≤ L → scale L K 0 ≤ D →
    ∀ (F : M.EntryKernel), M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ k, k ≤ K → ∀ h,
    let P := M.gridObservations side hL K k
    let f := gramLagSquare P k h (M.truncateLevels side hL K F σ (k+1)) (scale L K k)
    Summable f ∧ (∑' z, f z) ≤
      C*σ^2 * (M.matrixBallConstant M.productTileRadius*(D:ℝ)^M.homogeneousDimension) := by
  obtain ⟨L₀,C,hL₀,hC,hu⟩ := M.gramGridSquare (I := M.GramTileLabel)
    (A := M.productTileDiameter) zero_lt_one
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro side D L K hL hl hD F hF hmax σ hσ k hk h P f
  obtain ⟨_,hs,hb⟩ := hu side hL hl _ _ (M.gramTileFamily side hL hD F hF hmax hσ) k hk h
  have he := (M.truncateLevels_gramEnergy side hL hD F hF hmax hσ (k+1)
    (Nat.succ_le_succ hk)).2
  exact ⟨hs,hb.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

end GradedModel
end NilpotentActions
end
