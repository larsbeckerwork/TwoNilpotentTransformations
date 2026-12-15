module

public import Nilpotent.Arithmetic.Denominators
public import Nilpotent.Ergodic.Convergence

/-!
# Polynomial orbits
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace NilpotentActions

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def circleHaar : Measure UnitAddCircle := AddCircle.haarAddCircle

instance : IsProbabilityMeasure circleHaar := by unfold circleHaar; infer_instance

theorem circleHaar_eq_volume : circleHaar = volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))]
  simp [circleHaar]

def circleRotation (a : ℝ) : Equiv.Perm UnitAddCircle := Equiv.addRight (a : UnitAddCircle)

theorem circleRotation_preserves (a : ℝ) : Preserves circleHaar (circleRotation a) := by
  rw [circleHaar_eq_volume]
  exact ⟨measurePreserving_add_right volume (a : UnitAddCircle),measurePreserving_add_right volume (-(a : UnitAddCircle))⟩

theorem circleRotation_pow (a : ℝ) (n : ℕ) (x : UnitAddCircle) :
    (circleRotation a^n) x = x+((n : ℝ)*a : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (x+((n : ℝ)*a : ℝ))+(a : UnitAddCircle) = _
    rw [add_assoc,← AddCircle.coe_add,Nat.cast_succ,add_mul,one_mul]

def circleCharacter (x : UnitAddCircle) : ℂ := (AddCircle.toCircle x : ℂ)

theorem circleCharacter_coe (t : ℝ) : circleCharacter (t : UnitAddCircle) = phase t := by
  rw [circleCharacter,AddCircle.toCircle_apply_mk,Circle.coe_exp,phase]
  congr 1
  push_cast
  ring

theorem circleCharacter_add (x y : UnitAddCircle) : circleCharacter (x+y) = circleCharacter x*circleCharacter y := by
  simp [circleCharacter,AddCircle.toCircle_add]

theorem norm_circleCharacter (x : UnitAddCircle) : ‖circleCharacter x‖ = 1 := Circle.norm_coe _

theorem circleCharacter_neg (x : UnitAddCircle) : circleCharacter (-x) = conj (circleCharacter x) := by
  rw [circleCharacter,AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj _

theorem circleCharacter_eq_one_iff (x : UnitAddCircle) : circleCharacter x = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    apply Subtype.ext
    simpa [circleCharacter] using h
  · rintro rfl
    simp [circleCharacter]

theorem phase_eq_one_iff_integer (t : ℝ) : phase t = 1 ↔ ∃ z : ℤ, (z : ℝ) = t := by
  rw [← circleCharacter_coe,circleCharacter_eq_one_iff,AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

def circlePositiveTest (x : UnitAddCircle) : ℝ := Real.exp (circleCharacter x).re

theorem continuous_circlePositiveTest : Continuous circlePositiveTest :=
  Real.continuous_exp.comp (Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))

theorem circlePositiveTest_bounds (x : UnitAddCircle) :
    Real.exp (-1) ≤ circlePositiveTest x ∧ circlePositiveTest x ≤ Real.exp 1 := by
  have h := Complex.abs_re_le_norm (circleCharacter x)
  rw [norm_circleCharacter,abs_le] at h
  exact ⟨Real.exp_le_exp.mpr h.1,Real.exp_le_exp.mpr h.2⟩

end NilpotentActions
end

section
namespace NilpotentActions

def squareSkew {Ω : Type*} (T : Equiv.Perm Ω) : Equiv.Perm (Ω × ℤ) where
  toFun p := ((T^(2*p.2+1)) p.1,p.2+1)
  invFun p := ((T^(1-2*p.2)) p.1,p.2-1)
  left_inv := by
    rintro ⟨x,k⟩
    apply Prod.ext
    · change (T^(1-2*(k+1))) ((T^(2*k+1)) x) = x
      rw [← Equiv.Perm.mul_apply,← zpow_add,show 1-2*(k+1)+(2*k+1) = 0 by ring,zpow_zero]
      rfl
    · simp
  right_inv := by
    rintro ⟨x,k⟩
    apply Prod.ext
    · change (T^(2*(k-1)+1)) ((T^(1-2*k)) x) = x
      rw [← Equiv.Perm.mul_apply,← zpow_add,show 2*(k-1)+1+(1-2*k) = 0 by ring,zpow_zero]
      rfl
    · simp

theorem squareSkewPow {Ω : Type*} (T : Equiv.Perm Ω) (n : ℕ) (x : Ω) (k : ℤ) :
    (squareSkew T^n) (x,k) = ((T^((n : ℤ)^2+2*k*n)) x,k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    apply Prod.ext
    · change (T^(2*(k+n)+1)) ((T^((n : ℤ)^2+2*k*n)) x) = _
      rw [← Equiv.Perm.mul_apply,← zpow_add]
      congr 2
      push_cast
      ring
    · change k+(n : ℤ)+1 = k+((n+1 : ℕ) : ℤ)
      push_cast
      ring

theorem squareSkewPow_zero_level {Ω : Type*} (T : Equiv.Perm Ω) (n : ℕ) (x : Ω) :
    (squareSkew T^n) (x,0) = ((T^(n^2)) x,(n : ℤ)) := by
  simpa only [mul_zero,zero_mul,add_zero,zero_add,← Nat.cast_pow,zpow_natCast] using squareSkewPow T n x 0

example {Ω : Type*} (T : Equiv.Perm Ω) (x : Ω) : squareSkew T (x,-1) = (T⁻¹ x,0) := by
  change ((T^(-1 : ℤ)) x,(-1 : ℤ)+1) = _
  simp

end NilpotentActions
end

noncomputable section
open MeasureTheory
namespace NilpotentActions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Equiv.Perm Ω}

theorem measurable_squareSkew (hT : Preserves μ T) : Measurable (squareSkew T) := by
  apply measurable_from_prod_countable_left
  intro k
  have h : Preserves μ (T^(2*k+1 : ℤ)) := (preservingSubgroup μ).zpow_mem hT _
  change Measurable (fun x : Ω => ((T^(2*k+1 : ℤ)) x,k+1))
  exact h.1.measurable.prodMk measurable_const

theorem measurable_squareSkew_inv (hT : Preserves μ T) : Measurable (squareSkew T).symm := by
  apply measurable_from_prod_countable_left
  intro k
  have h : Preserves μ (T^(1-2*k : ℤ)) := (preservingSubgroup μ).zpow_mem hT _
  change Measurable (fun x : Ω => ((T^(1-2*k : ℤ)) x,k-1))
  exact h.1.measurable.prodMk measurable_const

def measurableSquareSkew (hT : Preserves μ T) : (Ω × ℤ) ≃ᵐ (Ω × ℤ) where
  toEquiv := squareSkew T
  measurable_toFun := measurable_squareSkew hT
  measurable_invFun := measurable_squareSkew_inv hT

theorem squareSkewPreserves [SFinite μ] (hT : Preserves μ T) :
    Preserves (μ.prod (Measure.count : Measure ℤ)) (squareSkew T) := by
  let ν := μ.prod (Measure.count : Measure ℤ)
  have hm := measurable_squareSkew hT
  have hForward : MeasurePreserving (squareSkew T) ν ν := by
    refine ⟨hm,?_⟩
    apply Measure.ext
    intro s hs
    have hLevel (k : ℤ) :
        μ ((fun x : Ω => (x,k)) ⁻¹' ((squareSkew T) ⁻¹' s)) = μ ((fun x : Ω => (x,k+1)) ⁻¹' s) := by
      have h := ((preservingSubgroup μ).zpow_mem hT (2*k+1) : Preserves μ (T^(2*k+1)))
      let embed (x : Ω) := (x,k+1)
      have he : Measurable embed := measurable_id.prodMk measurable_const
      exact h.1.measure_preimage (he hs).nullMeasurableSet
    rw [Measure.map_apply hm hs]
    unfold ν
    rw [Measure.prod_apply_symm (hm hs),Measure.prod_apply_symm hs,lintegral_count,lintegral_count]
    simp only [hLevel]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => μ ((fun x : Ω => (x,k)) ⁻¹' s))
  exact ⟨hForward,hForward.symm (measurableSquareSkew hT)⟩

end NilpotentActions
end

section
open MeasureTheory
namespace NilpotentActions

theorem noSkewInvariantProbability {Ω : Type*} [MeasurableSpace Ω] (T : Equiv.Perm Ω)
    (ν : Measure (Ω × ℤ)) [IsProbabilityMeasure ν] : ¬ MeasurePreserving (squareSkew T) ν ν := by
  intro h
  let level (k : ℤ) : Set (Ω × ℤ) := Prod.snd ⁻¹' {k}
  have hm (k : ℤ) : MeasurableSet (level k) := measurable_snd (measurableSet_singleton k)
  have hnext (k : ℤ) : ν (level (k+1)) = ν (level k) := by
    have hpre : (squareSkew T) ⁻¹' level (k+1) = level k := by
      ext p
      change p.2+1 = k+1 ↔ p.2 = k
      simp
    have he := h.measure_preimage (hm (k+1)).nullMeasurableSet
    rw [hpre] at he
    exact he.symm
  have hconst (k : ℤ) : ν (level k) = ν (level 0) := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k hk => exact (hnext k).trans hk
    | pred k hk =>
      have he := (hnext (-(k : ℤ)-1)).symm
      rw [sub_add_cancel] at he
      exact he.trans hk
  have hdisj : Pairwise fun i j : ℤ => Disjoint (level i) (level j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (hi.symm.trans hj)
  have hcover : (⋃ k : ℤ, level k) = Set.univ := by
    ext p
    simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
    exact ⟨p.2,rfl⟩
  have he := measure_iUnion hdisj hm (μ := ν)
  rw [hcover,measure_univ] at he
  simp_rw [hconst] at he
  by_cases hz : ν (level 0) = 0
  · simp [hz] at he
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hz] at he
    exact ENNReal.one_ne_top he

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

def chirpFrequency (α : ℝ) (i j : ℕ) : ℝ := 2*α*((i : ℝ)-(j : ℝ))

theorem chirpFrequency_phase_ne_one {α : ℝ} (hα : Irrational α) {i j : ℕ} (hij : i ≠ j) :
    phase (chirpFrequency α i j) ≠ 1 := by
  intro h
  obtain ⟨z,hz⟩ := (phase_eq_one_iff_integer _).mp h
  have hijℝ : (i : ℝ) ≠ j := by exact_mod_cast hij
  have hne : 2*((i : ℝ)-(j : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hijℝ)
  apply hα
  refine ⟨(z : ℚ)/(2*((i : ℚ)-(j : ℚ))),?_⟩
  push_cast
  apply (div_eq_iff hne).mpr
  rw [hz,chirpFrequency]
  ring

def chirpGapSet (α : ℝ) (H : ℕ) : Finset ℝ := by
  classical
  exact insert 1 (((univ : Finset (Fin H × Fin H)).filter fun p => p.1 ≠ p.2).image
    fun p => ‖1-phase (chirpFrequency α p.1 p.2)‖)

def chirpGap (α : ℝ) (H : ℕ) : ℝ := (chirpGapSet α H).min' ⟨1,by
  classical
  simp [chirpGapSet]⟩

theorem chirpGap_pos {α : ℝ} (hα : Irrational α) (H : ℕ) : 0 < chirpGap α H := by
  classical
  have hm : chirpGap α H ∈ chirpGapSet α H := min'_mem _ _
  simp only [chirpGapSet,mem_insert,mem_image,mem_filter,mem_univ,true_and] at hm
  rcases hm with h | ⟨p,hp,he⟩
  · rw [h]; norm_num
  · rw [← he]
    have hne : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h => hp (Fin.ext h)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (chirpFrequency_phase_ne_one hα hne).symm)

theorem chirpGap_le (α : ℝ) {H i j : ℕ} (hi : i < H) (hj : j < H) (hij : i ≠ j) :
    chirpGap α H ≤ ‖1-phase (chirpFrequency α i j)‖ := by
  classical
  apply min'_le
  unfold chirpGapSet
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(⟨i,hi⟩,⟨j,hj⟩),by simp [hij],rfl⟩

theorem chirpGeometricBound {α : ℝ} (hα : Irrational α) {H i j N : ℕ}
    (hi : i < H) (hj : j < H) (hij : i ≠ j) :
    ‖∑ n ∈ range N, phase (chirpFrequency α i j*(n : ℝ))‖/(N : ℝ) ≤ 2/((N : ℝ)*chirpGap α H) := by
  simp_rw [mul_comm (chirpFrequency α i j) _,phase_nat_mul]
  have hgap := chirpGap_pos hα H
  have hgeom := norm_geom_mul_gap_le _ (norm_phase (chirpFrequency α i j)) N
  have hnorm : ‖∑ n ∈ range N, phase (chirpFrequency α i j)^n‖*chirpGap α H ≤ 2 :=
    (mul_le_mul_of_nonneg_left (chirpGap_le α hi hj hij) (norm_nonneg _)).trans hgeom
  rw [mul_comm (N : ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hgap).mpr hnorm) (Nat.cast_nonneg _)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Function
open scoped InnerProductSpace ComplexConjugate
namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def chirpVector (α : ℝ) (W : E →ₗᵢ[ℂ] E) (h : E) (n : ℕ) : E :=
  phase (-α*(n : ℝ)^2) • W^[n] h

theorem norm_iterate_linearIsometry (W : E →ₗᵢ[ℂ] E) (h : E) (n : ℕ) :
    ‖W^[n] h‖ = ‖h‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',W.norm_map,ih]

theorem inner_iterate_linearIsometry (W : E →ₗᵢ[ℂ] E) (x y : E) (n : ℕ) :
    ⟪W^[n] x,W^[n] y⟫_ℂ = ⟪x,y⟫_ℂ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',W.inner_map_map,ih]

theorem chirpVector_norm (α : ℝ) (W : E →ₗᵢ[ℂ] E) (h : E) (n : ℕ) :
    ‖chirpVector α W h n‖ = ‖h‖ := by
  rw [chirpVector,norm_smul,norm_phase,one_mul,norm_iterate_linearIsometry]

theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  rw [← circleCharacter_coe,← circleCharacter_coe,AddCircle.coe_neg,circleCharacter_neg]

theorem chirpInner (α : ℝ) (W : E →ₗᵢ[ℂ] E) (h : E) (n i j : ℕ) :
    ⟪chirpVector α W h (n+i),chirpVector α W h (n+j)⟫_ℂ =
      (phase (α*((i : ℝ)^2-(j : ℝ)^2))*⟪W^[i] h,W^[j] h⟫_ℂ) *
        phase (chirpFrequency α i j*(n : ℝ)) := by
  simp only [chirpVector,inner_smul_left,inner_smul_right,phase_conj,iterate_add_apply,
    inner_iterate_linearIsometry]
  rw [← mul_assoc,← phase_add]
  push_cast
  rw [show -α*((n : ℝ)+(j : ℝ))^2+ -(-α*((n : ℝ)+(i : ℝ))^2) =
      α*((i : ℝ)^2-(j : ℝ)^2)+chirpFrequency α i j*(n : ℝ) by unfold chirpFrequency; ring,
    phase_add]
  ring

theorem chirpCorrelation {α : ℝ} (hα : Irrational α) (W : E →ₗᵢ[ℂ] E)
    {h : E} {K : ℝ} (hh : ‖h‖ ≤ K) {H N i j : ℕ}
    (hi : i < H) (hj : j < H) (hij : i ≠ j) :
    ‖∑ n ∈ range N, ⟪chirpVector α W h (n+i),chirpVector α W h (n+j)⟫_ℂ‖/(N : ℝ) ≤
      2*K^2/((N : ℝ)*chirpGap α H) := by
  simp_rw [chirpInner]
  rw [← mul_sum,norm_mul,norm_mul,norm_phase,one_mul,mul_div_assoc]
  have hk : 0 ≤ K := (norm_nonneg h).trans hh
  have hinner : ‖⟪W^[i] h,W^[j] h⟫_ℂ‖ ≤ K^2 := by
    apply (norm_inner_le_norm _ _).trans
    rw [norm_iterate_linearIsometry,norm_iterate_linearIsometry,pow_two]
    exact mul_le_mul hh hh (norm_nonneg h) hk
  calc
    _ ≤ K^2*(‖∑ n ∈ range N, phase (chirpFrequency α i j*(n : ℝ))‖/(N : ℝ)) :=
      mul_le_mul_of_nonneg_right hinner (by positivity)
    _ ≤ K^2*(2/((N : ℝ)*chirpGap α H)) :=
      mul_le_mul_of_nonneg_left (chirpGeometricBound hα hi hj hij) (sq_nonneg K)
    _ = _ := by ring

theorem chirpCorrelation_diagonal (α : ℝ) (W : E →ₗᵢ[ℂ] E) (h : E) (n i : ℕ) :
    ⟪chirpVector α W h (n+i),chirpVector α W h (n+i)⟫_ℂ = (‖h‖ : ℂ)^2 := by
  rw [inner_self_eq_norm_sq_to_K,chirpVector_norm]
  rfl

def measurePreservingPullback {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {W : Y → Y}
    (hW : MeasurePreserving W ν ν) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ W hW

theorem measurePreservingPullback_iterate {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {W : Y → Y}
    (hW : MeasurePreserving W ν ν) (h : Lp ℂ 2 ν) (n : ℕ) :
    ((measurePreservingPullback hW)^[n] h : Y → ℂ) =ᵐ[ν] fun y => h (W^[n] y) := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    have hfirst := Lp.coeFn_compMeasurePreserving ((measurePreservingPullback hW)^[n] h) hW
    have hnext := hW.quasiMeasurePreserving.ae_eq_comp ih
    refine hfirst.trans (hnext.trans ?_)
    exact Filter.Eventually.of_forall fun y => congrArg (h : Y → ℂ) (iterate_succ_apply W n y).symm

end NilpotentActions
end

noncomputable section
open Finset
open scoped InnerProductSpace
namespace NilpotentActions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_sum_range_le (f : ℕ → E) (K : ℝ) (hf : ∀ n, ‖f n‖ ≤ K) (N : ℕ) :
    ‖∑ n ∈ range N, f n‖ ≤ (N : ℝ)*K := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range N) (g := fun _ => K) (fun n _ => hf n)

private theorem norm_shift_difference (f : ℕ → E) (K : ℝ) (hf : ∀ n, ‖f n‖ ≤ K) (N i : ℕ) :
    ‖(∑ n ∈ range N, f n)-(∑ n ∈ range N, f (n+i))‖ ≤ 2*(i : ℝ)*K := by
  have hsplit₁ := sum_range_add f N i
  have hsplit₂ := sum_range_add f i N
  rw [Nat.add_comm i N] at hsplit₂
  have he : (∑ n ∈ range N, f n)-(∑ n ∈ range N, f (n+i)) =
      (∑ n ∈ range i, f n)-(∑ n ∈ range i, f (n+N)) := by
    rw [hsplit₁] at hsplit₂
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm N,add_comm i] using hsplit₂
  rw [he]
  calc
    _ ≤ ‖∑ n ∈ range i, f n‖+‖∑ n ∈ range i, f (n+N)‖ := norm_sub_le _ _
    _ ≤ (i : ℝ)*K+(i : ℝ)*K :=
      add_le_add (norm_sum_range_le f K hf i) (norm_sum_range_le _ K (fun n => hf (n+N)) i)
    _ = _ := by ring

private theorem norm_sum_sq_le (f : ℕ → E) (N : ℕ) :
    ‖∑ n ∈ range N, f n‖^2 ≤ (N : ℝ)*∑ n ∈ range N, ‖f n‖^2 := by
  calc
    _ ≤ (∑ n ∈ range N, ‖f n‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by simpa using (sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun n => ‖f n‖))

private theorem chirpBlock_sq_le {α : ℝ} (hα : Irrational α) (W : E →ₗᵢ[ℂ] E)
    {h : E} {K : ℝ} (hh : ‖h‖ ≤ K) {N H : ℕ} (hN : 0 < N) :
    (∑ n ∈ range N, ‖∑ i ∈ range H, chirpVector α W h (n+i)‖^2) ≤
      (N : ℝ)*(H : ℝ)*K^2+(H : ℝ)^2*(2*K^2/chirpGap α H) := by
  let v := chirpVector α W h
  let C (i j : ℕ) := ∑ n ∈ range N, ⟪v (n+i),v (n+j)⟫_ℂ
  have hIdentity : (∑ n ∈ range N, ‖∑ i ∈ range H, v (n+i)‖^2) =
      ∑ i ∈ range H, ∑ j ∈ range H, (C i j).re := by
    have he (n : ℕ) : ‖∑ i ∈ range H, v (n+i)‖^2 =
        (⟪∑ i ∈ range H, v (n+i),∑ i ∈ range H, v (n+i)⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    simp_rw [he,sum_inner,inner_sum,Complex.re_sum]
    unfold C
    simp_rw [Complex.re_sum]
    calc
      (∑ n ∈ range N, ∑ i ∈ range H, ∑ j ∈ range H, (⟪v (n+i),v (n+j)⟫_ℂ).re) =
          ∑ i ∈ range H, ∑ n ∈ range N, ∑ j ∈ range H, (⟪v (n+i),v (n+j)⟫_ℂ).re := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  have hK : 0 ≤ K := (norm_nonneg _).trans hh
  have hG := chirpGap_pos hα H
  have b (i j : ℕ) (hi : i ∈ range H) (hj : j ∈ range H) :
      (C i j).re ≤ (if i = j then (N : ℝ)*K^2 else 0) + 2*K^2/chirpGap α H := by
    by_cases he : i = j
    · subst j
      simp only [C,v,chirpCorrelation_diagonal,sum_const,card_range,nsmul_eq_mul,
        Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
        ← Complex.ofReal_pow,Complex.ofReal_re,ite_true]
      have hsq := pow_le_pow_left₀ (norm_nonneg h) hh 2
      have hadd : 0 ≤ 2*K^2/chirpGap α H := by positivity
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) N)) hadd
    · simp only [he,ite_false,zero_add]
      apply (Complex.re_le_norm _).trans
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have he' := (div_le_iff₀ hNr).mp (chirpCorrelation hα W hh (mem_range.mp hi) (mem_range.mp hj) he)
      unfold C v
      calc
        _ ≤ _ := he'
        _ = 2*K^2/chirpGap α H := by field_simp
  change (∑ n ∈ range N, ‖∑ i ∈ range H, v (n+i)‖^2) ≤ _
  rw [hIdentity]
  calc
    _ ≤ ∑ i ∈ range H, ∑ j ∈ range H, ((if i = j then (N : ℝ)*K^2 else 0)+2*K^2/chirpGap α H) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => b i j hi hj
    _ = _ := by
      simp_rw [sum_add_distrib,Finset.sum_ite_eq]
      rw [← sum_add_distrib]
      simp only [sum_add_distrib,sum_ite_mem,filter_mem_eq_inter,inter_self,sum_const,card_range,nsmul_eq_mul]
      simp [pow_two]
      try ring

theorem chirpNormBound {α : ℝ} (hα : Irrational α) (W : E →ₗᵢ[ℂ] E)
    {h : E} {K : ℝ} (hh : ‖h‖ ≤ K) {N H : ℕ} (hN : 0 < N) (hH : 0 < H) :
    ‖((N : ℝ)⁻¹) • ∑ n ∈ range N, chirpVector α W h n‖ ≤
      2*(H : ℝ)*K/(N : ℝ) + K*Real.sqrt (1/(H : ℝ)+2/((N : ℝ)*chirpGap α H)) := by
  let v := chirpVector α W h
  let S := ∑ n ∈ range N, v n
  let B := ∑ n ∈ range N, ∑ i ∈ range H, v (n+i)
  let R := ∑ i ∈ range H, (S-∑ n ∈ range N, v (n+i))
  have hv (n : ℕ) : ‖v n‖ ≤ K := (chirpVector_norm α W h n).le.trans hh
  have hK : 0 ≤ K := (norm_nonneg _).trans hh
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hG := chirpGap_pos hα H
  have hR : S-(H : ℝ)⁻¹ • B = (H : ℝ)⁻¹ • R := by
    unfold R B
    rw [sum_sub_distrib,sum_const,card_range,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ hHr.ne',one_smul,sum_comm]
  have hRBound : ‖S-(H : ℝ)⁻¹ • B‖ ≤ 2*(H : ℝ)*K := by
    rw [hR,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hHr.le)]
    have hsum : ‖R‖ ≤ (H : ℝ)*(2*(H : ℝ)*K) := by
      unfold R
      apply (norm_sum_le _ _).trans
      have ht := sum_le_sum (s := range H) (g := fun _ => 2*(H : ℝ)*K) fun i hi =>
        (norm_shift_difference v K hv N i).trans
          (by gcongr; exact_mod_cast (mem_range.mp hi).le)
      simpa using ht
    calc
      _ ≤ (H : ℝ)⁻¹*((H : ℝ)*(2*(H : ℝ)*K)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hHr.ne',one_mul]
  let Q := 1/(H : ℝ)+2/((N : ℝ)*chirpGap α H)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hB : ‖((N : ℝ)⁻¹) • (H : ℝ)⁻¹ • B‖ ≤ K*Real.sqrt Q := by
    have hsq := (norm_sum_sq_le (fun n => ∑ i ∈ range H, v (n+i)) N).trans
      (mul_le_mul_of_nonneg_left (chirpBlock_sq_le hα W hh (H := H) hN) hNr.le)
    change ‖B‖^2 ≤ _ at hsq
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_smul,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hNr.le),Real.norm_of_nonneg (inv_nonneg.mpr hHr.le)]
    simp only [mul_pow,Real.sq_sqrt hQ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
    dsimp [Q]
    field_simp
    <;> ring
  change ‖(N : ℝ)⁻¹ • S‖ ≤ _
  rw [show S = (S-(H : ℝ)⁻¹ • B)+(H : ℝ)⁻¹ • B by abel,smul_add]
  exact (norm_add_le _ _).trans (add_le_add
    (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hNr.le),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hRBound (inv_nonneg.mpr hNr.le))
    hB)

end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace NilpotentActions

theorem uniformChirp {α : ℝ} (hα : Irrational α) {K ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ {E : Type*} [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] (W : E →ₗᵢ[ℂ] E) (h : E), ‖h‖ ≤ K →
      ‖((N : ℝ)⁻¹) • ∑ n ∈ range N, chirpVector α W h n‖ < ε := by
  have hOne : Tendsto (fun H : ℕ => 1/(H : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hSmall : Tendsto (fun H : ℕ => K*Real.sqrt (1/(H : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x := K)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp hOne)
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((hSmall.eventually_lt_const hε).and
    (eventually_ge_atTop (1 : ℕ)))
  obtain ⟨hHsmall,hHpos⟩ := hH H le_rfl
  have hTerm : Tendsto (fun N : ℕ => 2/((N : ℝ)*chirpGap α H)) atTop (𝓝 0) := by
    simpa only [mul_comm (_ : ℝ) (chirpGap α H),div_mul_eq_div_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (2/chirpGap α H : ℝ))
  have hSqrt : Tendsto (fun N : ℕ => Real.sqrt (1/(H : ℝ)+2/((N : ℝ)*chirpGap α H))) atTop
      (𝓝 (Real.sqrt (1/(H : ℝ)))) := by
    have hArg := (tendsto_const_nhds (x := 1/(H : ℝ))).add hTerm
    rw [add_zero] at hArg
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hArg
  have hFinal : Tendsto (fun N : ℕ => 2*(H : ℝ)*K/(N : ℝ) +
      K*Real.sqrt (1/(H : ℝ)+2/((N : ℝ)*chirpGap α H))) atTop
      (𝓝 (K*Real.sqrt (1/(H : ℝ)))) := by
    simpa only [zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (2*(H : ℝ)*K)).add
        ((tendsto_const_nhds (x := K)).mul hSqrt)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((hFinal.eventually_lt_const hHsmall).and
    (eventually_ge_atTop (1 : ℕ)))
  refine ⟨N₀,(hN₀ N₀ le_rfl).2,?_⟩
  intro N hN E _ _ W h hh
  obtain ⟨hsmall,hNpos⟩ := hN₀ N hN
  exact (chirpNormBound hα W hh hNpos hHpos).trans_lt hsmall

theorem uniformChirp_pullback {α : ℝ} (hα : Irrational α) {K ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
      {W : Y → Y} (hW : MeasurePreserving W ν ν) (h : Lp ℂ 2 ν), ‖h‖ ≤ K →
      ‖((N : ℝ)⁻¹) • ∑ n ∈ range N, chirpVector α (measurePreservingPullback hW) h n‖ < ε := by
  obtain ⟨N₀,hpos,hN₀⟩ := uniformChirp hα (K := K) hε
  exact ⟨N₀,hpos,fun N hN _ _ _ _ hW h hh => hN₀ N hN (measurePreservingPullback hW) h hh⟩

end NilpotentActions
end

noncomputable section
open Finset
open scoped ComplexConjugate
namespace NilpotentActions

def orbitCosine (α : ℝ) (x : UnitAddCircle) (n : ℕ) : ℝ :=
  Real.log (circlePositiveTest ((circleRotation α^(n^2)) x))

theorem orbitCosine_eq (α : ℝ) (x : UnitAddCircle) (n : ℕ) :
    orbitCosine α x n = (circleCharacter x*phase (α*(n : ℝ)^2)).re := by
  rw [orbitCosine,circlePositiveTest,Real.log_exp,circleRotation_pow,circleCharacter_add,circleCharacter_coe]
  push_cast
  rw [mul_comm ((n : ℝ)^2) α]

private theorem cast_realPart (z : ℂ) : ((z.re : ℝ) : ℂ) = (z+conj z)/2 := by
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im] <;> ring

private theorem weightedCosine_summand (α : ℝ) (x : UnitAddCircle) (n : ℕ) :
    phase (-α*(n : ℝ)^2)*(orbitCosine α x n : ℂ) =
      circleCharacter x/2+(conj (circleCharacter x)/2)*phase (-(2*α)*(n : ℝ)^2) := by
  rw [orbitCosine_eq,cast_realPart,map_mul,phase_conj]
  let t : ℝ := α*(n : ℝ)^2
  have ht : -α*(n : ℝ)^2 = -t := by unfold t; ring
  have ht' : -(2*α)*(n : ℝ)^2 = -t + -t := by unfold t; ring
  rw [ht,ht',phase_add]
  have hc : phase (-t)*phase t = 1 := by rw [← phase_add,neg_add_cancel]; simp [phase]
  change phase (-t)*((circleCharacter x*phase t+conj (circleCharacter x)*phase (-t))/2) = _
  calc
    _ = circleCharacter x*(phase (-t)*phase t)/2+
        (conj (circleCharacter x)/2)*(phase (-t)*phase (-t)) := by ring
    _ = _ := by rw [hc,mul_one]

theorem weightedCosine (α : ℝ) (x : UnitAddCircle) {N : ℕ} (hN : 0 < N) :
    (N : ℂ)⁻¹ * (∑ n ∈ range N, phase (-α*(n : ℝ)^2)*(orbitCosine α x n : ℂ)) =
      circleCharacter x/2+(conj (circleCharacter x)/2)*
        ((N : ℂ)⁻¹*∑ n ∈ range N, phase (-(2*α)*(n : ℝ)^2)) := by
  simp_rw [weightedCosine_summand]
  rw [sum_add_distrib,← mul_sum,mul_add,sum_const,card_range,nsmul_eq_mul]
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  <;> ring

theorem weightedCosine_lower {α : ℝ} (hα : Irrational α) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ x : UnitAddCircle,
      1/4 ≤ ‖(N : ℂ)⁻¹ * (∑ n ∈ range N, phase (-α*(n : ℝ)^2)*(orbitCosine α x n : ℂ))‖ := by
  have h₂ : Irrational (2*α) := by
    exact (irrational_natCast_mul_iff (n := 2)).mpr ⟨by decide,hα⟩
  obtain ⟨N₀,h₀,hN₀⟩ := uniformChirp h₂ (K := 1) (ε := 1/2) (by norm_num)
  refine ⟨N₀,h₀,?_⟩
  intro N hN x
  have hscalar := hN₀ N hN (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) (1 : ℂ) (by simp)
  have hs : ‖(N : ℂ)⁻¹*∑ n ∈ range N, phase (-(2*α)*(n : ℝ)^2)‖ < 1/2 := by
    simpa [chirpVector,LinearIsometry.id,Algebra.smul_def] using hscalar
  rw [weightedCosine α x (h₀.trans_le hN)]
  have hx : ‖circleCharacter x/2‖ = 1/2 := by rw [norm_div,norm_circleCharacter]; norm_num
  have hx' : ‖conj (circleCharacter x)/2‖ = 1/2 := by
    rw [norm_div,Complex.norm_conj,norm_circleCharacter]; norm_num
  have hd := norm_sub_norm_le (circleCharacter x/2)
    (-(conj (circleCharacter x)/2*((N : ℂ)⁻¹*∑ n ∈ range N, phase (-(2*α)*(n : ℝ)^2))))
  rw [hx,norm_neg,norm_mul,hx',sub_neg_eq_add] at hd
  linarith

end NilpotentActions
end

noncomputable section
namespace NilpotentActions

def liftLogNorm (z : ℂ) : ℝ := Real.log ‖z‖

theorem measurable_liftLogNorm : Measurable liftLogNorm :=
  Real.measurable_log.comp continuous_norm.measurable

theorem liftLogClip_eq {a b : ℂ} (x : UnitAddCircle) (h : a*b = (circlePositiveTest x : ℂ)) :
    liftLogNorm a+liftLogNorm b = (circleCharacter x).re := by
  have hx : 0 < circlePositiveTest x := Real.exp_pos _
  have hab : ‖a‖*‖b‖ = circlePositiveTest x := by
    rw [← norm_mul,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have ha : ‖a‖ ≠ 0 := fun hz => hx.ne' (by simpa [hz] using hab.symm)
  have hb : ‖b‖ ≠ 0 := fun hz => hx.ne' (by simpa [hz] using hab.symm)
  rw [liftLogNorm,liftLogNorm,← Real.log_mul ha hb,hab,circlePositiveTest,Real.log_exp]

def liftClip (K s : ℝ) : ℝ := max (-K) (min K s)

theorem lipschitz_liftClip (K : ℝ) : LipschitzWith 1 (liftClip K) :=
  (LipschitzWith.id.const_min K).const_max (-K)

theorem liftClip_mem_Icc {K : ℝ} (hK : 0 ≤ K) (s : ℝ) :
    liftClip K s ∈ Set.Icc (-K) K :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem liftClip_eq_self {K s : ℝ} (hs : |s| ≤ K) : liftClip K s = s := by
  rw [abs_le] at hs
  exact (congrArg (max (-K)) (min_eq_right hs.2)).trans (max_eq_right hs.1)

theorem liftClip_neg {K : ℝ} (hK : 0 ≤ K) (s : ℝ) : liftClip K (-s) = -liftClip K s := by
  unfold liftClip
  by_cases h₁ : s ≤ -K
  · rw [min_eq_left (by linarith : K ≤ -s),max_eq_right (by linarith : -K ≤ K),
      min_eq_right (by linarith : s ≤ K),max_eq_left h₁,neg_neg]
  · by_cases h₂ : s ≤ K
    · rw [min_eq_right (by linarith : -s ≤ K),max_eq_right (by linarith : -K ≤ -s),
        min_eq_right h₂,max_eq_right (by linarith : -K ≤ s)]
    · rw [min_eq_right (by linarith : -s ≤ K),max_eq_left (by linarith : -s ≤ -K),
        min_eq_left (by linarith : K ≤ s),max_eq_right (by linarith : -K ≤ K)]

theorem liftLogClip {K : ℝ} (hK : 0 ≤ K) (s t : ℝ) :
    |liftClip K s + liftClip K t| ≤ |s+t| := by
  have h := (lipschitz_liftClip K).dist_le_mul s (-t)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,liftClip_neg hK,sub_neg_eq_add] using h

end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory
open scoped ENNReal Topology
namespace NilpotentActions

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

def liftTail (f : Y → ℝ) (K : ℝ) : Set Y := {y | K < |f y|}

theorem measurableSet_liftTail {f : Y → ℝ} (hf : Measurable f) (K : ℝ) :
    MeasurableSet (liftTail f K) := measurableSet_lt measurable_const hf.abs

theorem liftClipError {A B : Y → ℝ} (hA : Measurable A) (hB : Measurable B)
    {U V : Y → Y} (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V ν ν)
    {E : Set Y} {K : ℝ} (hK : 0 ≤ K)
    (hAB : ∀ᵐ y ∂ν.restrict E, |A (U y)+B (V y)| ≤ 1) :
    eLpNorm (fun y => (A (U y)+B (V y))-(liftClip K (A (U y))+liftClip K (B (V y))))
      2 (ν.restrict E) ≤ 2*(ν (liftTail A K)+ν (liftTail B K))^(1/2 : ℝ) := by
  let S := U ⁻¹' liftTail A K ∪ V ⁻¹' liftTail B K
  let c (y : Y) := A (U y)+B (V y)
  let d (y : Y) := liftClip K (A (U y))+liftClip K (B (V y))
  have hS : MeasurableSet S :=
    (hU.measurable (measurableSet_liftTail hA K)).union (hV.measurable (measurableSet_liftTail hB K))
  have hd : Measurable d :=
    ((lipschitz_liftClip K).continuous.measurable.comp (hA.comp hU.measurable)).add
      ((lipschitz_liftClip K).continuous.measurable.comp (hB.comp hV.measurable))
  have hc : Measurable c := (hA.comp hU.measurable).add (hB.comp hV.measurable)
  have hpt : ∀ᵐ y ∂ν.restrict E, ‖c y-d y‖ ≤ ‖S.indicator (fun _ => (2 : ℝ)) y‖ := by
    filter_upwards [hAB] with y hy
    by_cases hmem : y ∈ S
    · rw [Set.indicator_of_mem hmem,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      have hle := (liftLogClip hK (A (U y)) (B (V y))).trans hy
      exact (abs_sub _ _).trans (by linarith)
    · rw [Set.indicator_of_notMem hmem,norm_zero]
      have ha : |A (U y)| ≤ K := le_of_not_gt fun hv => hmem (Or.inl hv)
      have hb : |B (V y)| ≤ K := le_of_not_gt fun hv => hmem (Or.inr hv)
      simp [c,d,liftClip_eq_self ha,liftClip_eq_self hb]
  have hmeasure : (ν.restrict E) S ≤ ν (liftTail A K)+ν (liftTail B K) := by
    apply (Measure.restrict_le_self (s := E) (μ := ν) S).trans
    have hsub := measure_union_le (μ := ν) (U ⁻¹' liftTail A K) (V ⁻¹' liftTail B K)
    rwa [hU.measure_preimage (measurableSet_liftTail hA K).nullMeasurableSet,
      hV.measure_preimage (measurableSet_liftTail hB K).nullMeasurableSet] at hsub
  change eLpNorm (fun y => c y-d y) 2 (ν.restrict E) ≤ _
  refine (eLpNorm_mono_ae (hc.sub hd).aestronglyMeasurable hpt).trans ?_
  rw [eLpNorm_indicator_const hS.nullMeasurableSet (by norm_num) (by simp)]
  have hnorm : ‖(2 : ℝ)‖ₑ = 2 := by
    rw [enorm_eq_nnnorm]
    norm_num
  rw [hnorm]
  norm_num only [ENNReal.toReal_ofNat]
  gcongr

theorem liftTail_tendsto_zero [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Measurable f) :
    Tendsto (fun K : ℕ => ν (liftTail f K)) atTop (𝓝 0) := by
  have hAnti : Antitone (fun K : ℕ => liftTail f K) := by
    intro j k hjk y hmem
    change (j : ℝ) < |f y|
    exact (Nat.cast_le.mpr hjk).trans_lt (show (k : ℝ) < |f y| from hmem)
  have hInter : (⋂ K : ℕ, liftTail f K) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨K,hK⟩ := exists_nat_gt |f y|
    exact hK.not_gt (Set.mem_iInter.mp hy K)
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun K : ℕ => (measurableSet_liftTail hf K).nullMeasurableSet) hAnti
    ⟨0,(measure_lt_top ν _).ne⟩
  rwa [hInter,measure_empty] at ht

def weightedRangeMean (w : ℕ → ℂ) (N : ℕ) (f : ℕ → Y → ℂ) : Y → ℂ :=
  ((N : ℝ)⁻¹) • ∑ n ∈ range N, w n • f n

theorem eLpNorm_weightedRangeMean_le (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    {N : ℕ} (hN : 0 < N) (f : ℕ → Y → ℂ) (C : ℝ≥0∞)
    (hC : ∀ n < N, eLpNorm (f n) 2 ν ≤ C) :
    eLpNorm (weightedRangeMean w N f) 2 ν ≤ C := by
  unfold weightedRangeMean
  rw [eLpNorm_const_smul]
  have hs : eLpNorm (∑ n ∈ range N, w n • f n) 2 ν ≤ (N : ℝ≥0∞)*C := by
    apply (eLpNorm_sum_le (p := 2) (by norm_num)).trans
    have ht := sum_le_sum (s := range N) (f := fun n => eLpNorm (w n • f n) 2 ν)
      (g := fun _ => C) fun n hn => by
      rw [eLpNorm_const_smul]
      have he : ‖w n‖ₑ = 1 := by
        rw [← ofReal_norm,hw]
        exact ENNReal.ofReal_one
      rw [he,one_mul]
      exact hC n (mem_range.mp hn)
    simpa using ht
  have hNe : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hNf : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  calc
    _ ≤ ‖(N : ℝ)⁻¹‖ₑ*((N : ℝ≥0∞)*C) := by gcongr
    _ = C := by
      rw [← ofReal_norm,norm_inv,Real.norm_natCast,ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN)]
      rw [ENNReal.ofReal_natCast,← mul_assoc,ENNReal.inv_mul_cancel hNe hNf,one_mul]

theorem liftClipError_weighted {A B : Y → ℝ} (hA : Measurable A) (hB : Measurable B)
    {U V : ℕ → Y → Y} (hU : ∀ n, MeasurePreserving (U n) ν ν)
    (hV : ∀ n, MeasurePreserving (V n) ν ν) {E : Set Y} {K : ℝ} (hK : 0 ≤ K)
    {N : ℕ} (hN : 0 < N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = 1)
    (hAB : ∀ n < N, ∀ᵐ y ∂ν.restrict E, |A (U n y)+B (V n y)| ≤ 1) :
    eLpNorm (weightedRangeMean w N fun n y => (((A (U n y)+B (V n y))-
      (liftClip K (A (U n y))+liftClip K (B (V n y)))) : ℝ)) 2 (ν.restrict E) ≤
      2*(ν (liftTail A K)+ν (liftTail B K))^(1/2 : ℝ) := by
  let r (n : ℕ) (y : Y) : ℝ := (A (U n y)+B (V n y))-
    (liftClip K (A (U n y))+liftClip K (B (V n y)))
  have hm (n : ℕ) : Measurable (r n) := by
    have h₁ := hA.comp (hU n).measurable
    have h₂ := hB.comp (hV n).measurable
    have hclip := (lipschitz_liftClip K).continuous.measurable
    exact (h₁.add h₂).sub ((hclip.comp h₁).add (hclip.comp h₂))
  change eLpNorm (weightedRangeMean w N fun n y => (r n y : ℂ)) 2 (ν.restrict E) ≤ _
  apply eLpNorm_weightedRangeMean_le w hw hN
  intro n hn
  have hnorm : eLpNorm (fun y => (r n y : ℂ)) 2 (ν.restrict E) = eLpNorm (r n) 2 (ν.restrict E) :=
    eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.measurable.comp (hm n)).aestronglyMeasurable
      (hm n).aestronglyMeasurable (Filter.Eventually.of_forall fun y => Complex.norm_real _)
  rw [hnorm]
  exact liftClipError hA hB (hU n) (hV n) hK (hAB n hn)

end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory Function
open scoped ENNReal Topology
namespace NilpotentActions

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

def chirpWeight (α : ℝ) (n : ℕ) : ℂ := phase (-α*(n : ℝ)^2)

theorem norm_chirpWeight (α : ℝ) (n : ℕ) : ‖chirpWeight α n‖ = 1 := norm_phase _

theorem measurePreserving_perm_pow {W : Equiv.Perm Y}
    (hW : MeasurePreserving W ν ν) (n : ℕ) : MeasurePreserving (W^n : Equiv.Perm Y) ν ν := by
  simpa only [Equiv.Perm.coe_pow] using hW.iterate n

theorem uniformChirp_weightedRangeMean {α : ℝ} (hα : Irrational α)
    {K ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] {W : Equiv.Perm Y},
      MeasurePreserving W ν ν → ∀ {f : Y → ℂ}, Measurable f →
      (∀ y, ‖f y‖ ≤ K) → eLpNorm (weightedRangeMean (chirpWeight α) N
        (fun n y => f ((W^n) y))) 2 ν < ENNReal.ofReal ε := by
  obtain ⟨N₀,h₀,hN₀⟩ := uniformChirp hα (K := K) hε
  refine ⟨N₀,h₀,?_⟩
  intro N hN Y _ ν _ W hW f hfm hf
  let hLp : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable K (Eventually.of_forall hf)
  let h := hLp.toLp f
  have hK : 0 ≤ K := (norm_nonneg (f (Classical.choice (nonempty_of_isProbabilityMeasure ν)))).trans
    (hf (Classical.choice (nonempty_of_isProbabilityMeasure ν)))
  have hbound : eLpNorm f 2 ν ≤ ENNReal.ofReal K := by
    have he := eLpNorm_mono_ae_real (p := 2) (μ := ν) (g := fun _ => K)
      hfm.aestronglyMeasurable (Eventually.of_forall hf)
    refine he.trans_eq ?_
    rw [eLpNorm_const' (μ := ν) (p := 2) K (by norm_num) (by simp),measure_univ,ENNReal.one_rpow,mul_one,
      ← ofReal_norm,Real.norm_of_nonneg hK]
  have hh : ‖h‖ ≤ K := by
    rw [Lp.norm_toLp,← ENNReal.toReal_ofReal hK]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  let W₂ := measurePreservingPullback hW
  let v (n : ℕ) := chirpVector α W₂ h n
  let g : Lp ℂ 2 ν := ((N : ℝ)⁻¹) • ∑ n ∈ range N, v n
  have hNorm : ‖g‖ < ε := hN₀ N hN W₂ h hh
  have hv (n : ℕ) : (v n : Y → ℂ) =ᵐ[ν] chirpWeight α n • fun y => f ((W^n) y) := by
    have h₁ := Lp.coeFn_smul (chirpWeight α n) (W₂^[n] h)
    have h₂ := measurePreservingPullback_iterate hW h n
    have h₃ := (hW.iterate n).quasiMeasurePreserving.ae_eq_comp hLp.coeFn_toLp
    have he : (W₂^[n] h : Y → ℂ) =ᵐ[ν] fun y => f ((W^n) y) := by
      rw [show (fun y => f ((W^n) y)) = f ∘ (W : Y → Y)^[n] by
        funext y
        rw [Equiv.Perm.coe_pow,Function.comp_apply]]
      exact h₂.trans h₃
    exact h₁.trans (he.const_smul (chirpWeight α n))
  have hg : (g : Y → ℂ) =ᵐ[ν] weightedRangeMean (chirpWeight α) N (fun n y => f ((W^n) y)) := by
    have he := (Lp.coeFn_finsetSum (range N) v).trans (eventuallyEq_sum fun n _ => hv n)
    exact (Lp.coeFn_smul ((N : ℝ)⁻¹) (∑ n ∈ range N, v n)).trans (he.const_smul _)
  rw [← eLpNorm_congr_ae hg,← Lp.enorm_def,← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hNorm

theorem weightedRangeMean_add (w : ℕ → ℂ) (N : ℕ) (f g : ℕ → Y → ℂ) :
    weightedRangeMean w N (f+g) = weightedRangeMean w N f+weightedRangeMean w N g := by
  simp [weightedRangeMean,smul_add,sum_add_distrib]

theorem weightedRangeMean_const_bound {E : Set Y} {C : ℝ} (hC : 0 ≤ C)
    {g : Y → ℂ} (_hgm : AEStronglyMeasurable g (ν.restrict E))
    (hg : ∀ᵐ y ∂ν.restrict E, C ≤ ‖g y‖) :
    ENNReal.ofReal C*(ν E)^(1/2 : ℝ) ≤ eLpNorm g 2 (ν.restrict E) := by
  have he : eLpNorm (fun _ : Y => (C : ℂ)) 2 (ν.restrict E) =
      ENNReal.ofReal C*(ν E)^(1/2 : ℝ) := by
    rw [eLpNorm_const' _ (by norm_num) (by simp),Measure.restrict_apply_univ,
      ← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hC]
    norm_num
  rw [← he]
  apply eLpNorm_mono_ae aestronglyMeasurable_const
  filter_upwards [hg] with y hy
  simpa [Complex.norm_real,Real.norm_of_nonneg hC] using hy

theorem measurable_weightedRangeMean (w : ℕ → ℂ) (N : ℕ) (f : ℕ → Y → ℂ)
    (hf : ∀ n, Measurable (f n)) : Measurable (weightedRangeMean w N f) := by
  unfold weightedRangeMean
  have hm : Measurable (fun y => ∑ n ∈ range N, w n*f n y) :=
    Finset.measurable_sum (range N) fun n _ => measurable_const.mul (hf n)
  have he : (∑ n ∈ range N, w n • f n) = fun y => ∑ n ∈ range N, w n*f n y := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact hm.const_smul ((N : ℝ)⁻¹)

theorem noProductLift [IsProbabilityMeasure ν] {α : ℝ} (hα : Irrational α)
    {U V : Equiv.Perm Y} (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V ν ν)
    {a b : Y → ℂ} (ha : Measurable a) (hb : Measurable b) {E : Set Y} (hE : ν E ≠ 0)
    (x₀ : Y → UnitAddCircle) :
    ¬ (∀ᵐ y ∂ν.restrict E, ∀ n : ℕ, a ((U^n) y)*b ((V^n) y) =
      (circlePositiveTest ((circleRotation α^(n^2)) (x₀ y)) : ℂ)) := by
  intro hProduct
  let A (y : Y) := liftLogNorm (a y)
  let B (y : Y) := liftLogNorm (b y)
  have hA : Measurable A := measurable_liftLogNorm.comp ha
  have hB : Measurable B := measurable_liftLogNorm.comp hb
  let D := ENNReal.ofReal (1/4)*(ν E)^(1/2 : ℝ)
  have hD₁ : D ≠ 0 := by
    dsimp [D]
    positivity
  have hD₂ : D ≠ ∞ := by
    dsimp [D]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top ν E).ne)).ne
  let ε := D.toReal/4
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos hD₁ hD₂) (by norm_num)
  have hsmall : ENNReal.ofReal ε+ENNReal.ofReal ε+ENNReal.ofReal ε < D := by
    rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le,
      ← ENNReal.ofReal_toReal hD₂]
    apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hD₁ hD₂)).mpr
    unfold ε
    linarith [ENNReal.toReal_pos hD₁ hD₂]
  have hTail := (liftTail_tendsto_zero (ν := ν) hA).add (liftTail_tendsto_zero (ν := ν) hB)
  have hTail' : Tendsto (fun K : ℕ => 2*(ν (liftTail A K)+ν (liftTail B K))^(1/2 : ℝ)) atTop (𝓝 0) := by
    rw [zero_add] at hTail
    have hr := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).continuousAt.tendsto.comp hTail
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at hr
    simpa only [Function.comp_apply,mul_zero] using
      ENNReal.Tendsto.const_mul (a := 2) hr (Or.inr (by simp))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hTail'.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
  let A' (y : Y) : ℂ := liftClip K (A y)
  let B' (y : Y) : ℂ := liftClip K (B y)
  have hClipMeas (f : Y → ℝ) (hf : Measurable f) :
      Measurable (fun y => (liftClip (K : ℝ) (f y) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((lipschitz_liftClip _).continuous.measurable.comp hf)
  have hClipBound (f : Y → ℝ) (y : Y) : ‖(liftClip (K : ℝ) (f y) : ℂ)‖ ≤ K := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact liftClip_mem_Icc (Nat.cast_nonneg K) (f y)
  obtain ⟨N₁,hN₁pos,hN₁⟩ := uniformChirp_weightedRangeMean hα (K := (K : ℝ)) hε
  obtain ⟨N₂,_,hN₂⟩ := weightedCosine_lower hα
  let N := max N₁ N₂
  have hN : 0 < N := hN₁pos.trans_le (le_max_left _ _)
  let w := chirpWeight α
  let L (n : ℕ) (y : Y) : ℂ := (A ((U^n) y)+B ((V^n) y) : ℝ)
  let a' (n : ℕ) (y : Y) := A' ((U^n) y)
  let b' (n : ℕ) (y : Y) := B' ((V^n) y)
  let r (n : ℕ) (y : Y) : ℂ := (((A ((U^n) y)+B ((V^n) y))-
    (liftClip K (A ((U^n) y))+liftClip K (B ((V^n) y)))) : ℝ)
  have hLog : ∀ᵐ y ∂ν.restrict E, ∀ n, A ((U^n) y)+B ((V^n) y) = orbitCosine α (x₀ y) n := by
    filter_upwards [hProduct] with y hy
    intro n
    rw [orbitCosine,circlePositiveTest,Real.log_exp]
    exact liftLogClip_eq _ (hy n)
  have hMeas (n : ℕ) : Measurable (L n) :=
    Complex.continuous_ofReal.measurable.comp
      ((hA.comp (measurePreserving_perm_pow hU n).measurable).add
        (hB.comp (measurePreserving_perm_pow hV n).measurable))
  have hLower : D ≤ eLpNorm (weightedRangeMean w N L) 2 (ν.restrict E) := by
    apply weightedRangeMean_const_bound (by norm_num) (measurable_weightedRangeMean w N L hMeas).aestronglyMeasurable
    filter_upwards [hLog] with y hy
    have he : weightedRangeMean w N L y =
        (N : ℂ)⁻¹*∑ n ∈ range N, phase (-α*(n : ℝ)^2)*(orbitCosine α (x₀ y) n : ℂ) := by
      simp only [weightedRangeMean,Pi.smul_apply,Finset.sum_apply,Complex.real_smul,
        Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul,w,chirpWeight,L]
      congr 1
      exact sum_congr rfl fun n _ => by rw [hy n]
    rw [he]
    exact hN₂ N (le_max_right _ _) (x₀ y)
  have ha' : eLpNorm (weightedRangeMean w N a') 2 (ν.restrict E) ≤ ENNReal.ofReal ε :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hN₁ N (le_max_left _ _) hU (hClipMeas A hA) (hClipBound A)).le
  have hb' : eLpNorm (weightedRangeMean w N b') 2 (ν.restrict E) ≤ ENNReal.ofReal ε :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hN₁ N (le_max_left _ _) hV (hClipMeas B hB) (hClipBound B)).le
  have herr : eLpNorm (weightedRangeMean w N r) 2 (ν.restrict E) ≤ ENNReal.ofReal ε := by
    refine (liftClipError_weighted hA hB (measurePreserving_perm_pow hU)
      (measurePreserving_perm_pow hV) (Nat.cast_nonneg K) hN w (norm_chirpWeight α) ?_).trans
      (hK K le_rfl).le
    intro n _
    filter_upwards [hLog] with y hy
    rw [hy n,orbitCosine_eq]
    simpa [norm_mul,norm_circleCharacter,norm_phase] using Complex.abs_re_le_norm
      (circleCharacter (x₀ y)*phase (α*(n : ℝ)^2))
  have hSplit : L = (a'+b')+r := by
    funext n y
    simp only [L,a',b',r,A',B',Pi.add_apply,Complex.ofReal_sub,Complex.ofReal_add]
    ring
  rw [hSplit,weightedRangeMean_add,weightedRangeMean_add] at hLower
  have hUpper : eLpNorm (weightedRangeMean w N a' + weightedRangeMean w N b' +
      weightedRangeMean w N r) 2 (ν.restrict E) ≤
      ENNReal.ofReal ε+ENNReal.ofReal ε+ENNReal.ofReal ε :=
    (eLpNorm_add_le (by norm_num)).trans
      (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add ha' hb')) herr)
  exact (hLower.trans hUpper).not_gt hsmall

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
namespace NilpotentActions

theorem eq_of_initial_means_eq (f g : ℕ → ℂ)
    (h : ∀ N : ℕ, 0 < N →
      (N : ℂ)⁻¹*(∑ n ∈ range N, f n) = (N : ℂ)⁻¹*(∑ n ∈ range N, g n)) :
    f = g := by
  have hs (N : ℕ) : (∑ n ∈ range N, f n) = ∑ n ∈ range N, g n := by
    rcases N with _ | N
    · simp
    · have hn : (N.succ : ℂ) ≠ 0 := by exact_mod_cast N.succ_ne_zero
      exact mul_left_cancel₀ (inv_ne_zero hn) (h _ N.succ_pos)
  funext n
  have he := hs (n+1)
  rwa [sum_range_succ,sum_range_succ,hs n,add_right_inj] at he

def squareOrbitAverage (α : ℝ) (x : UnitAddCircle) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹*(∑ n ∈ range N, (circlePositiveTest ((circleRotation α^(n^2)) x) : ℂ))

theorem noAverageLift {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {α : ℝ} (hα : Irrational α) {U V : Equiv.Perm Y}
    (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V ν ν)
    {a b : Y → ℂ} (ha : Measurable a) (hb : Measurable b) {E : Set Y} (hE : ν E ≠ 0)
    (x₀ : Y → UnitAddCircle) :
    ¬ (∀ᵐ y ∂ν.restrict E, ∀ N : ℕ, 0 < N → disc U V a b y N = squareOrbitAverage α (x₀ y) N) := by
  intro h
  apply noProductLift hα hU hV ha hb hE x₀
  filter_upwards [h] with y hy
  exact congrFun (eq_of_initial_means_eq _ _ hy)

end NilpotentActions
end

noncomputable section
namespace NilpotentActions

theorem finiteLiftLogBound {C : ℝ} (hC : 1 ≤ C) {a b : ℂ} (x : UnitAddCircle)
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hab : a*b = (circlePositiveTest x : ℂ)) :
    Real.exp (-1)/C ≤ ‖a‖ ∧ Real.exp (-1)/C ≤ ‖b‖ ∧
      |liftLogNorm a| ≤ 1+Real.log C ∧ |liftLogNorm b| ≤ 1+Real.log C := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hF : 0 < circlePositiveTest x := Real.exp_pos _
  have hp : ‖a‖*‖b‖ = circlePositiveTest x := by
    rw [← norm_mul,hab,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hF]
  have h₀ := (circlePositiveTest_bounds x).1
  rw [← hp] at h₀
  have hA : Real.exp (-1)/C ≤ ‖a‖ :=
    (div_le_iff₀ hC₀).mpr (h₀.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  have hB : Real.exp (-1)/C ≤ ‖b‖ := (div_le_iff₀ hC₀).mpr (h₀.trans (by
    rw [mul_comm ‖a‖ ‖b‖]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg b)))
  have hpos : 0 < Real.exp (-1)/C := div_pos (Real.exp_pos _) hC₀
  have hlog (z : ℂ) (hl : Real.exp (-1)/C ≤ ‖z‖) (hu : ‖z‖ ≤ C) :
      |liftLogNorm z| ≤ 1+Real.log C := by
    have hlo := Real.log_le_log hpos hl
    have hhi := Real.log_le_log (hpos.trans_le hl) hu
    rw [Real.log_div (Real.exp_ne_zero _) hC₀.ne',Real.log_exp] at hlo
    rw [liftLogNorm,abs_le]
    exact ⟨by linarith,by linarith⟩
  exact ⟨hA,hB,hlog a hA ha,hlog b hB hb⟩

end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory
open scoped ENNReal
namespace NilpotentActions

theorem finiteLiftSmall {α : ℝ} (hα : Irrational α) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
      [IsProbabilityMeasure ν] {U V : Equiv.Perm Y}, MeasurePreserving U ν ν →
      MeasurePreserving V ν ν → ∀ {a b : Y → ℂ}, Measurable a → Measurable b →
      (∀ᵐ y ∂ν, ‖a y‖ ≤ C) → (∀ᵐ y ∂ν, ‖b y‖ ≤ C) →
      ∀ {E : Set Y} (x₀ : Y → UnitAddCircle),
        (∀ᵐ y ∂ν.restrict E, ∀ n < N, a ((U^n) y)*b ((V^n) y) =
          (circlePositiveTest ((circleRotation α^(n^2)) (x₀ y)) : ℂ)) →
        ν E < ENNReal.ofReal ε := by
  let K := 1+Real.log C
  have hK : 0 ≤ K := by dsimp [K]; linarith [Real.log_nonneg hC]
  let D := ENNReal.ofReal (1/4)*(ENNReal.ofReal ε)^(1/2 : ℝ)
  have hD₁ : D ≠ 0 := by
    dsimp [D]
    positivity
  have hD₂ : D ≠ ∞ := by
    dsimp [D]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)).ne
  let η := D.toReal/4
  have hη : 0 < η := div_pos (ENNReal.toReal_pos hD₁ hD₂) (by norm_num)
  have hsmall : ENNReal.ofReal η+ENNReal.ofReal η < D := by
    rw [← ENNReal.ofReal_add hη.le hη.le,← ENNReal.ofReal_toReal hD₂]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hD₁ hD₂)).mpr
      (by dsimp [η]; linarith [ENNReal.toReal_pos hD₁ hD₂])
  obtain ⟨N₁,hN₁pos,hN₁⟩ := uniformChirp_weightedRangeMean hα (K := K) hη
  obtain ⟨N₂,_,hN₂⟩ := weightedCosine_lower hα
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Y _ ν _ U V hU hV a b ha hb hA hB E x₀ hProduct
  have hNU : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNV : N₂ ≤ N := (le_max_right _ _).trans hN
  let A (y : Y) : ℂ := liftClip K (liftLogNorm (a y))
  let B (y : Y) : ℂ := liftClip K (liftLogNorm (b y))
  have hm (f : Y → ℂ) (hf : Measurable f) :
      Measurable (fun y => (liftClip K (liftLogNorm (f y)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((lipschitz_liftClip K).continuous.measurable.comp
      (measurable_liftLogNorm.comp hf))
  have hbound (z : ℂ) : ‖(liftClip K (liftLogNorm z) : ℂ)‖ ≤ K := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact liftClip_mem_Icc hK _
  let a' (n : ℕ) (y : Y) := A ((U^n) y)
  let b' (n : ℕ) (y : Y) := B ((V^n) y)
  let w := chirpWeight α
  have hU' : ∀ᵐ y ∂ν.restrict E, ∀ n : ℕ, ‖a ((U^n) y)‖ ≤ C :=
    ae_restrict_of_ae (ae_all_iff.mpr fun n => (measurePreserving_perm_pow hU n).quasiMeasurePreserving.ae hA)
  have hV' : ∀ᵐ y ∂ν.restrict E, ∀ n : ℕ, ‖b ((V^n) y)‖ ≤ C :=
    ae_restrict_of_ae (ae_all_iff.mpr fun n => (measurePreserving_perm_pow hV n).quasiMeasurePreserving.ae hB)
  have hLog : ∀ᵐ y ∂ν.restrict E, ∀ n < N, a' n y+b' n y = (orbitCosine α (x₀ y) n : ℂ) := by
    filter_upwards [hProduct,hU',hV'] with y hy hu hv
    intro n hn
    have hl := finiteLiftLogBound hC _ (hu n) (hv n) (hy n hn)
    have he := liftLogClip_eq _ (hy n hn)
    change (liftClip K (liftLogNorm (a ((U^n) y))) : ℂ) +
      (liftClip K (liftLogNorm (b ((V^n) y))) : ℂ) = _
    rw [liftClip_eq_self hl.2.2.1,liftClip_eq_self hl.2.2.2,← Complex.ofReal_add,he,
      orbitCosine,circlePositiveTest,Real.log_exp]
  have hLower : ENNReal.ofReal (1/4)*(ν E)^(1/2 : ℝ) ≤
      eLpNorm (weightedRangeMean w N (a'+b')) 2 (ν.restrict E) := by
    have hmeas : Measurable (weightedRangeMean w N (a'+b')) :=
      measurable_weightedRangeMean _ _ _ fun n =>
        ((hm a ha).comp (measurePreserving_perm_pow hU n).measurable).add
          ((hm b hb).comp (measurePreserving_perm_pow hV n).measurable)
    apply weightedRangeMean_const_bound (by norm_num) hmeas.aestronglyMeasurable
    filter_upwards [hLog] with y hy
    have he : weightedRangeMean w N (a'+b') y =
        (N : ℂ)⁻¹*∑ n ∈ range N, phase (-α*(n : ℝ)^2)*(orbitCosine α (x₀ y) n : ℂ) := by
      simp only [weightedRangeMean,Pi.smul_apply,Finset.sum_apply,Pi.add_apply,Complex.real_smul,
        Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul,w,chirpWeight]
      congr 1
      exact sum_congr rfl fun n hn => by rw [hy n (mem_range.mp hn)]
    rw [he]
    exact hN₂ N hNV (x₀ y)
  have ha' : eLpNorm (weightedRangeMean w N a') 2 (ν.restrict E) ≤ ENNReal.ofReal η :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hN₁ N hNU hU (hm a ha) (fun y => hbound (a y))).le
  have hb' : eLpNorm (weightedRangeMean w N b') 2 (ν.restrict E) ≤ ENNReal.ofReal η :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hN₁ N hNU hV (hm b hb) (fun y => hbound (b y))).le
  by_contra! he
  have hD : D ≤ ENNReal.ofReal (1/4)*(ν E)^(1/2 : ℝ) := by dsimp [D]; gcongr
  rw [weightedRangeMean_add] at hLower
  exact (hD.trans (hLower.trans ((eLpNorm_add_le (by norm_num)).trans (add_le_add ha' hb')))).not_gt hsmall

end NilpotentActions
end

noncomputable section
open MeasureTheory
namespace NilpotentActions

abbrev CircleTriple := UnitAddCircle × UnitAddCircle × UnitAddCircle

def circleTripleHaar : Measure CircleTriple := circleHaar.prod (circleHaar.prod circleHaar)

instance : IsProbabilityMeasure circleTripleHaar := by
  unfold circleTripleHaar
  infer_instance

def affineTorus (a : UnitAddCircle) (b : ℤ) (c : UnitAddCircle) : Equiv.Perm CircleTriple where
  toFun p := (p.1,p.2.1+a,p.2.2+b • p.2.1+c)
  invFun p := (p.1,p.2.1-a,p.2.2-b • (p.2.1-a)-c)
  left_inv p := by
    rcases p with ⟨x,z,w⟩
    simp
    abel
  right_inv p := by
    rcases p with ⟨x,z,w⟩
    simp
    abel

theorem affineTorus_apply (a : UnitAddCircle) (b : ℤ) (c : UnitAddCircle) (p : CircleTriple) :
    affineTorus a b c p = (p.1,p.2.1+a,p.2.2+b • p.2.1+c) := rfl

theorem affineTorus_symm (a : UnitAddCircle) (b : ℤ) (c : UnitAddCircle) :
    (affineTorus a b c).symm = affineTorus (-a) (-b) (b • a-c) := by
  apply Equiv.ext
  intro p
  change (p.1,p.2.1-a,p.2.2-b • (p.2.1-a)-c) =
    (p.1,p.2.1+ -a,p.2.2+(-b) • p.2.1+(b • a-c))
  rw [sub_eq_add_neg p.2.1 a,zsmul_add,zsmul_neg,neg_zsmul]
  congr 2
  abel

theorem circleHaar_translate (a : UnitAddCircle) : MeasurePreserving (fun x => x+a) circleHaar circleHaar := by
  rw [circleHaar_eq_volume]
  exact measurePreserving_add_right volume a

theorem affineTorus_forward (a : UnitAddCircle) (b : ℤ) (c : UnitAddCircle) :
    MeasurePreserving (affineTorus a b c) circleTripleHaar circleTripleHaar := by
  have hm : Measurable (fun p : UnitAddCircle × UnitAddCircle => p.2+b • p.1+c) := by
    apply Continuous.measurable
    exact (continuous_snd.add ((continuous_zsmul b).comp continuous_fst)).add continuous_const
  have hF := (circleHaar_translate a).skew_product (g := fun z w => w+b • z+c) hm
    (Filter.Eventually.of_forall fun z => by
      simp only [add_assoc]
      exact (circleHaar_translate (b • z+c)).map_eq)
  exact (MeasurePreserving.id circleHaar).prod hF

theorem affineTorus_preserves (a : UnitAddCircle) (b : ℤ) (c : UnitAddCircle) :
    Preserves circleTripleHaar (affineTorus a b c) := by
  refine ⟨affineTorus_forward a b c,?_⟩
  rw [affineTorus_symm]
  exact affineTorus_forward _ _ _

def torusSkewU (α : ℝ) : Equiv.Perm CircleTriple :=
  affineTorus (2 • (α : UnitAddCircle)) 1 (α : UnitAddCircle)

def torusSkewV : Equiv.Perm CircleTriple := affineTorus 0 1 0

theorem torusSkews (α : ℝ) :
    Preserves circleTripleHaar (torusSkewU α) ∧ Preserves circleTripleHaar torusSkewV :=
  ⟨affineTorus_preserves _ _ _,affineTorus_preserves _ _ _⟩

end NilpotentActions
end

noncomputable section
open scoped commutatorElement
namespace NilpotentActions

theorem affineTorus_one : affineTorus 0 0 0 = 1 := by
  apply Equiv.ext
  rintro ⟨x,z,w⟩
  change (x,z+0,w+(0 : ℤ) • z+0) = (x,z,w)
  simp

theorem affineTorus_mul (a a' : UnitAddCircle) (b b' : ℤ) (c c' : UnitAddCircle) :
    affineTorus a b c * affineTorus a' b' c' =
      affineTorus (a+a') (b+b') (c+c'+b • a') := by
  apply Equiv.ext
  intro p
  simp only [Equiv.Perm.mul_apply,affineTorus_apply,Prod.mk.injEq,true_and]
  constructor
  · abel
  · rw [zsmul_add,add_zsmul]
    abel

def affineTorusSubgroup : Subgroup (Equiv.Perm CircleTriple) where
  carrier := {T | ∃ a b c, T = affineTorus a b c}
  one_mem' := ⟨0,0,0,affineTorus_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨a',b',c',rfl⟩
    exact ⟨_,_,_,affineTorus_mul a a' b b' c c'⟩
  inv_mem' := by
    rintro _ ⟨a,b,c,rfl⟩
    exact ⟨_,_,_,affineTorus_symm a b c⟩

def centralTorusTranslations : Subgroup (Equiv.Perm CircleTriple) where
  carrier := {T | ∃ c, T = affineTorus 0 0 c}
  one_mem' := ⟨0,affineTorus_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨c,rfl⟩ ⟨c',rfl⟩
    exact ⟨c+c',by simp [affineTorus_mul]⟩
  inv_mem' := by
    rintro _ ⟨c,rfl⟩
    exact ⟨-c,by change (affineTorus 0 0 c).symm = _; simp [affineTorus_symm]⟩

theorem affineTorus_commutator (a a' : UnitAddCircle) (b b' : ℤ) (c c' : UnitAddCircle) :
    ⁅affineTorus a b c,affineTorus a' b' c'⁆ = affineTorus 0 0 (b • a'-b' • a) := by
  let x := affineTorus a b c
  let y := affineTorus a' b' c'
  let z := affineTorus 0 0 (b • a'-b' • a)
  have he : x*y = z*(y*x) := by
    dsimp [x,y,z]
    simp only [affineTorus_mul,zero_add,zero_zsmul,add_zero]
    rw [add_comm a' a,add_comm b' b]
    congr 1
    abel
  change ⁅x,y⁆ = z
  rw [commutatorElement_def,he]
  group

theorem affineTorus_class_two (α : ℝ) :
    ClassLE 2 ({torusSkewU α,torusSkewV} : Set (Equiv.Perm CircleTriple)) := by
  let H := Subgroup.closure ({torusSkewU α,torusSkewV} : Set (Equiv.Perm CircleTriple))
  have hH : H ≤ affineTorusSubgroup := by
    apply (Subgroup.closure_le affineTorusSubgroup).mpr
    intro f hf
    rcases hf with (rfl | hf)
    · exact ⟨_,_,_,rfl⟩
    · have he : f = torusSkewV := hf
      subst f
      exact ⟨_,_,_,rfl⟩
  have hcom : ⁅H,H⁆ ≤ centralTorusTranslations := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨a,b,c,rfl⟩ := hH hx
    obtain ⟨a',b',c',rfl⟩ := hH hy
    exact ⟨_,affineTorus_commutator a a' b b' c c'⟩
  change H.lowerCentralSeries 2 = ⊥
  rw [show (2 : ℕ) = (0+1)+1 by rfl,Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_succ,Subgroup.lowerCentralSeries_zero]
  apply le_antisymm _ bot_le
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨c',rfl⟩ := hcom hx
  obtain ⟨a,b,c,rfl⟩ := hH hy
  simp [affineTorus_commutator,affineTorus_one]

theorem torusSkewsClass (α : ℝ) (hα : Irrational α) :
    ClassLE 2 ({torusSkewU α,torusSkewV} : Set (Equiv.Perm CircleTriple)) ∧
      ¬ ClassLE 1 ({torusSkewU α,torusSkewV} : Set (Equiv.Perm CircleTriple)) := by
  refine ⟨affineTorus_class_two α,?_⟩
  intro h
  let H := Subgroup.closure ({torusSkewU α,torusSkewV} : Set (Equiv.Perm CircleTriple))
  change H.lowerCentralSeries 1 = ⊥ at h
  rw [show (1 : ℕ) = 0+1 by rfl,Subgroup.lowerCentralSeries_succ,Subgroup.lowerCentralSeries_zero] at h
  have hc : ⁅torusSkewU α,torusSkewV⁆ ∈ ⁅H,H⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  rw [h,Subgroup.mem_bot,torusSkewU,torusSkewV,affineTorus_commutator] at hc
  have he := congrArg (fun T : Equiv.Perm CircleTriple => (T (0,0,0)).2.2) hc
  have hzero : (2 : ℕ) • (α : UnitAddCircle) = 0 := by
    simpa [affineTorus_apply] using he
  have hreal : ((2*α : ℝ) : UnitAddCircle) = 0 := by
    simpa [two_nsmul,two_mul,AddCircle.coe_add] using hzero
  have hirr : Irrational (2*α) := (irrational_natCast_mul_iff (n := 2)).mpr ⟨by decide,hα⟩
  obtain ⟨z,hz⟩ := (phase_eq_one_iff_integer (2*α)).mp (by
    rw [← circleCharacter_coe,circleCharacter_eq_one_iff]
    exact hreal)
  exact hirr ⟨(z : ℚ),by exact_mod_cast hz⟩

end NilpotentActions
end

noncomputable section
namespace NilpotentActions

theorem torusSkewU_pow (α : ℝ) (n : ℕ) (p : CircleTriple) :
    (torusSkewU α^n) p = (p.1,p.2.1+(2*n) • (α : UnitAddCircle),
      p.2.2+n • p.2.1+n^2 • (α : UnitAddCircle)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,torusSkewU,affineTorus_apply]
    simp only [one_zsmul,Prod.mk.injEq,true_and]
    constructor
    · rw [show 2*(n+1) = 2*n+2 by omega,add_nsmul,add_assoc]
    · rw [show (n+1)^2 = n^2+2*n+1 by ring]
      simp only [add_nsmul,succ_nsmul,one_nsmul]
      abel

theorem torusSkewV_pow (n : ℕ) (p : CircleTriple) :
    (torusSkewV^n) p = (p.1,p.2.1,p.2.2+n • p.2.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,torusSkewV,affineTorus_apply]
    simp [succ_nsmul,add_assoc]

theorem circleRotation_pow_square (α : ℝ) (n : ℕ) (x : UnitAddCircle) :
    (circleRotation α^(n^2)) x = x+n^2 • (α : UnitAddCircle) := by
  rw [circleRotation_pow,← AddCircle.coe_nsmul,nsmul_eq_mul]

def liftModeA (k : ℤ) (p : CircleTriple) : ℂ := circleCharacter (k • (p.1+p.2.2))

def liftModeB (k : ℤ) (p : CircleTriple) : ℂ := circleCharacter ((-k) • p.2.2)

theorem continuous_circleCharacter : Continuous circleCharacter :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem continuous_liftModeA (k : ℤ) : Continuous (liftModeA k) :=
  continuous_circleCharacter.comp ((continuous_zsmul k).comp (continuous_fst.add continuous_snd.snd))

theorem continuous_liftModeB (k : ℤ) : Continuous (liftModeB k) :=
  continuous_circleCharacter.comp ((continuous_zsmul (-k)).comp continuous_snd.snd)

theorem norm_liftModeA (k : ℤ) (p : CircleTriple) : ‖liftModeA k p‖ = 1 := norm_circleCharacter _

theorem norm_liftModeB (k : ℤ) (p : CircleTriple) : ‖liftModeB k p‖ = 1 := norm_circleCharacter _

theorem liftMode (α : ℝ) (k : ℤ) (n : ℕ) (p : CircleTriple) :
    liftModeA k ((torusSkewU α^n) p)*liftModeB k ((torusSkewV^n) p) =
      circleCharacter (k • ((circleRotation α^(n^2)) p.1)) := by
  rw [torusSkewU_pow,torusSkewV_pow,circleRotation_pow_square,liftModeA,liftModeB,← circleCharacter_add]
  congr 1
  rw [neg_zsmul,← sub_eq_add_neg,← zsmul_sub]
  congr 1
  simp only [neg_one_zsmul]
  abel

end NilpotentActions
end

noncomputable section
open Finset Filter NormedSpace
open scoped ComplexConjugate Topology Nat
namespace NilpotentActions

def exponentialWeight (i : ℕ) : ℝ := (1/2 : ℝ)^i/i.factorial

def circleModeIndex (p : ℕ × ℕ) : ℤ := (p.1 : ℤ)-p.2

def circleModeWeight (p : ℕ × ℕ) : ℝ := exponentialWeight p.1*exponentialWeight p.2

def circleFourierWeight (k : ℤ) : ℝ :=
  ∑' p : {p : ℕ × ℕ // circleModeIndex p = k}, circleModeWeight p

theorem hasSum_circleModeWeight : HasSum circleModeWeight (Real.exp 1) := by
  have hs : HasSum exponentialWeight (Real.exp (1/2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp (1/2 : ℝ)
  have hp := hs.summable.mul_of_nonneg hs.summable (fun i => by unfold exponentialWeight; positivity)
    (fun i => by unfold exponentialWeight; positivity)
  change Summable circleModeWeight at hp
  have he := hs.summable.tsum_mul_tsum hs.summable hp
  rw [hs.tsum_eq,← Real.exp_add] at he
  norm_num at he
  exact he ▸ hp.hasSum

theorem circleFourierWeight_nonneg (k : ℤ) : 0 ≤ circleFourierWeight k :=
  tsum_nonneg fun _ => by unfold circleModeWeight exponentialWeight; positivity

theorem hasSum_circleFourierWeight : HasSum circleFourierWeight (Real.exp 1) :=
  hasSum_circleModeWeight.tsum_fiberwise circleModeIndex

theorem circleCharacter_nsmul (x : UnitAddCircle) (n : ℕ) :
    circleCharacter (n • x) = circleCharacter x^n := by
  induction n with
  | zero => simp [circleCharacter]
  | succ n ih => rw [succ_nsmul,circleCharacter_add,ih,pow_succ]

private theorem circleModeWeight_complex (x : UnitAddCircle) (p : ℕ × ℕ) :
    (circleModeWeight p : ℂ)*circleCharacter (circleModeIndex p • x) =
      ((circleCharacter x/2)^p.1/p.1!)*((circleCharacter (-x)/2)^p.2/p.2!) := by
  rw [circleModeIndex,sub_zsmul,circleCharacter_add]
  rw [natCast_zsmul,natCast_zsmul,← smul_neg]
  simp only [circleCharacter_nsmul,circleModeWeight,exponentialWeight,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_one,Complex.ofReal_ofNat,div_pow]
  ring

private theorem norm_circleModeWeight_complex (x : UnitAddCircle) (p : ℕ × ℕ) :
    ‖(circleModeWeight p : ℂ)*circleCharacter (circleModeIndex p • x)‖ = circleModeWeight p := by
  have h : 0 ≤ circleModeWeight p := by unfold circleModeWeight exponentialWeight; positivity
  rw [norm_mul,norm_circleCharacter,mul_one,Complex.norm_real,Real.norm_of_nonneg h]

theorem hasSum_circleModeWeight_complex (x : UnitAddCircle) :
    HasSum (fun p : ℕ × ℕ => (circleModeWeight p : ℂ)*circleCharacter (circleModeIndex p • x))
      (circlePositiveTest x : ℂ) := by
  have hs := expSeries_div_hasSum_exp (circleCharacter x/2)
  have ht := expSeries_div_hasSum_exp (circleCharacter (-x)/2)
  have hp : Summable (fun p : ℕ × ℕ => (circleModeWeight p : ℂ)*
      circleCharacter (circleModeIndex p • x)) := by
    apply Summable.of_norm
    simpa only [norm_circleModeWeight_complex] using hasSum_circleModeWeight.summable
  simp_rw [circleModeWeight_complex] at hp ⊢
  have he := hs.summable.tsum_mul_tsum ht.summable hp
  rw [hs.tsum_eq,ht.tsum_eq,← Complex.exp_eq_exp_ℂ,← Complex.exp_add] at he
  have hArg : circleCharacter x/2+circleCharacter (-x)/2 = ((circleCharacter x).re : ℂ) := by
    rw [circleCharacter_neg]
    apply Complex.ext <;> simp <;> ring
  rw [hArg,← Complex.ofReal_exp,← circlePositiveTest] at he
  exact he ▸ hp.hasSum

theorem liftFourierProducts (α : ℝ) (n : ℕ) (p : CircleTriple) :
    HasSum (fun k : ℤ => (circleFourierWeight k : ℂ)*
      (liftModeA k ((torusSkewU α^n) p)*liftModeB k ((torusSkewV^n) p)))
      (circlePositiveTest ((circleRotation α^(n^2)) p.1) : ℂ) := by
  let x := (circleRotation α^(n^2)) p.1
  simp_rw [liftMode]
  change HasSum (fun k : ℤ => (circleFourierWeight k : ℂ)*circleCharacter (k • x))
    (circlePositiveTest x : ℂ)
  convert (hasSum_circleModeWeight_complex x).tsum_fiberwise circleModeIndex using 1
  funext k
  unfold circleFourierWeight
  rw [Complex.ofReal_tsum,← tsum_mul_right]
  exact tsum_congr fun p => by rw [p.property]

theorem liftFourierProducts_tail (α : ℝ) (n : ℕ) (p : CircleTriple) (s : Finset ℤ) :
    ‖(circlePositiveTest ((circleRotation α^(n^2)) p.1) : ℂ) -
        ∑ k ∈ s, (circleFourierWeight k : ℂ)*
          (liftModeA k ((torusSkewU α^n) p)*liftModeB k ((torusSkewV^n) p))‖ ≤
      ∑' k : {k : ℤ // k ∉ s}, circleFourierWeight k := by
  let f (k : ℤ) := (circleFourierWeight k : ℂ)*
    (liftModeA k ((torusSkewU α^n) p)*liftModeB k ((torusSkewV^n) p))
  have hf (k : ℤ) : ‖f k‖ = circleFourierWeight k := by
    dsimp only [f]
    rw [norm_mul,norm_mul,norm_liftModeA,norm_liftModeB,mul_one,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (circleFourierWeight_nonneg k)]
  have hsum : Summable (fun k => ‖f k‖) := by
    simpa only [hf] using hasSum_circleFourierWeight.summable
  change ‖(circlePositiveTest ((circleRotation α^(n^2)) p.1) : ℂ)-∑ k ∈ s, f k‖ ≤ _
  rw [← (liftFourierProducts α n p).tsum_eq,
    ← hsum.of_norm.sum_add_tsum_subtype_compl s,add_sub_cancel_left]
  change ‖∑' k : {k : ℤ // k ∉ s}, f k‖ ≤ _
  let S : Set ℤ := {k | k ∉ s}
  change ‖∑' k : S, f k‖ ≤ ∑' k : S, circleFourierWeight k
  exact (norm_tsum_le_tsum_norm (hsum.subtype (fun k => k ∈ S))).trans_eq (tsum_congr fun k => hf k.val)

end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace NilpotentActions

theorem liftMode_jumps (h : DiscreteJumps.{0}) {α : ℝ} (hα : Irrational α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ k : ℤ, JumpBound circleTripleHaar
      (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k)) C δ := by
  obtain ⟨C,hC,hjump⟩ := h 2 δ hδ
  refine ⟨C,hC,fun k => hjump CircleTriple circleTripleHaar _ _ (torusSkews α).1 (torusSkews α).2
    (torusSkewsClass α hα).1 _ _ ?_ ?_⟩
  · exact ⟨(continuous_liftModeA k).aestronglyMeasurable,Eventually.of_forall fun p => (norm_liftModeA k p).le⟩
  · exact ⟨(continuous_liftModeB k).aestronglyMeasurable,Eventually.of_forall fun p => (norm_liftModeB k p).le⟩

theorem liftMode_convergesAE (h : DiscreteJumps.{0}) {α : ℝ} (hα : Irrational α) (k : ℤ) :
    ConvergesAE circleTripleHaar
      (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k)) := by
  have hadm : Admissible 2 2 := by
    refine ⟨by norm_num,by norm_num,?_⟩
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
    norm_num [ENNReal.toReal_add,ENNReal.toReal_inv]
  exact discreteLimit_of_discreteJumps h 2 CircleTriple circleTripleHaar _ _
    (torusSkews α).1 (torusSkews α).2 (torusSkewsClass α hα).1 2 2 hadm _ _
    (MemLp.of_bound (continuous_liftModeA k).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (norm_liftModeA k p).le))
    (MemLp.of_bound (continuous_liftModeB k).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (norm_liftModeB k p).le))

private theorem norm_average_mode_tail (α : ℝ) (N : ℕ) (p : CircleTriple) (s : Finset ℤ) :
    ‖squareOrbitAverage α p.1 N -
      ∑ k ∈ s, (circleFourierWeight k : ℂ)*
        disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p N‖ ≤
      ∑' k : {k : ℤ // k ∉ s}, circleFourierWeight k := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa [squareOrbitAverage,disc] using tsum_nonneg (fun k : {k : ℤ // k ∉ s} => circleFourierWeight_nonneg k)
  let M (n : ℕ) (k : ℤ) := (circleFourierWeight k : ℂ)*
    (liftModeA k ((torusSkewU α^n) p)*liftModeB k ((torusSkewV^n) p))
  let E (n : ℕ) := (circlePositiveTest ((circleRotation α^(n^2)) p.1) : ℂ) - ∑ k ∈ s, M n k
  have he : squareOrbitAverage α p.1 N -
      ∑ k ∈ s, (circleFourierWeight k : ℂ)*
        disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p N =
      (N : ℂ)⁻¹*∑ n ∈ range N, E n := by
    simp only [squareOrbitAverage,disc,E,sum_sub_distrib,mul_sub,mul_sum, M]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  let tail := ∑' k : {k : ℤ // k ∉ s}, circleFourierWeight k
  rw [he,norm_mul,norm_inv,Complex.norm_natCast]
  have hb : ‖∑ n ∈ range N, E n‖ ≤ (N : ℝ)*tail := by
    apply (norm_sum_le _ _).trans
    have hh := sum_le_sum (s := range N) (f := fun n => ‖E n‖) (g := fun _ => tail)
      fun n _ => liftFourierProducts_tail α n p s
    simpa using hh
  calc
    _ ≤ (N : ℝ)⁻¹*((N : ℝ)*tail) := by gcongr
    _ = _ := by
      have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      rw [← mul_assoc,inv_mul_cancel₀ hNr,one_mul]

theorem squareOrbitAverage_convergesAE_of_discreteJumps (h : DiscreteJumps.{0})
    {α : ℝ} (hα : Irrational α) : ConvergesAE circleHaar (squareOrbitAverage α) := by
  have hModes : ∀ᵐ p ∂circleTripleHaar, ∀ k : ℤ, ∃ z : ℂ,
      Tendsto (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p) atTop (𝓝 z) :=
    ae_all_iff.mpr fun k => liftMode_convergesAE h hα k
  have hTriples : ∀ᵐ p ∂circleTripleHaar, CauchySeq (squareOrbitAverage α p.1) := by
    filter_upwards [hModes] with p hp
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hApprox := hasSum_circleFourierWeight
    have hFiniteTail : ∃ s : Finset ℤ, (∑' k : {k : ℤ // k ∉ s}, circleFourierWeight k) < ε/3 := by
      obtain ⟨s,hs⟩ := eventually_atTop.mp (hApprox.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε/3)))
      have hd := hs s le_rfl
      change dist (∑ k ∈ s, circleFourierWeight k) (Real.exp 1) < ε/3 at hd
      rw [← hApprox.tsum_eq,← hApprox.summable.sum_add_tsum_subtype_compl s,Real.dist_eq,
        ← neg_sub,add_sub_cancel_left,abs_neg] at hd
      have hn : 0 ≤ (∑' k : {k : ℤ // k ∉ s}, circleFourierWeight k) :=
        tsum_nonneg fun k => circleFourierWeight_nonneg k.val
      rw [abs_of_nonneg hn] at hd
      exact ⟨s,hd⟩
    obtain ⟨s,hs⟩ := hFiniteTail
    let f (N : ℕ) := ∑ k ∈ s, (circleFourierWeight k : ℂ)*
      disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p N
    choose z hz using hp
    have hf : Tendsto f atTop (𝓝 (∑ k ∈ s, (circleFourierWeight k : ℂ)*z k)) :=
      tendsto_finsetSum _ fun k _ => (tendsto_const_nhds (x := (circleFourierWeight k : ℂ))).mul (hz k)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun j hj k hk => ?_⟩
    have hj' := (norm_average_mode_tail α j p s).trans_lt hs
    have hk' := (norm_average_mode_tail α k p s).trans_lt hs
    have hmid := hN j hj k hk
    rw [dist_eq_norm] at hmid ⊢
    change ‖squareOrbitAverage α p.1 j-f j‖ < ε/3 at hj'
    change ‖squareOrbitAverage α p.1 k-f k‖ < ε/3 at hk'
    have hd : squareOrbitAverage α p.1 j-squareOrbitAverage α p.1 k =
        (squareOrbitAverage α p.1 j-f j)+(f j-f k)-(squareOrbitAverage α p.1 k-f k) := by abel
    rw [hd]
    linarith [(norm_sub_le ((squareOrbitAverage α p.1 j-f j)+(f j-f k))
      (squareOrbitAverage α p.1 k-f k)),norm_add_le (squareOrbitAverage α p.1 j-f j) (f j-f k)]
  have hMP : MeasurePreserving (Prod.fst : CircleTriple → UnitAddCircle) circleTripleHaar circleHaar :=
    measurePreserving_fst
  have hMeas (n : ℕ) : Measurable (fun x => squareOrbitAverage α x n) := by
    unfold squareOrbitAverage
    apply measurable_const.mul
    exact Finset.measurable_sum _ fun j _ => Complex.continuous_ofReal.measurable.comp
      (continuous_circlePositiveTest.measurable.comp
        (measurePreserving_perm_pow (circleRotation_preserves α).1 (j^2)).measurable)
  have hSetEq : {x : UnitAddCircle | CauchySeq (squareOrbitAverage α x)} =
      ⋂ j : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
        {x : UnitAddCircle | dist (squareOrbitAverage α x m) (squareOrbitAverage α x n) < 1/(j+1 : ℝ)} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_iUnion]
    rw [Metric.cauchySeq_iff]
    constructor
    · intro h j
      exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨j,hj⟩ := exists_nat_gt ε⁻¹
      obtain ⟨N,hN⟩ := h j
      refine ⟨N,fun m hm n hn => (hN m hm n hn).trans ?_⟩
      exact (div_lt_iff₀ (by positivity : 0 < (j : ℝ)+1)).mpr
        ((inv_lt_iff_one_lt_mul₀' hε).mp (by linarith : ε⁻¹ < (j : ℝ)+1))
  have hSet : MeasurableSet {x | CauchySeq (squareOrbitAverage α x)} := by
    rw [hSetEq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
          measurableSet_lt ((hMeas m).dist (hMeas n)) measurable_const
  have hCircle := (ae_map_iff hMP.measurable.aemeasurable hSet).mpr hTriples
  rw [hMP.map_eq] at hCircle
  filter_upwards [hCircle] with x hx
  exact cauchySeq_tendsto_of_complete hx

end NilpotentActions
end

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace NilpotentActions

theorem liftMode_convergesAE_of_discreteLimit (hL : DiscreteLimit.{0}) (α : ℝ) (k : ℤ) :
    ConvergesAE circleTripleHaar
      (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k)) := by
  have hadm : Admissible 2 2 := by
    refine ⟨by norm_num,by norm_num,?_⟩
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
    norm_num [ENNReal.toReal_add,ENNReal.toReal_inv]
  exact hL 2 CircleTriple circleTripleHaar _ _ (torusSkews α).1 (torusSkews α).2
    (affineTorus_class_two α) 2 2 hadm _ _
    (MemLp.of_bound (continuous_liftModeA k).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (norm_liftModeA k p).le))
    (MemLp.of_bound (continuous_liftModeB k).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (norm_liftModeB k p).le))

theorem liftMode_uniformJumps (hJ : DiscreteJumps.{0}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (α : ℝ) (k : ℤ), JumpBound circleTripleHaar
      (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k)) C δ := by
  obtain ⟨C,hC,h⟩ := hJ 2 δ hδ
  refine ⟨C,hC,fun α k => h CircleTriple circleTripleHaar _ _ (torusSkews α).1 (torusSkews α).2
    (affineTorus_class_two α) _ _ ?_ ?_⟩
  · exact ⟨(continuous_liftModeA k).aestronglyMeasurable,Eventually.of_forall fun p => (norm_liftModeA k p).le⟩
  · exact ⟨(continuous_liftModeB k).aestronglyMeasurable,Eventually.of_forall fun p => (norm_liftModeB k p).le⟩

/-- A uniform jump constant works for every mode. For each rotation the countable
family has a common event of convergence. For an irrational rotation the uniform
Fourier tails also give convergence of the square averages on the circle. -/
theorem liftModeLimits (hJ : DiscreteJumps.{0}) (hL : DiscreteLimit.{0}) :
    (∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ (α : ℝ) (k : ℤ), JumpBound circleTripleHaar
      (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k)) C δ) ∧
    (∀ α : ℝ, ∀ᵐ p ∂circleTripleHaar, ∀ k : ℤ, ∃ z : ℂ,
      Tendsto (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p) atTop (𝓝 z)) ∧
    (∀ α : ℝ, Irrational α → ConvergesAE circleHaar (squareOrbitAverage α)) :=
  ⟨fun _ hδ => liftMode_uniformJumps hJ hδ,
    fun α => ae_all_iff.mpr fun k => liftMode_convergesAE_of_discreteLimit hL α k,
    fun _ hα => squareOrbitAverage_convergesAE_of_discreteJumps hJ hα⟩

end NilpotentActions
end
