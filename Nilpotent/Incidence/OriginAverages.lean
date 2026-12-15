module

public import Nilpotent.Fitting.StoppedGains
public import Nilpotent.Quartic.TestingWindows

/-!
# Origin averages
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NilpotentActions

theorem signCell_nested {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hd : m ∣ t)
    {i : ℕ} (hi : i < t) : ∃ j < m, signCell t i ⊆ signCell m j := by
  obtain ⟨s,rfl⟩ := hd
  have hs : 0 < s := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht
  refine ⟨i/s,(Nat.div_lt_iff_lt_mul hs).mpr hi,?_⟩
  have hl : i/s*s ≤ i := Nat.div_mul_le_self _ _
  have hu : i+1 ≤ (i/s+1)*s := by
    have h := Nat.mod_add_div i s
    have h' := Nat.mod_lt i hs
    rw [Nat.add_mul,one_mul,Nat.mul_comm (i/s)]
    omega
  have hl' : ((i/s:ℕ):ℝ)*s ≤ i := by exact_mod_cast hl
  have hu' : ((i+1:ℕ):ℝ) ≤ ((i/s+1:ℕ):ℝ)*s := by exact_mod_cast hu
  unfold signCell horizontalKnot
  rw [Nat.cast_mul]
  apply Ico_subset_Ico
  · field_simp
    exact hl'
  · field_simp
    simpa only [mul_comm (s:ℝ)] using hu'

theorem signCell_average_error {t : ℕ} (ht : 0 < t) (f : ℝ → ℝ)
    (hint : IntervalIntegrable f volume 0 1) (hz : (∫ x in (0:ℝ)..1, f x) = 0)
    {L : ℝ} (_hL : 0 ≤ L)
    (h : ∀ i < t, ∀ x ∈ signCell t i, ‖f (horizontalKnot t i) - f x‖ ≤ L/t) :
    ‖(t:ℝ)⁻¹ * ∑ i ∈ Finset.range t, f ((i:ℝ)/t)‖ ≤ L/t := by
  let k := horizontalKnot t
  have ht' : 0 < (t:ℝ) := by positivity
  have hi (i : ℕ) (hi : i < t) : IntervalIntegrable f volume (k i) (k (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (horizontalKnot_lt ht i).le]
    exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp hint).mono_set
      (signCell_subset hi)
  have h0 : k 0 = 0 := by simp [k,horizontalKnot]
  have h1 : k t = 1 := div_self ht'.ne'
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := k) hi
  rw [h0,h1,hz] at hsum
  have hstep (i : ℕ) (hi' : i < t) :
      ‖(t:ℝ)⁻¹ * f (k i) - (∫ x in k i..k (i+1), f x)‖ ≤ L/t * (t:ℝ)⁻¹ := by
    have hk : k i ≤ k (i+1) := (horizontalKnot_lt ht i).le
    have hs : k (i+1)-k i = (t:ℝ)⁻¹ := by
      unfold k horizontalKnot
      push_cast
      ring
    have he : (t:ℝ)⁻¹ * f (k i) = ∫ _x in k i..k (i+1), f (k i) := by
      rw [intervalIntegral.integral_const,hs,smul_eq_mul]
    rw [he,← intervalIntegral.integral_sub intervalIntegrable_const (hi i hi'),
      intervalIntegral.integral_of_le hk,← integral_Ico_eq_integral_Ioc]
    have hm : volume.real (Ico (k i) (k (i+1))) = (t:ℝ)⁻¹ := by
      rw [Measure.real,Real.volume_Ico,hs,ENNReal.toReal_ofReal (by positivity)]
    rw [← hm]
    apply norm_setIntegral_le_of_norm_le_const
    · rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    · exact h i hi'
  change ‖(t:ℝ)⁻¹ * ∑ i ∈ Finset.range t, f (k i)‖ ≤ _
  rw [Finset.mul_sum,← sub_zero (∑ i ∈ Finset.range t, (t:ℝ)⁻¹ * f (k i)),
    ← hsum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi' =>
    hstep i (Finset.mem_range.mp hi')).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical ContDiff NNReal
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

/-- With first = true the fixed vertex lies in the first chart and y varies.
With first = false the fixed vertex lies in the second chart and x varies. -/
def incidenceLine (first : Bool) (p : ℝ) (u : M.CutoffVertical) (s : ℝ) : ℝ :=
  if first then M.incidenceCutoff p s u
  else M.incidenceCutoff s p (M.cutoffU (M.cutoffXY s p u))

def incidenceLinePiece (first : Bool) (i j : ℕ) (z : ℝ × ℝ × M.CutoffVertical) : ℝ :=
  if first then M.cutoffPiece (2^d) i j (M.cutoffYX z.2.1 z.1 z.2.2)
  else M.cutoffPiece (2^d) j i (M.cutoffXY z.1 z.2.1 z.2.2)

omit [M.AxisLaws] in
theorem incidenceLine_cell (first : Bool) (u : M.CutoffVertical) {i j : ℕ}
    (hi : i < 2^d) (hj : j < 2^d) {p s : ℝ}
    (hp : p ∈ signCell (2^d) i) (hs : s ∈ signCell (2^d) j) :
    M.incidenceLine first p u s = M.incidenceLinePiece first i j (s,p,u) := by
  cases first
  · change M.incidenceCutoff s p (M.cutoffU (M.cutoffXY s p u)) = _
    rw [M.incidenceCutoff_cell hj hi hs hp,M.cutoffYX_U_XY]
    rfl
  · exact M.incidenceCutoff_cell hi hj hp hs u

theorem incidenceLinePiece_smooth (first : Bool) (i j : ℕ) :
    letI := M.finiteIndex
    ContDiff ℝ ∞ (M.incidenceLinePiece first i j) := by
  let := M.finiteIndex
  cases first
  · exact (M.cutoffPiece_split (2^d) j i).smooth.comp
      (z := fun z : ℝ × ℝ × M.CutoffVertical => M.cutoffXY z.1 z.2.1 z.2.2) M.smooth_cutoffXY
  · exact (M.cutoffPiece_split (2^d) i j).smooth.comp
      (z := fun z : ℝ × ℝ × M.CutoffVertical => M.cutoffYX z.2.1 z.1 z.2.2) M.smooth_cutoffYX

omit [M.AxisLaws] in
theorem incidenceLine_radius :
    letI := M.finiteIndex
    ∃ B : ℝ, 2 ≤ B ∧ ∀ first p u s, M.incidenceLine first p u s ≠ 0 →
      p ∈ Ico (0:ℝ) 1 ∧ ‖u‖ ≤ B := by
  let := M.finiteIndex
  obtain ⟨B,_,hB⟩ := M.cutoff_radius
  refine ⟨max 2 B,le_max_left _ _,?_⟩
  intro first p u s h
  cases first
  · change M.incidenceCutoff s p (M.cutoffU (M.cutoffXY s p u)) ≠ 0 at h
    have h₂ := (hB _ _ _ h).2
    rw [M.cutoffYX_U_XY,M.cutoffV_XY] at h₂
    exact ⟨(M.incidenceCutoff_support h).2.1,h₂.le.trans (le_max_right _ _)⟩
  · change M.incidenceCutoff p s u ≠ 0 at h
    exact ⟨(M.incidenceCutoff_support h).1, (M.incidenceCutoff_support h).2.2.trans (le_max_left _ _)⟩

set_option maxHeartbeats 650000 in
theorem incidenceLine_lipschitz :
    ∃ L ≥ (0:ℝ), ∀ (first : Bool) (p : ℝ) (u : M.CutoffVertical) (j : ℕ), j < 2^d →
      ∀ s ∈ signCell (2^d) j, ∀ r ∈ signCell (2^d) j,
        ‖M.incidenceLine first p u s - M.incidenceLine first p u r‖ ≤ L * ‖s-r‖ := by
  let := M.finiteIndex
  obtain ⟨B,hB,h⟩ := M.incidenceLine_radius
  let T := Bool × Fin (2^d) × Fin (2^d)
  let E := ℝ × ℝ × M.CutoffVertical
  have ht (k : T) := (M.incidenceLinePiece_smooth k.1 k.2.1 k.2.2).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:E) B) (isCompact_closedBall _ _)
  choose K hK using ht
  let L := Finset.univ.sup K
  refine ⟨L,L.property,?_⟩
  intro first p u j hj s hs r hr
  by_cases hpu : p ∈ Ico (0:ℝ) 1 ∧ ‖u‖ ≤ B
  · obtain ⟨hi,hp⟩ := signCellIndex_mem (by positivity : 0 < (2:ℕ)^d) hpu.1
    let k : T := (first,⟨_,hi⟩,⟨j,hj⟩)
    have hb (a : ℝ) (ha : a ∈ signCell (2^d) j) : (a,p,u) ∈ Metric.closedBall (0:E) B := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
      exact max_le ((signCell_norm_le hj ha).trans hB) (max_le ((signCell_norm_le hi hp).trans hB) hpu.2)
    have he := (hK k).dist_le_mul (s,p,u) (hb s hs) (r,p,u) (hb r hr)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,dist_eq_norm] at he
    rw [M.incidenceLine_cell first u hi hj hp hs,M.incidenceLine_cell first u hi hj hp hr]
    have hL : K k ≤ L := Finset.le_sup (f := K) (Finset.mem_univ k)
    exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (norm_nonneg _))
  · have hz (x : ℝ) : M.incidenceLine first p u x = 0 :=
      Classical.byContradiction fun hn => hpu (h first p u x hn)
    rw [hz,hz,sub_zero,norm_zero]
    exact mul_nonneg L.property (norm_nonneg _)

theorem incidenceLine_zero (first : Bool) (p : ℝ) (u : M.CutoffVertical) :
    IntervalIntegrable (M.incidenceLine first p u) volume 0 1 ∧
      (∫ s in (0:ℝ)..1, M.incidenceLine first p u s) = 0 := by
  cases first
  · exact M.cutoff_zero_x p u
  · exact M.cutoff_zero_y p u

theorem incidenceLine_means :
    ∃ L ≥ (0:ℝ), ∀ t : ℕ, 0 < t → 2^d ∣ t → ∀ first p u,
      ‖(t:ℝ)⁻¹ * ∑ i ∈ Finset.range t, M.incidenceLine first p u ((i:ℝ)/t)‖ ≤ L/t := by
  obtain ⟨L,hL,h⟩ := M.incidenceLine_lipschitz
  refine ⟨L,hL,?_⟩
  intro t ht hd first p u
  obtain ⟨hint,hzero⟩ := M.incidenceLine_zero first p u
  refine signCell_average_error ht _ hint hzero hL ?_
  intro i hi x hx
  obtain ⟨j,hj,hsub⟩ := signCell_nested (by positivity) ht hd hi
  have h₀ : horizontalKnot t i ∈ signCell t i := ⟨le_rfl,horizontalKnot_lt ht i⟩
  apply (h first p u j hj _ (hsub h₀) x (hsub hx)).trans
  have he : horizontalKnot t (i+1)-horizontalKnot t i = (t:ℝ)⁻¹ := by
    unfold horizontalKnot
    push_cast
    ring
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub hx.2.le le_rfl).trans_eq he) hL

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

/-- At zero vertical shift the anchor is g₀. In the application g₀ = Y_b X_a. -/
def incidenceBase (g g₀ : M.Point ℝ) (t : ℝ) := M.dilate t⁻¹ (g * g₀⁻¹)

def incidenceAtOrigin (g g₀ : M.Point ℝ) (t : ℝ) (ξ : M.CutoffVertical) :=
  M.incidenceBase g (M.dilate t (M.verticalRealCoordinates ξ).val * g₀) t

theorem incidenceAtOrigin_eq (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t) (ξ : M.CutoffVertical) :
    M.incidenceAtOrigin g g₀ t ξ =
      M.incidenceBase g g₀ t * (M.verticalRealCoordinates ξ).val⁻¹ := by
  unfold incidenceAtOrigin incidenceBase
  rw [mul_inv_rev,← mul_assoc]
  have hm (a b : M.Point ℝ) : M.dilate t⁻¹ (a*b) = M.dilate t⁻¹ a*M.dilate t⁻¹ b :=
    (M.dilationHom t⁻¹).map_mul a b
  have hi (a : M.Point ℝ) : M.dilate t⁻¹ a⁻¹ = (M.dilate t⁻¹ a)⁻¹ :=
    (M.dilationHom t⁻¹).map_inv a
  rw [hm,hi,M.dilate_comp,inv_mul_cancel₀ ht.ne',M.dilate_one]

theorem incidenceAtOrigin_horizontal (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t)
    (ξ : M.CutoffVertical) :
    (M.incidenceAtOrigin g g₀ t ξ).coord M.xIndex = (M.incidenceBase g g₀ t).coord M.xIndex ∧
    (M.incidenceAtOrigin g g₀ t ξ).coord M.yIndex = (M.incidenceBase g g₀ t).coord M.yIndex := by
  have he : M.horizontalHom (M.incidenceAtOrigin g g₀ t ξ) =
      M.horizontalHom (M.incidenceBase g g₀ t) := by
    rw [M.incidenceAtOrigin_eq g g₀ ht,map_mul,map_inv,
      show M.horizontalHom (M.verticalRealCoordinates ξ).val = 1 from
        (M.verticalRealCoordinates ξ).property,inv_one,mul_one]
  exact ⟨congrArg (fun z => z.toAdd.1) he,congrArg (fun z => z.toAdd.2) he⟩

theorem incidenceAtOrigin_vertical (first : Bool) (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t)
    (ξ : M.CutoffVertical) :
    M.verticalRealCoordinates.symm (M.historyVertical first (M.incidenceAtOrigin g g₀ t ξ)) =
      M.originTranslate (M.historyVertical first (M.incidenceBase g g₀ t)) ξ := by
  rw [M.incidenceAtOrigin_eq g g₀ ht,← Subgroup.coe_inv,M.historyVertical_mul]
  rfl

theorem incidenceAtOrigin_U (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t) (ξ : M.CutoffVertical) :
    M.cutoffU (M.incidenceAtOrigin g g₀ t ξ) =
      M.originTranslate (M.historyVertical true (M.incidenceBase g g₀ t)) ξ :=
  M.incidenceAtOrigin_vertical true g g₀ ht ξ

theorem incidenceAtOrigin_V (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t) (ξ : M.CutoffVertical) :
    M.cutoffV (M.incidenceAtOrigin g g₀ t ξ) =
      M.originTranslate (M.historyVertical false (M.incidenceBase g g₀ t)) ξ :=
  M.incidenceAtOrigin_vertical false g g₀ ht ξ

theorem originTranslate_volume (u : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    MeasurePreserving (M.originTranslate u) volume volume := by
  let := M.finiteIndex
  have h := M.originTranslate_preserves u
  rw [show Fintype.ofFinite M.verticalIndices = (inferInstance : Fintype M.verticalIndices) from
    Subsingleton.elim _ _] at h
  exact h

def originTranslationEquiv (u : M.Vertical (R := ℝ)) : M.CutoffVertical ≃ᵐ M.CutoffVertical where
  toFun := M.originTranslate u
  invFun := fun ξ => M.verticalTranslate u (-ξ)
  left_inv := by
    intro ξ
    simp only [verticalTranslate,originTranslate,M.verticalRealCoordinates_neg,
      Equiv.apply_symm_apply,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one,Equiv.symm_apply_apply]
  right_inv := by
    intro ξ
    simp only [verticalTranslate,originTranslate,M.verticalRealCoordinates_neg,
      Equiv.apply_symm_apply,mul_inv_rev,inv_inv,mul_inv_cancel_left,Equiv.symm_apply_apply]
  measurable_toFun := (M.originTranslate_volume u).measurable
  measurable_invFun := (M.verticalTranslate_preserves u).measurable.comp measurable_neg

theorem originTranslate_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : M.Vertical (R := ℝ)) (f : M.CutoffVertical → E) :
    letI := M.finiteIndex
    (∫ ξ, f (M.originTranslate u ξ)) = ∫ ξ, f ξ := by
  let := M.finiteIndex
  exact (M.originTranslate_volume u).integral_comp (M.originTranslationEquiv u).measurableEmbedding f

end GradedModel

end NilpotentActions
end

noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

theorem originTranslate_cube (B : ℕ) (u : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    (∫ ξ, (M.incidenceCube B).indicator (fun _ => (1:ℝ)) (M.originTranslate u ξ)) =
      volume.real (M.incidenceCube B) := by
  let := M.finiteIndex
  rw [M.originTranslate_integral]
  exact integral_indicator_one (M.incidenceCube_measurable B)

theorem originTranslate_windows (B : ℕ) (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t) :
    letI := M.finiteIndex
    (∫ ξ, (M.incidenceCube B).indicator (fun _ => (1:ℝ))
      (M.cutoffU (M.incidenceAtOrigin g g₀ t ξ))) = volume.real (M.incidenceCube B) ∧
    (∫ ξ, (M.incidenceCube B).indicator (fun _ => (1:ℝ))
      (M.cutoffV (M.incidenceAtOrigin g g₀ t ξ))) = volume.real (M.incidenceCube B) := by
  let := M.finiteIndex
  simp only [M.incidenceAtOrigin_U g g₀ ht,M.incidenceAtOrigin_V g g₀ ht,
    M.originTranslate_cube,and_self]

theorem measurable_originTranslate_row (x : ℝ) (u : M.Vertical (R := ℝ)) :
    Measurable (fun ξ => (x,M.originTranslate u ξ)) :=
  measurable_const.prodMk (M.originTranslate_volume u).measurable

theorem measurable_originTranslate_cell (x : ℝ) (u : M.Vertical (R := ℝ))
    {S : Set M.RealIncidenceRow} (hS : MeasurableSet S) :
    MeasurableSet {ξ | (x,M.originTranslate u ξ) ∈ S} :=
  hS.preimage (M.measurable_originTranslate_row x u)

theorem measurable_originTranslate_matrix {R Z K : Type*} [Countable R] [Countable Z]
    [MeasurableSpace K] (s : M.CutoffVertical → Finset R) (t : M.CutoffVertical → Finset Z)
    (x : R → ℝ) (y : Z → ℝ) (u : R → M.Vertical (R := ℝ)) (v : Z → M.Vertical (R := ℝ))
    {S T : Set M.RealIncidenceRow} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : ∀ ξ i, i ∈ s ξ ↔ (x i,M.originTranslate (u i) ξ) ∈ S)
    (ht : ∀ ξ j, j ∈ t ξ ↔ (y j,M.originTranslate (v j) ξ) ∈ T)
    (f : Finset R → Finset Z → M.CutoffVertical → K)
    (hf : ∀ r z, Measurable (f r z)) : Measurable (fun ξ => f (s ξ) (t ξ) ξ) := by
  refine measurable_of_finite_windows s t ?_ ?_ f hf
  · intro i
    simp only [hs]
    exact M.measurable_originTranslate_cell _ _ hS
  · intro j
    simp only [ht]
    exact M.measurable_originTranslate_cell _ _ hT

variable [M.AxisLaws]

theorem measurable_origin_cutoff (x y : ℝ) (u : M.Vertical (R := ℝ)) :
    Measurable (fun ξ => M.incidenceCutoff x y (M.originTranslate u ξ)) :=
  M.incidenceCutoff_measurable.comp (measurable_const.prodMk (M.measurable_originTranslate_row x u))

theorem origin_cutoff_integral (x y : ℝ) (u : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    (∫ ξ, M.incidenceCutoff x y (M.originTranslate u ξ)) =
      realDyadicSign d x * realDyadicSign 1 y := by
  let := M.finiteIndex
  rw [M.originTranslate_integral u (M.incidenceCutoff x y),M.cutoff_vertical]

theorem origin_cutoff_absolute {B : ℕ} (hB : M.IsIncidenceRadius B)
    {C : ℝ} (hw : ∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ C)
    (x y : ℝ) (u : M.Vertical (R := ℝ)) :
    letI := M.finiteIndex
    Integrable (fun ξ => M.incidenceCutoff x y (M.originTranslate u ξ)) ∧
    (∫ ξ, ‖M.incidenceCutoff x y (M.originTranslate u ξ)‖) ≤ C * volume.real (M.incidenceCube B) := by
  let := M.finiteIndex
  let D : M.CutoffVertical → ℝ := (M.incidenceCube B).indicator (fun _ => C)
  have hD : Integrable D volume :=
    (integrableOn_const (M.incidenceCube_volume_pos hB.1).2.ne).integrable_indicator
      (M.incidenceCube_measurable B)
  have hD' := (M.originTranslate_volume u).integrable_comp_of_integrable hD
  let F (ξ : M.CutoffVertical) := M.incidenceCutoff x y (M.originTranslate u ξ)
  have he (ξ) : ‖F ξ‖ ≤ (D ∘ M.originTranslate u) ξ := by
    change ‖M.incidenceCutoff x y (M.originTranslate u ξ)‖ ≤ D (M.originTranslate u ξ)
    by_cases h : M.originTranslate u ξ ∈ M.incidenceCube B
    · rw [show D _ = C from indicator_of_mem h _]
      exact hw _ _ _
    · have hz : M.incidenceCutoff x y (M.originTranslate u ξ) = 0 :=
        Classical.byContradiction fun hn => h (hB.2 _ _ _ hn).1.2
      simp [hz,D,h]
  have hF : Integrable F volume :=
    hD'.mono' (M.measurable_origin_cutoff x y u).aestronglyMeasurable (Eventually.of_forall he)
  refine ⟨hF,(integral_mono hF.norm hD' he).trans_eq ?_⟩
  change (∫ ξ, D (M.originTranslate u ξ)) = C * volume.real (M.incidenceCube B)
  rw [M.originTranslate_integral u D]
  unfold D
  rw [integral_indicator_const C (M.incidenceCube_measurable B),smul_eq_mul,mul_comm]

def physicalOriginWeight (g g₀ : M.Point ℝ) (t : ℝ) (ξ : M.CutoffVertical) : ℝ :=
  let p := M.incidenceAtOrigin g g₀ t ξ
  M.incidenceCutoff (p.coord M.xIndex) (p.coord M.yIndex) (M.cutoffU p)

omit [M.AxisLaws] in
theorem physicalOriginWeight_eq (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t) :
    let p := M.incidenceBase g g₀ t
    M.physicalOriginWeight g g₀ t = fun ξ =>
      M.incidenceCutoff (p.coord M.xIndex) (p.coord M.yIndex)
        (M.originTranslate (M.historyVertical true p) ξ) := by
  intro p
  funext ξ
  obtain ⟨hx,hy⟩ := M.incidenceAtOrigin_horizontal g g₀ ht ξ
  simp only [physicalOriginWeight,hx,hy,M.incidenceAtOrigin_U g g₀ ht,p]

theorem origin_integral (g g₀ : M.Point ℝ) {t : ℝ} (ht : 0 < t) :
    letI := M.finiteIndex
    let p := M.incidenceBase g g₀ t
    (∫ ξ, M.physicalOriginWeight g g₀ t ξ) =
      realDyadicSign d (p.coord M.xIndex) * realDyadicSign 1 (p.coord M.yIndex) := by
  let := M.finiteIndex
  rw [M.physicalOriginWeight_eq g g₀ ht]
  exact M.origin_cutoff_integral _ _ _

theorem origin_integral_sample (g g₀ : M.Point ℝ) {t i j : ℕ} (ht : 0 < t)
    (hi : i < t) (hj : j < t)
    (hx : (M.incidenceBase g g₀ t).coord M.xIndex = (i:ℝ)/t)
    (hy : (M.incidenceBase g g₀ t).coord M.yIndex = (j:ℝ)/t) :
    letI := M.finiteIndex
    (∫ ξ, (M.physicalOriginWeight g g₀ t ξ : ℂ)) = sign d t i * sign 1 t j := by
  let := M.finiteIndex
  have ht' : 0 < (t:ℝ) := by positivity
  rw [integral_complex_ofReal,M.origin_integral g g₀ ht',hx,hy,Complex.ofReal_mul,
    realDyadicSign_sample ht hi,realDyadicSign_sample ht hj]

theorem origin_integral_bound {B : ℕ} (hB : M.IsIncidenceRadius B) :
    letI := M.finiteIndex
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x y u, ‖M.incidenceCutoff x y u‖ ≤ C) ∧
      ∀ (g g₀ : M.Point ℝ) (t : ℝ), 0 < t →
        Measurable (M.physicalOriginWeight g g₀ t) ∧ Integrable (M.physicalOriginWeight g g₀ t) ∧
        (∫ ξ, ‖M.physicalOriginWeight g g₀ t ξ‖) ≤ C * volume.real (M.incidenceCube B) := by
  let := M.finiteIndex
  obtain ⟨C,hC,hw⟩ := M.incidenceCutoff_bounded
  refine ⟨C,hC,hw,?_⟩
  intro g g₀ t ht
  rw [M.physicalOriginWeight_eq g g₀ ht]
  exact ⟨M.measurable_origin_cutoff _ _ _,M.origin_cutoff_absolute hB hw _ _ _⟩

/-- Choose g₀ = Y_b X_a for a physical window. The row u is the integral first
vertical coordinate relative to that anchor, before shifting the origin. -/
theorem origin_integral_lattice (g₀ : M.Point ℤ) (u : M.Vertical (R := ℤ))
    {t i j : ℕ} (ht : 0 < t) (hi : i < t) (hj : j < t) :
    letI := M.finiteIndex
    (∫ ξ, (M.physicalOriginWeight
      (M.latticeReal (M.rowYX (((i:ℤ),(j:ℤ)),u) * g₀)) (M.latticeReal g₀) t ξ : ℂ)) =
      sign d t i * sign 1 t j := by
  let := M.finiteIndex
  let U := M.verticalCoefficientHom (Int.castRingHom ℝ) u
  have h := M.rowYX.symm_apply_apply (((i:ℝ),(j:ℝ)),U)
  have hx : (M.rowYX (((i:ℝ),(j:ℝ)),U)).coord M.xIndex = (i:ℝ) :=
    congrArg (fun p => p.1.1) h
  have hy : (M.rowYX (((i:ℝ),(j:ℝ)),U)).coord M.yIndex = (j:ℝ) :=
    congrArg (fun p => p.1.2) h
  dsimp only [U] at hx hy
  rw [M.latticeReal_mul,M.rowYX_latticeReal,Int.cast_natCast,Int.cast_natCast]
  apply M.origin_integral_sample _ _ ht hi hj
  · simp only [incidenceBase,mul_inv_cancel_right,dilate,M.xWeight,pow_one,hx,div_eq_inv_mul]
  · simp only [incidenceBase,mul_inv_cancel_right,dilate,M.yWeight,pow_one,hy,div_eq_inv_mul]

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def testAnchor (a : Origins) : M.Point ℤ := M.yAxis a.2.1 * M.xAxis a.1

def localRowVertical (first : Bool) (a : Origins) (r : M.IncidenceRow) : M.Vertical (R := ℤ) :=
  if first then (M.recenterRowsX (M.testAnchor a) r).2
  else (M.recenterRowsY (M.testAnchor a) r).2

def scaledRowVertical (first : Bool) (a : Origins) (t : ℕ) (r : M.IncidenceRow) :
    M.Vertical (R := ℝ) :=
  M.verticalDilation (t:ℝ)⁻¹
    (M.verticalCoefficientHom (Int.castRingHom ℝ) (M.localRowVertical first a r))

def windowVertical (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (r : M.IncidenceRow) : M.CutoffVertical :=
  M.originTranslate (M.scaledRowVertical first a t r) ξ

omit [M.AxisLaws] in
theorem testAnchor_horizontal (a : Origins) :
    (M.horizontalHom (M.testAnchor a)).toAdd = (a.1,a.2.1) := by
  simp [testAnchor,map_mul]

omit [M.AxisLaws] in
theorem edge_switch_integer (x y : ℤ) (u : M.Vertical (R := ℤ)) :
    M.rowXY ((x,y),M.verticalShift (x,y) u) = M.rowYX ((x,y),u) := by
  change M.xAxis x * M.yAxis y * (M.rowSwitchFactor (x,y) * u).val =
    M.yAxis y * M.xAxis x * u.val
  rw [Subgroup.coe_mul,M.rowSwitchFactor_val,← mul_assoc,mul_inv_cancel_left]

theorem localRowVertical_switch (a : Origins) (i j : ℕ) (u : M.Vertical (R := ℤ)) :
    let x := a.1 + i
    let y := a.2.1 + j
    M.localRowVertical false a (y,M.verticalShift (x,y) u) =
      M.verticalShift ((i:ℤ),(j:ℤ)) (M.localRowVertical true a (x,u)) := by
  intro x y
  have h₁ := M.rowYX_recenter (M.testAnchor a) x y u
  have h₂ := M.rowXY_recenter (M.testAnchor a) x y (M.verticalShift (x,y) u)
  rw [M.edge_switch_integer] at h₂
  have he := h₁.trans h₂.symm
  have hx : x-a.1 = i := add_sub_cancel_left _ _
  have hy : y-a.2.1 = j := add_sub_cancel_left _ _
  rw [M.testAnchor_horizontal,hx,hy] at he
  have h := M.row_switch_eq_verticalShift ((i:ℤ),(j:ℤ))
    (M.recenterRowsX (M.testAnchor a) (x,u)).2
  rw [he,Equiv.symm_apply_apply] at h
  exact h

theorem scaledRowVertical_switch (a : Origins) (t i j : ℕ) (u : M.Vertical (R := ℤ)) :
    let x := a.1+i
    let y := a.2.1+j
    M.scaledRowVertical false a t (y,M.verticalShift (x,y) u) =
      M.rowSwitchFactor ((i:ℝ)/t,(j:ℝ)/t) * M.scaledRowVertical true a t (x,u) := by
  intro x y
  unfold scaledRowVertical
  rw [M.localRowVertical_switch a i j u,M.verticalShift_latticeReal]
  apply Subtype.ext
  let z := M.verticalCoefficientHom (Int.castRingHom ℝ) (M.localRowVertical true a (x,u))
  change M.dilate (t:ℝ)⁻¹ ((M.rowSwitchFactor (((i:ℤ):ℝ),((j:ℤ):ℝ))).val * z.val) =
    (M.rowSwitchFactor ((i:ℝ)/t,(j:ℝ)/t)).val * M.dilate (t:ℝ)⁻¹ z.val
  rw [M.dilate_mul_point,M.rowSwitchFactor_scaled]
  simp only [Int.cast_natCast,div_eq_inv_mul]

theorem windowVertical_switch (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (i j : ℕ) (u : M.Vertical (R := ℤ)) :
    let x := a.1+i
    let y := a.2.1+j
    M.windowVertical false a t ξ (y,M.verticalShift (x,y) u) =
      M.cutoffV (M.cutoffYX ((i:ℝ)/t) ((j:ℝ)/t) (M.windowVertical true a t ξ (x,u))) := by
  intro x y
  apply M.verticalRealCoordinates.injective
  rw [M.cutoffV_switch]
  unfold windowVertical originTranslate
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,M.scaledRowVertical_switch a t i j u,mul_assoc]

omit [M.AxisLaws] in
theorem windowVertical_measure (first : Bool) (a : Origins) (t : ℕ) (r : M.IncidenceRow) :
    letI := M.finiteIndex
    MeasurePreserving (fun ξ => M.windowVertical first a t ξ r) volume volume :=
  M.originTranslate_volume _

omit [M.AxisLaws] in
theorem windowVertical_cube (B : ℕ) (first : Bool) (a : Origins) (t : ℕ) (r : M.IncidenceRow) :
    letI := M.finiteIndex
    (∫ ξ, (M.incidenceCube B).indicator (fun _ => (1:ℝ)) (M.windowVertical first a t ξ r)) =
      volume.real (M.incidenceCube B) :=
  M.originTranslate_cube _ _

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
namespace NilpotentActions

def windowStart (first : Bool) (a : Origins) := if first then a.1 else a.2.1

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

abbrev SampleVertical := M.Vertical (R := ℤ)
abbrev SampleKernel := Kernel M.SampleVertical

def incidenceCubeMass (B : ℕ) : ℝ :=
  letI := M.finiteIndex
  volume.real (M.incidenceCube B)

omit [M.AxisLaws] [M.ProductLaws] in
theorem incidenceCubeMass_pos {B : ℕ} (hB : 0 < B) : 0 < M.incidenceCubeMass B := by
  let := M.finiteIndex
  obtain ⟨h₀,h₁⟩ := M.incidenceCube_volume_pos hB
  exact ENNReal.toReal_pos h₀.ne' h₁.ne

def windowRowWeight (B t : ℕ) : ℝ := (M.incidenceCubeMass B * (t:ℝ)^M.rowDimension)⁻¹

omit [M.AxisLaws] [M.ProductLaws] in
theorem windowRowWeight_nonneg (B t : ℕ) : 0 ≤ M.windowRowWeight B t := by
  have h : 0 ≤ M.incidenceCubeMass B := ENNReal.toReal_nonneg
  unfold windowRowWeight
  positivity

omit [M.AxisLaws] [M.ProductLaws] in
theorem windowRowWeight_mul (B t : ℕ) :
    M.windowRowWeight B t * (t:ℝ)⁻¹ = (M.incidenceCubeMass B * (t:ℝ)^M.homogeneousDimension)⁻¹ := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  rw [windowRowWeight,← mul_inv,mul_assoc,← pow_succ,
    show M.rowDimension+1 = M.homogeneousDimension from Nat.sub_add_cancel hq]

/-- Inactive rows keep their labels and have zero entries. The ambient row weight
is independent of the finite set of physical labels used in the calculation. -/
def windowKernelValue (first : Bool) (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (F : M.SampleKernel) (i : ℕ) (u : M.SampleVertical) (l : ℕ) : ℂ :=
  let x := windowStart first a + i
  if M.windowVertical first a t ξ (x,u) ∈ M.incidenceCube B then F x (a.2.2+l) u else 0

def windowKernelMatrix (first : Bool) (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (F : M.SampleKernel) (V : Finset M.SampleVertical) : Matrix (Fin t × V) (Fin t) ℂ :=
  Matrix.of fun p l => M.windowKernelValue first B a t ξ F p.1 p.2.val l

def windowMatrix (first : Bool) (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (F : M.SampleKernel) (V : Finset M.SampleVertical) : Matrix (Fin t × V) (Fin t) ℂ :=
  weightedKernelMatrix (fun _ => M.windowRowWeight B t) (fun _ => (t:ℝ)⁻¹)
    (M.windowKernelMatrix first B a t ξ F V)

def windowEdgeWeight (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (i j : ℕ) (u : M.SampleVertical) : ℝ :=
  M.incidenceCutoff ((i:ℝ)/t) ((j:ℝ)/t) (M.windowVertical true a t ξ (a.1+i,u))

def windowEntries (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (H : M.SampleKernel)
    (V : Finset M.SampleVertical) : Matrix (Fin t × V) (Fin t × M.geometry.incidenceOutputWindow V t a) ℂ :=
  finiteIncidenceEntries (M.geometry.incidenceWindowMap V t a) t
    (fun i j u => H (a.1+i.val) (a.2.1+j.val) u.val * M.windowEdgeWeight a t ξ i j u.val)

def windowTrace (B : ℕ) (a : Origins) (t : ℕ) (V : Finset M.SampleVertical)
    (P H S : M.SampleKernel) (ξ : M.CutoffVertical) : ℂ :=
  Matrix.trace ((M.windowMatrix true B a t ξ P V)ᴴ *
    (M.windowEntries a t ξ H V *
      M.windowMatrix false B a t ξ S (M.geometry.incidenceOutputWindow V t a)) *
    diagonal (fun l : Fin t => sign 1 t l.val))

def windowSummand (a : Origins) (t : ℕ) (P H S : M.SampleKernel)
    (i j l : ℕ) (u : M.SampleVertical) : ℂ :=
  let x := a.1+i
  let y := a.2.1+j
  let z := a.2.2+l
  star (P x z u) * H x y u * S y z (M.geometry.shift x y u) * sign 1 t l

theorem windowKernel_drop {B : ℕ} (hB : M.IsIncidenceRadius B)
    (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (P H S : M.SampleKernel)
    (i j l : ℕ) (u : M.SampleVertical) :
    star (M.windowKernelValue true B a t ξ P i u l) *
      (H (a.1+i) (a.2.1+j) u * M.windowEdgeWeight a t ξ i j u) *
      M.windowKernelValue false B a t ξ S j (M.geometry.shift (a.1+i) (a.2.1+j) u) l * sign 1 t l =
        M.windowSummand a t P H S i j l u * M.windowEdgeWeight a t ξ i j u := by
  by_cases h : M.windowEdgeWeight a t ξ i j u = 0
  · simp [h]
  · unfold windowEdgeWeight at h
    obtain ⟨h₁,h₂⟩ := hB.2 _ _ _ h
    have hx := h₁.2
    have hy := h₂.2
    rw [← M.windowVertical_switch a t ξ i j u] at hy
    simp only [windowKernelValue,windowStart,ite_true,Bool.false_eq_true,ite_false,
      geometry,ite_eq_left hx,ite_eq_left hy,windowSummand]
    ring

theorem window_trace_expand {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins) (t : ℕ)
    (V : Finset M.SampleVertical) (P H S : M.SampleKernel) (ξ : M.CutoffVertical) :
    M.windowTrace B a t V P H S ξ =
      ((M.incidenceCubeMass B * (t:ℝ)^M.homogeneousDimension : ℝ) : ℂ)⁻¹ / (t:ℂ) *
      ∑ i ∈ range t, ∑ j ∈ range t, ∑ l ∈ range t, ∑ u ∈ V,
        M.windowSummand a t P H S i j l u * M.windowEdgeWeight a t ξ i j u := by
  let J (i j : Fin t) (u : V) := H (a.1+i.val) (a.2.1+j.val) u.val *
    (M.windowEdgeWeight a t ξ i j u.val : ℂ)
  refine (traceForm (M.geometry.incidenceWindowMap V t a)
    (M.windowRowWeight_nonneg B t) (by positivity : 0 ≤ (t:ℝ)⁻¹) t
    (M.windowKernelMatrix true B a t ξ P V) J
    (M.windowKernelMatrix false B a t ξ S (M.geometry.incidenceOutputWindow V t a))
    (fun l : Fin t => sign 1 t l)).trans ?_
  rw [M.windowRowWeight_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  congr 1
  simp only [windowKernelMatrix,Matrix.of_apply,J,Geometry.incidenceWindowMap,M.windowKernel_drop hB]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach V (fun u => M.windowSummand a t P H S i j l u *
    (M.windowEdgeWeight a t ξ i j u : ℂ))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 650000 in
/-- At the origin δ_t(ξ)Y_b X_a the integral first row has the normalized
horizontal offsets i/t, j/t. Its U coordinate is the one used in the matrix. -/
theorem incidenceAtOrigin_window (a : Origins) {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical)
    (i j : ℕ) (u : M.SampleVertical) :
    M.incidenceAtOrigin (M.latticeReal (M.rowYX ((a.1+i,a.2.1+j),u)))
      (M.latticeReal (M.testAnchor a)) t ξ =
      M.cutoffYX ((i:ℝ)/t) ((j:ℝ)/t) (M.windowVertical true a t ξ (a.1+i,u)) := by
  let g := M.testAnchor a
  let z := M.localRowVertical true a (a.1+i,u)
  have hr : M.rowYX ((a.1+i,a.2.1+j),u) * g⁻¹ = M.rowYX (((i:ℤ),(j:ℤ)),z) := by
    have h := M.rowYX_recenter (M.testAnchor a) (a.1+i) (a.2.1+j) u
    rw [M.testAnchor_horizontal,add_sub_cancel_left,add_sub_cancel_left] at h
    exact h.symm
  have hinv : M.latticeReal g⁻¹ = (M.latticeReal g)⁻¹ :=
    (M.coefficientHom (Int.castRingHom ℝ)).map_inv g
  have h : M.incidenceBase (M.latticeReal (M.rowYX ((a.1+i,a.2.1+j),u))) (M.latticeReal g) t =
      M.yAxis ((j:ℝ)/t) * M.xAxis ((i:ℝ)/t) * (M.scaledRowVertical true a t (a.1+i,u)).val := by
    rw [incidenceBase,← hinv,← M.latticeReal_mul,hr,M.rowYX_latticeReal,
      Int.cast_natCast,Int.cast_natCast]
    let v := M.verticalCoefficientHom (Int.castRingHom ℝ) z
    change M.dilate (t:ℝ)⁻¹ (M.yAxis (j:ℝ)*M.xAxis (i:ℝ)*v.val) =
      M.yAxis ((j:ℝ)/t)*M.xAxis ((i:ℝ)/t)*M.dilate (t:ℝ)⁻¹ v.val
    rw [M.dilate_mul_point,M.dilate_mul_point,M.dilate_coordinateAxis _ _ _ M.yWeight,
      M.dilate_coordinateAxis _ _ _ M.xWeight,div_eq_inv_mul,div_eq_inv_mul]
  rw [M.incidenceAtOrigin_eq _ _ (by positivity : (0:ℝ) < t),h]
  rw [M.cutoffYX_eq,windowVertical,originTranslate,Equiv.apply_symm_apply,Subgroup.coe_mul,
    Subgroup.coe_inv]
  simp only [mul_assoc]

theorem windowEdgeWeight_physical (a : Origins) {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical)
    (i j : ℕ) (u : M.SampleVertical) :
    M.windowEdgeWeight a t ξ i j u =
      M.physicalOriginWeight (M.latticeReal (M.rowYX ((a.1+i,a.2.1+j),u)))
        (M.latticeReal (M.testAnchor a)) t ξ := by
  simp only [windowEdgeWeight,physicalOriginWeight,M.incidenceAtOrigin_window a ht,
    M.cutoffYX_x,M.cutoffYX_y,M.cutoffU_YX]

def restrictedEdgeWeight (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (i j : ℕ) (u : M.SampleVertical) : ℝ :=
  let x := a.1+i
  let y := a.2.1+j
  if M.windowVertical true a t ξ (x,u) ∈ M.incidenceCube B ∧
      M.windowVertical false a t ξ (y,M.verticalShift (x,y) u) ∈ M.incidenceCube B
  then M.windowEdgeWeight a t ξ i j u else 0

theorem restrictedEdgeWeight_eq {B : ℕ} (hB : M.IsIncidenceRadius B)
    (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (i j : ℕ) (u : M.SampleVertical) :
    M.restrictedEdgeWeight B a t ξ i j u = M.windowEdgeWeight a t ξ i j u := by
  by_cases h : M.windowEdgeWeight a t ξ i j u = 0
  · simp [restrictedEdgeWeight,h]
  · unfold windowEdgeWeight at h
    obtain ⟨hx,hy⟩ := hB.2 _ _ _ h
    simp only [restrictedEdgeWeight,M.windowVertical_switch,hx.2,hy.2,and_self,ite_true]

theorem restrictedEdgeWeight_inverse {B : ℕ} (hB : M.IsIncidenceRadius B)
    (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (i j : ℕ) (v : M.SampleVertical) :
    M.restrictedEdgeWeight B a t ξ i j ((M.verticalShift (a.1+i,a.2.1+j)).symm v) =
      M.incidenceLine false ((j:ℝ)/t) (M.windowVertical false a t ξ (a.2.1+j,v)) ((i:ℝ)/t) := by
  let u := (M.verticalShift (a.1+i,a.2.1+j)).symm v
  have he := M.windowVertical_switch a t ξ i j u
  dsimp only [u] at he
  rw [Equiv.apply_symm_apply] at he
  rw [M.restrictedEdgeWeight_eq hB,he]
  simp only [incidenceLine,Bool.false_eq_true,ite_false,M.cutoffXY_V_YX,M.cutoffU_YX,windowEdgeWeight]

def sampleOnes (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (i : ℕ) (u : M.SampleVertical) : ℝ :=
  (t:ℝ)⁻¹ * ∑ j ∈ range t, M.restrictedEdgeWeight B a t ξ i j u

def sampleAdjointOnes (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (j : ℕ) (v : M.SampleVertical) : ℝ :=
  (t:ℝ)⁻¹ * ∑ i ∈ range t,
    M.restrictedEdgeWeight B a t ξ i j ((M.verticalShift (a.1+i,a.2.1+j)).symm v)

/-- The two rows can be chosen independently, so this also controls the sum of
the two suprema. The same C works for all origins and all admissible windows. -/
theorem sampled_means :
    ∃ C ≥ (0:ℝ), ∀ {B}, M.IsIncidenceRadius B → ∀ a : Origins,
      ∀ t : ℕ, 0 < t → 2^d ∣ t → ∀ ξ i j u v,
        ‖M.sampleOnes B a t ξ i u‖ + ‖M.sampleAdjointOnes B a t ξ j v‖ ≤ C/t := by
  obtain ⟨L,hL,h⟩ := M.incidenceLine_means
  refine ⟨L+L,add_nonneg hL hL,?_⟩
  intro B hB a t ht hd ξ i j u v
  unfold sampleOnes sampleAdjointOnes
  simp only [M.restrictedEdgeWeight_inverse hB]
  simp only [M.restrictedEdgeWeight_eq hB,add_div]
  exact add_le_add
    (h t ht hd true ((i:ℝ)/t) (M.windowVertical true a t ξ (a.1+i,u)))
    (h t ht hd false ((j:ℝ)/t) (M.windowVertical false a t ξ (a.2.1+j,v)))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions

section Origins

variable {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}

/-- A finite sum over windows will use integrability together with each computed value. -/
def OriginIntegral (μ : Measure Ω) (f : Ω → 𝕜) (z : 𝕜) : Prop :=
  Integrable f μ ∧ (∫ ω, f ω ∂μ) = z

theorem OriginIntegral.const_mul {f : Ω → 𝕜} {z : 𝕜} (hf : OriginIntegral μ f z) (c : 𝕜) :
    OriginIntegral μ (fun ω => c * f ω) (c*z) :=
  ⟨hf.1.const_mul c,by rw [integral_const_mul,hf.2]⟩

theorem OriginIntegral.sum {ι : Type*} {s : Finset ι} {f : ι → Ω → 𝕜} {z : ι → 𝕜}
    (h : ∀ i ∈ s, OriginIntegral μ (f i) (z i)) :
    OriginIntegral μ (fun ω => ∑ i ∈ s, f i ω) (∑ i ∈ s, z i) :=
  ⟨integrable_finsetSum _ fun i hi => (h i hi).1,by
    rw [integral_finsetSum _ fun i hi => (h i hi).1]
    exact sum_congr rfl fun i hi => (h i hi).2⟩

end Origins

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

theorem windowEdgeWeight_integral {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    {t i j : ℕ} (ht : 0 < t) (hi : i < t) (hj : j < t) (u : M.SampleVertical) :
    letI := M.finiteIndex
    OriginIntegral volume (fun ξ => (M.windowEdgeWeight a t ξ i j u : ℂ))
      (sign d t i * sign 1 t j) := by
  let := M.finiteIndex
  let v := M.scaledRowVertical true a t (a.1+i,u)
  obtain ⟨C,_,hw⟩ := M.incidenceCutoff_bounded
  have h := M.origin_cutoff_absolute hB hw ((i:ℝ)/t) ((j:ℝ)/t) v
  refine ⟨h.1.ofReal,?_⟩
  change (∫ ξ, (M.incidenceCutoff ((i:ℝ)/t) ((j:ℝ)/t) (M.originTranslate v ξ) : ℂ)) = _
  rw [integral_complex_ofReal,M.origin_cutoff_integral,Complex.ofReal_mul,
    realDyadicSign_sample ht hi,realDyadicSign_sample ht hj]

theorem windowSummand_integral {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    {t : ℕ} (ht : 0 < t) (V : Finset M.SampleVertical) (P H S : M.SampleKernel) :
    letI := M.finiteIndex
    OriginIntegral volume
      (fun ξ => ∑ i ∈ range t, ∑ j ∈ range t, ∑ l ∈ range t, ∑ u ∈ V,
        M.windowSummand a t P H S i j l u * M.windowEdgeWeight a t ξ i j u)
      (∑ i ∈ range t, ∑ j ∈ range t, ∑ l ∈ range t, ∑ u ∈ V,
        M.windowSummand a t P H S i j l u * (sign d t i * sign 1 t j)) := by
  let := M.finiteIndex
  refine OriginIntegral.sum fun i hi => OriginIntegral.sum fun j hj =>
    OriginIntegral.sum fun l _ => OriginIntegral.sum fun u _ => ?_
  exact (M.windowEdgeWeight_integral hB a ht (mem_range.mp hi) (mem_range.mp hj) u).const_mul _

theorem origin_trace_integrable {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    {t : ℕ} (ht : 0 < t) (V : Finset M.SampleVertical) (P H S : M.SampleKernel) :
    letI := M.finiteIndex
    Integrable (M.windowTrace B a t V P H S) volume := by
  let := M.finiteIndex
  rw [funext (M.window_trace_expand hB a t V P H S)]
  exact (M.windowSummand_integral hB a ht V P H S).1.const_mul _

set_option maxHeartbeats 900000 in
/-- The finite vertical set V may be any set containing the first kernel's support. -/
theorem origin_trace {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    {t : ℕ} (ht : 0 < t) (V : Finset M.SampleVertical) (P H S : M.SampleKernel) :
    letI := M.finiteIndex
    wideForm M.geometry V t a P H S =
      ((M.incidenceCubeMass B * (t:ℝ)^M.homogeneousDimension : ℝ) : ℂ) *
      ∫ ξ, M.windowTrace B a t V P H S ξ := by
  let := M.finiteIndex
  have ht' : 0 < (t:ℝ) := by positivity
  have hc := M.incidenceCubeMass_pos hB.1
  have hm : ((M.incidenceCubeMass B * (t:ℝ)^M.homogeneousDimension : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [M.window_trace_expand hB]
  rw [integral_const_mul,(M.windowSummand_integral hB a ht V P H S).2,← mul_assoc,
    div_eq_mul_inv,← mul_assoc,mul_inv_cancel₀ hm,one_mul]
  unfold wideForm form
  apply congrArg ((t:ℂ)⁻¹ * ·)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun u _ => ?_
  simp only [windowSummand,geometry]
  ring

set_option maxHeartbeats 800000 in
theorem origin_trace_form {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    {t : ℕ} (ht : 0 < t) (D : ℕ) (P H S : M.SampleKernel) :
    letI := M.finiteIndex
    form M.geometry D t a P H S =
      ((M.incidenceCubeMass B * (t:ℝ)^M.homogeneousDimension : ℝ) : ℂ) *
      ∫ ξ, M.windowTrace B a t (M.integerVerticalBox D) P H S ξ :=
  M.origin_trace hB a ht (M.integerVerticalBox D) P H S

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions

theorem windowIndex_eq (γ : ℤ) {t : ℕ} (ht : 0 < t) (b c : ℤ) (i j : Fin t)
    (h : γ+b*t+i.val = γ+c*t+j.val) : b = c := by
  have h' : 0 < (t:ℤ) := by positivity
  let p (b : ℤ) (i : Fin t) : ℤ × Set.Ico (0 : ℤ) t :=
    (b,⟨(i.val:ℤ),by exact_mod_cast Nat.zero_le _,by exact_mod_cast i.isLt⟩)
  have he : (gridAddress γ t h').symm (p b i) = (gridAddress γ t h').symm (p c j) := h
  exact congrArg Prod.fst ((gridAddress γ t h').symm.injective he)

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

def windowEmbedding (first : Bool) (a : Origins) (t : ℕ) (V : Finset M.SampleVertical) :
    ((Fin t × V) × Fin t) ↪ ℤ × ℤ × M.SampleVertical where
  toFun p := (windowStart first a+p.1.1.val,a.2.2+p.2.val,p.1.2.val)
  inj' := by
    rintro ⟨⟨i,u⟩,l⟩ ⟨⟨j,v⟩,m⟩ h
    simp only [Prod.mk.injEq,add_right_inj,Int.natCast_inj] at h
    exact Prod.ext (Prod.ext (Fin.ext h.1) (Subtype.ext h.2.2)) (Fin.ext h.2.1)

def physicalWindow (first : Bool) (a : Origins) (t : ℕ) (V : Finset M.SampleVertical) :
    Finset (ℤ × ℤ × M.SampleVertical) :=
  univ.map (M.windowEmbedding first a t V)

def physicalWindowEnergy (F : M.SampleKernel) (W : Finset (ℤ × ℤ × M.SampleVertical)) :=
  ∑ p ∈ W, ‖F p.1 p.2.1 p.2.2‖^2

omit [M.AxisLaws] in
theorem windowMask_integral {B : ℕ} (hB : 0 < B) (first : Bool) (a : Origins) (t : ℕ)
    (r : M.IncidenceRow) :
    letI := M.finiteIndex
    OriginIntegral volume (fun ξ =>
      (M.incidenceCube B).indicator (fun _ => (1:ℝ)) (M.windowVertical first a t ξ r))
      (M.incidenceCubeMass B) := by
  let := M.finiteIndex
  have hD : Integrable ((M.incidenceCube B).indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (M.incidenceCube_volume_pos hB).2.ne).integrable_indicator
      (M.incidenceCube_measurable B)
  exact ⟨(M.windowVertical_measure first a t r).integrable_comp_of_integrable hD,
    M.windowVertical_cube B first a t r⟩

theorem windowEntry_integral {B : ℕ} (hB : 0 < B) (first : Bool) (a : Origins)
    (t : ℕ) (F : M.SampleKernel) (i l : ℕ) (u : M.SampleVertical) :
    letI := M.finiteIndex
    OriginIntegral volume
      (fun ξ => M.windowRowWeight B t * (t:ℝ)⁻¹ * ‖M.windowKernelValue first B a t ξ F i u l‖^2)
      (((t:ℝ)^M.homogeneousDimension)⁻¹ * ‖F (windowStart first a+i) (a.2.2+l) u‖^2) := by
  let := M.finiteIndex
  let x := windowStart first a+i
  let C := M.windowRowWeight B t * (t:ℝ)⁻¹ * ‖F x (a.2.2+l) u‖^2
  have h := (M.windowMask_integral hB first a t (x,u)).const_mul C
  have he : C * M.incidenceCubeMass B =
      ((t:ℝ)^M.homogeneousDimension)⁻¹ * ‖F x (a.2.2+l) u‖^2 := by
    have hC := M.incidenceCubeMass_pos hB
    unfold C
    rw [M.windowRowWeight_mul,mul_inv]
    field_simp
  rw [he] at h
  have hf (ξ : M.CutoffVertical) :
      M.windowRowWeight B t * (t:ℝ)⁻¹ * ‖M.windowKernelValue first B a t ξ F i u l‖^2 =
        C * (M.incidenceCube B).indicator (fun _ => (1:ℝ)) (M.windowVertical first a t ξ (x,u)) := by
    by_cases hm : M.windowVertical first a t ξ (x,u) ∈ M.incidenceCube B
    · rw [Set.indicator_of_mem hm,mul_one]
      change M.windowRowWeight B t * (t:ℝ)⁻¹ *
        ‖if M.windowVertical first a t ξ (x,u) ∈ M.incidenceCube B then F x (a.2.2+l) u else 0‖^2 = C
      rw [ite_eq_left hm]
    · rw [Set.indicator_of_notMem hm,mul_zero]
      change M.windowRowWeight B t * (t:ℝ)⁻¹ *
        ‖if M.windowVertical first a t ξ (x,u) ∈ M.incidenceCube B then F x (a.2.2+l) u else 0‖^2 = 0
      simp [hm]
  simp only [hf]
  exact h

theorem windowMass_integral {B : ℕ} (hB : 0 < B) (first : Bool) (a : Origins)
    (t : ℕ) (F : M.SampleKernel) (V : Finset M.SampleVertical) :
    letI := M.finiteIndex
    OriginIntegral volume (fun ξ => matrixHSsq (M.windowMatrix first B a t ξ F V))
      (((t:ℝ)^M.homogeneousDimension)⁻¹ *
        M.physicalWindowEnergy F (M.physicalWindow first a t V)) := by
  let := M.finiteIndex
  simp only [windowMatrix,matrixHSsq_weighted (fun _ => M.windowRowWeight_nonneg B t)
    (fun _ => by positivity : ∀ _ : Fin t, 0 ≤ (t:ℝ)⁻¹)]
  rw [physicalWindowEnergy,physicalWindow,sum_map,Fintype.sum_prod_type]
  simp only [windowEmbedding,windowKernelMatrix,Matrix.of_apply,mul_sum]
  refine OriginIntegral.sum fun p _ => OriginIntegral.sum fun l _ => ?_
  exact M.windowEntry_integral hB first a t F p.1 l p.2.val

omit [M.AxisLaws] in
theorem physicalWindow_disjoint (first : Bool) (γ : Origins) {t : ℕ} (ht : 0 < t)
    (H : Finset Triple) {k : ℕ} {q : ℤ}
    (hk : ∀ h ∈ H, h.1 = k) (hq : ∀ h ∈ H, h.2.1+h.2.2.1+h.2.2.2 = q)
    (V : Triple → Finset M.SampleVertical) :
    Set.PairwiseDisjoint (↑H : Set Triple)
      (fun h => M.physicalWindow first (grid γ t h) t (V h)) := by
  intro p hp r hr hpr
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨⟨⟨i,u⟩,l⟩,_,rfl⟩ := mem_map.mp hz
  obtain ⟨⟨⟨j,v⟩,m⟩,_,he⟩ := mem_map.mp hz'
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg (fun p => p.2.1) he
  have he₃ := windowIndex_eq γ.2.2 ht r.2.2.2 p.2.2.2 m l he₂
  have ha := hq p hp
  have hb := hq r hr
  apply hpr
  refine Prod.ext ((hk p hp).trans (hk r hr).symm) ?_
  cases first
  · have h' := windowIndex_eq γ.2.1 ht r.2.2.1 p.2.2.1 j i he₁
    exact Prod.ext (by omega) (Prod.ext h'.symm he₃.symm)
  · have h' := windowIndex_eq γ.1 ht r.2.1 p.2.1 j i he₁
    exact Prod.ext h'.symm (Prod.ext (by omega) he₃.symm)

theorem window_level_one {B : ℕ} (hB : 0 < B) (first : Bool) (γ : Origins) {t : ℕ} (ht : 0 < t)
    (H : Finset Triple) {k : ℕ} {q : ℤ}
    (hk : ∀ h ∈ H, h.1 = k) (hq : ∀ h ∈ H, h.2.1+h.2.2.1+h.2.2.2 = q)
    (V : Triple → Finset M.SampleVertical) (F : M.SampleKernel) :
    letI := M.finiteIndex
    (∑ h ∈ H, (t:ℝ)^M.homogeneousDimension * ∫ ξ,
      matrixHSsq (M.windowMatrix first B (grid γ t h) t ξ F (V h))) =
    M.physicalWindowEnergy F (H.biUnion fun h =>
      M.physicalWindow first (grid γ t h) t (V h)) := by
  let := M.finiteIndex
  rw [physicalWindowEnergy,sum_biUnion (M.physicalWindow_disjoint first γ ht H hk hq V)]
  refine sum_congr rfl fun h _ => ?_
  rw [(M.windowMass_integral hB first (grid γ t h) t F (V h)).2,
    mul_inv_cancel_left₀ (by positivity : (t:ℝ)^M.homogeneousDimension ≠ 0)]
  rfl

/-- Each physical entry contributes in at most one triple of this index family.
The two energy budgets may be chosen independently of the grid and level. -/
theorem window_level {B : ℕ} (hB : 0 < B) (γ : Origins) {t : ℕ} (ht : 0 < t)
    (H : Finset Triple) {k : ℕ} {q : ℤ}
    (hk : ∀ h ∈ H, h.1 = k) (hq : ∀ h ∈ H, h.2.1+h.2.2.1+h.2.2.2 = q)
    (V W : Triple → Finset M.SampleVertical) (P S : M.SampleKernel) {A C : ℝ}
    (hP : ∀ U, M.physicalWindowEnergy P U ≤ A)
    (hS : ∀ U, M.physicalWindowEnergy S U ≤ C) :
    letI := M.finiteIndex
    (∑ h ∈ H, (t:ℝ)^M.homogeneousDimension * ∫ ξ,
      matrixHSsq (M.windowMatrix true B (grid γ t h) t ξ P (V h)) +
      matrixHSsq (M.windowMatrix false B (grid γ t h) t ξ S (W h))) ≤ A+C := by
  let := M.finiteIndex
  have he (h : Triple) := integral_add
    (M.windowMass_integral hB true (grid γ t h) t P (V h)).1
    (M.windowMass_integral hB false (grid γ t h) t S (W h)).1
  simp only [he,mul_add,sum_add_distrib]
  rw [M.window_level_one hB true γ ht H hk hq V P,M.window_level_one hB false γ ht H hk hq W S]
  exact add_le_add (hP _) (hS _)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def quarticCorrection (v : M.Point ℝ) (i : M.verticalIndices)
    (z : ∀ j : M.verticalIndices, M.weight j.val < M.weight i.val → ℤ) : ℝ :=
  let u (j : M.Index) : ℝ :=
    if h : j ≠ M.xIndex ∧ j ≠ M.yIndex then
      if h' : M.weight j < M.weight i.val then (z ⟨j,h⟩ h' : ℝ) else 0
    else 0
  v.coord i.val + (M.correction i.val).eval₂ (Int.castRingHom ℝ) (Sum.elim u v.coord)

theorem quarticCorrection_eq (v : M.Point ℝ) (i : M.verticalIndices) (z : M.SampleVertical) :
    (M.latticeReal z.val * v).coord i.val =
      (z.val.coord i.val:ℝ) + M.quarticCorrection v i (fun j _ => z.val.coord j.val) := by
  change (z.val.coord i.val:ℝ) + v.coord i.val +
    (M.correction i.val).eval₂ (Int.castRingHom ℝ)
      (Sum.elim (M.latticeReal z.val).coord v.coord) = _
  rw [add_assoc]
  unfold quarticCorrection
  congr 2
  apply M.correction_eval_congr_below
  intro j hj
  cases j with
  | inr j => rfl
  | inl j =>
    change (z.val.coord j:ℝ) = _
    simp only [Sum.elim_inl]
    by_cases hv : j ≠ M.xIndex ∧ j ≠ M.yIndex
    · simp only [dite_eq_left hv,dite_eq_left (show M.weight j < M.weight i.val from hj)]
    · have hz : (z.val.coord M.xIndex,z.val.coord M.yIndex) = (0,0) :=
        congrArg Multiplicative.toAdd z.property
      simp only [dite_eq_right hv]
      simp only [not_and_or,not_not] at hv
      rcases hv with rfl | rfl
      · simp [show z.val.coord M.xIndex = 0 from congrArg Prod.fst hz]
      · simp [show z.val.coord M.yIndex = 0 from congrArg Prod.snd hz]

def quarticOffset (B t : ℕ) (ξ : M.CutoffVertical) (i : M.verticalIndices)
    (z : ∀ j : M.verticalIndices, M.weight j.val < M.weight i.val → ℤ) : ℝ :=
  -(B:ℝ)*(t:ℝ)^M.weight i.val -
    M.quarticCorrection (M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val⁻¹) i z

def quarticWindowVertical (t : ℕ) (ξ : M.CutoffVertical) (z : M.SampleVertical) :=
  M.originTranslate (M.verticalDilation (t:ℝ)⁻¹
    (M.verticalCoefficientHom (Int.castRingHom ℝ) z)) ξ

theorem quarticWindowVertical_dilate {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical)
    (z : M.SampleVertical) (i : M.verticalIndices) :
    (t:ℝ)^M.weight i.val * M.quarticWindowVertical t ξ z i =
      (M.latticeReal z.val * M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val⁻¹).coord i.val := by
  change (M.dilate (t:ℝ)
    (M.dilate (t:ℝ)⁻¹ (M.latticeReal z.val) * (M.verticalRealCoordinates ξ).val⁻¹)).coord i.val = _
  rw [M.dilate_mul_point,M.dilate_comp,mul_inv_cancel₀ (by positivity),M.dilate_one]

theorem quarticWindowVertical_mem (B : ℕ) {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical)
    (z : M.SampleVertical) :
    M.quarticWindowVertical t ξ z ∈ M.incidenceCube B ↔
      ∀ i : M.verticalIndices,
        let a := M.quarticOffset B t ξ i (fun j _ => z.val.coord j.val)
        a ≤ (z.val.coord i.val:ℝ) ∧
          (z.val.coord i.val:ℝ) < a+((2*B*t^M.weight i.val:ℕ):ℝ) := by
  rw [incidenceCube,Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [Set.mem_Ico]
  have hw : 0 < (t:ℝ)^M.weight i.val := by positivity
  rw [← mul_le_mul_iff_right₀ hw,← mul_lt_mul_iff_right₀ hw,
    M.quarticWindowVertical_dilate ht,M.quarticCorrection_eq]
  dsimp only [quarticOffset]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith

def translatedVerticalRows (B t : ℕ) (ξ : M.CutoffVertical) : Finset M.SampleVertical :=
  letI := M.finiteIndex
  letI : Fintype M.verticalIndices := Fintype.ofFinite _
  let w := fun i : M.verticalIndices => M.weight i.val
  letI := triangularIntegerCellFintype w (fun i => 2*B*t^w i) (M.quarticOffset B t ξ)
  let e : triangularIntegerCell w (fun i => 2*B*t^w i) (M.quarticOffset B t ξ) ↪
      (M.verticalIndices → ℤ) := ⟨fun z => z.val,fun _ _ h => Subtype.ext h⟩
  (univ.map e).map M.verticalLatticeCoordinates.toEmbedding

theorem mem_translatedVerticalRows (B : ℕ) {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical)
    (z : M.SampleVertical) :
    z ∈ M.translatedVerticalRows B t ξ ↔ M.quarticWindowVertical t ξ z ∈ M.incidenceCube B := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  let w := fun i : M.verticalIndices => M.weight i.val
  let := triangularIntegerCellFintype w (fun i => 2*B*t^w i) (M.quarticOffset B t ξ)
  rw [M.quarticWindowVertical_mem B ht,translatedVerticalRows,mem_map_equiv]
  rw [mem_map]
  constructor
  · rintro ⟨x,_,hx⟩
    change x.val = M.verticalLatticeCoordinates.symm z at hx
    have h := x.property
    rw [hx] at h
    exact h
  · intro h
    exact ⟨⟨M.verticalLatticeCoordinates.symm z,h⟩,mem_univ _,rfl⟩

theorem translatedVerticalRows_card (B t : ℕ) (ξ : M.CutoffVertical) :
    letI := M.finiteIndex
    letI : Fintype M.verticalIndices := Fintype.ofFinite _
    (M.translatedVerticalRows B t ξ).card =
      (2*B)^Fintype.card M.verticalIndices*t^M.verticalDimension := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  simp only [translatedVerticalRows,card_map,card_univ,triangularIntegerCell_card,
    Finset.prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,M.sum_weight_verticalIndices,verticalDimension,mul_pow]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def quarticRowMap (first : Bool) (a : Origins) :=
  if first then M.recenterRowsX (M.testAnchor a) else M.recenterRowsY (M.testAnchor a)

theorem quarticRowMap_apply (first : Bool) (a : Origins) (r : M.IncidenceRow) :
    M.quarticRowMap first a r =
      (r.1-windowStart first a,M.localRowVertical first a r) := by
  cases first
  · change (r.1-(M.horizontalHom (M.testAnchor a)).toAdd.2,
      (M.recenterRowsY (M.testAnchor a) r).2) = _
    rw [M.testAnchor_horizontal]
    rfl
  · change (r.1-(M.horizontalHom (M.testAnchor a)).toAdd.1,
      (M.recenterRowsX (M.testAnchor a) r).2) = _
    rw [M.testAnchor_horizontal]
    rfl

/-- Rows in the translated window, in the original lattice coordinates. -/
def translatedRows (B : ℕ) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) : Finset M.IncidenceRow :=
  ((Ico (0:ℤ) t) ×ˢ M.translatedVerticalRows B t ξ).map
    (M.quarticRowMap first a).symm.toEmbedding

theorem mem_translatedRows (B : ℕ) (first : Bool) (a : Origins) {t : ℕ} (ht : 0 < t)
    (ξ : M.CutoffVertical) (r : M.IncidenceRow) :
    r ∈ M.translatedRows B first a t ξ ↔
      r.1-windowStart first a ∈ Ico (0:ℤ) t ∧
      M.windowVertical first a t ξ r ∈ M.incidenceCube B := by
  rw [translatedRows,mem_map_equiv,Equiv.symm_symm,M.quarticRowMap_apply,mem_product,
    M.mem_translatedVerticalRows B ht]
  rfl

theorem translatedRows_card (B : ℕ) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) :
    ((M.translatedRows B first a t ξ).card:ℝ) =
      M.incidenceCubeMass B * (t:ℝ)^M.rowDimension := by
  let := M.finiteIndex
  let : Fintype M.verticalIndices := Fintype.ofFinite _
  have hq : 2 ≤ M.homogeneousDimension := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({M.xIndex,M.yIndex} : Finset M.Index))
      (f := M.weight) (fun _ _ _ => Nat.zero_le _)
    simpa [M.distinct,M.xWeight,M.yWeight,homogeneousDimension] using h
  rw [translatedRows,card_map,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast,
    M.translatedVerticalRows_card,mul_left_comm,← pow_succ',
    show M.verticalDimension+1 = M.rowDimension by unfold verticalDimension rowDimension; omega,
    incidenceCubeMass,Measure.real,M.incidenceCube_volume,ENNReal.toReal_ofReal (by positivity)]
  push_cast
  simp only [← Nat.card_eq_fintype_card]

theorem translatedRows_measurable (B : ℕ) (first : Bool) (a : Origins) {t : ℕ} (ht : 0 < t)
    (r : M.IncidenceRow) :
    letI := M.finiteIndex
    MeasurableSet {ξ | r ∈ M.translatedRows B first a t ξ} := by
  let := M.finiteIndex
  simp only [M.mem_translatedRows B first a ht]
  exact (MeasurableSet.const _).inter
    ((M.windowVertical_measure first a t r).measurable (M.incidenceCube_measurable B))

theorem translatedRows_measure {B : ℕ} (hB : 0 < B) (first : Bool) (a : Origins) {t : ℕ}
    (ht : 0 < t) (r : M.IncidenceRow) :
    letI := M.finiteIndex
    volume {ξ | r ∈ M.translatedRows B first a t ξ} ≤ ENNReal.ofReal (M.incidenceCubeMass B) := by
  let := M.finiteIndex
  refine (measure_mono (t := (fun ξ => M.windowVertical first a t ξ r) ⁻¹' M.incidenceCube B)
    fun ξ h => ((M.mem_translatedRows B first a ht ξ r).mp h).2).trans_eq ?_
  rw [(M.windowVertical_measure first a t r).measure_preimage
    (M.incidenceCube_measurable B).nullMeasurableSet,incidenceCubeMass,Measure.real,
    ENNReal.ofReal_toReal (M.incidenceCube_volume_pos hB).2.ne]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

def translatedTrials (R : Finset Triple) (k : ℕ) (j : ℤ) :=
  R.filter fun p => p.1 = k ∧ p.2.2.2 = j

theorem translated_horizontal {t : ℕ} (ht : 0 < t) (x b γ : ℤ)
    (h : x-(γ+b*t) ∈ Ico (0:ℤ) t) : (x-γ)/(t:ℤ) = b := by
  rw [← mem_tileInterval_iff ht,← tileInterval_offset,← sub_add_eq_sub_sub]
  exact h

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

abbrev QuarticOrigin := Triple × M.CutoffVertical

def quarticOrigins (R : Finset Triple) (k : ℕ) (j : ℤ) : Measure M.QuarticOrigin :=
  letI := M.finiteIndex
  ∑ p ∈ translatedTrials R k j, (volume : Measure M.CutoffVertical).map (Prod.mk p)

def quarticRows (B : ℕ) (γ : Origins) (L K : ℕ) (first : Bool)
    (k : ℕ) (_j : ℤ) (x : M.QuarticOrigin) :=
  M.translatedRows B first (grid γ (scale L K k) x.1) (scale L K k) x.2

omit [M.ProductLaws] in
theorem ae_quarticOrigins_iff (R : Finset Triple) (k : ℕ) (j : ℤ) (q : M.QuarticOrigin → Prop) :
    letI := M.finiteIndex
    (∀ᵐ x ∂M.quarticOrigins R k j, q x) ↔
      ∀ p ∈ translatedTrials R k j, ∀ᵐ ξ, q (p,ξ) := by
  let := M.finiteIndex
  simp only [quarticOrigins,ae_finsetSum_measure_iff,(measurableEmbedding_prodMk_left _).ae_map_iff]

omit [M.ProductLaws] in
theorem quarticOrigins_integral (R : Finset Triple) (k : ℕ) (j : ℤ) (f : M.QuarticOrigin → ℝ≥0∞) :
    letI := M.finiteIndex
    (∫⁻ x, f x ∂M.quarticOrigins R k j) =
      ∑ p ∈ translatedTrials R k j, ∫⁻ ξ, f (p,ξ) := by
  let := M.finiteIndex
  rw [quarticOrigins,lintegral_finsetSum_measure]
  exact sum_congr rfl fun p _ => (measurableEmbedding_prodMk_left p).lintegral_map _

theorem quarticRows_measurable (B : ℕ) (γ : Origins) {L K k : ℕ} (ht : 0 < scale L K k)
    (j : ℤ) (z : M.IncidenceRow × M.IncidenceRow) :
    MeasurableSet {x | z ∈ M.quarticRows B γ L K true k j x ×ˢ M.quarticRows B γ L K false k j x} := by
  let f (x : M.QuarticOrigin) := z ∈ M.quarticRows B γ L K true k j x ×ˢ
    M.quarticRows B γ L K false k j x
  have he : {x | f x} = ⋃ p : Triple, ({p} : Set Triple) ×ˢ {ξ | f (p,ξ)} := by
    ext ⟨p,ξ⟩
    simp
  change MeasurableSet {x | f x}
  rw [he]
  refine MeasurableSet.iUnion fun p => (measurableSet_singleton _).prod ?_
  simp only [f,mem_product,quarticRows]
  exact (M.translatedRows_measurable B true _ ht z.1).inter
    (M.translatedRows_measurable B false _ ht z.2)

theorem quarticRows_overlap {B : ℕ} (hB : 0 < B) (γ : Origins) (R : Finset Triple)
    {L K k : ℕ} (ht : 0 < scale L K k) (j : ℤ) (z : M.IncidenceRow × M.IncidenceRow) :
    M.quarticOrigins R k j
      {x | z ∈ M.quarticRows B γ L K true k j x ×ˢ M.quarticRows B γ L K false k j x}
      ≤ ENNReal.ofReal (M.incidenceCubeMass B) := by
  let := M.finiteIndex
  let t := scale L K k
  let u : Triple := (k,(z.1.1-γ.1)/t,(z.2.1-γ.2.1)/t,j)
  let A : Set M.QuarticOrigin :=
    {x | z ∈ M.quarticRows B γ L K true k j x ×ˢ M.quarticRows B γ L K false k j x}
  let c := ENNReal.ofReal (M.incidenceCubeMass B)
  have hh (p : Triple) (hp : p ∈ translatedTrials R k j) :
      ((volume : Measure M.CutoffVertical).map (Prod.mk p)) A ≤ if p = u then c else 0 := by
    rw [(measurableEmbedding_prodMk_left p).map_apply]
    split
    · refine (measure_mono (t := {ξ | z.1 ∈ M.translatedRows B true (grid γ t p) t ξ}) ?_).trans
        (M.translatedRows_measure hB true _ ht z.1)
      exact fun ξ hξ => (mem_product.mp hξ).1
    · rename_i hne
      have h₀ : Prod.mk p ⁻¹' A = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ξ hξ => ?_
        obtain ⟨hx,hy⟩ := mem_product.mp (show z ∈ M.translatedRows B true (grid γ t p) t ξ ×ˢ
          M.translatedRows B false (grid γ t p) t ξ from hξ)
        have hx' := translated_horizontal ht z.1.1 p.2.1 γ.1
          (((M.mem_translatedRows B true (grid γ t p) ht ξ z.1).mp hx).1)
        have hy' := translated_horizontal ht z.2.1 p.2.2.1 γ.2.1
          (((M.mem_translatedRows B false (grid γ t p) ht ξ z.2).mp hy).1)
        have hp' := (mem_filter.mp hp).2
        exact hne (Prod.ext hp'.1 (Prod.ext hx'.symm (Prod.ext hy'.symm hp'.2)))
      rw [h₀,measure_empty]
  change M.quarticOrigins R k j A ≤ c
  rw [quarticOrigins,sum_apply]
  refine (sum_le_sum hh).trans ?_
  rw [sum_ite_eq']
  split <;> simp

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws]

def translatedCenter (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) : M.Point ℝ :=
  M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val * M.latticeReal (M.testAnchor a)

def translatedRadius (B : ℕ) (C : ℝ) := M.gaugeConstant*(M.gaugeConstant*(2+C)+(B:ℝ))

theorem translatedRadius_nonneg (B : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ M.translatedRadius B C := by
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  unfold translatedRadius
  positivity

theorem quarticCube_gauge {B : ℕ} (hB : 0 < B) {u : M.CutoffVertical}
    (hu : u ∈ M.incidenceCube B) :
    M.gauge (M.verticalRealCoordinates u).val ≤ B := by
  apply (M.gauge_le_iff _ (by positivity : 0 ≤ (B:ℝ))).mpr
  intro i
  by_cases hi : i ≠ M.xIndex ∧ i ≠ M.yIndex
  · have hz : -(B:ℝ) ≤ u ⟨i,hi⟩ ∧ u ⟨i,hi⟩ < B := hu ⟨i,hi⟩ (Set.mem_univ _)
    have he : (M.verticalRealCoordinates u).val.coord i = u ⟨i,hi⟩ := dite_eq_left hi
    rw [he]
    exact (abs_le.mpr ⟨hz.1,hz.2.le⟩).trans
      (le_self_pow₀ (by exact_mod_cast hB : (1:ℝ) ≤ B) (M.positive i).ne')
  · have he : (M.verticalRealCoordinates u).val.coord i = 0 := dite_eq_right hi
    rw [he,abs_zero]
    positivity

theorem quarticBase_bound {C : ℝ} {t : ℕ} {x c : ℤ}
    (hx : x ∈ Ico (0:ℤ) t) (hc : |(c:ℝ)| ≤ C*t) (side : ProductTileSide) :
    M.latticeGauge (M.tileBaseAnchor side x c) ≤ M.gaugeConstant*((2+C)*(t:ℝ)) := by
  have h := mem_Ico.mp hx
  have h' : |(x:ℝ)| ≤ t := by exact_mod_cast (abs_of_nonneg h.1).trans_le h.2.le
  have hh : |((-x-c:ℤ):ℝ)|+|(x:ℝ)| ≤ (2+C)*(t:ℝ) := by
    push_cast
    have h₀ := abs_sub (- (x:ℝ)) (c:ℝ)
    rw [abs_neg] at h₀
    linarith
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  cases side
  · refine (M.latticeGauge_mul (M.yAxis (-x-c)) (M.xAxis x)).trans ?_
    rw [M.latticeGauge_coordinateAxis _ M.yWeight,M.latticeGauge_coordinateAxis _ M.xWeight]
    exact mul_le_mul_of_nonneg_left hh hG
  · refine (M.latticeGauge_mul (M.xAxis (-x-c)) (M.yAxis x)).trans ?_
    rw [M.latticeGauge_coordinateAxis _ M.xWeight,M.latticeGauge_coordinateAxis _ M.yWeight]
    exact mul_le_mul_of_nonneg_left hh hG

variable [M.AxisLaws]

theorem translatedBranch (a : Origins) {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical)
    (first : Bool) (r : M.IncidenceRow) :
    let side := if first then ProductTileSide.P else ProductTileSide.S
    M.matrixPoint side (r,a.2.2) * (M.translatedCenter a t ξ)⁻¹ =
      M.latticeReal (M.tileBaseAnchor side (r.1-windowStart first a) (a.1+a.2.1+a.2.2)) *
        M.dilate (t:ℝ) (M.verticalRealCoordinates (M.windowVertical first a t ξ r)).val := by
  intro side
  have he : M.productTilePoint side (r,a.2.2) * (M.testAnchor a)⁻¹ =
      M.tileBaseAnchor side (r.1-windowStart first a) (a.1+a.2.1+a.2.2) *
        (M.localRowVertical first a r).val := by
    cases first
    · change M.rowXY ((-r.1-a.2.2,r.1),r.2) * _ = _
      rw [← M.rowXY_recenter,M.testAnchor_horizontal]
      rw [show -r.1-a.2.2-a.1 = -(r.1-a.2.1)-(a.1+a.2.1+a.2.2) by ring]
      rfl
    · change M.rowYX ((r.1,-r.1-a.2.2),r.2) * _ = _
      rw [← M.rowYX_recenter,M.testAnchor_horizontal]
      rw [show -r.1-a.2.2-a.2.1 = -(r.1-a.1)-(a.1+a.2.1+a.2.2) by ring]
      rfl
  have hi (x : M.Point ℤ) : M.latticeReal x⁻¹ = (M.latticeReal x)⁻¹ :=
    (M.coefficientHom (Int.castRingHom ℝ)).map_inv x
  have hd (x : M.Point ℝ) : M.dilate (t:ℝ) x⁻¹ = (M.dilate (t:ℝ) x)⁻¹ :=
    (M.dilationHom (t:ℝ)).map_inv x
  rw [matrixPoint,translatedCenter,mul_inv_rev,← mul_assoc,← hi,← M.latticeReal_mul,he,
    M.latticeReal_mul,mul_assoc,windowVertical,originTranslate,Equiv.apply_symm_apply]
  congr 1
  change _ = M.dilate (t:ℝ)
    (M.dilate (t:ℝ)⁻¹ (M.latticeReal (M.localRowVertical first a r).val) *
      (M.verticalRealCoordinates ξ).val⁻¹)
  rw [M.dilate_mul_point,M.dilate_comp,mul_inv_cancel₀ (by positivity),M.dilate_one,hd]

theorem translatedRows_center {B : ℕ} (hB : 0 < B) (a : Origins) {t : ℕ} (ht : 0 < t)
    (ξ : M.CutoffVertical) {C : ℝ} (hc : |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ C*t) :
    M.CommonCenter t (M.translatedRadius B C) a.2.2
      (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ) := by
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have h (first : Bool) (r) (hr : r ∈ M.translatedRows B first a t ξ) :
      M.gaugeDist (M.matrixPoint (if first then .P else .S) (r,a.2.2))
        (M.translatedCenter a t ξ) ≤ M.translatedRadius B C*t := by
    obtain ⟨hx,hu⟩ := (M.mem_translatedRows B first a ht ξ r).mp hr
    rw [gaugeDist,M.translatedBranch a ht]
    refine (M.gauge_mul _ _).trans ?_
    rw [M.gauge_dilate (by positivity : 0 < (t:ℝ))]
    refine (mul_le_mul_of_nonneg_left (add_le_add (M.quarticBase_bound hx hc _)
      (mul_le_mul_of_nonneg_left (M.quarticCube_gauge hB hu) (by positivity))) hG).trans_eq ?_
    unfold translatedRadius
    ring
  exact ⟨M.translatedCenter a t ξ,h true,h false⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- The sign at the integer offset from the left endpoint of the shifted column. -/
def translatedSign (d L K : ℕ) (a : ℤ) : ColumnWeight :=
  fun k j z => sign d (scale L K k) (z-a-j*scale L K k).toNat

theorem translatedSign_shift (d L K : ℕ) (a : ℤ) (k : ℕ) (j z : ℤ) :
    testSign a (translatedSign d L K a) k j z = sign d (scale L K k) (z-j*scale L K k).toNat := by
  change sign d _ (z+a-a-j*scale L K k).toNat = _
  rw [add_sub_cancel_right]

theorem translatedSign_mean {d t : ℕ} (hd : 0 < d) (ht : 0 < t) (h : 2^d ∣ t) (j : ℤ) :
    ∑ z ∈ tileInterval t j, sign d t (z-j*t).toNat = 0 := by
  refine Eq.trans ?_ (horizontalSign_zero hd ht h)
  apply sum_bij' (fun z _ => (z-j*t).toNat) (fun i _ => j*t+(i:ℤ))
  · intro z hz
    have h := mem_Ico.mp ((tileInterval_offset _ _ _).mpr hz)
    rw [mem_range]
    omega
  · intro i hi
    rw [← tileInterval_offset,mem_Ico]
    have h := mem_range.mp hi
    omega
  · intro z hz
    have h := mem_Ico.mp ((tileInterval_offset _ _ _).mpr hz)
    omega
  · intro i hi
    omega
  · intro z hz
    rfl

theorem translatedSign_cancellation {d L : ℕ} (hd : 0 < d) (hL : 2 ≤ L) (h : 2^d ∣ L)
    (K : ℕ) (a : ℤ) :
    ColumnCancellation L K (testSign a (translatedSign d L K a)) := by
  constructor
  · intro k hk j z hz
    rw [translatedSign_shift,horizontalSign_norm]
  · intro k hk j
    simp only [translatedSign_shift]
    exact translatedSign_mean hd (truncationScale_pos hL K k)
      (by rw [scale_succ_mul hk]; exact h.trans (dvd_mul_right _ _)) j
  · intro k hk j
    refine ⟨fun i => sign d L i.val.toNat,?_⟩
    intro i z hz
    let s := scale L K (k+1)
    let u := z-(j*L+i.val)*s
    have hu : 0 ≤ u ∧ u < s := mem_Ico.mp ((tileInterval_offset s z (j*L+i.val)).mpr hz)
    have hi : i.val.toNat < L := by have hp : i.val < (L:ℤ) := i.property.2; omega
    have he : (z-j*((L*s:ℕ):ℤ)).toNat = i.val.toNat*s+u.toNat := by
      apply (Nat.cast_injective (R := ℤ))
      have he : z-j*((L*s:ℕ):ℤ) = i.val*(s:ℤ)+u := by unfold u; push_cast; ring
      rw [he,Int.toNat_of_nonneg (add_nonneg (mul_nonneg i.property.1 (Int.natCast_nonneg s)) hu.1),
        Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg i.property.1,Int.toNat_of_nonneg hu.1]
    rw [translatedSign_shift,scale_succ_mul hk,he]
    exact horizontalSign_child h hi (show u.toNat < s by omega)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions

theorem translatedTrials_sum (R : Finset Triple) {K : ℕ} (hK : ∀ p ∈ R, p.1 ≤ K)
    (f : ℕ → ℤ → Triple → ℝ≥0∞) :
    (∑ k ∈ range (K+1), ∑' j, ∑ p ∈ translatedTrials R k j, f k j p) =
      ∑ p ∈ R, f p.1 p.2.2.2 p := by
  simp only [translatedTrials,sum_filter]
  have he (k : ℕ) :
      (∑' j, ∑ p ∈ R, if p.1 = k ∧ p.2.2.2 = j then f k j p else 0) =
      ∑ p ∈ R, if p.1 = k then f k p.2.2.2 p else 0 := by
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine sum_congr rfl fun p _ => ?_
    rw [tsum_eq_single p.2.2.2]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (hK p hp)))]

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem translated_testing_windows {B : ℕ} (hB : 0 < B) {L K C : ℕ} (hL : 2 ≤ L)
    (γ : Origins) (R : Finset Triple) (hR : ∀ p ∈ R, Allowed L K C γ p) :
    M.TestingWindows L K γ.2.2 (M.translatedRadius B C) (M.incidenceCubeMass B)
      (M.incidenceCubeMass B) (M.quarticOrigins R)
      (M.quarticRows B γ L K true) (M.quarticRows B γ L K false) := by
  refine ⟨?_,fun k _ => M.quarticRows_measurable B γ (truncationScale_pos hL K k),
    fun k _ => M.quarticRows_overlap hB γ R (truncationScale_pos hL K k)⟩
  intro k hk j
  rw [M.ae_quarticOrigins_iff]
  intro p hp
  obtain ⟨hp,hk',hj⟩ := mem_filter.mp hp
  refine Filter.Eventually.of_forall fun ξ => ?_
  let a := grid γ (scale L K k) p
  have hc : |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ (C:ℝ)*scale L K k := by
    have hh := (hR p hp).2
    rw [hk'] at hh
    exact_mod_cast hh
  have hz : j*(scale L K k:ℤ) + γ.2.2 = a.2.2 := by
    change _ = γ.2.2 + p.2.2.2*(scale L K k:ℤ)
    rw [hj,add_comm]
  refine ⟨(M.translatedRows_card B true a _ ξ).ge,(M.translatedRows_card B false a _ ξ).ge,?_⟩
  rw [hz]
  exact M.translatedRows_center hB a (truncationScale_pos hL K k) ξ hc

/-- The contribution of one triple at one real origin, with probability
weights on the two translated rows and on the shifted column. -/
def translatedProductCost (B L K : ℕ) (γ : Origins) (P S : ℕ → M.EntryKernel)
    (p : Triple) (ξ : M.CutoffVertical) :=
  let k := p.1
  let j := p.2.2.2
  M.testingCost L K γ.2.2 P S (translatedSign 1 L K γ.2.2) k j
    (M.quarticRows B γ L K true k j (p,ξ)) (M.quarticRows B γ L K false k j (p,ξ))

omit [M.AxisLaws] in
theorem translatedProductCost_sum (B L K : ℕ) (γ : Origins) (R : Finset Triple)
    (hK : ∀ p ∈ R, p.1 ≤ K) (P S : ℕ → M.EntryKernel) :
    letI := M.finiteIndex
    (∑ p ∈ R, ∫⁻ ξ, ENNReal.ofReal (M.translatedProductCost B L K γ P S p ξ)) =
      M.testingQuarticCost L K γ.2.2 P S (translatedSign 1 L K γ.2.2) (M.quarticOrigins R)
        (M.quarticRows B γ L K true) (M.quarticRows B γ L K false) := by
  let := M.finiteIndex
  unfold testingQuarticCost
  simp_rw [M.quarticOrigins_integral]
  exact (translatedTrials_sum R hK (fun k j p =>
    ∫⁻ ξ, ENNReal.ofReal (M.testingCost L K γ.2.2 P S (translatedSign 1 L K γ.2.2) k j
      (M.quarticRows B γ L K true k j (p,ξ)) (M.quarticRows B γ L K false k j (p,ξ))))).symm

/-- The constant is uniform over finite families of allowed triples,
translations, depths, input kernels and truncation thresholds. -/
theorem window_quartic_uniform :
    letI := M.finiteIndex
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ B C : ℕ, 0 < B →
    ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → 2 ∣ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (γ : Origins) (R : Finset Triple),
    (∀ p ∈ R, Allowed L K C γ p) →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    (∑ p ∈ R, ∫⁻ ξ, ENNReal.ofReal (M.translatedProductCost B L K γ P S p ξ)) ≤
      ENNReal.ofReal (H*σ^2*M.bandVolume D) := by
  let := M.finiteIndex
  obtain ⟨L₀,hl,h⟩ := M.quarticTestingWindows_uniform (I := M.QuarticOrigin)
  refine ⟨L₀,hl,?_⟩
  intro B C hB L hL h₀ hd
  have hb := M.incidenceCubeMass_pos hB
  obtain ⟨H,hH,h⟩ := h _ _ _ (M.translatedRadius_nonneg B (Nat.cast_nonneg C)) hb hb hL h₀
  refine ⟨H,hH,?_⟩
  intro D K hD F G hF hf hG hg σ hσ γ R hR P S
  rw [M.translatedProductCost_sum B L K γ R (fun p hp => (hR p hp).1)]
  exact h hD F G hF hf hG hg hσ γ.2.2
    (translatedSign_cancellation zero_lt_one hL (by simpa using hd) K γ.2.2)
    (M.translated_testing_windows hB hL γ R hR)

theorem window_quartic {B : ℕ} (hB : 0 < B) (C : ℕ) :
    letI := M.finiteIndex
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → 2 ∣ L → ∃ H : ℝ, 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ : ℝ}, 0 < σ → ∀ (γ : Origins) (R : Finset Triple),
    (∀ p ∈ R, Allowed L K C γ p) →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    (∑ p ∈ R, ∫⁻ ξ, ENNReal.ofReal (M.translatedProductCost B L K γ P S p ξ)) ≤
      ENNReal.ofReal (H*σ^2*M.bandVolume D) := by
  let := M.finiteIndex
  obtain ⟨L₀,hL₀,h⟩ := M.window_quartic_uniform
  exact ⟨L₀,hL₀,h B C hB⟩

end GradedModel
end NilpotentActions
end
