module

public import Nilpotent.Incidence.BandEstimate
public import Nilpotent.Testing.MatrixWindows

/-!
# The three contributions to the testing estimate

In each step of the telescoping sum, either the first matrix, the second
matrix or the test approximation changes. The same list of tests and the
same exceptional set must work for every choice of grid origins. The final
theorem sums the bounds over levels and permitted triples.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d L K ℓ : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- At threshold n the list approximations C n are indexed by k+1,
the number of truncations used at spatial level k. -/
structure IncidenceGrid (L K : ℕ) where
  hL : 2 ≤ L
  γ : Origins
  q : ℕ → ℤ
  R : Finset Triple
  level : ∀ p ∈ R, p.1 ≤ K
  plane : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1
  V : Finset M.SampleVertical
  P : M.EntryKernel
  S : M.EntryKernel
  H : ℕ → M.TestEntry
  C : ℕ → ℕ → M.TestEntry

namespace IncidenceGrid

variable {M} (D : M.IncidenceGrid L K)

def family (n : ℕ) : M.IncidenceFamily L K where
  γ := D.γ
  q := D.q
  R := D.R
  level := D.level
  plane := D.plane
  V := D.V
  P := fun k => M.fromEntry (M.gramTileKernel .P D.hL K D.P (maskBand n) k)
  S := fun k => M.fromEntry (M.gramTileKernel .S D.hL K D.S (maskBand n) k)
  input := fun k => M.fromTest (D.H (k+1))
  old := fun k => M.fromTest (D.C n (k+1))
  new := fun k => M.fromTest (D.C (n+1) (k+1))

theorem truncated (n : ℕ) :
    (D.family n).Truncated D.hL D.P D.S (maskBand n) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

def residual (n k : ℕ) : M.TestEntry := D.H k - D.C n k

theorem change (n k : ℕ) :
    (D.family n).H k = M.fromTest (D.residual n (k+1) - D.residual (n+1) (k+1)) := by
  have h : D.residual n (k+1)-D.residual (n+1) (k+1) =
      D.C (n+1) (k+1)-D.C n (k+1) := by unfold residual; abel
  rw [h]
  rfl

def cost (n : ℕ) := ∑ p ∈ D.R, ‖(D.family n).value p‖

theorem summand (n : ℕ) (p : Triple) :
    let k := p.1
    let t := scale L K k
    (D.family n).value p = wideForm M.geometry D.V t (grid D.γ t p)
      (M.fromEntry (M.gramTileKernel .P D.hL K D.P (maskBand n) k))
      (M.fromTest (D.residual n (k+1) - D.residual (n+1) (k+1)))
      (M.fromEntry (M.gramTileKernel .S D.hL K D.S (maskBand n) k)) := by
  unfold IncidenceFamily.value
  rw [D.change]
  rfl

theorem initial {n l₀ : ℕ} (hi : ∀ i ≤ l₀, ∀ k ≤ K, D.C i (k+1) = 0)
    (hn : n+1 ≤ l₀) : D.cost n = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have hz : (D.family n).H p.1 = 0 := by
    change M.fromTest (D.C (n+1) (p.1+1)) - M.fromTest (D.C n (p.1+1)) = 0
    rw [hi _ hn _ (D.level p hp), hi _ (by omega) _ (D.level p hp),sub_self]
  simp [IncidenceFamily.value,hz,wideForm,form]

end IncidenceGrid

theorem incidence_schedule_pos (m l₀ n : ℕ) : 0 < thresholdSchedule m l₀ n := by
  unfold thresholdSchedule
  positivity

theorem incidence_schedule_le (m l₀ n : ℕ) : thresholdSchedule m l₀ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
namespace GradedModel.IncidenceGrid

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (D : M.IncidenceGrid L K)

def firstValue (n : ℕ) (p : Triple) : ℂ :=
  let k := p.1
  let t := scale L K k
  wideForm M.geometry D.V t (grid D.γ t p)
    (M.fromEntry (M.tileBand .P D.hL K D.P (maskBand n) (k+1)))
    (M.fromTest (D.residual n (k+1)))
    (M.fromEntry (M.gramTileKernel .S D.hL K D.S (2*maskBand n) k))

def secondValue (n : ℕ) (p : Triple) : ℂ :=
  let k := p.1
  let t := scale L K k
  wideForm M.geometry D.V t (grid D.γ t p)
    (M.fromEntry (M.gramTileKernel .P D.hL K D.P (maskBand n) k))
    (M.fromTest (D.residual n (k+1)))
    (M.fromEntry (M.tileBand .S D.hL K D.S (maskBand n) (k+1)))

def firstCost (n : ℕ) := ∑ p ∈ D.R, ‖D.firstValue n p‖
def secondCost (n : ℕ) := ∑ p ∈ D.R, ‖D.secondValue n p‖

end GradedModel.IncidenceGrid

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

def reverseOrigins (γ : Origins) : Origins := (γ.2.1,γ.1,γ.2.2)

theorem PlaneAllowed.reverse {L K C : ℕ} {q : ℕ → ℤ} {γ : Origins}
    (hL : 2 ≤ L) (hp : PlaneAllowed γ L K C q) : PlaneAllowed (reverseOrigins γ) L K C q := by
  intro k hk
  have ht : 0 < scale L K k := pow_pos (by omega : 0 < L) _
  apply (mem_allowedFamilyIndices ht _ _).mpr
  simpa only [reverseOrigins,add_comm γ.2.1 γ.1] using
    (mem_allowedFamilyIndices ht _ _).mp (hp k hk)

namespace GradedModel

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]

theorem exchangeTest_sub (H C : M.TestEntry) :
    M.exchangeTest (H-C) = M.exchangeTest H - M.exchangeTest C := by
  funext y s
  simp [exchangeTest,star_sub]

namespace IncidenceGrid

variable (D : M.IncidenceGrid L K)

def SupportedLevels : Prop :=
  ∀ σ k, k ≤ K+1 → M.EntryVerticalSupport D.V (M.truncateLevels .P D.hL K D.P σ k)

theorem firstCost_le (hV : D.SupportedLevels) (n : ℕ) :
    ∃ U, D.firstCost n ≤ M.matrixBandCost (matrixGrid D.γ) D.hL D.H (D.C n)
      (M.closedCharts D.γ D.q D.hL K U) (M.gridC D.γ D.q L K) D.S (2*maskBand n)
      K D.P (maskBand n) d 1 := by
  refine M.family_matrix_charge D.γ D.q D.hL K D.H (D.C n) D.P D.S (maskBand n)
    (2*maskBand n) d 1 false D.R (D.firstValue n) D.level D.plane ?_
  intro p hp
  let k := p.1
  let t := scale L K k
  let g := grid D.γ t p
  have ht : 0 < t := pow_pos (by have := D.hL; omega : 0 < L) _
  have hk : k+1 ≤ K+1 := Nat.succ_le_succ (D.level p hp)
  have hs : M.EntryVerticalSupport D.V (M.tileBand .P D.hL K D.P (maskBand n) (k+1)) := by
    intro x z u hu
    rw [tileBand,Pi.sub_apply,hV _ _ hk x z u hu,hV _ _ hk x z u hu,sub_zero]
  obtain ⟨W,hw⟩ := M.forward_charts _ (M.gramTileKernel .S D.hL K D.S (2*maskBand n) k)
    (D.residual n (k+1)) g.1 g.2.1 g.2.2 D.V ht hs
  exact ⟨W,congrArg norm hw⟩

set_option maxHeartbeats 1000000 in
theorem secondCost_le (hV : D.SupportedLevels) (n : ℕ) :
    let γ := reverseOrigins D.γ
    ∃ U, D.secondCost n ≤ M.swapAxes.matrixBandCost (matrixGrid γ) D.hL (M.exchangeTest ∘ D.H)
      (M.exchangeTest ∘ D.C n) (M.swapAxes.closedCharts γ D.q D.hL K U)
      (M.swapAxes.gridC γ D.q L K) (M.exchangeKernel D.P) (maskBand n)
      K (M.exchangeKernel D.S) (maskBand n) 1 d := by
  intro γ
  refine M.swapAxes.family_matrix_charge γ D.q D.hL K _ _ _ _ _ _ 1 d true D.R
    (D.secondValue n) D.level D.plane ?_
  intro p hp
  let k := p.1
  let t := scale L K k
  let g := grid D.γ t p
  have ht : 0 < t := pow_pos (by have := D.hL; omega : 0 < L) _
  obtain ⟨W,hw⟩ := M.reverse_charts _ (M.tileBand .S D.hL K D.S (maskBand n) (k+1))
    (D.residual n (k+1)) g.1 g.2.1 g.2.2 D.V ht
    (hV (maskBand n) (k+1) (Nat.succ_le_succ (D.level p hp)))
  refine ⟨W,?_⟩
  rw [residual,exchangeTest_sub,M.exchange_truncateLevels] at hw
  simp only [M.exchange_tileBand] at hw
  exact (norm_star _).symm.trans (congrArg norm hw)

end IncidenceGrid
end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 1800000 in
/-- The exponent used to select a mask and the common decay exponent for the two
orders precede the choice of the threshold schedule and the entire test family. -/
theorem matrixStep {L ℓ : ℕ} (C : ℕ) (hL : 2 ≤ L) (hl : L = 2^ℓ) (hd : 0 < d)
    (hdiv : 2^d ∣ L) {A B E A₀ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hE : 0 ≤ E) (ha₀ : 0 ≤ A₀) :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∃ ω > (0:ℝ), ∃ U ≥ (0:ℝ),
    ∀ {K N m l₀ : ℕ} {J : ℝ}, 0 < m → 1 ≤ J → scale L K 0 ≤ N →
    ∀ (D : M.IncidenceGrid L K) (Q : Finset M.MatrixEntry)
      (P : ∀ n, M.BandFactorization .P hL K N D.P (maskBand n))
      (S : ∀ n, M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel D.S) (maskBand n)),
      PlaneAllowed D.γ L K C D.q → D.SupportedLevels →
      M.entrySupported (M.matrixBox N) D.P → (∀ p, ‖D.P p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) D.S → (∀ p, ‖D.S p‖ ≤ 1) →
      (∀ k x r, ‖D.H k x r‖ ≤ 1) →
      (∀ x r, (∑ j ∈ range K, M.testDelta D.H (j+1) x r) ≤ 2*J) →
      (Q.card:ℝ) ≤ A₀*M.bandVolume N →
      M.JointActiveRows hL P S J β (planeLine L C) Q D.H →
      (∀ n ≤ l₀, D.C n = 0) →
      (∀ n, let α := thresholdSchedule m l₀ n
        M.ListSummary L ℓ K N D.H (D.C n) (A*α) (B*(J/α)^E) ∧
        M.swapAxes.ListSummary L ℓ K N (M.exchangeTest ∘ D.H) (M.exchangeTest ∘ D.C n)
          (A*α) (B*(J/α)^E)) →
      ∀ n, let θ := thresholdSchedule m l₀ (n+1)
        D.firstCost n + D.secondCost n ≤ U*M.bandVolume N*
          (if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^matrixDegree E*(maskBand n)^ω) := by
  obtain ⟨β,hβ,hβ',hraw⟩ := M.rawTestVariation_both L (planeLine_nonneg L C)
  obtain ⟨⟨X,hx,hr⟩,⟨Y,hy,hs⟩⟩ := hraw A₀ ha₀
  obtain ⟨p,hp,U,hu,hf⟩ := M.matrix_order hL hl hd hdiv ha hb hE hβ hx hr
  have h1 : 2^1 ∣ L := (pow_dvd_pow 2 hd).trans hdiv
  obtain ⟨q,hq,W,hw,hg⟩ := M.swapAxes.matrix_order hL hl zero_lt_one h1 ha hb hE hβ hy hs
  refine ⟨β,hβ,hβ',min p q,lt_min hp hq,U+W,add_nonneg hu hw,?_⟩
  intro K N m l₀ J hm hj hn D Q P S hplane hv hP hP' hS hS' hh hd' hQ hactive h0 hT n θ
  have hσ := maskBand_pos n
  have h2 : maskBand n ≤ 2*maskBand n := by linarith
  obtain ⟨I,hi⟩ := D.firstCost_le hv n
  obtain ⟨I',hi'⟩ := D.secondCost_le hv n
  have hfirst := hi.trans (hf (l₀ := l₀) hm hj hplane hn (P n) D.S D.H (D.C n) Q hS hS' h2 le_rfl
    hh hd' hQ (hactive n).1 (h0 n) (hT n).1 I 1)
  have hh' (k x r) : ‖(M.exchangeTest ∘ D.H) k x r‖ ≤ 1 := by
    simp only [Function.comp_apply,exchangeTest,norm_star]
    exact hh _ _ _
  have hd'' (x r) : (∑ j ∈ range K, M.swapAxes.testDelta (M.exchangeTest ∘ D.H) (j+1) x r) ≤
      2*J := by
    simp only [M.adjointTest_variation]
    exact hd' _ _
  have h0' (hn' : n ≤ l₀) : (M.exchangeTest ∘ D.C n) = 0 := by
    rw [h0 n hn']
    funext k x r
    simp [exchangeTest]
  have hsecond := hi'.trans (hg (l₀ := l₀) hm hj (hplane.reverse hL) hn (S n) (M.exchangeKernel D.P)
    _ _ _ (M.exchangeKernel_box hP) (fun _ => hP' _) le_rfl h2 hh' hd''
    (M.exchangeEntry_card Q hQ) (hactive n).2 h0' (hT n).2 I' d)
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  exact combine_matrix_orders (n := n) (l₀ := l₀) (b := matrixDegree E)
    (θ := θ) (p := p) (q := q) hu hw hV (zero_le_one.trans hj)
    (by unfold θ thresholdSchedule; positivity) hfirst hsecond

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

omit [M.AxisLaws] in
theorem incidenceCube_gauge {B : ℕ} (hB : 0 < B) {u : M.CutoffVertical}
    (hu : u ∈ M.incidenceCube B) : M.gauge (M.verticalRealCoordinates u).val ≤ B := by
  have h : (1:ℝ) ≤ B := by exact_mod_cast hB
  apply (M.gauge_le_iff _ (Nat.cast_nonneg _)).mpr
  intro i
  change |if hi : i ≠ M.xIndex ∧ i ≠ M.yIndex then u ⟨i,hi⟩ else 0| ≤ _
  split
  · rename_i hi
    obtain ⟨hl,hr⟩ := hu ⟨i,hi⟩ (Set.mem_univ _)
    exact (abs_le.mpr ⟨hl,hr.le⟩).trans (le_self_pow₀ h (M.positive i).ne')
  · rw [abs_zero]
    positivity

def windowAnchor (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) : M.Point ℝ :=
  M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val * M.latticeReal (M.testAnchor a)

def windowSample (a : Origins) (i j : ℕ) (u : M.SampleVertical) : M.Point ℤ :=
  M.rowYX ((a.1+i,a.2.1+j),u)

set_option maxHeartbeats 500000 in
theorem windowSample_normalized (a : Origins) {t : ℕ} (ht : 0 < t)
    (ξ : M.CutoffVertical) (i j : ℕ) (u : M.SampleVertical) :
    M.dilate (t:ℝ)⁻¹ (M.latticeReal (M.windowSample a i j u) * (M.windowAnchor a t ξ)⁻¹) =
      M.cutoffYX ((i:ℝ)/t) ((j:ℝ)/t) (M.windowVertical true a t ξ (a.1+i,u)) := by
  have ht' : 0 < (t:ℝ) := by positivity
  have he := M.rowYX_recenter (M.testAnchor a) (a.1+i) (a.2.1+j) u
  rw [M.testAnchor_horizontal,add_sub_cancel_left,add_sub_cancel_left] at he
  have hi : M.latticeReal (M.testAnchor a)⁻¹ =
      (M.latticeReal (M.testAnchor a))⁻¹ := (M.coefficientHom (Int.castRingHom ℝ)).map_inv _
  change M.incidenceAtOrigin (M.latticeReal (M.windowSample a i j u))
    (M.latticeReal (M.testAnchor a)) t ξ = _
  rw [M.incidenceAtOrigin_eq _ _ ht',incidenceBase,← hi,← M.latticeReal_mul,windowSample,
    ← he,M.rowYX_latticeReal,cutoffYX_eq,windowVertical,originTranslate,Equiv.apply_symm_apply,
    Subgroup.coe_mul,Subgroup.coe_inv]
  let v := M.verticalCoefficientHom (Int.castRingHom ℝ) (M.localRowVertical true a (a.1+i,u))
  change M.dilate (t:ℝ)⁻¹ (M.yAxis ((j:ℤ):ℝ)*M.xAxis ((i:ℤ):ℝ)*v.val) *
    (M.verticalRealCoordinates ξ).val⁻¹ =
    M.yAxis ((j:ℝ)/t) * (M.xAxis ((i:ℝ)/t) * (M.dilate (t:ℝ)⁻¹ v.val *
      (M.verticalRealCoordinates ξ).val⁻¹))
  rw [M.dilate_mul_point,M.dilate_mul_point,Int.cast_natCast,Int.cast_natCast,
    M.dilate_coordinateAxis _ _ M.yIndex M.yWeight,M.dilate_coordinateAxis _ _ M.xIndex M.xWeight,
    div_eq_inv_mul,div_eq_inv_mul,mul_assoc,mul_assoc]

theorem windowSample_bound {B : ℕ} (hB : M.IsIncidenceRadius B) (a : Origins)
    {t : ℕ} (ht : 0 < t) (ξ : M.CutoffVertical) (i j : ℕ) (u : M.SampleVertical)
    (hw : M.windowEdgeWeight a t ξ i j u ≠ 0) :
    M.gaugeDist (M.latticeReal (M.windowSample a i j u)) (M.windowAnchor a t ξ) ≤
      M.originWindowRadius B * t := by
  have ht' : 0 < (t:ℝ) := by positivity
  obtain ⟨hx,hy⟩ := hB.2 _ _ _ hw
  have h : (1:ℝ) ≤ B := by exact_mod_cast hB.1
  have hu := M.incidenceCube_gauge hB.1 hx.2
  have hg := (M.originWindow_bound ((abs_of_nonneg hx.1.1).trans_le (hx.1.2.le.trans h))
    ((abs_of_nonneg hy.1.1).trans_le (hy.1.2.le.trans h)) hu).1
  change M.gauge (M.cutoffYX _ _ _) ≤ (M.originWindowRadius B) at hg
  rw [← M.windowSample_normalized a ht ξ i j u,M.gauge_dilate (by positivity : 0 < (t:ℝ)⁻¹),
    inv_mul_le_iff₀ ht',mul_comm] at hg
  exact hg

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

private theorem residual_slot (n : ℕ) (T : Finset (M.Point ℤ)) (R : M.Point ℤ → ℂ)
    (t : ℝ) (x y : M.IncidenceRow) (e : M.Point ℤ) (hx : M.incidenceRowX e = x)
    (hy : (M.incidenceRowY e).1 = y.1) (h : R e ≠ 0 → M.digitAddress n e ∈ T) :
    (if (M.incidenceRowY e).2 = y.2 then R e / (t:ℂ) else 0) =
      (((2:ℝ)^n/t:ℝ):ℂ) * ∑ p ∈ T, M.incidenceEntry (M.latticeCellFinset n p) R ((2:ℝ)^n) x y := by
  by_cases ht : M.digitAddress n e ∈ T
  · have he := M.incidenceEntry_cellSum n T {e} R t x y (by
      intro f hf hg
      have hfe := M.incidenceRowX_opp_injective (hf.trans hx.symm)
        ((congrArg Prod.fst hg).trans hy.symm)
      subst f
      exact ⟨mem_singleton_self _,ht⟩)
    rw [← he]
    simp [incidenceEntry,hx,Prod.ext_iff,hy]
  · have hz : R e = 0 := Classical.byContradiction fun hn => ht (h hn)
    have h₀ : ∀ p ∈ T, M.incidenceEntry (M.latticeCellFinset n p) R ((2:ℝ)^n) x y = 0 := by
      intro p hp
      apply M.incidenceEntry_eq_zero_of_no_edge
      rintro ⟨f,hf,hx',hy'⟩
      have hfe := M.incidenceRowX_opp_injective (hx'.trans hx.symm)
        ((congrArg Prod.fst hy').trans hy.symm)
      subst f
      exact ht (((M.digitAddress_eq_iff n e p).mpr ((M.mem_latticeCellFinset _ _ _).mp hf)).symm ▸ hp)
    simp [sum_eq_zero h₀,hz]

def windowLabel (b : ℤ) (t : ℕ) (V : Finset M.SampleVertical)
    (i : Fin t × V) : M.IncidenceRow := (b+i.1.val,i.2.val)

omit [M.AxisLaws] in
theorem windowLabel_injective (b : ℤ) (t : ℕ) (V : Finset M.SampleVertical) :
    Function.Injective (M.windowLabel b t V) := by
  intro i j he
  simp only [windowLabel,Prod.mk.injEq,add_right_inj,Int.natCast_inj] at he
  exact Prod.ext (Fin.ext he.1) (Subtype.ext he.2)

def windowBandX (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (r : M.IncidenceRow) :=
  (((r.1-a.1:ℤ):ℝ)/t,M.windowVertical true a t ξ r)

def windowBandY (a : Origins) (t : ℕ) (r : M.IncidenceRow) :=
  ((r.1-a.2.1:ℤ):ℝ)/t

def residualEdge (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (e : M.Point ℤ) :=
  M.bandCutoff (M.windowBandX a t ξ) (M.windowBandY a t) e * M.chartTest R e

omit [M.AxisLaws] in
theorem windowSample_rows (a : Origins) (i j : ℕ) (u : M.SampleVertical) :
    M.incidenceRowX (M.windowSample a i j u) = (a.1+i,u) ∧
    M.incidenceRowY (M.windowSample a i j u) =
      (a.2.1+j,M.verticalShift (a.1+i,a.2.1+j) u) := by
  let z := ((a.1+i,a.2.1+j),u)
  constructor
  · change ((M.rowYX.symm (M.rowYX z)).1.1,(M.rowYX.symm (M.rowYX z)).2) = _
    rw [Equiv.symm_apply_apply]
  · change ((M.rowYX.symm (M.rowYX z)).1.2,(M.rowXY.symm (M.rowYX z)).2) = _
    rw [Equiv.symm_apply_apply,M.row_switch_eq_verticalShift]

omit [M.AxisLaws] in
theorem residualEdge_apply (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry)
    (i j : ℕ) (u : M.SampleVertical) :
    M.residualEdge a t ξ R (M.windowSample a i j u) =
      M.fromTest R (a.1+i) (a.2.1+j) u * M.windowEdgeWeight a t ξ i j u := by
  have he : M.windowSample a i j u =
      M.sampleMap (a.1+i,a.2.1+j,M.verticalShift (a.1+i,a.2.1+j) u) :=
    (M.edge_switch_integer _ _ _).symm
  obtain ⟨hx,hy⟩ := M.windowSample_rows a i j u
  rw [residualEdge,bandCutoff,hx,hy,chartTest,he,Equiv.symm_apply_apply,mul_comm]
  simp only [windowBandX,windowBandY,add_sub_cancel_left,Int.cast_natCast]
  rfl

set_option maxHeartbeats 750000 in
theorem windowEntries_cells (a : Origins) {t : ℕ} (ht : 0 < t)
    (ξ : M.CutoffVertical) (R : M.TestEntry) (V : Finset M.SampleVertical)
    {B : ℕ} (hB : M.IsIncidenceRadius B) (n : ℕ) (T : Finset (M.Point ℤ))
    (hT : ∀ e, M.gaugeDist (M.latticeReal e) (M.windowAnchor a t ξ) ≤
      M.originWindowRadius B * t → M.digitAddress n e ∈ T) :
    M.windowEntries a t ξ (M.fromTest R) V =
      (((2:ℝ)^n/t:ℝ):ℂ) • ∑ p ∈ T,
        M.incidenceWindow (M.latticeCellFinset n p) (M.residualEdge a t ξ R) ((2:ℝ)^n)
          (M.windowLabel a.1 t V)
          (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow V t a)) := by
  ext i j
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,incidenceWindow,windowEntries,
    finiteIncidenceEntries]
  obtain ⟨hx,hy⟩ := M.windowSample_rows a i.1 j.1 i.2.val
  have hd : M.residualEdge a t ξ R (M.windowSample a i.1 j.1 i.2.val) ≠ 0 →
      M.digitAddress n (M.windowSample a i.1 j.1 i.2.val) ∈ T := by
    rw [M.residualEdge_apply]
    intro hn
    exact hT _ (M.windowSample_bound hB a ht ξ _ _ _ (fun hw => hn (by simp [hw])))
  have hy' := congrArg Prod.fst hy
  have hs := M.residual_slot n T (M.residualEdge a t ξ R) t (M.windowLabel a.1 t V i)
    (M.windowLabel a.2.1 t (M.geometry.incidenceOutputWindow V t a) j) _ hx
    hy' hd
  rw [← hs,M.residualEdge_apply,hy]
  exact if_congr Subtype.ext_iff rfl rfl

set_option maxHeartbeats 900000 in
/-- A residual on the digit cells uniformly bounds the operator on every translated window.
The constant depends on the comparison of the side lengths, independently of the window labels. -/
theorem window_residual {J : ℝ} (hJ : 1 ≤ J) :
    ∃ C ≥ (0:ℝ), ∀ {n t : ℕ}, 0 < t → (t:ℝ) ≤ J * (2:ℝ)^n → (2:ℝ)^n ≤ J * t →
      ∀ {R : M.TestEntry} {E : ℝ}, 0 ≤ E → M.CellResidual n R E →
      ∀ (a : Origins) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical),
        ‖M.windowEntries a t ξ (M.fromTest R) V‖ ≤ C * E := by
  obtain ⟨B,hB⟩ := M.exists_incidenceRadius
  have hG := zero_le_one.trans M.one_le_gaugeConstant
  have hO : 0 ≤ M.originWindowRadius B := by unfold originWindowRadius; positivity
  have hJ' := zero_le_one.trans hJ
  obtain ⟨N,hN,hMeet⟩ := M.digitCells_meeting (mul_nonneg hO hJ')
  obtain ⟨K,hK,hCut⟩ := M.band_cutoff_bounds
  refine ⟨J*N*K,by positivity,?_⟩
  intro n t ht ht₁ ht₂ R E hE hR a ξ V
  obtain ⟨T,hT,hmem⟩ := hMeet n (M.windowAnchor a t ξ)
  have hcover (e) (he : M.gaugeDist (M.latticeReal e) (M.windowAnchor a t ξ) ≤
      M.originWindowRadius B * t) : M.digitAddress n e ∈ T := by
    refine (hmem _).mpr ⟨e,(M.digitAddress_eq_iff n e _).mp rfl,?_⟩
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left ht₁ hO)
  let W := M.geometry.incidenceOutputWindow V t a
  let x := M.windowLabel a.1 t V
  let y := M.windowLabel a.2.1 t W
  let A (p) := M.incidenceWindow (M.latticeCellFinset n p) (M.residualEdge a t ξ R)
    ((2:ℝ)^n) x y
  have hb (p) : tileCountingNorm (A p) ≤ K*E := by
    refine ((hCut (M.windowBandX a t ξ) (M.windowBandY a t)).2 (M.latticeCellFinset n p)
      (M.chartTest R) ((2:ℝ)^n) x y).trans ?_
    exact mul_le_mul_of_nonneg_left (hR p x y (M.windowLabel_injective _ _ _)
      (M.windowLabel_injective _ _ _)) hK
  have hsum : ‖∑ p ∈ T, A p‖ ≤ N*(K*E) := by
    refine (tileCountingNorm_sum_le _ _).trans ((sum_le_sum fun p _ => hb p).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hT (mul_nonneg hK hE)
  rw [M.windowEntries_cells a ht ξ R V hB n T hcover,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul ((div_le_iff₀ (by positivity : 0 < (t:ℝ))).mpr ht₂) hsum
    (norm_nonneg _) hJ').trans_eq (by ring)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

theorem window_residual_mark :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L : ℕ}, 2 ≤ L → L = 2^ℓ →
      ∀ (K k : ℕ) {R : M.TestEntry} {E : ℝ}, 0 ≤ E → M.CellResidual (markDepth ℓ K k) R E →
      ∀ (a : Origins) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical),
        ‖M.windowEntries a (scale L K k) ξ (M.fromTest R) V‖ ≤ C * E := by
  obtain ⟨C,hC,hw⟩ := M.window_residual (J := 1) le_rfl
  refine ⟨C,hC,?_⟩
  intro ℓ L hL hb K k R E hE hr
  have he : (2:ℝ)^markDepth ℓ K k = scale L K k := by exact_mod_cast markDepth_scale hb K k
  exact hw (truncationScale_pos hL K k) (by rw [one_mul,he]) (by rw [one_mul,he]) hE hr

theorem gramWindowEnergy (side : ProductTileSide) {L K N : ℕ} (hL : 2 ≤ L)
    (hN : scale L K 0 ≤ N) (F : M.EntryKernel) (hf : M.entrySupported (M.matrixBox N) F)
    (hmax : ∀ p, ‖F p‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : k ≤ K)
    (D : Finset (ℤ × ℤ × M.SampleVertical)) :
    M.physicalWindowEnergy (M.fromEntry (M.gramTileKernel side hL K F σ k)) D ≤ M.bandVolume N := by
  let e : (ℤ × ℤ × M.SampleVertical) ↪ M.MatrixEntry :=
    ⟨fun p => ((p.1,p.2.2),p.2.1),by
      rintro ⟨x,z,u⟩ ⟨y,w,v⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1,h.2,h.1.2⟩⟩
  obtain ⟨hs,hb⟩ := M.truncateLevels_gramEnergy side hL hN F hf hmax hσ (k+1) (by omega)
  have h := (hs.sum_le_tsum (D.map e) (fun _ _ => sq_nonneg _)).trans hb
  rw [sum_map] at h
  exact h

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The multiplier bound uses the sum of the two residual norms before
any expansion into separated products. -/
theorem incidence_residuals :
    ∃ W ≥ (0:ℝ), ∀ {L K ℓ m l₀ n : ℕ}, L = 2^ℓ → 0 < m →
    ∀ {A : ℝ}, 0 ≤ A → ∀ D : M.IncidenceGrid L K,
    (∀ i ∈ ({n,n+1} : Finset ℕ), ∀ k ≤ K, M.CellResidual (markDepth ℓ K k)
      (D.residual i (k+1)) (A*thresholdSchedule m l₀ i)) →
    (D.family n).ResidualBounds (thresholdSchedule m l₀ (n+1)) (W*A) := by
  obtain ⟨W,hw,h⟩ := M.window_residual_mark
  refine ⟨W,hw,?_⟩
  intro L K ℓ m l₀ n hb hm A ha D hr
  have hle (k : ℕ) (p : Triple) (hp : p ∈ (D.family n).tests k) : k ≤ K := by
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact hk ▸ D.level p hp
  have bound (k : ℕ) (p : Triple) (hp : p ∈ (D.family n).tests k)
      (ξ : M.CutoffVertical) (i) (hi : i ∈ ({n,n+1} : Finset ℕ)) :=
    h D.hL hb K k (mul_nonneg ha (incidence_schedule_pos _ _ _).le)
      (hr i hi k (hle k p hp)) (grid D.γ (scale L K k) p) ξ D.V
  constructor
  · intro k p hp ξ
    refine (bound k p hp ξ n (by simp)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (thresholdSchedule_succ hm).2 (mul_nonneg hw ha)
  · intro k p hp ξ
    refine (bound k p hp ξ (n+1) (by simp)).trans_eq ?_
    rw [mul_assoc]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- At the step from n to n+1 both matrices are truncated at maskBand n.
Before the first nonempty list the contribution is zero. -/
theorem incidenceStep {B : ℕ} (hB : M.IsIncidenceRadius B) (r : IncidenceRates) :
    ∃ (b : ℕ) (U W : ℝ), 0 < U ∧ 0 ≤ W ∧
    ∀ {L K ℓ m l₀ : ℕ}, L = 2^ℓ → 0 < m →
    ∀ {J V A : ℝ}, 1 ≤ J → 0 ≤ V → 0 ≤ A →
    ∀ D : M.IncidenceGrid L K,
    (∀ i ≤ l₀, ∀ k ≤ K, D.C i (k+1) = 0) →
    (∀ i, ∀ k ≤ K, M.CellResidual (markDepth ℓ K k)
      (D.residual i (k+1)) (A*thresholdSchedule m l₀ i)) →
    ∀ n : ℕ, let θ := thresholdSchedule m l₀ (n+1)
    (l₀ < n+1 → ∀ u : ℕ, 0 < u →
      Nonempty ((D.family n).ChartBounds B r (2*J/θ) V θ (maskBand n) (W*A)
        (incidence_schedule_pos m l₀ (n+1)) u)) →
    D.cost n ≤ if n+1 ≤ l₀ then 0 else
      U*V*(θ*Real.log (2*J/θ)+(J/θ)^b*(maskBand n)^r.omega) := by
  obtain ⟨b,U,hu,h⟩ := M.incidence_band_form hB r
  obtain ⟨W,hw,hW⟩ := M.incidence_residuals
  refine ⟨b,U,W,hu,hw,?_⟩
  intro L K ℓ m l₀ hb hm J V A hj hv ha D hi hr n θ hc
  split
  · rename_i hn
    exact (D.initial hi hn).le
  · rename_i hn
    have he := hW (l₀ := l₀) (n := n) hb hm ha D (fun i _ => hr i)
    exact h hj (incidence_schedule_pos m l₀ (n+1)) (incidence_schedule_le _ _ _)
      (maskBand_pos n) (maskBand_le_one n) hv (mul_nonneg hw ha) D.hL (D.family n) he
      (hc (lt_of_not_ge hn))

theorem incidenceStep_real {B : ℕ} (hB : M.IsIncidenceRadius B) (r : IncidenceRates) :
    ∃ b U W : ℝ, 0 ≤ b ∧ 0 < U ∧ 0 ≤ W ∧
    ∀ {L K ℓ m l₀ N : ℕ}, L = 2^ℓ → 0 < m →
    ∀ {J A : ℝ}, 1 ≤ J → 0 ≤ A →
    ∀ D : M.IncidenceGrid L K,
    (∀ i ≤ l₀, ∀ k ≤ K, D.C i (k+1) = 0) →
    (∀ i, ∀ k ≤ K, M.CellResidual (markDepth ℓ K k)
      (D.residual i (k+1)) (A*thresholdSchedule m l₀ i)) →
    ∀ n : ℕ, l₀ < n+1 → let θ := thresholdSchedule m l₀ (n+1)
    (∀ u : ℕ, 0 < u →
      Nonempty ((D.family n).ChartBounds B r (2*J/θ) (M.bandVolume N) θ (maskBand n) (W*A)
        (incidence_schedule_pos m l₀ (n+1)) u)) →
    D.cost n ≤ U*M.bandVolume N*(θ*Real.log (2*J/θ)+(J/θ)^b*(maskBand n)^r.omega) := by
  obtain ⟨b,U,W,hu,hw,h⟩ := M.incidenceStep hB r
  refine ⟨b,U,W,Nat.cast_nonneg _,hu,hw,?_⟩
  intro L K ℓ m l₀ N hb hm J A hj ha D hi hr n hn θ hc
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have h₀ := h hb hm hj hv ha D hi hr n (fun _ => hc)
  rw [ite_eq_right (not_le.mpr hn)] at h₀
  rw [Real.rpow_natCast]
  exact h₀

end NilpotentActions.GradedModel
end

noncomputable section
open scoped Classical
namespace NilpotentActions.GradedModel

/-- The adjacent reports are numbered i and i+1. The matrix threshold can be
chosen independently of their position in the list of reports. -/
structure BandLevel where
  i : ℕ
  σ : ℝ
  pos : 0 < σ
  le : σ ≤ 1

def BandLevel.dyadic (n : ℕ) : BandLevel :=
  ⟨n,maskBand n,maskBand_pos n,maskBand_le_one n⟩

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
namespace IncidenceGrid
variable (D : M.IncidenceGrid L K)
local instance levelIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def levelFamily (n : BandLevel) : M.IncidenceFamily L K where
  γ := D.γ
  q := D.q
  R := D.R
  level := D.level
  plane := D.plane
  V := D.V
  P := fun k => M.fromEntry (M.gramTileKernel .P D.hL K D.P n.σ k)
  S := fun k => M.fromEntry (M.gramTileKernel .S D.hL K D.S n.σ k)
  input := fun k => M.fromTest (D.H (k+1))
  old := fun k => M.fromTest (D.C n.i (k+1))
  new := fun k => M.fromTest (D.C (n.i+1) (k+1))

theorem levelFamily_dyadic (n : ℕ) : D.levelFamily (.dyadic n) = D.family n := rfl

end IncidenceGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions
namespace GradedModel.IncidenceFamily

variable {d B L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (F : M.IncidenceFamily L K)

set_option maxHeartbeats 750000 in
/-- For a fixed level the grid plane makes the physical windows disjoint
on each side. Integrating the two Hilbert–Schmidt masses uses each input once. -/
theorem terminal_level (hB : 0 < B) (hL : 2 ≤ L) (k : ℕ)
    {c U V : ℝ} (hc : 0 ≤ c) (hT : ∀ p ∈ F.tests k, ∀ ξ, ‖F.T k p ξ‖ ≤ c)
    (hP : ∀ D, M.physicalWindowEnergy (F.P k) D ≤ U)
    (hS : ∀ D, M.physicalWindowEnergy (F.S k) D ≤ V) :
    letI := M.finiteIndex
    (∑ p ∈ F.tests k, weight M L K k * ∫⁻ ξ, ENNReal.ofReal ‖F.raw B k p ξ‖) ≤
      ENNReal.ofReal (c*(U+V)) := by
  let := M.finiteIndex
  let t := scale L K k
  let W (p) := M.geometry.incidenceOutputWindow F.V t (grid F.γ t p)
  let G (p : Triple) (ξ : M.CutoffVertical) :=
    matrixHSsq (M.windowMatrix true B (grid F.γ t p) t ξ (F.P k) F.V) +
    matrixHSsq (M.windowMatrix false B (grid F.γ t p) t ξ (F.S k) (W p))
  have hG (p ξ) : 0 ≤ G p ξ := add_nonneg (matrixHSsq_nonneg _) (matrixHSsq_nonneg _)
  have hi (p) : Integrable (G p) volume :=
    (M.windowMass_integral hB true (grid F.γ t p) t (F.P k) F.V).1.add
      (M.windowMass_integral hB false (grid F.γ t p) t (F.S k) (W p)).1
  have hk (p) (hp : p ∈ F.tests k) : p.1 = k := (mem_filter.mp hp).2
  have hq (p) (hp : p ∈ F.tests k) : p.2.1+p.2.2.1+p.2.2.2 = F.q k :=
    (F.plane p (mem_filter.mp hp).1).trans (congrArg F.q (hk p hp))
  have hlevel : (∑ p ∈ F.tests k, (t:ℝ)^M.homogeneousDimension * ∫ ξ, G p ξ) ≤ U+V :=
    M.window_level hB F.γ (truncationScale_pos hL K k) (F.tests k)
      hk hq (fun _ => F.V) W (F.P k) (F.S k) hP hS
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlevel hc))
  have hn (p) : 0 ≤ ∫ ξ, G p ξ := integral_nonneg (hG p)
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun p _ =>
    mul_nonneg hc (mul_nonneg (by positivity) (hn p)))]
  refine sum_le_sum fun p hp => ?_
  rw [mul_left_comm c,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((hi p).const_mul c)
    (Filter.Eventually.of_forall fun ξ => mul_nonneg hc (hG p ξ))]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  rw [raw,windowTrace,← Matrix.mul_assoc]
  exact terminal_trace_bound _ _ _ _ (resolutionSign_norm t) (hT p hp ξ)

/-- The price of treating the terminal residual level by level is linear in K+1. -/
theorem terminal_sum (hB : M.IsIncidenceRadius B) (hL : 2 ≤ L)
    {c U V : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hT : ∀ k ≤ K, ∀ p ∈ F.tests k, ∀ ξ, ‖F.T k p ξ‖ ≤ c)
    (hP : ∀ k ≤ K, ∀ D, M.physicalWindowEnergy (F.P k) D ≤ U)
    (hS : ∀ k ≤ K, ∀ D, M.physicalWindowEnergy (F.S k) D ≤ V) :
    (∑ p ∈ F.R, ‖F.value p‖) ≤ M.incidenceCubeMass B * (((K:ℝ)+1) * (c*(U+V))) := by
  let := M.finiteIndex
  apply F.abs_sum hB hL (by positivity)
  unfold integralCost
  refine (sum_le_sum fun k hk => F.terminal_level hB.1 hL k hc
    (hT k (Nat.le_of_lt_succ (mem_range.mp hk)))
    (hP k (Nat.le_of_lt_succ (mem_range.mp hk)))
    (hS k (Nat.le_of_lt_succ (mem_range.mp hk)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,← Nat.cast_succ,
    ENNReal.ofReal_mul (Nat.cast_nonneg K.succ),ENNReal.ofReal_natCast]

end GradedModel.IncidenceFamily

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- One finite set of vertical labels works simultaneously for the original inputs
and all truncated inputs on both sides at every threshold. -/
theorem commonVerticalSupport {L K N : ℕ} (hL : 2 ≤ L) (hN : scale L K 0 ≤ N) :
    ∃ V : Finset M.SampleVertical, M.geometry.vertical N ⊆ V ∧ ∀ (side : ProductTileSide) (P : M.EntryKernel),
      M.entrySupported (M.matrixBox N) P → ∀ σ k, k ≤ K+1 →
        ∀ x z u, u ∉ V → M.truncateLevels side hL K P σ k ((x,u),z) = 0 := by
  obtain ⟨B,_,hs⟩ := M.truncateLevels_support
  let W := (M.matrixBox (B*N)).image (fun p => p.1.2)
  refine ⟨M.geometry.vertical N ∪ W,subset_union_left,?_⟩
  intro side P hp σ k hk x z u hu
  by_contra h
  exact hu (mem_union_right _ (mem_image.mpr ⟨((x,u),z),hs side hL hN P hp σ k hk _ h,rfl⟩))

namespace IncidenceGrid

variable {M} {L K : ℕ} (D : M.IncidenceGrid L K)

def terminalFamily (σ : ℝ) (R : ℕ → M.TestEntry) : M.IncidenceFamily L K where
  γ := D.γ
  q := D.q
  R := D.R
  level := D.level
  plane := D.plane
  V := D.V
  P := fun k => M.fromEntry (M.gramTileKernel .P D.hL K D.P σ k)
  S := fun k => M.fromEntry (M.gramTileKernel .S D.hL K D.S σ k)
  input := fun k => M.fromTest (R (k+1))
  old := 0
  new := fun k => M.fromTest (R (k+1))

omit [M.AxisLaws] in
theorem terminalFamily_H (σ : ℝ) (R : ℕ → M.TestEntry) (k : ℕ) :
    (D.terminalFamily σ R).H k = M.fromTest (R (k+1)) := by
  change M.fromTest (R (k+1)) - 0 = _
  rw [sub_zero]

def terminalValue (σ : ℝ) (R : ℕ → M.TestEntry) (p : Triple) : ℂ :=
  let k := p.1
  let t := scale L K k
  wideForm M.geometry D.V t (grid D.γ t p)
    (M.fromEntry (M.gramTileKernel .P D.hL K D.P σ k))
    (M.fromTest (R (k+1)))
    (M.fromEntry (M.gramTileKernel .S D.hL K D.S σ k))

omit [M.AxisLaws] in
theorem terminalFamily_value (σ : ℝ) (R : ℕ → M.TestEntry) (p : Triple) :
    (D.terminalFamily σ R).value p = D.terminalValue σ R p := by
  unfold IncidenceFamily.value
  rw [D.terminalFamily_H]
  rfl

end IncidenceGrid

set_option maxHeartbeats 850000 in
/-- Only the last residual costs a factor K+1. The comparison constant is uniform
in the dyadic base, the finite grid, the threshold and the residual bound. -/
theorem terminalCost :
    ∃ C ≥ (0:ℝ), ∀ {ℓ L K N : ℕ}, L = 2^ℓ → scale L K 0 ≤ N →
      ∀ D : M.IncidenceGrid L K,
      M.entrySupported (M.matrixBox N) D.P → (∀ p, ‖D.P p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) D.S → (∀ p, ‖D.S p‖ ≤ 1) →
      ∀ {σ A θ : ℝ}, 0 < σ → 0 ≤ A → 0 ≤ θ → ∀ (R : ℕ → M.TestEntry),
      (∀ k ≤ K, M.CellResidual (markDepth ℓ K k) (R (k+1)) (A*θ)) →
      (∑ p ∈ D.R, ‖D.terminalValue σ R p‖) ≤ C*A*((K:ℝ)+1)*θ*M.bandVolume N := by
  obtain ⟨B,hB⟩ := M.exists_incidenceRadius
  obtain ⟨c,hc,hw⟩ := M.window_residual_mark
  have hm := M.incidenceCubeMass_pos hB.1
  refine ⟨2*M.incidenceCubeMass B*c,by positivity,?_⟩
  intro ℓ L K N hb hN D hp hp' hs hs' σ A θ hσ ha hθ R hr
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have ht : ∀ k ≤ K, ∀ p ∈ (D.terminalFamily σ R).tests k, ∀ ξ,
      ‖(D.terminalFamily σ R).T k p ξ‖ ≤ c*(A*θ) := by
    intro k hk p _ ξ
    rw [IncidenceFamily.T,D.terminalFamily_H]
    exact hw D.hL hb K k (mul_nonneg ha hθ) (hr k hk) _ ξ _
  have h := (D.terminalFamily σ R).terminal_sum hB D.hL (mul_nonneg hc (mul_nonneg ha hθ))
    hv hv ht (fun _ hk => M.gramWindowEnergy .P D.hL hN D.P hp hp' hσ hk)
      (fun _ hk => M.gramWindowEnergy .S D.hL hN D.S hs hs' hσ hk)
  simp_rw [D.terminalFamily_value] at h
  exact h.trans_eq (by ring)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
namespace GradedModel.IncidenceGrid

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (D : M.IncidenceGrid L K)

def inputValue (p : Triple) : ℂ :=
  let k := p.1
  let t := scale L K k
  wideForm M.geometry D.V t (grid D.γ t p)
    (M.fromEntry D.P) (M.fromTest (D.H (k+1))) (M.fromEntry D.S)

def inputCost := ∑ p ∈ D.R, ‖D.inputValue p‖

omit [M.AxisLaws] in
theorem inputCost_form {N : ℕ} (hp : InBox M.geometry N (M.fromEntry D.P))
    (hv : M.geometry.vertical N ⊆ D.V) :
    D.inputCost = ∑ p ∈ D.R, ‖form M.geometry N (scale L K p.1) (grid D.γ (scale L K p.1) p)
      (M.fromEntry D.P) (M.fromTest (D.H (p.1+1))) (M.fromEntry D.S)‖ := by
  refine sum_congr rfl fun p _ => ?_
  rw [form_eq_wideForm_of_inBox hp hv]
  rfl

def remainder (n : ℕ) (p : Triple) : ℂ :=
  D.terminalValue (((2:ℝ)^n)⁻¹) (D.residual n) p

def remainderCost (n : ℕ) := ∑ p ∈ D.R, ‖D.remainder n p‖

omit [M.AxisLaws] in
theorem remainder_zero (hp : ∀ p, ‖D.P p‖ ≤ 1) (hs : ∀ p, ‖D.S p‖ ≤ 1)
    (hi : ∀ k ≤ K, D.C 0 (k+1) = 0) (p : Triple) (h : p ∈ D.R) :
    D.remainder 0 p = D.inputValue p := by
  unfold remainder terminalValue
  simp only [pow_zero,inv_one,gramTileKernel,M.truncateLevels_one .P D.hL K D.P hp,
    M.truncateLevels_one .S D.hL K D.S hs,residual,hi _ (D.level p h),sub_zero]
  rfl

set_option maxHeartbeats 800000 in
/-- The previous residual appears with both tile bands. Only the third term changes lists. -/
theorem remainder_sub (n : ℕ) (p : Triple) :
    D.remainder n p - D.remainder (n+1) p =
      D.firstValue n p + D.secondValue n p + (D.family n).value p := by
  have he : ((2:ℝ)^n)⁻¹ = 2*maskBand n := by
    rw [maskBand,pow_succ,mul_inv_rev,mul_inv_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [remainder,remainder,he,D.summand]
  let k := p.1
  let t := scale L K k
  let P (s) := M.fromEntry (M.gramTileKernel .P D.hL K D.P s k)
  let S (s) := M.fromEntry (M.gramTileKernel .S D.hL K D.S s k)
  let H (i) := M.fromTest (D.residual i (k+1))
  let s := maskBand n
  let a := grid D.γ t p
  change wideForm M.geometry D.V t a (P (2*s)) (H n) (S (2*s)) -
      wideForm M.geometry D.V t a (P s) (H (n+1)) (S s) =
    wideForm M.geometry D.V t a (P (2*s) - P s) (H n) (S (2*s)) +
    wideForm M.geometry D.V t a (P s) (H n) (S (2*s) - S s) +
    wideForm M.geometry D.V t a (P s) (H n - H (n+1)) (S s)
  rw [wideForm_sub_left,wideForm_sub_right,wideForm_sub_middle]
  ring

theorem remainder_step (n : ℕ) :
    D.remainderCost n ≤ D.remainderCost (n+1) + (D.firstCost n + D.secondCost n + D.cost n) := by
  unfold remainderCost firstCost secondCost cost
  simp only [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have he := D.remainder_sub n p
  rw [sub_eq_iff_eq_add] at he
  rw [he,add_comm _ (D.remainder (n+1) p)]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)))

theorem telescope (hp : ∀ p, ‖D.P p‖ ≤ 1) (hs : ∀ p, ‖D.S p‖ ≤ 1)
    (hi : ∀ k ≤ K, D.C 0 (k+1) = 0) (N : ℕ) :
    D.inputCost ≤ D.remainderCost N +
      ∑ n ∈ range N, (D.firstCost n + D.secondCost n + D.cost n) := by
  induction N with
  | zero =>
    rw [range_zero,sum_empty,add_zero,inputCost,remainderCost]
    exact le_of_eq (sum_congr rfl fun p h => congrArg norm (D.remainder_zero hp hs hi p h).symm)
  | succ N ih =>
    rw [sum_range_succ]
    exact ih.trans ((add_le_add (D.remainder_step N) le_rfl).trans_eq (by ring))

end GradedModel.IncidenceGrid

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

def familyError (m l₀ : ℕ) (J b τ g δ : ℝ) (n : ℕ) :=
  let θ := thresholdSchedule m l₀ (n+1)
  if n+1 ≤ l₀ then Real.sqrt J else
    θ*(1+Real.log (2*J/θ)) + (J/θ)^b * (maskBand n)^τ + (J/θ)^g * (maskBand n)^δ

def familyBudget (m l₀ : ℕ) (J b g : ℝ) :=
  (l₀:ℝ)*Real.sqrt J +
    ((m:ℝ)*(4+(Real.log 3)⁻¹)*Real.log (2+J) + 2*(m:ℝ)*(2:ℝ)^b + 2*(m:ℝ)*(2:ℝ)^g)

def familyConstant (m : ℕ) (b g : ℝ) :=
  (m:ℝ)*(2/Real.log 2+1/Real.log 3) + (m:ℝ)*(4+(Real.log 3)⁻¹) +
    (2*(m:ℝ)*(2:ℝ)^b + 2*(m:ℝ)*(2:ℝ)^g) / Real.log 3

theorem familyParameter (b g : ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ b+1 < (m:ℝ)*τ ∧ g+1 < (m:ℝ)*δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (max ((b+1)/τ) ((g+1)/δ)))
  obtain ⟨h,h₁,h₂⟩ := (max_lt_iff.trans (and_congr_right fun _ => max_lt_iff)).mp hm
  exact ⟨m,by exact_mod_cast h,(div_lt_iff₀ hτ).mp h₁,(div_lt_iff₀ hδ).mp h₂⟩

theorem maskBand_sigmaPower (n : ℕ) (τ : ℝ) :
    (maskBand n)^τ = sigmaPower τ (n+1) := by
  rw [maskBand,sigmaPower_eq,one_div,inv_pow]

theorem familySeries {m : ℕ} (hm : 0 < m) (l₀ N : ℕ) {J b τ g δ : ℝ}
    (hJ : 1 ≤ J) (hτ : 0 < τ) (hδ : 0 < δ)
    (hb : b+1 < (m:ℝ)*τ) (hg : g+1 < (m:ℝ)*δ)
    (hs : J^b*sigmaPower τ l₀ ≤ 1) (hr : J^g*sigmaPower δ l₀ ≤ 1) :
    (∑ n ∈ range (l₀+N), familyError m l₀ J b τ g δ n) ≤ familyBudget m l₀ J b g := by
  have hi : (∑ n ∈ range l₀, familyError m l₀ J b τ g δ n) = (l₀:ℝ)*Real.sqrt J := by
    calc
      _ = ∑ _ ∈ range l₀, Real.sqrt J :=
        sum_congr rfl fun n hn => ite_eq_left (Nat.succ_le_of_lt (mem_range.mp hn))
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [sum_range_add,hi,familyBudget]
  refine add_le_add le_rfl ?_
  have he (n : ℕ) : familyError m l₀ J b τ g δ (l₀+n) =
      let θ := thresholdSchedule m l₀ (l₀+(n+1))
      θ*(1+Real.log (2*J/θ)) + (J/θ)^b*sigmaPower τ (l₀+(n+1)) +
        (J/θ)^g*sigmaPower δ (l₀+(n+1)) := by
    simp only [familyError,ite_eq_right (show ¬ l₀+(n+1) ≤ l₀ by omega),maskBand_sigmaPower,Nat.add_assoc]
  simp only [he,sum_add_distrib]
  exact add_le_add (add_le_add (thetaSeries hm l₀ N hJ) (powerSeries hm l₀ N hJ hτ hb hs))
    (powerSeries hm l₀ N hJ hδ hg hr)

theorem familyConstant_nonneg (m : ℕ) (b g : ℝ) : 0 ≤ familyConstant m b g := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold familyConstant
  positivity

theorem familyBudget_le {m l₀ : ℕ} {J : ℝ} (hJ : 1 ≤ J)
    (hl : l₀ ≤ thresholdStart m J) (b g : ℝ) :
    familyBudget m l₀ J b g ≤ familyConstant m b g * Real.sqrt J * Real.log (2+J) := by
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Real.log 3 ≤ Real.log (2+J) := Real.log_le_log (by norm_num) (by linarith)
  have hr : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr hJ
  have h := mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hl).trans (thresholdStart_le hJ)) (Real.sqrt_nonneg J)
  let A := (m:ℝ)*(4+(Real.log 3)⁻¹)
  let B := 2*(m:ℝ)*(2:ℝ)^b + 2*(m:ℝ)*(2:ℝ)^g
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hlog' : 0 ≤ Real.log (2+J) := h₃.le.trans hlog
  have ha' : A * Real.log (2+J) ≤ A * Real.sqrt J * Real.log (2+J) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hr) hlog'
  have hb' : B ≤ B / Real.log 3 * Real.sqrt J * Real.log (2+J) := by
    calc
      _ = B / Real.log 3 * Real.log 3 := (div_mul_cancel₀ _ h₃.ne').symm
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by positivity) hr) hlog h₃.le (by positivity)
  unfold familyBudget familyConstant
  unfold A at ha'
  unfold B at hb'
  linarith only [h,ha',hb']

end NilpotentActions
end

noncomputable section
open Finset Filter
open scoped Topology
namespace NilpotentActions

set_option maxHeartbeats 450000 in
theorem familyStep {m l₀ n : ℕ} {J b τ g δ U W V a c : ℝ}
    (hJ : 1 ≤ J) (hu : 0 ≤ U) (hw : 0 ≤ W) (hv : 0 ≤ V)
    (ha : let θ := thresholdSchedule m l₀ (n+1)
      a ≤ U*V*(if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^τ))
    (hc : let θ := thresholdSchedule m l₀ (n+1)
      c ≤ if n+1 ≤ l₀ then 0 else W*V*(θ*Real.log (2*J/θ)+(J/θ)^g*(maskBand n)^δ)) :
    a+c ≤ (U+W)*V*familyError m l₀ J b τ g δ n := by
  let θ := thresholdSchedule m l₀ (n+1)
  have hθ : 0 < θ := by unfold θ thresholdSchedule; positivity
  have hθ' : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hJ₀ := zero_lt_one.trans_le hJ
  have hlog := Real.log_nonneg ((one_le_div hθ).mpr (show θ ≤ 2*J by linarith))
  have hx : 0 ≤ (J/θ)^b*(maskBand n)^τ := by have := maskBand_pos n; positivity
  have hy : 0 ≤ (J/θ)^g*(maskBand n)^δ := by have := maskBand_pos n; positivity
  change a ≤ U*V*(if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^τ) at ha
  change c ≤ (if n+1 ≤ l₀ then 0 else W*V*(θ*Real.log (2*J/θ)+(J/θ)^g*(maskBand n)^δ)) at hc
  refine (add_le_add ha hc).trans ?_
  by_cases hn : n+1 ≤ l₀
  · simp only [familyError,ite_eq_left hn,add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hw) hv) (Real.sqrt_nonneg J)
  simp only [familyError,ite_eq_right hn]
  rw [add_mul U W,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hu hv))
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw hv))
  · change θ + _ ≤ θ*(1+Real.log (2*J/θ)) + (J/θ)^b*(maskBand n)^τ + (J/θ)^g*(maskBand n)^δ
    linarith only [mul_nonneg hθ.le hlog,hy]
  · change θ * _ + _ ≤ θ*(1+Real.log (2*J/θ)) + (J/θ)^b*(maskBand n)^τ + (J/θ)^g*(maskBand n)^δ
    linarith only [hθ,hx]

theorem familyLimit {m l₀ : ℕ} (hm : 0 < m) {J b τ g δ U W V T A : ℝ}
    (hJ : 1 ≤ J) (hu : 0 ≤ U) (hw : 0 ≤ W) (hv : 0 ≤ V)
    (hτ : 0 < τ) (hδ : 0 < δ) (hb : b+1 < (m:ℝ)*τ) (hg : g+1 < (m:ℝ)*δ)
    (hs : J^b*sigmaPower τ l₀ ≤ 1) (hr : J^g*sigmaPower δ l₀ ≤ 1)
    (a c : ℕ → ℝ)
    (ha : ∀ n, let θ := thresholdSchedule m l₀ (n+1)
      a n ≤ U*V*(if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^τ))
    (hc : ∀ n, let θ := thresholdSchedule m l₀ (n+1)
      c n ≤ if n+1 ≤ l₀ then 0 else W*V*(θ*Real.log (2*J/θ)+(J/θ)^g*(maskBand n)^δ))
    (ht : ∀ N, A ≤ T*thresholdSchedule m l₀ N + ∑ n ∈ range N, (a n+c n)) :
    A ≤ (U+W)*V*familyBudget m l₀ J b g := by
  have hlim : Tendsto (fun i => T*thresholdSchedule m l₀ (l₀+i) +
      (U+W)*V*familyBudget m l₀ J b g) atTop (𝓝 ((U+W)*V*familyBudget m l₀ J b g)) := by
    have h : Tendsto (fun i : ℕ => l₀+i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i l₀) tendsto_id
    simpa only [mul_zero,zero_add,Function.comp_def] using
      (tendsto_const_nhds (x := T) |>.mul ((tendsto_thresholdSchedule hm l₀).comp h)).add
        (tendsto_const_nhds (x := (U+W)*V*familyBudget m l₀ J b g))
  refine ge_of_tendsto hlim (Eventually.of_forall fun i => (ht (l₀+i)).trans ?_)
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left
    (familySeries hm l₀ i hJ hτ hδ hb hg hs hr) (by positivity : 0 ≤ (U+W)*V)))
  rw [mul_sum]
  exact sum_le_sum fun n _ => familyStep hJ hu hw hv (ha n) (hc n)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions
namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 1100000 in
/-- The block size m depends only on the two pairs of loss and decay exponents.
The terminal error is sent to zero after fixing the number K+1 of levels. -/
theorem familyCost (b g : ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∃ C ≥ (0:ℝ),
    ∀ {ℓ L K N l₀ : ℕ}, L = 2^ℓ → scale L K 0 ≤ N →
    ∀ {J U W A : ℝ}, 1 ≤ J → 0 ≤ U → 0 ≤ W → 0 ≤ A →
    ((J = 1 ∧ l₀ = 0) ∨ l₀ = thresholdStart m J) →
    ∀ D : M.IncidenceGrid L K,
    M.entrySupported (M.matrixBox N) D.P → (∀ p, ‖D.P p‖ ≤ 1) →
    M.entrySupported (M.matrixBox N) D.S → (∀ p, ‖D.S p‖ ≤ 1) →
    (∀ k ≤ K, D.C 0 (k+1) = 0) →
    (∀ n, ∀ k ≤ K, M.CellResidual (markDepth ℓ K k)
      (D.residual n (k+1)) (A*thresholdSchedule m l₀ n)) →
    (∀ n, let θ := thresholdSchedule m l₀ (n+1)
      D.firstCost n + D.secondCost n ≤ U*M.bandVolume N*
        (if n+1 ≤ l₀ then Real.sqrt J else θ+(J/θ)^b*(maskBand n)^τ)) →
    (∀ n, let θ := thresholdSchedule m l₀ (n+1)
      D.cost n ≤ if n+1 ≤ l₀ then 0 else
        W*M.bandVolume N*(θ*Real.log (2*J/θ)+(J/θ)^g*(maskBand n)^δ)) →
    D.inputCost ≤ (U+W)*C*M.bandVolume N*Real.sqrt J*Real.log (2+J) := by
  obtain ⟨m,hm,hb,hg⟩ := familyParameter b g hτ hδ
  refine ⟨m,hm,familyConstant m b g,familyConstant_nonneg m b g,?_⟩
  intro ℓ L K N l₀ hbase hn J U W A hj hu hw ha hl D hp hp' hs hs' hi hr hmat hinc
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hl' : l₀ ≤ thresholdStart m J := by
    rcases hl with h | h
    · rw [h.2]
      exact Nat.zero_le _
    · exact h.le
  have hstart {a ω : ℝ} (hω : 0 < ω) (h : a+1 < (m:ℝ)*ω) :
      J^a*sigmaPower ω l₀ ≤ 1 := by
    rcases hl with ⟨rfl,rfl⟩ | rfl
    · simp [sigmaPower]
    · exact thresholdStart_loss_le hj hω h
  obtain ⟨C,_,ht⟩ := M.terminalCost
  let T := C*A*((K:ℝ)+1)*M.bandVolume N
  have hsum (i : ℕ) : D.inputCost ≤ T*thresholdSchedule m l₀ i +
      ∑ n ∈ range i, (D.firstCost n+D.secondCost n+D.cost n) := by
    refine (D.telescope hp' hs' hi i).trans (add_le_add ?_ le_rfl)
    have hσ : 0 < ((2:ℝ)^i)⁻¹ := by positivity
    exact (ht hbase hn D hp hp' hs hs' hσ ha (incidence_schedule_pos m l₀ i).le
      (D.residual i) (hr i)).trans_eq (by unfold T; ring)
  have hbound := familyLimit hm hj hu hw hv hτ hδ hb hg (hstart hτ hb) (hstart hδ hg)
    (fun n => D.firstCost n+D.secondCost n) D.cost hmat hinc hsum
  refine hbound.trans ((mul_le_mul_of_nonneg_left (familyBudget_le hj hl' b g)
    (mul_nonneg (add_nonneg hu hw) hv)).trans_eq ?_)
  ring

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]

def IncidenceGrid.Charts (D : M.IncidenceGrid L K) (B : ℕ) (r : IncidenceRates)
    (W A J : ℝ) (N m l₀ : ℕ) : Prop :=
  ∃ D' : M.IncidenceGrid L K, D'.C = D.C ∧ D'.H = D.H ∧ (∀ n, D'.cost n = D.cost n) ∧
  ∀ n, l₀ < n+1 → ∀ u : ℕ, 0 < u →
    let θ := thresholdSchedule m l₀ (n+1)
    Nonempty ((D'.family n).ChartBounds B r (2*J/θ) (M.bandVolume N) θ (maskBand n) (W*A)
      (incidence_schedule_pos m l₀ (n+1)) u)

variable (M) [M.BracketLaws]

set_option maxHeartbeats 1700000 in
/-- W converts a cell estimate to a window estimate. Rates may depend on W.
The common threshold length is then fixed before any of the spatial levels. -/
theorem estimateGrid {ℓ : ℕ} (C : ℕ) (hL : 2 ≤ L) (hl : L = 2^ℓ) (hd : 0 < d)
    (hdiv : 2^d ∣ L) {A B E : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ W ≥ (0:ℝ), ∀ {R : ℕ}, M.IsIncidenceRadius R → ∀ r : IncidenceRates,
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∃ m : ℕ, 0 < m ∧ ∃ U ≥ (0:ℝ),
    ∀ {K N l₀ : ℕ} {J : ℝ}, 1 ≤ J → scale L K 0 ≤ N →
    ((J = 1 ∧ l₀ = 0) ∨ l₀ = thresholdStart m J) →
    ∀ (D : M.IncidenceGrid L K)
      (P : ∀ n, M.BandFactorization .P hL K N D.P (maskBand n))
      (S : ∀ n, M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel D.S) (maskBand n)),
      PlaneAllowed D.γ L K C D.q → D.SupportedLevels →
      M.entrySupported (M.matrixBox N) D.P → (∀ p, ‖D.P p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) D.S → (∀ p, ‖D.S p‖ ≤ 1) →
      (∀ k x z, ‖D.H k x z‖ ≤ 1) →
      (∀ x z, (∑ j ∈ range K, M.testDelta D.H (j+1) x z) ≤ 2*J) →
      M.JointActiveRows hL P S J β (planeLine L C) (M.matrixBox N) D.H →
      (∀ n ≤ l₀, D.C n = 0) →
      (∀ n, let α := thresholdSchedule m l₀ n
        M.ListSummary L ℓ K N D.H (D.C n) (A*α) (B*(J/α)^E) ∧
        M.swapAxes.ListSummary L ℓ K N (M.exchangeTest ∘ D.H) (M.exchangeTest ∘ D.C n)
          (A*α) (B*(J/α)^E)) →
      D.Charts R r W A J N m l₀ →
      D.inputCost ≤ U*M.bandVolume N*Real.sqrt J*Real.log (2+J) := by
  obtain ⟨W,hw,hw'⟩ := M.incidence_residuals
  refine ⟨W,hw,?_⟩
  intro R hR r
  obtain ⟨β,hβ,hβ',τ,hτ,V,hV,hmat⟩ := M.matrixStep C hL hl hd hdiv ha hb hE zero_le_one
  obtain ⟨g,Y,hy,hi⟩ := M.incidence_band_form hR r
  obtain ⟨m,hm,Z,hz,hfam⟩ := M.familyCost (matrixDegree E) (g:ℝ) hτ r.omega_pos
  refine ⟨β,hβ,hβ',m,hm,(V+Y)*Z,by positivity,?_⟩
  intro K N l₀ J hj hn hstart D P S hq hv hP hP' hS hS' hh hd' hact h0 ht hchart
  have hN : 1 ≤ N := (show 0 < scale L K 0 from pow_pos (by omega : 0 < L) _).trans_le hn
  have hvol : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hQ : ((M.matrixBox N).card:ℝ) ≤ 1*M.bandVolume N := by
    rw [one_mul]
    exact M.matrixBox_card_le hN
  have hinit (n) (hn' : n ≤ l₀) (k) (_ : k ≤ K) : D.C n (k+1) = 0 := by rw [h0 n hn']; rfl
  have hr (n) (k) (hk : k ≤ K) :
      M.CellResidual (markDepth ℓ K k) (D.residual n (k+1)) (A*thresholdSchedule m l₀ n) :=
    (ht n).1.residual k hk
  refine hfam hl hn hj hV hy.le ha hstart D hP hP' hS hS' (hinit 0 (Nat.zero_le _))
    hr (hmat (l₀ := l₀) hm hj hn D _ P S hq hv hP hP' hS hS' hh hd' hQ hact h0 ht) ?_
  intro n θ
  split
  next hn' => exact (D.initial hinit hn').le
  next hn' =>
    obtain ⟨D',hc',hh',hcost,hcharts⟩ := hchart
    have he := hw' (l₀ := l₀) (n := n) hl hm ha D' (fun i _ k hk => by
      rw [IncidenceGrid.residual,hc',hh']
      exact hr i k hk)
    rw [Real.rpow_natCast,← hcost n]
    exact hi hj (incidence_schedule_pos m l₀ (n+1)) (incidence_schedule_le _ _ _)
      (maskBand_pos n) (maskBand_le_one n) hvol (mul_nonneg hw ha) D'.hL (D'.family n) he
      (hcharts n (by omega))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

theorem matrixBox_subset {D N : ℕ} (h : D ≤ N) : M.matrixBox D ⊆ M.matrixBox N := by
  intro p hp
  rw [mem_matrixBox,mem_integerVerticalBox] at hp ⊢
  have hd : (D:ℤ) ≤ N := by exact_mod_cast h
  exact ⟨hp.1.trans hd,hp.2.1.trans hd,fun i =>
    (hp.2.2 i).trans (pow_le_pow_left₀ (by positivity) hd _)⟩

theorem shift_productPoint (x y : ℤ) (u : M.Vertical (R := ℤ)) :
    M.matrixPoint .S ((y,M.verticalShift (x,y) u),-x-y) =
      M.matrixPoint .P ((x,u),-x-y) := by
  rw [matrixPoint,matrixPoint,M.matrixPoint_factor,M.matrixPoint_factor]
  apply congrArg M.latticeReal
  change M.xAxis (-y-(-x-y))*M.yAxis y*((M.rowSwitchFactor (x,y)).val*u.val) =
    M.yAxis (-x-(-x-y))*M.xAxis x*u.val
  rw [M.rowSwitchFactor_val,show -y-(-x-y) = x by ring,show -x-(-x-y) = y by ring]
  dsimp only
  group

/-- One enlargement suffices for the two matrix supports and the incidence
kernel in second-row coordinates. It is independent of the test and the grid. -/
theorem shift_box :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (D : ℕ) (x y : ℤ) (u : M.Vertical (R := ℤ)),
      ((x,u),y) ∈ M.matrixBox D → ((y,M.verticalShift (x,y) u),x) ∈ M.matrixBox (R*D) := by
  let B := max 2 (M.gaugeConstant*(2*M.gaugeConstant+1))
  obtain ⟨R,hR⟩ := exists_nat_gt (max 1 (B*(M.productTileRadius*2)))
  have hR₁ : 1 ≤ R := by exact_mod_cast (le_max_left _ _).trans hR.le
  refine ⟨R,hR₁,?_⟩
  intro D x y u hp
  have hm := M.matrixBox_subset (show D ≤ 2*D by omega) hp
  obtain ⟨hx,hy,hu⟩ := (M.mem_matrixBox D _).mp hp
  have h' : ((x,u),-x-y) ∈ M.matrixBox (2*D) := by
    obtain ⟨hx',_,hu'⟩ := (M.mem_matrixBox _ _).mp hm
    refine (M.mem_matrixBox _ _).mpr ⟨hx',?_,hu'⟩
    change |-x-y| ≤ ((2*D:ℕ):ℤ)
    change |x| ≤ D at hx
    change |y| ≤ D at hy
    rw [abs_le] at hx hy ⊢
    omega
  have h := M.matrixBox_point_bound .P h'
  rw [← M.shift_productPoint x y u] at h
  have hr := M.productTileRadius_nonneg
  have hs := M.matrixPoint_mem_box .S _ (D := R*D) (by positivity) h (by
    have hb := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hR.le)
      (by positivity : 0 ≤ (D:ℝ))
    push_cast
    unfold B at hb
    linarith only [hb])
  have hle : D ≤ R*D := le_mul_of_one_le_left (by omega) hR₁
  obtain ⟨h₁,h₂,_⟩ := (M.mem_matrixBox _ _).mp (M.matrixBox_subset hle hp)
  exact (M.mem_matrixBox _ _).mpr ⟨h₂,h₁,((M.mem_matrixBox _ _).mp hs).2.2⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

def publicEntry : M.MatrixEntry ≃ (ℤ × ℤ × M.Vertical (R := ℤ)) where
  toFun p := (p.2,p.1.1,(M.verticalShift (p.2,p.1.1)).symm p.1.2)
  invFun p := ((p.2.1,M.verticalShift (p.1,p.2.1) p.2.2),p.1)
  left_inv p := by simp
  right_inv p := by simp

def toTest (H : Kernel (M.Vertical (R := ℤ))) : M.TestEntry :=
  fun x r => H x r.1 ((M.verticalShift (x,r.1)).symm r.2)

theorem fromTest_toTest (H : Kernel (M.Vertical (R := ℤ))) :
    M.fromTest (M.toTest H) = H := by
  funext x y u
  simp [fromTest,toTest]

theorem fromTest_maskTest (E : Finset M.MatrixEntry) (H : ℕ → M.TestEntry) (k : ℕ) :
    M.fromTest (M.maskTest E H k) =
      mask (E.map M.publicEntry.toEmbedding) (M.fromTest (H k)) := by
  funext x y u
  simp only [fromTest,maskTest,mask,mem_map_equiv]
  all_goals rfl

def testLevels (K : ℕ) (H : ℕ → Kernel (M.Vertical (R := ℤ))) : ℕ → M.TestEntry :=
  fun k => M.toTest (H (min (k-1) K))

theorem testLevels_apply {K k : ℕ} (H : ℕ → Kernel (M.Vertical (R := ℤ))) (hk : k ≤ K) :
    M.fromTest (M.testLevels K H (k+1)) = H k := by
  simp [testLevels,fromTest_toTest,min_eq_left hk]

theorem testLevels_variation {K : ℕ} {H : ℕ → Kernel (M.Vertical (R := ℤ))}
    {J : ℝ} (hv : Vary K H J) (x : ℤ) (r : M.IncidenceRow) :
    (∑ j ∈ range K, M.testDelta (M.testLevels K H) (j+1) x r) ≤ 2*J := by
  refine le_trans (le_of_eq ?_) (hv x r.1 ((M.verticalShift (x,r.1)).symm r.2))
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [testDelta,testLevels,toTest,Nat.add_sub_cancel,min_eq_left hj.le,
    min_eq_left (show j+1 ≤ K from hj)]

theorem toTest_box {D N : ℕ}
    (h : ∀ x y u, ((x,u),y) ∈ M.matrixBox D → ((y,M.verticalShift (x,y) u),x) ∈ M.matrixBox N)
    {H : Kernel (M.Vertical (R := ℤ))} (hf : InBox M.geometry D H) :
    (∀ x r, ‖M.toTest H x r‖ ≤ 1) ∧ (∀ x r, (r,x) ∉ M.matrixBox N → M.toTest H x r = 0) := by
  refine ⟨fun x r => (hf _ _ _).1,?_⟩
  intro x r hr
  by_contra he
  have hu := h x r.1 ((M.verticalShift (x,r.1)).symm r.2)
    ((M.mem_matrixBox _ _).mpr ((hf _ _ _).2 he))
  rw [Equiv.apply_symm_apply] at hu
  exact hr hu

theorem costLE_congr {K C L N : ℕ} {B : ℝ}
    {P S : Kernel (M.Vertical (R := ℤ))} {H G : ℕ → Kernel (M.Vertical (R := ℤ))}
    (hh : ∀ k ≤ K, H k = G k) (h : CostLE M.geometry N L K C P S H B) :
    CostLE M.geometry N L K C P S G B := by
  intro γ R hr
  refine le_trans (le_of_eq ?_) (h γ R hr)
  refine sum_congr rfl fun p hp => ?_
  rw [hh p.1 (hr p hp).1]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem CostLE.increase {ν : Type} {A : Geometry ν} {D L K C : ℕ} {P S : Kernel ν}
    {H : ℕ → Kernel ν} {B B' : ℝ} (h : CostLE A D L K C P S H B) (hb : B ≤ B') :
    CostLE A D L K C P S H B' := fun γ R hr => (h γ R hr).trans hb

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The testing inequality in the second-row coordinates. D is the radius used
by the public form, N the common radius of the three matrix supports. -/
def EntryTesting (L C : ℕ) : Prop :=
  ∃ U ≥ (0:ℝ), ∀ {D N K : ℕ}, 1 ≤ D → D ≤ N → scale L K 0 ≤ N →
    ∀ P S : M.EntryKernel, InBox M.geometry D (M.fromEntry P) →
    M.entrySupported (M.matrixBox N) P → (∀ p, ‖P p‖ ≤ 1) →
    M.entrySupported (M.matrixBox N) S → (∀ p, ‖S p‖ ≤ 1) →
    (∀ H : M.TestEntry, (∀ x r, ‖H x r‖ ≤ 1) →
      (∀ x r, (r,x) ∉ M.matrixBox N → H x r = 0) →
      CostLE M.geometry D L K C (M.fromEntry P) (M.fromEntry S)
        (fun _ => M.fromTest H) (U*M.bandVolume N)) ∧
    (∀ J : ℝ, 1 ≤ J → ∃ E : Finset M.MatrixEntry, (E.card:ℝ) ≤ U*M.bandVolume N/J ∧
      ∀ H : ℕ → M.TestEntry, (∀ k x r, ‖H k x r‖ ≤ 1) →
        (∀ k x r, (r,x) ∉ M.matrixBox N → H k x r = 0) →
        (∀ x r, (∑ j ∈ range K, M.testDelta H (j+1) x r) ≤ 2*J) →
        CostLE M.geometry D L K C (M.fromEntry P) (M.fromEntry S)
          (fun k => M.fromTest (M.maskTest E H (k+1)))
          (U*M.bandVolume N*Real.sqrt J*Real.log (2+J)))

theorem testingAt_of_entries {L : ℕ} (ht : ∀ C, 1 ≤ C → M.EntryTesting L C) :
    TestingAt M.geometry L := by
  intro C hC
  obtain ⟨U,hU,h⟩ := ht C hC
  obtain ⟨R,hR,hs⟩ := M.shift_box
  let A := U*M.matrixBallConstant M.productTileRadius*(R:ℝ)^M.homogeneousDimension
  have ha : 0 ≤ A := mul_nonneg (mul_nonneg hU
    (M.matrixBallConstant_nonneg M.productTileRadius_nonneg)) (by positivity)
  refine ⟨A+1,by positivity,?_⟩
  intro D K hD hk P S hp hs'
  let N := R*D
  have hN : D ≤ N := le_mul_of_one_le_left (by omega) hR
  have hb : U*M.bandVolume N ≤ (A+1)*(D:ℝ)^M.geometry.q := by
    change _ ≤ _ * (D:ℝ)^M.homogeneousDimension
    have he : U*M.bandVolume N = A*(D:ℝ)^M.homogeneousDimension := by
      unfold N bandVolume A
      rw [Nat.cast_mul,mul_pow]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hp₁,hp₂⟩ := inBox_entries (M := M) hp
  obtain ⟨hs₁,hs₂⟩ := inBox_entries (M := M) hs'
  obtain ⟨hfixed,hmoving⟩ := h hD hN (hk.trans hN) (M.kernelEntries P) (M.kernelEntries S) hp
    (fun p he => M.matrixBox_subset hN (hp₁ p he)) hp₂
    (fun p he => M.matrixBox_subset hN (hs₁ p he)) hs₂
  constructor
  · intro H hh
    obtain ⟨hu,hq⟩ := M.toTest_box (hs D) hh
    have hf := hfixed (M.toTest H) hu hq
    simp only [M.fromTest_toTest] at hf
    exact hf.increase hb
  · intro J hj
    have hJ := zero_lt_one.trans_le hj
    obtain ⟨E,he,hm⟩ := hmoving J hj
    refine ⟨E.map M.publicEntry.toEmbedding,?_,?_⟩
    · rw [card_map]
      exact he.trans (div_le_div_of_nonneg_right hb hJ.le)
    intro H hh hv
    have ht' (k : ℕ) := M.toTest_box (hs D) (hh (min (k-1) K) (min_le_right _ _))
    have hf := hm (M.testLevels K H) (fun k => (ht' k).1) (fun k => (ht' k).2)
      (M.testLevels_variation hv)
    have hlog : 0 ≤ Real.log (2+J) := Real.log_nonneg (by linarith)
    refine M.costLE_congr ?_ (hf.increase (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg J)) hlog))
    intro k hk'
    rw [M.fromTest_maskTest,M.testLevels_apply H hk']

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem enumerateFamilyIndices {C : ℕ} (hC : 1 ≤ C) (γ : Origins) (t : ℕ) :
    ∃ f : Fin (2*C+1) → ℤ, (∀ i, f i ∈ allowedFamilyIndices C t γ) ∧
      ∀ q ∈ allowedFamilyIndices C t γ, ∃ i, f i = q := by
  let S := allowedFamilyIndices C t γ
  obtain ⟨w,hw⟩ := allowedFamilyIndices_nonempty hC t γ
  let _ : Nonempty (↥S) := ⟨⟨w,hw⟩⟩
  have hs : Fintype.card (↥S) ≤ Fintype.card (Fin (2*C+1)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact allowedFamilyIndices_card C t γ
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let f := Function.invFun e
  refine ⟨fun i => (f i).val,fun i => (f i).property,?_⟩
  intro q hq
  exact ⟨e ⟨q,hq⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨q,hq⟩)⟩

/-- A fixed number of labels suffices simultaneously at all levels. Unused labels
are filled with allowed indices, including at the extra level K+1. -/
theorem familyPartition {L K C : ℕ} (hL : 2 ≤ L) (hC : 1 ≤ C) (γ : Origins)
    (R : Finset Triple) (hR : ∀ p ∈ R, Allowed L K C γ p) :
    ∃ (q : Fin (2*C+1) → ℕ → ℤ) (f : Triple → Fin (2*C+1)),
      (∀ i, PlaneAllowed γ L K C (q i)) ∧
      ∀ p ∈ R, p.1 ≤ K ∧ p.2.1+p.2.2.1+p.2.2.2 = q (f p) p.1 := by
  choose Q hQ he using fun k => enumerateFamilyIndices hC γ (scale L K k)
  have hm (p) (hp : p ∈ R) := (allowed_iff_family (by omega : 0 < L) γ p).mp (hR p hp)
  have hx (p) (hp : p ∈ R) : ∃ i, Q p.1 i = p.2.1+p.2.2.1+p.2.2.2 :=
    he p.1 _ (hm p hp).2
  choose! f hf using hx
  exact ⟨fun i k => Q k i,f,fun i k _ => hQ k i,fun p hp => ⟨(hm p hp).1,(hf p hp).symm⟩⟩

theorem costLE_of_planes {ν : Type} {A : Geometry ν} {N L K C : ℕ}
    {P S : Kernel ν} {H : ℕ → Kernel ν} {B : ℝ}
    (hL : 2 ≤ L) (hC : 1 ≤ C)
    (h : ∀ (γ : Origins) (q : ℕ → ℤ), PlaneAllowed γ L K C q →
      ∀ R : Finset Triple, (∀ p ∈ R, p.1 ≤ K) →
      (∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1) →
      (∑ p ∈ R, ‖form A N (scale L K p.1) (grid γ (scale L K p.1) p) P (H p.1) S‖) ≤ B) :
    CostLE A N L K C P S H ((2*(C:ℝ)+1)*B) := by
  intro γ R hR
  obtain ⟨q,f,hq,hf⟩ := familyPartition hL hC γ R hR
  have hm : ∀ p ∈ R, f p ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ : Fin (2*C+1), B := by
      refine sum_le_sum fun i _ => h γ (q i) (hq i) _
        (fun p hp => (hf p (mem_filter.mp hp).1).1) ?_
      intro p hp
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      rw [← hi]
      exact (hf p hp).2
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

def filledGrid {L K : ℕ} (hL : 2 ≤ L)
    (V : Finset M.SampleVertical) (P S : M.EntryKernel) (H : ℕ → M.TestEntry)
    (T : ℕ → ℕ → M.TestEntry) (γ : Origins) (q : ℕ → ℤ) (R : Finset Triple)
    (hk : ∀ p ∈ R, p.1 ≤ K) (hq : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1) :
    M.IncidenceGrid L K := ⟨hL,γ,q,R,hk,hq,V,P,S,H,T⟩

omit [M.AxisLaws] in
/-- Both the test H and the list sequence T are fixed before choosing the grid.
The public form at level k uses the test indexed by k+1. -/
theorem costLE_of_inputCost {L K C N : ℕ} {B : ℝ} (hL : 2 ≤ L) (hC : 1 ≤ C)
    (V : Finset M.SampleVertical) (P S : M.EntryKernel) (H : ℕ → M.TestEntry)
    (T : ℕ → ℕ → M.TestEntry) (hp : InBox M.geometry N (M.fromEntry P))
    (hv : M.geometry.vertical N ⊆ V)
    (h : ∀ (γ : Origins) (q : ℕ → ℤ), PlaneAllowed γ L K C q →
      ∀ (R : Finset Triple) (hk : ∀ p ∈ R, p.1 ≤ K)
        (hq : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1),
      (M.filledGrid hL V P S H T γ q R hk hq).inputCost ≤ B) :
    CostLE M.geometry N L K C (M.fromEntry P) (M.fromEntry S)
      (fun k => M.fromTest (H (k+1))) ((2*(C:ℝ)+1)*B) := by
  apply costLE_of_planes hL hC
  intro γ q hq R hk hpq
  let D := M.filledGrid hL V P S H T γ q R hk hpq
  exact (D.inputCost_form hp hv).symm.trans_le (h γ q hq R hk hpq)

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

def FullSupport {L K : ℕ} (D : M.IncidenceGrid L K) : Prop :=
  D.SupportedLevels ∧ ∀ σ k, k ≤ K+1 →
    M.EntryVerticalSupport D.V (M.truncateLevels .S D.hL K D.S σ k)

def ScheduledCharts (L ℓ C : ℕ) (A B E W : ℝ) : Prop :=
  ∃ R : ℕ, M.IsIncidenceRadius R ∧ ∃ r : IncidenceRates,
    ∀ {K N m l₀ : ℕ} {J : ℝ}, 0 < m → 1 ≤ J → scale L K 0 ≤ N →
    ∀ D : M.IncidenceGrid L K,
      PlaneAllowed D.γ L K C D.q → M.FullSupport D →
      M.entrySupported (M.matrixBox N) D.P → (∀ p, ‖D.P p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) D.S → (∀ p, ‖D.S p‖ ≤ 1) →
      M.BoxTest K N J D.H →
      ∀ T : M.ScheduledLists L ℓ K N m l₀ A B E J D.H,
      (∀ i, D.C i = (T.W i).C) → D.Charts R r W A J N m l₀

set_option maxHeartbeats 1600000 in
/-- A single choice of the schedule parameters works for all grids and all
tests after the common mask. The initial segment length may depend on J. -/
theorem grid_estimate_uniform {L ℓ C : ℕ} (hL : 2 ≤ L) (hl : L = 2^ℓ) (hd : 0 < d)
    (hC : 1 ≤ C) (hdiv : 2^d ∣ L) {A B E : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E)
    (hc : ∀ W ≥ (0:ℝ), M.ScheduledCharts L ℓ C A B E W) :
    ∃ β > (0:ℝ), β ≤ 1/2 ∧ ∃ m : ℕ, 0 < m ∧ ∃ U ≥ (0:ℝ),
    ∀ {D N K l₀ : ℕ} {J : ℝ}, 1 ≤ J → D ≤ N → scale L K 0 ≤ N →
      ((J = 1 ∧ l₀ = 0) ∨ l₀ = thresholdStart m J) →
    ∀ {F G : M.EntryKernel} (P : ∀ n, M.BandFactorization .P hL K N F (maskBand n))
      (S : ∀ n, M.swapAxes.BandFactorization .P hL K N (M.exchangeKernel G) (maskBand n)),
      InBox M.geometry D (M.fromEntry F) →
      M.entrySupported (M.matrixBox N) F → (∀ p, ‖F p‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) G → (∀ p, ‖G p‖ ≤ 1) →
      ∀ H, M.BoxTest K N J H →
      M.JointActiveRows hL P S J β (planeLine L C) (M.matrixBox N) H →
      Nonempty (M.ScheduledLists L ℓ K N m l₀ A B E J H) →
      CostLE M.geometry D L K C (M.fromEntry F) (M.fromEntry G) (fun k => M.fromTest (H (k+1)))
        (U*M.bandVolume N*Real.sqrt J*Real.log (2+J)) := by
  obtain ⟨W,hw,h⟩ := M.estimateGrid C hL hl hd hdiv ha hb he
  obtain ⟨R,hR,r,hc'⟩ := hc W hw
  obtain ⟨β,hβ,hβ',m,hm,U,hu,hgrid⟩ := h hR r
  refine ⟨β,hβ,hβ',m,hm,(2*(C:ℝ)+1)*U,by positivity,?_⟩
  intro D N K l₀ J hj hdN hn hs F G P S hp hf hf' hg hg' H hh hact ht
  obtain ⟨T⟩ := ht
  obtain ⟨V,hv,hV⟩ := M.commonVerticalSupport hL hn
  have hsub : M.geometry.vertical D ⊆ V := by
    intro u hu
    apply hv
    exact (M.mem_integerVerticalBox _ _).mpr (fun i =>
      ((M.mem_integerVerticalBox _ _).mp hu i).trans
        (pow_le_pow_left₀ (by positivity) (Int.ofNat_le.mpr hdN) _))
  rw [mul_assoc (2*(C:ℝ)+1),mul_assoc (2*(C:ℝ)+1),mul_assoc (2*(C:ℝ)+1)]
  refine M.costLE_of_inputCost hL hC V F G H (fun i => (T.W i).C) hp hsub ?_
  intro γ q hq I hk hi
  let D' := M.filledGrid hL V F G H (fun i => (T.W i).C) γ q I hk hi
  have hsup : M.FullSupport D' := ⟨hV .P F hf,hV .S G hg⟩
  exact hgrid hj hn hs D' P S hq hsup.1 hf hf' hg hg' hh.1 hh.2.2 hact T.zero
    (fun i => ⟨T.first i,T.second i⟩) (hc' hm hj hn D' hq hsup hf hf' hg hg' hh T (fun _ => rfl))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]

set_option maxHeartbeats 2000000 in
theorem entries_of_charts {L ℓ C : ℕ} (hl : L = 2^ℓ) (hd : 0 < d)
    (hC : 1 ≤ C) (ha : RatioArithmetic d L)
    (hf : M.RatioFactorization L) (hg : M.swapAxes.RatioFactorization L)
    (hc : ∀ A ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ E ≥ (0:ℝ), ∀ W ≥ (0:ℝ),
      M.ScheduledCharts L ℓ C A B E W) : M.EntryTesting L C := by
  obtain ⟨A,hA,B,hB,E,hE,hdata⟩ := M.bandData
  obtain ⟨β,hβ,hβ',m,hm,U,hu,hgrid⟩ := M.grid_estimate_uniform ha.large hl hd hC ha.divides
    (zero_le_one.trans hA) (zero_le_one.trans hB) hE (hc _ hA _ hB _ hE)
  let X := M.jointMaskCost L (planeLine L C)*(1-maskRatio β)⁻¹
  let Y := max X (max U (U*Real.log (2+1)))
  have hU : U ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hx : X ≤ Y := le_max_left _ _
  have hy : U*Real.log (2+1) ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Y,hu.trans hU,?_⟩
  intro D N K hD hdN hn F G hp hF hF' hG hG'
  obtain ⟨P,S,_,hfixed,hmove⟩ := hdata ha.large hl hf hg hn F G hF hF' hG hG' hβ (planeLine L C)
  have hvol : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  constructor
  · intro H hh hs
    obtain ⟨hact,ht⟩ := hfixed H hh hs
    have hh' : M.BoxTest K N 1 (fun _ => H) := ⟨fun _ => hh,fun _ => hs,by simp [testDelta]⟩
    have hh'' := hgrid (l₀ := 0) le_rfl hdN hn (Or.inl ⟨rfl,rfl⟩) P S hp hF hF' hG hG'
      _ hh' hact (ht hm)
    refine hh''.increase ?_
    rw [Real.sqrt_one,mul_one,mul_right_comm U]
    exact mul_le_mul_of_nonneg_right hy hvol
  · intro J hj
    have hJ := zero_lt_one.trans_le hj
    obtain ⟨T,_,hc',hh⟩ := hmove hj
    refine ⟨T,hc'.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx hvol) hJ.le),?_⟩
    intro H hH hs hv
    obtain ⟨hact,hh',ht⟩ := hh H ⟨hH,hs,hv⟩
    have h := hgrid hj hdN hn (Or.inr rfl) P S hp hF hF' hG hG' _ hh' hact (ht hm _)
    exact h.increase (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hU hvol) (Real.sqrt_nonneg _)) (Real.log_nonneg (by linarith)))

theorem testing_of_scheduled_charts (hd : 2 ≤ d)
    (h : ∃ n₀ : ℕ, ∀ ℓ ≥ n₀, ∀ C ≥ 1, ∀ A ≥ (1:ℝ), ∀ B ≥ (1:ℝ),
      ∀ E ≥ (0:ℝ), ∀ W ≥ (0:ℝ), M.ScheduledCharts (2^ℓ) ℓ C A B E W) :
    Testing M.geometry := by
  obtain ⟨a,ha,_,_,h₁⟩ := M.validRatios
  obtain ⟨b,hb,_,_,h₂⟩ := M.swapAxes.validRatios
  obtain ⟨n₀,hn⟩ := h
  refine ⟨max n₀ (max a b),show d ≤ _ by omega,?_⟩
  intro ℓ hℓ
  obtain ⟨har,hf,_,_⟩ := h₁ ℓ (by omega)
  obtain ⟨_,hg,_,_⟩ := h₂ ℓ (by omega)
  exact M.testingAt_of_entries fun C hC =>
    M.entries_of_charts rfl (by omega) hC har hf hg (hn ℓ (by omega) C hC)

end NilpotentActions.GradedModel
end
