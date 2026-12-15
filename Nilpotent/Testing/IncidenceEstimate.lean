module

public import Nilpotent.Testing.FineScales

/-!
# The incidence estimate for two adjacent test approximations

The two lists have accuracies θ and θ′ with θ ≤ θ′ ≤ 2θ. The singular value
threshold σ is independent of these accuracies. The exponent in the saving
is chosen before the scale ratio, the offsets and the list budgets.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel
variable {d B L ℓ K N r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]

namespace IncidenceGrid
variable (D : M.IncidenceGrid L K)

def IncludesRows (W : Finset M.IncidenceRow) :=
  (∀ x ∈ W, x.2 ∈ D.V) ∧
  (∀ h ∈ D.R, let t := scale L K h.1
    let a := grid D.γ t h
    ∀ y ∈ W, y.1-windowStart false a ∈ Ico (0:ℤ) t →
      y.2 ∈ M.geometry.incidenceOutputWindow D.V t a)

omit [M.AxisLaws] in
theorem includes_complete {n : BandLevel} {W : Finset M.IncidenceRow} (hi : D.IncludesRows W)
    {h : Triple} (hh : h ∈ D.R) {ξ : M.CutoffVertical}
    (hr : ∀ first, M.fittedRows B L K D.γ first h ξ ⊆ W) :
    (D.levelFamily n).paddedComplete B h ξ := by
  refine ⟨fun x hx => hi.1 x (hr true hx),?_⟩
  intro y hy
  exact hi.2 h hh y (hr false hy)
    ((M.mem_translatedRows B false _ (truncationScale_pos D.hL K h.1) ξ y).mp hy).1

variable {a b a' b' : ℝ} (U : M.ListResult ℓ K N D.H a b) (V : M.ListResult ℓ K N D.H a' b')
    (hr : b+b' ≤ r) (W : Finset M.MatrixEntry) (A : ℝ)

omit [M.AxisLaws] in
theorem selection_complete (n : BandLevel) (hi : D.IncludesRows (W.image Prod.fst)) :
    ∀ h ∈ D.R, ∀ ξ, (U.selection V W A B L D.γ hr).good h ξ →
      (D.levelFamily n).paddedComplete B h ξ :=
  fun h hh ξ hg => D.includes_complete hi hh (U.selection_rows V hr W A D.hL h ξ hg)

theorem selection_near (hl : L = 2^ℓ) (hB : M.IsIncidenceRadius B) (ha : M.originWindowRadius B ≤ A) :
    (U.selection V W A B L D.γ hr).Agrees U V D.R := by
  refine GridSelection.agrees_of_near _ U V hB D.hL ?_
  intro h hh ξ hg e he
  exact U.selection_agrees V hr W A hl D.hL ha h (D.level h hh) ξ hg e he

omit [M.AxisLaws] in
theorem selection_common (hl : L = 2^ℓ) (m₀ C₀ : ℕ) (ha : M.fitSelectionRadius B m₀ C₀ ≤ A) :
    ∀ first, FitTests.Common (U.changeLists V) (W.image Prod.fst) first m₀
      (U.selection V W A B L D.γ hr) D.R B C₀ :=
  U.fit_common V _ m₀ _ D.level ha
    (fun h _ ξ hg => U.selection_rows V hr W A D.hL h ξ hg)
    (fun h hh ξ hg => U.selection_agrees V hr W A hl D.hL le_rfl h (D.level h hh) ξ hg)

omit [M.AxisLaws] in
theorem selection_products :
    ∀ h ∈ D.R, ∀ ξ, (U.selection V W A B L D.γ hr).good h ξ → ∀ first,
      M.physicalProduct B first (grid D.γ (scale L K h.1) h) (scale L K h.1) ξ ⊆ W :=
  fun _ _ ξ hg => hg.1 ξ (M.verticalOriginCube_partition ξ).choose_spec.1

end IncidenceGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B L ℓ K r : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance fitLiftSupplyIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 1300000 in
theorem padded_fitted_supply (hB : M.IsIncidenceRadius B) (C₀ : ℕ)
    (hL : 2 ≤ L) (hl : L = 2^ℓ) (hquart : M.RatioQuartic L) :
    ∃ A ≥ (0:ℝ), ∀ {K N : ℕ} {n : BandLevel} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    ∀ {J θ θ' P E Y Z : ℝ}, 1 ≤ J → ∀ hθ : 0 < θ, θ ≤ 1 → θ ≤ θ' → 0 ≤ P → 0 ≤ E →
    ∀ (W : M.ListResult ℓ K N D.H Y (P*(J/θ)^E)) (V : M.ListResult ℓ K N D.H Z (P*(J/θ')^E)),
    D.C (n.i+1) = W.C → D.C n.i = V.C →
    let r := ⌈P*(J/θ)^E⌉₊ + ⌈P*(J/θ')^E⌉₊
    let c := Fintype.card (Option M.verticalIndices)
    ∀ (G : M.GridSelection L K r D.γ), G.Agrees W V D.R →
    (∀ h ∈ D.R, ∀ ξ, G.good h ξ → (D.levelFamily n).paddedComplete B h ξ) →
    ∀ (rates : IncidenceRates), ⌈E⌉₊*6+1 ≤ rates.B → 2*(c+1) ≤ rates.B →
      A*(2*(P+1))^6 ≤ rates.C →
    ∀ b C p u : ℕ, let hη := wholeEta_pos hθ r (2^u) c c
    ((D.levelFamily n).paddedDesign G B b u).fittedCost B C p u hη ≤
      ENNReal.ofReal (rates.R (2*J/θ) (2^u)*n.σ*M.bandVolume N) := by
  obtain ⟨A,hA,H⟩ := M.grid_fitted_supply hB C₀ hL hl hquart
  refine ⟨A,hA,?_⟩
  intro K N n D hd J θ θ' P E Y Z hj ht ht' hpair hp he W V hw hv r c G hg hc
    rates hr hr' ha b C p u hη
  refine H (n := n) D hd.scale_le hd.P hd.p hd.S hd.s hd.allowed hj ht ht' hpair hp he W V G hg
    rates hr hr' ha ((D.levelFamily n).paddedDesign G B b u) C p u ?_
  have hh : D.padR n = W.fitTest V := by
    funext k
    rw [IncidenceGrid.padR,hw,hv]
    rfl
  rw [← hh]
  exact D.padded_fitted n G hB b C p u hη hc

set_option maxHeartbeats 700000 in
theorem IncidenceGrid.principal_sample_le {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    (D : M.IncidenceGrid L K) (n : BandLevel) (G : M.GridSelection L K r D.γ)
    (hB : 0 < B) (b u : ℕ) (h : Triple) (ξ : M.CutoffVertical)
    (hc : (D.levelFamily n).paddedComplete B h ξ) :
    ‖(G.fullSample B b u (D.padP n) (D.padS n) (D.padR n) hB D.hL h ξ).T‖ ≤
      ‖(D.levelFamily n).T h.1 h ξ‖ := by
  rw [G.fullSample_norm]
  exact M.gridMiddle_window_norm (grid D.γ (scale L K h.1) h) (truncationScale_pos D.hL K h.1)
    ξ D.V hc.1 hc.2 (D.padR n h.1)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
variable {d B L K ℓ C₀ N u r : ℕ} {n : BandLevel} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance gridGainIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

namespace IncidenceGrid

set_option maxHeartbeats 1000000 in
def paddedPrincipal (D : M.IncidenceGrid L K) (hd : D.Inputs C₀ N) (hl : L = 2^ℓ) (he : 2 ∣ L)
    (hB : M.IsIncidenceRadius B) (H : M.GridAccuracy B) (F : M.GridFits H L C₀)
    {a b a' b' : ℝ} (U : M.ListResult ℓ K N D.H a b) (V : M.ListResult ℓ K N D.H a' b')
    (hU : D.C (n.i+1) = U.C) (hV : D.C n.i = V.C)
    (W : Finset M.IncidenceRow) (G : M.GridSelection L K r D.γ)
    (hg : G.Agrees U V D.R) (hfixed : G.FixedOnCubes D.R)
    (hcm : ∀ first, FitTests.Common (U.changeLists V) W first F.m₀ G D.R B C₀)
    (hcomp : ∀ h ∈ D.R, ∀ ξ, G.good h ξ → (D.levelFamily n).paddedComplete B h ξ)
    {X θ C H₀ Z : ℝ} {m : ℕ} (hu : 0 < u) (hθ : 0 < θ) (s : IncidenceRates)
    (hδ : s.δ = H.δ) (hε : s.ε = F.ε) (hX : 1 ≤ X)
    (hr : 1 ≤ (r:ℝ)) (hb : b+b' ≤ r) (hslots : (r:ℝ) ≤ Z*X^m)
    (hp : m*2 ≤ s.B) (hcost : F.F*(M.matrixBallConstant M.productTileRadius+1)*Z^2 ≤ s.C)
    (hexp : Fintype.card (Option M.verticalIndices)+1+H.b*M.rowDimension*d ≤ s.B)
    (hH₀ : 0 ≤ H₀) (hw : ∀ x y v, ‖M.incidenceCutoff x y v‖ ≤ H₀)
    (hun : (3*C+H₀+1)*(2*principalConstant F.E H.b) ≤ s.C)
    (happrox : r*H.E ≤ s.P X) :
    let c := Fintype.card (Option M.verticalIndices)
    let hη := wholeEta_pos hθ r (2^u) c c
    (D.levelFamily n).PrincipalControl s X (M.bandVolume N) θ (n.σ) C u hθ
      (((D.levelFamily n).paddedDesign G B H.b u).principalCost B H.C H.p u hη) := by
  intro c hη
  let R := D.R.filter fun h => h.1 ∈ IncidenceFamily.long L K H.C H.p u
  have hR : R ⊆ D.R := filter_subset _ _
  have hs : G.FixedOnCubes R := fun h hh => hfixed h (hR hh)
  have hcm' (first) : FitTests.Common (U.changeLists V) W first F.m₀ G R B C₀ :=
    ⟨fun h hh => (hcm first).rows h (hR hh),fun h hh => (hcm first).physical h (hR hh)⟩
  refine D.principalFromLists U V W G hd n H.b u hR hl he F.ha hB hcm' hs hθ s
    (by rw [hε]; exact F.kernel) F.hE F.hF hX hr hb hslots (hε.trans_le F.he) hp
    hcost hexp hH₀ hw hun (D.grid_principal_data hl hB H hu U V hU hV G hg hcomp s hδ happrox) ?_
  exact (D.padded_principal n G hB H.b H.C H.p u hη hcomp hu).le

end IncidenceGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d B L C₀ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance pricingIndex : Fintype M.Index := M.finiteIndex

def terminalFactor (H : M.GridAccuracy B) (D : ℝ) :=
  D*(H.p:ℝ)*resolutionConstant H.δ*2

structure GridPrice {H : M.GridAccuracy B} (F : M.GridFits H L C₀)
    (P E C D U V q H₀ : ℝ) (s : IncidenceRates) : Prop where
  delta : s.δ = H.δ
  epsilon : s.ε = F.ε
  direct : q ≤ s.p
  square : E+E ≤ s.B
  one : 1 ≤ s.B
  ceil : ⌈E⌉₊ ≤ s.B
  quadratic : ⌈E⌉₊*2 ≤ s.B
  fitted : ⌈E⌉₊*6+1 ≤ s.B
  eta : 2*(Fintype.card (Option M.verticalIndices)+1) ≤ s.B
  labels : Fintype.card (Option M.verticalIndices)+1+H.b*M.rowDimension*d ≤ s.B
  first : U ≤ s.C
  second : V*(2*(P+1))^6 ≤ s.C
  gain : F.F*(M.matrixBallConstant M.productTileRadius+1)*(2*(P+1))^2 ≤ s.C
  uniform : (3*C+H₀+1)*(2*principalConstant F.E H.b) ≤ s.C
  principal : 2*(P+1)*H.E ≤ s.C
  terminal : 2*(P+1)*terminalFactor H D ≤ s.C

theorem gridPrice_exists {H : M.GridAccuracy B} (F : M.GridFits H L C₀)
    (P E C D U V q H₀ : ℝ) (hq : 1 < q) (k : ℕ) (C₁ : ℝ) :
    ∃ s, GridPrice F P E C D U V q H₀ s ∧ s.p = q ∧ k ≤ s.B ∧ C₁ ≤ s.C := by
  let c := Fintype.card (Option M.verticalIndices)
  let b := k+⌈E+E⌉₊+⌈E⌉₊*6+1+2*(c+1)+(c+1+H.b*M.rowDimension*d)
  let Y := max (max (max 1 C₁) (max U (V*(2*(P+1))^6)))
    (max (max (F.F*(M.matrixBallConstant M.productTileRadius+1)*(2*(P+1))^2)
      ((3*C+H₀+1)*(2*principalConstant F.E H.b)))
      (max (2*(P+1)*H.E) (2*(P+1)*terminalFactor H D)))
  have hu : 0 < Y := zero_lt_one.trans_le
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  let s : IncidenceRates := ⟨q,F.ε,H.δ,Y,b,hq,F.hε,H.hd,hu⟩
  have h := (show Y ≤ s.C from le_rfl)
  unfold Y at h
  simp only [max_le_iff] at h
  obtain ⟨⟨⟨_,h₀⟩,hu',hv⟩,⟨hg,hw⟩,hp,ht⟩ := h
  refine ⟨s,⟨rfl,rfl,le_rfl,?_,?_,?_,?_,?_,?_,?_,hu',hv,hg,hw,hp,ht⟩,rfl,?_,h₀⟩
  · refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    dsimp [s,b]
    omega
  all_goals dsimp [s,b,c]; omega

theorem grid_linear_price {s : IncidenceRates} {X Y D : ℝ} {m r : ℕ}
    (hx : 1 ≤ X) (hr : (r:ℝ) ≤ Y*X^m) (hd : 0 ≤ D) (hm : m ≤ s.B)
    (hc : Y*D ≤ s.C) : r*D ≤ s.P X := by
  refine (mul_le_mul_of_nonneg_right hr hd).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul hc (pow_le_pow_right₀ hx hm) (by positivity) s.hc.le

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d B L C₀ N K u : ℕ} {n : BandLevel} {r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance finishIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

omit [M.AxisLaws] in
theorem grid_allowed (D : M.IncidenceGrid L K) (hq : PlaneAllowed D.γ L K C₀ D.q)
    (h : Triple) (hh : h ∈ D.R) : Allowed L K C₀ D.γ h := by
  let t := scale L K h.1
  have hk := D.level h hh
  have hq' := (mem_allowedFamilyIndices (truncationScale_pos D.hL K h.1) D.γ _).mp
    (hq h.1 (by omega))
  rw [← D.plane h hh] at hq'
  refine ⟨hk,?_⟩
  convert hq' using 2
  simp only [grid]
  ring

set_option maxHeartbeats 800000 in
theorem padded_finish (D : M.IncidenceGrid L K) (hd : D.Inputs C₀ N)
    (hB : M.IsIncidenceRadius B) (H : M.GridAccuracy B)
    {C θ X A η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hA : 0 ≤ A) (s : IncidenceRates)
    (hδ : s.δ = H.δ) (hloss : (r:ℝ)*terminalFactor H A ≤ s.P X)
    (G : M.GridSelection L K r D.γ)
    (hfixed : ∀ h ∈ D.R, ∀ ξ ξ', M.originCubeIndex ξ = M.originCubeIndex ξ' →
      (G.good h ξ ↔ G.good h ξ') ∧ G.A h ξ = G.A h ξ')
    (h : let T := (D.levelFamily n).paddedDesign G B H.b u
      let R := ENNReal.ofReal (s.R X (2^u)*(n.σ)^(2/s.p)*M.bandVolume N)
      (T.shortCost B H.C H.p u ≤ R ∧ T.badCost B H.C H.p u ≤ R) ∧
      T.fittedCost B H.C H.p u hη ≤ ENNReal.ofReal
        (s.R X (2^u)*n.σ*M.bandVolume N) ∧
      (∀ k, (T.chart B k).Approximates H.C (r*A) H.δ H.p) ∧
      Nonempty ((D.levelFamily n).PrincipalControl s X (M.bandVolume N) θ (n.σ) C u hθ
        (T.principalCost B H.C H.p u hη)) ∧
      Nonempty (FineControl s X (M.bandVolume N) (n.σ) u
        (T.fineCost B H.C H.p u hη))) :
    Nonempty ((D.levelFamily n).ChartBounds B s X (M.bandVolume N) θ (n.σ) C hθ u) := by
  obtain ⟨⟨hs,hb⟩,hf,hm,⟨hp⟩,⟨hg⟩⟩ := h
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  refine ⟨{
    I := M.GridLabel r (2^u)
    J := M.GridLabel r (2^u)
    A := (D.levelFamily n).paddedDesign G B H.b u
    C := H.C
    p := H.p
    hc := H.hc
    hp := H.hb.trans_le H.hbp
    η := η
    hη := hη
    regular := fun k _ => (D.levelFamily n).padded_regular G hfixed hB H.b u k
      (truncationScale_pos D.hL K k) H.p H.C hη
    short := hs
    exceptional := hb
    fitted := hf
    principal := hp
    E := r*A
    U := M.bandVolume N
    W := M.bandVolume N
    he := by positivity
    hu := hv
    hw := hv
    loss := ?_
    approx := ?_
    left := fun k hk => M.gramWindowEnergy .P D.hL hd.scale_le D.P hd.P hd.p (n.pos)
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
    right := fun k hk => M.gramWindowEnergy .S D.hL hd.scale_le D.S hd.S hd.s (n.pos)
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
    fine := hg
  }⟩
  · rw [hδ,← two_mul,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hv
    unfold terminalFactor at hloss
    simpa only [mul_assoc] using hloss
  · intro k _
    rw [hδ]
    exact hm k

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
variable {d L ℓ B : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
local instance scheduledIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def AdjacentListCharts (L ℓ C₀ : ℕ) (A P E W q ε : ℝ) : Prop :=
  ∃ B : ℕ, M.IsIncidenceRadius B ∧ ∃ s : IncidenceRates, s.p = q ∧ s.ε = ε ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧
  ∀ {K N : ℕ} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    D.IncludesRows ((M.matrixBox (D₀*N)).image Prod.fst) →
    ∀ (n : BandLevel) {J θ θ' : ℝ}, 1 ≤ J → ∀ ht : 0 < θ, θ ≤ 1 → θ ≤ θ' →
    ∀ (S : M.ListResult ℓ K N D.H (A*θ) (P*(J/θ)^E))
      (R : M.ListResult ℓ K N D.H (A*θ') (P*(J/θ')^E)),
      D.C (n.i+1) = S.C → D.C n.i = R.C → ∀ u : ℕ, 0 < u →
      Nonempty ((D.levelFamily n).ChartBounds B s (2*J/θ) (M.bandVolume N) θ n.σ (W*A) ht u)

set_option maxHeartbeats 2100000 in
theorem bandCharts_of_fine (hd : 0 < d) :
    ∃ q > (1:ℝ), ∃ ε > (0:ℝ), ∀ {L ℓ : ℕ}, 2 ≤ L → L = 2^ℓ → 2 ∣ L →
    M.RatioQuartic L → 2 < (L:ℝ)^((d:ℝ)⁻¹) →
    ∀ (C₀ : ℕ) {P E : ℝ}, 0 ≤ P → 0 ≤ E → ∀ A W : ℝ,
    (∀ {B : ℕ} (H : M.GridAccuracy B), M.IsIncidenceRadius B →
      ∀ (F : M.GridFits H L C₀) (D₀ : ℕ), 1 ≤ D₀ →
      ∃ k : ℕ, ∃ C : ℝ, ∀ s : IncidenceRates, s.δ = H.δ → s.ε = F.ε →
        k ≤ s.B → C ≤ s.C → F.ControlsFine ℓ D₀ P E s) →
    M.AdjacentListCharts L ℓ C₀ A P E W q ε := by
  obtain ⟨B,hB⟩ := M.exists_incidenceRadius
  obtain ⟨H⟩ := M.gridAccuracy hB
  obtain ⟨ε,hε,hgrid⟩ := M.gridFits hd hB.1 H
  obtain ⟨q,hq,hdirect'⟩ := M.grid_direct_cost hB
  refine ⟨q,hq,ε,hε,?_⟩
  intro L ℓ hL hl he hquart hRatio C₀ P E hP hE A W hFine
  obtain ⟨F,hFε⟩ := hgrid hL hRatio C₀
  obtain ⟨D₀,hD₀,hroom⟩ := M.chartRoom_exists hl hB.1 C₀
  obtain ⟨k,C,hfine⟩ := hFine H hB F D₀ hD₀
  let ρ := M.gridCoverRadius B C₀ F.m₀
  have h₁ : M.productTileRadius ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : M.physicalWindowRadius B C₀ ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : M.originWindowRadius B ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : M.fitSelectionRadius B F.m₀ C₀ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨U,_,hdirect⟩ := hdirect' C₀ H.C H.p h₁ h₂ hP hE
  obtain ⟨V,_,hfit⟩ := M.padded_fitted_supply hB C₀ hL hl hquart
  obtain ⟨D₁,hD₁,hmiddle⟩ := M.grid_padded_approximation hB H
  obtain ⟨H₀,hH₀,hcut⟩ := M.incidenceCutoff_bounded
  obtain ⟨s,hs,hsp,hk,hC⟩ := gridPrice_exists F P E (W*A) D₁ U V q H₀ hq k C
  have hfin : F.ControlsFine ℓ D₀ P E s := hfine s hs.delta hs.epsilon hk hC
  refine ⟨B,hB,s,hsp,hs.epsilon.trans hFε,D₀,hD₀,?_⟩
  intro K N D' hD hi n J θ θ' hj ht ht' hpair S R hS hR u hu
  let X := M.matrixBox (D₀*N)
  let b := P*(J/θ)^E
  let b' := P*(J/θ')^E
  let r := ⌈b⌉₊ + ⌈b'⌉₊
  let Z := 2*J/θ
  let c := Fintype.card (Option M.verticalIndices)
  obtain ⟨hlen,hslots⟩ := fitSlots_bounds hj ht ht' hpair hP hE
  have hlen' : b+b' ≤ (r:ℝ) := hlen
  have hZ : 1 ≤ Z := (le_div_iff₀ ht).mpr (by linarith)
  have hr : 1 ≤ (r:ℝ) :=
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (S.length 0 1)).trans
      ((le_add_of_nonneg_right (le_trans (by positivity) (R.length 0 1))).trans hlen')
  let G := S.selection R X ρ B L D'.γ hlen'
  have hcomp : ∀ h ∈ D'.R, ∀ ξ, G.good h ξ → (D'.levelFamily n).paddedComplete B h ξ :=
    D'.selection_complete S R hlen' X ρ n hi
  have hag : G.Agrees S R D'.R := D'.selection_near S R hlen' X ρ hl hB h₃
  have hcm : ∀ first, FitTests.Common (S.changeLists R) (X.image Prod.fst) first F.m₀ G D'.R B C₀ :=
    D'.selection_common S R hlen' X ρ hl F.m₀ C₀ h₄
  have hfix (h : Triple) (_ : h ∈ D'.R) (ξ ξ' : M.CutoffVertical)
      (e : M.originCubeIndex ξ = M.originCubeIndex ξ') :
      (G.good h ξ ↔ G.good h ξ') ∧ G.A h ξ = G.A h ξ' :=
    S.selection_fixed R hlen' X ρ h ξ ξ' e
  have hfixed : G.FixedOnCubes D'.R :=
    fun h hh ξ ξ' e => ⟨(hfix h hh ξ ξ' e).1,fun _ => (hfix h hh ξ ξ' e).2⟩
  have hterm : 0 ≤ terminalFactor H D₁ := by
    have := resolutionConstant_pos H.hd
    unfold terminalFactor
    positivity
  have hpay : (r:ℝ)*terminalFactor H D₁ ≤ s.P Z :=
    grid_linear_price hZ hslots hterm hs.ceil hs.terminal
  have happrox : (r:ℝ)*H.E ≤ s.P Z :=
    grid_linear_price hZ hslots H.he hs.ceil hs.principal
  let hη := wholeEta_pos ht r (2^u) c c
  refine D'.padded_finish hD hB H ht hη hD₁ s hs.delta hpay G hfix ?_
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact hdirect hl D' hD X (fun {K} => hroom (N := N) (K := K)) hj ht ht' hpair S R hS hR s
      hs.direct hs.square hs.one hs.first ((D'.levelFamily n).paddedDesign G B H.b u)
      (fun _ _ _ ha hb => ⟨ha,hb⟩)
  · exact hfit D' hD hj ht ht' hpair hP hE S R hS hR G hag hcomp s hs.fitted hs.eta hs.second
      H.b H.C H.p u
  · exact fun j => hmiddle hl D' S R hS hR G hag hcomp j u
  · exact ⟨D'.paddedPrincipal hD hl he hB H F S R hS hR _ G hag hfixed hcm hcomp hu ht s
      hs.delta hs.epsilon hZ hr hlen' hslots hs.quadratic hs.gain hs.labels hH₀ hcut hs.uniform happrox⟩
  · exact hfin D' hD hj ht ht' hpair S R G hfixed hcm
      (fun h hh ξ hg => D'.selection_products S R hlen' X ρ h hh ξ hg true) hcomp u hu

theorem scheduledCharts_of_fine (hd : 0 < d) (hL : 2 ≤ L) (hl : L = 2^ℓ) (he : 2 ∣ L)
    (hquart : M.RatioQuartic L) (hRatio : 2 < (L:ℝ)^((d:ℝ)⁻¹))
    (C₀ : ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (A W : ℝ)
    (hFine : ∀ {B : ℕ} (H : M.GridAccuracy B), M.IsIncidenceRadius B →
      ∀ (F : M.GridFits H L C₀) (D₀ : ℕ), 1 ≤ D₀ →
      ∃ k : ℕ, ∃ C : ℝ, ∀ s : IncidenceRates, s.δ = H.δ → s.ε = F.ε →
        k ≤ s.B → C ≤ s.C → F.ControlsFine ℓ D₀ P E s) :
    M.ScheduledCharts L ℓ C₀ A P E W := by
  obtain ⟨_,_,_,_,hbands⟩ := M.bandCharts_of_fine hd
  obtain ⟨B,hB,s,_,_,D₀,_,h⟩ :=
    hbands hL hl he hquart hRatio C₀ hP hE A W hFine
  refine ⟨B,hB,s,?_⟩
  intro K N m l₀ J hm hj hN D hq' hsup hp hp' hv hv' _ T hT
  let X := M.matrixBox (D₀*N)
  let D' := D.extend (X.image Prod.fst)
  have hD : D'.Inputs C₀ N :=
    ⟨hN,hp,hp',hv,hv',D.grid_allowed hq'⟩
  obtain ⟨hc,hx,hy⟩ := D.extend_valid hsup (X.image Prod.fst)
  have hi : D'.IncludesRows (X.image Prod.fst) := ⟨hx,hy⟩
  refine ⟨D',rfl,rfl,hc,?_⟩
  intro n _ u hu θ
  let θ' := thresholdSchedule m l₀ n
  have ht : 0 < θ := incidence_schedule_pos m l₀ _
  have ht' : θ ≤ 1 := incidence_schedule_le m l₀ _
  have hpair : θ ≤ θ' := (thresholdSchedule_succ hm).1
  exact h D' hD hi (.dyadic n) hj ht ht' hpair (T.W (n+1)) (T.W n) (hT _) (hT _) u hu

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
variable {d L ℓ : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws]
local instance concreteBandIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 1000000

/-- The incidence estimate. Integrate the absolute trace on the physical windows. The
matrix threshold is independent of the two list accuracies. -/
def IncidenceBandEstimate (L ℓ C₀ : ℕ) (A P E p ε₀ : ℝ) : Prop :=
  ∃ B : ℕ, M.IsIncidenceRadius B ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧
  ∃ b : ℕ, ∃ U > (0:ℝ),
  ∀ {K N : ℕ} (D : M.IncidenceGrid L K), D.Inputs C₀ N →
    D.IncludesRows ((M.matrixBox (D₀*N)).image Prod.fst) →
  ∀ {i : ℕ} {J θ θ' : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 → θ ≤ θ' → θ' ≤ 2*θ →
  ∀ (S : M.ListResult ℓ K N D.H (A*θ) (P*(J/θ)^E))
    (R : M.ListResult ℓ K N D.H (A*θ') (P*(J/θ')^E)),
    D.C (i+1) = S.C → D.C i = R.C →
  ∀ {ε σ : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ hσ : 0 < σ, ∀ hσ' : σ ≤ 1,
    let ω := min (2/p) (min (2*ε) 1)
    (D.levelFamily ⟨i,σ,hσ,hσ'⟩).integralCost B ≤
      ENNReal.ofReal (U*(θ*Real.log (2*J/θ)+(J/θ)^b*σ^ω)*M.bandVolume N)

theorem incidenceBand_at (hd : 0 < d) :
    ∃ p > (1:ℝ), ∃ ε₀ > (0:ℝ), ∀ {L ℓ : ℕ}, 2 ≤ L → L = 2^ℓ → 2 ∣ L →
    M.RatioQuartic L → 2 < (L:ℝ)^((d:ℝ)⁻¹) →
    ∀ (C₀ : ℕ) {A P E : ℝ}, 0 ≤ A → 0 ≤ P → 0 ≤ E →
    M.IncidenceBandEstimate L ℓ C₀ A P E p ε₀ := by
  obtain ⟨p,hp₀,ε₀,hε₀,hbands⟩ := M.bandCharts_of_fine hd
  refine ⟨p,hp₀,ε₀,hε₀,?_⟩
  intro L ℓ hL hl he hq hr C₀ A P E ha hp he'
  obtain ⟨W,hw,hwindow⟩ := M.window_residual_mark
  obtain ⟨B,hB,s,hsp,hse,D₀,hD₀,hc⟩ :=
    hbands hL hl he hq hr C₀ hp he' A W
      (fun {_} => M.grid_fine_supply hL hl he C₀ hp he')
  subst p ε₀
  obtain ⟨_,b,_,U,hu,hbound⟩ := M.incidence_band s
  refine ⟨B,hB,D₀,hD₀,b,U,hu,?_⟩
  intro K N D hD hi i J θ θ' hj ht ht' hpair hpair' S R hS hR ε σ _ hε hσ hσ' ω
  let n : BandLevel := ⟨i,σ,hσ,hσ'⟩
  have ht₀ := ht.trans_le hpair
  have htest (k : ℕ) (p : Triple) (h : p ∈ (D.levelFamily n).tests k) : k ≤ K := by
    obtain ⟨hx,hk⟩ := mem_filter.mp h
    exact hk ▸ D.level p hx
  have hres : (D.levelFamily n).ResidualBounds θ (W*A) := by
    constructor
    · intro k p hh ξ
      have h := hwindow D.hL hl K k (mul_nonneg ha ht₀.le) (R.residual k (htest k p hh))
        (grid D.γ (scale L K k) p) ξ D.V
      have hr' : D.C n.i = R.C := hR
      unfold IncidenceFamily.entries IncidenceGrid.levelFamily
      dsimp only
      rw [hr']
      refine h.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpair' (mul_nonneg hw ha)
    · intro k p hh ξ
      have h := hwindow D.hL hl K k (mul_nonneg ha ht.le) (S.residual k (htest k p hh))
        (grid D.γ (scale L K k) p) ξ D.V
      have hs' : D.C (n.i+1) = S.C := hS
      unfold IncidenceFamily.entries IncidenceGrid.levelFamily
      dsimp only
      rw [hs',mul_assoc]
      exact h
  obtain ⟨u,hu',_,hu''⟩ := hbound hj ht ht'
  obtain ⟨hchart⟩ := hc D hD hi n hj ht ht' hpair S R hS hR u hu'
  have hvol : 0 ≤ M.bandVolume N :=
    mul_nonneg (zero_le_one.trans M.one_le_band_constant) (by positivity)
  refine (hu'' hσ hσ' hvol (mul_nonneg hw ha) D.hL hB.1 _ hres hchart).trans ?_
  have hω : ω ≤ s.omega := min_le_min le_rfl
    (min_le_min (mul_le_mul_of_nonneg_left hε (by norm_num)) le_rfl)
  have hdec := Real.rpow_le_rpow_of_exponent_ge hσ hσ' hω
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hu.le) hvol)
  have hJ := zero_lt_one.trans_le hj
  exact mul_le_mul_of_nonneg_left hdec (by positivity)

/-- The lower cutoff for the dyadic ratio precedes the offset bound. -/
theorem incidenceBand (hd : 2 ≤ d) :
    ∃ p > (1:ℝ), ∃ ε₀ > (0:ℝ), ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ C₀ : ℕ, ∀ A P E : ℝ, 0 ≤ A → 0 ≤ P → 0 ≤ E →
      M.IncidenceBandEstimate (2^ℓ) ℓ C₀ A P E p ε₀ := by
  obtain ⟨p,hp,ε₀,hε₀,h⟩ := M.incidenceBand_at (by omega)
  obtain ⟨a,_,_,_,ha⟩ := M.validRatios
  refine ⟨p,hp,ε₀,hε₀,a,?_⟩
  intro ℓ hℓ C₀ A P E hA hP hE
  obtain ⟨hr,_,_,hq⟩ := ha ℓ hℓ
  exact h hr.large rfl hr.even hq
    (by simpa only [one_div] using hr.growth) C₀ hA hP hE

end NilpotentActions.GradedModel
end
