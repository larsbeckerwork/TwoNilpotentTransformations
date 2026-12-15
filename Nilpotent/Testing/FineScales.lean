module

public import Nilpotent.Testing.PrincipalGain

/-!
# Fine resolutions in the incidence estimate

The last resolution is controlled by a count of possible positions of the
products of row functions. The exponent and constants must work for both
adjacent lists, for all levels and for every choice of origins.
-/

@[expose] public section

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions
attribute [local instance high] rowDecidableEq

namespace GradedModel
variable {d L K last r : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

local instance listGainIndex : Fintype M.Index := M.finiteIndex

namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow)
    (first : Bool) (m₀ : ℕ) {B : ℕ}
    (G : M.GridSelection L K r γ)

set_option maxHeartbeats 900000 in
theorem gridList_bound {I : Type} [Fintype I] (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (u : I → ℤ → ℕ → M.BandList → FrozenFit W V) (j : ℕ)
    (f : I → Triple → M.CutoffVertical → ℝ)
    (hf : ∀ i h, ∀ hh : h ∈ R, ∀ ξ, ∀ hg : G.good h ξ,
          let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
          let X := M.fittedRows B L K γ first h ξ
          ∀ c : W → M.CellIndex (2^j),
            (∀ x : X, c ⟨x.val,hc.rows h hh ξ hg x.property⟩ =
              M.gridCell B (2^j) (by positivity) first (grid γ (scale L K h.1) h)
                (scale L K h.1) ξ x.val) →
            ((Fintype.card X:ℝ)*Fintype.card Y) * f i h ξ ≤
              ∑ z ∈ Y, (u i z h.1 (G.A h ξ)).targetGain (M.subRows W X) c) :
    G.fullCost R (fun h ξ => ∑ i, f i h ξ) ≤
      (T.targets Z W first m₀ hA B hs).total (fun i z => u i z.val) j := by
  let F := T.targets Z W first m₀ hA B hs
  let Q (h : Triple) (p : I × ↥(ambient L K γ R)) :=
    T.charge Z W first m₀ hA B (u p.1) j h.1 p.2.val h
  have he : F.total (fun i z => u i z.val) j =
      ∑ i, F.total (fun (_ : Unit) z => u i z.val) j := by
    unfold FitGrid.Targets.total
    rw [sum_comm]
    simp only [Fintype.sum_unique]
  rw [GridSelection.fullCost,he]
  simp_rw [show ∀ i, F.total (fun (_ : Unit) z => u i z.val) j = _ from
    fun i => (T.total_charge Z W first m₀ hA B (u i) j hs).symm]
  rw [sum_comm (s := univ) (t := R)]
  refine sum_le_sum fun h hh => ?_
  rw [← mul_sum]
  have he' := normalized_gain_integral (by positivity :
      0 < (2*(B:ℝ))^Nat.card M.verticalIndices) (scale L K h.1) M.homogeneousDimension
    (fun ξ => if G.good h ξ then ∑ i, f i h ξ else 0) (Q h)
    (fun p => T.charge_measurable Z W first m₀ hA B (u p.1) j h.1 p.2.val h)
    (fun p => T.charge_nonneg Z W first m₀ hA B (u p.1) j h.1 p.2.val h)
  simp only [Fintype.sum_prod_type] at he'
  refine he' ?_
  intro ξ
  split
  · next hg =>
    rw [mul_sum]
    exact sum_le_sum fun i _ => T.charge_window Z W first m₀ hA (u i) j hB h hh ξ (G.A h ξ)
      (hc.rows h hh ξ hg) (hc.physical h hh ξ hg) _ (hf i h hh ξ hg)
  · rw [mul_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun z _ =>
      T.charge_nonneg Z W first m₀ hA B (u i) j h.1 z.val h ξ

end FitTests
end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z D C ι : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype D]
  [Fintype C] [Fintype ι] {n N q Q r : ℕ}

def columnFrame (Q N : ℕ) (a : X → D) (x : X → ι → ℤ) :
    TailFrame X D (RetainedLabel ι Q) where
  N := N
  c := a
  χ := retainedCharacter x

def columnModel (Q N : ℕ) (a : X → D) (b : Y → D)
    (x : X → ι → ℤ) (y : Y → ι → ℤ) (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (B : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q)) :=
  matrixRep (jointDesign Q N a x f ∘L jointMiddle (Fin r) B ∘L (jointDesign Q N b y g).adjoint)

set_option maxHeartbeats 950000 in
theorem column_difference (a : X → D) (b : Y → D) (a' : X → C) (b' : Y → C)
    (x : X → ι → ℤ) (y : Y → ι → ℤ) (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (B : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (A : EuclideanSpace ℂ (C × RetainedLabel ι q) →L[ℂ]
      EuclideanSpace ℂ (C × RetainedLabel ι q))
    (U : EuclideanSpace ℂ (C × RetainedLabel ι q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (hl : incidenceSynthesis Q N a x ∘L U = incidenceSynthesis q n a' x)
    (hr : incidenceSynthesis Q N b y ∘L U = incidenceSynthesis q n b' y)
    (hc : ∀ u, resolutionChange U B A (constantCells D u) = 0 ∧
      (resolutionChange U B A).adjoint (constantCells D u) = 0)
    {E : ℝ} (he : ‖resolutionChange U B A‖ ≤ E)
    (P : Matrix X Z ℂ) (S : Matrix Y Z ℂ) (T : Matrix Z Z ℂ) (ht : ‖T‖ ≤ 1) :
    ‖(Pᴴ * (columnModel Q N a b x y f g B - columnModel q n a' b' x y f g A) *
      S * T).trace‖ ≤
      E*((columnFrame Q N a x).energy P f + (columnFrame Q N b y).energy S g) := by
  rw [columnModel,columnModel,← jointDesign_factor,← jointDesign_factor,← matrixRep_sub,
    ← bandAction_sub,← resolutionChange_synthesis U B A _ _ hl hr]
  exact centered_band_trace P S T ht (columnFrame Q N a x) (columnFrame Q N b y)
    f g _ hc he

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X W D C ι : Type} [Fintype X] [Fintype W] [Fintype D] [Fintype C] [Fintype ι]
  {n N q Q : ℕ}

theorem incidence_relabel (e : W ≃ X) (a : X → D) (x : X → ι → ℤ)
    (v : EuclideanSpace ℂ (D × RetainedLabel ι Q)) (w : W) :
    incidenceSynthesis Q N (a ∘ e) (x ∘ e) v w = incidenceSynthesis Q N a x v (e w) := rfl

theorem gram_relabel (e : W ≃ X) (a : X → D) (x : X → ι → ℤ) (Q N : ℕ) :
    (incidenceSynthesis Q N a x).adjoint ∘L incidenceSynthesis Q N a x =
      (incidenceSynthesis Q N (a ∘ e) (x ∘ e)).adjoint ∘L
        incidenceSynthesis Q N (a ∘ e) (x ∘ e) := by
  ext v ⟨d,i⟩
  simp only [ContinuousLinearMap.comp_apply,incidenceSynthesis,cellSynthesis_adjoint,
    synthesisFiber,sum_filter]
  congr 1
  symm
  exact e.sum_comp (fun z => if a z = d then
    star (retainedCharacter x i z) * incidenceSynthesis Q N a x v z else 0)

theorem intertwine_relabel (e : W ≃ X) (a : X → D) (a' : X → C) (x : X → ι → ℤ)
    (U : EuclideanSpace ℂ (C × RetainedLabel ι q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (h : incidenceSynthesis Q N (a ∘ e) (x ∘ e) ∘L U =
      incidenceSynthesis q n (a' ∘ e) (x ∘ e)) :
    incidenceSynthesis Q N a x ∘L U = incidenceSynthesis q n a' x := by
  ext v z
  obtain ⟨w,rfl⟩ := e.surjective z
  exact congrArg (fun p : EuclideanSpace ℂ W => p w) (DFunLike.congr_fun h v)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
  {r B q Q j J t : ℕ} {X Y W V : Finset M.IncidenceRow} {Z : Type} [Fintype Z]

local instance gridFineIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 1000000

def gridCells (B J : ℕ) (hJ : 0 < J) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) (X : Finset M.IncidenceRow) (x : X) :=
  M.gridCell B J hJ first a t ξ x.val

def gridFactors (r : ℕ) (A : M.BandList) (first : Bool) (X : Finset M.IncidenceRow)
    (i : Fin r) (x : X) := M.gridFactor r A first i x.val

def gridFrame (Q B J : ℕ) (hJ : 0 < J) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) (X : Finset M.IncidenceRow) :=
  columnFrame Q (M.gridCount J X) (M.gridCells B J hJ first a t ξ X) (M.localRow X)

theorem gridModel_columns (Q : ℕ) (hJ : 0 < J) (A : M.BandList)
    (a : Origins) (ξ : M.CutoffVertical) (hc : M.gridCount J Y = M.gridCount J X) :
    M.gridModel r Q B J hJ A a t ξ X Y =
      columnModel Q (M.gridCount J X) (M.gridCells B J hJ true a t ξ X)
        (M.gridCells B J hJ false a t ξ Y) (M.localRow X) (M.localRow Y)
        (M.gridFactors r A true X) (M.gridFactors r A false Y)
        (M.physicalModel (M.gridAnchor a t ξ) B Q J) := by
  rw [gridModel,gridSynthesis,gridSynthesis,hc,matrixRep_classical]
  rfl

private theorem coarse_rep {U I H : Type} [Fintype U] [Fintype I] [Fintype H]
    [DecidableEq (I × H)] (f : I → U → ℂ) (χ : H → U → ℂ) :
    matrixRep (wholeDesign (fun j : I × H => fun x => f j.1 x * χ j.2 x)) =
      coarseDesign f χ := by
  rw [← coarseDesign_eq f χ]
  apply Matrix.toEuclideanLin.injective
  rw [matrixRep,LinearEquiv.apply_symm_apply]
  rfl

theorem gridWhole_coarse (A : M.BandList) (first : Bool) (X : Finset M.IncidenceRow) :
    M.gridWhole r Q A first X = coarseDesign (M.gridFactors r A first X)
      (retainedCharacter (M.localRow X) : M.IncidenceLabel Q → X → ℂ) := by
  exact coarse_rep (M.gridFactors r A first X)
    (retainedCharacter (M.localRow X) : M.IncidenceLabel Q → X → ℂ)

theorem gridFrame_gram {first : Bool} {a : Origins} {ξ : M.CutoffVertical}
    (e : ↥W ≃ ↥X) (hJ : 0 < J)
    (hx : M.localRow X ∘ e = (M.physicalChart first (M.gridAnchor a t ξ)).integer ∘ M.localRow W)
    {E : ℝ} (h :
      let L := incidenceSynthesis Q (M.gridCount J X)
        (M.gridCells B J hJ first a t ξ X ∘ e) (M.localRow W)
      ‖L.adjoint ∘L L - 1‖ ≤ E) :
    (M.gridFrame Q B J hJ first a t ξ X).gram E := by
  change ‖(incidenceSynthesis Q (M.gridCount J X) (M.gridCells B J hJ first a t ξ X)
    (M.localRow X)).adjoint ∘L incidenceSynthesis Q (M.gridCount J X)
      (M.gridCells B J hJ first a t ξ X) (M.localRow X) - 1‖ ≤ E
  rw [gram_relabel e,hx]
  exact (chart_gram _ _ _ _ _).trans h

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z D C ι : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype D]
  [Fintype C] [Fintype ι] {n N q Q r : ℕ}

set_option maxHeartbeats 950000 in
theorem column_witness (a : X → D) (b : Y → D) (a' : X → C) (b' : Y → C)
    (x : X → ι → ℤ) (y : Y → ι → ℤ) (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (B : EuclideanSpace ℂ (D × RetainedLabel ι Q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (A : EuclideanSpace ℂ (C × RetainedLabel ι q) →L[ℂ]
      EuclideanSpace ℂ (C × RetainedLabel ι q))
    (U : EuclideanSpace ℂ (C × RetainedLabel ι q) →L[ℂ]
      EuclideanSpace ℂ (D × RetainedLabel ι Q))
    (hl : incidenceSynthesis Q N a x ∘L U = incidenceSynthesis q n a' x)
    (hr : incidenceSynthesis Q N b y ∘L U = incidenceSynthesis q n b' y)
    (hc : ∀ u, resolutionChange U B A (constantCells D u) = 0 ∧
      (resolutionChange U B A).adjoint (constantCells D u) = 0)
    {E : ℝ} (he : ‖resolutionChange U B A‖ ≤ E)
    (P : Matrix X Z ℂ) (S : Matrix Y Z ℂ) (T : Matrix Z Z ℂ) (ht : ‖T‖ ≤ 1) :
    ∃ w : FinerTest, ‖w.Δ‖ ≤ E ∧ w.cost = ‖(Pᴴ * (columnModel Q N a b x y f g B - columnModel q n a' b' x y f g A) *
      S * T).trace‖ ∧
      w.leftEnergy = (columnFrame Q N a x).energy P f ∧
      w.rightEnergy = (columnFrame Q N b y).energy S g := by
  refine ⟨{
    X := X
    Y := Y
    Z := Z
    I := RetainedLabel ι Q
    J := Fin r
    D := D
    left := columnFrame Q N a x
    right := columnFrame Q N b y
    P := P
    S := S
    sign := T
    sign_bound := ht
    f := f
    g := g
    Δ := resolutionChange U B A
    cancels := hc
  },he,?_,rfl,rfl⟩
  rw [columnModel,columnModel,← jointDesign_factor,← jointDesign_factor,← matrixRep_sub,
    ← bandAction_sub,← resolutionChange_synthesis U B A _ _ hl hr]
  rfl

end NilpotentActions

namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
  {r B q Q j J t : ℕ} {X Y W V : Finset M.IncidenceRow} {Z : Type} [Fintype Z]

local instance gridWitnessIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 1000000

theorem gridModel_witness (a : Origins) (ξ : M.CutoffVertical)
    (hJ : 0 < J) (hj : 0 < j) (A : M.BandList)
    (e : ↥W ≃ ↥X) (s : ↥V ≃ ↥Y)
    (hx : M.localRow X ∘ e = (M.physicalChart true (M.gridAnchor a t ξ)).integer ∘ M.localRow W)
    (hy : M.localRow Y ∘ s = (M.physicalChart false (M.gridAnchor a t ξ)).integer ∘ M.localRow V)
    (hc : M.gridCount J Y = M.gridCount J X) (hc' : M.gridCount j Y = M.gridCount j X)
    {U : M.IncidenceCoefficients q j →L[ℂ] M.IncidenceCoefficients Q J}
    {E : ℝ}
    (h : M.TensorStep B q Q j J (M.gridCount j X) (M.gridCount J X) (M.gridAnchor a t ξ)
      (M.gridCells B J hJ true a t ξ X ∘ e) (M.gridCells B J hJ false a t ξ Y ∘ s)
      (M.gridCells B j hj true a t ξ X ∘ e) (M.gridCells B j hj false a t ξ Y ∘ s) U E)
    (P : Matrix X Z ℂ) (S : Matrix Y Z ℂ) (T : Matrix Z Z ℂ) (ht : ‖T‖ ≤ 1) :
    ∃ w : FinerTest, ‖w.Δ‖ ≤ E ∧ w.cost = ‖(Pᴴ * (M.gridModel r Q B J hJ A a t ξ X Y - M.gridModel r q B j hj A a t ξ X Y) *
      S * T).trace‖ ∧
      w.leftEnergy = (M.gridFrame Q B J hJ true a t ξ X).energy P (M.gridFactors r A true X) ∧
      w.rightEnergy = (M.gridFrame Q B J hJ false a t ξ Y).energy S (M.gridFactors r A false Y) := by
  rw [M.gridModel_columns Q hJ A a ξ hc,M.gridModel_columns q hj A a ξ hc',
    gridFrame,gridFrame,hc]
  refine column_witness _ _ _ _ _ _ _ _ _ _ U ?_ ?_ h.cancels h.bound _ _ _ ht
  · apply intertwine_relabel e
    rw [hx]
    exact h.left
  · apply intertwine_relabel s
    rw [hy]
    exact h.right

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t j r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {Z : Type} [Fintype Z]
local instance gridPhysicalIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 1500000

namespace GridAccuracy
variable (H : M.GridAccuracy B)

def factor := 4*H.E*(1+(2:ℝ)^H.δ)

theorem factor_nonneg : 0 ≤ H.factor := by
  have he := H.he
  unfold factor
  positivity

theorem tensor_physical (hB : M.IsIncidenceRadius B) (ht : ∃ s : ℕ, t = 2^s)
    (hj : 0 < j) (ha : ResolutionAllowed H.C H.p t (j+1))
    (a : Origins) (ξ : M.CutoffVertical) (A : M.BandList)
    (P : Matrix (M.translatedRows B true a t ξ) Z ℂ)
    (S : Matrix (M.translatedRows B false a t ξ) Z ℂ) (T : Matrix Z Z ℂ) (hT : ‖T‖ ≤ 1) :
    let X := M.translatedRows B true a t ξ
    let Y := M.translatedRows B false a t ξ
    let model := fun l : ℕ => M.gridModel r (2^l) B ((2^l)^H.b) (by positivity) A a t ξ X Y
    ∃ w : FinerTest, ‖w.Δ‖ ≤ H.factor*resolutionDecay H.δ (j+1) ∧
      w.cost = ‖(Pᴴ * (model (j+1) - model j) * S * T).trace‖ ∧
      w.leftEnergy = (M.gridFrame (2^(j+1)) B ((2^(j+1))^H.b) (by positivity)
        true a t ξ X).energy P (M.gridFactors r A true X) ∧
      w.rightEnergy = (M.gridFrame (2^(j+1)) B ((2^(j+1))^H.b) (by positivity)
        false a t ξ Y).energy S (M.gridFactors r A false Y) := by
  intro X Y model
  have ht' : 0 < t := by obtain ⟨s,rfl⟩ := ht; positivity
  obtain ⟨ρ,hρ,hξ⟩ := M.gridInteger_exists t ξ
  have ha' := ha.mono (by positivity) (Nat.le_succ j)
  have h := M.localGridTensor hB (by positivity) ht' (H.aligned ht ha) ρ hρ
  have h' := M.localGridTensor hB (by positivity) ht' (H.aligned ht ha') ρ hρ
  have hd : (2^j)^H.b ∣ ((2:ℕ)^(j+1))^H.b := pow_dvd_pow_of_dvd
    (pow_dvd_pow _ (Nat.le_succ j)) _
  obtain ⟨U,hU⟩ := M.tensor_diff (K := H.E) (δ := H.δ)
    (M.gridAnchor a t ξ) hB (by positivity : 0 < 2^j)
    (pow_succ' 2 j) (by positivity) (by positivity) hd h h'
    (by simpa only [resolutionDecay,Nat.cast_pow,Nat.cast_ofNat] using
      H.accurate ht (Nat.succ_pos j) ha h)
    (by simpa only [resolutionDecay,Nat.cast_pow,Nat.cast_ofNat] using
      H.accurate ht hj ha' h')
  have hc (n : ℕ) : M.gridCount n Y = M.gridCount n X :=
    (gridPermutation_count hξ ht' false a B n).trans
      (gridPermutation_count hξ ht' true a B n).symm
  have hc' (l : ℕ) (hl : 0 < l) (i : Bool) :
      M.gridCells B l hl i a t ξ (M.translatedRows B i a t ξ) ∘
        gridPermutation hξ B ht' i a =
        M.localGridAddress B hl t (M.localGridOrigin t ρ) :=
    funext (gridPermutation_cell hξ ht' i a hl)
  refine M.gridModel_witness a ξ _ _ A (gridPermutation hξ B ht' true a)
    (gridPermutation hξ B ht' false a) (funext (gridPermutation_coord hξ ht' true a))
    (funext (gridPermutation_coord hξ ht' false a)) (hc _) (hc _) (U := U) ?_ P S T hT
  rw [hc',hc',hc',hc',gridPermutation_count hξ ht' true a,gridPermutation_count hξ ht' true a]
  simpa only [factor,resolutionDecay,Nat.cast_pow,Nat.cast_ofNat] using hU

end GridAccuracy
end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.TailFrame

variable {X D I J H Z : Type} [Fintype X] [Fintype D] [Fintype I] [Fintype J]
  [Fintype H] [Fintype Z] (A : TailFrame X D I)

/-- The Gram errors for the original columns and the product columns use
the same cell frame. Only the second sum carries the squared solver bound. -/
theorem residual_gain [Nonempty X] [Nonempty D] [Nonempty Z]
    (P : Matrix X Z ℂ) (f : J → X → ℂ) (χ : H → X → ℂ)
    {η σ B e b : ℝ} (hη : 0 < η) (hP : ‖P‖ ≤ B*σ) (he : 0 ≤ e)
    (hg : A.gram e) (hb : 0 ≤ b) (hf : ∀ x, ∑ i, ‖f i x‖^2 ≤ b)
    (hχ : ∀ a x, ‖χ a x‖ = 1) :
    A.energy (fittedResidual (coarseDesign f χ) hη P) f ≤
      2*(A.rawGain P f + 2*e*(b*matrixHSsq P)) + (2*((2*Real.sqrt η)⁻¹*B)^2*σ^2) *
        ∑ a, (A.productGain f (χ a) + 2*e*b^2) := by
  refine (A.residual_energy_le P f χ hη hP).trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · apply (A.raw_energy_le P f hg).trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact gramRawMass_le P f hb hf
  · refine sum_le_sum fun a _ => (A.product_energy_le f (χ a) (hχ a) hg).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (gramProductMass_le Unit f (χ a) (hχ a) hf) (by positivity))

theorem residual_gain_of_eq [Nonempty X] [Nonempty D] [Nonempty Z]
    (P : Matrix X Z ℂ) (f : J → X → ℂ) (χ : H → X → ℂ) (T : Matrix X (J × H) ℂ)
    (hT : T = coarseDesign f χ)
    {η σ B e b : ℝ} (hη : 0 < η) (hP : ‖P‖ ≤ B*σ) (he : 0 ≤ e)
    (hg : A.gram e) (hb : 0 ≤ b) (hf : ∀ x, ∑ i, ‖f i x‖^2 ≤ b)
    (hχ : ∀ a x, ‖χ a x‖ = 1) :
    A.energy (fittedResidual T hη P) f ≤
      2*(A.rawGain P f + 2*e*(b*matrixHSsq P)) + (2*((2*Real.sqrt η)⁻¹*B)^2*σ^2) *
        ∑ a, (A.productGain f (χ a) + 2*e*b^2) := by
  subst T
  exact A.residual_gain P f χ hη hP he hg hb hf hχ

end NilpotentActions.TailFrame
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem retained_gram {X D ι : Type} [Fintype X] [Fintype D] [Fintype ι]
    {Q N J t : ℕ} {G : ℝ} (hG : 0 ≤ G)
    (a : X → D) (x : X → ι → ℤ) (ht : 0 < t) (hN : 0 < N)
    (hc : ∀ i, (synthesisFiber a i).card = N) (h : CellFrequencies a x N J t G)
    (hs : max 1 (4*G)*(Fintype.card (RetainedLabel ι Q):ℝ)*(Q:ℝ)^2*J ≤ t) :
    let L := incidenceSynthesis Q N a x
    ‖L.adjoint ∘L L - 1‖ ≤ G*(Fintype.card (RetainedLabel ι Q):ℝ)*(Q:ℝ)^2*J/t := by
  let r := Nat.factorial Q
  let : NeZero r := ⟨(Nat.factorial_pos _).ne'⟩
  have hr (i : Fin Q) : i.val+1 ∣ r := Nat.dvd_factorial (Nat.succ_pos _) i.isLt
  let freq : RetainedLabel ι Q → ι → ZMod r := retainedFrequency r
  have ho (i : RetainedLabel ι Q) : addOrderOf (freq i) ≤ Q :=
    (retainedFrequency_order hr i).trans_le i.1.isLt
  dsimp only [incidenceSynthesis]
  rw [retainedCharacter_common hr x]
  exact (synthesis_gram a x freq hG ht hN hc (retainedFrequency_injective hr) ho h hs).1

namespace GradedModel.GridAccuracy

variable {d B t j : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (H : M.GridAccuracy B)
local instance gridPhysicalGramIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 900000

def gramFactor (j t : ℕ) :=
  rowFrequencyConstant (Option M.verticalIndices) * (Fintype.card (M.IncidenceLabel (2^j)):ℝ) *
    ((2:ℝ)^j)^2*((2:ℝ)^j)^H.b/t

theorem gramFactor_nonneg (j t : ℕ) : 0 ≤ H.gramFactor j t := by
  have hg : 0 ≤ rowFrequencyConstant (Option M.verticalIndices) :=
    le_max_of_le_left (Nat.cast_nonneg _)
  unfold gramFactor
  positivity

theorem physical_gram (hB : 0 < B) (ht : ∃ s : ℕ, t = 2^s)
    (ha : ResolutionAllowed H.C H.p t j)
    (first : Bool) (a : Origins) (ξ : M.CutoffVertical) :
    let X := M.translatedRows B first a t ξ
    let F := M.gridFrame (2^j) B ((2^j)^H.b) (by positivity) first a t ξ X
    0 < F.N ∧ F.gram (H.gramFactor j t) := by
  have ht' : 0 < t := by obtain ⟨s,rfl⟩ := ht; positivity
  obtain ⟨ρ,hρ,hξ⟩ := M.gridInteger_exists t ξ
  let J := (2^j)^H.b
  have hJ : 0 < J := by unfold J; positivity
  let ζ := M.localGridOrigin t ρ
  let W := M.localGridRows B t ζ
  let X := M.translatedRows B first a t ξ
  let e := gridPermutation hξ B ht' first a
  obtain ⟨hN,hc,hf⟩ := M.localGridCounts hB hJ ht' (H.aligned ht ha) ζ
  have he : M.gridCells B J hJ first a t ξ X ∘ e = M.localGridAddress B hJ t ζ :=
    funext (gridPermutation_cell hξ ht' first a hJ)
  have hcount : M.gridCount J X = M.gridCount J W :=
    gridPermutation_count hξ ht' first a B J
  refine ⟨(show 0 < M.gridCount J X from hcount.symm ▸ hN),?_⟩
  refine M.gridFrame_gram e hJ (funext (gridPermutation_coord hξ ht' first a)) ?_
  rw [he,hcount]
  have hg : 0 ≤ rowFrequencyConstant (Option M.verticalIndices) :=
    le_max_of_le_left (Nat.cast_nonneg _)
  have ht₁ := H.gramScale ha
  have hs : max 1 (4*rowFrequencyConstant (Option M.verticalIndices)) *
      (Fintype.card (M.IncidenceLabel (2^j)):ℝ)*(((2:ℕ)^j : ℕ):ℝ)^2*J ≤ t := by
    simpa only [J,Nat.cast_pow,Nat.cast_ofNat] using ht₁
  simpa only [J,gramFactor,Nat.cast_pow,Nat.cast_ofNat] using
    retained_gram hg _ _ ht' hN hc hf hs

end GradedModel.GridAccuracy
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.GridSelection

variable {d K L B j u r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} (G : M.GridSelection L K r γ)
local instance gridEngIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 1200000

def fineEnergy (H : M.GridAccuracy B) (u j : ℕ) (first : Bool) (P : ℕ → M.EntryKernel)
    {η : ℝ} (hη : 0 < η) (h : Triple) (ξ : M.CutoffVertical) :=
  let t := scale L K h.1
  let X := M.fittedRows B L K γ first h ξ
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  let U := fittedResidual (M.gridWhole r (2^u) (G.A h ξ) first X) hη
    (rowOperator X Z X.card (P h.1))
  let F := M.gridFrame (2^j) B ((2^j)^H.b) (by positivity) first (grid γ t h) t ξ X
  F.energy U (M.gridFactors r (G.A h ξ) first X)

theorem step_witness (H : M.GridAccuracy B) (hB : M.IsIncidenceRadius B)
    (P S : ℕ → M.EntryKernel) {η : ℝ} (hη : 0 < η) (h : Triple) (ξ : M.CutoffVertical)
    (ht : ∃ s : ℕ, scale L K h.1 = 2^s) (hj : 0 < j)
    (ha : ResolutionAllowed H.C H.p (scale L K h.1) (j+1)) :
    ∃ w : FinerTest, ‖w.Δ‖ ≤ H.factor*resolutionDecay H.δ (j+1) ∧
      w.cost = G.fullStep B H.b u P S hη j h ξ ∧
      w.leftEnergy = G.fineEnergy H u (j+1) true P hη h ξ ∧
      w.rightEnergy = G.fineEnergy H u (j+1) false S hη h ξ := by
  let t := scale L K h.1
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  let U (first : Bool) (F : ℕ → M.EntryKernel) :=
    let X := M.fittedRows B L K γ first h ξ
    fittedResidual (M.gridWhole r (2^u) (G.A h ξ) first X) hη
      (rowOperator X Z X.card (F h.1))
  let s (z : Z) := translatedSign 1 L K γ.2.2 h.1 h.2.2.2 z.val
  have hs : ‖Matrix.diagonal s‖ ≤ 1 := sampleDiagonal_norm _ fun z => (horizontalSign_norm _ _ _).le
  exact H.tensor_physical (r := r) hB ht hj ha (grid γ t h) ξ (G.A h ξ)
    (U true P) (U false S) _ hs

def dataMatrix (B L K : ℕ) (γ : Origins) (first : Bool) (P : ℕ → M.EntryKernel)
    (h : Triple) (ξ : M.CutoffVertical) :=
  let X := M.fittedRows B L K γ first h ξ
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  rowOperator X Z X.card (P h.1)

def fineFrame (H : M.GridAccuracy B) (L K j : ℕ) (γ : Origins) (first : Bool)
    (h : Triple) (ξ : M.CutoffVertical) :=
  let t := scale L K h.1
  M.gridFrame (2^j) B ((2^j)^H.b) (by positivity) first (grid γ t h) t ξ
    (M.fittedRows B L K γ first h ξ)

def fineRaw (H : M.GridAccuracy B) (j : ℕ) (first : Bool) (P : ℕ → M.EntryKernel)
    (h : Triple) (ξ : M.CutoffVertical) :=
  (fineFrame H L K j γ first h ξ).rawGain (dataMatrix B L K γ first P h ξ)
    (M.gridFactors r (G.A h ξ) first _)

def fineProduct (H : M.GridAccuracy B) (j : ℕ) (first : Bool) (z : M.IncidenceLabel (2^u))
    (h : Triple) (ξ : M.CutoffVertical) :=
  let X := M.fittedRows B L K γ first h ξ
  (fineFrame H L K j γ first h ξ).productGain (M.gridFactors r (G.A h ξ) first X)
    (retainedCharacter (M.localRow X) z)

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d L K last B r j u m₀ : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ}

local instance fineGainIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 65000

variable (M) in
def safeFactor (W : Finset M.IncidenceRow) (first : Bool) (i : Fin r)
    (D : M.BandList) (x : W) :=
  if bandListBound r D then M.gridFactor r D first i x.val else 0

variable (M) in
theorem safeFactor_le (W : Finset M.IncidenceRow) (first : Bool) (i : Fin r)
    (D : M.BandList) (x : W) :
    ‖M.safeFactor W first i D x‖ ≤ 1 := by
  unfold safeFactor
  split
  · next h => exact M.gridFactor_bound h _ _ _
  · simp

namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow) (first : Bool) (m₀ : ℕ)
    (G : M.GridSelection L K r γ) (H : M.GridAccuracy B)

theorem raw_history (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (j : ℕ) (ht : ∀ h ∈ R, ∃ s : ℕ, scale L K h.1 = 2^s)
    (ha : ∀ h ∈ R, ResolutionAllowed H.C H.p (scale L K h.1) j)
    (P : ℕ → M.EntryKernel) :
    let F := rawDesign (retainedCharacter (M.localRow W) :
      M.IncidenceLabel (2^j) → W → ℂ)
    G.fullCost R (G.fineRaw H j first (fun k => P (k+1))) ≤
      (T.targets Z W first m₀ hA B hs).total (fun i (z : ambient L K γ R) =>
        rawData P (fun _ => F) (η := fun _ => 0) (fun _ => le_rfl)
          (M.safeFactor (r := r) W first i) z.val) (H.b*j) := by
  intro F
  let a := fun (i : Fin r) => rawData P (fun _ => F)
    (η := fun _ => 0) (fun _ => le_rfl) (M.safeFactor W first i)
  let f (J : ℕ) (hJ : 0 < J) (i : Fin r) (h : Triple) (ξ : M.CutoffVertical) :=
    let t := scale L K h.1
    let X := M.fittedRows B L K γ first h ξ
    let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    let U := M.gridFrame (2^j) B J hJ first (grid γ t h) t ξ X
    fitWindowGain (fun _ => 1) U.c U.F 0 (gramRawColumn (rowOperator X Y X.card (P (h.1+1)))
      (M.gridFactors r (G.A h ξ) first X) i)
  have hJ : (2^j)^H.b = 2^(H.b*j) := by rw [← pow_mul,Nat.mul_comm]
  have aux : ∀ J : ℕ, J = 2^(H.b*j) → ∀ hJ : 0 < J,
      G.fullCost R (fun h ξ => ∑ i, f J hJ i h ξ) ≤
        (T.targets Z W first m₀ hA B hs).total (fun i z => a i z.val) (H.b*j) := by
    rintro _ rfl hj
    refine T.gridList_bound Z W first m₀ G hA hB hs hc a (H.b*j) (f _ hj) ?_
    intro i h hh ξ hg Y X c hb
    let U := M.gridFrame (2^j) B (2^(H.b*j)) hj first
      (grid γ (scale L K h.1) h) (scale L K h.1) ξ X
    have hn : 0 < U.N := by
      change 0 < M.gridCount (2^(H.b*j)) X
      rw [← hJ]
      exact (H.physical_gram hB (ht h hh) (ha h hh) first (grid γ (scale L K h.1) h) ξ).1
    have hx : Nonempty ↥X := M.fittedRows_nonempty hB T.hL K γ first h ξ
    have hy : Nonempty ↥Y := by
      rw [nonempty_coe_sort,← Finset.card_pos]
      unfold Y
      rw [shiftedTestColumn,card_map,tileInterval_card]
      exact truncationScale_pos T.hL K _
    letI : Nonempty (M.CellIndex (2^(H.b*j))) :=
      ⟨⟨⟨0,hj⟩,fun _ => ⟨0,hj⟩⟩⟩
    refine M.one_raw_gain (hc.rows h hh ξ hg) c U hn Y (P (h.1+1))
      (M.gridFactors r (G.A h ξ) first X) i (fun z => a i z h.1 (G.A h ξ))
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) ?_ hb (by positivity) le_rfl
    intro z _ x
    change star (M.safeFactor W first i (G.A h ξ) _) * _ = _
    rw [safeFactor,ite_eq_left (G.bound h ξ)]
    rfl
  exact aux _ hJ (by positivity)

end FitTests
end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d L K last B r j u m₀ : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ}

local instance fineProductIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 65000


namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow) (first : Bool) (m₀ : ℕ)
    (G : M.GridSelection L K r γ) (H : M.GridAccuracy B)

theorem product_history (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (j : ℕ) (ht : ∀ h ∈ R, ∃ s : ℕ, scale L K h.1 = 2^s)
    (ha : ∀ h ∈ R, ResolutionAllowed H.C H.p (scale L K h.1) j)
    (z : M.IncidenceLabel (2^u)) :
    let χ := retainedCharacter (M.localRow W) z
    let F := rowModulation (fun x => star (χ x)) ∘L rawDesign (retainedCharacter (M.localRow W) :
      M.IncidenceLabel (2^j) → W → ℂ)
    G.fullCost R (G.fineProduct H j first z) ≤
      (T.targets Z W first m₀ hA B hs).total (fun i _ _ =>
        productFitData (fun _ _ => F) (η := fun _ _ => 0) (fun _ _ => le_rfl)
          (M.safeFactor (r := r) W first) i) (H.b*j) := by
  intro χ F
  let a := productFitData (fun _ _ => F) (η := fun _ _ => 0) (fun _ _ => le_rfl)
    (M.safeFactor (r := r) W first)
  let f (J : ℕ) (hJ : 0 < J) (p : Fin r × Fin r) (h : Triple) (ξ : M.CutoffVertical) :=
    let t := scale L K h.1
    let X := M.fittedRows B L K γ first h ξ
    let U := M.gridFrame (2^j) B J hJ first (grid γ t h) t ξ X
    let g := M.gridFactors r (G.A h ξ) first X
    fitWindowGain (fun _ => 1) U.c
      (rowModulation (fun x => star (retainedCharacter (M.localRow X) z x)) ∘L U.F) 0
      (fun _ : Unit => WithLp.toLp 2 fun x => star (g p.1 x)*g p.2 x)
  have hJ : (2^j)^H.b = 2^(H.b*j) := by rw [← pow_mul,Nat.mul_comm]
  have aux : ∀ J : ℕ, J = 2^(H.b*j) → ∀ hJ : 0 < J,
      G.fullCost R (fun h ξ => ∑ i, f J hJ i h ξ) ≤
        (T.targets Z W first m₀ hA B hs).total (fun i _ _ => a i) (H.b*j) := by
    rintro _ rfl hj
    refine T.gridList_bound Z W first m₀ G hA hB hs hc (fun i _ _ => a i) (H.b*j) (f _ hj) ?_
    intro p h hh ξ hg Y X c hb
    let U := M.gridFrame (2^j) B (2^(H.b*j)) hj first
      (grid γ (scale L K h.1) h) (scale L K h.1) ξ X
    have hn : 0 < U.N := by
      change 0 < M.gridCount (2^(H.b*j)) X
      rw [← hJ]
      exact (H.physical_gram hB (ht h hh) (ha h hh) first (grid γ (scale L K h.1) h) ξ).1
    have hx : Nonempty ↥X := M.fittedRows_nonempty hB T.hL K γ first h ξ
    have hy : Nonempty ↥Y := by
      rw [nonempty_coe_sort,← Finset.card_pos]
      unfold Y
      rw [shiftedTestColumn,card_map,tileInterval_card]
      exact truncationScale_pos T.hL K _
    letI : Nonempty (M.CellIndex (2^(H.b*j))) :=
      ⟨⟨⟨0,hj⟩,fun _ => ⟨0,hj⟩⟩⟩
    refine M.one_product_gain (hc.rows h hh ξ hg) c U hn Y
      (M.gridFactors r (G.A h ξ) first X) (retainedCharacter (M.localRow X) z)
      p (a p (G.A h ξ)) (fun _ _ => rfl) rfl ?_ hb (by positivity) le_rfl
    intro x
    change star (M.safeFactor W first p.1 (G.A h ξ) _) *
      M.safeFactor W first p.2 (G.A h ξ) _ = _
    simp only [safeFactor,ite_eq_left (G.bound h ξ)]
    rfl
  exact aux _ hJ (by positivity)

end FitTests
end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel
variable {d L K last B r j u m₀ : ℕ} {γ : Origins} {R : Finset Triple}
  {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {C A : ℝ}

local instance fineEstimateIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 65000


namespace FitTests
variable (T : FitTests L K γ R last C)
    (Z : M.ChangeLists ((M.IncidenceRow → ℂ) × (M.IncidenceRow → ℂ)))
    (W : Finset M.IncidenceRow) (first : Bool) (m₀ : ℕ)
    (G : M.GridSelection L K r γ) (H : M.GridAccuracy B)


theorem fine_raw_bound (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (j : ℕ) (ht : ∀ h ∈ R, ∃ s : ℕ, scale L K h.1 = 2^s)
    (ha : ∀ h ∈ R, ResolutionAllowed H.C H.p (scale L K h.1) j)
    {D : ℕ} {σ ε E F J U : ℝ} (hD : scale L K 0 ≤ D) (hp : M.ChangeBudget Z.marks J D)
    (P : M.EntryKernel) (hsupp : M.entrySupported (M.matrixBox D) P)
    (hP : ∀ p, ‖P p‖ ≤ 1) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hf : M.RawFitBound.{0,0,0,0} A B ε E F L m₀)
    (he : 0 ≤ E) (hf' : 0 ≤ F) (hε : 0 ≤ ε)
    (hu : 1+((H.b*j:ℕ):ℝ)+((2:ℝ)^j)^
      (((Fintype.card M.verticalIndices+2+H.b*M.rowDimension*d:ℕ):ℝ)*ε) ≤
        U*((2:ℝ)^j)^(H.δ/2)) :
    let Y := M.gramTileKernel (if first then .P else .S) T.hL K P σ
    G.fullCost R (G.fineRaw H j first Y) ≤
      ENNReal.ofReal ((r:ℝ)*(E+F*(J+1))*U*((2:ℝ)^j)^(H.δ/2)*(D:ℝ)^M.homogeneousDimension) := by
  intro Y
  let F₀ := rawDesign (retainedCharacter (M.localRow W) : M.IncidenceLabel (2^j) → W → ℂ)
  refine (T.raw_history Z W first m₀ G H hA hB hs hc j ht ha
    (M.truncateLevels (if first then .P else .S) T.hL K P σ)).trans ?_
  have hu' : 1+((H.b*j:ℕ):ℝ)+(((2^j:ℕ):ℝ))^
      (((Fintype.card M.verticalIndices+2+H.b*M.rowDimension*d:ℕ):ℝ)*ε) ≤
        U*((2^j:ℕ):ℝ)^(H.δ/2) := by rw [Nat.cast_pow,Nat.cast_ofNat]; exact hu
  have hh := hf.tail he hf' hε (T.targets Z W first m₀ hA B hs)
    T.hl T.hL hD hp P hsupp hP hσ hσ' (fun _ => F₀) zero_lt_one
    (M.safeFactor (r := r) W first) (M.safeFactor_le W first)
    (show (2^j:ℕ) = 2^j from rfl) (show H.b*j = H.b*j from rfl)
    (M.incidenceLabel_card (2^j)) hu'
  simp only [Fintype.card_fin,one_pow,mul_one,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

include T in
theorem fine_product_bound (hA : 1+C ≤ A) (hB : 0 < B)
    (hs : ∀ k < last, scale L K (k+1) = 2^Z.level (k+1))
    (hc : Common Z W first m₀ G R B C)
    (j : ℕ) (ht : ∀ h ∈ R, ∃ s : ℕ, scale L K h.1 = 2^s)
    (ha : ∀ h ∈ R, ResolutionAllowed H.C H.p (scale L K h.1) j)
    (hs' : scale L K last = 2^Z.level last) {D : ℕ} {J E U : ℝ}
    (hp : M.ChangeBudget Z.marks J D) (hf : M.ProductFitBound.{0,0,0,0} A B E L m₀)
    (he : 0 ≤ E) (hu : 1+((H.b*j:ℕ):ℝ) ≤ U*((2:ℝ)^j)^(H.δ/2))
    (z : M.IncidenceLabel (2^u)) :
    G.fullCost R (G.fineProduct H j first z) ≤
      ENNReal.ofReal (E*(J+1)*(r:ℝ)^2*U*((2:ℝ)^j)^(H.δ/2)*(D:ℝ)^M.homogeneousDimension) := by
  let χ := retainedCharacter (M.localRow W) z
  let F := rowModulation (fun x => star (χ x)) ∘L rawDesign (retainedCharacter (M.localRow W) :
      M.IncidenceLabel (2^j) → W → ℂ)
  have hpos : ∀ y ∈ ambient L K γ R,
      TerminalPosition (M.fitScheme Z W first T.hL K m₀ γ y) Z
        (if first then .P else .S) y last m₀ := by
    intro y _
    refine ⟨fun _ => rfl,rfl,rfl,rfl,rfl,?_,fitEndpoint_dist T.hL K last γ.2.2 y⟩
    change (scale L K last:ℝ) ≤ _
    rw [hs',Nat.cast_pow,Nat.cast_ofNat]
  let f := M.safeFactor (r := r) W first
  have h₀ (i : Fin r) (x : W) : f i [] x = 0 := by
    cases first <;> simp [f,safeFactor,gridFactor,NilpotentActions.bandPair]
  have h₁ (l) (x : W) : ∑ i, ‖f i l x‖^2 ≤ (r:ℝ) := by
    refine (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (M.safeFactor_le W first i l x) 2).trans_eq ?_
    simp
  refine (T.product_history Z W first m₀ G H hA hB hs hc j ht ha z).trans ?_
  refine (hf (T.targets Z W first m₀ hA B hs) T.hl hp hpos (fun _ _ => F)
    (η := fun _ _ => 0) (fun _ _ => le_rfl) f h₀ h₁ (H.b*j)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hJ := hp.nonneg
  rw [add_comm (1:ℝ) ((H.b*j:ℕ):ℝ)] at hu
  rw [mul_right_comm _ ((D:ℝ)^M.homogeneousDimension),mul_assoc _ U]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)

end FitTests
end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.GridSelection

variable {d B L K k j r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} (G : M.GridSelection L K r γ)

local instance fineMassIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem window_mass_bound (hB : 0 < B) (first : Bool) (ht : 0 < scale L K k)
    (R : Finset Triple) {q : ℤ} (hk : ∀ h ∈ R, h.1 = k)
    (hq : ∀ h ∈ R, h.2.1+h.2.2.1+h.2.2.2 = q)
    (V : Finset M.SampleVertical) (P : M.SampleKernel) {A : ℝ}
    (hp : ∀ D, M.physicalWindowEnergy P D ≤ A)
    (f : Triple → M.CutoffVertical → ℝ)
    (hf : ∀ h ∈ R, ∀ ξ, G.good h ξ → f h ξ ≤
      matrixHSsq (M.windowMatrix first B (grid γ (scale L K h.1) h)
        (scale L K h.1) ξ P V)) :
    G.fullCost R f ≤ ENNReal.ofReal A := by
  let t := scale L K k
  let F (h : Triple) (ξ : M.CutoffVertical) :=
    matrixHSsq (M.windowMatrix first B (grid γ t h) t ξ P V)
  have hn (h ξ) : 0 ≤ F h ξ := matrixHSsq_nonneg _
  have hl := (M.window_level_one hB first γ ht R hk hq (fun _ => V) P).trans_le (hp _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hl)
  change G.fullCost R f ≤ ENNReal.ofReal
    (∑ h ∈ R, (t:ℝ)^M.homogeneousDimension * ∫ ξ, F h ξ)
  rw [fullCost,ENNReal.ofReal_sum_of_nonneg
    (fun h _ => mul_nonneg (by positivity) (integral_nonneg (hn h)))]
  refine sum_le_sum fun h hh => ?_
  rw [hk h hh,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ofReal_integral_eq_lintegral_ofReal
    (show Integrable (F h) volume from
      (M.windowMass_integral hB first (grid γ t h) t P V).1)
    (Filter.Eventually.of_forall (hn h))]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_) bot_le
  split
  · next hg =>
    let J (i : ℕ) := matrixHSsq (M.windowMatrix first B (grid γ (scale L K i) h)
      (scale L K i) ξ P V)
    exact (hf h hh ξ hg).trans_eq (congrArg J (hk h hh))
  · exact hn h ξ

theorem fullCost_split (R : Finset Triple) (f : Triple → M.CutoffVertical → ℝ) :
    G.fullCost R f =
      ∑ k ∈ R.image Prod.fst, G.fullCost (R.filter (fun h => h.1 = k)) f := by
  unfold fullCost
  exact (sum_fiberwise_of_maps_to (s := R) (g := Prod.fst) (t := R.image Prod.fst)
    (fun p hp => mem_image_of_mem _ hp) _).symm

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel.GridSelection

variable {d L K r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} (G : M.GridSelection L K r γ) {R : Finset Triple}
  {f g : Triple → M.CutoffVertical → ℝ}
local instance fineTotalIndex : Fintype M.Index := M.finiteIndex

def OnGood (R : Finset Triple) (f : Triple → M.CutoffVertical → ℝ) :=
  ∀ h ∈ R, Measurable (fun ξ => if G.good h ξ then f h ξ else 0)

theorem fullCost_mono (h : ∀ a ∈ R, ∀ ξ, G.good a ξ → f a ξ ≤ g a ξ) :
    G.fullCost R f ≤ G.fullCost R g := by
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_) bot_le
  split
  · exact h a ha ξ ‹_›
  · exact le_rfl

theorem fullCost_add (hf : ∀ h ξ, 0 ≤ f h ξ) (hg : ∀ h ξ, 0 ≤ g h ξ)
    (hm : G.OnGood R g) :
    G.fullCost R (fun h ξ => f h ξ + g h ξ) = G.fullCost R f + G.fullCost R g := by
  rw [fullCost,fullCost,fullCost,← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  rw [← mul_add,← lintegral_add_right _ (hm h hh).ennreal_ofReal]
  refine congrArg (_ * ·) (lintegral_congr fun ξ => ?_)
  by_cases he : G.good h ξ
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_left he,ENNReal.ofReal_add (hf h ξ) (hg h ξ)]
  · simp only [ite_eq_right he,ENNReal.ofReal_zero,add_zero]

theorem fullCost_mul {c : ℝ} (hc : 0 ≤ c) (R : Finset Triple)
    (f : Triple → M.CutoffVertical → ℝ) :
    G.fullCost R (fun h ξ => c*f h ξ) = ENNReal.ofReal c * G.fullCost R f := by
  rw [fullCost,fullCost,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_left_comm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg (_ * ·) (lintegral_congr fun ξ => ?_)
  by_cases he : G.good h ξ
  · rw [ite_eq_left he,ite_eq_left he,ENNReal.ofReal_mul hc]
  · simp [he]

theorem fullCost_sum {I : Type} [Fintype I] (F : I → Triple → M.CutoffVertical → ℝ)
    (hn : ∀ i h ξ, 0 ≤ F i h ξ) (hm : ∀ i, G.OnGood R (F i)) :
    G.fullCost R (fun h ξ => ∑ i, F i h ξ) = ∑ i, G.fullCost R (F i) := by
  unfold fullCost
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun h hh => ?_
  rw [← mul_sum,← lintegral_finsetSum _ (fun i _ => (hm i h hh).ennreal_ofReal)]
  refine congrArg (_ * ·) (lintegral_congr fun ξ => ?_)
  by_cases he : G.good h ξ
  · simp only [ite_eq_left he,ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i h ξ)]
  · simp [he]

theorem fullCost_weighted (R : Finset Triple) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (hs : ∑ i ∈ R.image Prod.fst, e i ≤ 1) (f : Triple → M.CutoffVertical → ℝ)
    {V : ℝ≥0∞} (hv : ∀ k ∈ R.image Prod.fst,
      G.fullCost (R.filter (fun h => h.1 = k)) f ≤ V) :
    G.fullCost R (fun h ξ => e h.1 * f h ξ) ≤ V := by
  rw [G.fullCost_split]
  refine le_trans (b := ∑ i ∈ R.image Prod.fst, ENNReal.ofReal (e i)*V)
    (sum_le_sum fun i hi => ?_) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv i hi) bot_le)
    rw [← G.fullCost_mul (he i)]
    exact G.fullCost_mono fun h hh ξ _ => by rw [(mem_filter.mp hh).2]
  · rw [← sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => he i)]
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hs) bot_le).trans_eq
      (by simp)

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.GridSelection

variable {d L K r B j u : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} (G : M.GridSelection L K r γ) {R : Finset Triple}
local instance fineGoodIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 60000

theorem good_grid (hB : 0 < B) (hL : 2 ≤ L) (first : Bool)
    (b j : ℕ) (hf : G.FixedOnCubes R)
    (F : Triple → M.BandList → (X : Finset M.IncidenceRow) →
      (X → M.CellIndex ((2^j)^b)) → ℝ) :
    G.OnGood R (fun h ξ =>
      let t := scale L K h.1
      let X := M.fittedRows B L K γ first h ξ
      F h (G.A h ξ) X (M.gridCells B ((2^j)^b) (by positivity) first (grid γ t h) t ξ X)) := by
  intro h hh
  refine M.grid_measurable hB (grid γ (scale L K h.1) h)
    (truncationScale_pos hL K h.1) b {j} _ ?_
  intro ξ ξ' he _ hx hc
  obtain ⟨hg,ha⟩ := hf h hh ξ ξ' he
  by_cases hgood : G.good h ξ
  · rw [ite_eq_left hgood,ite_eq_left (hg.mp hgood)]
    have heq : M.fittedRows B L K γ first h ξ =
        M.fittedRows B L K γ first h ξ' := hx first
    dsimp only
    rw [ha hgood,← heq]
    exact congrArg (F h (G.A h ξ') _) (funext fun x =>
      hc first _ x.property j (mem_singleton_self _))
  · rw [ite_eq_right hgood,ite_eq_right (mt hg.mpr hgood)]

theorem good_fine (hB : 0 < B) (hL : 2 ≤ L) (first : Bool)
    (H : M.GridAccuracy B) (hf : G.FixedOnCubes R)
    (P : ℕ → M.EntryKernel) {η : ℝ} (hη : 0 < η) :
    G.OnGood R (G.fineEnergy H u j first P hη) :=
  G.good_grid hB hL first H.b j hf fun h A X c =>
    let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    let U := fittedResidual (M.gridWhole r (2^u) A first X) hη
      (rowOperator X Z X.card (P h.1))
    (columnFrame (2^j) (M.gridCount ((2^j)^H.b) X) c (M.localRow X)).energy U
      (M.gridFactors r A first X)

theorem good_product (hB : 0 < B) (hL : 2 ≤ L) (first : Bool)
    (H : M.GridAccuracy B) (hf : G.FixedOnCubes R) (z : M.IncidenceLabel (2^u)) :
    G.OnGood R (G.fineProduct H j first z) :=
  G.good_grid hB hL first H.b j hf fun _ A X c =>
    (columnFrame (2^j) (M.gridCount ((2^j)^H.b) X) c (M.localRow X)).productGain
      (M.gridFactors r A first X) (retainedCharacter (M.localRow X) z)

theorem good_mass (hB : 0 < B) (hL : 2 ≤ L) (first : Bool)
    (hf : G.FixedOnCubes R) (P : ℕ → M.EntryKernel) :
    G.OnGood R (fun h ξ => matrixHSsq (dataMatrix B L K γ first P h ξ)) :=
  G.good_grid hB hL first 1 1 hf fun h _ X _ =>
    let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    matrixHSsq (rowOperator X Z X.card (P h.1))

theorem fine_gram_sum (hL : 2 ≤ L) (H : M.GridAccuracy B)
    (hR : ∀ h ∈ R, h.1 ≤ K)
    (ha : ∀ h ∈ R, ResolutionAllowed H.C H.p (scale L K h.1) j) :
    ∑ k ∈ R.image Prod.fst, 2*H.gramFactor j (scale L K k) ≤ 1 := by
  have he : 0 ≤ rowFrequencyConstant (Option M.verticalIndices) :=
    le_max_of_le_left (Nat.cast_nonneg _)
  have h := gramError_sum he (Fintype.card (M.IncidenceLabel (2^j))) (2^j) ((2^j)^H.b)
    (R.image Prod.fst) (scale L K) (fun _ _ => truncationScale_pos hL K _)
    (by
      intro i _ k hk hik
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      have hn := hR p hp
      refine (Nat.mul_le_mul_right _ hL).trans ?_
      unfold scale
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega))
    (by
      intro k hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using H.gramScale (ha p hp))
  simpa only [gramError,GridAccuracy.gramFactor,Nat.cast_pow,Nat.cast_ofNat] using h

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype V]
  [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq V]

theorem physical_restriction (e : W ↪ X) (s : Y ≃ V) (P : Matrix W V ℂ) :
    let T := gridLift e * P * relabelRows s
    ‖P‖ ≤ ‖T‖ ∧ matrixHSsq P ≤ matrixHSsq T := by
  intro T
  have he : P = (gridLift e)ᴴ * T * (relabelRows s)ᴴ := by
    unfold T
    rw [Matrix.mul_assoc _ _ (relabelRows s)ᴴ,Matrix.mul_assoc _ _ (relabelRows s)ᴴ,
      relabelRows_mul_adjoint,Matrix.mul_one,← Matrix.mul_assoc,gridLift_self,Matrix.one_mul]
  have hu : ‖(gridLift e)ᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose _).trans_le (gridLift_norm e)
  have hv : ‖(relabelRows s)ᴴ‖ ≤ 1 :=
    (Matrix.l2_opNorm_conjTranspose _).trans_le (gridLift_norm s.toEmbedding)
  constructor
  · rw [he]
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  · rw [he]
    refine (matrixHSsq_mul_le_right _ _).trans ((mul_le_of_le_one_left
      (matrixHSsq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans ?_)
    exact (matrixHSsq_mul_le _ _).trans (mul_le_of_le_one_left (matrixHSsq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hu))

namespace GradedModel
variable {d L B k K r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    {γ : Origins}
local instance physicalMassIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem fitted_restriction (hL : 2 ≤ L) (K : ℕ) (γ : Origins) (h : Triple)
    (first : Bool) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical)
    (hc : M.rowComplete B first (grid γ (scale L K h.1) h) (scale L K h.1) ξ V)
    (F : M.EntryKernel) :
    let t := scale L K h.1
    let X := M.fittedRows B L K γ first h ξ
    let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    let U := rowOperator X Z X.card F
    let T := M.windowMatrix first B (grid γ t h) t ξ (M.fromEntry F) V
    ‖U‖ ≤ ‖T‖ ∧ matrixHSsq U ≤ matrixHSsq T := by
  intro t X Z U T
  have he := M.window_matrix_lift hL K γ h first ξ V hc F
  dsimp only at he
  unfold T t
  rw [he]
  exact physical_restriction _ _ U

namespace GridSelection
variable (G : M.GridSelection L K r γ)

theorem gram_kernel_mass (hB : 0 < B) (hL : 2 ≤ L) (first : Bool) (hk : k ≤ K)
    (R : Finset Triple) {q : ℤ} (hf : ∀ h ∈ R, h.1 = k)
    (hq : ∀ h ∈ R, h.2.1+h.2.2.1+h.2.2.2 = q)
    {N : ℕ} (hN : scale L K 0 ≤ N) (F : M.EntryKernel)
    (hs : M.entrySupported (M.matrixBox N) F) (hu : ∀ p, ‖F p‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (W : Finset M.IncidenceRow)
    (hw : ∀ h ∈ R, ∀ ξ, G.good h ξ → M.fittedRows B L K γ first h ξ ⊆ W) :
    let P := M.gramTileKernel (if first then .P else .S) hL K F σ
    G.fullCost R (fun h ξ =>
      let X := M.fittedRows B L K γ first h ξ
      let Y := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
      matrixHSsq (rowOperator X Y X.card (P h.1))) ≤ ENNReal.ofReal (M.bandVolume N) := by
  intro P
  refine G.window_mass_bound hB first (truncationScale_pos hL K k) R hf hq
    (W.image Prod.snd) (M.fromEntry (P k)) (M.gramWindowEnergy _ hL hN F hs hu hσ hk) _ ?_
  intro h hh ξ hg
  have hc : M.rowComplete B first (grid γ (scale L K h.1) h) (scale L K h.1) ξ
      (W.image Prod.snd) := fun x hx => mem_image_of_mem Prod.snd (hw h hh ξ hg hx)
  rw [← hf h hh]
  exact (fitted_restriction hL K γ h first ξ _ hc (P h.1)).2

theorem one_mass (hB : 0 < B) (hL : 2 ≤ L)
    (R : Finset Triple) {q : ℤ} (hf : ∀ h ∈ R, h.1 = k)
    (hq : ∀ h ∈ R, h.2.1+h.2.2.1+h.2.2.2 = q)
    {D : ℕ} (hD : 1 ≤ D)
    (hw : ∀ h ∈ R, ∀ ξ, G.good h ξ →
      M.physicalProduct B true (grid γ (scale L K h.1) h) (scale L K h.1) ξ ⊆ M.matrixBox D) :
    G.fullCost R (fun _ _ => 1) ≤ ENNReal.ofReal (M.bandVolume D) := by
  refine G.window_mass_bound hB true (truncationScale_pos hL K k) R hf hq
    (M.integerVerticalBox D) (M.boxOnes D) (M.boxOnes_energy hD) _ ?_
  intro h hh ξ hg
  exact M.physicalProduct_mass hB true _ (truncationScale_pos hL K h.1) ξ (hw h hh ξ hg)

end GridSelection
end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel.GridSelection

variable {d L K r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} (G : M.GridSelection L K r γ) {R : Finset Triple}
  {f g : Triple → M.CutoffVertical → ℝ}
local instance fineAggIndex : Fintype M.Index := M.finiteIndex

theorem good_add (hf : G.OnGood R f) (hg : G.OnGood R g) :
    G.OnGood R (fun h ξ => f h ξ + g h ξ) := by
  intro h hh
  convert (hf h hh).add (hg h hh) using 1
  funext ξ
  by_cases hξ : G.good h ξ <;> simp [hξ]

theorem good_scale (e : ℕ → ℝ) (hf : G.OnGood R f) :
    G.OnGood R (fun h ξ => e h.1 * f h ξ) := by
  intro h hh
  convert (measurable_const (a := e h.1)).mul (hf h hh) using 1
  funext ξ
  by_cases hξ : G.good h ξ <;> simp [hξ]

theorem good_sum {I : Type} [Fintype I] (p : I → Triple → M.CutoffVertical → ℝ)
    (hp : ∀ i, G.OnGood R (p i)) :
    G.OnGood R (fun h ξ => ∑ i, p i h ξ) := by
  intro h hh
  have hm : Measurable (fun ξ => ∑ i, if G.good h ξ then p i h ξ else 0) :=
    Finset.measurable_fun_sum _ fun i _ => hp i h hh
  convert hm using 1
  funext ξ
  by_cases hξ : G.good h ξ <;> simp [hξ]

theorem cost_add_le {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ h ξ, 0 ≤ f h ξ) (hg : ∀ h ξ, 0 ≤ g h ξ)
    (hm : G.OnGood R g) (hu : G.fullCost R f ≤ ENNReal.ofReal A)
    (hv : G.fullCost R g ≤ ENNReal.ofReal B) :
    G.fullCost R (fun h ξ => f h ξ + g h ξ) ≤ ENNReal.ofReal (A+B) := by
  rw [G.fullCost_add hf hg hm,ENNReal.ofReal_add ha hb]
  exact add_le_add hu hv

theorem cost_scale_le {A c : ℝ} (hc : 0 ≤ c)
    (hu : G.fullCost R f ≤ ENNReal.ofReal A) :
    G.fullCost R (fun h ξ => c*f h ξ) ≤ ENNReal.ofReal (c*A) := by
  rw [G.fullCost_mul hc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_of_nonneg_left hu bot_le

theorem cost_sum_le {I : Type} [Fintype I] (p : I → Triple → M.CutoffVertical → ℝ)
    {A D : ℝ} (ha : 0 ≤ A) (hd : (Fintype.card I : ℝ) ≤ D)
    (hn : ∀ i h ξ, 0 ≤ p i h ξ) (hp : ∀ i, G.OnGood R (p i))
    (hu : ∀ i, G.fullCost R (p i) ≤ ENNReal.ofReal A) :
    G.fullCost R (fun h ξ => ∑ i, p i h ξ) ≤ ENNReal.ofReal (D*A) := by
  rw [G.fullCost_sum p hn hp]
  refine (sum_le_sum fun i _ => hu i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ha),sum_const,card_univ,nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd ha)

set_option maxHeartbeats 800000 in
theorem energy_aggregate {I : Type} [Fintype I] (R : Finset Triple)
    (p : I → Triple → M.CutoffVertical → ℝ) (m : Triple → M.CutoffVertical → ℝ)
    (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (hs : ∑ k ∈ R.image Prod.fst, e k ≤ 1)
    {A B V T Y D c σ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (ht : 0 ≤ T) (hy : 1 ≤ Y) (hd : (Fintype.card I:ℝ) ≤ D) (hc : 0 ≤ c)
    (hn : ∀ h ξ, 0 ≤ f h ξ) (hp : ∀ i h ξ, 0 ≤ p i h ξ) (hm : ∀ h ξ, 0 ≤ m h ξ)
    (hmp : ∀ i, G.OnGood R (p i)) (hmm : G.OnGood R m) (ho : G.OnGood R (fun _ _ => 1))
    (hf : G.fullCost R f ≤ ENNReal.ofReal (A*Y*V))
    (hprod : ∀ i, G.fullCost R (p i) ≤ ENNReal.ofReal (B*Y*V))
    (hmass : ∀ k ∈ R.image Prod.fst, G.fullCost (R.filter fun h => h.1 = k) m ≤ ENNReal.ofReal V)
    (hone : ∀ k ∈ R.image Prod.fst,
      G.fullCost (R.filter fun h => h.1 = k) (fun _ _ => 1) ≤ ENNReal.ofReal (T*V))
    (h : ∀ a ∈ R, ∀ ξ, G.good a ξ → g a ξ ≤
      2*(f a ξ + e a.1*(r*m a ξ)) + (c*σ^2)*∑ i, (p i a ξ + e a.1*(r:ℝ)^2)) :
    G.fullCost R g ≤ ENNReal.ofReal
      ((2*(A+r) + (c*D*(B+(r:ℝ)^2*T))*σ^2)*Y*V) := by
  let w (a : Triple) (ξ : M.CutoffVertical) := e a.1 * m a ξ
  let v (a : Triple) (_ : M.CutoffVertical) := e a.1 * 1
  let x (a : Triple) (ξ : M.CutoffVertical) := f a ξ + (r:ℝ) * w a ξ
  let z (i : I) (a : Triple) (ξ : M.CutoffVertical) := p i a ξ + (r:ℝ)^2 * v a ξ
  have hY : 0 ≤ Y := zero_le_one.trans hy
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hd
  have hw : G.fullCost R w ≤ ENNReal.ofReal (Y*V) :=
    (G.fullCost_weighted R e he hs m hmass).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hv hy))
  have h₁ : G.fullCost R v ≤ ENNReal.ofReal (T*Y*V) :=
    (G.fullCost_weighted R e he hs (fun _ _ => 1) hone).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ht hy) hv))
  have hw₀ (a ξ) : 0 ≤ (r:ℝ) * w a ξ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (he _) (hm a ξ))
  have hv₀ (a ξ) : 0 ≤ (r:ℝ)^2 * v a ξ :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (he _) zero_le_one)
  have hx := G.cost_add_le (by positivity : 0 ≤ A*Y*V) (by positivity : 0 ≤ (r:ℝ)*(Y*V))
    hn hw₀ (G.good_scale (fun _ => r) (G.good_scale e hmm)) hf
      (G.cost_scale_le (Nat.cast_nonneg r) hw)
  have hmz (i) : G.OnGood R (z i) :=
    G.good_add (hmp i) (G.good_scale (fun _ => (r:ℝ)^2) (G.good_scale e ho))
  have hz (i) : G.fullCost R (z i) ≤ ENNReal.ofReal (B*Y*V+(r:ℝ)^2*(T*Y*V)) :=
    G.cost_add_le (by positivity) (by positivity) (hp i) hv₀
      (G.good_scale (fun _ => (r:ℝ)^2) (G.good_scale e ho)) (hprod i)
      (G.cost_scale_le (sq_nonneg _) h₁)
  have hzn (i a ξ) : 0 ≤ z i a ξ := add_nonneg (hp i a ξ) (hv₀ a ξ)
  have hz' := G.cost_sum_le z (by positivity : 0 ≤ B*Y*V+(r:ℝ)^2*(T*Y*V)) hd hzn hmz hz
  have hx' : G.fullCost R (fun a ξ => 2*x a ξ) ≤
      ENNReal.ofReal (2*(A*Y*V+r*(Y*V))) := G.cost_scale_le (by norm_num) hx
  have hc' : 0 ≤ c*σ^2 := by positivity
  have hfinal := G.cost_add_le (by positivity : 0 ≤ 2*(A*Y*V+r*(Y*V)))
    (by positivity : 0 ≤ c*σ^2*(D*(B*Y*V+(r:ℝ)^2*(T*Y*V))))
    (fun a ξ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (hn a ξ) (hw₀ a ξ)))
    (fun a ξ => mul_nonneg hc' (sum_nonneg fun i _ => hzn i a ξ))
    (G.good_scale (fun _ => c*σ^2) (G.good_sum z hmz)) hx' (G.cost_scale_le hc' hz')
  refine le_trans ?_ (hfinal.trans_eq (congrArg ENNReal.ofReal (by ring)))
  refine G.fullCost_mono fun a ha' ξ hg => (h a ha' ξ hg).trans_eq ?_
  simp only [w,v,x,z,mul_one,mul_left_comm (e a.1) (r:ℝ),mul_comm (e a.1) ((r:ℝ)^2)]

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d L K r B C₀ N j u ℓ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} {R : Finset Triple}
local instance fineLevelIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 60000

variable (M) in
def fineNorm (B C₀ : ℕ) :=
  M.productWindowNormConstant (M.physicalWindowRadius B C₀) (M.incidenceCubeMass B)

namespace IncidenceGrid
variable (D : M.IncidenceGrid L K)

theorem data_norm (hd : D.Inputs C₀ N) (hB : 0 < B)
    (first : Bool) (F : M.EntryKernel) {σ : ℝ} (hσ : 0 < σ)
    (h : Triple) (hh : h ∈ D.R) (ξ : M.CutoffVertical)
    (W : Finset M.IncidenceRow) (hw : M.fittedRows B L K D.γ first h ξ ⊆ W) :
    let Y := M.gramTileKernel (if first then .P else .S) D.hL K F σ
    ‖GridSelection.dataMatrix B L K D.γ first Y h ξ‖ ≤ M.fineNorm B C₀*σ := by
  intro Y
  have hc : M.rowComplete B first (grid D.γ (scale L K h.1) h) (scale L K h.1) ξ
      (W.image Prod.snd) := fun x hx => mem_image_of_mem Prod.snd (hw hx)
  refine (fitted_restriction D.hL K D.γ h first ξ _ hc (Y h.1)).1.trans ?_
  exact M.truncated_window_bound D.hL (Nat.cast_nonneg C₀) hσ.le hB _ ξ
    (D.test_position hd h.1 0 h (mem_filter.mpr ⟨hh,rfl⟩)) first F _

theorem fine_weighted_mass (hd : D.Inputs C₀ N) (hB : 0 < B)
    (G : M.GridSelection L K r D.γ) (hR : R ⊆ D.R)
    (first : Bool) (F : M.EntryKernel) (hs : M.entrySupported (M.matrixBox N) F)
    (hu : ∀ p, ‖F p‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ)
    (W : Finset M.IncidenceRow)
    (hw : ∀ h ∈ R, ∀ ξ, G.good h ξ → M.fittedRows B L K D.γ first h ξ ⊆ W)
    (k : ℕ) (hk : k ∈ R.image Prod.fst) :
    let Y := M.gramTileKernel (if first then .P else .S) D.hL K F σ
    G.fullCost (R.filter fun h => h.1 = k)
      (fun h ξ => matrixHSsq (GridSelection.dataMatrix B L K D.γ first Y h ξ)) ≤
      ENNReal.ofReal (M.bandVolume N) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
  refine G.gram_kernel_mass hB D.hL first (D.level p (hR hp)) _ (q := D.q p.1)
    (fun _ hh => (mem_filter.mp hh).2) ?_ hd.scale_le F hs hu hσ W
    (fun _ hh => hw _ (mem_filter.mp hh).1)
  intro h hh
  obtain ⟨hh,he⟩ := mem_filter.mp hh
  rw [D.plane h (hR hh),he]

theorem fine_weighted_one (hd : D.Inputs C₀ N) (hB : 0 < B)
    (G : M.GridSelection L K r D.γ) (hR : R ⊆ D.R) {T : ℕ} (ht : 1 ≤ T)
    (hw : ∀ h ∈ R, ∀ ξ, G.good h ξ →
      M.physicalProduct B true (grid D.γ (scale L K h.1) h) (scale L K h.1) ξ ⊆ M.matrixBox (T*N))
    (k : ℕ) (_hk : k ∈ R.image Prod.fst) :
    G.fullCost (R.filter fun h => h.1 = k) (fun _ _ => 1) ≤
      ENNReal.ofReal ((T:ℝ)^M.homogeneousDimension*M.bandVolume N) := by
  have hN : 0 < N := (truncationScale_pos D.hL K 0).trans_le hd.scale_le
  refine (G.one_mass hB D.hL (k := k) _ (q := D.q k)
    (fun _ hh => (mem_filter.mp hh).2) ?_ (Nat.mul_pos ht hN)
    (fun _ hh => hw _ (mem_filter.mp hh).1)).trans_eq ?_
  · intro h hh
    obtain ⟨hh,he⟩ := mem_filter.mp hh
    rw [D.plane h (hR hh),he]
  · rw [bandVolume,bandVolume,Nat.cast_mul,mul_pow,mul_left_comm]

end IncidenceGrid
end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.GridSelection

variable {d K L B j u r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {γ : Origins} (G : M.GridSelection L K r γ)
local instance gridPointIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 220000

theorem finePoint_char {X : Finset M.IncidenceRow} {Q : ℕ}
    (z : M.IncidenceLabel Q) (x : X) :
    ‖retainedCharacter (M.localRow X) z x‖ = 1 := by
  unfold retainedCharacter
  rw [norm_finiteCoordinateCharacter]

theorem finePoint_sum {X : Finset M.IncidenceRow} {A : M.BandList}
    (hA : bandListBound r A) (first : Bool) (x : X) :
    ∑ i, ‖M.gridFactors r A first X i x‖^2 ≤ (r:ℝ) := by
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (M.gridFactor_bound hA first i x.val) 2).trans_eq ?_
  simp


theorem residual_gain_rows {X Z D I J H : Type} [Fintype X] [Fintype D] [Fintype I]
    [Fintype Z] [Fintype J] [Fintype H] [Nonempty X] [Nonempty D] [Nonempty Z]
    [dx : DecidableEq X] (A : TailFrame X D I)
    (P : Matrix X Z ℂ) (f : J → X → ℂ) (χ : H → X → ℂ) (T : Matrix X (J × H) ℂ)
    (hT : T = coarseDesign f χ)
    {η σ B e b : ℝ} (hη : 0 < η) (hP : ‖P‖ ≤ B*σ) (he : 0 ≤ e)
    (hg : A.gram e) (hb : 0 ≤ b) (hf : ∀ x, ∑ i, ‖f i x‖^2 ≤ b)
    (hχ : ∀ a x, ‖χ a x‖ = 1) :
    A.energy (fittedResidual T hη P) f ≤
      2*(A.rawGain P f + 2*e*(b*matrixHSsq P)) + (2*((2*Real.sqrt η)⁻¹*B)^2*σ^2) *
        ∑ a, (A.productGain f (χ a) + 2*e*b^2) := by
  cases Subsingleton.elim (Classical.typeDecidableEq X) dx
  exact A.residual_gain_of_eq P f χ T hT hη hP he hg hb hf hχ

theorem finePoint_core {X : Finset M.IncidenceRow} [Nonempty ↥X]
    {Z D I : Type} [Fintype Z] [Fintype D] [Fintype I] [Nonempty Z] [Nonempty D]
    (F : TailFrame X D I) (A : M.BandList) (hA : bandListBound r A) (first : Bool)
    (Q : ℕ) (P : Matrix X Z ℂ) {η σ C e : ℝ} (hη : 0 < η)
    (hp : ‖P‖ ≤ C*σ) (he : 0 ≤ e) (hg : F.gram e) :
    let f := M.gridFactors r A first X
    F.energy (fittedResidual (M.gridWhole r Q A first X) hη P) f ≤
      2*(F.rawGain P f + 2*e*(r*matrixHSsq P)) +
      (2*((2*Real.sqrt η)⁻¹*C)^2*σ^2) *
        ∑ z : M.IncidenceLabel Q, (F.productGain f (retainedCharacter (M.localRow X) z) + 2*e*(r:ℝ)^2) := by
  intro f
  exact residual_gain_rows F P f (retainedCharacter (M.localRow X)) _
    (M.gridWhole_coarse (r := r) (Q := Q) A first X) hη hp he hg (Nat.cast_nonneg r)
    (finePoint_sum hA first) (finePoint_char (M := M))


theorem fineEnergy_bound (H : M.GridAccuracy B) (hB : 0 < B) (hL : 2 ≤ L)
    (first : Bool) (P : ℕ → M.EntryKernel) {η σ C : ℝ} (hη : 0 < η)
    (h : Triple) (ξ : M.CutoffVertical)
    (ht : ∃ s : ℕ, scale L K h.1 = 2^s) (ha : ResolutionAllowed H.C H.p (scale L K h.1) j)
    (hp : ‖dataMatrix B L K γ first P h ξ‖ ≤ C*σ) :
    let e := H.gramFactor j (scale L K h.1)
    G.fineEnergy H u j first P hη h ξ ≤
      2*(G.fineRaw H j first P h ξ + 2*e*(r*matrixHSsq (dataMatrix B L K γ first P h ξ))) +
      (2*((2*Real.sqrt η)⁻¹*C)^2*σ^2) *
        ∑ z : M.IncidenceLabel (2^u), (G.fineProduct H j first z h ξ + 2*e*(r:ℝ)^2) := by
  intro e
  let t := scale L K h.1
  let X := M.fittedRows B L K γ first h ξ
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  let hx : Nonempty ↥X := M.fittedRows_nonempty hB hL K γ first h ξ
  let hz : Nonempty ↥Z := by
    rw [nonempty_coe_sort,← Finset.card_pos]
    unfold Z
    rw [shiftedTestColumn,card_map,tileInterval_card]
    exact truncationScale_pos hL K _
  let hd : Nonempty (M.CellIndex ((2^j)^H.b)) :=
    ⟨⟨⟨0,by positivity⟩,fun _ => ⟨0,by positivity⟩⟩⟩
  have hg := (H.physical_gram hB ht ha first (grid γ t h) ξ).2
  simp only [fineEnergy,fineRaw,fineProduct,fineFrame,dataMatrix]
  exact finePoint_core (M.gridFrame (2^j) B ((2^j)^H.b) (by positivity) first (grid γ t h) t ξ X)
    (G.A h ξ) (G.bound h ξ) first (2^u)
    (rowOperator X Z X.card (P h.1)) hη hp (H.gramFactor_nonneg j t) hg

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d L K r B C₀ N j u ℓ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {R : Finset Triple} {a b a' b' : ℝ}
local instance fineSumIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 60000

variable (D : M.IncidenceGrid L K)

theorem fine_energy_total (hd : D.Inputs C₀ N) (hB : M.IsIncidenceRadius B)
    (hl : L = 2^ℓ) (he : 2 ∣ L) (H : M.GridAccuracy B) (F : M.GridFits H L C₀)
    (U : M.ListResult ℓ K N D.H a b) (V : M.ListResult ℓ K N D.H a' b')
    (G : M.GridSelection L K r D.γ) (hR : R ⊆ D.R)
    (ha : ∀ h ∈ R, ResolutionAllowed H.C H.p (scale L K h.1) j)
    (hfixed : G.FixedOnCubes D.R) (W : Finset M.IncidenceRow)
    (first : Bool) (hc : FitTests.Common (U.changeLists V) W first F.m₀ G D.R B C₀)
    {T : ℕ} (ht : 1 ≤ T)
    (hw : ∀ h ∈ D.R, ∀ ξ, G.good h ξ →
      M.physicalProduct B true (grid D.γ (scale L K h.1) h) (scale L K h.1) ξ ⊆ M.matrixBox (T*N))
    (P : M.EntryKernel) (hs : M.entrySupported (M.matrixBox N) P) (hp : ∀ x, ‖P x‖ ≤ 1)
    {η σ C : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hC : 0 ≤ C)
    (hg : 1+((H.b*j:ℕ):ℝ)+((2:ℝ)^j)^
      (((Fintype.card M.verticalIndices+2+H.b*M.rowDimension*d:ℕ):ℝ)*F.ε) ≤
        C*((2:ℝ)^j)^(H.δ/2)) :
    let Z := ListResult.differenceBudget M b b'
    let Y := M.gramTileKernel (if first then .P else .S) D.hL K P σ
    let A := 2*((r:ℝ)*(F.U+F.V*(Z+1))*C+r)
    let A' := 2*((2*Real.sqrt η)⁻¹*M.fineNorm B C₀)^2*((2^u:ℕ):ℝ)^(Fintype.card M.verticalIndices+2)*
      (F.P*(Z+1)*(r:ℝ)^2*C+(r:ℝ)^2*(T:ℝ)^M.homogeneousDimension)
    G.fullCost R (G.fineEnergy H u j first Y hη) ≤
      ENNReal.ofReal ((A+A'*σ^2)*((2:ℝ)^j)^(H.δ/2)*M.bandVolume N) := by
  intro Z Y A A'
  have ht' (h : Triple) (_hh : h ∈ R) : ∃ s : ℕ, scale L K h.1 = 2^s :=
    ⟨markDepth ℓ K h.1,(markDepth_scale hl K h.1).symm⟩
  have hfixed' : G.FixedOnCubes R := fun h hh => hfixed h (hR hh)
  have hc' : FitTests.Common (U.changeLists V) W first F.m₀ G R B C₀ :=
    ⟨fun h hh => hc.rows h (hR hh),fun h hh => hc.physical h (hR hh)⟩
  have hz : 0 ≤ Z := (U.changeLists_budget V).nonneg
  have hu := F.hU
  have hv := F.hV
  have hf := F.hP
  have hδ := H.hd
  have hvol : (N:ℝ)^M.homogeneousDimension ≤ M.bandVolume N :=
    le_mul_of_one_le_left (by positivity) M.one_le_band_constant
  have hvol' : 0 ≤ M.bandVolume N := (by positivity : 0 ≤ (N:ℝ)^M.homogeneousDimension).trans hvol
  have hpow : 1 ≤ ((2:ℝ)^j)^(H.δ/2) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hnum : (Fintype.card (M.IncidenceLabel (2^u)):ℝ) ≤
      ((2^u:ℕ):ℝ)^(Fintype.card M.verticalIndices+2) := by
    exact_mod_cast M.incidenceLabel_card (2^u)
  have hg' : 1+((H.b*j:ℕ):ℝ) ≤ C*((2:ℝ)^j)^(H.δ/2) :=
    le_trans (le_add_of_nonneg_right (by positivity)) hg
  let T₀ := D.fitTests hd he hR
  have ht₀ := U.changeLists_scale V hl (le_refl K)
  have ht₁ : scale L K K = 2^(U.changeLists V).level K := by
    simp only [ListResult.changeLists,min_self,markDepth_scale hl]
  have hr := T₀.fine_raw_bound (U.changeLists V) W first F.m₀ G H F.ha hB.1 ht₀ hc'
    j ht' ha hd.scale_le (U.changeLists_budget V) P hs hp hσ hσ' F.raw hu hv F.hε.le hg
  have hprod := T₀.fine_product_bound (U.changeLists V) W first F.m₀ G H F.ha hB.1 ht₀ hc'
    j ht' ha ht₁ (U.changeLists_budget V) F.product hf hg' (u := u)
  refine G.energy_aggregate (f := G.fineRaw H j first Y)
    R (G.fineProduct (u := u) H j first)
    (fun h ξ => matrixHSsq (GridSelection.dataMatrix B L K D.γ first Y h ξ))
    (fun k => 2*H.gramFactor j (scale L K k))
    (fun k => mul_nonneg (by norm_num) (H.gramFactor_nonneg j _))
    (GridSelection.fine_gram_sum D.hL H (fun h hh => D.level h (hR hh)) ha)
    (by positivity : 0 ≤ (r:ℝ)*(F.U+F.V*(Z+1))*C)
    (by positivity : 0 ≤ F.P*(Z+1)*(r:ℝ)^2*C) hvol'
    (by positivity : 0 ≤ (T:ℝ)^M.homogeneousDimension) hpow hnum
    (by positivity : 0 ≤ 2*((2*Real.sqrt η)⁻¹*M.fineNorm B C₀)^2) (σ := σ)
    (fun h ξ => TailFrame.rawGain_nonneg _ _ _)
    (fun z h ξ => TailFrame.productGain_nonneg _ _ _) (fun h ξ => matrixHSsq_nonneg _)
    (G.good_product hB.1 D.hL first H hfixed') (G.good_mass hB.1 D.hL first hfixed' Y)
    (G.good_grid hB.1 D.hL first 1 1 hfixed' fun _ _ _ _ => 1)
    (hr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvol (by positivity))))
    (fun z => (hprod z).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hvol (by positivity))))
    (D.fine_weighted_mass hd hB.1 G hR first P hs hp hσ W hc'.rows)
    (D.fine_weighted_one hd hB.1 G hR ht (fun h hh => hw h (hR hh))) ?_
  intro h hh ξ hξ
  exact G.fineEnergy_bound H hB.1 D.hL first Y hη h ξ (ht' h hh) (ha h hh)
    (D.data_norm hd hB.1 first P hσ h (hR hh) ξ W (hc'.rows h hh ξ hξ))

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

namespace FinerTest

abbrev inactive : FinerTest where
  X := Unit
  Y := Unit
  Z := Unit
  I := Unit
  J := Empty
  D := Unit
  left := ⟨1,fun _ => (),0⟩
  right := ⟨1,fun _ => (),0⟩
  P := 0
  S := 0
  sign := 0
  sign_bound := (norm_zero : ‖(0 : Matrix Unit Unit ℂ)‖ = 0).trans_le zero_le_one
  f := 0
  g := 0
  Δ := 0
  cancels := by simp

theorem inactive_bounds :
    ‖inactive.Δ‖ = 0 ∧ inactive.cost = 0 ∧ inactive.leftEnergy = 0 ∧ inactive.rightEnergy = 0 := by
  refine ⟨norm_zero,?_,?_,?_⟩
  · change ‖(_ * (0 : Matrix Unit Unit ℂ) : Matrix Unit Unit ℂ).trace‖ = 0
    rw [Matrix.mul_zero,Matrix.trace_zero,norm_zero]
  · unfold leftEnergy TailFrame.energy
    apply sum_of_isEmpty
  · unfold rightEnergy TailFrame.energy
    apply sum_of_isEmpty

end FinerTest

namespace GradedModel.GridSelection

variable {d L K r : ℕ} {γ : Origins} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (G : M.GridSelection L K r γ)

local instance fineFamilyIndex : Fintype M.Index := M.finiteIndex

def gated (R : Finset Triple) (f : Triple → M.CutoffVertical → ℝ)
    (p : Triple × M.CutoffVertical) : ℝ :=
  if p.1 ∈ R ∧ G.good p.1 p.2 then f p.1 p.2 else 0

omit [M.AxisLaws] in
theorem gated_measurable {R : Finset Triple} {f : Triple → M.CutoffVertical → ℝ}
    (hm : ∀ h ∈ R, Measurable (fun ξ => if G.good h ξ then f h ξ else 0)) :
    Measurable (G.gated R f) := by
  apply measurable_from_prod_countable_right
  intro h
  by_cases hh : h ∈ R
  · simpa only [gated,hh,true_and] using hm h hh
  · simpa only [gated,hh,false_and,ite_false] using
      (measurable_const : Measurable (fun _ : M.CutoffVertical => (0:ℝ)))

theorem choose_fine_tests {δ E : ℝ} (hE : 0 ≤ E) (S : Finset ℕ)
    (R : ℕ → Finset Triple) (g x y : ℕ → Triple → M.CutoffVertical → ℝ)
    (h : ∀ j ∈ S, ∀ a ∈ R j, ∀ ξ, G.good a ξ →
      ∃ w : FinerTest, ‖w.Δ‖ ≤ E*resolutionDecay δ j ∧ w.cost = g j a ξ ∧
        w.leftEnergy = x j a ξ ∧ w.rightEnergy = y j a ξ) :
    ∃ W : ℕ → Triple × M.CutoffVertical → FinerTest, ∀ j ∈ S,
      (∀ p, ‖(W j p).Δ‖ ≤ E*resolutionDecay δ j) ∧
      (fun p => (W j p).cost) = G.gated (R j) (g j) ∧
      (fun p => (W j p).leftEnergy) = G.gated (R j) (x j) ∧
      (fun p => (W j p).rightEnergy) = G.gated (R j) (y j) := by
  let W (j : ℕ) (p : Triple × M.CutoffVertical) :=
    if hp : j ∈ S ∧ p.1 ∈ R j ∧ G.good p.1 p.2 then
      (h j hp.1 p.1 hp.2.1 p.2 hp.2.2).choose else FinerTest.inactive
  refine ⟨W,?_⟩
  intro j hj
  have hf (p : Triple × M.CutoffVertical) :
      ‖(W j p).Δ‖ ≤ E*resolutionDecay δ j ∧
      (W j p).cost = G.gated (R j) (g j) p ∧
      (W j p).leftEnergy = G.gated (R j) (x j) p ∧
      (W j p).rightEnergy = G.gated (R j) (y j) p := by
    by_cases hp : p.1 ∈ R j ∧ G.good p.1 p.2
    · have hw : W j p = (h j hj p.1 hp.1 p.2 hp.2).choose := by
        unfold W
        rw [dite_eq_left (And.intro hj hp)]
      rw [hw]
      simp only [gated,ite_eq_left hp]
      exact (h j hj p.1 hp.1 p.2 hp.2).choose_spec
    · have hw : W j p = FinerTest.inactive := by
        unfold W
        rw [dite_eq_right (show ¬ (j ∈ S ∧ p.1 ∈ R j ∧ G.good p.1 p.2) from fun h => hp h.2)]
      rw [hw]
      simp only [gated,ite_eq_right hp]
      exact ⟨FinerTest.inactive_bounds.1.trans_le
        (mul_nonneg hE (resolutionDecay_pos δ j).le),FinerTest.inactive_bounds.2⟩
  exact ⟨fun p => (hf p).1,funext fun p => (hf p).2.1,funext fun p => (hf p).2.2.1,
    funext fun p => (hf p).2.2.2⟩

end GradedModel.GridSelection
end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.GridSelection

variable {d L K r : ℕ} {γ : Origins} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (G : M.GridSelection L K r γ) (hL : 2 ≤ L)
local instance fineSupplyIndex : Fintype M.Index := M.finiteIndex

theorem gated_total (R : Finset Triple) (hR : ∀ h ∈ R, h.1 ≤ K)
    (f : Triple → M.CutoffVertical → ℝ) :
    (principalTail M hL R hR).total (fun _ => G.gated R f) = G.fullCost R f := by
  rw [principalTail_total,fullCost]
  refine sum_congr rfl fun h hh => congrArg (_ * ·) ?_
  refine lintegral_congr fun ξ => ?_
  simp only [gated,hh,true_and]

include hL in
theorem supply_fine (rates : IncidenceRates) {X V σ E A B : ℝ} {u : ℕ}
    {Z : ℝ≥0∞} (S : Finset ℕ) (hS : ∀ j ∈ S, u < j)
    (R : ℕ → Finset Triple) (hR : ∀ j, ∀ h ∈ R j, h.1 ≤ K)
    (g x y : ℕ → Triple → M.CutoffVertical → ℝ)
    (he : 0 ≤ E) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hor : 2*E*resolutionConstant (rates.δ/2)*A ≤ rates.P X)
    (hco : 2*E*resolutionConstant (rates.δ/2)*B ≤ rates.R X (2^u))
    (h : ∀ j ∈ S, ∀ a ∈ R j, ∀ ξ, G.good a ξ →
      ∃ w : FinerTest, ‖w.Δ‖ ≤ E*resolutionDecay rates.δ j ∧ w.cost = g j a ξ ∧
        w.leftEnergy = x j a ξ ∧ w.rightEnergy = y j a ξ)
    (hm : ∀ j ∈ S, ∀ a ∈ R j, Measurable (fun ξ => if G.good a ξ then y j a ξ else 0))
    (hx : ∀ j ∈ S, G.fullCost (R j) (x j) ≤
      ENNReal.ofReal ((A+B*σ^2)*((2:ℝ)^j)^(rates.δ/2)*V))
    (hy : ∀ j ∈ S, G.fullCost (R j) (y j) ≤
      ENNReal.ofReal ((A+B*σ^2)*((2:ℝ)^j)^(rates.δ/2)*V))
    (hz : Z ≤ ∑ j ∈ S, G.fullCost (R j) (g j)) :
    Nonempty (FineControl rates X V σ u Z) := by
  obtain ⟨W,hw⟩ := G.choose_fine_tests he S R g x y h
  refine ⟨{
    Ω := Triple × M.CutoffVertical
    T := fun j => principalTail M hL (R j) (hR j)
    W := fun j _ => W j
    R := S
    fine := hS
    E := E
    A := A
    B := B
    he := he
    ha := ha
    hb := hb
    original := hor
    coarse := hco
    decay := fun j hj _ _ => (hw j hj).1
    regular := ?_
    left := ?_
    right := ?_
    covers := ?_
  }⟩
  · intro j hj k _
    exact ((hw j hj).2.2.2.symm ▸ G.gated_measurable (hm j hj) :
      Measurable (fun p => (W j p).rightEnergy)).aemeasurable
  · intro j hj
    rw [(hw j hj).2.2.1,G.gated_total]
    exact hx j hj
  · intro j hj
    rw [(hw j hj).2.2.2,G.gated_total]
    exact hy j hj
  · refine hz.trans_eq (sum_congr rfl fun j hj => ?_)
    rw [(hw j hj).2.1,G.gated_total]

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open scoped Classical
namespace NilpotentActions.GradedModel

private theorem fine_scale {θ X D W : ℝ} {r Q c : ℕ} (hθ : 0 < θ) (hx : θ⁻¹ ≤ X)
    (hr : (r:ℝ) ≤ D*W) (hw : 1 ≤ W) (hq : 1 ≤ (Q:ℝ)) (hd : 0 ≤ D) :
    (2*Real.sqrt (wholeEta θ r Q c c))⁻¹ ≤ (1+2*D)*W*(Q:ℝ)^(c+1)*X := by
  have hs := zero_lt_one.trans_le (one_le_wholeScale r Q c c)
  have hq' : 1 ≤ (Q:ℝ)^(c+1) := one_le_pow₀ hq
  have hw' := zero_le_one.trans hw
  rw [wholeEta,Real.sqrt_sq (div_pos hθ hs).le]
  calc
    _ ≤ (θ / wholeScale r Q c c)⁻¹ := inv_anti₀ (div_pos hθ hs) (by linarith [div_pos hθ hs])
    _ = wholeScale r Q c c * θ⁻¹ := by rw [inv_div,div_eq_mul_inv]
    _ ≤ (1+2*D)*W*(Q:ℝ)^(c+1)*X := by
      apply mul_le_mul _ hx (by positivity) (by positivity)
      unfold wholeScale wholeColumnBound
      push_cast
      linarith only [one_le_mul_of_one_le_of_one_le hw hq',
        mul_le_mul_of_nonneg_right hr (zero_le_one.trans hq')]

private theorem fine_small {H E F U D G W s z : ℝ}
    (hH : 0 ≤ H) (he : 0 ≤ E) (hf : 0 ≤ F) (hu : 0 ≤ U)
    (hd : 0 ≤ D) (hw : 1 ≤ W) (hs : s ≤ D*W) (hz : z+1 ≤ G*W)
    (hz' : 0 ≤ z) :
    H*(2*(s*(E+F*(z+1))*U+s)) ≤ H*(2*(D*(E+F*G)*U+D))*W^2 := by
  have hw' := zero_le_one.trans hw
  have ha : E+F*(z+1) ≤ (E+F*G)*W := by
    linarith only [le_mul_of_one_le_right he hw,mul_le_mul_of_nonneg_left hz hf]
  have hb : s ≤ D*W^2 := hs.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hw two_ne_zero) hd)
  have hc := mul_le_mul hs ha (by positivity) (by positivity)
  refine le_trans (b := H*(2*(D*W*((E+F*G)*W)*U+D*W^2))) ?_ (by exact le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hc hu) hb) (by norm_num)) hH

set_option maxHeartbeats 550000 in
private theorem fine_large {H E U V D G W Y X s z k : ℝ} (C' : ℝ)
    (hH : 0 ≤ H) (he : 0 ≤ E) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hg : 0 ≤ G) (hw : 1 ≤ W) (hy : 0 ≤ Y)
    (hs' : 0 ≤ s) (hs : s ≤ D*W) (hz : z+1 ≤ G*W) (hz' : 0 ≤ z)
    (hk : 0 ≤ k) (hk' : k ≤ (1+2*D)*W*Y*X) :
    H*(2*(k*C')^2*Y*(E*(z+1)*s^2*U+s^2*V)) ≤
      H*(2*((1+2*D)*C')^2*(E*G*D^2*U+D^2*V))*W^5*X^2*Y^3 := by
  have hw' := zero_le_one.trans hw
  have h₁ : (k*C')^2 ≤ ((1+2*D)*W*Y*X*C')^2 := by
    rw [mul_pow,mul_pow _ C']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk' _) (sq_nonneg _)
  have h₂ : E*(z+1)*s^2*U+s^2*V ≤ (E*G*D^2*U+D^2*V)*W^3 := by
    calc
      _ ≤ E*(G*W)*(D*W)^2*U+(D*W)^2*V := by gcongr
      _ ≤ E*(G*W)*(D*W)^2*U+(D*W)^2*V*W :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hw)
      _ = _ := by ring
  calc
    _ ≤ H*(2*((1+2*D)*W*Y*X*C')^2*Y*((E*G*D^2*U+D^2*V)*W^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hy) h₂ (by positivity) (by positivity)) hH
    _ = _ := by ring

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance fineRateFinite : Fintype M.Index := M.finiteIndex

set_option maxHeartbeats 1300000 in
/-- The choice of the two polynomial rates is uniform in both thresholds, the
number of entries and the range of retained orders. -/
theorem fine_rate (P a H E F U E' V C' : ℝ)
    (hP : 0 ≤ P) (ha : 0 ≤ a) (hH : 0 ≤ H) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hu : 0 ≤ U) (he' : 0 ≤ E') (hv : 0 ≤ V) :
    ∃ C ≥ (0:ℝ), ∃ b : ℕ, ∀ rates : IncidenceRates, C ≤ rates.C → b ≤ rates.B →
    ∀ {J θ θ' : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 → θ ≤ θ' → ∀ u : ℕ,
    let r := ⌈P*(J/θ)^a⌉₊ + ⌈P*(J/θ')^a⌉₊
    let Q : ℕ := 2^u
    let η := wholeEta θ r Q (Fintype.card (Option M.verticalIndices))
      (Fintype.card (Option M.verticalIndices))
    let Z := ListResult.differenceBudget M (P*(J/θ)^a) (P*(J/θ')^a)
    H*(2*((r:ℝ)*(E+F*(Z+1))*U+r)) ≤ rates.P (2*J/θ) ∧
    H*(2*((2*Real.sqrt η)⁻¹*C')^2*(Q:ℝ)^(Fintype.card M.verticalIndices+2)*
      (E'*(Z+1)*(r:ℝ)^2*U+(r:ℝ)^2*V)) ≤ rates.R (2*J/θ) Q := by
  let T := M.matrixBallConstant M.productTileRadius
  let D := 2*(P+1)
  let G := D*T+1
  let A := H*(2*(D*(E+F*G)*U+D))
  let B := H*(2*((1+2*D)*C')^2*(E'*G*D^2*U+D^2*V))
  let m := ⌈a⌉₊
  let s := Fintype.card M.verticalIndices+2
  have hT : 0 ≤ T := M.matrixBallConstant_nonneg M.productTileRadius_nonneg
  have hD : 0 ≤ D := by unfold D; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max A B,hA.trans (le_max_left _ _),max (m*5+2) (s*3),?_⟩
  intro rates hc hb J θ θ' hj ht ht' hpair u r Q η Z
  let X := 2*J/θ
  let W := X^m
  let Y := (Q:ℝ)^s
  have hx : 1 ≤ X := (le_div_iff₀ ht).mpr (by linarith)
  have hx' : θ⁻¹ ≤ X := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hw : 1 ≤ W := one_le_pow₀ hx
  have hq : 1 ≤ (Q:ℝ) := by unfold Q; push_cast; exact one_le_pow₀ (by norm_num)
  have hy : 0 ≤ Y := by unfold Y; positivity
  obtain ⟨h₁,h₂⟩ := fitSlots_bounds hj ht ht' hpair hP ha
  have hr : (r:ℝ) ≤ D*W := h₂
  have hz : Z+1 ≤ G*W := by
    have h := mul_le_mul_of_nonneg_right (h₁.trans hr) hT
    change P*(J/θ)^a*T + P*(J/θ')^a*T + 1 ≤ (D*T+1)*W
    linarith only [h,hw]
  have hz' : 0 ≤ Z := by
    have := zero_lt_one.trans_le hj
    have := ht.trans_le hpair
    change 0 ≤ P*(J/θ)^a*T + P*(J/θ')^a*T
    positivity
  have hk : (2*Real.sqrt η)⁻¹ ≤ (1+2*D)*W*Y*X := by
    have h := fine_scale (c := Fintype.card (Option M.verticalIndices)) ht hx' hr hw hq hD
    have hs : Fintype.card (Option M.verticalIndices)+1 = s := by
      rw [Fintype.card_option]
    rw [hs] at h
    exact h
  have hl : m*5+2 ≤ rates.B := (le_max_left _ _).trans hb
  have hl' : s*3 ≤ rates.B := (le_max_right _ _).trans hb
  have hx₀ := zero_le_one.trans hx
  constructor
  · refine (fine_small hH he hf hu hD hw hr hz hz').trans ?_
    change A*(X^m)^2 ≤ rates.C * X^rates.B
    rw [← pow_mul]
    exact mul_le_mul ((le_max_left _ _).trans hc) (pow_le_pow_right₀ hx (by omega))
      (by positivity) rates.hc.le
  · refine (fine_large C' hH he' hu hv hG hw hy (Nat.cast_nonneg r) hr hz hz'
      (by positivity) hk).trans ?_
    change B*(X^m)^5*X^2*((Q:ℝ)^s)^3 ≤ rates.C*X^rates.B*(Q:ℝ)^rates.B
    rw [← pow_mul,← pow_mul,mul_assoc B,← pow_add]
    exact mul_le_mul (mul_le_mul ((le_max_right _ _).trans hc) (pow_le_pow_right₀ hx hl)
      (by positivity) rates.hc.le) (pow_le_pow_right₀ hq hl')
      (by positivity) (mul_nonneg rates.hc.le (by positivity))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance fineFinishIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 65000

theorem grid_fine_supply {L ℓ : ℕ} (hL : 2 ≤ L) (hl : L = 2^ℓ) (he : 2 ∣ L)
    (C₀ : ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    {B : ℕ} (H : M.GridAccuracy B) (hB : M.IsIncidenceRadius B)
    (F : M.GridFits H L C₀) (D₀ : ℕ) (hD : 1 ≤ D₀) :
    ∃ k : ℕ, ∃ C : ℝ, ∀ s : IncidenceRates, s.δ = H.δ → s.ε = F.ε →
      k ≤ s.B → C ≤ s.C → F.ControlsFine ℓ D₀ P E s := by
  obtain ⟨A,hA,hg⟩ := resolution_growth H.hd H.b
  have hd := H.hd
  have ht := H.factor_nonneg
  have hu := F.hU
  have hv := F.hV
  have hp := F.hP
  have hr : 0 ≤ 2*H.factor*resolutionConstant (H.δ/2) :=
    mul_nonneg (by positivity) (resolutionConstant_pos (by positivity)).le
  obtain ⟨C,_,k,hc⟩ := M.fine_rate P E (2*H.factor*resolutionConstant (H.δ/2))
    F.U F.V A F.P ((D₀:ℝ)^M.homogeneousDimension) (M.fineNorm B C₀)
    hP hE hr hu hv hA.le hp (by positivity)
  refine ⟨k,C,?_⟩
  intro s hδ _ hk hC K N n D hN J θ θ' Y Z hJ hθ hθ' hpair U V r c W G hfixed
    hcommon hwin hcomplete u hpos hη
  let I := IncidenceFamily.long L K H.C H.p u
  let S := Ico (u+1) (I.sup (scale L K)+1)
  let R (j : ℕ) := D.R.filter fun h => h.1 ∈ I ∧ ResolutionAllowed H.C H.p (scale L K h.1) j
  have hR (j) : R j ⊆ D.R := filter_subset _ _
  have hres (j) (h) (hh : h ∈ R j) : ResolutionAllowed H.C H.p (scale L K h.1) j :=
    (mem_filter.mp hh).2.2
  have hstep (j) (hj : j ∈ S) : u < j := (mem_Ico.mp hj).1
  let z := ListResult.differenceBudget M (P*(J/θ)^E) (P*(J/θ')^E)
  have hz : 0 ≤ z := (U.changeLists_budget V).nonneg
  let η := wholeEta θ r (2^u) c c
  let X := 2*((r:ℝ)*(F.U+F.V*(z+1))*A+r)
  let X' := 2*((2*Real.sqrt η)⁻¹*M.fineNorm B C₀)^2*((2^u:ℕ):ℝ)^(Fintype.card M.verticalIndices+2)*
    (F.P*(z+1)*(r:ℝ)^2*A+(r:ℝ)^2*(D₀:ℝ)^M.homogeneousDimension)
  have h₀ := hc s hC hk hJ hθ hθ' hpair u
  have hx : 2*H.factor*resolutionConstant (s.δ/2)*X ≤ s.P (2*J/θ) := by
    rw [hδ]
    exact h₀.1
  have hx' : 2*H.factor*resolutionConstant (s.δ/2)*X' ≤ s.R (2*J/θ) (2^u) := by
    rw [hδ,← show ((2^u:ℕ):ℝ) = (2:ℝ)^u by rw [Nat.cast_pow,Nat.cast_ofNat]]
    exact h₀.2
  have hg' (j : ℕ) : 1+((H.b*j:ℕ):ℝ)+((2:ℝ)^j)^
      (((Fintype.card M.verticalIndices+2+H.b*M.rowDimension*d:ℕ):ℝ)*F.ε) ≤
        A*((2:ℝ)^j)^(H.δ/2) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      hg (show (2^j:ℕ) = 2^j from rfl) (show H.b*j = H.b*j from rfl) _ F.small
  let g := fun j => G.fullStep B H.b u (D.padP n) (D.padS n) hη (j-1)
  let x := fun j => G.fineEnergy H u j true (D.padP n) hη
  let y := fun j => G.fineEnergy H u j false (D.padS n) hη
  refine G.supply_fine hL s S hstep R (fun j h hh => D.level h (hR j hh)) g x y ht
    (by unfold X; positivity) (by unfold X'; positivity) hx hx' ?_ ?_ ?_ ?_ ?_
  · intro j hj a ha ξ _
    have hja := hstep j hj
    have hja' : j-1+1 = j := by omega
    have hq : ∃ q : ℕ, scale L K a.1 = 2^q :=
      ⟨markDepth ℓ K a.1,(markDepth_scale hl K a.1).symm⟩
    have h := G.step_witness (u := u) (j := j-1) H hB (D.padP n) (D.padS n) hη a ξ hq
      (by omega) (by rw [hja']; exact hres j a ha)
    rw [hja'] at h
    rw [hδ]
    exact h
  · intro j _ a ha
    exact G.good_fine (j := j) (u := u) hB.1 hL false H hfixed (D.padS n) hη a (hR j ha)
  · intro j _
    rw [hδ]
    exact D.fine_energy_total hN hB hl he H F U V G (hR j) (hres j) hfixed W true
      (hcommon true) hD hwin D.P hN.P hN.p hη (n.pos) (n.le)
      hA.le (hg' j)
  · intro j _
    rw [hδ]
    exact D.fine_energy_total hN hB hl he H F U V G (hR j) (hres j) hfixed W false
      (hcommon false) hD hwin D.S hN.S hN.s hη (n.pos) (n.le)
      hA.le (hg' j)
  · exact (D.padded_steps n G hB H.b H.C H.p u hη hcomplete hpos).le

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
  {r B q Q j J t : ℕ} {X Y W V : Finset M.IncidenceRow} {Z : Type} [Fintype Z]

local instance gridTraceIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 1000000

theorem gridModel_difference (a : Origins) (ξ : M.CutoffVertical)
    (hJ : 0 < J) (hj : 0 < j) (A : M.BandList)
    (e : ↥W ≃ ↥X) (s : ↥V ≃ ↥Y)
    (hx : M.localRow X ∘ e = (M.physicalChart true (M.gridAnchor a t ξ)).integer ∘ M.localRow W)
    (hy : M.localRow Y ∘ s = (M.physicalChart false (M.gridAnchor a t ξ)).integer ∘ M.localRow V)
    (hc : M.gridCount J Y = M.gridCount J X) (hc' : M.gridCount j Y = M.gridCount j X)
    {U : M.IncidenceCoefficients q j →L[ℂ] M.IncidenceCoefficients Q J}
    {E : ℝ}
    (h : M.TensorStep B q Q j J (M.gridCount j X) (M.gridCount J X) (M.gridAnchor a t ξ)
      (M.gridCells B J hJ true a t ξ X ∘ e) (M.gridCells B J hJ false a t ξ Y ∘ s)
      (M.gridCells B j hj true a t ξ X ∘ e) (M.gridCells B j hj false a t ξ Y ∘ s) U E)
    (P : Matrix X Z ℂ) (S : Matrix Y Z ℂ) (T : Matrix Z Z ℂ) (ht : ‖T‖ ≤ 1) :
    ‖(Pᴴ * (M.gridModel r Q B J hJ A a t ξ X Y - M.gridModel r q B j hj A a t ξ X Y) *
      S * T).trace‖ ≤ E*((M.gridFrame Q B J hJ true a t ξ X).energy P (M.gridFactors r A true X) +
      (M.gridFrame Q B J hJ false a t ξ Y).energy S (M.gridFactors r A false Y)) := by
  rw [M.gridModel_columns Q hJ A a ξ hc,M.gridModel_columns q hj A a ξ hc',
    gridFrame,gridFrame,hc]
  refine column_difference _ _ _ _ _ _ _ _ _ _ U ?_ ?_ h.cancels h.bound _ _ _ ht
  · apply intertwine_relabel e
    rw [hx]
    exact h.left
  · apply intertwine_relabel s
    rw [hy]
    exact h.right

end NilpotentActions.GradedModel
end
