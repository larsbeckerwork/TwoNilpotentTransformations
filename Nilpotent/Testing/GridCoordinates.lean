module

public import Nilpotent.Incidence.BandEstimate
public import Nilpotent.Matrix.BandEstimates

/-!
# Grid coordinates
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped Classical NNReal ContDiff
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridAccuracyIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

structure GridAccuracy (B : ℕ) where
  b : ℕ
  p : ℕ
  C : ℕ
  δ : ℝ
  E : ℝ
  hb : 0 < b
  hbp : b ≤ p
  hc : 1 ≤ C
  hd : 0 < δ
  he : 0 ≤ E
  boundP : Fintype.card M.verticalIndices + 2 + 2 + b ≤ p
  boundC : max 1 (4*rowFrequencyConstant (Option M.verticalIndices)) ≤ (C:ℝ)
  accurate : ∀ {t j N : ℕ} {σ : M.Vertical (R := ℝ)} {W V : Finset M.IncidenceRow}
    {a : W → M.CellIndex ((2^j)^b)} {a' : V → M.CellIndex ((2^j)^b)},
    (∃ s : ℕ, t = 2^s) → 0 < j → ResolutionAllowed C p t j →
      M.TensorWindow B t N (M.incidenceCubeMass B) (rowFrequencyConstant (Option M.verticalIndices))
        σ a a' → M.TensorAccuracy B (2^j) t N σ a a' (E*resolutionDecay δ j)

variable {M} {B j t : ℕ}

theorem GridAccuracy.aligned (G : M.GridAccuracy B) (ht : ∃ s : ℕ, t = 2^s)
    (ha : ResolutionAllowed G.C G.p t j) : (2^j)^G.b ∣ t := by
  have hh : 1 ≤ (G.C:ℝ) := by exact_mod_cast G.hc
  have h : ((2:ℝ)^j)^G.b ≤ t :=
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) G.hbp).trans
      ((le_mul_of_one_le_left (by positivity) hh).trans ha)
  obtain ⟨s,rfl⟩ := ht
  have h' : ((2:ℕ)^j)^G.b ≤ 2^s := by exact_mod_cast h
  rw [← pow_mul] at h' ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h')

theorem GridAccuracy.gramScale (G : M.GridAccuracy B)
    (ha : ResolutionAllowed G.C G.p t j) :
    max 1 (4*rowFrequencyConstant (Option M.verticalIndices)) *
      (Fintype.card (M.IncidenceLabel (2^j)):ℝ)*((2:ℝ)^j)^2*((2:ℝ)^j)^G.b ≤ t := by
  let n := Fintype.card M.verticalIndices + 2
  have hq : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have h : (Fintype.card (M.IncidenceLabel (2^j)):ℝ) ≤ ((2:ℝ)^j)^n := by
    exact_mod_cast M.incidenceLabel_card (2^j)
  have hn : 0 ≤ max 1 (4*rowFrequencyConstant (Option M.verticalIndices)) :=
    le_max_of_le_left zero_le_one
  rw [mul_assoc,mul_assoc,← mul_assoc (Fintype.card (M.IncidenceLabel (2^j)):ℝ)]
  refine le_trans ?_ ha
  refine mul_le_mul G.boundC ?_ (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ hq G.boundP

variable (M) [M.BracketLaws]

set_option maxHeartbeats 1000000 in
theorem gridAccuracy (hB : M.IsIncidenceRadius B) : Nonempty (M.GridAccuracy B) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hd : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hp (x : ℝ) : 0 ≤ ψ x := ψ.nonneg
  have h1 (x : ℝ) (hx : |x| ≤ 1) : ψ x = 1 := by
    apply ψ.one_of_mem_closedBall
    rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  have hs (x : ℝ) (hx : 2 < |x|) : ψ x = 0 := by
    apply ψ.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hx.le
  obtain ⟨hρ,hc,hm,hpρ,_⟩ := M.walkDensity_properties
  obtain ⟨P,hP⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hρ (by simp)
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuous hρ.continuous
  let W := b.toNNReal
  have hW (x) : ‖M.walkDensity x‖ ≤ (W:ℝ) := (hb x).trans (Real.le_coe_toNNReal _)
  have hρ' : ContDiff ℝ 1 M.walkDensity := hρ.of_le (by simp)
  have hg : 0 ≤ rowFrequencyConstant (Option M.verticalIndices) :=
    le_max_of_le_left (Nat.cast_nonneg _)
  obtain ⟨b,p,δ,hδ,D,hD,E,hE,hb,_,h⟩ := M.tensor_error ψ hd hp h1
    (by norm_num : (1:ℝ) ≤ 2) hs M.walkDensity P W hρ' hP hpρ hW hm
    (by norm_num : (1:ℝ) ≤ 2) M.walkDensity_zero (M.incidenceCubeMass_pos hB.1).le hg hB
  let n := Fintype.card M.verticalIndices + 2 + 2 + b
  obtain ⟨C,hQ⟩ := exists_nat_gt (max D (max 1 (4*rowFrequencyConstant (Option M.verticalIndices))))
  have hC := (lt_of_le_of_lt (le_max_left _ _) hQ)
  have hc : 1 ≤ C := by exact_mod_cast hD.trans hC.le
  refine ⟨⟨b,max n p,C,δ,E,hb,le_max_of_le_left (by unfold n; omega),hc,hδ,hE,
    le_max_left _ _,(le_max_right _ _).trans hQ.le,?_⟩⟩
  intro t j N σ W V a a' ht hj ha hw
  have h₂ : 2 ≤ (2:ℕ)^j := Nat.le_self_pow (by omega) _
  have hq : D*(((2:ℕ)^j:ℕ) : ℝ)^p ≤ t := by
    push_cast
    exact (mul_le_mul hC.le (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (le_max_right n p))
      (by positivity) (Nat.cast_nonneg _)).trans ha
  simpa only [resolutionDecay,Nat.cast_pow,Nat.cast_ofNat] using
    h h₂ ⟨j,rfl⟩ ht hq rfl hw

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t r : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

local instance gridDesignFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

abbrev GridLabel (r Q : ℕ) := Fin r × M.IncidenceLabel Q

def gridFactor (r : ℕ) (A : M.BandList) (first : Bool) (i : Fin r) (x : M.IncidenceRow) :=
  if first then (NilpotentActions.bandPair A i).1 x else star ((NilpotentActions.bandPair A i).2 x)

omit [M.AxisLaws] in
theorem gridFactor_bound {A : M.BandList} (ha : bandListBound r A) (first : Bool)
    (i : Fin r) (x : M.IncidenceRow) : ‖M.gridFactor r A first i x‖ ≤ 1 := by
  cases first
  · simpa [gridFactor] using (bandPair_norm ha i).2 x
  · exact (bandPair_norm ha i).1 x

def gridColumns (r Q : ℕ) (A : M.BandList) (first : Bool) (X : Finset M.IncidenceRow) :=
  wholeColumns Q (fun i (x : X) => M.gridFactor r A first i x.val) (M.localRow X)

def gridWhole (r Q : ℕ) (A : M.BandList) (first : Bool) (X : Finset M.IncidenceRow) :
    Matrix X (M.GridLabel r Q) ℂ :=
  matrixRep (wholeDesign (M.gridColumns r Q A first X))

def gridEdge (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry) (e : M.Point ℤ) :=
  M.bandCutoff (fun x => (((x.1-a.1:ℤ):ℝ)/t,M.windowVertical true a t ξ x))
    (fun y => ((y.1-a.2.1:ℤ):ℝ)/t) e * M.chartTest R e

def gridMiddle (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry)
    (X Y : Finset M.IncidenceRow) : Matrix X Y ℂ :=
  Matrix.of fun x y =>
    let e := M.rowYX ((x.val.1,y.val.1),x.val.2)
    if (M.incidenceRowY e).2 = y.val.2 then M.gridEdge a t ξ R e / (t:ℂ) else 0

omit [M.AxisLaws] in
theorem gridMiddle_slot (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry)
    (X Y : Finset M.IncidenceRow) (x : X) (y : Y) (e : M.Point ℤ)
    (hx : M.incidenceRowX e = x.val) (hy : M.incidenceRowY e = y.val) :
    M.gridMiddle a t ξ R X Y x y = M.gridEdge a t ξ R e / (t:ℂ) := by
  have he : M.rowYX ((x.val.1,y.val.1),x.val.2) = e := by
    apply M.incidenceRowX_opp_injective
    · rw [M.lineRow_first,hx]
    · change (M.incidenceRowY (M.rowYX ((x.val.1,y.val.1),x.val.2))).1 = (M.incidenceRowY e).1
      rw [M.lineRow_second,hy]
  rw [gridMiddle,Matrix.of_apply]
  dsimp only
  rw [he,hy,ite_eq_left rfl]

omit [M.AxisLaws] in
theorem gridMiddle_zero (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry)
    (X Y : Finset M.IncidenceRow) (x : X) (y : Y)
    (h : ¬ ∃ e, M.incidenceRowX e = x.val ∧ M.incidenceRowY e = y.val) :
    M.gridMiddle a t ξ R X Y x y = 0 := by
  rw [gridMiddle,Matrix.of_apply]
  dsimp only
  rw [ite_eq_right]
  intro he
  apply h
  exact ⟨_,M.lineRow_first _ _ _,Prod.ext (by rw [M.lineRow_second]) he⟩

def gridPoint (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (x : M.IncidenceRow) : M.RealIncidenceRow :=
  (((x.1-windowStart first a : ℤ):ℝ) / t, M.windowVertical first a t ξ x)

def gridCell (B J : ℕ) (hJ : 0 < J) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) (x : M.IncidenceRow) : M.CellIndex J :=
  if h : ∃ i, M.gridPoint first a t ξ x ∈ M.incidenceCell B J i then h.choose
  else (⟨0,hJ⟩,fun _ => ⟨0,hJ⟩)

def gridAnchor (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) : M.Point ℤ :=
  (M.originCubeIndex (M.verticalRealCoordinates.symm
    (M.verticalDilation (t:ℝ) (M.verticalRealCoordinates ξ)))).val * M.testAnchor a

def gridCount (J : ℕ) (X : Finset M.IncidenceRow) := X.card / Fintype.card (M.CellIndex J)

def gridSynthesis (r Q B J : ℕ) (hJ : 0 < J) (A : M.BandList) (first : Bool)
    (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (X : Finset M.IncidenceRow) :=
  cellSynthesis (M.gridCount J X) (fun x : X => M.gridCell B J hJ first a t ξ x.val)
    (M.gridColumns r Q A first X)

def gridModel (r Q B J : ℕ) (hJ : 0 < J) (A : M.BandList)
    (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (X Y : Finset M.IncidenceRow) :=
  matrixRep (M.gridSynthesis r Q B J hJ A true a t ξ X ∘L
    jointMiddle (Fin r) (M.physicalModel (M.gridAnchor a t ξ) B Q J) ∘L
      (M.gridSynthesis r Q B J hJ A false a t ξ Y).adjoint)

structure GridSelection (L K r : ℕ) (γ : Origins) where
  good : Triple → M.CutoffVertical → Prop
  A : Triple → M.CutoffVertical → M.BandList
  bound : ∀ h ξ, bandListBound r (A h ξ)

namespace GridSelection
variable {M} {L K : ℕ} {γ : Origins} (G : M.GridSelection L K r γ)

def fit (B Q : ℕ) (R : ℕ → M.TestEntry) :
    M.FitFamily B L K γ (M.GridLabel r Q) (M.GridLabel r Q) :=
  fun h ξ => {
    good := G.good h ξ
    T := M.gridMiddle (grid γ (scale L K h.1) h) (scale L K h.1) ξ (R h.1) _ _
    L := M.gridWhole r Q (G.A h ξ) true _
    R := M.gridWhole r Q (G.A h ξ) false _ }

end GridSelection
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ι X : Type*} [Fintype ι] (w l : ι → ℕ)
  (o : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ)

def inTriangle (z : ι → ℤ) : Prop :=
  ∀ i, let a := o i (fun j _ => z j)
    a ≤ (z i:ℝ) ∧ (z i:ℝ) < a + l i

theorem triangle_card (S : Finset X) (p : X → ι → ℤ) (hp : Function.Injective p)
    (he : ∀ z, inTriangle w l o z ↔ ∃ x ∈ S, p x = z) :
    S.card = ∏ i, l i := by
  let f : S → triangularIntegerCell w l o :=
    fun x => ⟨p x.val,(he _).mpr ⟨_,x.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (hp (congrArg Subtype.val h)),?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,rfl⟩ := (he z).mp hz
    exact ⟨⟨x,hx⟩,rfl⟩
  let := triangularIntegerCellFintype w l o
  exact (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr (Equiv.ofBijective f hf)).trans (triangularIntegerCell_card w l o))

variable {h : ℕ} [NeZero h] (z : ι → ZMod h)

def residueInflate (k : ι → ℤ) (i : ι) : ℤ := (z i).val + (h:ℤ)*k i

def reducedOffset (i : ι) (x : ∀ j, w j < w i → ℤ) :=
  (o i (fun j hj => (z j).val+(h:ℤ)*x j hj) - (z i).val) / (h:ℝ)

omit [Fintype ι] [NeZero h] in
theorem residueInflate_injective (hh : 0 < h) : Function.Injective (residueInflate z) := by
  intro x y he
  funext i
  exact mul_left_cancel₀ (by positivity : (h:ℤ) ≠ 0)
    (add_left_cancel (congrFun he i))

omit [Fintype ι] in
theorem residueInflate_range (v : ι → ℤ) :
    (fun i => (v i : ZMod h)) = z ↔ ∃ k, residueInflate z k = v := by
  constructor
  · intro he
    have hd (i : ι) : (h:ℤ) ∣ v i - (z i).val :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero]
        exact congrFun he i)
    choose k hk using hd
    refine ⟨k,funext fun i => ?_⟩
    unfold residueInflate
    rw [← hk,add_sub_cancel]
  · rintro ⟨k,rfl⟩
    funext i
    simp [residueInflate]

omit [Fintype ι] [NeZero h] in
theorem inTriangle_reduced (hh : 0 < h) (k : ι → ℤ) :
    inTriangle w l o (residueInflate z k) ↔
      ∀ i, let a := reducedOffset w o z i (fun j _ => k j)
        a ≤ (k i:ℝ) ∧ (k i:ℝ) < a + (l i:ℝ)/h := by
  have hp : 0 < (h:ℤ) := by positivity
  refine forall_congr' fun i => ?_
  let a := o i (fun j _ => residueInflate z k j)
  have he := residueRepresentative_interval (a := a) (L := l i) (r := (z i).val)
    (k := k i) hp
  rw [Int.cast_natCast,Int.cast_natCast,
    show a + (l i:ℝ) - (z i).val = a - (z i).val + l i by ring,add_div] at he
  exact he

set_option maxHeartbeats 700000 in
theorem triangle_residue_bounds (S : Finset X) (p : X → ι → ℤ) (hp : Function.Injective p)
    (he : ∀ v, inTriangle w l o v ↔ ∃ x ∈ S, p x = v) (hh : 0 < h) :
    (∏ i, ⌊(l i:ℝ)/h⌋₊) ≤ (S.filter fun x => cellResidue p h x = z).card ∧
    (S.filter fun x => cellResidue p h x = z).card ≤ ∏ i, ⌈(l i:ℝ)/h⌉₊ := by
  let A := S.filter fun x => cellResidue p h x = z
  let low := fun i => ⌊(l i:ℝ)/h⌋₊
  let high := fun i => ⌈(l i:ℝ)/h⌉₊
  let c := reducedOffset w o z
  let := triangularIntegerCellFintype w low c
  let := triangularIntegerCellFintype w high c
  have h₁ (k : triangularIntegerCell w low c) : ∃ x : A, p x.val = residueInflate z k.val := by
    have h₀ : inTriangle w l o (residueInflate z k.val) := by
      apply (inTriangle_reduced w l o z hh k.val).mpr
      exact fun i => ⟨(k.property i).1,(k.property i).2.trans_le
        (add_le_add le_rfl (Nat.floor_le (by positivity)))⟩
    obtain ⟨x,hx,hp⟩ := (he _).mp h₀
    exact ⟨⟨x,mem_filter.mpr ⟨hx,(residueInflate_range z _).mpr ⟨_,hp.symm⟩⟩⟩,hp⟩
  have h₂ (x : A) : ∃ k : triangularIntegerCell w high c, residueInflate z k.val = p x.val := by
    obtain ⟨hx,hz⟩ := mem_filter.mp x.property
    obtain ⟨k,hk⟩ := (residueInflate_range z (p x.val)).mp hz
    have h₀ := (inTriangle_reduced w l o z hh k).mp ((he _).mpr ⟨_,hx,hk.symm⟩)
    exact ⟨⟨k,fun i => ⟨(h₀ i).1,(h₀ i).2.trans_le (add_le_add le_rfl (Nat.le_ceil _))⟩⟩,hk⟩
  choose f hf using h₁
  choose g hg using h₂
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply residueInflate_injective z hh
    rw [← hf,← hf,hxy]
  have hj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hp
    rw [← hg,← hg,hxy]
  have h₃ := Fintype.card_le_of_injective f hi
  have h₄ := Fintype.card_le_of_injective g hj
  rw [Fintype.card_coe,triangularIntegerCell_card] at h₃ h₄
  exact ⟨h₃,h₄⟩

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {ι X D : Type*} [Fintype ι] [Fintype X]

theorem triangle_frequencies (w l : ι → ℕ) (cell : X → D) (p : X → ι → ℤ)
    {J t N : ℕ} (ht : 0 < t) (hn : 0 < N) (hn' : N = ∏ i, l i) (hl : ∀ i, t ≤ l i * J)
    (hp : Function.Injective p)
    (he : ∀ d, ∃ o : (i : ι) → (∀ j, w j < w i → ℤ) → ℝ,
      ∀ v, inTriangle w l o v ↔ ∃ x ∈ synthesisFiber cell d, p x = v) :
    CellFrequencies cell p N J t (rowFrequencyConstant ι) := by
  intro h _ hh hj d z
  obtain ⟨o,ho⟩ := he d
  obtain ⟨hL,hU⟩ := triangle_residue_bounds w l o z (synthesisFiber cell d) p hp ho hh
  let ε := (h:ℝ)*J/t
  let n := Fintype.card ι
  let P := (N:ℝ)/(h:ℝ)^n
  let A := ((synthesisFiber cell d).filter fun x => cellResidue p h x = z).card
  have hP : 0 < P := by unfold P; positivity
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_one (by positivity : 0 < (t:ℝ))).mpr (by exact_mod_cast hj)
  have hi (i) : 1 ≤ (l i:ℝ)/h*ε := by
    unfold ε
    rw [show (l i:ℝ)/h*((h:ℝ)*J/t) = (l i:ℝ)*J/t by field_simp]
    exact (one_le_div (by positivity : 0 < (t:ℝ))).mpr (by exact_mod_cast hl i)
  have hp' (x : ℝ) : (∏ i, (l i:ℝ)/h*x) = P*x^n := by
    rw [prod_mul_distrib,prod_const,card_univ,Finset.prod_div_distrib,prod_const,card_univ]
    simp only [P,hn',n,Nat.cast_prod]
  have h₁ : P*(1-ε)^n ≤ A := by
    rw [← hp']
    refine le_trans ?_ (Nat.cast_le.mpr hL)
    rw [Nat.cast_prod]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr hε')) ?_
    intro i _
    linarith [hi i,Nat.lt_floor_add_one ((l i:ℝ)/h)]
  have h₂ : (A:ℝ) ≤ P*(1+ε)^n := by
    rw [← hp']
    refine le_trans (Nat.cast_le.mpr hU) ?_
    rw [Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
    intro i _
    linarith [hi i,Nat.ceil_lt_add_one (by positivity : 0 ≤ (l i:ℝ)/h)]
  refine ⟨(A:ℝ)/P-1,?_,?_⟩
  · change |(A:ℝ)/P-1| ≤ max (n:ℝ) ((2:ℝ)^n-1)*ε
    have h₃ := (le_div_iff₀ hP).mpr ((mul_comm _ _).trans_le h₁)
    have h₄ := (div_le_iff₀ hP).mpr (h₂.trans_eq (mul_comm _ _))
    have h₅ := mul_le_mul_of_nonneg_right (le_max_left (n:ℝ) ((2:ℝ)^n-1)) hε
    have h₆ := mul_le_mul_of_nonneg_right (le_max_right (n:ℝ) ((2:ℝ)^n-1)) hε
    rw [abs_le]
    constructor <;> linarith only [h₃,h₄,h₅,h₆,residue_product_lower hε hε' n,
      residue_product_upper hε hε' n]
  · change (A:ℝ)/N = ((h:ℝ)^n)⁻¹*(1+((A:ℝ)/P-1))
    rw [add_sub_cancel]
    unfold P
    field_simp

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B J t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridFiberIndex : Fintype M.Index := M.finiteIndex

def fiberWeight : Option M.verticalIndices → ℕ
  | none => 1
  | some i => M.weight i.val

def fiberWidth (B J t : ℕ) : Option M.verticalIndices → ℕ
  | none => t/J
  | some i => 2*B*(t^M.weight i.val/J)

def fiberOffset (B J t : ℕ) (ζ : M.CutoffVertical) (D : M.CellIndex J) :
    (i : Option M.verticalIndices) → (∀ j, M.fiberWeight j < M.fiberWeight i → ℤ) → ℝ
  | none, _ => (t:ℝ)*horizontalKnot J D.1
  | some i, v =>
    (t:ℝ)^M.weight i.val * (2*B*horizontalKnot J (D.2 i)-B) +
      M.quarticOffset 0 t ζ i (fun j hj => v (some j) hj)

def localGridPoint (t : ℕ) (ζ : M.CutoffVertical) (r : M.IncidenceRow) : M.RealIncidenceRow :=
  ((r.1:ℝ)/t,M.quarticWindowVertical t ζ r.2)

omit [M.ProductLaws] in
theorem fiberWidth_le (hB : 0 < B) (_ht : 0 < t) (hd : J ∣ t) (i : Option M.verticalIndices) :
    t ≤ M.fiberWidth B J t i * J := by
  cases i with
  | none => exact (Nat.div_mul_cancel hd).symm.le
  | some i =>
    have hi := (M.positive i.val).ne'
    rw [fiberWidth,mul_assoc,Nat.div_mul_cancel (hd.trans (dvd_pow_self _ hi))]
    exact (Nat.le_self_pow hi _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem fiberWidth_normal (hd : J ∣ t) (B : ℕ) (ζ : M.CutoffVertical) :
    (∏ i, M.fiberWidth B J t i) * Fintype.card (M.CellIndex J) =
      ((Ico (0:ℤ) t) ×ˢ M.translatedVerticalRows B t ζ).card := by
  let w := fun i : M.verticalIndices => M.weight i.val
  let offset := fun (_ : Fin (t/J)) => M.quarticOffset B t ζ
  have h := rowCell_card_scaled w (fun i => M.positive i.val) (b := B) hd offset
  rw [rowCell_card] at h
  rw [Fintype.prod_option,card_realCellIndex,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast,
    M.translatedVerticalRows_card,
    Subsingleton.elim (Fintype.ofFinite M.verticalIndices) (inferInstance : Fintype M.verticalIndices)]
  refine h.trans ?_
  unfold w
  have hv := M.sum_weight_verticalIndices
  rw [Subsingleton.elim (Fintype.ofFinite M.verticalIndices) (inferInstance : Fintype M.verticalIndices)] at hv
  rw [hv,pow_add,pow_one,verticalDimension]
  ac_rfl

theorem fiberOffset_vertical (ht : 0 < t) (hd : J ∣ t) (B : ℕ)
    (ζ : M.CutoffVertical) (D : M.CellIndex J) (z : M.SampleVertical) (i : M.verticalIndices) :
    M.quarticWindowVertical t ζ z i ∈ verticalCellInterval B J (D.2 i) ↔
      let a := M.fiberOffset B J t ζ D (some i) (fun j _ => M.latticeRowSplit.symm (0,z) j)
      a ≤ (z.val.coord i.val:ℝ) ∧
        (z.val.coord i.val:ℝ) < a + M.fiberWidth B J t (some i) := by
  have hj : 0 < J := Nat.pos_of_dvd_of_pos hd ht
  have hh : 0 < (t:ℝ)^M.weight i.val := by positivity
  have he : ((t^M.weight i.val/J:ℕ):ℝ) = (t:ℝ)^M.weight i.val*(J:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
    exact_mod_cast Nat.div_mul_cancel (hd.trans (dvd_pow_self _ (M.positive i.val).ne'))
  have hu := M.quarticWindowVertical_dilate ht ζ z i
  rw [M.quarticCorrection_eq] at hu
  have hc : (t:ℝ)^M.weight i.val * M.quarticWindowVertical t ζ z i =
      (z.val.coord i.val:ℝ) - M.quarticOffset 0 t ζ i (fun j _ => z.val.coord j.val) := by
    simpa only [quarticOffset,Nat.cast_zero,neg_zero,zero_mul,zero_sub,sub_neg_eq_add] using hu
  rw [verticalCellInterval,Set.mem_Ico,← mul_le_mul_iff_right₀ hh,← mul_lt_mul_iff_right₀ hh,hc]
  dsimp only [fiberOffset,fiberWidth]
  change _ ↔
    (t:ℝ)^M.weight i.val*(2*B*horizontalKnot J (D.2 i)-B)+
      M.quarticOffset 0 t ζ i (fun j _ => z.val.coord j.val) ≤ _ ∧
      _ < (t:ℝ)^M.weight i.val*(2*B*horizontalKnot J (D.2 i)-B)+
      M.quarticOffset 0 t ζ i (fun j _ => z.val.coord j.val) + _
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,he,
    show horizontalKnot J ((D.2 i).val+1) = (J:ℝ)⁻¹ + horizontalKnot J (D.2 i) from
      sub_eq_iff_eq_add.mp (signCell_length J _)]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem fiber_triangle (ht : 0 < t) (hd : J ∣ t) (B : ℕ) (ζ : M.CutoffVertical)
    (D : M.CellIndex J) (x : M.IncidenceRow) :
    M.localGridPoint t ζ x ∈ M.incidenceCell B J D ↔
      inTriangle M.fiberWeight (M.fiberWidth B J t) (M.fiberOffset B J t ζ D)
        (M.latticeRowSplit.symm x) := by
  have hj := Nat.pos_of_dvd_of_pos hd ht
  have he : ((t/J:ℕ):ℝ) = t*(J:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
    exact_mod_cast Nat.div_mul_cancel hd
  have hx : (x.1:ℝ)/t ∈ signCell J D.1 ↔
      (t:ℝ)*horizontalKnot J D.1 ≤ (x.1:ℝ) ∧
        (x.1:ℝ) < (t:ℝ)*horizontalKnot J D.1 + (↑(t/J:ℕ):ℝ) := by
    rw [signCell,Set.mem_Ico,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),he,
      show horizontalKnot J (D.1.val+1) = (J:ℝ)⁻¹ + horizontalKnot J D.1 from
        sub_eq_iff_eq_add.mp (signCell_length J _)]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  constructor
  · intro h i
    cases i with
    | none => exact hx.mp h.1
    | some i => exact (M.fiberOffset_vertical ht hd B ζ D x.2 i).mp (h.2 i (Set.mem_univ _))
  · intro h
    exact ⟨hx.mpr (h none),fun i _ => (M.fiberOffset_vertical ht hd B ζ D x.2 i).mpr (h (some i))⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B J t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridCountIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def localGridRows (B t : ℕ) (ζ : M.CutoffVertical) :=
  (Ico (0:ℤ) t) ×ˢ M.translatedVerticalRows B t ζ

def localGridAddress (B : ℕ) (hJ : 0 < J) (t : ℕ) (ζ : M.CutoffVertical)
    (x : M.localGridRows B t ζ) : M.CellIndex J :=
  if h : ∃ i, M.localGridPoint t ζ x.val ∈ M.incidenceCell B J i then h.choose
  else (⟨0,hJ⟩,fun _ => ⟨0,hJ⟩)

theorem localGridRows_mem (B : ℕ) (ht : 0 < t) (ζ : M.CutoffVertical) (x : M.IncidenceRow) :
    x ∈ M.localGridRows B t ζ ↔ M.localGridPoint t ζ x ∈ M.incidenceWindowSet B := by
  have ht' : 0 < (t:ℝ) := by positivity
  rw [localGridRows,mem_product,M.mem_translatedVerticalRows B ht]
  refine and_congr ?_ Iff.rfl
  change x.1 ∈ Ico (0:ℤ) t ↔ (x.1:ℝ)/t ∈ Set.Ico (0:ℝ) 1
  rw [mem_Ico,Set.mem_Ico,le_div_iff₀ ht',div_lt_iff₀ ht',zero_mul,one_mul]
  norm_cast

theorem localGridAddress_mem (hB : 0 < B) (hJ : 0 < J) (ht : 0 < t) (ζ : M.CutoffVertical)
    (x : M.localGridRows B t ζ) :
    M.localGridPoint t ζ x.val ∈ M.incidenceCell B J (M.localGridAddress B hJ t ζ x) := by
  have h := (M.incidenceCell_unique hB hJ ((M.localGridRows_mem B ht ζ _).mp x.property)).exists
  rw [localGridAddress,dite_eq_left h]
  exact h.choose_spec

theorem mem_grid_synthesis {X D : Type} [Fintype X] (a : X → D) (d : D) (x : X) :
    x ∈ synthesisFiber a d ↔ a x = d := by simp [synthesisFiber]

theorem localGrid_triangle (hB : 0 < B) (hJ : 0 < J) (ht : 0 < t) (hd : J ∣ t)
    (ζ : M.CutoffVertical) (D : M.CellIndex J) (z : M.LatticeRow) :
    inTriangle M.fiberWeight (M.fiberWidth B J t) (M.fiberOffset B J t ζ D) z ↔
      ∃ x ∈ synthesisFiber (M.localGridAddress B hJ t ζ) D, M.localRow _ x = z := by
  constructor
  · intro hz
    have h : M.localGridPoint t ζ (M.latticeRowSplit z) ∈ M.incidenceCell B J D := by
      rw [M.fiber_triangle ht hd B ζ D,Equiv.symm_apply_apply]
      exact hz
    have hx := M.incidenceCell_subset hB D h
    let x : M.localGridRows B t ζ := ⟨M.latticeRowSplit z,(M.localGridRows_mem B ht ζ _).mpr hx⟩
    refine ⟨x,(mem_grid_synthesis _ _ _).mpr ?_,M.latticeRowSplit.symm_apply_apply _⟩
    exact (M.incidenceCell_unique hB hJ hx).unique (M.localGridAddress_mem hB hJ ht ζ x) h
  · rintro ⟨x,hx,rfl⟩
    rw [← (mem_grid_synthesis _ _ _).mp hx]
    exact (M.fiber_triangle ht hd B ζ _ _).mp (M.localGridAddress_mem hB hJ ht ζ x)

theorem gridCount_local (hJ : 0 < J) (hd : J ∣ t) (B : ℕ) (ζ : M.CutoffVertical) :
    M.gridCount J (M.localGridRows B t ζ) = ∏ i, M.fiberWidth B J t i := by
  have hj : 0 < Fintype.card (M.CellIndex J) := by rw [card_realCellIndex]; positivity
  rw [gridCount,localGridRows,← M.fiberWidth_normal hd,Nat.mul_div_cancel _ hj]

theorem localGridCounts (hB : 0 < B) (hJ : 0 < J) (ht : 0 < t) (hd : J ∣ t)
    (ζ : M.CutoffVertical) :
    let X := M.localGridRows B t ζ
    let a := M.localGridAddress B hJ t ζ
    let N := M.gridCount J X
    0 < N ∧ (∀ D, (synthesisFiber a D).card = N) ∧
      CellFrequencies a (M.localRow X) N J t (rowFrequencyConstant (Option M.verticalIndices)) := by
  intro X a N
  have hi : Function.Injective (M.localRow X) :=
    fun _ _ he => Subtype.ext (M.latticeRowSplit.symm.injective he)
  have hs : N = ∏ i, M.fiberWidth B J t i := M.gridCount_local hJ hd B ζ
  have hn : 0 < N := by
    rw [hs]
    refine prod_pos fun i _ => Nat.pos_of_ne_zero fun hz => ?_
    have h := M.fiberWidth_le hB ht hd i
    rw [hz,zero_mul] at h
    omega
  refine ⟨hn,fun D => ?_,triangle_frequencies M.fiberWeight _ a _ ht hn hs
    (M.fiberWidth_le hB ht hd) hi (fun D => ⟨_,M.localGrid_triangle hB hJ ht hd ζ D⟩)⟩
  rw [hs]
  exact triangle_card _ _ _ _ _ hi (M.localGrid_triangle hB hJ ht hd ζ D)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B J t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridLocalIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def localGridOrigin (t : ℕ) (ρ : M.Vertical (R := ℝ)) :=
  M.verticalRealCoordinates.symm (M.verticalDilation (t:ℝ)⁻¹ ρ)

theorem localGridEdge (t : ℕ) (ρ : M.Vertical (R := ℝ)) (r : M.IncidenceRow) (y : ℤ) :
    let p := M.edgePoint t (M.normalizedRightShift t ρ) (M.packEdge r y)
    let ζ := M.localGridOrigin t ρ
    p.1 = ((y:ℝ)/t,(r.1:ℝ)/t) ∧ p.2 = M.quarticWindowVertical t ζ r.2 := by
  intro p ζ
  obtain ⟨h₁,h₂⟩ := M.shiftedEdge_lattice t ρ (M.packEdge r y) r.2 (fun _ => rfl)
  refine ⟨h₁,M.verticalRealCoordinates.injective (Subtype.ext ?_)⟩
  rw [quarticWindowVertical,originTranslate,Equiv.apply_symm_apply]
  change (M.verticalRealCoordinates p.2).val = M.dilate (t:ℝ)⁻¹ (M.latticeReal r.2.val) *
    (M.verticalRealCoordinates (M.localGridOrigin t ρ)).val⁻¹
  rw [localGridOrigin,Equiv.apply_symm_apply]
  have hd : M.dilate (t:ℝ)⁻¹ ρ.val⁻¹ = (M.dilate (t:ℝ)⁻¹ ρ.val)⁻¹ :=
    (M.dilationHom (t:ℝ)⁻¹).map_inv ρ.val
  rw [M.dilate_mul_point,hd] at h₂
  exact h₂

theorem localGridPoint_sample (t : ℕ) (ρ : M.Vertical (R := ℝ)) (r : M.IncidenceRow) :
    M.sampleRow t (M.normalizedRightShift t ρ) r =
      M.localGridPoint t (M.localGridOrigin t ρ) r :=
  Prod.ext (congrArg Prod.snd (M.localGridEdge t ρ r 0).1) (M.localGridEdge t ρ r 0).2

theorem quarticWindowVertical_switch (t : ℕ) (ζ : M.CutoffVertical) (x y : ℤ)
    (u : M.SampleVertical) :
    M.quarticWindowVertical t ζ (M.verticalShift (x,y) u) =
      M.cutoffV (M.cutoffYX ((x:ℝ)/t) ((y:ℝ)/t) (M.quarticWindowVertical t ζ u)) := by
  apply M.verticalRealCoordinates.injective
  rw [M.cutoffV_switch]
  unfold quarticWindowVertical originTranslate
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,M.verticalShift_latticeReal,← mul_assoc]
  apply congrArg (· * (M.verticalRealCoordinates ζ)⁻¹)
  apply Subtype.ext
  let z := M.verticalCoefficientHom (Int.castRingHom ℝ) u
  change M.dilate (t:ℝ)⁻¹ ((M.rowSwitchFactor ((x:ℝ),(y:ℝ))).val * z.val) =
    (M.rowSwitchFactor ((x:ℝ)/t,(y:ℝ)/t)).val * M.dilate (t:ℝ)⁻¹ z.val
  rw [M.dilate_mul_point,M.rowSwitchFactor_scaled]
  simp only [div_eq_inv_mul]

theorem localGrid_covers (hB : M.IsIncidenceRadius B) (hJ : 0 < J) (ht : 0 < t)
    (ρ : M.Vertical (R := ℝ)) :
    let ζ := M.localGridOrigin t ρ
    let a := M.localGridAddress B hJ t ζ
    M.CoversEdges B t (M.normalizedRightShift t ρ) a a := by
  intro ζ a z hz
  let p := M.edgePoint t (M.normalizedRightShift t ρ) z
  have h₀ := M.localGridEdge t ρ (M.leftEndpoint z) (M.rightEndpoint z).1
  rw [M.packEdge_endpoints] at h₀
  have hl : M.incidenceLeft p = M.localGridPoint t ζ (M.leftEndpoint z) :=
    Prod.ext (congrArg Prod.snd h₀.1) h₀.2
  have hr : M.incidenceRight p = M.localGridPoint t ζ (M.rightEndpoint z) := by
    have hy := congrArg Prod.fst h₀.1
    refine Prod.ext hy ?_
    change M.cutoffV (M.cutoffYX p.1.2 p.1.1 p.2) =
      M.quarticWindowVertical t ζ (M.rightEndpoint z).2
    rw [← M.endpoints_incident z,M.quarticWindowVertical_switch]
    exact congrArg M.cutoffV (by rw [show p.1 = _ from h₀.1,show p.2 = _ from h₀.2])
  have h₁ : M.incidenceLeft p ∈ M.incidenceWindowSet B ∧
      M.incidenceRight p ∈ M.incidenceWindowSet B := hB.2 _ _ _ hz
  rw [hl,hr] at h₁
  let x : M.localGridRows B t ζ := ⟨_,(M.localGridRows_mem B ht ζ _).mpr h₁.1⟩
  let y' : M.localGridRows B t ζ := ⟨_,(M.localGridRows_mem B ht ζ _).mpr h₁.2⟩
  exact ⟨⟨x,rfl,hl.symm ▸ M.localGridAddress_mem hB.1 hJ ht ζ x⟩,
    ⟨y',rfl,hr.symm ▸ M.localGridAddress_mem hB.1 hJ ht ζ y'⟩⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B J t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridTensorIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem localGridTensor (hB : M.IsIncidenceRadius B) (hJ : 0 < J) (ht : 0 < t) (hd : J ∣ t)
    (ρ : M.Vertical (R := ℝ)) (hρ : ∀ i, ρ.val.coord i ∈ Set.Ico (0:ℝ) 1) :
    let ζ := M.localGridOrigin t ρ
    let X := M.localGridRows B t ζ
    let a := M.localGridAddress B hJ t ζ
    M.TensorWindow B t (M.gridCount J X) (M.incidenceCubeMass B)
      (rowFrequencyConstant (Option M.verticalIndices)) ρ a a := by
  intro ζ X a
  obtain ⟨hn,hc,hf⟩ := M.localGridCounts hB.1 hJ ht hd ζ
  have hw : InWindow t X := fun _ hp => (mem_product.mp hp).1
  have hv : (X.card:ℝ) = M.incidenceCubeMass B * (t:ℝ)^M.rowDimension := by
    rw [← M.translatedRows_card B true (0,0,0) t ζ,translatedRows,card_map]
    rfl
  have hx (x : X) : M.sampleRow t (M.normalizedRightShift t ρ) x.val ∈
      M.incidenceCell B J (a x) := by
    rw [M.localGridPoint_sample]
    exact M.localGridAddress_mem hB.1 hJ ht ζ x
  refine ⟨hn,M.normalizedRightShift_le ht ρ hρ,hw,hw,hv.le,hv.le,hx,hx,
    M.localGrid_covers hB hJ ht ρ,?_,hc,hc,hf,hf⟩
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  have hu : (M.gridCount J X:ℝ) * Fintype.card (M.CellIndex J) = (X.card:ℝ) := by
    rw [← Nat.cast_mul]
    exact congrArg Nat.cast ((congrArg (· * Fintype.card (M.CellIndex J))
      (M.gridCount_local hJ hd B ζ)).trans (M.fiberWidth_normal hd B ζ))
  rw [mul_assoc,hu,hv,mul_left_comm,← pow_succ',
    show M.rowDimension+1 = M.homogeneousDimension from Nat.sub_add_cancel hq]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
namespace NilpotentActions.GradedModel
variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def gridInteger (t : ℕ) (ξ : M.CutoffVertical) :=
  M.originCubeIndex (M.verticalRealCoordinates.symm
    (M.verticalDilation (t:ℝ) (M.verticalRealCoordinates ξ)))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B J t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridCoordIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def gridRecenter (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) :=
  if first then M.recenterRowsX (M.gridAnchor a t ξ) else M.recenterRowsY (M.gridAnchor a t ξ)

theorem gridInteger_exists (t : ℕ) (ξ : M.CutoffVertical) :
    ∃ ρ : M.Vertical (R := ℝ), (∀ i, ρ.val.coord i ∈ Set.Ico (0:ℝ) 1) ∧
      ρ.val * M.latticeReal (M.gridInteger t ξ).val =
        M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val := by
  let x := M.verticalRealCoordinates.symm (M.verticalDilation (t:ℝ) (M.verticalRealCoordinates ξ))
  obtain ⟨ρ,hρ,he⟩ := (M.mem_verticalOriginCube x (M.gridInteger t ξ)).mp
    (M.verticalOriginCube_partition x).choose_spec.1
  unfold x at he
  rw [Equiv.apply_symm_apply] at he
  exact ⟨ρ,hρ,he⟩

theorem gridAnchor_horizontal (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) :
    (M.horizontalHom (M.gridAnchor a t ξ)).toAdd = (a.1,a.2.1) := by
  change (M.horizontalHom ((M.gridInteger t ξ).val*M.testAnchor a)).toAdd = _
  rw [map_mul,show M.horizontalHom (M.gridInteger t ξ).val = 1 from
    (M.gridInteger t ξ).property,one_mul,M.testAnchor_horizontal]

variable [M.AxisLaws]

theorem gridRecenter_apply (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (x : M.IncidenceRow) :
    M.gridRecenter first a t ξ x =
      (x.1-windowStart first a,M.localRowVertical first a x*(M.gridInteger t ξ)⁻¹) := by
  obtain ⟨x,u⟩ := x
  cases first
  · apply Prod.ext
    · exact congrArg (x-·) (congrArg Prod.snd (M.gridAnchor_horizontal a t ξ))
    · apply Subtype.ext
      change (M.recenterRowsY (M.gridAnchor a t ξ) (x,u)).2.val =
        (M.recenterRowsY (M.testAnchor a) (x,u)).2.val * (M.gridInteger t ξ).val⁻¹
      rw [M.recenterRowsY_apply,M.recenterRowsY_apply,M.gridAnchor_horizontal,M.testAnchor_horizontal,
        gridAnchor,mul_inv_rev,← mul_assoc]
      rfl
  · apply Prod.ext
    · exact congrArg (x-·) (congrArg Prod.fst (M.gridAnchor_horizontal a t ξ))
    · apply Subtype.ext
      change (M.recenterRowsX (M.gridAnchor a t ξ) (x,u)).2.val =
        (M.recenterRowsX (M.testAnchor a) (x,u)).2.val * (M.gridInteger t ξ).val⁻¹
      rw [M.recenterRowsX_apply,M.recenterRowsX_apply,M.gridAnchor_horizontal,M.testAnchor_horizontal,
        gridAnchor,mul_inv_rev,← mul_assoc]
      rfl

variable {M} {ξ : M.CutoffVertical} {ρ : M.Vertical (R := ℝ)}
  (he : ρ.val*M.latticeReal (M.gridInteger t ξ).val =
    M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val)

include he in
theorem gridPoint_recenter (ht : 0 < t) (first : Bool) (a : Origins) (x : M.IncidenceRow) :
    M.localGridPoint t (M.localGridOrigin t ρ) (M.gridRecenter first a t ξ x) =
      M.gridPoint first a t ξ x := by
  rw [M.gridRecenter_apply]
  refine Prod.ext rfl ?_
  apply M.verticalRealCoordinates.injective
  apply Subtype.ext
  simp only [localGridPoint,gridPoint,quarticWindowVertical,windowVertical,scaledRowVertical,
    localGridOrigin,originTranslate,Equiv.apply_symm_apply]
  have he' := congrArg (M.dilate (t:ℝ)⁻¹) he
  rw [M.dilate_mul_point,M.dilate_comp,inv_mul_cancel₀ (by positivity),M.dilate_one] at he'
  have hi (u : M.Point ℤ) : M.latticeReal u⁻¹ = (M.latticeReal u)⁻¹ :=
    (M.coefficientHom (Int.castRingHom ℝ)).map_inv u
  have hd (u : M.Point ℝ) : M.dilate (t:ℝ)⁻¹ u⁻¹ = (M.dilate (t:ℝ)⁻¹ u)⁻¹ :=
    (M.dilationHom (t:ℝ)⁻¹).map_inv u
  let u := M.localRowVertical first a x
  change M.dilate (t:ℝ)⁻¹ (M.latticeReal (u.val*(M.gridInteger t ξ).val⁻¹)) *
    (M.dilate (t:ℝ)⁻¹ ρ.val)⁻¹ =
    M.dilate (t:ℝ)⁻¹ (M.latticeReal u.val) * (M.verticalRealCoordinates ξ).val⁻¹
  rw [M.latticeReal_mul,hi,M.dilate_mul_point,hd,← he',mul_inv_rev,mul_assoc]

include he in
theorem mem_gridRecenter (B : ℕ) (ht : 0 < t) (first : Bool) (a : Origins) (x : M.IncidenceRow) :
    M.gridRecenter first a t ξ x ∈ M.localGridRows B t (M.localGridOrigin t ρ) ↔
      x ∈ M.translatedRows B first a t ξ := by
  rw [M.localGridRows_mem B ht,gridPoint_recenter he ht,M.mem_translatedRows B first a ht]
  refine and_congr ?_ Iff.rfl
  have ht' : 0 < (t:ℝ) := by positivity
  change (((x.1-windowStart first a:ℤ):ℝ)/t) ∈ Set.Ico (0:ℝ) 1 ↔
    x.1-windowStart first a ∈ Ico (0:ℤ) t
  rw [mem_Ico,Set.mem_Ico,le_div_iff₀ ht',div_lt_iff₀ ht',zero_mul,one_mul]
  norm_cast

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {W X K : Type} [DecidableEq X]

def relabelRows (e : W ≃ X) : Matrix X W ℂ :=
  Matrix.of fun x w => if e w = x then 1 else 0

theorem relabelRows_apply (e : W ≃ X) (x : X) (w : W) :
    relabelRows e x w = if e w = x then 1 else 0 := rfl

theorem relabelRows_mul [Fintype W] (e : W ≃ X) (P : Matrix W K ℂ) (x : X) (k : K) :
    (relabelRows e * P) x k = P (e.symm x) k := by
  simp only [Matrix.mul_apply,relabelRows_apply,← Equiv.eq_symm_apply,
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem relabelRows_adjoint_mul [Fintype X] (e : W ≃ X) (P : Matrix X K ℂ) (w : W) (k : K) :
    ((relabelRows e)ᴴ * P) w k = P (e w) k := by
  simp only [Matrix.mul_apply,conjTranspose_apply,relabelRows_apply,apply_ite star,star_one,
    star_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem relabelRows_mul_adjoint [Fintype W] (e : W ≃ X) :
    relabelRows e * (relabelRows e)ᴴ = 1 := by
  ext x y
  simp only [relabelRows_mul,conjTranspose_apply,relabelRows_apply,Equiv.apply_symm_apply,
    apply_ite star,star_one,star_zero,Matrix.one_apply]

theorem relabelRows_adjoint_self [Fintype X] [DecidableEq W] (e : W ≃ X) :
    (relabelRows e)ᴴ * relabelRows e = 1 := by
  ext x y
  simp only [relabelRows_adjoint_mul,relabelRows_apply,Equiv.apply_eq_iff_eq,Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right (Ne.symm h),ite_eq_right h]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B J t : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {ξ : M.CutoffVertical} {ρ : M.Vertical (R := ℝ)}
local instance gridIdentityIndex (M : GradedModel.{0} d) : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def gridPermutation (he : ρ.val*M.latticeReal (M.gridInteger t ξ).val =
    M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val)
    (B : ℕ) (ht : 0 < t) (first : Bool) (a : Origins) :
    ↥(M.localGridRows B t (M.localGridOrigin t ρ)) ≃ ↥(M.translatedRows B first a t ξ) :=
  ((M.gridRecenter first a t ξ).subtypeEquiv
    (fun x => (mem_gridRecenter he B ht first a x).symm)).symm

variable (he : ρ.val*M.latticeReal (M.gridInteger t ξ).val =
    M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val) (ht : 0 < t)
    (first : Bool) (a : Origins)

theorem gridPermutation_coord (x : M.localGridRows B t (M.localGridOrigin t ρ)) :
    M.localRow (M.translatedRows B first a t ξ) (gridPermutation he B ht first a x) =
      (M.physicalChart first (M.gridAnchor a t ξ)).integer (M.localRow _ x) := by
  change _ = M.latticeRowSplit.symm ((M.gridRecenter first a t ξ).symm
    (M.latticeRowSplit (M.latticeRowSplit.symm x.val)))
  rw [Equiv.apply_symm_apply]
  rfl

theorem gridPermutation_point (x : M.localGridRows B t (M.localGridOrigin t ρ)) :
    M.gridPoint first a t ξ (gridPermutation he B ht first a x).val =
      M.localGridPoint t (M.localGridOrigin t ρ) x.val := by
  rw [← gridPoint_recenter he ht]
  change M.localGridPoint t _ (M.gridRecenter first a t ξ ((M.gridRecenter first a t ξ).symm x.val)) = _
  rw [Equiv.apply_symm_apply]

theorem gridPermutation_cell (hJ : 0 < J)
    (x : M.localGridRows B t (M.localGridOrigin t ρ)) :
    M.gridCell B J hJ first a t ξ (gridPermutation he B ht first a x).val =
      M.localGridAddress B hJ t (M.localGridOrigin t ρ) x := by
  unfold gridCell localGridAddress
  simp only [gridPermutation_point he ht]

include he ht in
theorem gridPermutation_count (B J : ℕ) :
    M.gridCount J (M.translatedRows B first a t ξ) =
      M.gridCount J (M.localGridRows B t (M.localGridOrigin t ρ)) := by
  have hc := Fintype.card_congr (gridPermutation he B ht first a)
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  rw [gridCount,gridCount,hc]

include he ht in
theorem gridPermutation_fiber (hB : 0 < B) (hJ : 0 < J) (hd : J ∣ t) (D : M.CellIndex J) :
    let X := M.translatedRows B first a t ξ
    (synthesisFiber (fun x : X => M.gridCell B J hJ first a t ξ x.val) D).card = M.gridCount J X := by
  intro X
  let ζ := M.localGridOrigin t ρ
  let W := M.localGridRows B t ζ
  let f := gridPermutation he B ht first a
  let p (x : X) := M.gridCell B J hJ first a t ξ x.val
  let q := M.localGridAddress B hJ t ζ
  have h (x : W) : x ∈ synthesisFiber q D ↔ f x ∈ synthesisFiber p D := by
    rw [mem_grid_synthesis,mem_grid_synthesis]
    exact (congrArg (· = D) (gridPermutation_cell he ht first a hJ x)).symm.to_iff
  let e : ↥(synthesisFiber q D) ≃ ↥(synthesisFiber p D) := f.subtypeEquiv h
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.symm.trans (((M.localGridCounts hB hJ ht hd ζ).2.1 D).trans
    (gridPermutation_count he ht first a B J).symm)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

theorem grid_matrix_entry {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X) (x : X) (i : I) :
    matrixRep A x i = A (EuclideanSpace.single i 1) x := by
  conv_rhs => rw [← matrixRep_eq A]
  change _ = ((matrixRep A).toEuclideanLin (EuclideanSpace.single i 1)) x
  simp [Matrix.toLpLin_apply,PiLp.ofLp_single,Matrix.mulVec_single]

theorem grid_whole_equal {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
    {r Q : ℕ} (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (p : X → ι → ℤ) (q : Y → ι → ℤ) (x : X) (y : Y)
    (h : ∀ i, f i x = g i y) (he : p x = q y) (i : Fin r × RetainedLabel ι Q) :
    wholeColumns Q f p i x = wholeColumns Q g q i y := by
  rw [wholeColumns,wholeColumns,h,retainedCharacter,retainedCharacter]
  have ha : cellResidue p (i.2.1.val+1) x = cellResidue q (i.2.1.val+1) y := by
    unfold cellResidue
    rw [he]
  rw [ha]

namespace GradedModel

variable {d B J t : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {ξ : M.CutoffVertical} {ρ : M.Vertical (R := ℝ)}
local instance gridReindexFinite (M : GradedModel.{0} d) : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

variable (he : ρ.val*M.latticeReal (M.gridInteger t ξ).val =
    M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val) (ht : 0 < t) (a : Origins)

def localGridFactor (B r : ℕ) (A : M.BandList) (first : Bool)
    (i : Fin r) (x : M.localGridRows B t (M.localGridOrigin t ρ)) :=
  M.gridFactor r A first i (gridPermutation he B ht first a x).val

set_option maxHeartbeats 1300000 in
theorem gridSynthesis_reindex (B r Q : ℕ) (hJ : 0 < J) (A : M.BandList) (first : Bool) :
    let ζ := M.localGridOrigin t ρ
    let X := M.translatedRows B first a t ξ
    let W := M.localGridRows B t ζ
    let f := localGridFactor he ht a B r A first
    let d := M.localGridAddress B hJ t ζ
    matrixRep (M.gridSynthesis r Q B J hJ A first a t ξ X) =
      relabelRows (gridPermutation he B ht first a) *
        matrixRep (M.bandDesign first (M.gridAnchor a t ξ) Q (M.gridCount J W) d f) := by
  intro ζ X W f d
  let e := gridPermutation he B ht first a
  ext x i
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [relabelRows_mul,show (gridPermutation he B ht first a).symm (e w) = w from e.symm_apply_apply _,
    grid_matrix_entry,grid_matrix_entry]
  have hchar (j : M.GridLabel r Q) :
      M.gridColumns r Q A first X j (e w) =
        wholeColumns Q f ((M.physicalChart first (M.gridAnchor a t ξ)).integer ∘ M.localRow W) j w := by
    have hx : M.localRow X (e w) = (M.physicalChart first (M.gridAnchor a t ξ)).integer
        (M.localRow W w) := gridPermutation_coord he ht first a w
    unfold gridColumns
    exact grid_whole_equal _ _ _ _ (e w) w (fun _ => rfl) hx j
  rw [gridSynthesis,bandDesign,jointDesign,cellSynthesis_apply,cellSynthesis_apply]
  simp only [hchar]
  rw [show M.gridCount J X = M.gridCount J W from gridPermutation_count he ht first a B J,
    show M.gridCell B J hJ first a t ξ (e w).val = d w from gridPermutation_cell he ht first a hJ w]

set_option maxHeartbeats 1400000 in
theorem gridModel_reindex (B r Q : ℕ) (hJ : 0 < J) {A : M.BandList}
    (hA : bandListBound r A)
    (h : let ζ := M.localGridOrigin t ρ
         let d := M.localGridAddress B hJ t ζ
         M.TensorWindow B t (M.gridCount J (M.localGridRows B t ζ)) (M.incidenceCubeMass B)
           (rowFrequencyConstant (Option M.verticalIndices)) ρ d d) :
    let ζ := M.localGridOrigin t ρ
    let X := M.translatedRows B true a t ξ
    let Y := M.translatedRows B false a t ξ
    let W := M.localGridRows B t ζ
    let f := localGridFactor he ht a B r A true
    let g := localGridFactor he ht a B r A false
    let d := M.localGridAddress B hJ t ζ
    M.gridModel r Q B J hJ A a t ξ X Y =
      relabelRows (gridPermutation he B ht true a) *
        matrixRep (M.modelBand f g B Q (M.gridCount J W) d d) *
        (relabelRows (gridPermutation he B ht false a))ᴴ := by
  intro ζ X Y W f g d
  have hb := (M.joint_band (M.gridAnchor a t ξ) h Q f g
    (fun i x => M.gridFactor_bound hA true i _) (fun i x => M.gridFactor_bound hA false i _)).1
  rw [hb,gridModel,matrixRep_comp,matrixRep_comp,matrixRep_adjoint,
    gridSynthesis_reindex he ht a,gridSynthesis_reindex he ht a,conjTranspose_mul,
    matrixRep_comp,matrixRep_comp,matrixRep_adjoint]
  simp only [Matrix.mul_assoc]
  rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def gridAgrees (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (A : M.BandList) (X Y : Finset M.IncidenceRow) : Prop :=
  ∀ x : X, ∀ y : Y,
    M.verticalShift (x.val.1,y.val.1) x.val.2 = y.val.2 →
    M.incidenceCutoff (M.gridPoint true a t ξ x.val).1 (M.gridPoint false a t ξ y.val).1
      (M.gridPoint true a t ξ x.val).2 ≠ 0 →
    M.chartTest R (M.rowYX ((x.val.1,y.val.1),x.val.2)) =
      (A.map fun p => p.1 x.val * p.2 y.val).sum

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

theorem matrix_mul_relabelRows_adjoint {X W K : Type} [DecidableEq X] [Fintype W]
    (P : Matrix K W ℂ) (e : W ≃ X) (k : K) (x : X) :
    (P * (relabelRows e)ᴴ) k x = P k (e.symm x) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,relabelRows_apply,← Equiv.eq_symm_apply,
    apply_ite star,star_one,star_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

namespace GradedModel
variable {d B t r : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridSlotsFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

omit [M.AxisLaws] in
theorem grid_incident (x y : M.IncidenceRow) :
    M.verticalShift (x.1,y.1) x.2 = y.2 ↔
      M.rowYX ((x.1,y.1),x.2) = M.rowXY ((x.1,y.1),y.2) := by
  rw [← M.edge_switch_integer,Equiv.apply_eq_iff_eq,Prod.mk.injEq,eq_self,true_and]

theorem grid_incident_recenter (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (x y : M.IncidenceRow) :
    let r := M.gridRecenter true a t ξ x
    let s := M.gridRecenter false a t ξ y
    M.verticalShift (x.1,y.1) x.2 = y.2 ↔ M.verticalShift (r.1,s.1) r.2 = s.2 := by
  intro r s
  rw [M.grid_incident,M.grid_incident]
  let g := M.gridAnchor a t ξ
  change _ ↔ M.rowYX ((x.1-(M.horizontalHom g).toAdd.1,y.1-(M.horizontalHom g).toAdd.2),
      (M.recenterRowsX g (x.1,x.2)).2) =
    M.rowXY ((x.1-(M.horizontalHom g).toAdd.1,y.1-(M.horizontalHom g).toAdd.2),
      (M.recenterRowsY g (y.1,y.2)).2)
  rw [M.rowYX_recenter,M.rowXY_recenter,mul_left_inj]

omit [M.AxisLaws] in
theorem sampledBand_slot (W : Finset M.IncidenceRow) (f g : Fin r → W → ℂ) (t : ℕ)
    (w : M.CutoffVertical) (x y : W) :
    matrixRep (M.sampledBand f g t w) x y =
      if M.verticalShift (x.val.1,y.val.1) x.val.2 = y.val.2 then
        (t:ℂ)⁻¹ * (M.sampleWeight t w (M.packEdge x.val y.val.1):ℂ) *
          ∑ i, f i x * star (g i y) else 0 := by
  have he : matrixRep (M.weightedWindow t w W W) = Matrix.of fun r s =>
      if M.verticalShift (r.val.1,s.val.1) r.val.2 = s.val.2 then
        (t:ℂ)⁻¹ * (M.sampleWeight t w (M.packEdge r.val s.val.1):ℂ) else 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [matrixRep,LinearEquiv.apply_symm_apply]
    rfl
  rw [sampledBand,bandAction_vertices,he,Matrix.sum_apply]
  simp only [vertexWeighted,Matrix.of_apply,Pi.star_apply]
  split
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp

omit [M.AxisLaws] in
theorem gridMiddle_formula (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry)
    {A : M.BandList} {X Y : Finset M.IncidenceRow} (h : bandListBound r A)
    (ha : M.gridAgrees a t ξ R A X Y) (x : X) (y : Y) :
    M.gridMiddle a t ξ R X Y x y =
      if M.verticalShift (x.val.1,y.val.1) x.val.2 = y.val.2 then (t:ℂ)⁻¹ *
        (M.incidenceCutoff (M.gridPoint true a t ξ x.val).1 (M.gridPoint false a t ξ y.val).1
          (M.gridPoint true a t ξ x.val).2:ℂ) *
          ∑ i : Fin r, M.gridFactor r A true i x.val * star (M.gridFactor r A false i y.val)
      else 0 := by
  rw [gridMiddle,Matrix.of_apply]
  dsimp only
  rw [M.lineRow_second]
  split
  · rename_i he
    let c := M.incidenceCutoff (M.gridPoint true a t ξ x.val).1 (M.gridPoint false a t ξ y.val).1
      (M.gridPoint true a t ξ x.val).2
    rw [gridEdge,bandCutoff,M.lineRow_first,M.lineRow_second]
    change (c:ℂ)*M.chartTest R _ / (t:ℂ) = (t:ℂ)⁻¹*(c:ℂ)*_
    by_cases hc : c = 0
    · simp [hc]
    rw [ha x y he hc,NilpotentActions.bandPair_sum h.1]
    simp only [gridFactor,ite_true,Bool.false_eq_true,ite_false,star_star]
    ring
  · rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B t r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  {ξ : M.CutoffVertical} {ρ : M.Vertical (R := ℝ)}
local instance gridMiddleFinite (M : GradedModel.{0} d) : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 1500000 in
theorem gridMiddle_reindex
    (he : ρ.val*M.latticeReal (M.gridInteger t ξ).val =
      M.dilate (t:ℝ) (M.verticalRealCoordinates ξ).val) (ht : 0 < t)
    (a : Origins) (R : M.TestEntry) {A : M.BandList} (hA : bandListBound r A)
    (ha : M.gridAgrees a t ξ R A (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ)) :
    let X := M.translatedRows B true a t ξ
    let Y := M.translatedRows B false a t ξ
    let f := localGridFactor he ht a B r A true
    let g := localGridFactor he ht a B r A false
    M.gridMiddle a t ξ R X Y = relabelRows (gridPermutation he B ht true a) *
      matrixRep (M.sampledBand f g t (M.normalizedRightShift t ρ)) *
      (relabelRows (gridPermutation he B ht false a))ᴴ := by
  intro X Y f g
  let U := gridPermutation he B ht true a
  let V := gridPermutation he B ht false a
  ext x y
  obtain ⟨w,rfl⟩ := U.surjective x
  obtain ⟨v,rfl⟩ := V.surjective y
  rw [matrix_mul_relabelRows_adjoint,relabelRows_mul,
    show (gridPermutation he B ht true a).symm (U w) = w from U.symm_apply_apply _,
    show (gridPermutation he B ht false a).symm (V v) = v from V.symm_apply_apply _,
    M.sampledBand_slot,M.sampleWeight_eq,M.localGridPoint_sample,M.localGridPoint_sample,
    M.gridMiddle_formula a t ξ R hA ha]
  have h₁ : M.gridRecenter true a t ξ (U w).val = w.val :=
    (M.gridRecenter true a t ξ).apply_symm_apply _
  have h₂ : M.gridRecenter false a t ξ (V v).val = v.val :=
    (M.gridRecenter false a t ξ).apply_symm_apply _
  have hi := M.grid_incident_recenter a t ξ (U w).val (V v).val
  dsimp only at hi
  rw [h₁,h₂] at hi
  refine if_congr hi ?_ rfl
  rw [show M.gridPoint true a t ξ (U w).val = _ from gridPermutation_point he ht true a w,
    show M.gridPoint false a t ξ (V v).val = _ from gridPermutation_point he ht false a v]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y Z : Type} [DecidableEq Y]

def gridLift (f : X ↪ Y) : Matrix Y X ℂ := Matrix.of fun y x => if f x = y then 1 else 0

theorem gridLift_apply (f : X ↪ Y) (y : Y) (x : X) :
    gridLift f y x = if f x = y then 1 else 0 := rfl

theorem gridLift_adjoint_mul [Fintype Y] (f : X ↪ Y) (P : Matrix Y Z ℂ) (x : X) (z : Z) :
    ((gridLift f)ᴴ * P) x z = P (f x) z := by
  simp only [Matrix.mul_apply,conjTranspose_apply,gridLift_apply,apply_ite star,star_one,
    star_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem gridLift_mul [Fintype X] (f : X ↪ Y) (P : Matrix X Z ℂ) (x : X) (z : Z) :
    (gridLift f * P) (f x) z = P x z := by
  simp only [Matrix.mul_apply,gridLift_apply,EmbeddingLike.apply_eq_iff_eq,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem gridLift_out [Fintype X] (f : X ↪ Y) (P : Matrix X Z ℂ) (y : Y) (z : Z)
    (hy : y ∉ Set.range f) : (gridLift f * P) y z = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [gridLift_apply,ite_eq_right (fun h => hy ⟨x,h⟩),zero_mul]

theorem gridLift_self [Fintype Y] [DecidableEq X] (f : X ↪ Y) :
    (gridLift f)ᴴ * gridLift f = 1 := by
  ext x y
  simp only [gridLift_adjoint_mul,gridLift_apply,EmbeddingLike.apply_eq_iff_eq,Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right (Ne.symm h),ite_eq_right h]

theorem gridLift_norm [Fintype X] [Fintype Y] [DecidableEq X] (f : X ↪ Y) :
    ‖gridLift f‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (gridLift f)
  rw [gridLift_self] at h
  have hu : ‖(1:Matrix X X ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def,map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (gridLift f)]

theorem gridLift_transfer [Fintype X] (f : X ↪ Y) (P : Matrix X Z ℂ) (Q : Matrix Y Z ℂ)
    (hon : ∀ x z, Q (f x) z = P x z) (hoff : ∀ y ∉ Set.range f, ∀ z, Q y z = 0) :
    Q = gridLift f * P := by
  ext y z
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hy
    rw [gridLift_mul,hon]
  · rw [hoff _ hy,gridLift_out _ _ _ _ hy]

theorem gridLift_both {R : Type} [DecidableEq R] [Fintype X] [Fintype Z]
    (f : X ↪ Y) (g : Z ↪ R) (P : Matrix X Z ℂ) (Q : Matrix Y R ℂ)
    (hon : ∀ x z, Q (f x) (g z) = P x z)
    (hoff : ∀ y r, Q y r ≠ 0 → y ∈ Set.range f ∧ r ∈ Set.range g) :
    Q = gridLift f * P * (gridLift g)ᴴ := by
  rw [Matrix.mul_assoc]
  refine gridLift_transfer f _ _ ?_ (fun y hy r => by
    by_contra hn
    exact hy (hoff y r hn).1)
  intro x r
  rw [← conjTranspose_conjTranspose (P * _),conjTranspose_apply,conjTranspose_mul,
    conjTranspose_conjTranspose]
  by_cases hr : r ∈ Set.range g
  · obtain ⟨z,rfl⟩ := hr
    rw [hon,gridLift_mul,conjTranspose_apply,star_star]
  · have hz : Q (f x) r = 0 := by
      by_contra hn
      exact hr (hoff _ _ hn).2
    rw [hz,gridLift_out _ _ _ _ hr,star_zero]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype V]
    [DecidableEq X] [DecidableEq Y] [DecidableEq W] [DecidableEq V]

theorem gridLift_sandwich (e : W ↪ X) (f : V ↪ Y) (T : Matrix W V ℂ) :
    ‖gridLift e * T * (gridLift f)ᴴ‖ ≤ ‖T‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_)
  · exact (Matrix.l2_opNorm_conjTranspose _).trans_le (gridLift_norm f)
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (gridLift_norm e))

theorem gridLift_difference (e : W ↪ X) (f : V ↪ Y) (S T : Matrix W V ℂ) :
    ‖gridLift e * S * (gridLift f)ᴴ - gridLift e * T * (gridLift f)ᴴ‖ ≤ ‖S - T‖ := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact gridLift_sandwich _ _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem gridFactor_sum {r : ℕ} (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (hg : ∀ i y, ‖g i y‖ ≤ 1) :
    ∑ i, ‖f i‖*‖g i‖ ≤ r := by
  have h (i) : ‖f i‖ * ‖g i‖ ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (hg i))).trans
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (hf i))
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp)

omit [DecidableEq X] in
theorem gridBand_norm {r : ℕ} (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (hg : ∀ i y, ‖g i y‖ ≤ 1)
    (A : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    {E : ℝ} (ha : ‖A‖ ≤ E) :
    ‖matrixRep (bandAction f g A)‖ ≤ r * E := by
  have h := bandAction_error f g (B := 0) (show ‖A-0‖ ≤ E by rwa [sub_zero])
  have hz : bandAction f g 0 = 0 := by simp [bandAction]
  rw [hz,sub_zero] at h
  change tileCountingNorm (matrixRep (bandAction f g A)) ≤ _
  rw [matrixRep_norm]
  exact h.trans (mul_le_mul_of_nonneg_right (gridFactor_sum f g hf hg) ((norm_nonneg _).trans ha))

omit [DecidableEq X] in
theorem gridBand_difference {r : ℕ} (f : Fin r → X → ℂ) (g : Fin r → Y → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (hg : ∀ i y, ‖g i y‖ ≤ 1)
    (A B : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ X)
    {E : ℝ} (ha : ‖A-B‖ ≤ E) :
    ‖matrixRep (bandAction f g A) - matrixRep (bandAction f g B)‖ ≤ r * E := by
  change tileCountingNorm (matrixRep (bandAction f g A) - matrixRep (bandAction f g B)) ≤ _
  rw [← matrixRep_sub,matrixRep_norm]
  exact (bandAction_error f g ha).trans
    (mul_le_mul_of_nonneg_right (gridFactor_sum f g hf hg) ((norm_nonneg _).trans ha))

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y R Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem chart_submatrix [Fintype R] [Fintype Z] [DecidableEq R] [DecidableEq Z]
    (A : Matrix R Z ℂ) (f : X ↪ R) (g : Y ↪ Z) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  have h : ‖(A.submatrix f id)ᴴ.submatrix g id‖ ≤ ‖(A.submatrix f id)ᴴ‖ :=
    tileCountingNorm_rows _ _
  rw [show (A.submatrix f id)ᴴ.submatrix g id = (A.submatrix f g)ᴴ by rfl,
    Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h
  exact h.trans (tileCountingNorm_rows A f)

omit [DecidableEq X] in
def chartEmbedding (f : X ↪ R) : X ↪ (univ.map f : Finset R) :=
  ⟨fun i => ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩

theorem chart_restriction [DecidableEq R] [DecidableEq Z]
    (f : X ↪ R) (g : Y ↪ Z) (U : Finset R) (F : R × Z → ℂ) :
    ‖(Matrix.of (fun x y => if f x ∈ U then F (f x,g y) else 0) : Matrix X Y ℂ)‖ ≤
      tileCountingNorm (entryMatrix U (univ.map g) F) := by
  let A := overlapMatrix (univ.map f) (univ.map g) U (univ.map g) F
  refine le_trans ?_ ((chart_submatrix A (chartEmbedding f) (chartEmbedding g)).trans
    (overlapMatrix_countingNorm_le _ _ _ _ _))
  refine le_of_eq (congrArg (fun B : Matrix X Y ℂ => ‖B‖) ?_)
  ext i j
  simp [A,chartEmbedding,overlapMatrix]
  rfl

theorem chart_probability [DecidableEq R] [DecidableEq Z]
    (f : X ↪ R) (g : Y ↪ Z) (U : Finset R) (F : R × Z → ℂ) :
    ‖weightedKernelMatrix (fun _ => (U.card:ℝ)⁻¹) (fun _ => (Fintype.card Y:ℝ)⁻¹)
      (Matrix.of (fun x y => if f x ∈ U then F (f x,g y) else 0))‖ ≤
      tileProbabilityNorm (entryMatrix U (univ.map g) F) := by
  rw [weightedKernelMatrix_const,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    Real.sqrt_inv,Real.sqrt_inv,← mul_inv,← Real.sqrt_mul (Nat.cast_nonneg _),
    tileProbabilityNorm_entryMatrix,card_product,card_map,card_univ,Nat.cast_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (chart_restriction f g U F) (by positivity)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def physicalWindowRows (first : Bool) (a : Origins) (t : ℕ) (V : Finset M.SampleVertical) :
    (Fin t × V) ↪ M.IncidenceRow where
  toFun p := (windowStart first a + p.1.val,p.2.val)
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    simp only [Prod.mk.injEq,add_right_inj,Int.natCast_inj] at h
    exact Prod.ext (Fin.ext h.1) (Subtype.ext h.2)

def physicalWindowCols (a : Origins) (t : ℕ) : Fin t ↪ ℤ where
  toFun i := a.2.2 + i.val
  inj' := fun _ _ h => Fin.ext (Int.ofNat_injective (add_left_cancel h))

set_option maxHeartbeats 650000 in
theorem window_matrix_bound (first : Bool) (B : ℕ) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (V : Finset M.SampleVertical) (F : M.EntryKernel) :
    tileCountingNorm (M.windowMatrix first B a t ξ (fun x z u => F ((x,u),z)) V) ≤
      tileProbabilityNorm (entryMatrix (M.translatedRows B first a t ξ)
        (univ.map (physicalWindowCols a t)) F) := by
  let f := M.physicalWindowRows first a t V
  let g := physicalWindowCols a t
  let U := M.translatedRows B first a t ξ
  refine le_trans ?_ (chart_probability f g U F)
  change ‖M.windowMatrix first B a t ξ (fun x z u => F ((x,u),z)) V‖ ≤ _
  refine le_of_eq (congrArg (fun A : Matrix (Fin t × ↥V) (Fin t) ℂ => ‖A‖) ?_)
  unfold windowMatrix
  have hw : M.windowRowWeight B t = (U.card:ℝ)⁻¹ := by
    unfold U windowRowWeight
    rw [M.translatedRows_card]
  rw [hw,Fintype.card_fin]
  apply congrArg (weightedKernelMatrix (fun _ => (U.card:ℝ)⁻¹) (fun _ => (t:ℝ)⁻¹))
  ext i j
  have hi : (i.1.val:ℤ) ∈ Ico (0:ℤ) t := mem_Ico.mpr
    ⟨by positivity,by exact_mod_cast i.1.isLt⟩
  let r : M.IncidenceRow := (windowStart first a+i.1.val,i.2.val)
  change (if M.windowVertical first a t ξ r ∈ M.incidenceCube B then F (r,g j) else 0) =
    (if r ∈ M.translatedRows B first a t ξ then F (r,g j) else 0)
  refine if_congr ?_ rfl rfl
  rw [M.mem_translatedRows B first a ht ξ r]
  simp only [r,add_sub_cancel_left,hi,true_and]

def physicalWindowRadius (B : ℕ) (C : ℝ) := M.gaugeConstant*(1+M.translatedRadius B C)

theorem physicalWindowRadius_nonneg {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ M.physicalWindowRadius B C :=
  mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant)
    (add_nonneg zero_le_one (M.translatedRadius_nonneg B hc))

variable [M.AxisLaws]

theorem translated_product_radius {C : ℝ} (hB : 0 < B) (a : Origins)
    (ht : 0 < t) (ξ : M.CutoffVertical) (hc : |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ C*t)
    (first : Bool) :
    ∃ g, ∀ p ∈ (M.translatedRows B first a t ξ) ×ˢ (univ.map (physicalWindowCols a t)),
      M.gaugeDist (M.matrixPoint (if first then .P else .S) p) g ≤
        M.physicalWindowRadius B C*t := by
  obtain ⟨g,hl,hr⟩ := M.translatedRows_center hB a ht ξ hc
  refine ⟨g,?_⟩
  rintro ⟨r,z⟩ hp
  obtain ⟨hh,hz⟩ := mem_product.mp hp
  obtain ⟨l,_,rfl⟩ := mem_map.mp hz
  have h₀ : M.gaugeDist (M.matrixPoint (if first then .P else .S) (r,a.2.2)) g ≤
      M.translatedRadius B C*t := by
    cases first
    · exact hr r hh
    · exact hl r hh
  have h₁ : |(a.2.2:ℝ)-((physicalWindowCols a t l:ℤ):ℝ)| ≤ t := by
    change |(a.2.2:ℝ)-((a.2.2+(l.val:ℤ):ℤ):ℝ)| ≤ t
    rw [Int.cast_add,Int.cast_natCast,show (a.2.2:ℝ)-(a.2.2+l.val) = -(l.val:ℝ) by ring,
      abs_neg,abs_of_nonneg (by positivity)]
    exact_mod_cast l.isLt.le
  refine (M.gaugeDist_triangle _ (M.matrixPoint (if first then .P else .S) (r,a.2.2)) g).trans ?_
  rw [M.fitColumn_shift first r]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₀)
    (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq ?_
  unfold physicalWindowRadius
  ring

omit [M.AxisLaws] in
theorem translated_product_card (first : Bool) (B : ℕ) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) :
    (((M.translatedRows B first a t ξ) ×ˢ (univ.map (physicalWindowCols a t))).card : ℝ) =
      M.incidenceCubeMass B * (t:ℝ)^M.homogeneousDimension := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  rw [card_product,card_map,card_univ,Fintype.card_fin,Nat.cast_mul,
    M.translatedRows_card,mul_assoc,← pow_succ,
    show M.rowDimension+1 = M.homogeneousDimension from Nat.sub_add_cancel hq]

theorem truncated_window_bound {L K k : ℕ} (hL : 2 ≤ L) {C σ : ℝ} (hc : 0 ≤ C)
    (hσ : 0 ≤ σ) (hB : 0 < B) (a : Origins) (ξ : M.CutoffVertical)
    (ha : |((a.1+a.2.1+a.2.2:ℤ):ℝ)| ≤ C*scale L K k) (first : Bool) (F : M.EntryKernel)
    (V : Finset M.SampleVertical) :
    let side := if first then ProductTileSide.P else ProductTileSide.S
    tileCountingNorm (M.windowMatrix first B a (scale L K k) ξ
      (fun x z u => M.truncateLevels side hL K F σ (k+1) ((x,u),z)) V) ≤
      M.productWindowNormConstant (M.physicalWindowRadius B C) (M.incidenceCubeMass B)*σ := by
  intro side
  have ht := truncationScale_pos hL K k
  obtain ⟨g,hg⟩ := M.translated_product_radius hB a ht ξ ha first
  refine (M.window_matrix_bound first B a ht ξ V (M.truncateLevels side hL K F σ (k+1))).trans ?_
  exact M.truncateLevels_window_norm side hL K k F hσ _ _ (M.physicalWindowRadius_nonneg hc)
    (M.incidenceCubeMass_pos hB) g hg (M.translated_product_card _ _ _ _ _).ge

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace NilpotentActions

variable {Ω D I E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem grid_measurable_of_fibers [Countable D] (c : Ω → D)
    (hc : ∀ d, MeasurableSet {x | c x = d}) (f : Ω → E)
    (hf : ∀ x y, c x = c y → f x = f y) : Measurable f := by
  intro U _
  have h : f ⁻¹' U = ⋃ d : D, {x | c x = d} ∩
      { _x : Ω | ∃ y : Ω, c y = d ∧ f y ∈ U} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨c x,rfl,x,rfl,hx⟩
    · intro hx
      obtain ⟨d,hx,y,hy,hu⟩ := Set.mem_iUnion.mp hx
      change f x ∈ U
      rw [hf x y ((show c x = d from hx).trans hy.symm)]
      exact hu
  rw [h]
  exact MeasurableSet.iUnion (fun d => (hc d).inter (MeasurableSet.const _))

theorem grid_fibers_pair {A B : Type*} (a : Ω → A) (b : Ω → B)
    (ha : ∀ u, MeasurableSet {x | a x = u}) (hb : ∀ v, MeasurableSet {x | b x = v}) :
    ∀ d, MeasurableSet {x | (a x,b x) = d} := by
  rintro ⟨u,v⟩
  simp only [Prod.mk.injEq]
  exact (ha u).inter (hb v)

theorem grid_fibers_pi [Countable I] {D : I → Type*} (a : Ω → ∀ i, D i)
    (ha : ∀ i u, MeasurableSet {x | a x i = u}) :
    ∀ d, MeasurableSet {x | a x = d} := by
  intro d
  rw [show {x | a x = d} = ⋂ i, {x | a x i = d i} by ext; simp [funext_iff]]
  exact MeasurableSet.iInter (fun i => ha i _)

namespace GradedModel
variable {d B t J : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridMeasureIndex : Fintype M.Index := M.finiteIndex

theorem measurable_grid_cube (m : M.SampleVertical) :
    MeasurableSet {ξ | M.originCubeIndex ξ = m} := by
  have h : {ξ | M.originCubeIndex ξ = m} = M.verticalOriginCube m := by
    ext ξ
    constructor
    · intro he
      change M.originCubeIndex ξ = m at he
      rw [← he]
      exact (M.verticalOriginCube_partition ξ).choose_spec.1
    · exact M.originCubeIndex_eq ξ m
  rw [h]
  exact M.measurableSet_verticalOriginCube m

theorem measurable_grid_integer (t : ℕ) (m : M.SampleVertical) :
    MeasurableSet {ξ | M.gridInteger t ξ = m} := by
  let p (ξ : M.CutoffVertical) :=
    M.verticalRealCoordinates.symm (M.verticalDilation (t:ℝ) (M.verticalRealCoordinates ξ))
  have hp : Measurable p := by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun ξ : M.CutoffVertical =>
      (t:ℝ)^M.weight i.val * (M.verticalRealCoordinates ξ).val.coord i.val)
    have h (ξ : M.CutoffVertical) : (M.verticalRealCoordinates ξ).val.coord i.val = ξ i :=
      dite_eq_left i.property
    simp only [h]
    exact measurable_const.mul (measurable_pi_apply _)
  exact hp (M.measurable_grid_cube m)

def addressGraph (B J : ℕ) (hJ : 0 < J) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) :=
  (M.translatedRows B first a t ξ).image (fun x => (x,M.gridCell B J hJ first a t ξ x))

theorem addressGraph_measurable (hB : 0 < B) (hJ : 0 < J) (first : Bool) (a : Origins)
    (ht : 0 < t) : ∀ s, MeasurableSet {ξ | M.addressGraph B J hJ first a t ξ = s} := by
  let := M.countable_incidenceRow
  apply measurableSet_window_eq
  rintro ⟨x,i⟩
  let U := {ξ | x ∈ M.translatedRows B first a t ξ}
  let V := {ξ | M.gridPoint first a t ξ x ∈ M.incidenceCell B J i}
  have h : {ξ | (x,i) ∈ M.addressGraph B J hJ first a t ξ} = U ∩ V := by
    ext ξ
    simp only [addressGraph,Set.mem_setOf_eq,mem_image,Prod.mk.injEq,U,V,Set.mem_inter_iff]
    constructor
    · rintro ⟨y,hy,rfl,rfl⟩
      have hx := (M.mem_translatedRows B first a ht ξ y).mp hy
      have hu : M.gridPoint first a t ξ y ∈ M.incidenceWindowSet B := by
        refine ⟨?_,hx.2⟩
        change (((y.1-windowStart first a:ℤ):ℝ)/t) ∈ Set.Ico (0:ℝ) 1
        rw [Set.mem_Ico,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),zero_mul,one_mul]
        exact_mod_cast mem_Ico.mp hx.1
      have hc := (M.incidenceCell_unique hB hJ hu).exists
      rw [gridCell,dite_eq_left hc]
      exact ⟨hy,hc.choose_spec⟩
    · rintro ⟨hx,hv⟩
      refine ⟨x,hx,rfl,?_⟩
      have hu := M.incidenceCell_unique hB hJ (M.incidenceCell_subset hB i hv)
      rw [gridCell,dite_eq_left hu.exists]
      exact hu.unique hu.exists.choose_spec hv
  rw [h]
  exact (M.translatedRows_measurable B first a ht x).inter
    ((measurable_const.prodMk (M.windowVertical_measure first a t x).measurable)
      (M.incidenceCell_measurable B J i))

theorem grid_measurable (hB : 0 < B) (a : Origins) (ht : 0 < t) (b : ℕ)
    (S : Finset ℕ) (f : M.CutoffVertical → E)
    (hf : ∀ ξ ξ', M.originCubeIndex ξ = M.originCubeIndex ξ' → M.gridInteger t ξ = M.gridInteger t ξ' →
      (∀ first, M.translatedRows B first a t ξ = M.translatedRows B first a t ξ') →
      (∀ first, ∀ x ∈ M.translatedRows B first a t ξ, ∀ j ∈ S,
        M.gridCell B ((2^j)^b) (by positivity) first a t ξ x =
          M.gridCell B ((2^j)^b) (by positivity) first a t ξ' x) →
      f ξ = f ξ') : Measurable f := by
  let := M.countable_incidenceRow
  let : Countable M.SampleVertical := M.verticalLatticeCoordinates.symm.injective.countable
  let X (ξ : M.CutoffVertical) (first : Bool) := M.translatedRows B first a t ξ
  let Y (ξ : M.CutoffVertical) (first : Bool) (j : S) :=
    M.addressGraph B ((2^j.val)^b) (by positivity) first a t ξ
  have hX := grid_fibers_pi X (fun first => measurableSet_window_eq _
    (M.translatedRows_measurable B first a ht))
  have hY := grid_fibers_pi Y (fun first => grid_fibers_pi (fun ξ => Y ξ first)
    (fun j => M.addressGraph_measurable hB (by positivity) first a ht))
  refine grid_measurable_of_fibers (fun ξ => (M.originCubeIndex ξ,M.gridInteger t ξ,X ξ,Y ξ))
    (grid_fibers_pair _ _ M.measurable_grid_cube
      (grid_fibers_pair _ _ (M.measurable_grid_integer t) (grid_fibers_pair X Y hX hY))) f ?_
  intro ξ ξ' h
  simp only [Prod.mk.injEq] at h
  refine hf ξ ξ' h.1 h.2.1 (congrFun h.2.2.1) ?_
  intro first x hx j hj
  have hy := congrFun (congrFun h.2.2.2 first) ⟨j,hj⟩
  have hm : (x,M.gridCell B ((2^j)^b) (by positivity) first a t ξ x) ∈ Y ξ' first ⟨j,hj⟩ := by
    rw [← hy]
    exact mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,_,he⟩ := mem_image.mp hm
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  exact he.symm

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical
namespace NilpotentActions

variable {Ω X Y Z : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def MatrixMeas (μ : Measure Ω) (A : Ω → Matrix X Y ℂ) :=
  ∀ x y, AEMeasurable (fun ξ => A ξ x y) μ

theorem MatrixMeas.sub {A B : Ω → Matrix X Y ℂ} (ha : MatrixMeas μ A) (hb : MatrixMeas μ B) :
    MatrixMeas μ (fun ξ => A ξ - B ξ) :=
  fun x y => (ha x y).sub (hb x y)

theorem MatrixMeas.mul [Fintype Y] {A : Ω → Matrix X Y ℂ} {B : Ω → Matrix Y Z ℂ}
    (ha : MatrixMeas μ A) (hb : MatrixMeas μ B) : MatrixMeas μ (fun ξ => A ξ * B ξ) := by
  intro x z
  simp only [Matrix.mul_apply]
  exact Finset.aemeasurable_fun_sum _ fun y _ => (ha x y).mul (hb y z)

theorem MatrixMeas.trace [Fintype X] {A : Ω → Matrix X X ℂ} (ha : MatrixMeas μ A) :
    AEMeasurable (fun ξ => (A ξ).trace) μ := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact Finset.aemeasurable_fun_sum _ fun x _ => ha x x

theorem MatrixMeas.const (A : Matrix X Y ℂ) : MatrixMeas μ (fun _ => A) :=
  fun _ _ => aemeasurable_const

theorem MatrixMeas.triple [Fintype X] [Fintype Y] [Fintype Z]
    {A : Ω → Matrix Z X ℂ} {T : Ω → Matrix X Y ℂ} {S : Ω → Matrix Y Z ℂ}
    (ha : MatrixMeas μ A) (ht : MatrixMeas μ T) (hs : MatrixMeas μ S) (D : Matrix Z Z ℂ) :
    AEMeasurable (fun ξ => ‖(A ξ*T ξ*S ξ*D).trace‖) μ :=
  (((ha.mul ht).mul hs).mul (MatrixMeas.const D)).trace.norm

namespace GradedModel
variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridEntryIndex : Fintype M.Index := M.finiteIndex

theorem gridWindow_eq (B : ℕ) (a : Origins) (ht : 0 < t) (first : Bool)
    (F : M.SampleKernel) (V : Finset M.SampleVertical) (ξ ξ' : M.CutoffVertical)
    (h : M.translatedRows B first a t ξ = M.translatedRows B first a t ξ') :
    M.windowMatrix first B a t ξ F V = M.windowMatrix first B a t ξ' F V := by
  unfold windowMatrix
  congr 1
  ext i j
  let r : M.IncidenceRow := (windowStart first a+i.1.val,i.2.val)
  have he : r ∈ M.translatedRows B first a t ξ ↔ r ∈ M.translatedRows B first a t ξ' := by rw [h]
  have hh : r.1-windowStart first a ∈ Ico (0:ℤ) t := by
    simp only [r,add_sub_cancel_left,mem_Ico]
    exact ⟨by positivity,by exact_mod_cast i.1.isLt⟩
  rw [M.mem_translatedRows B first a ht,M.mem_translatedRows B first a ht,
    and_iff_right hh,and_iff_right hh] at he
  simp only [windowKernelMatrix,of_apply,windowKernelValue]
  exact if_congr he rfl rfl

variable [M.AxisLaws]

theorem gridEntries_meas (hB : M.IsIncidenceRadius B) (a : Origins) (ht : 0 < t)
    (F : M.SampleKernel) (V : Finset M.SampleVertical) :
    MatrixMeas volume (fun ξ => M.windowEntries a t ξ F V) := by
  intro i j
  simp only [windowEntries,finiteIncidenceEntries]
  have hw := (M.windowEdgeWeight_integral hB a ht i.1.isLt j.1.isLt i.2.val).1.aemeasurable
  split
  · exact (aemeasurable_const.mul hw).div_const _
  · exact aemeasurable_const

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X X' Y Y' Z Z' I J : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
  [Fintype Z] [Fintype Z'] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq X'] [DecidableEq Y] [DecidableEq Y']
  [DecidableEq Z] [DecidableEq I] [DecidableEq J] {η : ℝ}
  (U : Matrix X' X ℂ) (V : Matrix Y' Y ℂ) (W : Matrix Z Z' ℂ)
  (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : W * Wᴴ = 1)

omit [DecidableEq X] [DecidableEq X'] [DecidableEq I] in
theorem wholeSolver_isometry (A : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X')
    (L : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ X)
    (ha : A.adjoint ∘L A = 1) (hη : 0 < η) :
    wholeSolver (A ∘L L) hη ∘L A = wholeSolver L hη := by
  have he : regularizedGram (A ∘L L) η = regularizedGram L η := by
    unfold regularizedGram
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc A.adjoint A,ha]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply regularizedGram_injective L hη
  rw [ContinuousLinearMap.comp_apply,(wholeSolver_estimate L hη v).1,← he,
    (wholeSolver_estimate (A ∘L L) hη (A v)).1,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply A.adjoint A,ha]
  rfl

omit [DecidableEq X] in
theorem grid_matrixRep_inverse (R : Matrix X I ℂ) :
    matrixRep R.toEuclideanLin.toContinuousLinearMap = R :=
  Matrix.toEuclideanLin.symm_apply_apply R

include hu in
theorem fittedSolver_isometry (L : Matrix X I ℂ) (hη : 0 < η) :
    fittedSolver (U*L) hη * U = fittedSolver L hη := by
  let A := U.toEuclideanLin.toContinuousLinearMap
  let B := L.toEuclideanLin.toContinuousLinearMap
  have he : matrixRep A = U := grid_matrixRep_inverse _
  have ha : A.adjoint ∘L A = 1 := by
    have h : matrixRep (A.adjoint ∘L A) = 1 := by
      rw [matrixRep_comp,matrixRep_adjoint,he,hu]
    rw [← matrixRep_eq (A.adjoint ∘L A),h,Matrix.toLpLin_one]
    rfl
  have h := congrArg matrixRep (wholeSolver_isometry A B ha hη)
  rw [matrixRep_comp,he] at h
  unfold fittedSolver
  rw [toEuclideanLin_mul]
  exact h

omit [Fintype Z'] [DecidableEq Z] in
include hu in
theorem fittedPart_isometry (L : Matrix X I ℂ) (hη : 0 < η) (P : Matrix X Z ℂ) :
    fittedPart (U*L) hη (U*P*W) = U*fittedPart L hη P*W := by
  unfold fittedPart
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (U*L) _ U,fittedSolver_isometry U hu]
  simp only [Matrix.mul_assoc]

omit [Fintype Z'] [DecidableEq Z] in
include hu in
theorem fittedResidual_isometry (L : Matrix X I ℂ) (hη : 0 < η) (P : Matrix X Z ℂ) :
    fittedResidual (U*L) hη (U*P*W) = U*fittedResidual L hη P*W := by
  have h := fitted_decomposition (U*L) hη (U*P*W)
  rw [fittedPart_isometry U W hu] at h
  have h' := congrArg (fun A => U*A*W) (fitted_decomposition L hη P)
  simp only [Matrix.mul_add,Matrix.add_mul] at h'
  exact add_left_cancel (h.symm.trans h')

omit [DecidableEq X'] [DecidableEq Y'] in
include hu hv hw in
theorem trace_isometry (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    (D : Matrix Z Z ℂ) :
    ((U*P*W)ᴴ*(U*T*Vᴴ)*(V*S*W)*(Wᴴ*D*W)).trace = (Pᴴ*T*S*D).trace := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,
    ← Matrix.mul_assoc W Wᴴ,hw,Matrix.one_mul,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc,hw,Matrix.mul_one]

include hu hv hw in
theorem fittedTraceError_isometry (P : Matrix X Z ℂ) (T : Matrix X Y ℂ) (S : Matrix Y Z ℂ)
    (D : Matrix Z Z ℂ) (L : Matrix X I ℂ) (R : Matrix Y J ℂ) (hη : 0 < η) :
    fittedTraceError (U*P*W) (U*T*Vᴴ) (V*S*W) (Wᴴ*D*W) (U*L) (V*R) hη =
      fittedTraceError P T S D L R hη := by
  unfold fittedTraceError firstFittedTrace secondFittedTrace
  rw [fittedPart_isometry U W hu,fittedResidual_isometry U W hu,
    fittedPart_isometry V W hv,trace_isometry U V W hu hv hw,trace_isometry U V W hu hv hw]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- A chart permutes every residue space. The rows in a given cell
with residue z therefore correspond to the rows in its preimage cell
with residue (e.residue h).symm z. -/
theorem IntegralRowChart.transport_frequencies {ι D X Y : Type}
    [Fintype X] [Fintype Y] [Fintype ι] (e : IntegralRowChart ι)
    (f : X ≃ Y) {a : X → D} {b : Y → D} {x : X → ι → ℤ} {y : Y → ι → ℤ}
    (hc : ∀ i, b (f i) = a i) (hp : ∀ i, y (f i) = e.integer (x i))
    {N J t : ℕ} {C : ℝ} (H : CellFrequencies a x N J t C) :
    CellFrequencies b y N J t C := by
  intro h _ hh ht d z
  let w := (e.residue h).symm z
  let S := (synthesisFiber a d).filter (fun i => cellResidue x h i = w)
  let T := (synthesisFiber b d).filter (fun i => cellResidue y h i = z)
  have hf (i : X) : i ∈ S ↔ f i ∈ T := by
    have hg : cellResidue y h (f i) = e.residue h (cellResidue x h i) := by
      unfold cellResidue
      rw [hp i,e.cast]
    simp only [S,T,mem_filter,GradedModel.mem_grid_synthesis,hc,hg]
    refine and_congr Iff.rfl ?_
    constructor
    · intro he
      rw [he,show e.residue h w = z from (e.residue h).apply_symm_apply z]
    · intro he
      exact (e.residue h).injective (he.trans ((e.residue h).apply_symm_apply z).symm)
  have hn := Fintype.card_congr (f.subtypeEquiv hf : ↥S ≃ ↥T)
  rw [Fintype.card_coe,Fintype.card_coe] at hn
  obtain ⟨E,hE,hz⟩ := H h hh ht d w
  refine ⟨E,hE,?_⟩
  rw [← hn]
  exact hz

namespace GradedModel
variable {d B J t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridFrequencyIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

/-- Grid counts for physical coordinates, on either vertex. The modulus
may be any positive h with hJ ≤ t. -/
theorem physicalGridCounts (hB : 0 < B) (hJ : 0 < J) (ht : 0 < t) (hd : J ∣ t)
    (first : Bool) (a : Origins) (ξ : M.CutoffVertical) :
    let X := M.translatedRows B first a t ξ
    let c := fun x : X => M.gridCell B J hJ first a t ξ x.val
    let N := M.gridCount J X
    0 < N ∧ (N:ℝ) = M.incidenceCubeMass B * (t:ℝ)^M.rowDimension /
      (J:ℝ)^(Fintype.card M.verticalIndices + 1) ∧
      (∀ D, (synthesisFiber c D).card = N) ∧
      CellFrequencies c (M.localRow X) N J t (rowFrequencyConstant (Option M.verticalIndices)) := by
  intro X c N
  obtain ⟨ρ,_,hξ⟩ := M.gridInteger_exists t ξ
  let ζ := M.localGridOrigin t ρ
  let W := M.localGridRows B t ζ
  let f := gridPermutation hξ B ht first a
  have hc : N = M.gridCount J W := gridPermutation_count hξ ht first a B J
  obtain ⟨hn,_,hf⟩ := M.localGridCounts hB hJ ht hd ζ
  refine ⟨hc.symm ▸ hn,?_,gridPermutation_fiber hξ ht first a hB hJ hd,?_⟩
  · have hcard := Fintype.card_congr f
    rw [Fintype.card_coe,Fintype.card_coe] at hcard
    have he : N * J^(Fintype.card M.verticalIndices + 1) = X.card := by
      rw [hc,M.gridCount_local hJ hd B ζ,← card_realCellIndex]
      exact (M.fiberWidth_normal hd B ζ).trans hcard
    rw [eq_div_iff (by positivity),← M.translatedRows_card B first a t ξ]
    exact_mod_cast he
  · rw [hc]
    exact (M.physicalChart first (M.gridAnchor a t ξ)).transport_frequencies f
      (gridPermutation_cell hξ ht first a hJ) (gridPermutation_coord hξ ht first a) hf

end GradedModel
end NilpotentActions
end
