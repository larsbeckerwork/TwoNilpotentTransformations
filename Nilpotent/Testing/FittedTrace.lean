module

public import Nilpotent.Testing.ExceptionalWindows

/-!
# Fitted trace
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t j r : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridDifferenceIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 800000 in
theorem gridMiddle_error (hB : M.IsIncidenceRadius B) (H : M.GridAccuracy B)
    (a : Origins) (ht : ∃ s : ℕ, t = 2^s) (ξ : M.CutoffVertical)
    (R : M.TestEntry) {A : M.BandList} (hA : bandListBound r A)
    (ha : M.gridAgrees a t ξ R A (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ))
    (hj : 0 < j) (hj' : ResolutionAllowed H.C H.p t j) :
    let X := M.translatedRows B true a t ξ
    let Y := M.translatedRows B false a t ξ
    ‖M.gridMiddle a t ξ R X Y -
      M.gridModel r (2^j) B ((2^j)^H.b) (by positivity) A a t ξ X Y‖ ≤
      r * H.E * resolutionDecay H.δ j := by
  intro X Y
  have ht' : 0 < t := by obtain ⟨s,rfl⟩ := ht; positivity
  obtain ⟨ρ,hρ,he⟩ := M.gridInteger_exists t ξ
  have hw := M.localGridTensor hB (by positivity) ht' (H.aligned ht hj') ρ hρ
  have hd := (H.accurate ht hj hj' hw).error
  let f := localGridFactor he ht' a B r A true
  let g := localGridFactor he ht' a B r A false
  let e := gridPermutation he B ht' true a
  let e' := gridPermutation he B ht' false a
  have hk := gridBand_difference f g (fun i x => M.gridFactor_bound hA true i _)
    (fun i x => M.gridFactor_bound hA false i _) _ _ hd
  rw [gridMiddle_reindex he ht' a R hA ha,
    gridModel_reindex he ht' a B r (2^j) (by positivity) hA hw,mul_assoc]
  exact (gridLift_difference e.toEmbedding e'.toEmbedding _ _).trans hk

set_option maxHeartbeats 600000 in
theorem gridMiddle_bound :
    ∃ C ≥ (0:ℝ), ∀ {t B r : ℕ} (a : Origins), 0 < t →
    ∀ (ξ : M.CutoffVertical) (R : M.TestEntry) {A : M.BandList}, bandListBound r A →
    M.gridAgrees a t ξ R A (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ) →
    ‖M.gridMiddle a t ξ R (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ)‖ ≤ r*C := by
  obtain ⟨C,hc,h⟩ := M.weightedWindow_norm
  refine ⟨C,hc,?_⟩
  intro t B r a ht ξ R A hA ha
  obtain ⟨ρ,_,he⟩ := M.gridInteger_exists t ξ
  let W := M.localGridRows B t (M.localGridOrigin t ρ)
  have hw : InWindow t W := fun _ hp => (mem_product.mp hp).1
  let f := localGridFactor he ht a B r A true
  let g := localGridFactor he ht a B r A false
  let e := gridPermutation he B ht true a
  let e' := gridPermutation he B ht false a
  let T := M.weightedWindow t (M.normalizedRightShift t ρ) W W
  have hk := gridBand_norm f g (fun i x => M.gridFactor_bound hA true i _)
    (fun i x => M.gridFactor_bound hA false i _) T (h ht hw hw _)
  rw [gridMiddle_reindex he ht a R hA ha]
  exact (gridLift_sandwich e.toEmbedding e'.toEmbedding (matrixRep (bandAction f g T))).trans hk

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.GridSelection

variable {d r L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws] {γ : Origins}
  (G : M.GridSelection L K r γ)

local instance gridFullFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def fullCost (R : Finset Triple) (f : Triple → M.CutoffVertical → ℝ) :=
  ∑ h ∈ R, (scale L K h.1 : ℝ≥0∞)^M.homogeneousDimension *
    ∫⁻ ξ, ENNReal.ofReal (if G.good h ξ then f h ξ else 0)

def fullModel (B b j : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  let t := scale L K h.1
  M.gridModel r (2^j) B ((2^j)^b) (by positivity) (G.A h ξ) (grid γ t h) t ξ
    (M.fittedRows B L K γ true h ξ) (M.fittedRows B L K γ false h ξ)

def fullTrace (B u : ℕ) (P S : ℕ → M.EntryKernel)
    {η : ℝ} (hη : 0 < η) (h : Triple) (ξ : M.CutoffVertical)
    (T : Matrix (M.fittedRows B L K γ true h ξ) (M.fittedRows B L K γ false h ξ) ℂ) : ℂ :=
  let X := M.fittedRows B L K γ true h ξ
  let Y := M.fittedRows B L K γ false h ξ
  let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
  let H := Matrix.diagonal (fun z : Z => translatedSign 1 L K γ.2.2 h.1 h.2.2.2 z.val)
  let L₁ := M.gridWhole r (2^u) (G.A h ξ) true X
  let L₂ := M.gridWhole r (2^u) (G.A h ξ) false Y
  let U := fittedResidual L₁ hη (rowOperator X Z X.card (P h.1))
  let V := fittedResidual L₂ hη (rowOperator Y Z Y.card (S h.1))
  (Uᴴ*T*V*H).trace

def fullMain (B b u : ℕ) (P S : ℕ → M.EntryKernel) {η : ℝ} (hη : 0 < η)
    (h : Triple) (ξ : M.CutoffVertical) :=
  ‖G.fullTrace B u P S hη h ξ (G.fullModel B b u h ξ)‖

def fullStep (B b u : ℕ) (P S : ℕ → M.EntryKernel) {η : ℝ} (hη : 0 < η)
    (j : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  ‖G.fullTrace B u P S hη h ξ (G.fullModel B b (j+1) h ξ - G.fullModel B b j h ξ)‖

end NilpotentActions.GradedModel.GridSelection
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t L K : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

def rowComplete (B : ℕ) (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (V : Finset M.SampleVertical) :=
  ∀ x ∈ M.translatedRows B first a t ξ, x.2 ∈ V

def columnRelabel (L K : ℕ) (γ : Origins) (h : Triple) :
    Fin (scale L K h.1) ≃ ↥(shiftedTestColumn L K γ.2.2 h.1 h.2.2.2) where
  toFun j := ⟨physicalWindowCols (grid γ (scale L K h.1) h) (scale L K h.1) j,by
    rw [mem_shiftedTestColumn,parentColumn,← tileInterval_offset]
    change γ.2.2 + h.2.2.2 * (scale L K h.1:ℤ) + j.val - γ.2.2 - h.2.2.2 * scale L K h.1 ∈ _
    rw [mem_Ico]
    omega⟩
  invFun z := ⟨(z.val - γ.2.2 - h.2.2.2*scale L K h.1).toNat,by
    have hz := z.property
    rw [mem_shiftedTestColumn,parentColumn,← tileInterval_offset,mem_Ico] at hz
    omega⟩
  left_inv j := by
    apply Fin.ext
    change (γ.2.2 + h.2.2.2 * (scale L K h.1:ℤ) + j.val - γ.2.2 -
      h.2.2.2 * scale L K h.1).toNat = j.val
    omega
  right_inv z := by
    apply Subtype.ext
    have hz := z.property
    rw [mem_shiftedTestColumn,parentColumn,← tileInterval_offset,mem_Ico] at hz
    change γ.2.2 + h.2.2.2 * (scale L K h.1:ℤ) +
      (↑(z.val - γ.2.2 - h.2.2.2*scale L K h.1).toNat:ℤ) = z.val
    omega

theorem columnRelabel_sign (L K : ℕ) (γ : Origins) (h : Triple) :
    let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    let W := relabelRows (columnRelabel L K γ h)
    let D := Matrix.diagonal fun z : Z => translatedSign 1 L K γ.2.2 h.1 h.2.2.2 z.val
    resolutionSign (scale L K h.1) = Wᴴ*D*W := by
  intro Z W D
  let e := columnRelabel L K γ h
  ext i j
  rw [Matrix.mul_assoc,relabelRows_adjoint_mul]
  change _ = (D * relabelRows e) (e i) j
  unfold D
  rw [diagonal_mul,relabelRows_apply,resolutionSign,diagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_one]
    change _ = sign 1 _ (γ.2.2 + h.2.2.2 * (scale L K h.1:ℤ) + i.val -
      γ.2.2 - h.2.2.2 * scale L K h.1).toNat
    congr 1
    omega
  · rw [ite_eq_right hij,ite_eq_right (fun he => hij (e.injective he).symm),mul_zero]

variable {M} {first : Bool} {a : Origins} {ξ : M.CutoffVertical} {V : Finset M.SampleVertical}

def rowRelabel (ht : 0 < t) (hc : M.rowComplete B first a t ξ V) :
    ↥(M.translatedRows B first a t ξ) ↪ Fin t × V where
  toFun x := (⟨(x.val.1-windowStart first a).toNat,by
    have hx := mem_Ico.mp ((M.mem_translatedRows B first a ht ξ _).mp x.property).1
    omega⟩,⟨_,hc _ x.property⟩)
  inj' := by
    intro x y hxy
    have hx := mem_Ico.mp ((M.mem_translatedRows B first a ht ξ _).mp x.property).1
    have hy := mem_Ico.mp ((M.mem_translatedRows B first a ht ξ _).mp y.property).1
    have h₁ := congrArg (fun p : Fin t × V => p.1.val) hxy
    change (x.val.1-windowStart first a).toNat = (y.val.1-windowStart first a).toNat at h₁
    exact Subtype.ext (Prod.ext (by omega) (congrArg (fun p : Fin t × V => p.2.val) hxy))

theorem rowRelabel_apply (ht : 0 < t) (hc : M.rowComplete B first a t ξ V)
    (x : M.translatedRows B first a t ξ) :
    M.physicalWindowRows first a t V (rowRelabel ht hc x) = x.val := by
  have hx := mem_Ico.mp ((M.mem_translatedRows B first a ht ξ _).mp x.property).1
  refine Prod.ext ?_ rfl
  change windowStart first a + (↑(x.val.1-windowStart first a).toNat:ℤ) = x.val.1
  omega

theorem rowRelabel_mem (ht : 0 < t) (hc : M.rowComplete B first a t ξ V)
    (x : Fin t × V) :
    x ∈ Set.range (rowRelabel ht hc) ↔
      M.windowVertical first a t ξ (M.physicalWindowRows first a t V x) ∈ M.incidenceCube B := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [rowRelabel_apply]
    exact ((M.mem_translatedRows B first a ht ξ _).mp y.property).2
  intro hx
  have hh : M.physicalWindowRows first a t V x ∈ M.translatedRows B first a t ξ := by
    rw [M.mem_translatedRows B first a ht]
    refine ⟨?_,hx⟩
    change windowStart first a + x.1.val - windowStart first a ∈ Ico (0:ℤ) t
    rw [mem_Ico]
    omega
  exact ⟨⟨_,hh⟩,(M.physicalWindowRows first a t V).injective (rowRelabel_apply ht hc _)⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t r L K : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance gridPadIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def gridPad (first : Bool) (a : Origins) (t : ℕ) (V : Finset M.SampleVertical)
    (X : Finset M.IncidenceRow) : Matrix (Fin t × V) X ℂ :=
  Matrix.of fun y x => if M.physicalWindowRows first a t V y = x.val then 1 else 0

theorem gridPad_eq {a : Origins} {first : Bool} {ξ : M.CutoffVertical} {V : Finset M.SampleVertical}
    (ht : 0 < t) (hc : M.rowComplete B first a t ξ V) :
    M.gridPad first a t V (M.translatedRows B first a t ξ) = gridLift (rowRelabel ht hc) := by
  ext y x
  rw [gridPad,Matrix.of_apply,gridLift_apply]
  refine if_congr ?_ rfl rfl
  rw [← rowRelabel_apply ht hc x,EmbeddingLike.apply_eq_iff_eq,eq_comm]

variable [M.AxisLaws]

def paddedWhole (r Q : ℕ) (A : M.BandList) (first : Bool) (a : Origins) (t : ℕ)
    (V : Finset M.SampleVertical) (X : Finset M.IncidenceRow) :=
  M.gridPad first a t V X * M.gridWhole r Q A first X

def paddedModel (r B b j : ℕ) (A : M.BandList) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) (V W : Finset M.SampleVertical)
    (X Y : Finset M.IncidenceRow) :=
  if j = 0 then 0 else
    M.gridPad true a t V X * M.gridModel r (2^j) B ((2^j)^b) (by positivity) A a t ξ X Y *
      (M.gridPad false a t W Y)ᴴ

namespace IncidenceFamily
variable {M} (F : M.IncidenceFamily L K) (G : M.GridSelection L K r F.γ)

def paddedDesign (B b u : ℕ) : F.Design (M.GridLabel r (2^u)) (M.GridLabel r (2^u)) where
  good := G.good
  left k h ξ :=
    let t := scale L K k
    let a := grid F.γ t h
    M.paddedWhole r (2^u) (G.A h ξ) true a t F.V (M.translatedRows B true a t ξ)
  right k h ξ :=
    let t := scale L K k
    let a := grid F.γ t h
    M.paddedWhole r (2^u) (G.A h ξ) false a t (M.geometry.incidenceOutputWindow F.V t a)
      (M.translatedRows B false a t ξ)
  model k h ξ j :=
    let t := scale L K k
    let a := grid F.γ t h
    M.paddedModel r B b j (G.A h ξ) a t ξ F.V (M.geometry.incidenceOutputWindow F.V t a)
      (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ)

def paddedComplete (B : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  let t := scale L K h.1
  let a := grid F.γ t h
  M.rowComplete B true a t ξ F.V ∧
    M.rowComplete B false a t ξ (M.geometry.incidenceOutputWindow F.V t a)

end IncidenceFamily
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.FitGrid

variable {Z : Type} (γ : ℤ) (m : ℕ)

def point (b : ℤ × Z) (j : Fin (2^m)) : ℤ × Z :=
  (γ + b.1 * ((2^m:ℕ):ℤ) + j.val,b.2)

def key (p : ℤ × Z) : ℤ × Z :=
  ((p.1-γ)/((2^m:ℕ):ℤ),p.2)

theorem point_key (b : ℤ × Z) (j : Fin (2^m)) : key γ m (point γ m b j) = b := by
  have h : (j.val:ℤ) < ((2^m:ℕ):ℤ) := by exact_mod_cast j.isLt
  simp only [key,point,show ∀ a b : ℤ, γ+a+b-γ=a+b by intros; ring]
  rw [add_comm,Int.add_mul_ediv_right _ _ (by positivity),Int.ediv_eq_zero_of_lt
    (Int.natCast_nonneg _) h,zero_add]

theorem exists_point (p : ℤ × Z) : ∃ i, point γ m (key γ m p) i = p := by
  let t := ((2^m:ℕ):ℤ)
  have ht : 0 < t := by unfold t; positivity
  let r := (p.1-γ)%t
  have hr : 0 ≤ r := Int.emod_nonneg _ ht.ne'
  have hr' : r < t := Int.emod_lt_of_pos _ ht
  have he : r.toNat < 2^m := by omega
  refine ⟨⟨_,he⟩,Prod.ext ?_ rfl⟩
  change γ + (p.1-γ)/t*t + (r.toNat:ℤ) = p.1
  rw [mul_comm,Int.toNat_of_nonneg hr]
  have ha : r + t*((p.1-γ)/t) = p.1-γ := Int.emod_add_mul_ediv _ _
  omega

theorem ancestor {n : ℕ} (h : n ≤ m) {p q : ℤ × Z} (he : key γ n p = key γ n q) :
    key γ m p = key γ m q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  simp only [key,pow_add,Nat.cast_mul,hb]
  rw [← Int.ediv_ediv_of_nonneg (by positivity),← Int.ediv_ediv_of_nonneg (by positivity),ha]

theorem domain {N : ℕ} (m : ℕ → ℕ) (hm : ∀ k, m k ≤ m 0)
    (L : ℕ → Finset (ℤ × Z)) :
    ∃ S : Finset (ℤ × Z),
      (∀ k, ∀ b ∈ S.image (key γ (m k)), ∀ j, point γ (m k) b j ∈ S) ∧
      (∀ k < N, L k ⊆ S.image (key γ (m k))) := by
  let T := (range N).biUnion fun k =>
    (L k).image (fun b => key γ (m 0) (point γ (m k) b ⟨0,by positivity⟩))
  let S := T.biUnion fun b => univ.image (point γ (m 0) b)
  have hs (p : ℤ × Z) : p ∈ S ↔ key γ (m 0) p ∈ T := by
    constructor
    · intro h
      obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rwa [point_key]
    · intro h
      obtain ⟨j,hj⟩ := exists_point γ (m 0) p
      exact mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨j,mem_univ _,hj⟩⟩
  refine ⟨S,?_,?_⟩
  · intro k b hb j
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    rw [hs,ancestor γ (m 0) (hm k) (point_key γ (m k) (key γ (m k) p) j)]
    exact (hs p).mp hp
  · intro k hk b hb
    let j : Fin (2^m k) := ⟨0,by positivity⟩
    refine mem_image.mpr ⟨_,?_,point_key γ (m k) b j⟩
    exact (hs _).mpr (mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_image.mpr ⟨_,hb,rfl⟩⟩)

variable (S : Finset (ℤ × Z))

theorem aligned (hc : ∀ b ∈ S.image (key γ m), ∀ j, point γ m b j ∈ S) :
    ∃ G : LineGrid S m,
      Nonempty (G.Physical γ (fun p => p.val.1) (fun p => p.val.2)) ∧
      ∃ i : ↥(S.image (key γ m)) ↪ Fin G.r, ∀ b j, (G.map (i b,j)).val = point γ m b.val j := by
  let U := S.image (key γ m)
  let f : U × Fin (2^m) → S := fun p => ⟨point γ m p.1.val p.2,hc _ p.1.property p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨b,j⟩ ⟨c,l⟩ he
      have h : point γ m b.val j = point γ m c.val l := congrArg Subtype.val he
      have hb : b = c := Subtype.ext ((point_key γ m _ _).symm.trans
        ((congrArg (key γ m) h).trans (point_key γ m _ _)))
      subst c
      have he' := congrArg Prod.fst h
      simp [point] at he'
      exact Prod.ext rfl (Fin.ext he')
    · intro p
      obtain ⟨i,hi⟩ := exists_point γ m p.val
      exact ⟨(⟨_,mem_image_of_mem _ p.property⟩,i),Subtype.ext hi⟩
  let e := Fintype.equivFin U
  let G : LineGrid S m :=
    ⟨Fintype.card U,(Equiv.prodCongr e.symm (Equiv.refl _)).trans (Equiv.ofBijective f hf)⟩
  refine ⟨G,⟨⟨fun i => (e.symm i).val.1,fun i => (e.symm i).val.2,
    fun _ _ => rfl,fun _ _ => rfl,?_⟩⟩,e.toEmbedding,?_⟩
  · exact fun _ _ h => e.symm.injective (Subtype.ext h)
  · intro b j
    change point γ m (e.symm (e b)).val j = _
    rw [Equiv.symm_apply_apply]

end NilpotentActions.FitGrid
end

noncomputable section
open Finset
open scoped Classical ENNReal
namespace NilpotentActions

def FitGrid.Bounded {Z : Type} (h : ℕ → ℤ × Z → ℂ) (N : ℕ) (H U V : ℝ) : Prop :=
  (∀ k x, ‖h k x‖ ≤ H) ∧
    ∀ S : Finset (ℤ × Z), (∀ k, ∑ x ∈ S, ‖h k x‖^2 ≤ U) ∧
    (∑ k ∈ range N, ∑ x ∈ S, ‖h (k+1) x - h k x‖) ≤ V

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

set_option maxHeartbeats 1500000 in
theorem aligned_line_bound :
    ∃ C ≥ (0:ℝ), ∀ {B : ℕ}, M.IsIncidenceRadius B →
    ∀ {I Z : Type} [Fintype I] {N : ℕ} {m : ℕ → ℕ},
    StrictAntiOn m ↑(range N) → (∀ k, m k ≤ m 0) →
    ∀ (γ : ℤ) (A : ℕ → Type) [∀ k, Fintype (A k)] (F : ∀ k, A k → M.LineBlock I (m k))
      (slot : ∀ k, (Σ a, (F k a).R) → ℤ × Z),
    (∀ k, Function.Injective (slot k)) → ∀ (h : I → ℕ → ℤ × Z → ℂ) {H U V : ℝ},
    0 ≤ H → 0 ≤ U → 0 ≤ V → (∀ i, FitGrid.Bounded (h i) N H U V) →
    (∀ k ∈ range N, ∀ a, (F k a).Represents B
      (fun i r j => h i k (FitGrid.point γ (m k) (slot k ⟨a,r⟩) j))) →
    (∑ k ∈ range N, ∑ a, (F k a).integral) ≤
      ENNReal.ofReal (C * (Fintype.card I * (2*U+2*(U+2*H*V)))) := by
  obtain ⟨C,hC,hb⟩ := M.line_block_integral
  refine ⟨C,hC,?_⟩
  intro B hB I Z _ N m hm hm₀ γ A _ F slot hi h H U V hH hU hV hh hr
  let _ : ∀ k a, Fintype (F k a).R := fun k a => (F k a).finite
  let L (k : ℕ) := univ.image (slot k)
  obtain ⟨S,hc,hS⟩ := FitGrid.domain γ (N := N) m hm₀ L
  choose G hp σ hs using fun k => FitGrid.aligned γ (m k) S (hc k)
  let T := physicalLineTower m hm G γ (fun p => p.val.1) (fun p => p.val.2)
    (fun k => (hp k).some)
  let g (i : I) (k : ℕ) (p : S) := h i k p.val
  let f (k : ℕ) (i : I) (r : Fin (G k).r) := (G k).budget (g i k) r
  have hf (k i r) : 0 ≤ f k i r := (G k).budget_nonneg _ _
  have htotal (i : I) : (∑ k ∈ range N, ∑ r, f k i r) ≤ 2*U+2*(U+2*H*V) := by
    refine T.budget_sum (g i) hH hU hV (fun k p => (hh i).1 k p.val) ?_ ?_
    · intro k
      exact (sum_attach S (fun p => ‖h i k p‖^2)).trans_le (((hh i).2 S).1 k)
    · exact (sum_congr rfl fun k _ => sum_attach S
        (fun p => ‖h i (k+1) p - h i k p‖)).trans_le (((hh i).2 S).2)
  have hz : ∑ k ∈ range N, ∑ i, ∑ r, f k i r ≤ Fintype.card I * (2*U+2*(U+2*H*V)) := by
    rw [sum_comm]
    exact (sum_le_sum fun i _ => htotal i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz hC))
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    mul_nonneg hC (sum_nonneg fun i _ => sum_nonneg fun r _ => hf k i r))]
  refine sum_le_sum fun k hk => ?_
  let b (p : Σ a, (F k a).R) : ↥(S.image (FitGrid.key γ (m k))) :=
    ⟨_,hS k (mem_range.mp hk) (show slot k p ∈ L k from mem_image_of_mem _ (mem_univ p))⟩
  let s := fun p => σ k (b p)
  have hinj : Function.Injective s :=
    fun _ _ he => hi k (congrArg Subtype.val ((σ k).injective he))
  have ha (a : A k) : (F k a).integral ≤
      ENNReal.ofReal (C * ∑ i, ∑ r, f k i (s ⟨a,r⟩)) := by
    refine hb hB (F k a) (h := fun i r => (G k).read (g i k) (s ⟨a,r⟩)) ?_
    have he : (fun i r => (G k).read (g i k) (s ⟨a,r⟩)) =
        (fun i r j => h i k (FitGrid.point γ (m k) (slot k ⟨a,r⟩) j)) := by
      funext i r j
      dsimp only [LineGrid.read,g,s]
      rw [hs]
    rw [he]
    exact hr k hk a
  refine (sum_le_sum (fun a _ => ha a)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hC
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _ _)),← mul_sum,sum_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    lineSlot_sum (fun a => (F k a).R) s hinj _ (hf k i)) hC)

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- First-row slots are fixed along y and second-row slots along x. -/
def physicalLine (first : Bool) (p : ℤ × M.IncidenceRow) : M.Point ℤ :=
  if first then M.rowYX ((p.2.1,p.1),p.2.2) else M.rowXY ((p.1,p.2.1),p.2.2)

theorem physicalLine_injective (first : Bool) : Function.Injective (M.physicalLine first) := by
  rintro ⟨x,y,v⟩ ⟨x',y',v'⟩ h
  cases first <;> simp [physicalLine] at h <;> simp_all

theorem line_sum_restrict (first : Bool) (S : Finset (ℤ × M.IncidenceRow))
    (U : Finset (M.Point ℤ)) (f : M.Point ℤ → ℝ) (hf : ∀ e, 0 ≤ f e)
    (hz : ∀ e, e ∉ U → f e = 0) :
    ∑ p ∈ S, f (M.physicalLine first p) ≤ ∑ e ∈ U, f e := by
  let T := S.image (M.physicalLine first)
  rw [← sum_image (M.physicalLine_injective first).injOn]
  exact (sum_le_sum_of_subset_of_nonneg (show T ⊆ T ∪ U from subset_union_left)
    (fun e _ _ => hf e)).trans_eq (sum_subset subset_union_right (fun e _ he => hz e he)).symm

namespace ListResult

variable {M} {ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A B A' B' : ℝ}
    (W : M.ListResult ℓ K N H A B) (V : M.ListResult ℓ K N H A' B')

def lineInput (first : Bool) (i : ℕ) (χ : M.IncidenceRow → ℂ)
    (k : ℕ) (p : ℤ × M.IncidenceRow) : ℂ :=
  M.lineField first i χ (W.difference V k) (M.physicalLine first p)

def lineBudget (r : ℕ) (b : ℝ) := ((r:ℝ)^2+2*(r:ℝ))*b

set_option maxHeartbeats 1100000 in
theorem lineInput_bound (first : Bool) (i : ℕ) (χ : M.IncidenceRow → ℂ)
    (hχ : ∀ x, ‖χ x‖ = 1) (hℓ : 0 < ℓ) {r : ℕ} (hr : B+B' ≤ r) :
    FitGrid.Bounded (W.lineInput V first i χ) (K+1) r (lineBudget r (B+B')*M.bandVolume N)
      (lineBudget r (B+B')*M.bandVolume N) := by
  let D := lineTerms first r i (χ ∘ M.lineRow first)
  let h (k) := M.lineField first i χ (W.difference V k)
  let U := W.U ∪ V.U
  have hd : D.length = r := List.length_ofFn
  have hu (e) (p) (hp : p ∈ D) : ‖p.1 e‖ ≤ 1 := by
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hp
    exact (hχ _).le
  have he (e) : reportedField D [] (M.incidenceRowX e) (M.incidenceRowY e) e = 0 := by
    rw [lineTerms_eq first i _ _ (by simp : ([] : M.BandList).length ≤ r)]
    simp
  have hl (k e) : (W.difference V k e).length ≤ r :=
    Nat.cast_le.mp ((W.difference_length V k e).trans hr)
  have hh (k e) : reportedField D (W.difference V k e) (M.incidenceRowX e)
      (M.incidenceRowY e) e = h k e := M.lineField_eq first i χ _ e (hl k e)
  have hz (k e) (hn : e ∉ U) : h k e = 0 := by
    have hn' := not_or.mp (mt mem_union.mpr hn)
    rw [← hh,difference,W.outside k e hn'.1,V.outside k e hn'.2]
    exact he e
  let Z := lineBudget r (B+B') * M.bandVolume N
  have hs (k) : (∑ e ∈ U, ‖h k e‖^2) +
      (∑ j ∈ range (K+1), ∑ e ∈ U, ‖h (j+1) e - h j e‖) ≤ Z := by
    have hv := W.fieldVariation V hℓ D zero_le_one (fun e _ => hu e) he k
    dsimp only at hv
    simp_rw [hh,hd,mul_one] at hv
    exact hv.trans_eq (by unfold Z lineBudget; ring)
  refine ⟨?_,?_⟩
  · intro k x
    let e := M.physicalLine first x
    change ‖h k e‖ ≤ _
    rw [← hh]
    exact (reportedField_norm D _ _ _ e (W.difference_factors V k e) (hu e)).trans_eq
      (by rw [hd,mul_one])
  · intro S
    constructor
    · intro k
      refine le_trans (M.line_sum_restrict first S U (fun e => ‖h k e‖^2)
        (fun _ => sq_nonneg _) (fun e hn => by simp [hz k e hn])) ?_
      exact le_trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)) (hs k)
    · refine le_trans (sum_le_sum fun k _ =>
        M.line_sum_restrict first S U (fun e => ‖h (k+1) e-h k e‖) (fun _ => norm_nonneg _)
          (fun e hn => by simp [hz _ e hn])) ?_
      exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) (hs 0)

end ListResult
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem fitIndexSum {X Y : Type} [Fintype X] (S : Finset Y) (q : X → Y)
    (hq : Function.Injective q) (f : S → ℂ) (g : X → ℂ)
    (hf : ∀ y, f y ≠ 0 → ∃ x, q x = y.val)
    (hg : ∀ x, g x ≠ 0 → q x ∈ S) (he : ∀ x y, q x = y.val → f y = g x) :
    ∑ y, f y = ∑ x, g x := by
  calc
    _ = ∑ y : S, ∑ x, if q x = y.val then g x else 0 := by
      refine sum_congr rfl fun y _ => ?_
      by_cases h : ∃ x, q x = y.val
      · obtain ⟨x,hx⟩ := h
        rw [sum_eq_single x,ite_eq_left hx,he x y hx]
        · intro i _ hi
          exact ite_eq_right (fun h => hi (hq (h.trans hx.symm)))
        · simp
      · rw [sum_eq_zero fun x _ => ite_eq_right (fun h' => h ⟨x,h'⟩)]
        exact of_not_not (fun hy => h (hf y hy))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : q x ∈ S
      · rw [sum_eq_single (⟨q x,h⟩ : S),ite_eq_left rfl]
        · intro y _ hy
          exact ite_eq_right (fun he => hy (Subtype.ext he.symm))
        · simp
      · have hz : g x = 0 := of_not_not fun hn => h (hg x hn)
        simp [hz]

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] {B t : ℕ}

theorem fitLine_row {a : Origins} {first : Bool} {ξ : M.CutoffVertical} (ht : 0 < t)
    (x : M.translatedRows B first a t ξ) :
    ∃ i : Fin t, x.val.1 = windowStart first a + i.val := by
  have hx := mem_Ico.mp (((M.mem_translatedRows _ _ _ ht _ _).mp x.property).1)
  exact ⟨⟨(x.val.1-windowStart first a).toNat,by omega⟩,by dsimp only; omega⟩

def fitEdge (first : Bool) (a : Origins) (i : ℕ) (u : M.SampleVertical) (j : ℕ) :=
  M.physicalLine first (windowStart (!first) a + j,windowStart first a + i,u)

def fitOpp (first : Bool) (a : Origins) (i : ℕ) (u : M.SampleVertical) (j : ℕ) :=
  M.lineRow first (M.fitEdge first a i u j)

theorem fitEdge_inverse (a : Origins) (i : ℕ) (u : M.SampleVertical) (j : ℕ) :
    M.fitEdge false a i u j = M.rowYX ((a.1+j,a.2.1+i),
      (M.verticalShift (a.1+j,a.2.1+i)).symm u) := by
  rw [← M.edge_switch_integer,Equiv.apply_symm_apply]
  rfl

theorem fitEdge_row (first : Bool) (a : Origins) (i : ℕ) (u : M.SampleVertical) (j : ℕ) :
    M.lineRow (!first) (M.fitEdge first a i u j) = (windowStart first a + i,u) ∧
      (M.fitOpp first a i u j).1 = windowStart (!first) a + j := by
  cases first
  · simp [fitOpp,M.fitEdge_inverse,lineRow,windowStart,M.lineRow_first,M.lineRow_second]
  · simp [fitOpp,fitEdge,physicalLine,lineRow,windowStart,M.lineRow_first,M.lineRow_second]

theorem fitOpp_injective (first : Bool) (a : Origins) (i : ℕ) (u : M.SampleVertical) :
    Function.Injective (fun j : Fin t => M.fitOpp first a i u j.val) := by
  intro j k h
  have he := congrArg Prod.fst h
  rw [(M.fitEdge_row _ _ _ _ _).2,(M.fitEdge_row _ _ _ _ _).2] at he
  exact Fin.ext (Int.ofNat_inj.mp (add_left_cancel he))

theorem fitEdge_unique (first : Bool) (a : Origins) (i : ℕ) (u : M.SampleVertical)
    (e : M.Point ℤ) (j : ℕ) (hx : M.lineRow (!first) e = (windowStart first a + i,u))
    (hy : (M.lineRow first e).1 = windowStart (!first) a + j) :
    e = M.fitEdge first a i u j := by
  obtain ⟨h₁,h₂⟩ := M.fitEdge_row first a i u j
  cases first
  · exact M.incidenceRowY_opp_injective (hx.trans h₁.symm) (hy.trans h₂.symm)
  · exact M.incidenceRowX_opp_injective (hx.trans h₁.symm) (hy.trans h₂.symm)

variable [M.AxisLaws]

def fitWeight (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (i : ℕ) (u : M.SampleVertical) (j : ℕ) :=
  M.incidenceLine first (i/t:ℝ) (M.windowVertical first a t ξ (windowStart first a+i,u)) (j/t:ℝ)

theorem fitWeight_inverse (hb : M.IsIncidenceRadius B) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) (i : ℕ) (u : M.SampleVertical) (j : ℕ) :
    M.fitWeight false a t ξ i u j = M.windowEdgeWeight a t ξ j i
      ((M.verticalShift (a.1+j,a.2.1+i)).symm u) :=
  (M.restrictedEdgeWeight_inverse hb a t ξ j i u).symm.trans (M.restrictedEdgeWeight_eq hb _ _ _ _ _ _)

theorem fitOpp_mem (hb : M.IsIncidenceRadius B) (first : Bool) (a : Origins) (ht : 0 < t)
    (ξ : M.CutoffVertical) (i : ℕ) (u : M.SampleVertical) (j : Fin t)
    (hw : M.fitWeight first a t ξ i u j ≠ 0) :
    M.fitOpp first a i u j ∈ M.translatedRows B (!first) a t ξ := by
  rw [M.mem_translatedRows _ _ _ ht,(M.fitEdge_row _ _ _ _ _).2]
  refine ⟨mem_Ico.mpr (by omega),?_⟩
  cases first
  · rw [M.fitWeight_inverse hb] at hw
    simp only [fitOpp,M.fitEdge_inverse,lineRow,Bool.false_eq_true,ite_false,
      M.lineRow_first,Bool.not_false]
    exact M.line_in_cube hb (first := true) hw
  · simp only [fitOpp,fitEdge,physicalLine,ite_true,lineRow,windowStart,Bool.not_true,
      Bool.false_eq_true,ite_false,M.lineRow_second]
    have hh := hb.2 _ _ _ hw
    rw [M.windowVertical_switch]
    exact hh.2.2

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
  {I : Type} [Fintype I]

def fitLineMatrix (B t : ℕ) (a : Origins) (ξ : M.CutoffVertical) (first : Bool)
    (V : Finset M.SampleVertical) (h : I → ℤ × M.IncidenceRow → ℂ) : Matrix (Fin t × V) I ℂ :=
  fun r i =>
    let x := (windowStart first a + r.1.val,r.2.val)
    (Real.sqrt (M.windowRowWeight B t):ℂ) * ((t:ℂ)⁻¹ *
      ∑ j : Fin t, (M.incidenceLine first (r.1.val/t:ℝ) (M.windowVertical first a t ξ x)
        (j.val/t:ℝ):ℂ) * h i (windowStart (!first) a + j.val,x))

def fitLineBlock (B m : ℕ) (a : Origins) (first : Bool)
    (V : Finset M.SampleVertical) (h : I → ℤ × M.IncidenceRow → ℂ) : M.LineBlock I m where
  R := Fin (2^m) × V
  finite := inferInstance
  first := first
  a := a
  row r := (windowStart first a+r.1.val,r.2.val)
  p r := (r.1.val:ℝ)/((2^m:ℕ):ℝ)
  good _ := True
  matrix ξ := M.fitLineMatrix B (2^m) a ξ first V h

variable (B L K : ℕ) (γ : Origins) (first : Bool)
    (V : Finset M.SampleVertical) (h : I → ℕ → ℤ × M.IncidenceRow → ℂ)

def fitLineCost (p : Triple) (ξ : M.CutoffVertical) : ℝ :=
  let t := scale L K p.1
  (t:ℝ)^M.homogeneousDimension * matrixHSsq
    (M.fitLineMatrix B t (grid γ t p) ξ first V (fun i => h i p.1))

theorem fitLineCost_nonneg (p : Triple) (ξ : M.CutoffVertical) :
    0 ≤ M.fitLineCost B L K γ first V h p ξ :=
  mul_nonneg (by positivity) (matrixHSsq_nonneg _)

variable [M.AxisLaws]

theorem fitLineCost_measurable (p : Triple) :
    letI := M.finiteIndex
    Measurable (M.fitLineCost B L K γ true V h p) := by
  let _ := M.finiteIndex
  let t := scale L K p.1
  let a := grid γ t p
  have hm (x : M.IncidenceRow) (b c : ℝ) :
      Measurable (fun ξ => M.incidenceLine true b (M.windowVertical true a t ξ x) c) :=
    M.incidenceCutoff_measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk (M.windowVertical_measure true a t x).measurable))
  unfold fitLineCost matrixHSsq fitLineMatrix
  dsimp only
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun r _ =>
    Finset.measurable_fun_sum _ fun i _ => Measurable.pow_const (Measurable.norm ?_) _)
  exact measurable_const.mul (measurable_const.mul (Finset.measurable_fun_sum _
    fun j _ => (Complex.continuous_ofReal.measurable.comp (hm _ _ _)).mul measurable_const))

set_option maxHeartbeats 1500000 in
theorem fitLineCost_bound :
    letI := M.finiteIndex
    ∃ C ≥ (0:ℝ), ∀ {B : ℕ}, M.IsIncidenceRadius B → ∀ {L ℓ K : ℕ}, L = 2^ℓ → 0 < ℓ →
    ∀ (γ : Origins) (q : ℕ → ℤ) (R : Finset Triple), (∀ p ∈ R, p.1 ≤ K) →
      (∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1) →
    ∀ {I : Type} [Fintype I] (first : Bool) (V : Finset M.SampleVertical)
      (h : I → ℕ → ℤ × M.IncidenceRow → ℂ) {H U W : ℝ},
    0 ≤ H → 0 ≤ U → 0 ≤ W → (∀ i, FitGrid.Bounded (h i) (K+1) H U W) →
      fittedTotal volume R (M.fitLineCost B L K γ first V h) ≤
        ENNReal.ofReal (C*(Fintype.card I*(2*U+2*(U+2*H*W)))) := by
  let _ := M.finiteIndex
  obtain ⟨C,hC,hc⟩ := M.aligned_line_bound
  refine ⟨C,hC,?_⟩
  intro B hB L ℓ K hL hℓ γ q R hR hq J _ first V h H U W hH hU hW hh
  let m := markDepth ℓ K
  have hm : StrictAntiOn m ↑(range (K+1)) := by
    intro j hj k hk hjk
    have h := mem_range.mp hk
    exact Nat.mul_lt_mul_of_pos_left (show K+1-k < K+1-j by omega) hℓ
  have hm₀ (k : ℕ) : m k ≤ m 0 := Nat.mul_le_mul_left ℓ (Nat.sub_le_sub_left (Nat.zero_le k) _)
  let S (k : ℕ) := R.filter (fun p => p.1 = k)
  let t (k : ℕ) := 2^m k
  let F (k : ℕ) (p : S k) :=
    M.fitLineBlock B (m k) (grid γ (t k) p.val) first V (fun i => h i k)
  let slot (k : ℕ) (u : Σ p, (F k p).R) :=
    let a := grid γ (t k) u.1.val
    ((if first then u.1.val.2.2.1 else u.1.val.2.1),
      windowStart first a + u.2.1.val,u.2.2.val)
  have hi (k : ℕ) : Function.Injective (slot k) :=
    M.line_slot_injective (t := t k) (by unfold t; positivity) first γ (S k)
      (k := k) (q := q k) (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp => (hq p (mem_filter.mp hp).1).trans (congrArg q (mem_filter.mp hp).2)) (fun _ => V)
  have hr (k) (_ : k ∈ range (K+1)) (a) :
      (F k a).Represents B (fun i r j =>
        h i k (FitGrid.point (windowStart (!first) γ) (m k) (slot k ⟨a,r⟩) j)) := by
    intro ξ _ r i
    cases first <;> rfl
  refine le_trans (le_of_eq ?_) (hc hB hm hm₀ (windowStart (!first) γ)
    (fun k => ↥(S k)) F slot hi h hH hU hW hh hr)
  have hs : fittedTotal volume R (M.fitLineCost B L K γ first V h) =
      ∑ k ∈ range (K+1), ∑ p ∈ S k, ∫⁻ ξ, ENNReal.ofReal (M.fitLineCost B L K γ first V h p ξ) := by
    simp only [S,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (hR p hp)))]
  rw [hs]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_subtype (S k) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun p _ => ?_
  have he := (mem_filter.mp p.property).2
  have ht : scale L K k = 2^m k := (markDepth_scale hL K k).symm
  let c (s l : ℕ) (a : Origins) := ∫⁻ ξ, ENNReal.ofReal ((s:ℝ)^M.homogeneousDimension *
    matrixHSsq (M.fitLineMatrix B s a ξ first V (fun i => h i l)))
  change c (scale L K p.val.1) p.val.1 (grid γ (scale L K p.val.1) p.val) = _
  rw [he,ht]
  unfold LineBlock.integral
  apply lintegral_congr
  intro ξ
  rw [LineBlock.cost,ite_eq_left (show (F k p).good ξ from trivial)]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d B t r Q : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

local instance fitFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def gridCharacter (Q : ℕ) (i : M.IncidenceLabel Q) (x : M.IncidenceRow) :=
  retainedCharacter M.latticeRowSplit.symm i x

theorem gridCharacter_norm (i : M.IncidenceLabel Q) (x : M.IncidenceRow) :
    ‖M.gridCharacter Q i x‖ = 1 := norm_finiteCoordinateCharacter _ _

theorem fitWhole_apply (A : M.BandList) (first : Bool) (a : Origins)
    (ξ : M.CutoffVertical) (x : M.translatedRows B first a t ξ) (i : M.GridLabel r Q) :
    M.gridWhole r Q A first _ x i =
      (Real.sqrt (M.windowRowWeight B t):ℂ) *
        (M.gridFactor r A first i.1 x.val * M.gridCharacter Q i.2 x.val) := by
  let X := M.translatedRows B first a t ξ
  let f := M.gridColumns r Q A first X
  have he := congrArg (fun T : EuclideanSpace ℂ (M.GridLabel r Q) →L[ℂ] EuclideanSpace ℂ X =>
    T (EuclideanSpace.single i 1) x) (matrixRep_eq (wholeDesign f))
  change (∑ j, M.gridWhole r Q A first X x j * (EuclideanSpace.single i (1:ℂ)) j) = _ at he
  rw [wholeDesign_apply,sum_eq_single i,sum_eq_single i] at he
  · simp only [PiLp.single_apply,ite_true,mul_one] at he
    rw [show (Fintype.card X:ℝ) = M.incidenceCubeMass B * (t:ℝ)^M.rowDimension by
      rw [Fintype.card_coe]; exact M.translatedRows_card _ _ _ _ _] at he
    exact he
  · intro j _ hj
    simp [hj]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def fitMiddle (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (X Y : Finset M.IncidenceRow) : Matrix X Y ℂ :=
  if first then M.gridMiddle a t ξ R X Y else (M.gridMiddle a t ξ R Y X)ᴴ

theorem fitMiddle_slot (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (X Y : Finset M.IncidenceRow) (x : X) (y : Y) (e : M.Point ℤ)
    (hx : M.lineRow (!first) e = x.val) (hy : M.lineRow first e = y.val) :
    M.fitMiddle first a t ξ R X Y x y =
      if first then M.gridEdge a t ξ R e / (t:ℂ) else star (M.gridEdge a t ξ R e / (t:ℂ)) := by
  cases first
  · exact congrArg star (M.gridMiddle_slot a t ξ R Y X y x e hy hx)
  · exact M.gridMiddle_slot a t ξ R X Y x y e hx hy

theorem fitMiddle_support (first : Bool) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (X Y : Finset M.IncidenceRow) (x : X) (y : Y)
    (h : M.fitMiddle first a t ξ R X Y x y ≠ 0) :
    ∃ e, M.lineRow (!first) e = x.val ∧ M.lineRow first e = y.val := by
  by_contra hn
  apply h
  cases first
  · change star (M.gridMiddle a t ξ R Y X y x) = 0
    rw [M.gridMiddle_zero _ _ _ _ _ _ _ _ (by
      rintro ⟨e,h₁,h₂⟩
      exact hn ⟨e,h₂,h₁⟩),star_zero]
  · exact M.gridMiddle_zero _ _ _ _ _ _ _ _ hn

variable [M.AxisLaws]

theorem gridEdge_fitEdge (hb : M.IsIncidenceRadius B) (first : Bool) (a : Origins) (t : ℕ)
    (ξ : M.CutoffVertical) (R : M.TestEntry) (i : ℕ) (u : M.SampleVertical) (j : ℕ) :
    M.gridEdge a t ξ R (M.fitEdge first a i u j) =
      (M.fitWeight first a t ξ i u j:ℂ) * M.chartTest R (M.fitEdge first a i u j) := by
  have hh (x y : ℕ) (v : M.SampleVertical) :
      M.gridEdge a t ξ R (M.rowYX ((a.1+x,a.2.1+y),v)) =
        (M.windowEdgeWeight a t ξ x y v:ℂ) * M.chartTest R (M.rowYX ((a.1+x,a.2.1+y),v)) := by
    rw [gridEdge,bandCutoff,M.lineRow_first,M.lineRow_second]
    simp only [add_sub_cancel_left,Int.cast_natCast]
    rfl
  cases first
  · rw [M.fitEdge_inverse,M.fitWeight_inverse hb,hh]
  · exact hh i j u

def FitMatch (B : ℕ) (a : Origins) (t : ℕ) (ξ : M.CutoffVertical) (R : M.TestEntry)
    (D : M.Point ℤ → M.BandList) (A : M.BandList) : Prop :=
  ∀ e, M.incidenceRowX e ∈ M.translatedRows B true a t ξ →
    M.incidenceRowY e ∈ M.translatedRows B false a t ξ →
    M.gridEdge a t ξ 1 e ≠ 0 → D e = A ∧ M.chartTest R e = M.bandKernel D e

theorem fit_match_at (hb : M.IsIncidenceRadius B) (first : Bool)
    {a : Origins} {ξ : M.CutoffVertical} {R : M.TestEntry} {D : M.Point ℤ → M.BandList}
    {A : M.BandList} (h : M.FitMatch B a t ξ R D A) (i : Fin t) (u : M.SampleVertical) (j : Fin t)
    (hx : (windowStart first a + i.val,u) ∈ M.translatedRows B first a t ξ)
    (hy : M.fitOpp first a i u j ∈ M.translatedRows B (!first) a t ξ)
    (hw : M.fitWeight first a t ξ i u j ≠ 0) :
    let e := M.fitEdge first a i u j
    D e = A ∧ M.chartTest R e = M.bandKernel D e := by
  intro e
  have he : M.gridEdge a t ξ 1 e ≠ 0 := by
    rw [M.gridEdge_fitEdge hb]
    change (M.fitWeight first a t ξ i u j:ℂ) * 1 ≠ 0
    simpa using hw
  rw [← (M.fitEdge_row first a i u j).1] at hx
  cases first
  · exact h e hy hx he
  · exact h e hx hy he

def fitInput (first : Bool) (r Q : ℕ) (D : M.Point ℤ → M.BandList)
    (z : M.GridLabel r Q) (p : ℤ × M.IncidenceRow) :=
  M.lineField first z.1 (M.gridCharacter Q z.2) D (M.physicalLine first p)

theorem fitLine_component (hb : M.IsIncidenceRadius B) (first : Bool)
    {a : Origins} {ξ : M.CutoffVertical} {R : M.TestEntry} {D : M.Point ℤ → M.BandList}
    {A : M.BandList} (h : M.FitMatch B a t ξ R D A) (i : Fin t) (u : M.SampleVertical) (j : Fin t)
    (x : M.translatedRows B first a t ξ) (y : M.translatedRows B (!first) a t ξ)
    (hx : (windowStart first a + i.val,u) = x.val)
    (hy : M.fitOpp first a i u j = y.val) (z : M.GridLabel r Q) :
    M.fitMiddle first a t ξ R _ _ x y * M.gridWhole r Q A (!first) _ y z =
      (Real.sqrt (M.windowRowWeight B t):ℂ) * ((t:ℂ)⁻¹ *
        ((M.fitWeight first a t ξ i u j:ℂ) *
         M.fitInput first r Q D z (windowStart (!first) a+j.val,windowStart first a+i.val,u))) := by
  let e := M.fitEdge first a i u j
  have hx' : M.lineRow (!first) e = x.val := (M.fitEdge_row _ _ _ _ _).1.trans hx
  rw [M.fitMiddle_slot first a t ξ R _ _ x y e hx' hy,M.fitWhole_apply]
  unfold e
  rw [M.gridEdge_fitEdge hb]
  by_cases hw : M.fitWeight first a t ξ i u j = 0
  · simp [hw]
  obtain ⟨h₁,h₂⟩ := M.fit_match_at hb first h i u j (hx.symm ▸ x.property)
    (hy.symm ▸ y.property) hw
  rw [h₂,← h₁,← hy]
  change _ = _ * (_ * (_ * M.lineField first z.1 (M.gridCharacter Q z.2) D (M.fitEdge first a i u j)))
  cases first <;> simp only [Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
    gridFactor,fitOpp,lineField,lineRow,star_div₀,star_mul,star_natCast,
    show ∀ x : ℝ, star (x:ℂ) = (x:ℂ) from Complex.conj_ofReal] <;> ring

set_option maxHeartbeats 1300000 in
theorem fitLine_product (hb : M.IsIncidenceRadius B) (first : Bool)
    {a : Origins} {ξ : M.CutoffVertical} {R : M.TestEntry} {D : M.Point ℤ → M.BandList}
    {A : M.BandList} (ht : 0 < t) (h : M.FitMatch B a t ξ R D A)
    (x : M.translatedRows B first a t ξ) (i : Fin t) (hx : x.val.1 = windowStart first a + i.val)
    (z : M.GridLabel r Q) :
    (M.fitMiddle first a t ξ R (M.translatedRows B first a t ξ)
      (M.translatedRows B (!first) a t ξ) *
      M.gridWhole r Q A (!first) (M.translatedRows B (!first) a t ξ)) x z =
      (Real.sqrt (M.windowRowWeight B t):ℂ) * ((t:ℂ)⁻¹ *
        ∑ j : Fin t, (M.fitWeight first a t ξ i x.val.2 j:ℂ) *
          M.fitInput first r Q D z
            (windowStart (!first) a+j.val,windowStart first a+i.val,x.val.2)) := by
  rw [Matrix.mul_apply,mul_sum,mul_sum]
  refine fitIndexSum _ _ (M.fitOpp_injective first a i x.val.2) _ _ ?_ ?_ ?_
  · intro y hy
    obtain ⟨e,he,hf⟩ := M.fitMiddle_support _ _ _ _ _ _ _ _ _ (left_ne_zero_of_mul hy)
    obtain ⟨j,hj⟩ := M.fitLine_row ht y
    have hx' : M.lineRow (!first) e = (windowStart first a+i.val,x.val.2) :=
      he.trans (Prod.ext hx rfl)
    have heq := M.fitEdge_unique first a i x.val.2 e j hx' ((congrArg Prod.fst hf).trans hj)
    exact ⟨j,(congrArg (M.lineRow first) heq.symm).trans hf⟩
  · intro j hj
    exact M.fitOpp_mem hb _ _ ht _ _ _ _ (fun hw => hj (by simp [hw]))
  · exact fun j y hy => M.fitLine_component hb first h i _ j x y (Prod.ext hx.symm rfl) hy z

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

theorem fitIndexBound {X Y : Type} [Fintype X] (S : Finset Y) (q : X → Y)
    (hq : Function.Injective q) (f : S → ℝ) (g : X → ℝ)
    (hf : ∀ y, f y ≠ 0 → ∃ x, q x = y.val) (hg : ∀ x, 0 ≤ g x)
    (he : ∀ x y, q x = y.val → f y = g x) :
    ∑ y, f y ≤ ∑ x, g x := by
  calc
    _ = ∑ y : S, ∑ x, if q x = y.val then g x else 0 := by
      refine sum_congr rfl fun y _ => ?_
      by_cases h : ∃ x, q x = y.val
      · obtain ⟨x,hx⟩ := h
        rw [sum_eq_single x,ite_eq_left hx,he x y hx]
        · intro i _ hi
          exact ite_eq_right (fun h => hi (hq (h.trans hx.symm)))
        · simp
      · rw [sum_eq_zero fun x _ => ite_eq_right (fun h' => h ⟨x,h'⟩)]
        exact of_not_not (fun hy => h (hf y hy))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      by_cases h : q x ∈ S
      · rw [sum_eq_single (⟨q x,h⟩ : S),ite_eq_left rfl]
        · intro y _ hy
          exact ite_eq_right (fun he => hy (Subtype.ext he.symm))
        · simp
      · rw [sum_eq_zero fun y _ => ite_eq_right (fun he : q x = y.val => h (he.symm ▸ y.property))]
        exact hg x

namespace GradedModel

variable {d B t : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

local instance fitHSFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 1200000 in
theorem fitLine_hs (hb : M.IsIncidenceRadius B) (first : Bool)
    {a : Origins} {ξ : M.CutoffVertical} {R : M.TestEntry} {D : M.Point ℤ → M.BandList}
    {A : M.BandList} (ht : 0 < t) (h : M.FitMatch B a t ξ R D A)
    (V : Finset M.SampleVertical) (hv : ∀ e, (M.lineRow (!first) e).2 ∉ V → D e = [])
    (r Q : ℕ) :
    matrixHSsq (M.fitMiddle first a t ξ R (M.translatedRows B first a t ξ)
      (M.translatedRows B (!first) a t ξ) *
      M.gridWhole r Q A (!first) (M.translatedRows B (!first) a t ξ)) ≤
    matrixHSsq (M.fitLineMatrix B t a ξ first V (M.fitInput first r Q D)) := by
  let q (p : Fin t × V) : M.IncidenceRow := (windowStart first a + p.1.val,p.2.val)
  have hq : Function.Injective q := by
    intro p j he
    simp only [q,Prod.mk.injEq,add_right_inj,Int.natCast_inj] at he
    exact Prod.ext (Fin.ext he.1) (Subtype.ext he.2)
  unfold matrixHSsq
  refine fitIndexBound _ q hq _ _ ?_ (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
  · intro y hy
    obtain ⟨i,hi⟩ := M.fitLine_row ht y
    by_cases he : y.val.2 ∈ V
    · exact ⟨(i,⟨_,he⟩),Prod.ext hi.symm rfl⟩
    exfalso
    apply hy
    refine sum_eq_zero fun z _ => ?_
    have hz (j : Fin t) : M.fitInput first r Q D z
        (windowStart (!first) a+j.val,windowStart first a+i.val,y.val.2) = 0 := by
      let e := M.fitEdge first a i y.val.2 j
      have he' : D e = [] := hv _ (by rw [(M.fitEdge_row _ _ _ _ _).1]; exact he)
      change M.lineField first z.1 _ D e = 0
      simp [lineField,bandKernel,he']
    rw [M.fitLine_product hb first ht h y i hi]
    simp [hz]
  · intro p y he
    refine sum_congr rfl fun z _ => ?_
    rw [M.fitLine_product hb first ht h y p.1 (congrArg Prod.fst he.symm),
      show y.val.2 = p.2.val from congrArg Prod.snd he.symm]
    rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d B t r Q : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

local instance fitCostFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

namespace ListResult

variable {M} {ℓ K N : ℕ} {H : ℕ → M.TestEntry} {A b A' b' : ℝ}
    (W : M.ListResult ℓ K N H A b) (V : M.ListResult ℓ K N H A' b')

def fitVertical (first : Bool) : Finset M.SampleVertical :=
  (W.U ∪ V.U).image fun e => (M.lineRow (!first) e).2

omit [M.AxisLaws] in
theorem fitVertical_outside (k : ℕ) (first : Bool) (e : M.Point ℤ)
    (he : (M.lineRow (!first) e).2 ∉ W.fitVertical V first) :
    W.difference V k e = [] := by
  have hn : e ∉ W.U ∪ V.U := fun h => he (mem_image_of_mem _ h)
  rw [mem_union,not_or] at hn
  rw [difference,W.outside k e hn.1,V.outside k e hn.2]
  rfl

def fitTest (k : ℕ) := W.C (k+1) - V.C (k+1)

def fitFields (first : Bool) (r Q : ℕ) (z : M.GridLabel r Q) (k : ℕ) :=
  M.fitInput first r Q (W.difference V k) z

def fitBound (B L r Q : ℕ) (γ : Origins) (first : Bool) :=
  M.fitLineCost B L K γ first (W.fitVertical V first) (W.fitFields V first r Q)

theorem fitMatch_of_common {a : Origins} {ξ : M.CutoffVertical} {k : ℕ} {D : M.BandList}
    (ht : 0 < t)
    (h : ∀ i j : Fin t, ∀ u, M.windowEdgeWeight a t ξ i j u ≠ 0 →
      let e := M.rowYX ((a.1+i.val,a.2.1+j.val),u)
      W.difference V (k+1) e = D ∧ W.difference V k e = D) :
    M.FitMatch B a t ξ (W.fitTest V k) (W.difference V k) D := by
  intro e hx hy hg
  obtain ⟨i,hi⟩ := M.fitLine_row ht ⟨_,hx⟩
  obtain ⟨j,hj⟩ := M.fitLine_row ht ⟨_,hy⟩
  let u := (M.incidenceRowX e).2
  have he := M.fitEdge_unique true a i u e j (Prod.ext hi rfl) hj
  have hw : M.windowEdgeWeight a t ξ i j u ≠ 0 := by
    have he' : e = M.rowYX ((a.1+i.val,a.2.1+j.val),u) := he
    rw [he',gridEdge,bandCutoff,M.lineRow_first,M.lineRow_second] at hg
    simp only [add_sub_cancel_left,Int.cast_natCast] at hg
    exact fun hz => hg (by
      change (M.windowEdgeWeight a t ξ i j u:ℂ) * _ = 0
      rw [hz,Complex.ofReal_zero,zero_mul])
  have hh : W.difference V (k+1) e = D ∧ W.difference V k e = D := by
    rw [he]
    exact h i j u hw
  refine ⟨hh.2,?_⟩
  rw [fitTest,← W.difference_value V]
  change _ = reportedValue (W.difference V k e) _ _
  rw [hh.1,hh.2]

omit [M.AxisLaws] in
theorem fitFields_bound (hℓ : 0 < ℓ) (hr : b+b' ≤ r) (first : Bool) (z : M.GridLabel r Q) :
    FitGrid.Bounded (W.fitFields V first r Q z) (K+1) r
      (lineBudget r (b+b')*M.bandVolume N) (lineBudget r (b+b')*M.bandVolume N) :=
  W.lineInput_bound V first z.1 (M.gridCharacter Q z.2) (M.gridCharacter_norm z.2) hℓ hr

end ListResult

namespace GridSelection

variable {M} {ℓ L K N : ℕ} {γ : Origins} {H : ℕ → M.TestEntry} {A b A' b' : ℝ}
  (G : M.GridSelection L K r γ) (W : M.ListResult ℓ K N H A b) (V : M.ListResult ℓ K N H A' b')

def Agrees (R : Finset Triple) : Prop :=
  ∀ p ∈ R, ∀ ξ, G.good p ξ →
    let t := scale L K p.1
    let a := grid γ t p
    ∀ i j : Fin t, ∀ u, M.windowEdgeWeight a t ξ i j u ≠ 0 →
      let e := M.rowYX ((a.1+i.val,a.2.1+j.val),u)
      W.difference V (p.1+1) e = G.A p ξ ∧ W.difference V p.1 e = G.A p ξ

theorem line_cost (hb : M.IsIncidenceRadius B) (hl : 2 ≤ L) {R : Finset Triple}
    (ha : G.Agrees W V R) (Q : ℕ) (p : Triple) (hp : p ∈ R) (ξ : M.CutoffVertical) :
    M.fitLeftCost (G.fit B Q (W.fitTest V)) p ξ ≤ W.fitBound V B L r Q γ false p ξ ∧
    M.fitRightCost (G.fit B Q (W.fitTest V)) p ξ ≤ W.fitBound V B L r Q γ true p ξ := by
  have ht := truncationScale_pos hl K p.1
  by_cases hg : G.good p ξ
  · have hh := W.fitMatch_of_common V (B := B) ht (ha p hp ξ hg)
    have hc (first : Bool) := mul_le_mul_of_nonneg_left (M.fitLine_hs hb first ht hh
      (W.fitVertical V first) (W.fitVertical_outside V p.1 first) r Q)
      (M.fittedMass_nonneg (L := L) (K := K) p)
    simp only [fitLeftCost,fitRightCost,FittedTest.leftCost,FittedTest.rightCost,fit,hg,ite_true]
    exact ⟨hc false,hc true⟩
  · simp only [fitLeftCost,fitRightCost,FittedTest.leftCost,FittedTest.rightCost,fit,hg,ite_false]
    exact ⟨M.fitLineCost_nonneg _ _ _ _ _ _ _ _ _,M.fitLineCost_nonneg _ _ _ _ _ _ _ _ _⟩

end GridSelection
end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d B L K N r ℓ : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance fitAgreeFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem GridSelection.agrees_rows {H : ℕ → M.TestEntry} {A b A' b' : ℝ} {γ : Origins} {R : Finset Triple}
    (G : M.GridSelection L K r γ) (W : M.ListResult ℓ K N H A b) (V : M.ListResult ℓ K N H A' b')
    (hL : 2 ≤ L) (h : G.Agrees W V R) (p : Triple) (hp : p ∈ R)
    (ξ : M.CutoffVertical) (hg : G.good p ξ) :
    let t := scale L K p.1
    let a := grid γ t p
    M.gridAgrees a t ξ (W.fitTest V p.1) (G.A p ξ)
      (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ) := by
  intro t a x y he hne
  let e := M.rowYX ((x.val.1,y.val.1),x.val.2)
  have hx : M.incidenceRowX e = x.val := M.lineRow_first _ _ _
  have hy : M.incidenceRowY e = y.val := (M.lineRow_second _ _ _).trans (Prod.ext rfl he)
  have hn : M.gridEdge a t ξ 1 e ≠ 0 := by
    rw [gridEdge,bandCutoff,hx,hy]
    change (_:ℂ)*1 ≠ 0
    rw [mul_one]
    exact Complex.ofReal_ne_zero.mpr hne
  have hm := W.fitMatch_of_common V (B := B) (truncationScale_pos hL K p.1) (h p hp ξ hg)
  obtain ⟨h₁,h₂⟩ := hm e (hx.symm ▸ x.property) (hy.symm ▸ y.property) hn
  change M.chartTest _ e = _
  rw [h₂,bandKernel,h₁,hx,hy]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

theorem relabelRows_right {X Y Z : Type} [DecidableEq Z] [Fintype Z] (e : Y ≃ Z)
    (P : Matrix X Z ℂ) (x : X) (y : Y) :
    (P * relabelRows e) x y = P x (e y) := by
  simp only [Matrix.mul_apply,relabelRows_apply,mul_ite,mul_one,mul_zero,sum_ite_eq,
    mem_univ,ite_true]

namespace GradedModel

variable {d t B L K : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]
local instance fitLiftFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 800000 in
theorem window_matrix_lift (hL : 2 ≤ L) (K : ℕ) (γ : Origins) (h : Triple)
    (first : Bool) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical)
    (hc : M.rowComplete B first (grid γ (scale L K h.1) h) (scale L K h.1) ξ V)
    (F : M.EntryKernel) :
    let t := scale L K h.1
    let a := grid γ t h
    let X := M.translatedRows B first a t ξ
    let Z := shiftedTestColumn L K γ.2.2 h.1 h.2.2.2
    let U := gridLift (rowRelabel (truncationScale_pos hL K h.1) hc)
    let W := relabelRows (columnRelabel L K γ h)
    M.windowMatrix first B a t ξ (M.fromEntry F) V = U * rowOperator X Z X.card F * W := by
  intro t a X Z U W
  have ht : 0 < t := truncationScale_pos hL K h.1
  let e := rowRelabel ht hc
  let f := columnRelabel L K γ h
  have hw : M.windowRowWeight B t = (X.card:ℝ)⁻¹ := by
    change _ = ((M.translatedRows B first a t ξ).card:ℝ)⁻¹
    rw [windowRowWeight,M.translatedRows_card]
  have hz : Z.card = t := by
    unfold Z
    rw [shiftedTestColumn,card_map,tileInterval_card]
  have he (x : Fin t × V) (j : Fin t) :
      M.windowKernelMatrix first B a t ξ (M.fromEntry F) V x j =
        if x ∈ Set.range e then F (M.physicalWindowRows first a t V x,(f j).val) else 0 := by
    exact if_congr (rowRelabel_mem ht hc x).symm rfl rfl
  rw [Matrix.mul_assoc]
  refine gridLift_transfer e _ _ ?_ ?_
  · intro x j
    unfold W
    rw [relabelRows_right]
    have hr : M.physicalWindowRows first a t V (e x) = x.val := rowRelabel_apply ht hc x
    have hs : e x ∈ Set.range e := ⟨x,rfl⟩
    simp only [windowMatrix,weightedKernelMatrix,hw,he,ite_eq_left hs,
      hr,rowOperator,hz,entryMatrix,Matrix.of_apply]
    rfl
  · intro x hx j
    simp only [windowMatrix,weightedKernelMatrix,he,ite_eq_right hx,mul_zero,zero_mul]

def fullSlot (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (x y : M.IncidenceRow) : ℂ :=
  let e := M.rowYX ((x.1,y.1),x.2)
  if (M.incidenceRowY e).2 = y.2 then M.gridEdge a t ξ R e / (t:ℂ) else 0

private theorem window_entries_slot (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (R : M.TestEntry) (V : Finset M.SampleVertical)
    (i : Fin t × V) (j : Fin t × M.geometry.incidenceOutputWindow V t a) :
    M.windowEntries a t ξ (M.fromTest R) V i j =
      M.fullSlot a t ξ R (M.physicalWindowRows true a t V i)
        (M.physicalWindowRows false a t (M.geometry.incidenceOutputWindow V t a) j) := by
  let e := M.windowSample a i.1 j.1 i.2.val
  change _ = if (M.incidenceRowY e).2 = j.2.val then M.residualEdge a t ξ R e / (t:ℂ) else 0
  simp only [windowEntries,finiteIncidenceEntries,e,M.residualEdge_apply,
    (M.windowSample_rows a i.1 j.1 i.2.val).2,Complex.ofReal_natCast]
  exact if_congr Subtype.ext_iff rfl rfl

variable [M.AxisLaws]

set_option maxHeartbeats 850000 in
theorem window_entries_lift (hB : M.IsIncidenceRadius B) (a : Origins)
    (ht : 0 < t) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical)
    (hx : M.rowComplete B true a t ξ V)
    (hy : M.rowComplete B false a t ξ (M.geometry.incidenceOutputWindow V t a))
    (R : M.TestEntry) :
    let X := M.translatedRows B true a t ξ
    let Y := M.translatedRows B false a t ξ
    M.windowEntries a t ξ (M.fromTest R) V =
      gridLift (rowRelabel ht hx) * M.gridMiddle a t ξ R X Y * (gridLift (rowRelabel ht hy))ᴴ := by
  intro X Y
  refine gridLift_both _ _ _ _ ?_ ?_
  · intro x y
    rw [M.window_entries_slot,rowRelabel_apply,rowRelabel_apply]
    rfl
  intro i j hn
  have he : M.geometry.incidenceWindowMap V t a i.1 j.1 i.2 = j.2 := by
    by_contra h
    exact hn (by simp only [windowEntries,finiteIncidenceEntries,ite_eq_right h])
  have hw : M.windowEdgeWeight a t ξ i.1 j.1 i.2.val ≠ 0 := by
    intro hw
    exact hn (by simp [windowEntries,finiteIncidenceEntries,hw])
  obtain ⟨h₁,h₂⟩ := hB.2 _ _ _ hw
  have hs := h₂.2
  rw [← M.windowVertical_switch a t ξ i.1 j.1 i.2.val] at hs
  rw [rowRelabel_mem,rowRelabel_mem]
  refine ⟨h₁.2,?_⟩
  change M.windowVertical false a t ξ (a.2.1+j.1.val,j.2.val) ∈ M.incidenceCube B
  rw [← he]
  exact hs

omit [M.AxisLaws] in
theorem gridMiddle_window_norm (a : Origins)
    (ht : 0 < t) (ξ : M.CutoffVertical) (V : Finset M.SampleVertical)
    (hx : M.rowComplete B true a t ξ V)
    (hy : M.rowComplete B false a t ξ (M.geometry.incidenceOutputWindow V t a))
    (R : M.TestEntry) :
    ‖M.gridMiddle a t ξ R (M.translatedRows B true a t ξ)
      (M.translatedRows B false a t ξ)‖ ≤ ‖M.windowEntries a t ξ (M.fromTest R) V‖ := by
  let e := rowRelabel ht hx
  let f := rowRelabel ht hy
  let Q := M.windowEntries a t ξ (M.fromTest R) V
  refine le_trans (le_of_eq ?_) (sampleCut_norm Q e f)
  apply congrArg norm
  ext i j
  unfold Q
  rw [Matrix.submatrix_apply,M.window_entries_slot]
  unfold e f
  rw [rowRelabel_apply,rowRelabel_apply]
  rfl

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel
variable {d B t j r : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridApproxIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 600000 in
theorem gridWindow_approximation (hB : M.IsIncidenceRadius B) (H : M.GridAccuracy B) :
    ∃ C ≥ (0:ℝ), ∀ {t r j : ℕ} (a : Origins), (∃ s : ℕ, t = 2^s) →
    ∀ (ξ : M.CutoffVertical) (R : M.TestEntry) (V : Finset M.SampleVertical)
      {A : M.BandList}, bandListBound r A →
    let W := M.geometry.incidenceOutputWindow V t a
    let X := M.translatedRows B true a t ξ
    let Y := M.translatedRows B false a t ξ
    M.rowComplete B true a t ξ V → M.rowComplete B false a t ξ W →
    M.gridAgrees a t ξ R A X Y → ResolutionAllowed H.C H.p t j →
    ‖M.windowEntries a t ξ (M.fromTest R) V -
      M.paddedModel r B H.b j A a t ξ V W X Y‖ ≤ r*C*resolutionDecay H.δ j := by
  obtain ⟨D,hd,h⟩ := M.gridMiddle_bound
  refine ⟨max D H.E,hd.trans (le_max_left _ _),?_⟩
  intro t r j a ht ξ R V A hA W X Y hx hy ha hj
  have ht' : 0 < t := by obtain ⟨s,rfl⟩ := ht; positivity
  let e := rowRelabel ht' hx
  let f := rowRelabel ht' hy
  let T := M.gridMiddle a t ξ R X Y
  rw [M.window_entries_lift hB a ht' ξ V hx hy,paddedModel]
  split
  · rename_i h0
    subst j
    rw [sub_zero,resolutionDecay,pow_zero,Real.one_rpow,mul_one]
    exact (gridLift_sandwich e f T).trans ((h a ht' ξ R hA ha).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
  · rename_i h0
    rw [M.gridPad_eq ht' hx,M.gridPad_eq ht' hy]
    let S := M.gridModel r (2^j) B ((2^j)^H.b) (by positivity) A a t ξ X Y
    exact (gridLift_difference e f T S).trans ((M.gridMiddle_error hB H a ht ξ R hA ha
      (Nat.pos_of_ne_zero h0) hj).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
        (resolutionDecay_pos _ _).le))

theorem grid_padded_approximation (hB : M.IsIncidenceRadius B) (H : M.GridAccuracy B) :
    ∃ C ≥ (0:ℝ), ∀ {L ℓ K N : ℕ} {n : BandLevel} {r : ℕ}, L = 2^ℓ → ∀ D : M.IncidenceGrid L K,
    ∀ {X Y Q Q' : ℝ} (U : M.ListResult ℓ K N D.H X Q) (V : M.ListResult ℓ K N D.H Y Q'),
    D.C (n.i+1) = U.C → D.C n.i = V.C →
    ∀ G : M.GridSelection L K r D.γ, G.Agrees U V D.R →
      (∀ h ∈ D.R, ∀ ξ, G.good h ξ → (D.levelFamily n).paddedComplete B h ξ) →
    ∀ k u, (((D.levelFamily n).paddedDesign G B H.b u).chart B k).Approximates H.C (r*C) H.δ H.p := by
  obtain ⟨C,hc,hw⟩ := M.gridWindow_approximation hB H
  refine ⟨C,hc,?_⟩
  intro L ℓ K N n r hl D X Y Q Q' U V hu hv G hg hcomp k u h hh ξ hgood j hj
  obtain ⟨hh',hk⟩ := mem_filter.mp (show h ∈ (D.levelFamily n).tests k from hh)
  subst k
  let t := scale L K h.1
  let a := grid D.γ t h
  obtain ⟨hx,hy⟩ := hcomp h hh' ξ hgood
  have hR : D.C (n.i+1) (h.1+1) - D.C n.i (h.1+1) = U.fitTest V h.1 := by rw [hu,hv]; rfl
  have he : (D.levelFamily n).H h.1 = M.fromTest (U.fitTest V h.1) := by
    rw [← hR]
    rfl
  have ha := G.agrees_rows (B := B) U V D.hL hg h hh' ξ hgood
  have hT : (D.levelFamily n).T h.1 h ξ = M.windowEntries a t ξ (M.fromTest (U.fitTest V h.1)) D.V := by
    rw [← he]
    rfl
  refine le_trans (le_of_eq (congrArg (fun T => ‖T -
    ((D.levelFamily n).paddedDesign G B H.b u).model h.1 h ξ j‖) hT)) ?_
  exact hw a ⟨_,(markDepth_scale hl K h.1).symm⟩ ξ _ _ (G.bound h ξ) hx hy ha hj

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
  (D : M.IncidenceGrid L K)

/-- Include every requested first row and a preimage of each requested second row
at the first horizontal point of every chart. -/
def extend (W : Finset M.IncidenceRow) : M.IncidenceGrid L K :=
  {D with V := D.V ∪ W.image Prod.snd ∪ (D.R ×ˢ W).image (fun p =>
    (M.verticalShift ((grid D.γ (scale L K p.1.1) p.1).1,p.2.1)).symm p.2.2)}

theorem extend_subset (W : Finset M.IncidenceRow) : D.V ⊆ (D.extend W).V :=
  fun _ hu => mem_union_left _ (mem_union_left _ hu)

set_option maxHeartbeats 850000 in
theorem extend_second (W : Finset M.IncidenceRow) (h : Triple) (hh : h ∈ D.R) :
    let t := scale L K h.1
    let a := grid D.γ t h
    ∀ y ∈ W, y.1-windowStart false a ∈ Ico (0:ℤ) t →
      y.2 ∈ M.geometry.incidenceOutputWindow (D.extend W).V t a := by
  intro t a y hy hpos
  have ht : 0 < t := truncationScale_pos D.hL K h.1
  change y.1-a.2.1 ∈ Ico (0:ℤ) t at hpos
  rw [mem_Ico] at hpos
  let i : Fin t := ⟨0,ht⟩
  let j : Fin t := ⟨(y.1-a.2.1).toNat,by omega⟩
  let u := (M.verticalShift (a.1,y.1)).symm y.2
  have hu : u ∈ (D.extend W).V := by
    refine mem_union_right _ (mem_image.mpr ⟨(h,y),mem_product.mpr ⟨hh,hy⟩,rfl⟩)
  have hj : a.2.1+(j.val:ℤ) = y.1 := by unfold j; dsimp only; omega
  let v := M.geometry.incidenceWindowMap (D.extend W).V t a i j ⟨u,hu⟩
  have hv : v.val = y.2 := by
    change M.verticalShift (a.1+(i.val:ℤ),a.2.1+(j.val:ℤ)) u = y.2
    rw [hj,show a.1+(i.val:ℤ) = a.1 by simp [i]]
    exact Equiv.apply_symm_apply _ _
  exact hv ▸ v.property

theorem extend_cost (hD : D.SupportedLevels) (W : Finset M.IncidenceRow) (n : ℕ) :
    (D.extend W).cost n = D.cost n := by
  unfold cost
  refine sum_congr rfl fun p hp => congrArg norm ?_
  have hs : ∀ x z u, u ∉ D.V → (D.family n).P p.1 x z u = 0 :=
    hD (maskBand n) (p.1+1) (Nat.succ_le_succ (D.level p hp))
  exact (wideForm_congr_vertical (D.extend_subset W) hs).symm

theorem extend_valid (hD : M.FullSupport D) (W : Finset M.IncidenceRow) :
    (∀ n, (D.extend W).cost n = D.cost n) ∧
    (∀ x ∈ W, x.2 ∈ (D.extend W).V) ∧
    (∀ h ∈ D.R, let t := scale L K h.1
      let a := grid D.γ t h
      ∀ y ∈ W, y.1-windowStart false a ∈ Ico (0:ℤ) t →
        y.2 ∈ M.geometry.incidenceOutputWindow (D.extend W).V t a) :=
  ⟨D.extend_cost hD.1 W,fun _ hx => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)),
    D.extend_second W⟩

theorem extend_support (hD : M.FullSupport D) (W : Finset M.IncidenceRow) :
    M.FullSupport (D.extend W) := by
  constructor
  · intro σ k hk x z u hu
    exact hD.1 σ k hk x z u (fun h => hu (D.extend_subset W h))
  · intro σ k hk x z u hu
    exact hD.2 σ k hk x z u (fun h => hu (D.extend_subset W h))

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open scoped Classical
namespace NilpotentActions

theorem fitSlots_bounds {P J θ θ' E : ℝ} (hj : 1 ≤ J) (ht : 0 < θ)
    (ht' : θ ≤ 1) (hp : θ ≤ θ') (hP : 0 ≤ P) (he : 0 ≤ E) :
    let b := P*(J/θ)^E
    let b' := P*(J/θ')^E
    b+b' ≤ ((⌈b⌉₊+⌈b'⌉₊ : ℕ):ℝ) ∧
      ((⌈b⌉₊+⌈b'⌉₊ : ℕ):ℝ) ≤ 2*(P+1)*(2*J/θ)^⌈E⌉₊ := by
  have hJ := zero_lt_one.trans_le hj
  have hX : 1 ≤ J/θ := (le_div_iff₀ ht).mpr (by linarith)
  have hY : 1 ≤ 2*J/θ := (le_div_iff₀ ht).mpr (by linarith)
  have hθ' := ht.trans_le hp
  have h : (J/θ')^E ≤ (J/θ)^E :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hJ.le ht hp) he
  have h' : (J/θ)^E ≤ (2*J/θ)^⌈E⌉₊ := by
    refine (Real.rpow_le_rpow_of_exponent_le hX (Nat.le_ceil E)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith) ht.le) _
  dsimp only
  rw [Nat.cast_add]
  refine ⟨add_le_add (Nat.le_ceil _) (Nat.le_ceil _),?_⟩
  have h₁ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ P*(J/θ)^E)).le
  have h₂ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ P*(J/θ')^E)).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h' hP,
    mul_le_mul_of_nonneg_left (h.trans h') hP,one_le_pow₀ (n := ⌈E⌉₊) hY]

theorem fitEta_bound {θ X : ℝ} {r Q c : ℕ} (hθ : 0 < θ) (hx : θ⁻¹ ≤ X)
    (hr : 1 ≤ (r:ℝ)) (hq : 1 ≤ (Q:ℝ)) :
    (2*Real.sqrt (wholeEta θ r Q c c))⁻¹ ≤ 3*r*(Q:ℝ)^(c+1)*X := by
  have hs := zero_lt_one.trans_le (one_le_wholeScale r Q c c)
  have h : 1 ≤ (r:ℝ)*(Q:ℝ)^(c+1) := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hq)
  rw [wholeEta,Real.sqrt_sq (div_pos hθ hs).le]
  calc
    _ ≤ (θ / wholeScale r Q c c)⁻¹ := by
      exact inv_anti₀ (div_pos hθ hs) (by linarith [div_pos hθ hs])
    _ = wholeScale r Q c c * θ⁻¹ := by rw [inv_div,div_eq_mul_inv]
    _ ≤ 3*r*(Q:ℝ)^(c+1)*X := by
      apply mul_le_mul _ hx (by positivity) (by positivity)
      unfold wholeScale wholeColumnBound
      push_cast
      linarith only [h]

theorem IncidenceRates.fitPower (rates : IncidenceRates) {m c r Q : ℕ} {A D X : ℝ}
    (ha : 0 ≤ A) (_hd : 0 ≤ D) (hx : 1 ≤ X) (hq : 1 ≤ (Q:ℝ))
    (hr : (r:ℝ) ≤ D*X^m) (hb : m*6+1 ≤ rates.B) (hc : 2*(c+1) ≤ rates.B)
    (hk : A*D^6 ≤ rates.C) :
    A*(r:ℝ)^6*X*(Q:ℝ)^(2*(c+1)) ≤ rates.R X Q := by
  have hx' := zero_le_one.trans hx
  calc
    _ ≤ A*(D*X^m)^6*X*(Q:ℝ)^(2*(c+1)) := by gcongr
    _ = A*D^6*X^(m*6+1)*(Q:ℝ)^(2*(c+1)) := by rw [mul_pow,← pow_mul,pow_succ]; ring
    _ ≤ rates.C*X^rates.B*(Q:ℝ)^rates.B := by
      exact mul_le_mul (mul_le_mul hk (pow_le_pow_right₀ hx hb) (by positivity) rates.hc.le)
        (pow_le_pow_right₀ hq hc) (by positivity) (mul_nonneg rates.hc.le (by positivity))
    _ = _ := rfl

end NilpotentActions
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance fitTotalFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

def fitLoss (C : ℝ) (r Q : ℕ) (b : ℝ) :=
  let U := ListResult.lineBudget r b
  C*((Fintype.card (M.GridLabel r Q):ℝ)*(2*U+2*(U+2*r*U)))

set_option maxHeartbeats 1700000 in
theorem grid_fitted_bound {B L ℓ : ℕ} (hB : M.IsIncidenceRadius B) (C₀ : ℕ)
    (hL : 2 ≤ L) (hl : L = 2^ℓ) (hquart : M.RatioQuartic L) :
    ∃ C ≥ (0:ℝ), ∃ P > (0:ℝ), ∀ {K N r : ℕ}, scale L K 0 ≤ N →
    ∀ F S : M.EntryKernel, M.entrySupported (M.matrixBox N) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) S → (∀ x, ‖S x‖ ≤ 1) →
    ∀ {γ : Origins} (q : ℕ → ℤ) (R : Finset Triple), (∀ p ∈ R, p.1 ≤ K) →
      (∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1) →
      (∀ p ∈ R, Allowed L K C₀ γ p) →
    ∀ {H : ℕ → M.TestEntry} {A b A' b' : ℝ} (G : M.GridSelection L K r γ)
      (W : M.ListResult ℓ K N H A b) (V : M.ListResult ℓ K N H A' b'),
      b+b' ≤ r → G.Agrees W V R →
    ∀ {σ η : ℝ}, 0 < σ → ∀ (hη : 0 < η) (Q : ℕ),
    fittedTotal volume R (M.fitError (G.fit B Q (W.fitTest V))
      (M.gramTileKernel .P hL K F σ) (M.gramTileKernel .S hL K S σ) hη) ≤
      ENNReal.ofReal ((2*Real.sqrt η)⁻¹*(2*M.fitLoss C r Q (b+b')+2*P)*σ*M.bandVolume N) := by
  obtain ⟨C,hC,hc⟩ := M.fitLineCost_bound
  obtain ⟨P,hP,hp⟩ := hquart B C₀ hB.1 hL
  refine ⟨C,hC,P,hP,?_⟩
  intro K N r hN F S hf hf' hs hs' γ q R hr hq ha H A b A' b' G W V hlen hg σ η hσ hη Q
  let X := M.gramTileKernel .P hL K F σ
  let Y := M.gramTileKernel .S hL K S σ
  let T := G.fit B Q (W.fitTest V)
  let u := ListResult.lineBudget r (b+b')
  let v := M.bandVolume N
  let g := M.fitLoss C r Q (b+b')
  let f (a : Bool) := W.fitBound V B L r Q γ a
  have hℓ : 0 < ℓ := by
    by_contra! hn
    have h := show ℓ = 0 by omega
    rw [h,pow_zero] at hl
    omega
  have hb : 0 ≤ b := le_trans (by positivity) (W.length 0 1)
  have hb' : 0 ≤ b' := le_trans (by positivity) (V.length 0 1)
  have hu : 0 ≤ u := by unfold u ListResult.lineBudget; positivity
  have hv : 0 ≤ v :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have h₀ : 0 ≤ g := by
    change 0 ≤ C*((Fintype.card (M.GridLabel r Q):ℝ)*(2*u+2*(u+2*r*u)))
    positivity
  have hc' (a : Bool) : fittedTotal volume R (f a) ≤ ENNReal.ofReal (g*v) := by
    refine (hc hB hl hℓ γ q R hr hq a (W.fitVertical V a) (W.fitFields V a r Q)
      (Nat.cast_nonneg r) (mul_nonneg hu hv) (mul_nonneg hu hv)
      (W.fitFields_bound V hℓ hlen a (Q := Q))).trans ?_
    apply le_of_eq
    congr 1
    change _ = (C*((Fintype.card (M.GridLabel r Q):ℝ)*(2*u+2*(u+2*r*u))))*v
    ring
  have hf₀ (a p ξ) : 0 ≤ f a p ξ := M.fitLineCost_nonneg _ _ _ _ _ _ _ _ _
  have hadd : fittedTotal volume R (f true) + fittedTotal volume R (f false) ≤
      ENNReal.ofReal (2*g*v) := by
    refine (add_le_add (hc' true) (hc' false)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul,add_mul]
  refine fittedTotal_bound volume (c := (2*Real.sqrt η)⁻¹) (A := 2*g)
    (by positivity) hσ (mul_nonneg (by norm_num) h₀) hP.le hv
    (hf₀ true) (hf₀ false) (M.translatedProductCost_nonneg X Y)
    (fun p _ => M.fitLineCost_measurable _ _ _ _ _ _ p)
    (fun p _ => M.translatedProductCost_measurable X Y hL p) ?_ hadd
    (hp hN F S hf hf' hs hs' hσ γ R ha)
  intro p h ξ
  have ht := M.fitError_le T X Y hη hσ p ξ
  obtain ⟨h₁,h₂⟩ := G.line_cost W V hB hL hg Q p h ξ
  refine ht.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  exact mul_le_mul_of_nonneg_left ((add_le_add h₁ h₂).trans_eq (add_comm _ _)) hσ.le

end NilpotentActions.GradedModel
end

noncomputable section
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d)
local instance fitRateFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 900000 in
theorem fitLoss_bound {r Q : ℕ} {C b : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hr : 1 ≤ (r:ℝ)) (hlen : b ≤ r) :
    let c := Fintype.card (Option M.verticalIndices)
    M.fitLoss C r Q b ≤ 24*C*(r:ℝ)^5*(Q:ℝ)^(c+1) := by
  intro c
  let U := ListResult.lineBudget r b
  have hu : 0 ≤ U := by unfold U ListResult.lineBudget; positivity
  have h₁ : (Fintype.card (M.GridLabel r Q):ℝ) ≤ (r:ℝ)*(Q:ℝ)^(c+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Nat.cast_pow, Nat.cast_le,← Nat.card_eq_fintype_card]
    have hh := retainedLabel_card (Option M.verticalIndices) Q
    rw [← Nat.card_eq_fintype_card] at hh
    exact hh
  have h₂ : U ≤ 3*(r:ℝ)^3 := by
    have hr' := le_self_pow₀ hr (show 2 ≠ (0:ℕ) by decide)
    refine (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ (r:ℝ)^2+2*r)).trans ?_
    have := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) r)
    linarith only [this]
  have h₃ : 2*U+2*(U+2*r*U) ≤ 24*(r:ℝ)^4 := by
    have := mul_le_mul_of_nonneg_right hr hu
    have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) r)
    linarith only [this,h]
  unfold fitLoss
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₃ (by positivity) (by positivity)) hc).trans_eq ?_
  ring

set_option maxHeartbeats 700000 in
theorem fitLoss_rate (rates : IncidenceRates) {r Q : ℕ} {C H b θ X D : ℝ} {m : ℕ}
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hb : 0 ≤ b) (hθ : 0 < θ) (hx : 1 ≤ X)
    (ht : θ⁻¹ ≤ X) (hd : 0 ≤ D) (hr : 1 ≤ (r:ℝ)) (hlen : b ≤ r)
    (hq : 1 ≤ (Q:ℝ)) (hs : (r:ℝ) ≤ D*X^m) (he : m*6+1 ≤ rates.B)
    (he' : 2*(Fintype.card (Option M.verticalIndices)+1) ≤ rates.B)
    (hk : 3*(48*C+2*H)*D^6 ≤ rates.C) :
    let c := Fintype.card (Option M.verticalIndices)
    let η := wholeEta θ r Q c c
    (2*Real.sqrt η)⁻¹*(2*M.fitLoss C r Q b+2*H) ≤ rates.R X Q := by
  intro c η
  let Y := (Q:ℝ)^(c+1)
  have hy : 1 ≤ Y := one_le_pow₀ hq
  have hy' := zero_le_one.trans hy
  have hx' := zero_le_one.trans hx
  have h : 1 ≤ (r:ℝ)^5*Y :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hy
  have h₁ : 2*M.fitLoss C r Q b+2*H ≤ (48*C+2*H)*(r:ℝ)^5*Y := by
    have hf : M.fitLoss C r Q b ≤ 24*C*(r:ℝ)^5*Y := M.fitLoss_bound hc hb hr hlen
    linarith only [hf,mul_le_mul_of_nonneg_left h hh]
  have h₂ : (2*Real.sqrt η)⁻¹ ≤ 3*r*Y*X := fitEta_bound hθ ht hr hq
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2*Real.sqrt η)⁻¹)).trans ?_
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (rates.fitPower (A := 3*(48*C+2*H))
    (by positivity) hd hx hq hs he he' hk)
  change _ = 3*(48*C+2*H)*(r:ℝ)^6*X*(Q:ℝ)^(2*(c+1))
  rw [Nat.mul_comm 2 (c+1),pow_mul]
  unfold Y
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d B L K N r ℓ : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance fitSupplyFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem GridSelection.agrees_of_near {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    {H : ℕ → M.TestEntry} {A b A' b' : ℝ} {γ : Origins} {R : Finset Triple}
    (G : M.GridSelection L K r γ) (W : M.ListResult ℓ K N H A b) (V : M.ListResult ℓ K N H A' b')
    (hB : M.IsIncidenceRadius B) (hL : 2 ≤ L)
    (h : ∀ p ∈ R, ∀ ξ, G.good p ξ → ∀ e ∈
      M.edgeNeighborhood B (grid γ (scale L K p.1) p) (scale L K p.1) ξ,
      W.difference V (p.1+1) e = G.A p ξ ∧ W.difference V p.1 e = G.A p ξ) :
    G.Agrees W V R := by
  intro p hp ξ hg t a i j u hw
  exact h p hp ξ hg (M.windowSample a i j u)
    (M.windowSample_bound hB a (truncationScale_pos hL K p.1) ξ i j u hw)

set_option maxHeartbeats 1800000 in
/-- The two fitted traces are bounded by a polynomial times the first power of σ.
The constant and exponents are independent of the test family and its depth. -/
theorem grid_fitted_supply (hB : M.IsIncidenceRadius B) (C₀ : ℕ)
    (hL : 2 ≤ L) (hl : L = 2^ℓ) (hquart : M.RatioQuartic L) :
    ∃ A ≥ (0:ℝ), ∀ {K N : ℕ} {n : BandLevel} (D : M.IncidenceGrid L K), scale L K 0 ≤ N →
      M.entrySupported (M.matrixBox N) D.P → (∀ x, ‖D.P x‖ ≤ 1) →
      M.entrySupported (M.matrixBox N) D.S → (∀ x, ‖D.S x‖ ≤ 1) →
      (∀ p ∈ D.R, Allowed L K C₀ D.γ p) →
    ∀ {J θ θ' P E Y Z : ℝ}, 1 ≤ J → ∀ hθ : 0 < θ, θ ≤ 1 → θ ≤ θ' → 0 ≤ P → 0 ≤ E →
    ∀ (W : M.ListResult ℓ K N D.H Y (P*(J/θ)^E)) (V : M.ListResult ℓ K N D.H Z (P*(J/θ')^E)),
    let r := ⌈P*(J/θ)^E⌉₊ + ⌈P*(J/θ')^E⌉₊
    let c := Fintype.card (Option M.verticalIndices)
    ∀ (G : M.GridSelection L K r D.γ), G.Agrees W V D.R →
    ∀ (rates : IncidenceRates), ⌈E⌉₊*6+1 ≤ rates.B → 2*(c+1) ≤ rates.B →
      A*(2*(P+1))^6 ≤ rates.C →
    ∀ {I I' : Type} [Fintype I] [Fintype I'] (T : (D.levelFamily n).Design I I') (C p u : ℕ),
    let hη := wholeEta_pos hθ r (2^u) c c
    T.fittedCost B C p u hη ≤ fittedTotal volume D.R (M.fitError (G.fit B (2^u) (W.fitTest V))
      (M.gramTileKernel .P D.hL K D.P (n.σ)) (M.gramTileKernel .S D.hL K D.S (n.σ)) hη) →
    T.fittedCost B C p u hη ≤ ENNReal.ofReal (rates.R (2*J/θ) (2^u)*n.σ*M.bandVolume N) := by
  obtain ⟨C,hC,H,hH,h⟩ := M.grid_fitted_bound hB C₀ hL hl hquart
  refine ⟨3*(48*C+2*H),by positivity,?_⟩
  intro K N n D hN hP hp hS hs ha J θ θ' P E Y Z hj ht ht' hpair hP' he W V r c G hg
    rates he₁ he₂ hk I I' _ _ T C₁ p u hη hcover
  obtain ⟨hlen,hslots⟩ := fitSlots_bounds hj ht ht' hpair hP' he
  have hσ := n.pos
  have hj₀ := zero_lt_one.trans_le hj
  have ht₀ := ht.trans_le hpair
  have hv : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hr : 1 ≤ (r:ℝ) := by
    have hw : 1 ≤ P*(J/θ)^E := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (W.length 0 1)
    exact le_trans (hw.trans (le_add_of_nonneg_right (by positivity))) hlen
  have hx : 1 ≤ 2*J/θ := (le_div_iff₀ ht).mpr (by linarith)
  have hx' : θ⁻¹ ≤ 2*J/θ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hq : 1 ≤ ((2^u:ℕ):ℝ) := by push_cast; exact one_le_pow₀ (by norm_num)
  refine (hcover.trans (h hN D.P D.S hP hp hS hs D.q D.R D.level D.plane ha
    G W V hlen hg hσ hη (2^u))).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ hv
  apply mul_le_mul_of_nonneg_right _ hσ.le
  have hrate := M.fitLoss_rate rates hC hH.le (by positivity) ht hx hx'
    (by positivity) hr hlen hq hslots he₁ he₂ hk
  push_cast at hrate
  exact hrate

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d B b u L K r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
    (D : M.IncidenceGrid L K) (n : BandLevel)
local instance padDataFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

abbrev padP := M.gramTileKernel .P D.hL K D.P (n.σ)
abbrev padS := M.gramTileKernel .S D.hL K D.S (n.σ)
abbrev padR (k : ℕ) := D.C (n.i+1) (k+1) - D.C n.i (k+1)

abbrev padX (B : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  M.fittedRows B L K D.γ true h ξ
abbrev padY (B : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  M.fittedRows B L K D.γ false h ξ
abbrev padZ (h : Triple) := shiftedTestColumn L K D.γ.2.2 h.1 h.2.2.2
abbrev padU (B : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  M.gridPad true (grid D.γ (scale L K h.1) h) (scale L K h.1) D.V (D.padX B h ξ)
abbrev padV (B : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  let t := scale L K h.1
  let a := grid D.γ t h
  M.gridPad false a t (M.geometry.incidenceOutputWindow D.V t a) (D.padY B h ξ)
abbrev padW (h : Triple) := relabelRows (columnRelabel L K D.γ h)
abbrev padSign (h : Triple) :=
  Matrix.diagonal (fun z : D.padZ h => translatedSign 1 L K D.γ.2.2 h.1 h.2.2.2 z.val)
abbrev padMiddle (B : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  M.gridMiddle (grid D.γ (scale L K h.1) h) (scale L K h.1) ξ (D.padR n h.1)
    (D.padX B h ξ) (D.padY B h ξ)
abbrev padChart (G : M.GridSelection L K r D.γ) (B b u : ℕ) (h : Triple) :=
  (((D.levelFamily n).paddedDesign G B b u).chart B h.1)

variable (G : M.GridSelection L K r D.γ)

set_option maxHeartbeats 1500000 in
theorem pad_data (hB : M.IsIncidenceRadius B) (b u : ℕ) (h : Triple) (ξ : M.CutoffVertical)
    (hc : (D.levelFamily n).paddedComplete B h ξ) :
    let U := D.padU B h ξ
    let V := D.padV B h ξ
    let W := D.padW h
    let X := D.padX B h ξ
    let Y := D.padY B h ξ
    let Z := D.padZ h
    let A := D.padChart n G B b u h
    Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ W * Wᴴ = 1 ∧
      resolutionSign (scale L K h.1) = Wᴴ * D.padSign h * W ∧
      A.leftData h ξ = U * rowOperator X Z X.card (D.padP n h.1) * W ∧
      A.rightData h ξ = V * rowOperator Y Z Y.card (D.padS n h.1) * W ∧
      A.T h ξ = U * D.padMiddle n B h ξ * Vᴴ ∧
      A.L h ξ = U * M.gridWhole r (2^u) (G.A h ξ) true X ∧
      A.R h ξ = V * M.gridWhole r (2^u) (G.A h ξ) false Y ∧
      ∀ j : ℕ, 0 < j → A.model h ξ j = U * G.fullModel B b j h ξ * Vᴴ := by
  intro U V W X Y Z A
  have ht := truncationScale_pos D.hL K h.1
  have hu : U = gridLift (rowRelabel ht hc.1) := M.gridPad_eq ht hc.1
  have hv : V = gridLift (rowRelabel ht hc.2) := M.gridPad_eq ht hc.2
  refine ⟨?_,?_,relabelRows_mul_adjoint _,columnRelabel_sign L K D.γ h,?_,?_,?_,rfl,rfl,?_⟩
  · rw [hu]
    exact gridLift_self _
  · rw [hv]
    exact gridLift_self _
  · rw [hu]
    exact M.window_matrix_lift (B := B) D.hL K D.γ h true ξ D.V hc.1 (D.padP n h.1)
  · rw [hv]
    exact M.window_matrix_lift (B := B) D.hL K D.γ h false ξ
      (M.geometry.incidenceOutputWindow D.V (scale L K h.1) (grid D.γ (scale L K h.1) h))
      hc.2 (D.padS n h.1)
  · rw [hu,hv]
    exact M.window_entries_lift hB (grid D.γ (scale L K h.1) h) ht ξ D.V hc.1 hc.2
      (D.padR n h.1)
  · intro j hj
    exact ite_eq_right hj.ne'

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

private theorem fit_error_at {X I J : Type} [Fintype I] [Fintype J] {U V : Finset X}
    (D : FittedTest U V I J) (m : ℝ) {η : ℝ} (hη : 0 < η) (Z : Finset ℤ)
    (P S : X × ℤ → ℂ) (w : ℤ → ℂ) (hg : D.good)
    (dx : DecidableEq X) (di : DecidableEq I) (dj : DecidableEq J) :
    letI := dx
    letI := di
    letI := dj
    D.error m hη Z P S w =
      m * fittedTraceError (rowOperator U Z U.card P) D.T (rowOperator V Z V.card S)
        (Matrix.diagonal fun z => w z.val) D.L D.R hη := by
  cases Subsingleton.elim (Classical.typeDecidableEq X) dx
  cases Subsingleton.elim (Classical.typeDecidableEq I) di
  cases Subsingleton.elim (Classical.typeDecidableEq J) dj
  exact ite_eq_left hg

namespace GradedModel
variable {d r L K B t : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]

private theorem trace_chart_at {I J : Type} [Fintype I] [Fintype J]
    (A : M.ResolutionLevel B t I J) (h : Triple) (ξ : M.CutoffVertical)
    {η : ℝ} (hη : 0 < η) (T : Matrix (Fin t × A.V h) (Fin t × A.W h) ℂ)
    (di : DecidableEq I) (dj : DecidableEq J) :
    letI := di
    letI := dj
    A.traceAt hη h ξ T =
      ((fittedResidual (A.L h ξ) hη (A.leftData h ξ))ᴴ * T *
        fittedResidual (A.R h ξ) hη (A.rightData h ξ) * resolutionSign t).trace := by
  cases Subsingleton.elim (Classical.typeDecidableEq I) di
  cases Subsingleton.elim (Classical.typeDecidableEq J) dj
  rfl

private theorem fit_chart_at {I J : Type} [Fintype I] [Fintype J]
    (A : M.ResolutionLevel B t I J) (h : Triple) (ξ : M.CutoffVertical)
    {η : ℝ} (hη : 0 < η) (hg : A.good h ξ)
    (di : DecidableEq I) (dj : DecidableEq J) :
    letI := di
    letI := dj
    A.fitNorm hη h ξ = fittedTraceError (A.leftData h ξ) (A.T h ξ) (A.rightData h ξ)
      (resolutionSign t) (A.L h ξ) (A.R h ξ) hη := by
  cases Subsingleton.elim (Classical.typeDecidableEq I) di
  cases Subsingleton.elim (Classical.typeDecidableEq J) dj
  exact ite_eq_left hg

namespace IncidenceGrid

variable [M.AxisLaws] (D : M.IncidenceGrid L K) (n : BandLevel) (G : M.GridSelection L K r D.γ)
    (hB : M.IsIncidenceRadius B) (b u : ℕ) {η : ℝ} (hη : 0 < η) (h : Triple) (ξ : M.CutoffVertical)
local instance padPointFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 1800000 in
include hB in
theorem padded_trace (hc : (D.levelFamily n).paddedComplete B h ξ)
    (T : Matrix (D.padX B h ξ) (D.padY B h ξ) ℂ) :
    (D.padChart n G B b u h).traceAt hη h ξ (D.padU B h ξ * T * (D.padV B h ξ)ᴴ) =
      G.fullTrace B u (D.padP n) (D.padS n) hη h ξ T := by
  obtain ⟨hu,hv,hw,hd,hp,hs,_,hl,hr,_⟩ := D.pad_data n G hB b u h ξ hc
  refine (trace_chart_at (D.padChart n G B b u h) h ξ hη
    (D.padU B h ξ * T * (D.padV B h ξ)ᴴ) inferInstance inferInstance).trans ?_
  erw [hp,hs,hl,hr,hd,fittedResidual_isometry _ _ hu,fittedResidual_isometry _ _ hv,
    trace_isometry _ _ _ hu hv hw]
  rfl

set_option maxHeartbeats 2000000 in
include hB in
theorem padded_fit (hc : G.good h ξ → (D.levelFamily n).paddedComplete B h ξ) :
    M.fittedMass L K h * (D.padChart n G B b u h).fitNorm hη h ξ =
      M.fitError (G.fit B (2^u) (D.padR n)) (D.padP n) (D.padS n) hη h ξ := by
  by_cases hg : G.good h ξ
  · obtain ⟨hu,hv,hw,hd,hp,hs,ht,hl,hr,_⟩ := D.pad_data n G hB b u h ξ (hc hg)
    rw [fit_chart_at (D.padChart n G B b u h) h ξ hη hg inferInstance inferInstance,
      fitError,fit_error_at (G.fit B (2^u) (D.padR n) h ξ) _ hη _ _ _ _ hg
        inferInstance inferInstance inferInstance]
    erw [hp,hs,ht,hl,hr,hd,fittedTraceError_isometry _ _ _ hu hv hw]
    rfl
  · have hn : ¬(D.padChart n G B b u h).good h ξ := hg
    have hm : ¬(G.fit B (2^u) (D.padR n) h ξ).good := hg
    rw [ResolutionLevel.fitNorm,ite_eq_right hn,mul_zero,fitError,FittedTest.error,ite_eq_right hm]

set_option maxHeartbeats 1200000 in
include hB in
theorem padded_main (hu : 0 < u) (hc : G.good h ξ → (D.levelFamily n).paddedComplete B h ξ) :
    (D.padChart n G B b u h).mainNorm hη u h ξ =
      if G.good h ξ then G.fullMain B b u (D.padP n) (D.padS n) hη h ξ else 0 := by
  by_cases hg : G.good h ξ
  · have ha : (D.padChart n G B b u h).good h ξ := hg
    obtain ⟨_,_,_,_,_,_,_,_,_,hm⟩ := D.pad_data n G hB b u h ξ (hc hg)
    rw [ResolutionLevel.mainNorm,ite_eq_left ha,ite_eq_left hg,hm u hu,D.padded_trace n G hB b u hη h ξ (hc hg)]
    rfl
  · have ha : ¬ (D.padChart n G B b u h).good h ξ := hg
    rw [ResolutionLevel.mainNorm,ite_eq_right ha,ite_eq_right hg]

set_option maxHeartbeats 1200000 in
include hB in
theorem padded_step {j : ℕ} (hj : 0 < j)
    (hc : G.good h ξ → (D.levelFamily n).paddedComplete B h ξ) :
    (D.padChart n G B b u h).stepNorm hη j h ξ =
      if G.good h ξ then G.fullStep B b u (D.padP n) (D.padS n) hη j h ξ else 0 := by
  by_cases hg : G.good h ξ
  · have ha : (D.padChart n G B b u h).good h ξ := hg
    obtain ⟨_,_,_,_,_,_,_,_,_,hm⟩ := D.pad_data n G hB b u h ξ (hc hg)
    erw [ResolutionLevel.stepNorm,ite_eq_left ha,ite_eq_left hg,hm j hj,hm (j+1) (by omega),
      ← Matrix.sub_mul,← Matrix.mul_sub,D.padded_trace n G hB b u hη h ξ (hc hg)]
    rfl
  · have ha : ¬ (D.padChart n G B b u h).good h ξ := hg
    rw [ResolutionLevel.stepNorm,ite_eq_right ha,ite_eq_right hg]

end IncidenceGrid
end GradedModel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel.IncidenceGrid

variable {d B r L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (D : M.IncidenceGrid L K) (n : BandLevel) (G : M.GridSelection L K r D.γ)
  (hB : M.IsIncidenceRadius B) (b C p u : ℕ) {η : ℝ} (hη : 0 < η)
local instance padTotalFinite : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

omit [M.AxisLaws] in
private theorem sum_levels (I : Finset ℕ) (f : ℕ → Triple → M.CutoffVertical → ℝ) :
    (∑ k ∈ I, ∑ h ∈ (D.levelFamily n).tests k,
      (scale L K k:ℝ≥0∞)^M.homogeneousDimension * ∫⁻ ξ, ENNReal.ofReal (f k h ξ)) =
    ∑ h ∈ D.R.filter (fun h => h.1 ∈ I),
      (scale L K h.1:ℝ≥0∞)^M.homogeneousDimension * ∫⁻ ξ, ENNReal.ofReal (f h.1 h ξ) := by
  simp only [IncidenceFamily.tests,levelFamily,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_ite_eq _ _ _

variable (hc : ∀ h ∈ D.R, ∀ ξ, G.good h ξ → (D.levelFamily n).paddedComplete B h ξ)

set_option maxHeartbeats 1200000 in
include hB hc in
theorem padded_fitted :
    ((D.levelFamily n).paddedDesign G B b u).fittedCost B C p u hη ≤
      fittedTotal volume D.R (M.fitError (G.fit B (2^u) (D.padR n)) (D.padP n) (D.padS n) hη) := by
  let I := IncidenceFamily.long L K C p u
  let T := (D.levelFamily n).paddedDesign G B b u
  refine le_trans (le_of_eq (D.sum_levels n I (fun k => (T.chart B k).fitNorm hη))) ?_
  unfold fittedTotal
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun h => h.1 ∈ I) D.R)
    (fun _ _ _ => bot_le))
  refine sum_le_sum fun h hh => le_of_eq ?_
  have hs : (scale L K h.1:ℝ≥0∞)^M.homogeneousDimension =
      ENNReal.ofReal (M.fittedMass L K h) := by
    rw [fittedMass,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  rw [hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ξ => ?_
  rw [← ENNReal.ofReal_mul (M.fittedMass_nonneg h)]
  exact congrArg ENNReal.ofReal (D.padded_fit n G hB b u hη h ξ (hc h (mem_filter.mp hh).1 ξ))

set_option maxHeartbeats 1100000 in
include hB hc in
theorem padded_principal (hu : 0 < u) :
    ((D.levelFamily n).paddedDesign G B b u).principalCost B C p u hη =
      G.fullCost (D.R.filter fun h => h.1 ∈ IncidenceFamily.long L K C p u)
        (G.fullMain B b u (D.padP n) (D.padS n) hη) := by
  let I := IncidenceFamily.long L K C p u
  let T := (D.levelFamily n).paddedDesign G B b u
  refine (D.sum_levels n I (fun k => (T.chart B k).mainNorm hη u)).trans ?_
  refine sum_congr rfl fun h hh => congrArg (_ * ·) (lintegral_congr fun ξ => ?_)
  exact congrArg ENNReal.ofReal (D.padded_main n G hB b u hη h ξ hu (hc h (mem_filter.mp hh).1 ξ))

set_option maxHeartbeats 1200000 in
include hB hc in
theorem padded_active {j : ℕ} (hj : 0 < j) :
    ((D.levelFamily n).paddedDesign G B b u).activeCost B C p u hη j =
      G.fullCost (D.R.filter fun h => h.1 ∈ IncidenceFamily.long L K C p u ∧
        ResolutionAllowed C p (scale L K h.1) (j+1))
        (G.fullStep B b u (D.padP n) (D.padS n) hη j) := by
  let I := IncidenceFamily.long L K C p u
  let S := I.filter (fun k => ResolutionAllowed C p (scale L K k) (j+1))
  let T := (D.levelFamily n).paddedDesign G B b u
  refine (D.sum_levels n S (fun k => (T.chart B k).stepNorm hη j)).trans ?_
  have he : D.R.filter (fun h => h.1 ∈ S) =
      D.R.filter fun h => h.1 ∈ I ∧ ResolutionAllowed C p (scale L K h.1) (j+1) :=
    filter_congr fun h _ => mem_filter
  refine sum_congr he fun h hh => congrArg (_ * ·) (lintegral_congr fun ξ => ?_)
  exact congrArg ENNReal.ofReal (D.padded_step n G hB b u hη h ξ hj (hc h (mem_filter.mp hh).1 ξ))

set_option maxHeartbeats 1200000 in
include hB hc in
theorem padded_steps (hu : 0 < u) :
    ((D.levelFamily n).paddedDesign G B b u).fineCost B C p u hη =
      ∑ j ∈ Ico (u+1) ((IncidenceFamily.long L K C p u).sup (scale L K)+1),
        G.fullCost (D.R.filter fun h => h.1 ∈ IncidenceFamily.long L K C p u ∧
          ResolutionAllowed C p (scale L K h.1) j)
          (G.fullStep B b u (D.padP n) (D.padS n) hη (j-1)) := by
  unfold IncidenceFamily.Design.fineCost
  refine sum_bij' (fun j _ => j+1) (fun j _ => j-1)
    (fun j hj => by rw [mem_Ico] at *; omega)
    (fun j hj => by rw [mem_Ico] at *; omega)
    (fun j _ => by omega) (fun j hj => by rw [mem_Ico] at hj; omega) ?_
  intro j hj
  rw [Nat.add_sub_cancel]
  exact D.padded_active n G hB b C p u hη hc (hu.trans_le (mem_Ico.mp hj).1)

end NilpotentActions.GradedModel.IncidenceGrid
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
namespace NilpotentActions.GradedModel
variable {d B t r L K : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]
local instance gridPMIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

theorem paddedModel_congr (r B b j : ℕ) (A : M.BandList) (a : Origins) (t : ℕ)
    (ξ ξ' : M.CutoffVertical) (V W : Finset M.SampleVertical)
    (hg : M.gridInteger t ξ = M.gridInteger t ξ')
    (hr : ∀ first, M.translatedRows B first a t ξ = M.translatedRows B first a t ξ')
    (hc : ∀ first, ∀ x ∈ M.translatedRows B first a t ξ,
      M.gridCell B ((2^j)^b) (by positivity) first a t ξ x =
        M.gridCell B ((2^j)^b) (by positivity) first a t ξ' x) :
    M.paddedModel r B b j A a t ξ V W (M.translatedRows B true a t ξ) (M.translatedRows B false a t ξ) =
      M.paddedModel r B b j A a t ξ' V W (M.translatedRows B true a t ξ') (M.translatedRows B false a t ξ') := by
  have he : M.gridAnchor a t ξ = M.gridAnchor a t ξ' :=
    congrArg (fun m : M.SampleVertical => m.val * M.testAnchor a) hg
  have hs (first : Bool) :
      let X := M.translatedRows B first a t ξ
      M.gridSynthesis r (2^j) B ((2^j)^b) (by positivity) A first a t ξ X =
        M.gridSynthesis r (2^j) B ((2^j)^b) (by positivity) A first a t ξ' X := by
    intro X
    have hx : (fun x : X => M.gridCell B ((2^j)^b) (by positivity) first a t ξ x.val) =
        fun x : X => M.gridCell B ((2^j)^b) (by positivity) first a t ξ' x.val :=
      funext fun x => hc first x.val x.property
    rw [gridSynthesis,gridSynthesis,hx]
  rw [← hr true,← hr false,paddedModel,paddedModel,gridModel,gridModel,he,hs true,hs false]

namespace IncidenceFamily
variable {M} (F : M.IncidenceFamily L K) (G : M.GridSelection L K r F.γ)
  (fixed : ∀ h ∈ F.R, ∀ ξ ξ', M.originCubeIndex ξ = M.originCubeIndex ξ' →
    (G.good h ξ ↔ G.good h ξ') ∧ G.A h ξ = G.A h ξ')
  (hB : 0 < B) (b u k : ℕ) (ht : 0 < scale L K k) (h : Triple) (hh : h ∈ F.R)

include fixed hh hB ht

theorem paddedModel_meas (j : ℕ) :
    MatrixMeas volume (fun ξ => (F.paddedDesign G B b u).model k h ξ j) := by
  intro x y
  let t := scale L K k
  let a := grid F.γ t h
  refine (M.grid_measurable hB a ht b {j} _ ?_).aemeasurable
  intro ξ ξ' hm hg hr hc
  dsimp only [paddedDesign]
  rw [(fixed h hh ξ ξ' hm).2]
  exact congrArg (fun T => T x y) (M.paddedModel_congr r B b j (G.A h ξ') a t ξ ξ' _ _ hg hr
    fun first z hz => hc first z hz j (mem_singleton_self j))

theorem paddedColumns_meas {X Y : Type}
    (f : Matrix (F.rows k) (Fin (scale L K k)) ℂ →
      Matrix (F.cols k h) (Fin (scale L K k)) ℂ →
      Matrix (F.rows k) (M.GridLabel r (2^u)) ℂ →
      Matrix (F.cols k h) (M.GridLabel r (2^u)) ℂ → Matrix X Y ℂ) :
    let T := (F.paddedDesign G B b u).chart B k
    MatrixMeas volume (fun ξ => f (T.leftData h ξ) (T.rightData h ξ) (T.L h ξ) (T.R h ξ)) := by
  intro T x y
  let t := scale L K k
  let a := grid F.γ t h
  refine (M.grid_measurable hB a ht b ∅ _ ?_).aemeasurable
  intro ξ ξ' hm _ hr _
  have h₁ : T.leftData h ξ = T.leftData h ξ' :=
    M.gridWindow_eq B a ht true _ _ ξ ξ' (hr true)
  have h₂ : T.rightData h ξ = T.rightData h ξ' :=
    M.gridWindow_eq B a ht false _ _ ξ ξ' (hr false)
  have h₃ : T.L h ξ = T.L h ξ' := by
    dsimp only [T,Design.chart,paddedDesign]
    rw [(fixed h hh ξ ξ' hm).2,hr true]
  have h₄ : T.R h ξ = T.R h ξ' := by
    dsimp only [T,Design.chart,paddedDesign]
    rw [(fixed h hh ξ ξ' hm).2,hr false]
  exact (congrArg (fun z => f z (T.rightData h ξ) (T.L h ξ) (T.R h ξ) x y) h₁).trans
    ((congrArg (fun z => f (T.leftData h ξ') z (T.L h ξ) (T.R h ξ) x y) h₂).trans
    ((congrArg (fun z => f (T.leftData h ξ') (T.rightData h ξ') z (T.R h ξ) x y) h₃).trans
    (congrArg (fun z => f (T.leftData h ξ') (T.rightData h ξ') (T.L h ξ') z x y) h₄)))

omit hB ht [M.AxisLaws] in
theorem paddedGood_meas :
    MeasurableSet {ξ | G.good h ξ} := by
  let : Countable M.SampleVertical := M.verticalLatticeCoordinates.symm.injective.countable
  have he : {ξ | G.good h ξ} =
      ⋃ m : M.SampleVertical, {ξ | M.originCubeIndex ξ = m} ∩
        {_ξ : M.CutoffVertical | ∃ ξ', M.originCubeIndex ξ' = m ∧ G.good h ξ'} := by
    ext ξ
    constructor
    · intro hg
      exact Set.mem_iUnion.mpr ⟨_,rfl,ξ,rfl,hg⟩
    · intro hg
      obtain ⟨m,hm,ξ',hm',hg'⟩ := Set.mem_iUnion.mp hg
      exact (fixed h hh ξ ξ' ((show M.originCubeIndex ξ = m from hm).trans hm'.symm)).1.mpr hg'
  rw [he]
  exact MeasurableSet.iUnion fun m => (M.measurable_grid_cube m).inter (MeasurableSet.const _)

end IncidenceFamily
end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
namespace NilpotentActions.GradedModel.IncidenceFamily
variable {d B r L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance gridRegularIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 1100000 in
theorem padded_regular (F : M.IncidenceFamily L K) (G : M.GridSelection L K r F.γ)
    (fixed : ∀ h ∈ F.R, ∀ ξ ξ', M.originCubeIndex ξ = M.originCubeIndex ξ' →
      (G.good h ξ ↔ G.good h ξ') ∧ G.A h ξ = G.A h ξ')
    (hB : M.IsIncidenceRadius B) (b u k : ℕ) (ht : 0 < scale L K k)
    (p : ℕ) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ((F.paddedDesign G B b u).chart B k).Regular hη u p C := by
  intro h hh
  have hh' : h ∈ F.R := (mem_filter.mp hh).1
  let t := scale L K k
  let a := grid F.γ t h
  let T := (F.paddedDesign G B b u).chart B k
  have hg := F.paddedGood_meas G fixed h hh'
  have hm (j) : MatrixMeas volume (fun ξ => T.model h ξ j) :=
    F.paddedModel_meas G fixed hB.1 b u k ht h hh' j
  have hw : MatrixMeas volume (T.T h) := M.gridEntries_meas hB a ht (F.H k) F.V
  have hP := F.paddedColumns_meas G fixed hB.1 b u k ht h hh'
    (fun P _ L _ => (fittedResidual L hη P)ᴴ)
  have hS := F.paddedColumns_meas G fixed hB.1 b u k ht h hh'
    (fun _ S _ R => fittedResidual R hη S)
  have hP' := F.paddedColumns_meas G fixed hB.1 b u k ht h hh'
    (fun P _ L _ => (fittedPart L hη P)ᴴ)
  have hS' := F.paddedColumns_meas G fixed hB.1 b u k ht h hh'
    (fun _ S _ R => fittedPart R hη S)
  have hS₀ := F.paddedColumns_meas G fixed hB.1 b u k ht h hh' (fun _ S _ _ => S)
  let D := resolutionSign t
  have htr (X : M.CutoffVertical → Matrix (F.rows k) (F.cols k h) ℂ)
      (hx : MatrixMeas volume X) :
      AEMeasurable (fun ξ => if G.good h ξ then ‖T.traceAt hη h ξ (X ξ)‖ else 0) volume :=
    (hP.triple hx hS D).indicator hg
  refine ⟨?_,?_,?_,?_⟩
  · exact ((hP'.triple hw hS₀ D).add (hP.triple hw hS' D)).indicator hg
  · exact htr _ (hm u)
  · exact htr _ (hw.sub (hm (terminalExponent C p t)))
  · intro j _
    exact htr _ ((hm (j+1)).sub (hm j))

end NilpotentActions.GradedModel.IncidenceFamily
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceGrid
variable {d L ℓ K N : ℕ} {n : BandLevel} {B u r : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
local instance gridPhysicalIndex : Fintype M.Index := M.finiteIndex
attribute [local instance high] rowDecidableEq

set_option maxHeartbeats 800000 in
theorem grid_principal_data (D : M.IncidenceGrid L K) (hl : L = 2^ℓ)
    (hB : M.IsIncidenceRadius B) (H : M.GridAccuracy B) (hu : 0 < u)
    {a b a' b' : ℝ} (U : M.ListResult ℓ K N D.H a b) (V : M.ListResult ℓ K N D.H a' b')
    (hU : D.C (n.i+1) = U.C) (hV : D.C n.i = V.C)
    (G : M.GridSelection L K r D.γ) (hg : G.Agrees U V D.R)
    (hcomp : ∀ h ∈ D.R, ∀ ξ, G.good h ξ → (D.levelFamily n).paddedComplete B h ξ)
    (s : IncidenceRates) (hs : s.δ = H.δ) {X : ℝ} (hX : r*H.E ≤ s.P X)
    (h : Triple) (hh : h ∈ D.R.filter fun x => x.1 ∈ IncidenceFamily.long L K H.C H.p u)
    (ξ : M.CutoffVertical) (good : G.good h ξ) :
    let t := scale L K h.1
    let g := grid D.γ t h
    let X₀ := M.fittedRows B L K D.γ true h ξ
    let Y₀ := M.fittedRows B L K D.γ false h ξ
    let J := (2^u)^H.b
    let hJ : 0 < J := by unfold J; positivity
    let n₀ := M.gridCount J X₀
    let T₀ := M.gridMiddle g t ξ (U.C (h.1+1)-V.C (h.1+1)) X₀ Y₀
    0 < n₀ ∧
    (∀ i, (synthesisFiber (fun x : X₀ => M.gridCell B J hJ true g t ξ x.val) i).card = n₀) ∧
    (∀ i, (synthesisFiber (fun y : Y₀ => M.gridCell B J hJ false g t ξ y.val) i).card = n₀) ∧
    ‖T₀‖ ≤ ‖(D.levelFamily n).T h.1 h ξ‖ ∧
    ‖T₀ - G.fullModel B H.b u h ξ‖ ≤ s.P X * ((2:ℝ)^u)^(-s.δ) := by
  intro t g X₀ Y₀ J hJ n₀ T₀
  obtain ⟨hh',hk⟩ := mem_filter.mp hh
  have ht := truncationScale_pos D.hL K h.1
  have ht' : ∃ z : ℕ, t = 2^z := ⟨_,(markDepth_scale hl K h.1).symm⟩
  have hu' := IncidenceFamily.long_allowed hk
  have hd : J ∣ t := H.aligned ht' hu'
  obtain ⟨ρ,hρ,hξ⟩ := M.gridInteger_exists t ξ
  have hx := gridPermutation_count hξ ht true g B J
  have hy := gridPermutation_count hξ ht false g B J
  obtain ⟨h₁,h₂⟩ := hcomp h hh' ξ good
  have hr := G.agrees_rows (B := B) U V D.hL hg h hh' ξ good
  refine ⟨?_,gridPermutation_fiber hξ ht true g hB.1 hJ hd,?_,?_,?_⟩
  · exact lt_of_lt_of_eq (M.localGridCounts hB.1 hJ ht hd _).1 hx.symm
  · exact fun i => (gridPermutation_fiber hξ ht false g hB.1 hJ hd i).trans (hy.trans hx.symm)
  · have he : (D.levelFamily n).T h.1 h ξ =
        M.windowEntries g t ξ (M.fromTest (U.fitTest V h.1)) D.V := by
      unfold ListResult.fitTest
      rw [← hU,← hV]
      rfl
    rw [he]
    exact M.gridMiddle_window_norm g ht ξ D.V h₁ h₂ (U.fitTest V h.1)
  · rw [hs]
    exact (M.gridMiddle_error hB H g ht' ξ (U.fitTest V h.1) (G.bound h ξ) hr hu hu').trans
      (mul_le_mul_of_nonneg_right hX (resolutionDecay_pos _ _).le)

end NilpotentActions.GradedModel.IncidenceGrid
end
