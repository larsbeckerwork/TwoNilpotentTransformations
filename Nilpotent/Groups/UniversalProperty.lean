module

public import Nilpotent.Groups.Actions
public import Nilpotent.Groups.IntegralModel

/-!
# Universal property
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace NilpotentActions

universe v u

abbrev freeClassKernel (d : ℕ) : Subgroup (FreeGroup Bool) :=
  (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries d

abbrev FreeClassGroup (d : ℕ) := FreeGroup Bool ⧸ freeClassKernel d

def freeClassGenerator (d : ℕ) (b : Bool) : FreeClassGroup d :=
  QuotientGroup.mk (FreeGroup.of b)

def freePairLift {G : Type*} [Group G] (U V : G) : FreeGroup Bool →* G :=
  let H := Subgroup.closure ({U,V} : Set G)
  H.subtype.comp (FreeGroup.lift (fun b => if b then
    ⟨V⁻¹, H.inv_mem (Subgroup.subset_closure (by simp))⟩ else
    ⟨U⁻¹, H.inv_mem (Subgroup.subset_closure (by simp))⟩))

theorem freePairLift_range {G : Type*} [Group G] (U V : G) :
    (freePairLift U V).range ≤ Subgroup.closure {U,V} := by
  rintro _ ⟨w, rfl⟩
  exact Subtype.property _

theorem freePairLift_kernel {G : Type*} [Group G] {U V : G} {d : ℕ}
    (h : ClassLE d {U,V}) : freeClassKernel d ≤ (freePairLift U V).ker := by
  have ht : (freeClassKernel d).map (freePairLift U V) ≤ ⊥ := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top]
    exact (Subgroup.lowerCentralSeries_mono d (freePairLift_range U V)).trans_eq h
  intro w hw
  change freePairLift U V w = 1
  exact ht ⟨w,hw,rfl⟩

/-- Evaluation on the universal class quotient. A coordinate model still needs to identify this quotient. -/
def freeClassAction {G : Type*} [Group G] {U V : G} {d : ℕ}
    (h : ClassLE d {U,V}) : FreeClassGroup d →* G :=
  QuotientGroup.lift (freeClassKernel d) (freePairLift U V) (freePairLift_kernel h)

theorem freeClassAction_x {G : Type*} [Group G] {U V : G} {d : ℕ} (h : ClassLE d {U,V}) :
    freeClassAction h (freeClassGenerator d false)⁻¹ = U := by
  rw [map_inv, freeClassGenerator, freeClassAction, QuotientGroup.lift_mk', freePairLift]
  simp

theorem freeClassAction_y {G : Type*} [Group G] {U V : G} {d : ℕ} (h : ClassLE d {U,V}) :
    freeClassAction h (freeClassGenerator d true)⁻¹ = V := by
  rw [map_inv, freeClassGenerator, freeClassAction, QuotientGroup.lift_mk', freePairLift]
  simp

theorem freeClassAction_preserves {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Equiv.Perm Ω} (hU : Preserves μ U) (hV : Preserves μ V) {d : ℕ}
    (h : ClassLE d {U,V}) (w : FreeClassGroup d) : Preserves μ (freeClassAction h w) := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective w
  rw [freeClassAction, QuotientGroup.lift_mk']
  apply preserves_of_mem_closure (s := {U,V}) ?_ (freePairLift_range U V ⟨v,rfl⟩)
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact hU
  · exact hV

/-- A concrete generated group realizes actions if evaluation sends its inverse generators to the two transformations. -/
def RealizesActions {Γ : Type v} [Group Γ] (d : ℕ) (X Y : Γ) : Prop :=
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (U V : Equiv.Perm Ω),
      Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∃ ρ : Γ →* Equiv.Perm Ω, ρ X⁻¹ = U ∧ ρ Y⁻¹ = V ∧ ∀ g, Preserves μ (ρ g)

theorem realizesActions_of_freeClassEquiv {Γ : Type v} [Group Γ] {d : ℕ} {X Y : Γ}
    (e : FreeClassGroup d ≃* Γ) (hx : e (freeClassGenerator d false) = X)
    (hy : e (freeClassGenerator d true) = Y) : RealizesActions.{v,u} d X Y := by
  intro Ω _ μ U V hU hV h
  refine ⟨(freeClassAction h).comp e.symm.toMonoidHom, ?_, ?_, ?_⟩
  · change freeClassAction h (e.symm X⁻¹) = U
    rw [map_inv, ← hx, MulEquiv.symm_apply_apply, freeClassAction_x]
  · change freeClassAction h (e.symm Y⁻¹) = V
    rw [map_inv, ← hy, MulEquiv.symm_apply_apply, freeClassAction_y]
  · intro g
    exact freeClassAction_preserves hU hV h (e.symm g)

end NilpotentActions
end

noncomputable section
open MeasureTheory
namespace NilpotentActions

section Cosets

variable {Γ Ω : Type*} [Group Γ] (H : Subgroup Γ)

def rightRepresentative (g : Γ) : Γ :=
  (@Quotient.mk Γ (QuotientGroup.rightRel H) g).out

theorem rightRepresentative_mul (h : H) (g : Γ) :
    rightRepresentative H ((h : Γ)*g) = rightRepresentative H g := by
  unfold rightRepresentative
  congr 1
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa [mul_inv_rev,mul_assoc] using H.inv_mem h.property

def cosetComponent (g : Γ) : H :=
  ⟨g*(rightRepresentative H g)⁻¹, QuotientGroup.rightRel_apply.mp
    (Quotient.exact (Quotient.out_eq (@Quotient.mk Γ (QuotientGroup.rightRel H) g)))⟩

/-- Evaluate at the subgroup element taking the chosen right coset representative to `g`. -/
def cosetOrbit (ρ : H →* Equiv.Perm Ω) (g : Γ) : Equiv.Perm Ω := ρ (cosetComponent H g)

theorem cosetOrbit_mul (ρ : H →* Equiv.Perm Ω) (h : H) (g : Γ) :
    cosetOrbit H ρ ((h : Γ)*g) = ρ h * cosetOrbit H ρ g := by
  have he : cosetComponent H ((h : Γ)*g) = h * cosetComponent H g := by
    apply Subtype.ext
    change (h : Γ)*g*(rightRepresentative H ((h : Γ)*g))⁻¹ = (h : Γ)*(g*(rightRepresentative H g)⁻¹)
    rw [rightRepresentative_mul,mul_assoc]
  rw [cosetOrbit,he,map_mul,cosetOrbit]

theorem cosetOrbit_preserves [MeasurableSpace Ω] (μ : Measure Ω) (ρ : H →* Equiv.Perm Ω)
    (hρ : ∀ h, Preserves μ (ρ h)) (g : Γ) : Preserves μ (cosetOrbit H ρ g) := hρ _

end Cosets

namespace GradedModel

variable {d : ℕ} (A : GradedModel d) [A.ProductLaws] [A.AxisLaws] {Ω : Type*}

def xAxisHom : Multiplicative ℤ →* A.Point ℤ where
  toFun t := A.xAxis t.toAdd
  map_one' := by change A.xAxis (0 : ℤ) = A.origin; ext i; simp [coordinateAxis,origin]
  map_mul' x y := A.xAxis_add x.toAdd y.toAdd

def yAxisHom : Multiplicative ℤ →* A.Point ℤ where
  toFun t := A.yAxis t.toAdd
  map_one' := by change A.yAxis (0 : ℤ) = A.origin; ext i; simp [coordinateAxis,origin]
  map_mul' x y := A.yAxis_add x.toAdd y.toAdd

theorem xAxis_neg_zpow (w : ℤ) : A.xAxis (-w) = (A.xAxis (-1 : ℤ))^w := by
  change A.xAxis (-w) = (A.xAxisHom (Multiplicative.ofAdd (-1 : ℤ)))^w
  rw [← map_zpow (A.xAxisHom) (Multiplicative.ofAdd (-1 : ℤ)) w]
  change _ = A.xAxis (w • (-1 : ℤ))
  simp [zsmul_eq_mul,mul_neg_one]

theorem yAxis_neg_zpow (w : ℤ) : A.yAxis (-w) = (A.yAxis (-1 : ℤ))^w := by
  change A.yAxis (-w) = (A.yAxisHom (Multiplicative.ofAdd (-1 : ℤ)))^w
  rw [← map_zpow (A.yAxisHom) (Multiplicative.ofAdd (-1 : ℤ)) w]
  change _ = A.yAxis (w • (-1 : ℤ))
  simp [zsmul_eq_mul,mul_neg_one]

/-- The two axial translations of the evaluation family agree with powers of the action generators. -/
structure OrbitFamily [MeasurableSpace Ω] (μ : Measure Ω) (U V : Equiv.Perm Ω) where
  eval : A.Point ℤ → Equiv.Perm Ω
  preserves : ∀ g, Preserves μ (eval g)
  x_shift : ∀ w g, eval (A.xAxis (-w : ℤ)*g) = U^w * eval g
  y_shift : ∀ w g, eval (A.yAxis (-w : ℤ)*g) = V^w * eval g

def OrbitFamily.ofSubgroup [MeasurableSpace Ω] (μ : Measure Ω) {H : Subgroup (A.Point ℤ)}
    (ρ : H →* Equiv.Perm Ω) (hρ : ∀ h, Preserves μ (ρ h))
    (hx : A.xAxis (-1 : ℤ) ∈ H) (hy : A.yAxis (-1 : ℤ) ∈ H) :
    A.OrbitFamily μ (ρ ⟨_,hx⟩) (ρ ⟨_,hy⟩) where
  eval := cosetOrbit H ρ
  preserves := cosetOrbit_preserves H μ ρ hρ
  x_shift w g := by
    rw [A.xAxis_neg_zpow]
    have h := cosetOrbit_mul H ρ ((⟨_,hx⟩ : H)^w) g
    rw [map_zpow] at h
    exact h
  y_shift w g := by
    rw [A.yAxis_neg_zpow]
    have h := cosetOrbit_mul H ρ ((⟨_,hy⟩ : H)^w) g
    rw [map_zpow] at h
    exact h

end GradedModel
end NilpotentActions
end

section
namespace NilpotentActions

section Group

variable {G : Type*} [Group G]

/-- The lower central series with the indexing in the manuscript, starting at `γ₁ = G`. -/
abbrev centralDepth (G : Type*) [Group G] (i : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries (i-1)

theorem centralDepth_one : centralDepth G 1 = ⊤ := rfl

theorem centralDepth_succ {i : ℕ} (hi : 0 < i) :
    centralDepth G (i+1) = ⁅centralDepth G i,(⊤ : Subgroup G)⁆ := by
  change (⊤ : Subgroup G).lowerCentralSeries (i+1-1) = _
  rw [show i+1-1 = (i-1)+1 by omega,Subgroup.lowerCentralSeries_succ]

theorem centralDepth_antitone : Antitone (centralDepth G) := fun _ _ hij =>
  (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.sub_le_sub_right hij _)

theorem triple_comm_le_of_rotate (A B C N : Subgroup G) [N.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ N) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have reduce (H : Subgroup G) : H ≤ N ↔ H.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    simp [q]
  rw [reduce,Subgroup.map_commutator,Subgroup.map_commutator]
  apply Subgroup.commutator_commutator_eq_bot_of_rotate
  · simpa only [Subgroup.map_commutator] using (reduce _).mp h₁
  · simpa only [Subgroup.map_commutator] using (reduce _).mp h₂

theorem triple_comm_le (A B C : Subgroup G) [A.Normal] [B.Normal] [C.Normal] :
    ⁅⁅A,B⁆,C⁆ ≤ ⁅⁅B,C⁆,A⁆ ⊔ ⁅⁅C,A⁆,B⁆ :=
  triple_comm_le_of_rotate A B C _ le_sup_left le_sup_right

theorem weight_comm_le {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ⁅centralDepth G i,centralDepth G j⁆ ≤ centralDepth G (i+j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases hj' : j = 0
    · subst j
      rw [centralDepth_one,centralDepth_succ hi]
    have hj₀ : 0 < j := Nat.pos_of_ne_zero hj'
    rw [centralDepth_succ hj₀,Subgroup.commutator_comm (centralDepth G i)]
    apply triple_comm_le_of_rotate
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G),← centralDepth_succ hi,
        show i+(j+1) = (i+1)+j by omega]
      exact ih (by omega) hj₀
    · rw [show i+(j+1) = (i+j)+1 by omega,centralDepth_succ (by omega : 0 < i+j)]
      exact Subgroup.commutator_mono (ih hi hj₀) le_rfl

end Group
end NilpotentActions
end

section
open scoped commutatorElement
namespace NilpotentActions

section Group

variable {G : Type*} [Group G]

abbrev centralNext (G : Type*) [Group G] (i : ℕ) : Subgroup (centralDepth G i) :=
  (centralDepth G (i+1)).subgroupOf (centralDepth G i)

abbrev CentralLayer (G : Type*) [Group G] (i : ℕ) := centralDepth G i ⧸ centralNext G i

def layerProj (i : ℕ) : centralDepth G i →* CentralLayer G i := QuotientGroup.mk' _

def layerInAmbient (i : ℕ) : CentralLayer G i →* G ⧸ centralDepth G (i+1) :=
  QuotientGroup.lift (centralNext G i)
    ((QuotientGroup.mk' (centralDepth G (i+1))).comp (centralDepth G i).subtype)
    (fun x hx => QuotientGroup.eq_one_iff _ |>.mpr hx)

theorem layerInAmbient_proj (i : ℕ) (x : centralDepth G i) :
    layerInAmbient i (layerProj i x) = QuotientGroup.mk' _ (x : G) := rfl

theorem layerInAmbient_injective (i : ℕ) : Function.Injective (layerInAmbient (G := G) i) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) a
  change layerInAmbient i (layerProj i x) = 1 at ha
  rw [layerInAmbient_proj] at ha
  exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff (x : G)).mp ha)

theorem layer_proj_central {i : ℕ} (hi : 0 < i) (x : centralDepth G i) (y : G) :
    Commute (QuotientGroup.mk' (centralDepth G (i+1)) (x : G))
      (QuotientGroup.mk' (centralDepth G (i+1)) y) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [centralDepth_succ hi]
  exact Subgroup.commutator_mem_commutator x.property (Subgroup.mem_top y)

theorem centralLayer_mul_comm {i : ℕ} (hi : 0 < i) (a b : CentralLayer G i) : a*b = b*a := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) b
  apply layerInAmbient_injective i
  change layerInAmbient i (layerProj i x*layerProj i y) = layerInAmbient i (layerProj i y*layerProj i x)
  simp only [map_mul,layerInAmbient_proj]
  exact (layer_proj_central hi x y).eq

def rawLayerBracket {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (x : centralDepth G i) (y : centralDepth G j) : centralDepth G (i+j) :=
  ⟨⁅(x : G),(y : G)⁆, weight_comm_le hi hj (Subgroup.commutator_mem_commutator x.property y.property)⟩

def bracketProj {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (x : centralDepth G i) (y : centralDepth G j) : CentralLayer G (i+j) :=
  layerProj _ (rawLayerBracket hi hj x y)

theorem layerInAmbient_bracketProj {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (x : centralDepth G i) (y : centralDepth G j) :
    layerInAmbient _ (bracketProj hi hj x y) =
      QuotientGroup.mk' _ ⁅(x : G),(y : G)⁆ := rfl

theorem bracketProj_mul_left {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a b : centralDepth G i) (c : centralDepth G j) :
    bracketProj hi hj (a*b) c = bracketProj hi hj a c*bracketProj hi hj b c := by
  apply layerInAmbient_injective (i+j)
  simp only [layerInAmbient_bracketProj,map_mul,Subgroup.coe_mul,
    commutatorElement_mul_left_eq_conj_mul,MulAut.conj_apply,map_inv]
  have h := layer_proj_central (show 0 < i+j by omega) (rawLayerBracket hi hj b c) (a : G)
  change Commute (QuotientGroup.mk' (centralDepth G (i+j+1)) ⁅(b : G),(c : G)⁆) _ at h
  rw [h.symm.eq,mul_inv_cancel_right]
  exact (layer_proj_central (show 0 < i+j by omega) (rawLayerBracket hi hj b c) ⁅(a : G),(c : G)⁆).eq

theorem bracketProj_mul_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (b c : centralDepth G j) :
    bracketProj hi hj a (b*c) = bracketProj hi hj a b*bracketProj hi hj a c := by
  apply layerInAmbient_injective (i+j)
  simp only [layerInAmbient_bracketProj,map_mul,Subgroup.coe_mul,
    commutatorElement_mul_right_eq_mul_conj,MulAut.conj_apply,map_inv]
  have h := layer_proj_central (show 0 < i+j by omega) (rawLayerBracket hi hj a c) (b : G)
  change Commute (QuotientGroup.mk' (centralDepth G (i+j+1)) ⁅(a : G),(c : G)⁆) _ at h
  have hc : _ * _ * _ = _ := calc
    _ = (QuotientGroup.mk' (centralDepth G (i+j+1)) ⁅(a : G),(c : G)⁆ * _) * _ := by rw [h.symm.eq]
    _ = _ := mul_inv_cancel_right _ _
  simpa only [mul_assoc] using congrArg (fun z =>
    QuotientGroup.mk' (centralDepth G (i+j+1)) ⁅(a : G),(b : G)⁆ * z) hc

theorem bracketProj_eq_one_of_left {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (ha : a ∈ centralNext G i) (b : centralDepth G j) :
    bracketProj hi hj a b = 1 := by
  apply layerInAmbient_injective (i+j)
  rw [map_one,layerInAmbient_bracketProj]
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [show i+j+1 = (i+1)+j by omega]
  exact weight_comm_le (by omega) hj (Subgroup.commutator_mem_commutator ha b.property)

theorem bracketProj_eq_one_of_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (b : centralDepth G j) (hb : b ∈ centralNext G j) :
    bracketProj hi hj a b = 1 := by
  apply layerInAmbient_injective (i+j)
  rw [map_one,layerInAmbient_bracketProj]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact weight_comm_le hi (by omega) (Subgroup.commutator_mem_commutator a.property hb)

def layerBracketLeft {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (b : centralDepth G j) :
    CentralLayer G i →* CentralLayer G (i+j) :=
  QuotientGroup.lift (centralNext G i)
    { toFun := fun a => bracketProj hi hj a b
      map_one' := by
        apply layerInAmbient_injective (i+j)
        simp [layerInAmbient_bracketProj,commutatorElement_one_left]
      map_mul' := fun a a' => bracketProj_mul_left hi hj a a' b }
    (fun a ha => bracketProj_eq_one_of_left hi hj a ha b)

theorem layerBracketLeft_proj {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (b : centralDepth G j) :
    layerBracketLeft hi hj b (layerProj i a) = bracketProj hi hj a b := rfl

/-- The commutator on the lower central series descends to each pair of layers. -/
def gradedBracket {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a : CentralLayer G i) :
    CentralLayer G j →* CentralLayer G (i+j) :=
  QuotientGroup.lift (centralNext G j)
    { toFun := fun b => layerBracketLeft hi hj b a
      map_one' := by
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) a
        change bracketProj hi hj x 1 = 1
        apply layerInAmbient_injective (i+j)
        simp [layerInAmbient_bracketProj,commutatorElement_one_right]
      map_mul' := by
        intro b c
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) a
        exact bracketProj_mul_right hi hj x b c }
    (fun b hb => by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) a
      exact bracketProj_eq_one_of_right hi hj x b hb)

theorem gradedBracket_proj_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : CentralLayer G i) (b : centralDepth G j) :
    gradedBracket hi hj a (layerProj j b) = layerBracketLeft hi hj b a := rfl

theorem gradedBracket_proj {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (b : centralDepth G j) :
    gradedBracket hi hj (layerProj i a) (layerProj j b) = bracketProj hi hj a b := rfl

theorem gradedBracket_mul_left {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a b : CentralLayer G i) (c : CentralLayer G j) :
    gradedBracket hi hj (a*b) c = gradedBracket hi hj a c*gradedBracket hi hj b c := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G j) c
  exact map_mul (layerBracketLeft hi hj y) a b

end Group
end NilpotentActions
end

section
open scoped commutatorElement
namespace NilpotentActions

section Group

variable {G : Type*} [Group G]

theorem gradedBracket_self {i : ℕ} (hi : 0 < i) (x : CentralLayer G i) : gradedBracket hi hi x x = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) x
  apply layerInAmbient_injective (i+i)
  change layerInAmbient _ (gradedBracket hi hi (layerProj i a) (layerProj i a)) = _
  rw [gradedBracket_proj,layerInAmbient_bracketProj,map_one,commutatorElement_self,map_one]

theorem bracketProj_conj_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (b : centralDepth G j) (g : G) :
    let b' : centralDepth G j := ⟨g*(b : G)*g⁻¹, Subgroup.Normal.conj_mem (H := centralDepth G j) _ b.property g⟩
    bracketProj hi hj a b' = bracketProj hi hj a b := by
  dsimp only
  set b' : centralDepth G j := ⟨g*(b : G)*g⁻¹, Subgroup.Normal.conj_mem (H := centralDepth G j) _ b.property g⟩
  have he : layerProj j b' = layerProj j b := by
    apply layerInAmbient_injective j
    rw [layerInAmbient_proj,layerInAmbient_proj]
    change QuotientGroup.mk' _ (g*(b : G)*g⁻¹) = _
    simp only [map_mul,map_inv]
    rw [(layer_proj_central hj b g).symm.eq,mul_inv_cancel_right]
  rw [← gradedBracket_proj,he,gradedBracket_proj]

theorem quotient_comm_conj_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth G i) (b : centralDepth G j) (g : G) (N : Subgroup G) [N.Normal]
    (hN : centralDepth G (i+j+1) ≤ N) :
    QuotientGroup.mk' N ⁅(a : G),g*(b : G)*g⁻¹⁆ = QuotientGroup.mk' N ⁅(a : G),(b : G)⁆ := by
  let q := QuotientGroup.map (centralDepth G (i+j+1)) N (MonoidHom.id G) hN
  have h := congrArg (fun z => q (layerInAmbient _ z)) (bracketProj_conj_right hi hj a b g)
  exact h

set_option maxHeartbeats 500000 in
theorem jacobi_commutators {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (a : centralDepth G i) (b : centralDepth G j) (c : centralDepth G k) :
    let q := QuotientGroup.mk' (centralDepth G (i+j+k+1))
    q ⁅⁅(a : G),(b : G)⁆,(c : G)⁆ * q ⁅⁅(b : G),(c : G)⁆,(a : G)⁆ *
      q ⁅⁅(c : G),(a : G)⁆,(b : G)⁆ = 1 := by
  let N := centralDepth G (i+j+k+1)
  let q := QuotientGroup.mk' N
  have h₁ := quotient_comm_conj_right (by omega : 0 < i+j) hk (rawLayerBracket hi hj a b) c b N le_rfl
  have h₂ := quotient_comm_conj_right (by omega : 0 < j+k) hi (rawLayerBracket hj hk b c) a c N
    (centralDepth_antitone (by omega))
  have h₃ := quotient_comm_conj_right (by omega : 0 < k+i) hj (rawLayerBracket hk hi c a) b a N
    (centralDepth_antitone (by omega))
  change q ⁅⁅(a : G),(b : G)⁆,(b : G)*(c : G)*(b : G)⁻¹⁆ = _ at h₁
  change q ⁅⁅(b : G),(c : G)⁆,(c : G)*(a : G)*(c : G)⁻¹⁆ = _ at h₂
  change q ⁅⁅(c : G),(a : G)⁆,(a : G)*(b : G)*(a : G)⁻¹⁆ = _ at h₃
  have hw := congrArg (fun x => q x) (commutatorElement_commutatorElement_conj_mul (a : G) (b : G) (c : G))
  simp only [map_mul,map_one] at hw
  rw [h₁,h₂,h₃] at hw
  exact hw

def layerCast {i j : ℕ} (h : i = j) : CentralLayer G i →* CentralLayer G j := h ▸ MonoidHom.id _

theorem layerInAmbient_cast_proj {i j : ℕ} (h : i = j) (a : centralDepth G i) :
    layerInAmbient j (layerCast h (layerProj i a)) = QuotientGroup.mk' (centralDepth G (j+1)) (a : G) := by
  subst j
  rfl

theorem gradedJacobi {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (x : CentralLayer G i) (y : CentralLayer G j) (z : CentralLayer G k) :
    gradedBracket (by omega : 0 < i+j) hk (gradedBracket hi hj x y) z *
      layerCast (by omega : j+k+i = i+j+k) (gradedBracket (by omega : 0 < j+k) hi (gradedBracket hj hk y z) x) *
      layerCast (by omega : k+i+j = i+j+k) (gradedBracket (by omega : 0 < k+i) hj (gradedBracket hk hi z x) y) = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G j) y
  obtain ⟨c,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G k) z
  apply layerInAmbient_injective (i+j+k)
  simp only [show ∀ l (u : centralDepth G l), QuotientGroup.mk' (centralNext G l) u = layerProj l u from fun _ _ => rfl,
    gradedBracket_proj, bracketProj, map_mul, map_one, layerInAmbient_proj, layerInAmbient_cast_proj]
  exact jacobi_commutators hi hj hk a b c

end Group
end NilpotentActions
end

noncomputable section
open scoped DirectSum commutatorElement
namespace NilpotentActions

section Graded

variable {G : Type*} [Group G]

instance centralLayerCommGroup (i : ℕ) : CommGroup (CentralLayer G i) where
  mul_comm a b := by
    by_cases hi : 0 < i
    · exact centralLayer_mul_comm hi a b
    · have he : i = 0 := by omega
      subst i
      apply layerInAmbient_injective 0
      change (_ : G ⧸ (⊤ : Subgroup G)) = _
      letI := QuotientGroup.subsingleton_quotient_top (G := G)
      exact Subsingleton.elim _ _

abbrev LayerAdd (G : Type*) [Group G] (i : ℕ) := Additive (CentralLayer G i)
abbrev GradedCentral (G : Type*) [Group G] := ⨁ i : ℕ, LayerAdd G i

def layerPairRight (i j : ℕ) (a : LayerAdd G i) : LayerAdd G j →+ LayerAdd G (i+j) :=
  if h : 0 < i ∧ 0 < j then (gradedBracket h.1 h.2 a.toMul).toAdditive else 0

theorem layerPairRight_apply {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a : LayerAdd G i) (b : LayerAdd G j) :
    layerPairRight i j a b = Additive.ofMul (gradedBracket hi hj a.toMul b.toMul) := by
  rw [layerPairRight,dif_pos ⟨hi,hj⟩]
  rfl

def layerPair (i j : ℕ) : LayerAdd G i →+ LayerAdd G j →+ LayerAdd G (i+j) where
  toFun a := layerPairRight i j a
  map_zero' := by
    apply AddMonoidHom.ext
    intro b
    by_cases h : 0 < i ∧ 0 < j
    · rw [layerPairRight_apply h.1 h.2]
      obtain ⟨c,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G j) (b.toMul)
      change Additive.ofMul (gradedBracket h.1 h.2 1 (layerProj j c)) = 0
      rw [gradedBracket_proj_right,map_one]
      rfl
    · simp [layerPairRight,h]
  map_add' a b := by
    apply AddMonoidHom.ext
    intro c
    by_cases h : 0 < i ∧ 0 < j
    · simp only [AddMonoidHom.add_apply,layerPairRight_apply h.1 h.2]
      exact congrArg Additive.ofMul (gradedBracket_mul_left h.1 h.2 a.toMul b.toMul c.toMul)
    · simp [layerPairRight,h]

theorem layerPair_apply {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a : LayerAdd G i) (b : LayerAdd G j) :
    layerPair i j a b = Additive.ofMul (gradedBracket hi hj a.toMul b.toMul) := layerPairRight_apply hi hj a b

theorem layerPair_apply_of_zero_left {j : ℕ} (a : LayerAdd G 0) (b : LayerAdd G j) : layerPair 0 j a b = 0 := by
  change layerPairRight 0 j a b = 0
  simp [layerPairRight]

theorem layerPair_apply_of_zero_right {i : ℕ} (a : LayerAdd G i) (b : LayerAdd G 0) : layerPair i 0 a b = 0 := by
  change layerPairRight i 0 a b = 0
  simp [layerPairRight]

def layerInclude (i : ℕ) : LayerAdd G i →+ GradedCentral G := DirectSum.of _ i

def centralBracketLeft (i : ℕ) : LayerAdd G i →+ GradedCentral G →+ GradedCentral G where
  toFun a := DirectSum.toAddMonoid fun j => (layerInclude (i+j)).comp (layerPair i j a)
  map_zero' := by
    apply DirectSum.addHom_ext
    intro j b
    change (DirectSum.toAddMonoid _ (DirectSum.of _ j b) : GradedCentral G) = 0
    simp [DirectSum.toAddMonoid_of]
  map_add' a b := by
    apply DirectSum.addHom_ext
    intro j c
    simp only [AddMonoidHom.add_apply,DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply,map_add]

def centralBracketHom : GradedCentral G →+ GradedCentral G →+ GradedCentral G :=
  DirectSum.toAddMonoid centralBracketLeft

theorem centralBracketHom_of (i j : ℕ) (a : LayerAdd G i) (b : LayerAdd G j) :
    centralBracketHom (layerInclude i a) (layerInclude j b) = layerInclude (i+j) (layerPair i j a b) := by
  simp only [centralBracketHom,layerInclude,DirectSum.toAddMonoid_of]
  change DirectSum.toAddMonoid _ (DirectSum.of _ j b) = _
  simp only [DirectSum.toAddMonoid_of,AddMonoidHom.comp_apply,layerInclude]

theorem layerInclude_cast {i j : ℕ} (h : i = j) (x : LayerAdd G i) :
    layerInclude j ((layerCast h).toAdditive x) = layerInclude i x := by
  subst j
  rfl

theorem gradedBracket_skew {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a : CentralLayer G i) (b : CentralLayer G j) :
    layerCast (Nat.add_comm j i) (gradedBracket hj hi b a) = (gradedBracket hi hj a b)⁻¹ := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G i) a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (centralNext G j) b
  apply layerInAmbient_injective (i+j)
  change layerInAmbient _ (layerCast _ (gradedBracket hj hi (layerProj j y) (layerProj i x))) =
    layerInAmbient _ (gradedBracket hi hj (layerProj i x) (layerProj j y))⁻¹
  rw [gradedBracket_proj,gradedBracket_proj,map_inv,layerInAmbient_bracketProj]
  unfold bracketProj
  rw [layerInAmbient_cast_proj,← map_inv]
  exact congrArg (QuotientGroup.mk' _) ((commutatorElement_inv (x : G) (y : G)).symm)

theorem centralBracketHom_of_skew (i j : ℕ) (a : LayerAdd G i) (b : LayerAdd G j) :
    centralBracketHom (layerInclude i a) (layerInclude j b) = -centralBracketHom (layerInclude j b) (layerInclude i a) := by
  rw [centralBracketHom_of,centralBracketHom_of]
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · rw [layerPair_apply hi hj,layerPair_apply hj hi]
      have he := congrArg (fun z : CentralLayer G (i+j) => layerInclude (i+j) (Additive.ofMul z))
        (gradedBracket_skew hi hj a.toMul b.toMul)
      change layerInclude (i+j) ((layerCast (Nat.add_comm j i)).toAdditive (Additive.ofMul (gradedBracket hj hi b.toMul a.toMul))) =
        layerInclude (i+j) (-Additive.ofMul (gradedBracket hi hj a.toMul b.toMul)) at he
      rw [layerInclude_cast,map_neg] at he
      simpa only [neg_neg] using (congrArg Neg.neg he).symm
    · have h : j = 0 := by omega
      subst j
      simp [layerPair_apply_of_zero_left,layerPair_apply_of_zero_right]
  · have h : i = 0 := by omega
    subst i
    simp [layerPair_apply_of_zero_left,layerPair_apply_of_zero_right]

@[simp] theorem centralBracketHom_zero_left (a : GradedCentral G) : centralBracketHom 0 a = 0 := by
  rw [map_zero]
  rfl

@[simp] theorem centralBracketHom_zero_right (a : GradedCentral G) : centralBracketHom a 0 = 0 := map_zero _

theorem centralBracketHom_add_left (a b c : GradedCentral G) :
    centralBracketHom (a+b) c = centralBracketHom a c+centralBracketHom b c := by
  rw [map_add]
  rfl

theorem centralBracketHom_add_right (a b c : GradedCentral G) :
    centralBracketHom a (b+c) = centralBracketHom a b+centralBracketHom a c := map_add _ _ _

theorem centralBracketHom_skew (a b : GradedCentral G) : centralBracketHom a b = -centralBracketHom b a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | of j y => exact centralBracketHom_of_skew i j x y
    | add b c hb hc =>
      rw [centralBracketHom_add_right,centralBracketHom_add_left,hb,hc]
      abel
  | add a b ha hb =>
    rw [centralBracketHom_add_left,centralBracketHom_add_right,ha,hb]
    abel

theorem centralBracketHom_self (a : GradedCentral G) : centralBracketHom a a = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    change centralBracketHom (layerInclude i x) (layerInclude i x) = 0
    rw [centralBracketHom_of]
    by_cases hi : 0 < i
    · rw [layerPair_apply hi hi,gradedBracket_self]
      exact map_zero _
    · have he : i = 0 := by omega
      subst i
      rw [layerPair_apply_of_zero_left,map_zero]
  | add a b ha hb =>
    simp only [centralBracketHom_add_left,centralBracketHom_add_right,ha,hb,zero_add,add_zero]
    rw [centralBracketHom_skew a b]
    abel

def centralJacobiForm (a b c : GradedCentral G) : GradedCentral G :=
  centralBracketHom (centralBracketHom a b) c + centralBracketHom (centralBracketHom b c) a +
    centralBracketHom (centralBracketHom c a) b

theorem centralJacobiForm_of (i j k : ℕ) (a : LayerAdd G i) (b : LayerAdd G j) (c : LayerAdd G k) :
    centralJacobiForm (layerInclude i a) (layerInclude j b) (layerInclude k c) = 0 := by
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · by_cases hk : 0 < k
      · let u := gradedBracket (by omega : 0 < i+j) hk (gradedBracket hi hj a.toMul b.toMul) c.toMul
        let v := gradedBracket (by omega : 0 < j+k) hi (gradedBracket hj hk b.toMul c.toMul) a.toMul
        let w := gradedBracket (by omega : 0 < k+i) hj (gradedBracket hk hi c.toMul a.toMul) b.toMul
        have h := congrArg (fun x : CentralLayer G (i+j+k) => layerInclude _ (Additive.ofMul x))
          (gradedJacobi hi hj hk a.toMul b.toMul c.toMul)
        change layerInclude (i+j+k) (Additive.ofMul u+
          (layerCast (by omega : j+k+i = i+j+k)).toAdditive (Additive.ofMul v)+
          (layerCast (by omega : k+i+j = i+j+k)).toAdditive (Additive.ofMul w)) = layerInclude _ 0 at h
        simp only [map_add,layerInclude_cast,map_zero] at h
        unfold centralJacobiForm
        simp only [centralBracketHom_of,layerPair_apply hi hj,layerPair_apply hj hk,layerPair_apply hk hi]
        rw [layerPair_apply (by omega : 0 < i+j) hk,layerPair_apply (by omega : 0 < j+k) hi,
          layerPair_apply (by omega : 0 < k+i) hj]
        exact h
      · have he : k = 0 := by omega
        subst k
        simp [centralJacobiForm,centralBracketHom_of,layerPair_apply_of_zero_left,layerPair_apply_of_zero_right]
    · have he : j = 0 := by omega
      subst j
      simp [centralJacobiForm,centralBracketHom_of,layerPair_apply_of_zero_left,layerPair_apply_of_zero_right]
  · have he : i = 0 := by omega
    subst i
    simp [centralJacobiForm,centralBracketHom_of,layerPair_apply_of_zero_left,layerPair_apply_of_zero_right]

theorem centralJacobiForm_zero (a b c : GradedCentral G) : centralJacobiForm a b c = 0 := by
  have hadd₁ (x y b c : GradedCentral G) :
      centralJacobiForm (x+y) b c = centralJacobiForm x b c+centralJacobiForm y b c := by
    simp only [centralJacobiForm,centralBracketHom_add_left,centralBracketHom_add_right]
    abel
  have hadd₂ (a x y c : GradedCentral G) :
      centralJacobiForm a (x+y) c = centralJacobiForm a x c+centralJacobiForm a y c := by
    simp only [centralJacobiForm,centralBracketHom_add_left,centralBracketHom_add_right]
    abel
  have hadd₃ (a b x y : GradedCentral G) :
      centralJacobiForm a b (x+y) = centralJacobiForm a b x+centralJacobiForm a b y := by
    simp only [centralJacobiForm,centralBracketHom_add_left,centralBracketHom_add_right]
    abel
  induction a using DirectSum.induction_on with
  | zero => simp [centralJacobiForm]
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp [centralJacobiForm]
    | of j y =>
      induction c using DirectSum.induction_on with
      | zero => simp [centralJacobiForm]
      | of k z => exact centralJacobiForm_of i j k x y z
      | add a b ha hb => rw [hadd₃,ha,hb,zero_add]
    | add a b ha hb => rw [hadd₂,ha,hb,zero_add]
  | add a b ha hb => rw [hadd₁,ha,hb,zero_add]

/-- The lower central layers form a Lie ring with the bracket induced from group commutators. -/
instance : LieRing (GradedCentral G) where
  bracket a b := centralBracketHom a b
  add_lie := centralBracketHom_add_left
  lie_add := centralBracketHom_add_right
  lie_self := centralBracketHom_self
  leibniz_lie x y z := by
    have h₁ := centralBracketHom_skew (centralBracketHom y z) x
    have h₂ : centralBracketHom (centralBracketHom z x) y = centralBracketHom y (centralBracketHom x z) := by
      rw [centralBracketHom_skew (centralBracketHom z x) y,centralBracketHom_skew z x,map_neg,neg_neg]
    change centralBracketHom x (centralBracketHom y z) =
      centralBracketHom (centralBracketHom x y) z+centralBracketHom y (centralBracketHom x z)
    have h := centralJacobiForm_zero x y z
    rw [centralJacobiForm,h₁,h₂] at h
    rw [← sub_eq_zero]
    convert congrArg Neg.neg h using 1 <;> abel

end Graded
end NilpotentActions
end

noncomputable section
open scoped Lie commutatorElement
namespace NilpotentActions

open WordAlgebra

theorem nil_le_lex (w : List Bool) : [] ≤ w := by
  cases w with
  | nil => rfl
  | cons b w => exact (show ([] : List Bool) < b::w from List.Lex.nil).le

section Span

variable {L : Type*} [LieRing L] (X : Bool → L)

theorem lyndonSpan_initial_lie {i j : ℕ} {a b : L}
    (ha : a ∈ lyndonSpanFrom X i []) (hb : b ∈ lyndonSpanFrom X j []) :
    ⁅a,b⁆ ∈ lyndonSpanFrom X (i+j) [] := by
  let S := lyndonSpanFrom X (i+j) []
  refine Submodule.span_induction₂ (p := fun a b _ _ => ⁅a,b⁆ ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro a b ⟨u,hu,ulen,_,rfl⟩ ⟨v,hv,vlen,_,rfl⟩
    rcases lt_trichotomy u v with h | h | h
    · have hm := lyndonSpan X u v hu hv h
      rw [ulen,vlen] at hm
      exact lyndonSpanFrom_mono X (nil_le_lex _) hm
    · subst v
      simp only [lie_self]
      exact S.zero_mem
    · have hm := lyndonSpan X v u hv hu h
      rw [ulen,vlen,Nat.add_comm j i] at hm
      simpa only [lie_skew] using S.neg_mem (lyndonSpanFrom_mono X (nil_le_lex _) hm)
  · intro y _; rw [zero_lie]; exact S.zero_mem
  · intro x _; rw [lie_zero]; exact S.zero_mem
  · intro a b c _ _ _ ha hb
    simpa only [add_lie] using S.add_mem ha hb
  · intro a b c _ _ _ hb hc
    simpa only [lie_add] using S.add_mem hb hc
  · intro r a b _ _ h
    simpa only [zsmul_lie] using S.smul_mem r h
  · intro r a b _ _ h
    simpa only [lie_zsmul] using S.smul_mem r h

end Span

section Free

abbrev FreePair := FreeGroup Bool

def freeLayerVector (j : ℕ) (g : centralDepth FreePair j) : GradedCentral FreePair :=
  layerInclude j (Additive.ofMul (layerProj j g))

theorem freeLayerVector_one (j : ℕ) : freeLayerVector j 1 = 0 := by
  unfold freeLayerVector
  rw [map_one]
  exact map_zero _

theorem freeLayerVector_mul (j : ℕ) (a b : centralDepth FreePair j) :
    freeLayerVector j (a*b) = freeLayerVector j a+freeLayerVector j b := by
  unfold freeLayerVector
  rw [map_mul]
  exact map_add (layerInclude (G := FreePair) j) (Additive.ofMul (layerProj j a)) (Additive.ofMul (layerProj j b))

theorem freeLayerVector_inv (j : ℕ) (a : centralDepth FreePair j) :
    freeLayerVector j a⁻¹ = -freeLayerVector j a := by
  unfold freeLayerVector
  rw [map_inv]
  exact map_neg (layerInclude (G := FreePair) j) (Additive.ofMul (layerProj j a))

def freeWholeElement (g : FreePair) : centralDepth FreePair 1 := ⟨g, by rw [centralDepth_one]; exact Subgroup.mem_top g⟩

def freeLayerLetter (b : Bool) : GradedCentral FreePair := freeLayerVector 1 (freeWholeElement (FreeGroup.of b))

def freeLyndonSpan (j : ℕ) : Submodule ℤ (GradedCentral FreePair) := lyndonSpanFrom freeLayerLetter j []

theorem freeLayerLetter_mem (b : Bool) : freeLayerLetter b ∈ freeLyndonSpan 1 := by
  apply Submodule.subset_span
  refine ⟨[b],isLyndon_singleton b,rfl,nil_le_lex _,?_⟩
  rw [lyndonValue]
  rfl

theorem freeLayerVector_one_mem (a : FreePair) : freeLayerVector 1 (freeWholeElement a) ∈ freeLyndonSpan 1 := by
  induction a using FreeGroup.induction_on with
  | one =>
    change freeLayerVector 1 1 ∈ _
    rw [freeLayerVector_one]
    exact Submodule.zero_mem _
  | of b => exact freeLayerLetter_mem b
  | inv_of b hb =>
    change freeLayerVector 1 (freeWholeElement (FreeGroup.of b))⁻¹ ∈ _
    rw [freeLayerVector_inv]
    exact Submodule.neg_mem _ hb
  | mul a b ha hb =>
    change freeLayerVector 1 (freeWholeElement a*freeWholeElement b) ∈ _
    rw [freeLayerVector_mul]
    exact Submodule.add_mem _ ha hb

theorem freeLayerVector_bracket {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (a : centralDepth FreePair i) (b : centralDepth FreePair j) :
    ⁅freeLayerVector i a,freeLayerVector j b⁆ = freeLayerVector (i+j) (rawLayerBracket hi hj a b) := by
  change centralBracketHom (layerInclude i _) (layerInclude j _) = _
  rw [centralBracketHom_of,layerPair_apply hi hj]
  change layerInclude (i+j) (Additive.ofMul (gradedBracket hi hj (layerProj i a) (layerProj j b))) = _
  rw [gradedBracket_proj]
  rfl

/-- The integral span of the Lyndon brackets contains every class of the free group's lower central series. -/
theorem gradedGenerated (j : ℕ) (hj : 0 < j) (g : centralDepth FreePair j) :
    freeLayerVector j g ∈ freeLyndonSpan j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      exact freeLayerVector_one_mem g.val
    have hj' : 0 < j := Nat.pos_of_ne_zero hz
    let s : Set FreePair := {x | ∃ a ∈ centralDepth FreePair j, ∃ b ∈ (⊤ : Subgroup FreePair), ⁅a,b⁆ = x}
    have he : centralDepth FreePair (j+1) = Subgroup.closure s := by
      rw [centralDepth_succ hj']
      rfl
    let P (x : FreePair) (hx : x ∈ Subgroup.closure s) : Prop :=
      freeLayerVector (j+1) ⟨x,he.symm.le hx⟩ ∈ freeLyndonSpan (j+1)
    have hP (x : FreePair) (hx : x ∈ Subgroup.closure s) : P x hx := by
      refine Subgroup.closure_induction (p := P) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a,ha,b,_,rfl⟩
        have h := lyndonSpan_initial_lie freeLayerLetter (ih hj' ⟨a,ha⟩) (freeLayerVector_one_mem b)
        rw [freeLayerVector_bracket hj' Nat.zero_lt_one] at h
        exact h
      · change freeLayerVector (j+1) 1 ∈ _
        rw [freeLayerVector_one]
        exact Submodule.zero_mem _
      · intro a b ha hb hA hB
        change freeLayerVector (j+1) (⟨a,he.symm.le ha⟩*⟨b,he.symm.le hb⟩) ∈ _
        rw [freeLayerVector_mul]
        exact Submodule.add_mem _ hA hB
      · intro a ha hA
        change freeLayerVector (j+1) (⟨a,he.symm.le ha⟩ : centralDepth FreePair (j+1))⁻¹ ∈ _
        rw [freeLayerVector_inv]
        exact Submodule.neg_mem _ hA
    exact hP g.val (he.le g.property)

end Free
end NilpotentActions
end

noncomputable section
open Finset Multiplicative
open scoped commutatorElement
namespace NilpotentActions.WordAlgebra

open GradedModel (BracketTree)

theorem startsAt_bchWord_depth {k : ℕ} (d : ℕ) {a b : Algebra} (ha : StartsAt k a) (hb : StartsAt k b) :
    StartsAt k (bchWord d a b) := by
  apply startsAt_logTrunc_degree
  have h₁ := startsAt_expSubOne d ha
  have h₂ := startsAt_expSubOne d hb
  rw [show expTrunc d a*expTrunc d b-1 = (expTrunc d a-1)*(expTrunc d b-1)+(expTrunc d a-1)+(expTrunc d b-1) by noncomm_ring]
  exact (((h₁.mul h₂).mono (by omega)).add h₁).add h₂

variable {d : ℕ} (hd : 1 ≤ d)

def rationalDepth (j : ℕ) (hj : j ≤ d+1) : Subgroup ((integralLyndonModel hd).Point ℚ) where
  carrier := {p | StartsAt j (tensorImage hd p)}
  one_mem' := by
    change StartsAt j (lyndonCoordinateWord d (dividedCoordinates hd ((integralLyndonModel hd).origin)))
    rw [dividedCoordinates_origin,map_zero]
    simp [StartsAt]
  mul_mem' {a b} ha hb := by
    apply (startsAt_bchWord_depth d ha hb).of_truncate_eq hj
    rw [tensorImage_mul,truncate_bchWord]
  inv_mem' {a} ha := by
    change StartsAt j (tensorImage hd a⁻¹)
    rw [tensorImage_inv]
    exact ha.neg

theorem rationalDepth_comm {i j : ℕ} (hi : i ≤ d+1) (hj : j ≤ d+1) (hij : i+j ≤ d+1) :
    ⁅rationalDepth hd i hi,rationalDepth hd j hj⁆ ≤ rationalDepth hd (i+j) hij := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  apply (startsAt_logTrunc_degree d (tensorCommutatorDelta_startsAt d ha hb)).of_truncate_eq hij
  exact tensorImage_commutator_log hd a b

def latticeDepth (j : ℕ) (hj : j ≤ d+1) : Subgroup ((integralLyndonModel hd).Point ℤ) :=
  (rationalDepth hd j hj).comap ((integralLyndonModel hd).coefficientHom (Int.castRingHom ℚ))

theorem latticeDepth_comm {i j : ℕ} (hi : i ≤ d+1) (hj : j ≤ d+1) (hij : i+j ≤ d+1) :
    ⁅latticeDepth hd i hi,latticeDepth hd j hj⁆ ≤ latticeDepth hd (i+j) hij := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  let f := (integralLyndonModel hd).coefficientHom (Int.castRingHom ℚ)
  change f ⁅a,b⁆ ∈ rationalDepth hd (i+j) hij
  rw [map_commutatorElement]
  exact rationalDepth_comm hd hi hj hij (Subgroup.commutator_mem_commutator ha hb)

def evalFreeLyndon : FreeGroup Bool →* (integralLyndonModel hd).Point ℤ :=
  FreeGroup.lift fun b => (integralLyndonModel hd).coordinateAxis (if b then yLyndon hd else xLyndon hd) (1 : ℤ)

theorem evalFreeLyndon_maps_depth (j : ℕ) (hj : 0 < j) (hjd : j ≤ d+1) :
    (centralDepth (FreeGroup Bool) j).map (evalFreeLyndon hd) ≤ latticeDepth hd j hjd := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      intro a _
      exact tensorImage_startsAt hd _
    have hj' : 0 < j := Nat.pos_of_ne_zero hz
    have hd' : j ≤ d+1 := by omega
    rw [centralDepth_succ hj',Subgroup.map_commutator]
    apply (Subgroup.commutator_mono (ih hj' hd') _).trans
      (latticeDepth_comm hd hd' (show 1 ≤ d+1 by omega) hjd)
    intro a _
    exact tensorImage_startsAt hd _

theorem dividedCoordinates_eq_zero_below {j : ℕ} {p : (integralLyndonModel hd).Point ℚ}
    (h : StartsAt j (tensorImage hd p)) (i : LyndonIndex d) (hi : lyndonWeight i < j) :
    dividedCoordinates hd p i = 0 := by
  have hz : StartsAt (lyndonWeight i+1) (tensorImage hd p-0) := by
    rw [sub_zero]
    exact h.mono hi
  have e := readGradedCoordinate_congr (i := i) hz
  change readGradedCoordinate i (lyndonCoordinateWord d (dividedCoordinates hd p)) = readGradedCoordinate i 0 at e
  rw [readGradedCoordinate_coordinateWord] at e
  simpa [readGradedCoordinate] using e

theorem latticeDepth_coord_eq_zero_below {j : ℕ} {hjd : j ≤ d+1} {p : (integralLyndonModel hd).Point ℤ}
    (hp : p ∈ latticeDepth hd j hjd) (i : LyndonIndex d) (hi : lyndonWeight i < j) : p.coord i = 0 := by
  let φ := (integralLyndonModel hd).coefficientHom (Int.castRingHom ℚ)
  have h := dividedCoordinates_eq_zero_below hd (p := φ p) hp i hi
  have hD : (commonDenominator (bchCorrection d) : ℚ) ≠ 0 := by
    exact_mod_cast (commonDenominator_pos (bchCorrection d)).ne'
  change ((commonDenominator (bchCorrection d) : ℚ)^(lyndonWeight i-1))⁻¹*(p.coord i : ℚ) = 0 at h
  have hz := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero _ hD))
  exact_mod_cast hz

theorem evalFreeLyndon_coord_eq_zero_below {j : ℕ} (hj : 0 < j) (hjd : j ≤ d+1)
    {g : FreeGroup Bool} (hg : g ∈ centralDepth (FreeGroup Bool) j)
    (i : LyndonIndex d) (hi : lyndonWeight i < j) : (evalFreeLyndon hd g).coord i = 0 :=
  latticeDepth_coord_eq_zero_below hd (evalFreeLyndon_maps_depth hd j hj hjd ⟨g,hg,rfl⟩) i hi

theorem evalFreeLyndon_kills_last (g : FreeGroup Bool) (hg : g ∈ freeClassKernel d) : evalFreeLyndon hd g = 1 := by
  apply GradedModel.Point.ext
  funext i
  change (evalFreeLyndon hd g).coord i = 0
  apply evalFreeLyndon_coord_eq_zero_below hd (j := d+1) (by omega) le_rfl
  · exact hg
  · exact Nat.lt_succ_of_le i.property.2

def evalFreeClassLyndon : FreeClassGroup d →* (integralLyndonModel hd).Point ℤ :=
  QuotientGroup.lift (freeClassKernel d) (evalFreeLyndon hd) (fun g hg => evalFreeLyndon_kills_last hd g hg)

theorem integralCorrection_eval_zero (i : LyndonIndex d) :
    ((integralLyndonModel hd).correction i).eval₂ (Int.castRingHom ℤ) 0 = 0 := by
  let p := (integralLyndonModel hd).correction i
  have hzero : p.coeff 0 = 0 := by
    by_contra! h
    obtain ⟨⟨j,hj⟩,_⟩ := (integralLyndonModel hd).mixed i 0 h
    exact hj rfl
  change MvPolynomial.eval₂ (Int.castRingHom ℤ) 0 p = 0
  change MvPolynomial.eval₂Hom (Int.castRingHom ℤ) 0 p = 0
  rw [MvPolynomial.eval₂Hom_zero]
  change ((p.coeff 0 : ℤ) : ℤ) = 0
  simpa only [Int.cast_id] using hzero

def rawEvalLead (i : LyndonIndex d) : centralDepth (FreeGroup Bool) (lyndonWeight i) →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd ((evalFreeLyndon hd g).coord i)
  map_one' := by change Multiplicative.ofAdd ((evalFreeLyndon hd 1).coord i) = _; rw [map_one]; rfl
  map_mul' a b := by
    change Multiplicative.ofAdd ((evalFreeLyndon hd ((a : FreeGroup Bool)*b)).coord i) = _
    rw [map_mul]
    apply Multiplicative.ofAdd.injective.eq_iff.mpr
    change _ + _ + ((integralLyndonModel hd).correction i).eval₂ (Int.castRingHom ℤ)
      (Sum.elim (evalFreeLyndon hd a).coord (evalFreeLyndon hd b).coord) = _ + _
    have he : ((integralLyndonModel hd).correction i).eval₂ (Int.castRingHom ℤ)
        (Sum.elim (evalFreeLyndon hd a).coord (evalFreeLyndon hd b).coord) = 0 := by
      have hi : lyndonWeight i ≤ d := i.property.2
      rw [← integralCorrection_eval_zero hd i]
      apply GradedModel.correction_eval_congr_below
      rintro (j|j) hj
      · exact evalFreeLyndon_coord_eq_zero_below hd (lyndonWeight_pos i) (by omega) a.property j hj
      · exact evalFreeLyndon_coord_eq_zero_below hd (lyndonWeight_pos i) (by omega) b.property j hj
    rw [he,add_zero]
    rfl

def evalLead (i : LyndonIndex d) : CentralLayer (FreeGroup Bool) (lyndonWeight i) →* Multiplicative ℤ :=
  QuotientGroup.lift _ (rawEvalLead hd i) (fun g hg => by
    change (evalFreeLyndon hd g).coord i = 0
    exact evalFreeLyndon_coord_eq_zero_below hd (Nat.succ_pos _) (Nat.succ_le_succ i.property.2) hg i (Nat.lt_succ_self _))

end NilpotentActions.WordAlgebra
end

noncomputable section
open scoped Lie commutatorElement DirectSum
open Finset
namespace NilpotentActions.WordAlgebra

open GradedModel (BracketTree)

def freeTreeWord : BracketTree → FreePair
  | .x => FreeGroup.of false
  | .y => FreeGroup.of true
  | .bracket a b => ⁅freeTreeWord a,freeTreeWord b⁆

def freeTreeLie : BracketTree → GradedCentral FreePair
  | .x => freeLayerLetter false
  | .y => freeLayerLetter true
  | .bracket a b => ⁅freeTreeLie a,freeTreeLie b⁆

def freeTreeRepresentative (t : BracketTree) : centralDepth FreePair t.leaves where
  val := freeTreeWord t
  property := by
    induction t with
    | x => exact (freeWholeElement (FreeGroup.of false)).property
    | y => exact (freeWholeElement (FreeGroup.of true)).property
    | bracket a b ha hb =>
      exact weight_comm_le (bracketTree_leaves_pos a) (bracketTree_leaves_pos b)
        (Subgroup.commutator_mem_commutator ha hb)

theorem freeTreeLie_eq (t : BracketTree) : freeTreeLie t = freeLayerVector t.leaves (freeTreeRepresentative t) := by
  induction t with
  | x => rfl
  | y => rfl
  | bracket a b ha hb =>
    rw [freeTreeLie,ha,hb,freeLayerVector_bracket (bracketTree_leaves_pos a) (bracketTree_leaves_pos b)]
    rfl

theorem freeTreeLie_standard (w : List Bool) (h : IsLyndon w) :
    freeTreeLie (standardBracketTree w h) = lyndonValue freeLayerLetter w h := by
  rw [standardBracketTree,lyndonValue]
  by_cases hlong : 1 < w.length
  · rw [dif_pos hlong,dif_pos hlong]
    let s := chooseStandardSplit w h hlong
    change ⁅freeTreeLie (standardBracketTree s.left s.leftLyndon),freeTreeLie (standardBracketTree s.right s.rightLyndon)⁆ = _
    rw [freeTreeLie_standard s.left s.leftLyndon,freeTreeLie_standard s.right s.rightLyndon]
  · rw [dif_neg hlong,dif_neg hlong]
    cases w with
    | nil => exact (h.1 rfl).elim
    | cons b l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by
        change ¬ 1 < l.length+1 at hlong
        omega)
      subst l
      cases b <;> rfl
termination_by w.length
decreasing_by
  · exact s.left_length_lt
  · exact s.right_length_lt

def freeLyndonRepresentative (w : List Bool) (h : IsLyndon w) : centralDepth FreePair w.length :=
  ⟨freeTreeWord (standardBracketTree w h), (standardBracketTree_eval w h).1 ▸
    (freeTreeRepresentative (standardBracketTree w h)).property⟩

theorem freeLayerVector_eq_of_val_eq {i j : ℕ} (h : i = j) (a : centralDepth FreePair i)
    (b : centralDepth FreePair j) (hab : a.val = b.val) : freeLayerVector i a = freeLayerVector j b := by
  subst j
  congr 1
  exact Subtype.ext hab

theorem freeLayerVector_lyndonRepresentative (w : List Bool) (h : IsLyndon w) :
    freeLayerVector w.length (freeLyndonRepresentative w h) = lyndonValue freeLayerLetter w h := by
  rw [← freeTreeLie_standard,freeTreeLie_eq]
  exact freeLayerVector_eq_of_val_eq (standardBracketTree_eval w h).1.symm _ _ rfl

variable {d : ℕ} (hd : 1 ≤ d)

theorem evalFreeLyndon_freeTreeWord (t : BracketTree) :
    evalFreeLyndon hd (freeTreeWord t) = (integralLyndonModel hd).bracketValue t (fun _ => 1) := by
  induction t with
  | x => simp [freeTreeWord,evalFreeLyndon,GradedModel.bracketValue,BracketTree.evaluate,integralLyndonModel]
  | y => simp [freeTreeWord,evalFreeLyndon,GradedModel.bracketValue,BracketTree.evaluate,integralLyndonModel]
  | bracket a b ha hb =>
    rw [freeTreeWord,map_commutatorElement,ha,hb]
    rfl

theorem evalFreeLyndon_lyndonRepresentative (i j : LyndonIndex d) (hj : lyndonWeight j ≤ lyndonWeight i) :
    (evalFreeLyndon hd (freeLyndonRepresentative i.val i.property.1)).coord j =
      if j = i then (commonDenominator (bchCorrection d) : ℤ)^(lyndonWeight i-1) else 0 := by
  classical
  let M := integralLyndonModel hd
  let t := standardBracketTree i.val i.property.1
  have he : evalFreeLyndon hd (freeLyndonRepresentative i.val i.property.1) = M.bracketValue t (fun _ => 1) :=
    evalFreeLyndon_freeTreeWord hd t
  let φ := Int.castRingHom ℚ
  have hmap := M.map_bracketValue φ t (fun _ => (1 : ℤ))
  have hp := congrArg (fun p : M.Point ℚ => p.coord j) hmap
  change ((M.bracketValue t (fun _ => (1 : ℤ))).coord j : ℚ) = (M.bracketValue t (fun _ => (1 : ℚ))).coord j at hp
  rw [rational_bracketWitness hd i _ j hj] at hp
  rw [he]
  by_cases hji : j = i
  · rw [if_pos hji] at hp ⊢
    simp only [prod_const_one,mul_one] at hp
    exact_mod_cast hp
  · rw [if_neg hji] at hp ⊢
    exact_mod_cast hp

def gradedCoordinateTest (i : LyndonIndex d) : GradedCentral FreePair →ₗ[ℤ] ℤ :=
  (evalLead hd i).toAdditiveLeft.toIntLinearMap.comp
    (DirectSum.component ℤ ℕ (LayerAdd FreePair) (lyndonWeight i))

theorem gradedCoordinateTest_layerVector (i : LyndonIndex d) (g : centralDepth FreePair (lyndonWeight i)) :
    gradedCoordinateTest hd i (freeLayerVector (lyndonWeight i) g) = (evalFreeLyndon hd g).coord i := by
  unfold gradedCoordinateTest freeLayerVector layerInclude
  rw [LinearMap.comp_apply]
  change (evalLead hd i).toAdditiveLeft.toIntLinearMap
    (DirectSum.component ℤ ℕ (LayerAdd FreePair) (lyndonWeight i)
      (DirectSum.lof ℤ ℕ (LayerAdd FreePair) (lyndonWeight i) (Additive.ofMul (layerProj (lyndonWeight i) g)))) = _
  rw [DirectSum.component.lof_self]
  rfl

theorem gradedCoordinateTest_layerVector_eq (i : LyndonIndex d) {j : ℕ} (h : j = lyndonWeight i)
    (g : centralDepth FreePair j) : gradedCoordinateTest hd i (freeLayerVector j g) = (evalFreeLyndon hd g).coord i := by
  subst j
  exact gradedCoordinateTest_layerVector hd i g

abbrev LyndonLayerIndex (j : ℕ) := {w : List Bool // IsLyndon w ∧ w.length = j}

def LyndonLayerIndex.up {j : ℕ} (i : LyndonLayerIndex j) (h : j ≤ d) : LyndonIndex d :=
  ⟨i.val,i.property.1,i.property.2.trans_le h⟩

def layerLyndonFamily {j : ℕ} (i : LyndonLayerIndex j) : GradedCentral FreePair := lyndonValue freeLayerLetter i.val i.property.1

theorem freeLyndonSpan_eq_range (j : ℕ) :
    freeLyndonSpan j = LinearMap.range (Finsupp.linearCombination ℤ (layerLyndonFamily (j := j))) := by
  rw [Finsupp.range_linearCombination]
  have hset : {x | ∃ (w : List Bool) (hw : IsLyndon w), w.length = j ∧ [] ≤ w ∧
      lyndonValue freeLayerLetter w hw = x} = Set.range (layerLyndonFamily (j := j)) := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨w,hw,hl,_,rfl⟩
      exact ⟨⟨w,hw,hl⟩,rfl⟩
    · rintro ⟨⟨w,hw,hl⟩,rfl⟩
      exact ⟨w,hw,hl,nil_le_lex _,rfl⟩
  rw [freeLyndonSpan,lyndonSpanFrom,hset]

open scoped Classical in
theorem gradedCoordinateTest_layerLyndon {j : ℕ} (hjd : j ≤ d) (i k : LyndonLayerIndex j) :
    gradedCoordinateTest hd (i.up hjd) (layerLyndonFamily k) =
      if i = k then (commonDenominator (bchCorrection d) : ℤ)^(j-1) else 0 := by
  have hlen : lyndonWeight (i.up hjd) ≤ lyndonWeight (k.up hjd) := by
    change i.val.length ≤ k.val.length
    rw [i.property.2,k.property.2]
  rw [layerLyndonFamily,← freeLayerVector_lyndonRepresentative,gradedCoordinateTest_layerVector_eq]
  · have he := evalFreeLyndon_lyndonRepresentative hd (k.up hjd) (i.up hjd) hlen
    change (evalFreeLyndon hd (freeLyndonRepresentative k.val k.property.1)).coord (i.up hjd) = _ at he
    rw [he,show lyndonWeight (k.up hjd) = j from k.property.2]
    have hEq : (i.up hjd = k.up hjd) ↔ i = k :=
      ⟨fun hz => Subtype.ext (congrArg (fun t : LyndonIndex d => t.val) hz), fun hz => congrArg (fun t => t.up hjd) hz⟩
    simp [hEq]
  · change k.val.length = i.val.length
    rw [i.property.2,k.property.2]

open scoped Classical in
theorem gradedCoordinateTest_combination {j : ℕ} (hjd : j ≤ d) (i : LyndonLayerIndex j) (c : LyndonLayerIndex j →₀ ℤ) :
    gradedCoordinateTest hd (i.up hjd) (Finsupp.linearCombination ℤ layerLyndonFamily c) =
      c i * (commonDenominator (bchCorrection d) : ℤ)^(j-1) := by
  rw [Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [map_sum,Finset.sum_eq_single i]
  · rw [map_zsmul,gradedCoordinateTest_layerLyndon,if_pos rfl,zsmul_eq_mul]
    rfl
  · intro k _ hk
    rw [map_zsmul,gradedCoordinateTest_layerLyndon,if_neg hk.symm,smul_zero]
  · intro hi
    simp [Finsupp.notMem_support_iff.mp hi]

theorem evalFreeLyndon_kernel_le_depth {g : FreePair} (hg : evalFreeLyndon hd g = 1)
    (j : ℕ) (hj : 0 < j) (hjd : j ≤ d+1) : g ∈ centralDepth FreePair j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      exact (freeWholeElement g).property
    have hj' : 0 < j := Nat.pos_of_ne_zero hz
    have hd' : j ≤ d := by omega
    let a : centralDepth FreePair j := ⟨g,ih hj' (by omega)⟩
    have hm := gradedGenerated j hj' a
    rw [freeLyndonSpan_eq_range] at hm
    obtain ⟨c,hc⟩ := hm
    have hD : (commonDenominator (bchCorrection d) : ℤ) ≠ 0 := by
      exact_mod_cast (commonDenominator_pos (bchCorrection d)).ne'
    have hc₀ (i : LyndonLayerIndex j) : c i = 0 := by
      have h := congrArg (gradedCoordinateTest hd (i.up hd')) hc
      rw [gradedCoordinateTest_combination,gradedCoordinateTest_layerVector_eq hd (i.up hd') i.property.2.symm] at h
      change c i*(commonDenominator (bchCorrection d) : ℤ)^(j-1) = (evalFreeLyndon hd g).coord (i.up hd') at h
      rw [hg] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hD)
    have hc' : c = 0 := Finsupp.ext hc₀
    rw [hc',map_zero] at hc
    have hp : layerProj j a = 1 := by
      have h : (layerInclude j) (0 : LayerAdd FreePair j) = layerInclude j (Additive.ofMul (layerProj j a)) :=
        (map_zero (layerInclude (G := FreePair) j)).trans hc
      exact ((DirectSum.of_injective j) h).symm
    exact (QuotientGroup.eq_one_iff a).mp hp

theorem evalFreeClassLyndon_injective : Function.Injective (evalFreeClassLyndon hd) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change evalFreeLyndon hd g = 1 at hx
  exact (QuotientGroup.eq_one_iff g).mpr (evalFreeLyndon_kernel_le_depth hd hx (d+1) (by omega) le_rfl)

def xGenerator : (integralLyndonModel hd).Point ℤ := (integralLyndonModel hd).coordinateAxis (xLyndon hd) 1

def yGenerator : (integralLyndonModel hd).Point ℤ := (integralLyndonModel hd).coordinateAxis (yLyndon hd) 1

def generatedAxisSubgroup : Subgroup ((integralLyndonModel hd).Point ℤ) := Subgroup.closure {xGenerator hd,yGenerator hd}

theorem evalFreeLyndon_false : evalFreeLyndon hd (FreeGroup.of false) = xGenerator hd := by
  simp [evalFreeLyndon,xGenerator]

theorem evalFreeLyndon_true : evalFreeLyndon hd (FreeGroup.of true) = yGenerator hd := by
  simp [evalFreeLyndon,yGenerator]

theorem evalFreeLyndon_range_eq : (evalFreeLyndon hd).range = generatedAxisSubgroup hd := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    induction g using FreeGroup.induction_on with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | of b =>
      cases b
      · rw [evalFreeLyndon_false]; exact Subgroup.subset_closure (by simp)
      · rw [evalFreeLyndon_true]; exact Subgroup.subset_closure (by simp)
    | inv_of b h => rw [map_inv]; exact Subgroup.inv_mem _ h
    | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  · apply (Subgroup.closure_le (evalFreeLyndon hd).range).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact ⟨FreeGroup.of false,evalFreeLyndon_false hd⟩
    · exact ⟨FreeGroup.of true,evalFreeLyndon_true hd⟩

theorem evalFreeClassLyndon_range_eq : (evalFreeClassLyndon hd).range = generatedAxisSubgroup hd := by
  rw [← evalFreeLyndon_range_eq hd]
  ext g
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨QuotientGroup.mk v,rfl⟩

def freeClassLyndonEquiv : FreeClassGroup d ≃* generatedAxisSubgroup hd :=
  MulEquiv.ofBijective ((evalFreeClassLyndon hd).codRestrict (generatedAxisSubgroup hd)
    (fun w => (evalFreeClassLyndon_range_eq hd).le ⟨w,rfl⟩))
    ⟨fun _ _ e => evalFreeClassLyndon_injective hd (congrArg (fun p : generatedAxisSubgroup hd => p.val) e), fun g => by
      obtain ⟨w,hw⟩ := (evalFreeClassLyndon_range_eq hd).symm.le g.property
      exact ⟨w,Subtype.ext hw⟩⟩

theorem freeClassLyndonEquiv_x : (freeClassLyndonEquiv hd (freeClassGenerator d false)).val = xGenerator hd :=
  evalFreeLyndon_false hd

theorem freeClassLyndonEquiv_y : (freeClassLyndonEquiv hd (freeClassGenerator d true)).val = yGenerator hd :=
  evalFreeLyndon_true hd

end NilpotentActions.WordAlgebra
end
