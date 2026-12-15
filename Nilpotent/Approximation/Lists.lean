module

public import Nilpotent.Operators.WeightedIncidence

/-!
# Lists
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

structure ListParameters where
  K : ℝ
  δ : ℝ
  R : ℕ
  β : ℝ
  lambdaMin : ℝ

def listParams (θ p : ℝ) : ListParameters :=
  let K := 16*θ^(-p)
  let δ := K^(-(4*p))
  ⟨K,δ,⌈8*(δ⁻¹)^2⌉₊,8*(K⁻¹)^2,K^(-(p*(4*p+1)))⟩

theorem listParams_bounds {θ p : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hp : 0 < p) :
    let P := listParams θ p
    16 ≤ P.K ∧ 0 < P.δ ∧ P.δ ≤ 1 ∧ 0 < P.β ∧ 0 < P.lambdaMin ∧
      (P.δ⁻¹)^2/(P.R : ℝ)+(P.K⁻¹)^2/P.β ≤ 1/4 ∧ (P.R : ℝ)*P.δ ≤ 9*P.K^(4*p) := by
  dsimp only [listParams]
  let K := 16*θ^(-p)
  let δ := K^(-(4*p))
  let R := ⌈8*(δ⁻¹)^2⌉₊
  let β := 8*(K⁻¹)^2
  have hK : 16 ≤ K := by
    unfold K
    conv_lhs => rw [← mul_one (16 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ₁ (neg_nonpos.mpr hp.le)) (by norm_num)
  have hK₁ : 1 ≤ K := by linarith
  have hK₀ : 0 < K := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK₁ (by linarith)
  have hβ : 0 < β := by unfold β; positivity
  have hR : 8*(δ⁻¹)^2 ≤ (R : ℝ) := Nat.le_ceil _
  have hR' : (R : ℝ) < 8*(δ⁻¹)^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hR₀ : 0 < (R : ℝ) := lt_of_lt_of_le (by positivity) hR
  change 16 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧ 0 < K^(-(p*(4*p+1))) ∧
    (δ⁻¹)^2/(R : ℝ)+(K⁻¹)^2/β ≤ 1/4 ∧ (R : ℝ)*δ ≤ 9*K^(4*p)
  refine ⟨hK,hδ,hδ₁,hβ,by positivity,?_,?_⟩
  · have h₁ : (δ⁻¹)^2/(R : ℝ) ≤ 1/8 := by
      apply (div_le_iff₀ hR₀).mpr
      linarith
    have h₂ : (K⁻¹)^2/β = 1/8 := by unfold β; field_simp
    linarith
  · have hδinv : δ⁻¹ = K^(4*p) := by unfold δ; rw [Real.rpow_neg hK₀.le,inv_inv]
    have hδle : δ ≤ δ⁻¹ := hδ₁.trans ((one_le_inv₀ hδ).mpr hδ₁)
    calc
      _ ≤ (8*(δ⁻¹)^2+1)*δ := mul_le_mul_of_nonneg_right hR'.le hδ.le
      _ = 8*δ⁻¹+δ := by field_simp
      _ ≤ 9*δ⁻¹ := by linarith
      _ = _ := by rw [hδinv]

structure IncidenceListState (X Y : Type*) where
  activeX : X → Bool
  activeY : Y → Bool
  reportedX : X → Bool
  reportedY : Y → Bool
  pairs : List ((X → ℂ) × (Y → ℂ))
  additions : ℕ
  active_reportedX : ∀ x, activeX x = true → reportedX x = true
  active_reportedY : ∀ y, activeY y = true → reportedY y = true
  additions_eq_length : additions = pairs.length

def IncidenceListState.initial (X Y : Type*) : IncidenceListState X Y where
  activeX := fun _ => true
  activeY := fun _ => true
  reportedX := fun _ => true
  reportedY := fun _ => true
  pairs := []
  additions := 0
  active_reportedX := fun _ _ => rfl
  active_reportedY := fun _ _ => rfl
  additions_eq_length := rfl

def IncidenceListState.residual {X Y : Type*} (S : IncidenceListState X Y)
    (H : X → Y → ℂ) (x : X) (y : Y) : ℂ :=
  if S.activeX x && S.activeY y then H x y-(S.pairs.map (fun p => p.1 x*p.2 y)).sum else 0

theorem cellCost_sum_children {E X Y C : Type*} (S : IncidenceListState X Y) (H : X → Y → ℂ)
    (x : E → X) (y : E → Y) (μ : E → ℝ) (children : Finset C) (edges : C → Finset E)
    (h : (↑children : Set C).PairwiseDisjoint edges) :
    (∑ e ∈ children.biUnion edges, μ e*‖S.residual H (x e) (y e)‖^2) =
      ∑ c ∈ children, ∑ e ∈ edges c, μ e*‖S.residual H (x e) (y e)‖^2 := by
  exact sum_biUnion h

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

def fibreEnergy (μ : X → Y → ℝ) (R : X → Y → ℂ) (x : X) : ℝ := ∑ y, μ x y*‖R x y‖^2

def residualEnergy (μ : X → Y → ℝ) (R : X → Y → ℂ) : ℝ := ∑ x, fibreEnergy μ R x

def deletedRows (μ : X → Y → ℝ) (ρ : X → ℝ) (K : ℝ) (R : X → Y → ℂ) : Finset X :=
  univ.filter fun x => K^2*ρ x < fibreEnergy μ R x

def deleteRows (D : Finset X) (R : X → Y → ℂ) (x : X) (y : Y) : ℂ :=
  if x ∈ D then 0 else R x y

theorem fibreEnergy_deleteRows (μ : X → Y → ℝ) (R : X → Y → ℂ) (D : Finset X) (x : X) :
    fibreEnergy μ (deleteRows D R) x = if x ∈ D then 0 else fibreEnergy μ R x := by
  by_cases h : x ∈ D <;> simp [fibreEnergy,deleteRows,h]

theorem deleteActive_rows (μ : X → Y → ℝ) (ρ : X → ℝ) (K : ℝ) (R : X → Y → ℂ)
    (hρ : ∀ x, 0 ≤ ρ x) (hMarginal : ∀ x, ∑ y, μ x y ≤ ρ x) :
    let D := deletedRows μ ρ K R
    let R' := deleteRows D R
    (∀ x, fibreEnergy μ R' x ≤ K^2*ρ x) ∧
    K^2*(∑ x ∈ D, ρ x) ≤ residualEnergy μ R-residualEnergy μ R' ∧
    (∑ x ∈ D, ∑ y, μ x y) ≤ ∑ x ∈ D, ρ x := by
  dsimp only
  let D := deletedRows μ ρ K R
  let R' := deleteRows D R
  have hh (x : X) : x ∈ D ↔ K^2*ρ x < fibreEnergy μ R x := by simp [D,deletedRows]
  refine ⟨?_,?_,sum_le_sum (fun x _ => hMarginal x)⟩
  · intro x
    rw [fibreEnergy_deleteRows]
    split
    · exact mul_nonneg (sq_nonneg _) (hρ x)
    · rename_i hn
      exact le_of_not_gt (fun h => hn ((hh x).mpr h))
  · have hDrop : residualEnergy μ R-residualEnergy μ R' = ∑ x ∈ D, fibreEnergy μ R x := by
      unfold residualEnergy
      rw [← sum_sub_distrib]
      calc
        _ = ∑ x : X, if x ∈ D then fibreEnergy μ R x else 0 := by
          apply sum_congr rfl
          intro x _
          rw [fibreEnergy_deleteRows]
          by_cases hx : x ∈ D <;> simp [hx]
        _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hDrop,mul_sum]
    exact sum_le_sum fun x hx => ((hh x).mp hx).le

theorem fibreEnergy_mono_mask (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    {R R' : X → Y → ℂ} (h : ∀ x y, ‖R' x y‖ ≤ ‖R x y‖) (x : X) :
    fibreEnergy μ R' x ≤ fibreEnergy μ R x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x y) _) (hμ x y)

def IncidenceListState.deleteX (S : IncidenceListState X Y) (D : Finset X) : IncidenceListState X Y :=
  { S with
    activeX := fun x => if x ∈ D then false else S.activeX x
    active_reportedX := by
      intro x hx
      apply S.active_reportedX x
      by_cases h : x ∈ D <;> simp_all }

theorem IncidenceListState.residual_deleteX (S : IncidenceListState X Y) (D : Finset X)
    (H : X → Y → ℂ) : (S.deleteX D).residual H = deleteRows D (S.residual H) := by
  funext x y
  by_cases hx : x ∈ D <;> simp [IncidenceListState.residual,IncidenceListState.deleteX,deleteRows,hx]

theorem deleteActive (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y) (ρX : X → ℝ) (ρY : Y → ℝ)
    (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y) (K : ℝ) (R : X → Y → ℂ)
    (hx : ∀ x, ∑ y, μ x y ≤ ρX x) (hy : ∀ y, ∑ x, μ x y ≤ ρY y) :
    let D₁ := deletedRows μ ρX K R
    let R₁ := deleteRows D₁ R
    let D₂ := deletedRows (fun y x => μ x y) ρY K (fun y x => R₁ x y)
    let R₂ (x : X) (y : Y) := deleteRows D₂ (fun y x => R₁ x y) y x
    (∀ x, fibreEnergy μ R₂ x ≤ K^2*ρX x) ∧
    (∀ y, fibreEnergy (fun y x => μ x y) (fun y x => R₂ x y) y ≤ K^2*ρY y) ∧
    K^2*((∑ x ∈ D₁, ρX x)+(∑ y ∈ D₂, ρY y)) ≤ residualEnergy μ R-residualEnergy μ R₂ ∧
    (∑ x ∈ D₁, ∑ y, μ x y)+(∑ y ∈ D₂, ∑ x, μ x y) ≤ (∑ x ∈ D₁, ρX x)+(∑ y ∈ D₂, ρY y) := by
  dsimp only
  let D₁ := deletedRows μ ρX K R
  let R₁ := deleteRows D₁ R
  let D₂ := deletedRows (fun y x => μ x y) ρY K (fun y x => R₁ x y)
  let R₂ (x : X) (y : Y) := deleteRows D₂ (fun y x => R₁ x y) y x
  obtain ⟨hX,hCostX,hMassX⟩ := deleteActive_rows μ ρX K R hρX hx
  obtain ⟨hY,hCostY,hMassY⟩ := deleteActive_rows (fun y x => μ x y) ρY K (fun y x => R₁ x y) hρY hy
  have hFlip (P : X → Y → ℂ) : residualEnergy (fun y x => μ x y) (fun y x => P x y) = residualEnergy μ P :=
    sum_comm
  refine ⟨fun x => (fibreEnergy_mono_mask μ hμ (R := R₁) (R' := R₂) (fun x y => ?_) x).trans (hX x),
    hY,?_,add_le_add hMassX hMassY⟩
  · by_cases h : y ∈ D₂ <;> simp [R₂,deleteRows,h]
  · change K^2*((∑ x ∈ D₁, ρX x)+(∑ y ∈ D₂, ρY y)) ≤ residualEnergy μ R-residualEnergy μ R₂
    change K^2*(∑ x ∈ D₁, ρX x) ≤ residualEnergy μ R-residualEnergy μ R₁ at hCostX
    change K^2*(∑ y ∈ D₂, ρY y) ≤ residualEnergy (fun y x => μ x y) (fun y x => R₁ x y) -
      residualEnergy (fun y x => μ x y) (fun y x => R₂ x y) at hCostY
    rw [hFlip,hFlip] at hCostY
    linarith [add_le_add hCostX hCostY]

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

def testCorrelation (μ : X → Y → ℝ) (R : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) : ℂ :=
  ∑ x, ∑ y, (μ x y : ℂ)*R x y*star (f x)*g y

def IncidenceListState.appendTest (S : IncidenceListState X Y) (δ : ℝ) (f : X → ℂ) (g : Y → ℂ) :
    IncidenceListState X Y :=
  { S with
    pairs := S.pairs ++ [(fun x => (δ : ℂ)*f x,fun y => star (g y))]
    additions := S.additions+1
    additions_eq_length := by simp [S.additions_eq_length] }

theorem IncidenceListState.appendTest_residual (S : IncidenceListState X Y) (δ : ℝ)
    (f : X → ℂ) (g : Y → ℂ) (H : X → Y → ℂ)
    (hf : ∀ x, S.activeX x = false → f x = 0) (hg : ∀ y, S.activeY y = false → g y = 0) (x : X) (y : Y) :
    (S.appendTest δ f g).residual H x y = S.residual H x y - (δ : ℂ)*f x*star (g y) := by
  cases hx : S.activeX x <;> cases hy : S.activeY y <;>
    simp [IncidenceListState.appendTest,IncidenceListState.residual,hx,hy,hf,hg,List.map_append,List.sum_append] <;> ring

private theorem rotate_complex_witness {z : ℂ} (hz : z ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (star a*z).re = ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let a := z/(‖z‖ : ℂ)
  refine ⟨a,?_,?_⟩
  · unfold a
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
  · have he : (star z)*z = ((‖z‖^2 : ℝ) : ℂ) := by
      rw [mul_comm,show star z = (starRingEnd ℂ) z by rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have he' : star a*z = (‖z‖ : ℂ) := by
      unfold a
      change (starRingEnd ℂ) (z / (‖z‖ : ℂ))*z = _
      rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,← Complex.star_def,he,
        Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]
    rw [he',Complex.ofReal_re]

theorem boundedTest_witness (S : IncidenceListState X Y) (H : X → Y → ℂ) (μ : X → Y → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ¬ ∀ f : X → ℂ, ∀ g : Y → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖testCorrelation μ (S.residual H) f g‖ ≤ δ) :
    ∃ f : X → ℂ, ∃ g : Y → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      (∀ x, S.activeX x = false → f x = 0) ∧ (∀ y, S.activeY y = false → g y = 0) ∧
      δ < (testCorrelation μ (S.residual H) f g).re := by
  push_neg at h
  obtain ⟨f,g,hf,hg,hFail⟩ := h
  let z := testCorrelation μ (S.residual H) f g
  obtain ⟨a,ha,ha'⟩ := rotate_complex_witness (norm_pos_iff.mp (hδ.trans_lt hFail))
  let F (x : X) := if S.activeX x then a*f x else 0
  let G (y : Y) := if S.activeY y then g y else 0
  refine ⟨F,G,?_,?_,?_,?_,?_⟩
  · intro x
    unfold F
    split <;> simp [hf,norm_mul,ha]
  · intro y
    unfold G
    split <;> simp [hg]
  · intro x hx
    simp [F,hx]
  · intro y hy
    simp [G,hy]
  · have he : testCorrelation μ (S.residual H) F G = star a*z := by
      simp only [testCorrelation,z,mul_sum]
      apply sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      cases hx : S.activeX x <;> cases hy : S.activeY y <;>
        simp [F,G,IncidenceListState.residual,hx,hy,star_mul] <;> ring
    rw [he,ha']
    exact hFail

theorem appendWitness (S : IncidenceListState X Y) (H : X → Y → ℂ) (μ : X → Y → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hμ : ∀ x y, 0 ≤ μ x y) (hProb : (∑ x, ∑ y, μ x y) = 1)
    (f : X → ℂ) (g : Y → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hfx : ∀ x, S.activeX x = false → f x = 0) (hgy : ∀ y, S.activeY y = false → g y = 0)
    (h : δ < (testCorrelation μ (S.residual H) f g).re) :
    residualEnergy μ ((S.appendTest δ f g).residual H) < residualEnergy μ (S.residual H)-δ^2 := by
  let R := S.residual H
  let P (x : X) (y : Y) := f x*star (g y)
  have hP (x : X) (y : Y) : ‖P x y‖ ≤ 1 := by
    unfold P
    rw [norm_mul,norm_star]
    exact (mul_le_mul (hf x) (hg y) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hSum : (∑ x, ∑ y, μ x y*‖P x y‖^2) ≤ 1 := by
    rw [← hProb]
    apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    exact mul_le_of_le_one_right (hμ x y) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hP x y) 2)
  have hSq (x : X) (y : Y) :
      ‖(S.appendTest δ f g).residual H x y‖^2 =
        ‖R x y‖^2 - 2*δ*(R x y*star (P x y)).re+δ^2*‖P x y‖^2 := by
    rw [S.appendTest_residual δ f g H hfx hgy,mul_assoc]
    change ‖R x y - (δ : ℂ)*P x y‖^2 = _
    rw [norm_sub_sq (𝕜 := ℂ),RCLike.inner_apply',norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le,mul_pow]
    have hre : RCLike.re ((starRingEnd ℂ) (R x y)*((δ : ℂ)*P x y)) = δ*(R x y*star (P x y)).re := by
      change (star (R x y)*((δ : ℂ)*P x y)).re = _
      rw [show star (R x y)*((δ : ℂ)*P x y) = (δ : ℂ)*(star (R x y)*P x y) by ring,
        Complex.re_ofReal_mul,← Complex.conj_re (R x y*star (P x y))]
      simp [Complex.star_def]
    rw [hre]
    ring
  have hRe : (testCorrelation μ R f g).re = ∑ x, ∑ y, μ x y*(R x y*star (P x y)).re := by
    change Complex.reCLM (∑ x, ∑ y, (μ x y : ℂ)*R x y*star (f x)*g y) = _
    unfold P
    simp only [map_sum,star_mul,star_star,Complex.reCLM_apply]
    apply sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show (μ x y : ℂ)*R x y*star (f x)*g y = (μ x y : ℂ)*(R x y*(g y*star (f x))) by ring]
    rw [Complex.re_ofReal_mul]
  calc
    _ = residualEnergy μ R - 2*δ*(testCorrelation μ R f g).re+
        δ^2*(∑ x, ∑ y, μ x y*‖P x y‖^2) := by
      unfold residualEnergy fibreEnergy
      rw [hRe]
      have hh (x : X) (y : Y) : μ x y*‖(S.appendTest δ f g).residual H x y‖^2 =
          μ x y*‖R x y‖^2 - (2*δ)*(μ x y*(R x y*star (P x y)).re)+δ^2*(μ x y*‖P x y‖^2) := by
        rw [hSq]
        ring
      simp_rw [hh,sum_add_distrib,sum_sub_distrib,← mul_sum]
    _ ≤ residualEnergy μ R - 2*δ*(testCorrelation μ R f g).re+δ^2*1 := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hSum (sq_nonneg _)) _
    _ < _ := by nlinarith [mul_pos hδ (sub_pos.mpr h)]

end NilpotentActions
end

noncomputable section
open scoped Classical
namespace NilpotentActions

inductive CellPassStop where
  | accepted
  | excludedMass
  | additionLimit
  deriving DecidableEq

inductive CellOperationKind where
  | prune
  | append
  deriving DecidableEq

structure CellOperation (S : Type*) where
  kind : CellOperationKind
  incoming : S
  outgoing : S

structure CellPassResult (S : Type*) where
  stop : CellPassStop
  state : S
  log : List (CellOperation S)

structure CellPassData (S : Type*) where
  count : S → ℕ
  excludedMass : S → ℝ
  fibreBound : S → Prop
  boundedTests : S → Prop
  prune : S → S
  append : ∀ s, ¬ boundedTests s → S
  prune_count : ∀ s, count (prune s) = count s
  prune_fibre : ∀ s, fibreBound (prune s)
  append_count : ∀ s hs, count (append s hs) = count s+1

def processCellWithFuel {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ) : ℕ → S → CellPassResult S
  | 0, s => ⟨.additionLimit,s,[]⟩
  | n+1, s =>
    let p := D.prune s
    let a₀ : CellOperation S := ⟨.prune,s,p⟩
    if β < D.excludedMass p then ⟨.excludedMass,p,[a₀]⟩
    else if h : D.boundedTests p then ⟨.accepted,p,[a₀]⟩
    else
      let q := D.append p h
      let a₁ : CellOperation S := ⟨.append,p,q⟩
      if R ≤ D.count q then ⟨.additionLimit,q,[a₀,a₁]⟩
      else
        let next := processCellWithFuel D R β n q
        { next with log := a₀ :: a₁ :: next.log }

def processCell {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ) (s : S) : CellPassResult S :=
  processCellWithFuel D R β (R-D.count s) s

theorem processCellWithFuel_sound {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ)
    (n : ℕ) (s : S) (hFuel : R ≤ D.count s+n) :
    let out := processCellWithFuel D R β n s
    match out.stop with
    | .accepted => D.fibreBound out.state ∧ D.boundedTests out.state ∧ D.excludedMass out.state ≤ β
    | .excludedMass => β < D.excludedMass out.state
    | .additionLimit => R ≤ D.count out.state := by
  induction n generalizing s with
  | zero => simpa [processCellWithFuel] using hFuel
  | succ n ih =>
    by_cases hm : β < D.excludedMass (D.prune s)
    · simpa [processCellWithFuel,hm] using hm
    · by_cases hTest : D.boundedTests (D.prune s)
      · simpa [processCellWithFuel,hm,hTest] using And.intro (D.prune_fibre s) (le_of_not_gt hm)
      · by_cases hc : R ≤ D.count (D.append (D.prune s) hTest)
        · simpa [processCellWithFuel,hm,hTest,hc] using hc
        · have hNext : R ≤ D.count (D.append (D.prune s) hTest)+n := by
            rw [D.append_count,D.prune_count]
            omega
          simpa [processCellWithFuel,hm,hTest,hc] using ih _ hNext

theorem processCell_sound {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ) (s : S) :
    let out := processCell D R β s
    match out.stop with
    | .accepted => D.fibreBound out.state ∧ D.boundedTests out.state ∧ D.excludedMass out.state ≤ β
    | .excludedMass => β < D.excludedMass out.state
    | .additionLimit => R ≤ D.count out.state :=
  processCellWithFuel_sound D R β _ s (by omega)

theorem processCellWithFuel_count_le {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ)
    (n : ℕ) (s : S) (hFuel : D.count s+n ≤ R) :
    D.count (processCellWithFuel D R β n s).state ≤ R := by
  induction n generalizing s with
  | zero => simpa [processCellWithFuel] using hFuel
  | succ n ih =>
    let p := D.prune s
    have hP : D.count p = D.count s := D.prune_count s
    by_cases hm : β < D.excludedMass p
    · simpa [processCellWithFuel,p,hm,D.prune_count] using (show D.count s ≤ R by omega)
    · by_cases hTest : D.boundedTests p
      · simpa [processCellWithFuel,p,hm,hTest,D.prune_count] using (show D.count s ≤ R by omega)
      · let q := D.append p hTest
        have hQ : D.count q = D.count s+1 := (D.append_count p hTest).trans (congrArg (·+1) hP)
        by_cases hc : R ≤ D.count q
        · have hBound : D.count q ≤ R := by omega
          simpa [processCellWithFuel,p,q,hm,hTest,hc] using hBound
        · have hNext : D.count q+n ≤ R := by omega
          simpa [processCellWithFuel,p,q,hm,hTest,hc] using ih q hNext

theorem processCell_count_le {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ) (s : S)
    (hs : D.count s ≤ R) : D.count (processCell D R β s).state ≤ R :=
  processCellWithFuel_count_le D R β _ s (by omega)

def CellOperation.valid {S : Type*} (D : CellPassData S) (op : CellOperation S) : Prop :=
  match op.kind with
  | .prune => op.outgoing = D.prune op.incoming
  | .append => ∃ h : ¬ D.boundedTests op.incoming, op.outgoing = D.append op.incoming h

def validCellTrace {S : Type*} (D : CellPassData S) : S → List (CellOperation S) → S → Prop
  | s, [], t => s = t
  | s, op :: rest, t => op.incoming = s ∧ op.valid D ∧ validCellTrace D op.outgoing rest t

theorem processCellWithFuel_trace {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ) (n : ℕ) (s : S) :
    let out := processCellWithFuel D R β n s
    validCellTrace D s out.log out.state := by
  induction n generalizing s with
  | zero => simp [processCellWithFuel,validCellTrace]
  | succ n ih =>
    simp only [processCellWithFuel]
    split
    · simp [validCellTrace,CellOperation.valid]
    · split
      · simp [validCellTrace,CellOperation.valid]
      · rename_i hTest
        split
        · simp [validCellTrace,CellOperation.valid,hTest]
        · simp [validCellTrace,CellOperation.valid,ih,hTest]

theorem processCell_trace {S : Type*} (D : CellPassData S) (R : ℕ) (β : ℝ) (s : S) :
    let out := processCell D R β s
    validCellTrace D s out.log out.state := processCellWithFuel_trace D R β _ s

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

def IncidenceListState.deleteY (S : IncidenceListState X Y) (D : Finset Y) : IncidenceListState X Y :=
  { S with
    activeY := fun y => if y ∈ D then false else S.activeY y
    active_reportedY := by
      intro y hy
      apply S.active_reportedY y
      by_cases h : y ∈ D <;> simp_all }

theorem IncidenceListState.residual_deleteY (S : IncidenceListState X Y) (D : Finset Y)
    (H : X → Y → ℂ) (x : X) (y : Y) :
    (S.deleteY D).residual H x y = deleteRows D (fun y x => S.residual H x y) y x := by
  by_cases hy : y ∈ D <;> simp [IncidenceListState.residual,IncidenceListState.deleteY,deleteRows,hy]

def cellExcludedVertexMass (ρX : X → ℝ) (ρY : Y → ℝ) (S : IncidenceListState X Y) : ℝ :=
  (∑ x ∈ univ.filter (fun x => S.activeX x = false), ρX x) +
    ∑ y ∈ univ.filter (fun y => S.activeY y = false), ρY y

def cellExcludedMass (μ : X → Y → ℝ) (S : IncidenceListState X Y) : ℝ :=
  ∑ x, ∑ y, if S.activeX x && S.activeY y then 0 else μ x y

theorem cellExcludedMass_deleteX_le (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    (S : IncidenceListState X Y) (D : Finset X) :
    cellExcludedMass μ (S.deleteX D)-cellExcludedMass μ S ≤ ∑ x ∈ D, ∑ y, μ x y := by
  unfold cellExcludedMass
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x : X, ∑ y : Y, if x ∈ D then μ x y else 0 := by
      apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases hx : x ∈ D
      · cases hX : S.activeX x <;> cases hY : S.activeY y <;>
          simp [IncidenceListState.deleteX,hx,hX,hY,hμ x y]
      · simp [IncidenceListState.deleteX,hx]
    _ = _ := by
      have h (x : X) : (∑ y : Y, if x ∈ D then μ x y else 0) = if x ∈ D then ∑ y, μ x y else 0 := by
        by_cases hx : x ∈ D <;> simp [hx]
      simp_rw [h]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem cellExcludedMass_deleteY_le (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    (S : IncidenceListState X Y) (D : Finset Y) :
    cellExcludedMass μ (S.deleteY D)-cellExcludedMass μ S ≤ ∑ y ∈ D, ∑ x, μ x y := by
  unfold cellExcludedMass
  rw [sum_comm (f := fun x y => if (S.deleteY D).activeX x && (S.deleteY D).activeY y then 0 else μ x y),
    sum_comm (f := fun x y => if S.activeX x && S.activeY y then 0 else μ x y),← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ y : Y, ∑ x : X, if y ∈ D then μ x y else 0 := by
      apply sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
      by_cases hy : y ∈ D
      · cases hX : S.activeX x <;> cases hY : S.activeY y <;>
          simp [IncidenceListState.deleteY,hy,hX,hY,hμ x y]
      · simp [IncidenceListState.deleteY,hy]
    _ = _ := by
      have h (y : Y) : (∑ x : X, if y ∈ D then μ x y else 0) = if y ∈ D then ∑ x, μ x y else 0 := by
        by_cases hy : y ∈ D <;> simp [hy]
      simp_rw [h]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]

def cellFibreBound (μ : X → Y → ℝ) (ρX : X → ℝ) (ρY : Y → ℝ) (K : ℝ) (H : X → Y → ℂ)
    (S : IncidenceListState X Y) : Prop :=
  (∀ x, fibreEnergy μ (S.residual H) x ≤ K^2*ρX x) ∧
    (∀ y, fibreEnergy (fun y x => μ x y) (fun y x => S.residual H x y) y ≤ K^2*ρY y)

def cellBoundedTests (μ : X → Y → ℝ) (δ : ℝ) (H : X → Y → ℂ) (S : IncidenceListState X Y) : Prop :=
  ∀ f : X → ℂ, ∀ g : Y → ℂ, (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
    ‖testCorrelation μ (S.residual H) f g‖ ≤ δ

def pruneCellState (μ : X → Y → ℝ) (ρX : X → ℝ) (ρY : Y → ℝ) (K : ℝ) (H : X → Y → ℂ)
    (S : IncidenceListState X Y) : IncidenceListState X Y :=
  let Xremoved := deletedRows μ ρX K (S.residual H)
  let T := S.deleteX Xremoved
  let Yremoved := deletedRows (fun y x => μ x y) ρY K (fun y x => T.residual H x y)
  T.deleteY Yremoved

theorem pruneCellState_residual (μ : X → Y → ℝ) (ρX : X → ℝ) (ρY : Y → ℝ) (K : ℝ)
    (H : X → Y → ℂ) (S : IncidenceListState X Y) :
    let R := S.residual H
    let R₁ := deleteRows (deletedRows μ ρX K R) R
    let D₂ := deletedRows (fun y x => μ x y) ρY K (fun y x => R₁ x y)
    (pruneCellState μ ρX ρY K H S).residual H = fun x y => deleteRows D₂ (fun y x => R₁ x y) y x := by
  dsimp only
  funext x y
  unfold pruneCellState
  dsimp only
  rw [IncidenceListState.residual_deleteY,IncidenceListState.residual_deleteX]

private theorem deletedRows_disjoint_inactive {U V : Type*} [Fintype U] [Fintype V]
    (μ : U → V → ℝ) (ρ : U → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (K : ℝ) (R : U → V → ℂ)
    (active : U → Bool) (h0 : ∀ x, active x = false → ∀ y, R x y = 0) :
    Disjoint (univ.filter (fun x => active x = false)) (deletedRows μ ρ K R) := by
  apply Finset.disjoint_left.mpr
  intro x hx hD
  have hx' := (mem_filter.mp hx).2
  have hEner : fibreEnergy μ R x = 0 := by simp [fibreEnergy,h0 x hx']
  have hh : K^2*ρ x < fibreEnergy μ R x := (mem_filter.mp hD).2
  exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) (hρ x))) (hEner ▸ hh)

private theorem inactiveMass_delete {U : Type*} [Fintype U] (active : U → Bool) (D : Finset U)
    (ρ : U → ℝ) (hD : Disjoint (univ.filter (fun x => active x = false)) D) :
    (∑ x ∈ univ.filter (fun x => (if x ∈ D then false else active x) = false), ρ x) =
      (∑ x ∈ univ.filter (fun x => active x = false), ρ x)+∑ x ∈ D, ρ x := by
  rw [← sum_union hD]
  congr 1
  ext x
  by_cases hx : x ∈ D <;> simp [hx]

theorem pruneCellState_bound (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) (H : X → Y → ℂ) (S : IncidenceListState X Y) :
    cellFibreBound μ ρX ρY K H (pruneCellState μ ρX ρY K H S) := by
  unfold cellFibreBound
  rw [pruneCellState_residual]
  exact ⟨(deleteActive μ hμ ρX ρY hρX hρY K (S.residual H) hX hY).1,
    (deleteActive μ hμ ρX ρY hρX hρY K (S.residual H) hX hY).2.1⟩

theorem pruneCellState_cost (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) (H : X → Y → ℂ) (S : IncidenceListState X Y) :
    let T := pruneCellState μ ρX ρY K H S
    K^2*(cellExcludedVertexMass ρX ρY T-cellExcludedVertexMass ρX ρY S) ≤
      residualEnergy μ (S.residual H)-residualEnergy μ (T.residual H) := by
  let D₁ := deletedRows μ ρX K (S.residual H)
  let U := S.deleteX D₁
  let D₂ := deletedRows (fun y x => μ x y) ρY K (fun y x => U.residual H x y)
  let T := U.deleteY D₂
  change K^2*(cellExcludedVertexMass ρX ρY T-cellExcludedVertexMass ρX ρY S) ≤ _
  have hD₁ := deletedRows_disjoint_inactive μ ρX hρX K (S.residual H) S.activeX
    (fun x hx y => by simp [IncidenceListState.residual,hx])
  have hD₂ := deletedRows_disjoint_inactive (fun y x => μ x y) ρY hρY K
    (fun y x => U.residual H x y) U.activeY (fun y hy x => by simp [IncidenceListState.residual,hy])
  have he : cellExcludedVertexMass ρX ρY T-cellExcludedVertexMass ρX ρY S =
      (∑ x ∈ D₁, ρX x)+(∑ y ∈ D₂, ρY y) := by
    unfold cellExcludedVertexMass T
    change ((∑ x ∈ univ.filter (fun x => (if x ∈ D₁ then false else S.activeX x) = false), ρX x)+
        ∑ y ∈ univ.filter (fun y => (if y ∈ D₂ then false else U.activeY y) = false), ρY y) - _ = _
    rw [inactiveMass_delete _ _ _ hD₁,inactiveMass_delete _ _ _ hD₂]
    have hyU : U.activeY = S.activeY := rfl
    rw [hyU]
    unfold D₂ D₁
    ring
  rw [he]
  have hc := (deleteActive μ hμ ρX ρY hρX hρY K (S.residual H) hX hY).2.2.1
  change _ ≤ residualEnergy μ (S.residual H)-residualEnergy μ ((pruneCellState μ ρX ρY K H S).residual H)
  rw [pruneCellState_residual]
  simpa only [D₂,U,D₁,IncidenceListState.residual_deleteX] using hc

theorem exists_appendCellState (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y) (hProb : (∑ x, ∑ y, μ x y) = 1)
    {δ : ℝ} (hδ : 0 < δ) (H : X → Y → ℂ) (S : IncidenceListState X Y)
    (h : ¬ cellBoundedTests μ δ H S) : ∃ T : IncidenceListState X Y, T.additions = S.additions+1 ∧
      T.activeX = S.activeX ∧ T.activeY = S.activeY ∧
      residualEnergy μ (T.residual H) < residualEnergy μ (S.residual H)-δ^2 ∧
      ∃ (f : X → ℂ) (g : Y → ℂ), (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
        T = S.appendTest δ f g := by
  obtain ⟨f,g,hf,hg,hfx,hgy,hδ'⟩ := boundedTest_witness S H μ hδ.le h
  exact ⟨S.appendTest δ f g,rfl,rfl,rfl,appendWitness S H μ hδ hμ hProb f g hf hg hfx hgy hδ',f,g,hf,hg,rfl⟩

def incidenceCellPassData (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y) (hProb : (∑ x, ∑ y, μ x y) = 1)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (H : X → Y → ℂ) : CellPassData (IncidenceListState X Y) where
  count := IncidenceListState.additions
  excludedMass := cellExcludedMass μ
  fibreBound := cellFibreBound μ ρX ρY K H
  boundedTests := cellBoundedTests μ δ H
  prune := pruneCellState μ ρX ρY K H
  append := fun S h => Classical.choose (exists_appendCellState μ hμ hProb hδ H S h)
  prune_count := fun _ => rfl
  prune_fibre := pruneCellState_bound μ hμ ρX ρY hρX hρY hX hY K H
  append_count := fun S h => (Classical.choose_spec (exists_appendCellState μ hμ hProb hδ H S h)).1

theorem incidenceCellPass_op_energy (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    (hProb : (∑ x, ∑ y, μ x y) = 1) (ρX : X → ℝ) (ρY : Y → ℝ)
    (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (H : X → Y → ℂ)
    (op : CellOperation (IncidenceListState X Y))
    (hop : op.valid (incidenceCellPassData μ hμ hProb ρX ρY hρX hρY hX hY K hδ H)) :
    (match op.kind with
      | .prune => K^2*(cellExcludedVertexMass ρX ρY op.outgoing-cellExcludedVertexMass ρX ρY op.incoming)
      | .append => δ^2) ≤ residualEnergy μ (op.incoming.residual H)-residualEnergy μ (op.outgoing.residual H) := by
  obtain ⟨kind,S,T⟩ := op
  cases kind
  · change T = pruneCellState μ ρX ρY K H S at hop
    subst T
    exact pruneCellState_cost μ hμ ρX ρY hρX hρY hX hY K H S
  · change ∃ h : ¬ cellBoundedTests μ δ H S, T = Classical.choose
      (exists_appendCellState μ hμ hProb hδ H S h) at hop
    obtain ⟨h,he⟩ := hop
    subst T
    have hd := (Classical.choose_spec (exists_appendCellState μ hμ hProb hδ H S h)).2.2.2.1
    change δ^2 ≤ residualEnergy μ (S.residual H)-
      residualEnergy μ ((Classical.choose (exists_appendCellState μ hμ hProb hδ H S h)).residual H)
    linarith

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

theorem validCellTrace_charge {S : Type*} (D : CellPassData S) (E : S → ℝ)
    (cost : CellOperation S → ℝ)
    (hCost : ∀ op, op.valid D → cost op ≤ E op.incoming-E op.outgoing)
    {log : List (CellOperation S)} {s t : S} (h : validCellTrace D s log t) :
    (log.map cost).sum ≤ E s-E t := by
  induction log generalizing s with
  | nil =>
    change s = t at h
    subst t
    simp
  | cons op log ih =>
    obtain ⟨he,hOp,hNext⟩ := h
    simp only [List.map_cons,List.sum_cons]
    have h₁ := hCost op hOp
    have h₂ := ih hNext
    rw [he] at h₁
    linarith

inductive CellBudgetTree where
  | node (incoming final charge : ℝ) {branching : ℕ} (children : Fin branching → CellBudgetTree)

def CellBudgetTree.incoming : CellBudgetTree → ℝ
  | .node E _ _ _ => E

def CellBudgetTree.totalCharge : CellBudgetTree → ℝ
  | .node _ _ C children => C+∑ j, (children j).totalCharge

def CellBudgetTree.Valid : CellBudgetTree → Prop
  | .node E F C children => C+F ≤ E ∧ (∑ j, (children j).incoming) ≤ F ∧ ∀ j, (children j).Valid

theorem treeBudget (T : CellBudgetTree) (hT : T.Valid) : T.totalCharge ≤ T.incoming := by
  induction T with
  | node E F C children ih =>
    obtain ⟨hE,hF,hChildren⟩ := hT
    change C+(∑ j, (children j).totalCharge) ≤ E
    have hSum : (∑ j, (children j).totalCharge) ≤ F :=
      (sum_le_sum fun j _ => ih j (hChildren j)).trans hF
    linarith

theorem treeBudget_initial (T : CellBudgetTree) (hT : T.Valid) {w : ℝ} (hE : T.incoming ≤ w) :
    T.totalCharge ≤ w := (treeBudget T hT).trans hE

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

variable {X Y : Type*} [Fintype X] [Fintype Y]

def incidenceOperationCharge (ρX : X → ℝ) (ρY : Y → ℝ) (K δ : ℝ)
    (op : CellOperation (IncidenceListState X Y)) : ℝ :=
  match op.kind with
  | .prune => K^2*(cellExcludedVertexMass ρX ρY op.outgoing-cellExcludedVertexMass ρX ρY op.incoming)
  | .append => δ^2

theorem incidenceCellPass_charge (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y)
    (hProb : (∑ x, ∑ y, μ x y) = 1) (ρX : X → ℝ) (ρY : Y → ℝ)
    (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (H : X → Y → ℂ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) :
    let D := incidenceCellPassData μ hμ hProb ρX ρY hρX hρY hX hY K hδ H
    let out := processCell D R β S
    (out.log.map (incidenceOperationCharge ρX ρY K δ)).sum ≤
      residualEnergy μ (S.residual H)-residualEnergy μ (out.state.residual H) := by
  let D := incidenceCellPassData μ hμ hProb ρX ρY hρX hρY hX hY K hδ H
  let E (T : IncidenceListState X Y) := residualEnergy μ (T.residual H)
  exact validCellTrace_charge D E (incidenceOperationCharge ρX ρY K δ)
    (incidenceCellPass_op_energy μ hμ hProb ρX ρY hρX hρY hX hY K hδ H) (processCell_trace D R β S)

theorem initialResidual_energy (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y) (H : X → Y → ℂ)
    (hH : ∀ x y, ‖H x y‖ ≤ 1) :
    residualEnergy μ ((IncidenceListState.initial X Y).residual H) ≤ ∑ x, ∑ y, μ x y := by
  unfold residualEnergy fibreEnergy
  apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h : (IncidenceListState.initial X Y).residual H x y = H x y := by
    simp [IncidenceListState.initial,IncidenceListState.residual]
  rw [h]
  exact mul_le_of_le_one_right (hμ x y) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hH x y) 2)

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Physical mass of a finite set of lattice points. -/
def finiteMass {Ω : Type*} (p : Ω → ℝ) (B : Finset Ω) : ℝ := ∑ ω ∈ B, p ω

/-- The new freeze takes effect at `j` only when the variation charge exceeds the threshold. -/
def freezeIndex (τ : ℝ) (charge : ℕ → ℕ → ℝ) (i₀ : ℕ) : ℕ → ℕ
  | 0 => i₀
  | j+1 => let i := freezeIndex τ charge i₀ j; if τ < charge i (i₀+j+1) then i₀+j+1 else i

theorem freezeIndex_le (τ : ℝ) (charge : ℕ → ℕ → ℝ) (i₀ j : ℕ) :
    freezeIndex τ charge i₀ j ≤ i₀+j := by
  induction j with
  | zero => simp [freezeIndex]
  | succ j ih =>
    change (if τ < charge (freezeIndex τ charge i₀ j) (i₀+j+1) then i₀+j+1
      else freezeIndex τ charge i₀ j) ≤ i₀+(j+1)
    split <;> omega

theorem freezeIndex_mono (τ : ℝ) (charge : ℕ → ℕ → ℝ) (i₀ : ℕ) :
    Monotone (freezeIndex τ charge i₀) := by
  apply monotone_nat_of_le_succ
  intro j
  change freezeIndex τ charge i₀ j ≤
    if τ < charge (freezeIndex τ charge i₀ j) (i₀+j+1) then i₀+j+1 else freezeIndex τ charge i₀ j
  split
  · have h := freezeIndex_le τ charge i₀ j
    omega
  · exact le_rfl

theorem freezeCharge_disjoint (τ : ℝ) (charge : ℕ → ℕ → ℝ) (i₀ : ℕ) :
    Pairwise (fun i j => Disjoint
      (Ioc (freezeIndex τ charge i₀ i) (freezeIndex τ charge i₀ (i+1)))
      (Ioc (freezeIndex τ charge i₀ j) (freezeIndex τ charge i₀ (j+1)))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro k hi hj
  by_cases h : i < j
  · exact (not_lt_of_ge ((mem_Ioc.mp hi).2.trans (freezeIndex_mono τ charge i₀ h))) (mem_Ioc.mp hj).1
  · have h' : j < i := by omega
    exact (not_lt_of_ge ((mem_Ioc.mp hj).2.trans (freezeIndex_mono τ charge i₀ h'))) (mem_Ioc.mp hi).1

theorem freezeCarleson {Ω C : Type*} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (B : Finset Ω) (first later : Finset C) (cell : C → Finset Ω)
    (hFirst : (↑first : Set C).PairwiseDisjoint cell)
    (hSub : ∀ c ∈ first ∪ later, cell c ⊆ B)
    (n : ℕ) (steps : C → Finset ℕ) (hSteps : ∀ c ∈ later, steps c ⊆ range n)
    (hDis : ∀ ω ∈ B, (↑(later.filter (fun c => ω ∈ cell c)) : Set C).PairwiseDisjoint steps)
    (d : ℕ → Ω → ℝ) (hd : ∀ i ω, 0 ≤ d i ω) {τ J : ℝ} (hτ : 0 < τ)
    (hTotal : ∀ ω ∈ B, (∑ i ∈ range n, d i ω) ≤ J)
    (hCharge : ∀ c ∈ later, τ*finiteMass p (cell c) ≤ ∑ ω ∈ cell c, p ω*(∑ i ∈ steps c, d i ω)) :
    (∑ c ∈ first ∪ later, finiteMass p (cell c)) ≤ (1+J/τ)*finiteMass p B := by
  have hP (c : C) : 0 ≤ finiteMass p (cell c) := sum_nonneg fun ω _ => hp ω
  have hFirstBound : (∑ c ∈ first, finiteMass p (cell c)) ≤ finiteMass p B := by
    unfold finiteMass
    rw [← sum_biUnion hFirst]
    apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
    intro ω hω
    obtain ⟨c,hc,he⟩ := mem_biUnion.mp hω
    exact hSub c (mem_union_left _ hc) he
  have hAll : τ*(∑ c ∈ later, finiteMass p (cell c)) ≤ J*finiteMass p B := by
    rw [mul_sum]
    calc
      _ ≤ ∑ c ∈ later, ∑ ω ∈ cell c, p ω*(∑ i ∈ steps c, d i ω) := sum_le_sum hCharge
      _ = ∑ ω ∈ B, p ω*(∑ c ∈ later.filter (fun c => ω ∈ cell c), ∑ i ∈ steps c, d i ω) := by
        have hReplace (c : C) (hc : c ∈ later) :
            (∑ ω ∈ cell c, p ω*(∑ i ∈ steps c, d i ω)) = ∑ ω ∈ B,
              if ω ∈ cell c then p ω*(∑ i ∈ steps c, d i ω) else 0 := by
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hSub c (mem_union_right _ hc))]
        rw [sum_congr rfl hReplace,sum_comm]
        apply sum_congr rfl
        intro ω _
        rw [mul_sum,sum_filter]
      _ ≤ ∑ ω ∈ B, p ω*J := by
        apply sum_le_sum
        intro ω hω
        apply mul_le_mul_of_nonneg_left _ (hp ω)
        rw [← sum_biUnion (hDis ω hω)]
        refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hd i ω)).trans (hTotal ω hω)
        intro i hi
        obtain ⟨c,hc,hi⟩ := mem_biUnion.mp hi
        exact hSteps c (mem_filter.mp hc).1 hi
      _ = _ := by rw [finiteMass,← sum_mul,mul_comm J]
  have hLater : (∑ c ∈ later, finiteMass p (cell c)) ≤ J/τ*finiteMass p B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hτ,mul_comm]
    exact hAll
  calc
    _ ≤ (∑ c ∈ first, finiteMass p (cell c))+(∑ c ∈ later, finiteMass p (cell c)) :=
      by linarith [sum_union_inter (s₁ := first) (s₂ := later) (f := fun c => finiteMass p (cell c)),
        sum_nonneg (s := first ∩ later) (fun c _ => hP c)]
    _ ≤ finiteMass p B+J/τ*finiteMass p B := add_le_add hFirstBound hLater
    _ = _ := by ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

theorem stopping_mass_charge {Ω S : Type*} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (B : Finset Ω) (stops : Finset S) (cell : S → Finset Ω)
    (hDis : (↑stops : Set S).PairwiseDisjoint cell) (hSub : ∀ s ∈ stops, cell s ⊆ B)
    (charge : Ω → ℝ) (hc : ∀ ω ∈ B, 0 ≤ charge ω) {τ : ℝ}
    (hStop : ∀ s ∈ stops, τ*finiteMass p (cell s) ≤ ∑ ω ∈ cell s, p ω*charge ω) :
    τ*(∑ s ∈ stops, finiteMass p (cell s)) ≤ ∑ ω ∈ B, p ω*charge ω := by
  rw [mul_sum]
  refine (sum_le_sum hStop).trans ?_
  rw [← sum_biUnion hDis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω hω _ => mul_nonneg (hp ω) (hc ω hω))
  intro ω hω
  obtain ⟨s,hs,hw⟩ := mem_biUnion.mp hω
  exact hSub s hs hw

theorem stopMass {K δ β w additions deletions countStops massStops : ℝ} {R : ℕ}
    (hK : 0 < K) (hδ : 0 < δ) (hβ : 0 < β) (hR : 0 < R) (hw : 0 ≤ w)
    (hA : 0 ≤ additions) (hD : 0 ≤ deletions)
    (hAdd : (R : ℝ)*countStops ≤ additions) (hDelete : β*massStops ≤ deletions)
    (hBudget : δ^2*additions+K^2*deletions ≤ w)
    (hSmall : (δ⁻¹)^2/(R : ℝ)+(K⁻¹)^2/β ≤ 1/4) :
    countStops+massStops ≤ w/4 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hA' : additions ≤ w*(δ⁻¹)^2 := by
    have h₁ : δ^2*additions ≤ w := by linarith [mul_nonneg (sq_nonneg K) hD]
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hδ _),mul_comm]
    exact h₁
  have hD' : deletions ≤ w*(K⁻¹)^2 := by
    have h₁ : K^2*deletions ≤ w := by linarith [mul_nonneg (sq_nonneg δ) hA]
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hK _),mul_comm]
    exact h₁
  have h₁ : countStops ≤ w*((δ⁻¹)^2/(R : ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hR',mul_comm]
    exact hAdd.trans hA'
  have h₂ : massStops ≤ w*((K⁻¹)^2/β) := by
    rw [← mul_div_assoc,le_div_iff₀ hβ,mul_comm]
    exact hDelete.trans hD'
  calc
    _ ≤ w*((δ⁻¹)^2/(R : ℝ))+w*((K⁻¹)^2/β) := add_le_add h₁ h₂
    _ = w*((δ⁻¹)^2/(R : ℝ)+(K⁻¹)^2/β) := by ring
    _ ≤ w*(1/4) := mul_le_mul_of_nonneg_left hSmall hw
    _ = w/4 := by ring

theorem positive_root_not_stopped {w stopped : ℝ} (hw : 0 < w) (hs : stopped ≤ w/4) : w ≠ stopped := by
  intro h
  linarith

end NilpotentActions
end

noncomputable section
open Finset
namespace NilpotentActions

inductive FreshRootTree where
  | node (mass : ℝ) {branching : ℕ} (children : Fin branching → FreshRootTree)

def FreshRootTree.mass : FreshRootTree → ℝ
  | .node w _ => w

def FreshRootTree.totalMass : FreshRootTree → ℝ
  | .node w T => w+∑ i, (T i).totalMass

def FreshRootTree.Valid : FreshRootTree → Prop
  | .node w T => (∑ i, (T i).mass) ≤ w/4 ∧ ∀ i, (T i).Valid

theorem freshCarleson (T : FreshRootTree) (hT : T.Valid) : T.totalMass ≤ (4/3)*T.mass := by
  induction T with
  | node w children ih =>
    obtain ⟨hChildren,hValid⟩ := hT
    change w+(∑ i, (children i).totalMass) ≤ (4/3)*w
    have h₀ : (0 : ℝ) ≤ 4/3 := by norm_num
    have h : (∑ i, (children i).totalMass) ≤ (4/3)*(w/4) := by
      refine (sum_le_sum fun i _ => ih i (hValid i)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hChildren h₀
    linarith

theorem freshCarleson_forest {α : Type*} (roots : Finset α) (T : α → FreshRootTree)
    (hT : ∀ a ∈ roots, (T a).Valid) {w : ℝ} (hw : (∑ a ∈ roots, (T a).mass) ≤ w) :
    (∑ a ∈ roots, (T a).totalMass) ≤ (4/3)*w := by
  refine (sum_le_sum fun a ha => freshCarleson (T a) (hT a ha)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hw (by norm_num)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X Y : Type*}

def IncidenceListState.approximation (S : IncidenceListState X Y) (x : X) (y : Y) : ℂ :=
  if S.activeX x && S.activeY y then (S.pairs.map fun p => p.1 x*p.2 y).sum else 0

def IncidenceListState.excludedKernel (S : IncidenceListState X Y) (H : X → Y → ℂ)
    (x : X) (y : Y) : ℂ :=
  if S.activeX x && S.activeY y then 0 else H x y

theorem IncidenceListState.error_decomposition (S : IncidenceListState X Y)
    (H : X → Y → ℂ) (x : X) (y : Y) :
    H x y-S.approximation x y = S.residual H x y + S.excludedKernel H x y := by
  unfold IncidenceListState.approximation IncidenceListState.residual IncidenceListState.excludedKernel
  split <;> simp

theorem activeError_powers {p K A B : ℝ} (hp : 8 ≤ p) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let τ : ℝ := 1/(2*(p+1))
    let δ : ℝ := K^(-(4*p))
    let β : ℝ := 8*(K⁻¹)^2
    A*(K^(1-τ)*δ^τ)+B*β^(1/p) ≤ max A (B*8^(1/p))*(K^(-(1/2 : ℝ))+K^(-(2/p))) := by
  intro τ δ β
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hp₀ : 0 < p := by linarith
  have hExp : 1-(4*p+1)*τ ≤ -(1/2 : ℝ) := by
    dsimp [τ]
    have hh : 0 < 2*(p+1) := by positivity
    rw [show (1 : ℝ)-(4*p+1)*(1/(2*(p+1))) = (2*(p+1)-(4*p+1))/(2*(p+1)) by
      field_simp [hh.ne'] <;> ring,
      div_le_iff₀ hh]
    linarith
  have h₁ : K^(1-τ)*δ^τ ≤ K^(-(1/2 : ℝ)) := by
    dsimp only [δ]
    rw [← Real.rpow_mul hK₀.le,← Real.rpow_add hK₀,show 1-τ + -(4*p)*τ = 1-(4*p+1)*τ by ring]
    exact Real.rpow_le_rpow_of_exponent_le hK hExp
  have h₂ : β^(1/p) = 8^(1/p)*K^(-(2/p)) := by
    dsimp only [β]
    have hsq : K⁻¹^2 = K^(-2 : ℝ) := by rw [inv_pow,Real.rpow_neg hK₀.le,Real.rpow_ofNat]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg _),hsq,← Real.rpow_mul hK₀.le]
    rw [show (-2 : ℝ)*(1/p) = -(2/p) by ring]
  rw [h₂]
  calc
    _ ≤ A*K^(-(1/2 : ℝ))+B*(8^(1/p)*K^(-(2/p))) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hA) le_rfl
    _ ≤ max A (B*8^(1/p))*K^(-(1/2 : ℝ))+
        max A (B*8^(1/p))*K^(-(2/p)) := by
      rw [← mul_assoc B]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hK₀.le _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hK₀.le _))
    _ = _ := (mul_add _ _ _).symm

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable [Fintype X] [Fintype Y]

theorem incidenceEntry_add (S : Finset (M.Point ℤ)) (J L : M.Point ℤ → ℂ) (t : ℝ)
    (x y : M.IncidenceRow) :
    M.incidenceEntry S (fun g => J g+L g) t x y =
      M.incidenceEntry S J t x y+M.incidenceEntry S L t x y := by
  unfold incidenceEntry
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp [add_div]

theorem activeError (S : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (ix : M.Point ℤ → X) (iy : M.Point ℤ → Y)
    (H : X → Y → ℂ) (D : IncidenceListState X Y) (t K : ℝ) (p : ℕ) (A C : ℝ)
    (hp : 8 ≤ p) (hK : 1 ≤ K) (ht : 0 < t) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hH : ∀ x y, ‖H x y‖ ≤ 1) :
    let μ := (t^M.homogeneousDimension)⁻¹
    let τ : ℝ := 1/(2*((p : ℝ)+1))
    let δ := K^(-(4*(p : ℝ)))
    let β := 8*(K⁻¹)^2
    let makeMatrix (J : M.Point ℤ → ℂ) : Matrix X Y ℂ :=
      fun x y => M.incidenceEntry S J t (rowX x) (rowY y)
    let R := makeMatrix fun e => D.residual H (ix e) (iy e)
    let L := makeMatrix fun e => D.excludedKernel H (ix e) (iy e)
    let T := makeMatrix fun e => H (ix e) (iy e)-D.approximation (ix e) (iy e)
    ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ A*(K^(1-τ)*δ^τ) →
    ‖L.toEuclideanLin.toContinuousLinearMap‖^p ≤
      C*(μ*∑ e ∈ S, ‖D.excludedKernel H (ix e) (iy e)‖^p) →
    μ*(S.filter fun e => (D.activeX (ix e) && D.activeY (iy e)) = false).card ≤ β →
    ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤
      max A (C^(1/(p : ℝ))*8^(1/(p : ℝ)))*(K^(-(1/2 : ℝ))+K^(-(2/(p : ℝ)))) := by
  intro μ τ δ β makeMatrix R L T hActive hPow hMass
  let J (e : M.Point ℤ) := D.excludedKernel H (ix e) (iy e)
  have hp₀ : 0 < p := by omega
  have hp' : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hJ (e : M.Point ℤ) (_ : e ∈ S) : ‖J e‖ ≤ 1 := by
    simp only [J,IncidenceListState.excludedKernel]
    split <;> simp [hH]
  have hSub : (S.filter fun e => J e ≠ 0) ⊆
      (S.filter fun e => (D.activeX (ix e) && D.activeY (iy e)) = false) := by
    intro e he
    obtain ⟨heS,hn⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨heS,?_⟩
    cases ha : D.activeX (ix e) && D.activeY (iy e)
    · rfl
    · apply False.elim (hn ?_)
      change (if (D.activeX (ix e) && D.activeY (iy e)) = true then 0 else H (ix e) (iy e)) = 0
      rw [if_pos ha]
  have hL : ‖L.toEuclideanLin.toContinuousLinearMap‖ ≤ C^(1/(p : ℝ))*β^(1/(p : ℝ)) := by
    have h := norm_from_support_power S J hp₀ (norm_nonneg _) zero_le_one hC hμ hJ hPow
    rw [mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hSub)) hμ).trans hMass) (by positivity))
      (Real.rpow_nonneg hC _))
  have he : T = R+L := by
    ext x y
    simp only [T,R,L,makeMatrix,Matrix.add_apply,IncidenceListState.error_decomposition,M.incidenceEntry_add]
    rfl
  rw [he,map_add]
  change ‖(R.toEuclideanLin.toContinuousLinearMap+L.toEuclideanLin.toContinuousLinearMap)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hActive hL).trans
    (activeError_powers hp' hK hA (Real.rpow_nonneg hC _)))

end GradedModel
end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

variable {X Y : Type*}

def maskDrop (old new : Bool) : ℝ := if old && !new then 1 else 0

def IncidenceListState.reportedGapAt (S : IncidenceListState X Y) (x : X) (y : Y) : ℝ :=
  maskDrop (S.reportedX x) (S.activeX x) + maskDrop (S.reportedY y) (S.activeY y)

def IncidenceListState.reportedGap {E : Type*} (S : IncidenceListState X Y)
    (edges : Finset E) (x : E → X) (y : E → Y) (μ : E → ℝ) : ℝ :=
  ∑ e ∈ edges, μ e*S.reportedGapAt (x e) (y e)

def IncidenceListState.synchronize (S : IncidenceListState X Y) : IncidenceListState X Y :=
  { S with
    reportedX := S.activeX
    reportedY := S.activeY
    active_reportedX := fun _ h => h
    active_reportedY := fun _ h => h }

def IncidenceListState.reportAfter {E : Type*} (S : IncidenceListState X Y)
    (edges : Finset E) (x : E → X) (y : E → Y) (μ : E → ℝ) (threshold : ℝ) : IncidenceListState X Y :=
  if threshold < S.reportedGap edges x y μ then S.synchronize else S

theorem IncidenceListState.reportAfter_gap_le {E : Type*} (S : IncidenceListState X Y)
    (edges : Finset E) (x : E → X) (y : E → Y) (μ : E → ℝ) {threshold : ℝ} (hThreshold : 0 ≤ threshold) :
    (S.reportAfter edges x y μ threshold).reportedGap edges x y μ ≤ threshold := by
  unfold IncidenceListState.reportAfter
  split
  · simpa [IncidenceListState.reportedGap,IncidenceListState.reportedGapAt,
      IncidenceListState.synchronize,maskDrop] using hThreshold
  · exact le_of_not_gt ‹_›

def IncidenceListState.reportedList (S : IncidenceListState X Y) :
    List ((X → ℂ) × (Y → ℂ)) :=
  S.pairs.map fun p =>
    (fun x => if S.reportedX x then p.1 x else 0, fun y => if S.reportedY y then p.2 y else 0)

theorem IncidenceListState.reportedList_eq_of_no_change
    {S T : IncidenceListState X Y} (hp : S.pairs = T.pairs)
    (hx : S.reportedX = T.reportedX) (hy : S.reportedY = T.reportedY) :
    S.reportedList = T.reportedList := by
  simp only [IncidenceListState.reportedList,hp,hx,hy]

def IncidenceListState.reportedKernel (S : IncidenceListState X Y) (x : X) (y : Y) : ℂ :=
  (S.reportedList.map fun p => p.1 x*p.2 y).sum

theorem IncidenceListState.reportedKernel_eq (S : IncidenceListState X Y) (x : X) (y : Y) :
    S.reportedKernel x y =
      if S.reportedX x && S.reportedY y then (S.pairs.map fun p => p.1 x*p.2 y).sum else 0 := by
  unfold IncidenceListState.reportedKernel IncidenceListState.reportedList
  rw [List.map_map]
  cases hx : S.reportedX x <;> cases hy : S.reportedY y <;> simp [Function.comp_def,hx,hy]

theorem IncidenceListState.reportedKernel_factor_bounds (S : IncidenceListState X Y)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hf : ∀ p ∈ S.pairs, ∀ x, ‖p.1 x‖ ≤ δ) (hg : ∀ p ∈ S.pairs, ∀ y, ‖p.2 y‖ ≤ 1) :
    ∀ p ∈ S.reportedList, (∀ x, ‖p.1 x‖ ≤ 1) ∧ (∀ y, ‖p.2 y‖ ≤ 1) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  constructor
  · intro x
    cases hx : S.reportedX x <;> simp [hx,(hf p hp x).trans hδ₁]
  · intro y
    cases hy : S.reportedY y <;> simp [hy,hg p hp y]

private theorem list_pair_sum_bound {a : List ((X → ℂ) × (Y → ℂ))} (x : X) (y : Y)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ p ∈ a, ‖p.1 x‖ ≤ δ) (hg : ∀ p ∈ a, ‖p.2 y‖ ≤ 1) :
    ‖(a.map fun p => p.1 x*p.2 y).sum‖ ≤ a.length*δ := by
  induction a with
  | nil => simp
  | cons p a ih =>
    have h₁ := hf p (List.mem_cons_self ..)
    have h₂ := hg p (List.mem_cons_self ..)
    have hm : ‖p.1 x*p.2 y‖ ≤ δ := by
      rw [norm_mul]
      exact (mul_le_mul h₁ h₂ (norm_nonneg _) hδ).trans_eq (mul_one _)
    refine (norm_add_le _ _).trans ((add_le_add hm
      (ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
        (fun p hp => hg p (List.mem_cons_of_mem _ hp)))).trans_eq ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem IncidenceListState.reportDifference_bound (S : IncidenceListState X Y)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ p ∈ S.pairs, ∀ x, ‖p.1 x‖ ≤ δ) (hg : ∀ p ∈ S.pairs, ∀ y, ‖p.2 y‖ ≤ 1)
    (x : X) (y : Y) :
    ‖S.reportedKernel x y-S.approximation x y‖ ≤ S.additions*δ := by
  have h := list_pair_sum_bound x y hδ (fun p hp => hf p hp x) (fun p hp => hg p hp y)
  rw [S.reportedKernel_eq,IncidenceListState.approximation,S.additions_eq_length]
  split <;> split <;> simp_all <;> positivity

theorem IncidenceListState.reportDifference_mass {E : Type*} (S : IncidenceListState X Y)
    (edges : Finset E) (x : E → X) (y : E → Y) (μ : E → ℝ) (hμ : ∀ e ∈ edges, 0 ≤ μ e) :
    (∑ e ∈ edges.filter (fun e => S.reportedKernel (x e) (y e) ≠ S.approximation (x e) (y e)), μ e) ≤
      S.reportedGap edges x y μ := by
  rw [sum_filter]
  unfold IncidenceListState.reportedGap
  apply sum_le_sum
  intro e he
  set u := x e
  set v := y e
  have hX := S.active_reportedX u
  have hY := S.active_reportedY v
  have hμ₀ := hμ e he
  rw [S.reportedKernel_eq,IncidenceListState.approximation]
  cases hx : S.activeX u <;> cases hy : S.activeY v <;>
    cases hx₀ : S.reportedX u <;> cases hy₀ : S.reportedY v <;>
    simp [IncidenceListState.reportedGapAt,maskDrop,hx,hy,hx₀,hy₀] at hX hY ⊢ <;>
    first | exact hμ₀ | split <;> linarith

theorem reportParam_inverse_le {θ p u : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hu : 0 ≤ u) (hpu : 1 ≤ p*u) :
    (listParams θ p).K^(-u) ≤ θ := by
  simp only [listParams,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hθ.le _),
    ← Real.rpow_mul hθ.le,neg_mul_neg]
  refine (mul_le_mul
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 16) (neg_nonpos.mpr hu))
    (show θ^(p*u) ≤ θ by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hθ hθ₁ hpu)
    (Real.rpow_nonneg hθ.le _) zero_le_one).trans_eq (one_mul _)

theorem reportParam_delay_power {θ p : ℝ} (hθ : 0 < θ) (hp : 0 < p) :
    let P := listParams θ p
    P.K^(4*p)*P.lambdaMin^(1/p) = P.K^(-1 : ℝ) := by
  intro P
  let K := P.K
  have hK : 0 < K := by dsimp [K,P,listParams]; positivity
  change K^(4*p)*(K^(-(p*(4*p+1))))^(1/p) = _
  rw [← Real.rpow_mul hK.le,← Real.rpow_add hK]
  congr 1
  field_simp
  ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable [Fintype X] [Fintype Y]

set_option maxHeartbeats 3250000 in
theorem reportedError (edges : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (x : M.Point ℤ → X) (y : M.Point ℤ → Y)
    (S : IncidenceListState X Y) (H : X → Y → ℂ) {t θ A C : ℝ} {p : ℕ}
    (hp : 8 ≤ p) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (ht : 0 < t) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    let P := listParams θ p
    let μ := (t^M.homogeneousDimension)⁻¹
    let T := S.reportAfter edges x y (fun _ => μ) P.lambdaMin
    let J (e : M.Point ℤ) := T.approximation (x e) (y e)-T.reportedKernel (x e) (y e)
    let make (U : M.Point ℤ → ℂ) : Matrix X Y ℂ :=
      fun i j => M.incidenceEntry edges U t (rowX i) (rowY j)
    S.additions ≤ P.R →
    (∀ u ∈ S.pairs, ∀ i, ‖u.1 i‖ ≤ P.δ) →
    (∀ u ∈ S.pairs, ∀ j, ‖u.2 j‖ ≤ 1) →
    ‖(make fun e => H (x e) (y e)-S.approximation (x e) (y e)).toEuclideanLin.toContinuousLinearMap‖
        ≤ A*(P.K^(-(1/2 : ℝ))+P.K^(-(2/(p : ℝ)))) →
    ‖(make J).toEuclideanLin.toContinuousLinearMap‖^p ≤ C*(μ*∑ e ∈ edges, ‖J e‖^p) →
    ‖(make fun e => H (x e) (y e)-T.reportedKernel (x e) (y e)).toEuclideanLin.toContinuousLinearMap‖
      ≤ (2*A+9*C^(1/(p : ℝ)))*θ := by
  intro P μ T J make hCount hf hg hActive hPower
  have hp₀ : 0 < p := by omega
  have hp' : (8 : ℝ) ≤ p := by exact_mod_cast hp
  have hpPos : (0 : ℝ) < p := by linarith
  obtain ⟨hK,hδ,_,_,hThreshold,_,hRδ⟩ := listParams_bounds hθ hθ₁ hpPos
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hT : T.pairs = S.pairs ∧ T.additions = S.additions ∧
      T.activeX = S.activeX ∧ T.activeY = S.activeY := by
    unfold T IncidenceListState.reportAfter
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have hBound (e : M.Point ℤ) (_ : e ∈ edges) : ‖J e‖ ≤ P.R*P.δ := by
    unfold J
    rw [norm_sub_rev]
    exact (T.reportDifference_bound P.δ hδ.le
      (by simpa only [hT.1] using hf) (by simpa only [hT.1] using hg) _ _).trans
        (mul_le_mul_of_nonneg_right (by rw [hT.2.1]; exact_mod_cast hCount) hδ.le)
  have hMass : μ*(edges.filter fun e => J e ≠ 0).card ≤ P.lambdaMin := by
    have h := T.reportDifference_mass edges x y (fun _ => μ) (fun _ _ => hμ)
    have he : (edges.filter fun e => J e ≠ 0) =
        edges.filter fun e => T.reportedKernel (x e) (y e) ≠ T.approximation (x e) (y e) := by
      apply filter_congr
      intro e _
      dsimp only [J]
      rw [sub_ne_zero]
      exact ne_comm
    rw [he]
    simp only [sum_const,nsmul_eq_mul,mul_comm _ μ] at h
    exact h.trans (S.reportAfter_gap_le _ _ _ _ hThreshold.le)
  have hOp : ‖(make J).toEuclideanLin.toContinuousLinearMap‖ ≤
      9*C^(1/(p : ℝ))*θ := by
    have h := norm_from_support_power edges J hp₀ (norm_nonneg _) (by positivity)
      hC hμ hBound hPower
    have h₁ := Real.rpow_le_rpow (by positivity : 0 ≤ μ*(edges.filter fun e => J e ≠ 0).card)
      hMass (by positivity : 0 ≤ 1/(p : ℝ))
    have h₂ := reportParam_inverse_le hθ hθ₁ (u := 1) (p := (p : ℝ)) zero_le_one (by linarith)
    refine h.trans ?_
    calc
      _ ≤ C^(1/(p : ℝ))*(9*P.K^(4*(p : ℝ)))*P.lambdaMin^(1/(p : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hRδ (Real.rpow_nonneg hC _)) h₁
          (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = (9*C^(1/(p : ℝ)))*(P.K^(4*(p : ℝ))*P.lambdaMin^(1/(p : ℝ))) := by ring
      _ = 9*C^(1/(p : ℝ))*P.K^(-1 : ℝ) := by rw [reportParam_delay_power hθ hpPos]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hActive' : ‖(make fun e => H (x e) (y e)-S.approximation (x e) (y e)).toEuclideanLin.toContinuousLinearMap‖
      ≤ (2*A)*θ := by
    have h₁ := reportParam_inverse_le hθ hθ₁ (u := 1/2) (p := (p : ℝ)) (by norm_num) (by linarith)
    have h₂ := reportParam_inverse_le hθ hθ₁ (u := 2/(p : ℝ)) (p := (p : ℝ))
      (by positivity) (by field_simp; norm_num)
    exact hActive.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA).trans_eq (by ring))
  have hMat : (make fun e => H (x e) (y e)-T.reportedKernel (x e) (y e)) =
      (make fun e => H (x e) (y e)-S.approximation (x e) (y e)) + make J := by
    have hApp (e : M.Point ℤ) : T.approximation (x e) (y e) = S.approximation (x e) (y e) := by
      simp only [IncidenceListState.approximation,hT.1,hT.2.2.1,hT.2.2.2]
    have he (e : M.Point ℤ) : H (x e) (y e)-T.reportedKernel (x e) (y e) =
        (H (x e) (y e)-S.approximation (x e) (y e))+J e := by
      dsimp only [J]
      rw [hApp]
      ring
    ext i j
    simp only [make,he,M.incidenceEntry_add]
    rfl
  rw [hMat,map_add]
  exact (norm_add_le _ _).trans ((add_le_add hActive' hOp).trans_eq (by ring))

end GradedModel

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Each cell consumes a charge on its own points. Integrating a bound on
the cumulative charge at each point bounds the weighted number of cells. -/
theorem cellMass_of_pointCharges {Ω C : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B : Finset Ω) (cells : Finset C) (points : C → Finset Ω)
    (hPt : ∀ c ∈ cells, points c ⊆ B) (charge : C → Ω → ℝ) {threshold K : ℝ}
    (hLocal : ∀ c ∈ cells, threshold*finiteMass μ (points c) ≤ ∑ ω ∈ points c, μ ω*charge c ω)
    (hTotal : ∀ ω ∈ B, (∑ c ∈ cells.filter (fun c => ω ∈ points c), charge c ω) ≤ K) :
    threshold*(∑ c ∈ cells, finiteMass μ (points c)) ≤ K*finiteMass μ B := by
  rw [mul_sum]
  refine (sum_le_sum hLocal).trans ?_
  calc
    _ = ∑ c ∈ cells, ∑ ω ∈ B, if ω ∈ points c then μ ω*charge c ω else 0 := by
      refine sum_congr rfl fun c hc => ?_
      rw [← sum_filter]
      congr 1
      ext ω
      constructor
      · exact fun h => mem_filter.mpr ⟨hPt c hc h,h⟩
      · exact fun h => (mem_filter.mp h).2
    _ = ∑ ω ∈ B, μ ω*(∑ c ∈ cells.filter (fun c => ω ∈ points c), charge c ω) := by
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [← sum_filter,mul_sum]
    _ ≤ _ := by
      rw [finiteMass,mul_sum]
      exact sum_le_sum fun ω hω => by
        rw [mul_comm K]
        exact mul_le_mul_of_nonneg_left (hTotal ω hω) (hμ ω)

def maskValue (b : Bool) : ℝ := if b then 1 else 0

theorem maskDrop_eq_value_sub {a b : Bool} (h : b = true → a = true) :
    maskDrop a b = maskValue a-maskValue b := by
  cases a <;> cases b <;> simp [maskDrop,maskValue] at h ⊢

theorem maskDrop_branch (mask : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, mask (i+1) = true → mask i = true) :
    (∑ i ∈ range n, maskDrop (mask i) (mask (i+1))) ≤ 1 := by
  have hSum : (∑ i ∈ range n, maskDrop (mask i) (mask (i+1))) =
      maskValue (mask 0)-maskValue (mask n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _))),
        maskDrop_eq_value_sub (h n (Nat.lt_succ_self _))]
      ring
  rw [hSum]
  have ha (b : Bool) : 0 ≤ maskValue b ∧ maskValue b ≤ 1 := by cases b <;> norm_num [maskValue]
  linarith [(ha (mask 0)).2,(ha (mask n)).1]

theorem branch_addition_charge (counts : ℕ → ℕ) (n R : ℕ) (hR : counts n ≤ R) :
    (∑ i ∈ range n, ((counts (i+1) : ℝ)-counts i)) ≤ R := by
  have hSum : (∑ i ∈ range n, ((counts (i+1) : ℝ)-counts i)) = (counts n : ℝ)-counts 0 := by
    clear hR
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  rw [hSum]
  have hEnd : (counts n : ℝ) ≤ R := by exact_mod_cast hR
  linarith [show (0 : ℝ) ≤ counts 0 by positivity]

theorem inheritedList_changes {Ω C : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B : Finset Ω) (additions replacements : Finset C) (points : C → Finset Ω)
    (hSub : ∀ c ∈ additions ∪ replacements, points c ⊆ B)
    (a m : C → Ω → ℝ) {R threshold : ℝ} (hThreshold : 0 < threshold)
    (hAdd : ∀ c ∈ additions, finiteMass μ (points c) ≤ ∑ ω ∈ points c, μ ω*a c ω)
    (hMask : ∀ c ∈ replacements, threshold*finiteMass μ (points c) ≤ ∑ ω ∈ points c, μ ω*m c ω)
    (hAddBranch : ∀ ω ∈ B, (∑ c ∈ additions.filter (fun c => ω ∈ points c), a c ω) ≤ R)
    (hMaskBranch : ∀ ω ∈ B, (∑ c ∈ replacements.filter (fun c => ω ∈ points c), m c ω) ≤ 2) :
    (∑ c ∈ additions ∪ replacements, finiteMass μ (points c)) ≤
      (R+2/threshold)*finiteMass μ B := by
  have h₁ := cellMass_of_pointCharges μ hμ B additions points
    (fun c hc => hSub c (mem_union_left _ hc)) a
    (threshold := 1) (fun c hc => by simpa only [one_mul] using hAdd c hc) hAddBranch
  have h₂ := cellMass_of_pointCharges μ hμ B replacements points
    (fun c hc => hSub c (mem_union_right _ hc)) m hMask hMaskBranch
  rw [one_mul] at h₁
  have h₂' : (∑ c ∈ replacements, finiteMass μ (points c)) ≤ (2/threshold)*finiteMass μ B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hThreshold,mul_comm]
    exact h₂
  calc
    _ ≤ (∑ c ∈ additions, finiteMass μ (points c))+(∑ c ∈ replacements, finiteMass μ (points c)) :=
      by
        have hDisj : Disjoint additions (replacements \ additions) := by
          rw [disjoint_left]
          exact fun _ ha hr => (mem_sdiff.mp hr).2 ha
        have hUnion : additions ∪ replacements = additions ∪ (replacements \ additions) := by
          ext c
          simp only [mem_union,mem_sdiff]
          tauto
        rw [hUnion,sum_union hDisj]
        have hSub' : replacements \ additions ⊆ replacements := sdiff_subset
        have hSum := sum_le_sum_of_subset_of_nonneg (f := fun c => finiteMass μ (points c)) hSub'
          (fun c _ _ => sum_nonneg fun ω _ => hμ ω)
        exact add_le_add le_rfl hSum
    _ ≤ _ := (add_le_add h₁ h₂').trans_eq (by ring)

theorem fixedListChanges {C : Type*} (roots : Finset C) (T : C → FreshRootTree)
    (hT : ∀ c ∈ roots, (T c).Valid) {w R threshold inherited : ℝ} (hThreshold : 0 < threshold) (hR : 0 ≤ R)
    (hRoots : (∑ c ∈ roots, (T c).mass) ≤ w)
    (hInherited : inherited ≤ (R+2/threshold)*w)
    (changes : C → ℝ) (hChanges : ∀ c ∈ roots, changes c ≤ (1+R+2/threshold)*(T c).totalMass) :
    inherited+(∑ c ∈ roots, changes c) ≤
      (R+2/threshold+(4/3)*(1+R+2/threshold))*w := by
  have hF := freshCarleson_forest roots T hT hRoots
  have hC : 0 ≤ 1+R+2/threshold := by positivity
  calc
    _ ≤ (R+2/threshold)*w+((1+R+2/threshold)*(∑ c ∈ roots, (T c).totalMass)) := by
      rw [mul_sum]
      exact add_le_add hInherited (sum_le_sum hChanges)
    _ ≤ (R+2/threshold)*w+(1+R+2/threshold)*((4/3)*w) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hF hC)
    _ = _ := by ring

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilpotentActions

def IncidenceListState.GoodFactors {X Y : Type*} (δ : ℝ) (S : IncidenceListState X Y) : Prop :=
  ∀ p ∈ S.pairs, (∀ x, ‖p.1 x‖ ≤ δ) ∧ (∀ y, ‖p.2 y‖ ≤ 1)

def IncidenceListState.KeepsHistory {X Y : Type*} (δ : ℝ) (S T : IncidenceListState X Y) : Prop :=
  S.pairs <+: T.pairs ∧ (∀ x, T.activeX x = true → S.activeX x = true) ∧
    (∀ y, T.activeY y = true → S.activeY y = true) ∧
    T.reportedX = S.reportedX ∧ T.reportedY = S.reportedY ∧ (S.GoodFactors δ → T.GoodFactors δ)

theorem IncidenceListState.KeepsHistory.refl {X Y : Type*} (δ : ℝ) (S : IncidenceListState X Y) :
    S.KeepsHistory δ S := ⟨⟨[],by simp⟩,fun _ => id,fun _ => id,rfl,rfl,id⟩

theorem IncidenceListState.KeepsHistory.trans {X Y : Type*} {δ : ℝ} {S T U : IncidenceListState X Y}
    (hST : S.KeepsHistory δ T) (hTU : T.KeepsHistory δ U) : S.KeepsHistory δ U := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hST
  obtain ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩ := hTU
  exact ⟨h₁.trans j₁,fun x h => h₂ x (j₂ x h),fun y h => h₃ y (j₃ y h),
    j₄.trans h₄,j₅.trans h₅,j₆ ∘ h₆⟩

set_option maxHeartbeats 1000000 in
theorem incidenceCellPass_keepsHistory {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y) (hProb : (∑ x, ∑ y, μ x y) = 1)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (H : X → Y → ℂ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) :
    let D := incidenceCellPassData μ hμ hProb ρX ρY hρX hρY hX hY K hδ H
    S.KeepsHistory δ (processCell D R β S).state := by
  intro D
  have hMask {P : Prop} [Decidable P] {b : Bool} (h : (if P then false else b) = true) : b = true := by
    by_cases hP : P <;> simp_all
  have hPrune (T : IncidenceListState X Y) : T.KeepsHistory δ (D.prune T) := by
    change T.KeepsHistory δ (pruneCellState μ ρX ρY K H T)
    unfold pruneCellState IncidenceListState.KeepsHistory
    refine ⟨⟨[],by rw [List.append_nil]; rfl⟩,?_,?_,rfl,rfl,id⟩
    · intro x hx
      simp only [IncidenceListState.deleteY,IncidenceListState.deleteX] at hx
      exact hMask hx
    · intro y hy
      simp only [IncidenceListState.deleteY,IncidenceListState.deleteX] at hy
      exact hMask hy
  have hAppend (T : IncidenceListState X Y) (h : ¬ D.boundedTests T) :
      T.KeepsHistory δ (D.append T h) := by
    obtain ⟨f,g,hf,hg,hChoose⟩ :=
      (Classical.choose_spec (exists_appendCellState μ hμ hProb hδ H T h)).2.2.2.2
    change T.KeepsHistory δ (Classical.choose (exists_appendCellState μ hμ hProb hδ H T h))
    rw [hChoose]
    refine ⟨⟨_,rfl⟩,fun _ => id,fun _ => id,rfl,rfl,?_⟩
    intro hOld p hp
    simp only [IncidenceListState.appendTest,List.mem_append,List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hOld p hp
    · constructor
      · intro x
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x) hδ.le
      · intro y
        simpa only [norm_star] using hg y
  have hTrace (l : List (CellOperation (IncidenceListState X Y))) (s t : IncidenceListState X Y)
      (ht : validCellTrace D s l t) : s.KeepsHistory δ t := by
    induction l generalizing s t with
    | nil =>
      change s = t at ht
      subst t
      exact IncidenceListState.KeepsHistory.refl δ s
    | cons op rest ih =>
      obtain ⟨rfl,hOp,hRest⟩ := ht
      have hLocal : op.incoming.KeepsHistory δ op.outgoing := by
        cases he : op.kind with
        | prune =>
          have hEq : op.outgoing = D.prune op.incoming := by simpa [CellOperation.valid,he] using hOp
          rw [hEq]
          exact hPrune _
        | append =>
          obtain ⟨h,hEq⟩ : ∃ h : ¬ D.boundedTests op.incoming, op.outgoing = D.append op.incoming h := by
            simpa [CellOperation.valid,he] using hOp
          rw [hEq]
          exact hAppend _ h
      exact hLocal.trans (ih _ _ hRest)
  exact hTrace _ _ _ (processCell_trace D R β S)

set_option maxHeartbeats 1200000 in
theorem reportedCellPass_factors {E X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → Y → ℝ) (hμ : ∀ x y, 0 ≤ μ x y) (hProb : (∑ x, ∑ y, μ x y) = 1)
    (ρX : X → ℝ) (ρY : Y → ℝ) (hρX : ∀ x, 0 ≤ ρX x) (hρY : ∀ y, 0 ≤ ρY y)
    (hX : ∀ x, ∑ y, μ x y ≤ ρX x) (hY : ∀ y, ∑ x, μ x y ≤ ρY y)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (H : X → Y → ℂ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) (hS : S.GoodFactors δ) (hCount : S.additions ≤ R)
    (edges : Finset E) (x : E → X) (y : E → Y) (μE : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let D := incidenceCellPassData μ hμ hProb ρX ρY hρX hρY hX hY K hδ H
    let T := (processCell D R β S).state.reportAfter edges x y μE τ
    T.reportedList.length ≤ R ∧
      (∀ p ∈ T.reportedList, (∀ a, ‖p.1 a‖ ≤ 1) ∧ (∀ b, ‖p.2 b‖ ≤ 1)) ∧
      T.reportedGap edges x y μE ≤ τ := by
  intro D T
  let U := (processCell D R β S).state
  have hU : U.GoodFactors δ :=
    (incidenceCellPass_keepsHistory μ hμ hProb ρX ρY hρX hρY hX hY K hδ H R β S).2.2.2.2.2 hS
  have hc : U.additions ≤ R := processCell_count_le D R β S hCount
  have hT : T.pairs = U.pairs ∧ T.additions = U.additions := by
    dsimp only [T,IncidenceListState.reportAfter]
    split <;> exact ⟨rfl,rfl⟩
  have hGood : T.GoodFactors δ := by
    simp only [IncidenceListState.GoodFactors,hT.1]
    exact hU
  refine ⟨?_,T.reportedKernel_factor_bounds δ hδ.le hδ₁
    (fun p hp => (hGood p hp).1) (fun p hp => (hGood p hp).2),
    U.reportAfter_gap_le edges x y μE hτ⟩
  simp only [IncidenceListState.reportedList,List.length_map,← T.additions_eq_length,hT.2]
  exact hc

theorem reportedList_no_append_no_sync {E X Y : Type*} (δ : ℝ) {S U : IncidenceListState X Y}
    (hHistory : S.KeepsHistory δ U) (hCount : U.additions = S.additions)
    (edges : Finset E) (x : E → X) (y : E → Y) (μ : E → ℝ) {τ : ℝ}
    (hτ : U.reportedGap edges x y μ ≤ τ) :
    (U.reportAfter edges x y μ τ).reportedList = S.reportedList := by
  have hLen : U.pairs.length = S.pairs.length := by
    simpa only [U.additions_eq_length,S.additions_eq_length] using hCount
  obtain ⟨hPrefix,_,_,hX,hY,_⟩ := hHistory
  obtain ⟨l,hl⟩ := hPrefix
  have hl₀ : l.length = 0 := by
    have h := congrArg List.length hl
    rw [List.length_append,hLen] at h
    omega
  have hlNil : l = [] := List.length_eq_zero_iff.mp hl₀
  subst l
  have hp : U.pairs = S.pairs := by simpa using hl.symm
  rw [IncidenceListState.reportAfter,if_neg (not_lt_of_ge hτ)]
  exact IncidenceListState.reportedList_eq_of_no_change hp hX hY

/-- Each new freezing region contributes one root change and the changes in its fixed-input list. -/
theorem listChangeMass_of_freezeMass {Ω C : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B : Finset Ω) (changes inherited roots : Finset C) (cells region : C → Finset C)
    (points : C → Finset Ω) {F L : ℝ} (hL : 0 ≤ L)
    (hCover : changes ⊆ inherited ∪ roots.biUnion region)
    (hInherit : (∑ c ∈ inherited, finiteMass μ (points c)) ≤ L * finiteMass μ B)
    (hRoot : (∑ c ∈ roots, finiteMass μ (points c)) ≤ F * finiteMass μ B)
    (hRegion : ∀ c ∈ roots, region c ⊆ cells c)
    (hFixed : ∀ c ∈ roots, (∑ a ∈ cells c, finiteMass μ (points a)) ≤
      L * finiteMass μ (points c)) :
    (∑ c ∈ changes, finiteMass μ (points c)) ≤ L*(1+F)*finiteMass μ B := by
  let w (c : C) := finiteMass μ (points c)
  have hw (c : C) : 0 ≤ w c := sum_nonneg fun ω _ => hμ ω
  have hUnion := sum_union_inter (s₁ := inherited) (s₂ := roots.biUnion region) (f := w)
  have hUnion' : ∑ c ∈ inherited ∪ roots.biUnion region, w c ≤
      (∑ c ∈ inherited, w c)+(∑ c ∈ roots.biUnion region, w c) := by
    linarith [sum_nonneg (s := inherited ∩ roots.biUnion region) (fun c _ => hw c)]
  have hRegions (s : Finset C) : ∑ a ∈ s.biUnion region, w a ≤ ∑ c ∈ s, ∑ a ∈ region c, w a := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [biUnion_insert, sum_insert hc]
      have h := sum_union_inter (s₁ := region c) (s₂ := s.biUnion region) (f := w)
      linarith [sum_nonneg (s := region c ∩ s.biUnion region) (fun a _ => hw a)]
  calc
    _ ≤ ∑ c ∈ inherited ∪ roots.biUnion region, w c :=
      sum_le_sum_of_subset_of_nonneg hCover (fun c _ _ => hw c)
    _ ≤ (∑ c ∈ inherited, w c)+(∑ c ∈ roots.biUnion region, w c) := hUnion'
    _ ≤ L*finiteMass μ B + ∑ c ∈ roots, L*w c := by
      refine add_le_add hInherit ((hRegions roots).trans ?_)
      exact sum_le_sum fun c hc =>
        (sum_le_sum_of_subset_of_nonneg (hRegion c hc) (fun a _ _ => hw a)).trans (hFixed c hc)
    _ ≤ L*finiteMass μ B + L*(F*finiteMass μ B) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hRoot hL)
    _ = _ := by ring

/-- A cell with no append, restart, or mask synchronization keeps the parent's
ordered list on the physical vertex sets. -/
theorem reportedList_change_subset {C X Y : Type*} (retained added restarted synchronized : Finset C)
    (parent : C → C) (state : C → IncidenceListState X Y)
    (hSame : ∀ c ∈ retained, c ∉ added → c ∉ restarted → c ∉ synchronized →
      (state c).pairs = (state (parent c)).pairs ∧
      (state c).reportedX = (state (parent c)).reportedX ∧
      (state c).reportedY = (state (parent c)).reportedY) :
    retained.filter (fun c => (state c).reportedList ≠ (state (parent c)).reportedList) ⊆
      added ∪ restarted ∪ synchronized := by
  intro c hc
  by_contra! h
  obtain ⟨hc₀,hc₁⟩ := mem_filter.mp hc
  simp only [mem_union,not_or] at h
  obtain ⟨hp,hx,hy⟩ := hSame c hc₀ h.1.1 h.1.2 h.2
  exact hc₁ (IncidenceListState.reportedList_eq_of_no_change hp hx hy)

theorem frozenListCarleson {Ω C : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B : Finset Ω) (first later changes inherited : Finset C) (points : C → Finset Ω)
    (region : C → Finset C) (hCover : changes ⊆ inherited ∪ (first ∪ later).biUnion region)
    {L : ℝ} (hL : 0 ≤ L)
    (hInherit : (∑ c ∈ inherited, finiteMass μ (points c)) ≤ L*finiteMass μ B)
    (hFixed : ∀ c ∈ first ∪ later, (∑ a ∈ region c, finiteMass μ (points a)) ≤ L*finiteMass μ (points c))
    (hFirst : (↑first : Set C).PairwiseDisjoint points)
    (hSub : ∀ c ∈ first ∪ later, points c ⊆ B)
    (n : ℕ) (steps : C → Finset ℕ) (hSteps : ∀ c ∈ later, steps c ⊆ range n)
    (hDis : ∀ ω ∈ B, (↑(later.filter (fun c => ω ∈ points c)) : Set C).PairwiseDisjoint steps)
    (d : ℕ → Ω → ℝ) (hd : ∀ i ω, 0 ≤ d i ω) {τ J : ℝ} (hτ : 0 < τ)
    (hTotal : ∀ ω ∈ B, (∑ i ∈ range n, d i ω) ≤ J)
    (hCharge : ∀ c ∈ later, τ*finiteMass μ (points c) ≤
      ∑ ω ∈ points c, μ ω*(∑ i ∈ steps c, d i ω)) :
    (∑ c ∈ changes, finiteMass μ (points c)) ≤ L*(2+J/τ)*finiteMass μ B := by
  have hRoot := freezeCarleson μ hμ B first later points hFirst hSub n steps hSteps hDis d hd hτ hTotal hCharge
  have hC := listChangeMass_of_freezeMass μ hμ B changes inherited (first ∪ later) region region points
    hL hCover hInherit hRoot (fun _ _ => Subset.rfl) hFixed
  convert hC using 1 <;> ring

set_option maxHeartbeats 900000 in
/-- The fixed-input list budget and the freezing budget depend polynomially on `J/θ`. -/
theorem freezingListBudget_polynomial {p : ℝ} (hp : 8 ≤ p) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ ∀ {θ J : ℝ}, 0 < θ → θ ≤ 1 → 1 ≤ J →
      let P := listParams θ p
      let B := (P.R : ℝ)+2/P.lambdaMin
      (B+(4/3)*(1+B))*(2+J/θ^p) ≤ C*(J/θ)^E := by
  have hp₀ : 0 < p := by linarith
  let a := 8*p
  let b := p*(4*p+1)
  let e := max a b
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he : 0 ≤ e := ha.trans (le_max_left _ _)
  let C := 3*((7/3)*11*(16 : ℝ)^e+4/3)
  refine ⟨C,p*e+p,by dsimp [C]; positivity,by positivity,?_⟩
  intro θ J hθ hθ₁ hJ P B
  obtain ⟨hK,hδ,_,_,_,_,hRD⟩ := listParams_bounds hθ hθ₁ hp₀
  have hK₁ : 1 ≤ P.K := by linarith
  have hK₀ : 0 < P.K := by linarith
  have hδinv : P.δ⁻¹ = P.K^(4*p) := by
    change (P.K^(-(4*p)))⁻¹ = _
    rw [Real.rpow_neg hK₀.le,inv_inv]
  have hR : (P.R : ℝ) ≤ 9*P.K^a := by
    calc
      _ = ((P.R : ℝ)*P.δ)*P.δ⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hδ.ne',mul_one]
      _ ≤ (9*P.K^(4*p))*P.δ⁻¹ := mul_le_mul_of_nonneg_right hRD (by positivity)
      _ = _ := by
        rw [hδinv,mul_assoc,← Real.rpow_add hK₀,show 4*p+4*p = a by dsimp [a]; ring]
  have hΛ : P.lambdaMin⁻¹ = P.K^b := by
    change (P.K^(-b))⁻¹ = _
    rw [Real.rpow_neg hK₀.le,inv_inv]
  have hB : B ≤ 11*P.K^e := by
    dsimp only [B]
    rw [div_eq_mul_inv,hΛ]
    have h₁ := Real.rpow_le_rpow_of_exponent_le hK₁ (le_max_left a b)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hK₁ (le_max_right a b)
    linarith
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  let x := J/θ
  have hx : 1 ≤ x := (le_div_iff₀ hθ).mpr (by linarith)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hJp : J ≤ J^p := by
    conv_lhs => rw [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have hxPow : x^p = J^p/θ^p := by
    dsimp [x]
    exact Real.div_rpow (zero_le_one.trans hJ) hθ.le p
  have hFreeze : 2+J/θ^p ≤ 3*x^p := by
    have hOne := Real.one_le_rpow hx hp₀.le
    have hDiv : J/θ^p ≤ J^p/θ^p := div_le_div_of_nonneg_right hJp (Real.rpow_nonneg hθ.le p)
    rw [← hxPow] at hDiv
    linarith
  have hScale : P.K ≤ 16*x^p := by
    change 16*θ^(-p) ≤ _
    rw [Real.rpow_neg hθ.le,hxPow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow hJ hp₀.le) (Real.rpow_nonneg hθ.le _)
  have hKE : P.K^e ≤ (16 : ℝ)^e*x^(p*e) := by
    refine (Real.rpow_le_rpow hK₀.le hScale he).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hx₀.le _),Real.rpow_mul hx₀.le]
  have hOne := Real.one_le_rpow hx (mul_nonneg hp₀.le he)
  have hFixed : B+(4/3)*(1+B) ≤ (((7/3)*11*(16 : ℝ)^e+4/3))*x^(p*e) := by
    have h' := hB.trans (mul_le_mul_of_nonneg_left hKE (show 0 ≤ (11 : ℝ) by norm_num))
    nlinarith only [h',hOne]
  calc
    _ ≤ (((7/3)*11*(16 : ℝ)^e+4/3)*x^(p*e))*(3*x^p) :=
      mul_le_mul hFixed hFreeze (by positivity) (by positivity)
    _ = C*x^(p*e+p) := by rw [Real.rpow_add hx₀]; dsimp [C]; ring

namespace GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {X Y : Type*} [Fintype X] [Fintype Y]

set_option maxHeartbeats 1000000 in
/-- The normalized incidence operator changes by order `θ` when the mean absolute
difference of the two inputs is at most `θ^p`. -/
theorem frozenInput_error (edges : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (U V : M.Point ℤ → ℂ) {t θ L C : ℝ} {p : ℕ}
    (hp : 0 < p) (ht : 0 < t) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hU : ∀ e ∈ edges, ‖U e‖ ≤ 1) (hV : ∀ e ∈ edges, ‖V e‖ ≤ 1) :
    let μ := (t^M.homogeneousDimension)⁻¹
    let make (K : M.Point ℤ → ℂ) : Matrix X Y ℂ :=
      fun i j => M.incidenceEntry edges K t (rowX i) (rowY j)
    let D := make fun e => U e-V e
    μ*(∑ e ∈ edges, ‖U e-V e‖) ≤ θ^p →
    ‖D.toEuclideanLin.toContinuousLinearMap‖^p ≤ C*(μ*∑ e ∈ edges, ‖U e-V e‖^p) →
    ∀ approximation : M.Point ℤ → ℂ,
    ‖(make fun e => V e-approximation e).toEuclideanLin.toContinuousLinearMap‖ ≤ L*θ →
    ‖(make fun e => U e-approximation e).toEuclideanLin.toContinuousLinearMap‖ ≤
      (L+(C*2^(p-1))^(1/(p : ℝ)))*θ := by
  intro μ make D hMean hPower approximation hFrozen
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hPoint (e : M.Point ℤ) (he : e ∈ edges) : ‖U e-V e‖^p ≤ 2^(p-1)*‖U e-V e‖ := by
    have h : ‖U e-V e‖ ≤ (2 : ℝ) :=
      (norm_sub_le (U e) (V e)).trans ((add_le_add (hU e he) (hV e he)).trans_eq (by norm_num))
    conv_lhs => rw [show p = (p-1)+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (norm_nonneg _)
  have hS : μ*(∑ e ∈ edges, ‖U e-V e‖^p) ≤ 2^(p-1)*θ^p := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hPoint) hμ).trans ?_
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hMean (by positivity)
  let K : ℝ := (C*2^(p-1))^(1/(p : ℝ))
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hKpow : K^p = C*2^(p-1) := by
    dsimp [K]
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ hpR,Real.rpow_one]
  have hD : ‖D.toEuclideanLin.toContinuousLinearMap‖ ≤ K*θ := by
    apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
    rw [mul_pow,hKpow,mul_assoc]
    exact hPower.trans (mul_le_mul_of_nonneg_left hS hC)
  have hSplit : (make fun e => U e-approximation e) =
      (make fun e => V e-approximation e)+D := by
    have hEq (e : M.Point ℤ) : U e-approximation e = (V e-approximation e)+(U e-V e) := by ring
    ext i j
    simp only [make,D,Matrix.add_apply,hEq,M.incidenceEntry_add]
    rfl
  rw [hSplit,map_add]
  exact (norm_add_le _ _).trans ((add_le_add hFrozen hD).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
/-- Combining the active-list error, delayed-report error, and freezing error
gives the local approximation for the current kernel. -/
theorem reportedFrozenCell_error (edges : Finset (M.Point ℤ)) (rowX : X → M.IncidenceRow)
    (rowY : Y → M.IncidenceRow) (x : M.Point ℤ → X) (y : M.Point ℤ → Y)
    (U : M.Point ℤ → ℂ) (H : X → Y → ℂ) (S : IncidenceListState X Y)
    {t θ A C : ℝ} {p : ℕ} (hp : 8 ≤ p) (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hU : ∀ e ∈ edges, ‖U e‖ ≤ 1) (hH : ∀ i j, ‖H i j‖ ≤ 1) :
    let P := listParams θ p
    let μ := (t^M.homogeneousDimension)⁻¹
    let make (f : M.Point ℤ → ℂ) : Matrix X Y ℂ := fun i j => M.incidenceEntry edges f t (rowX i) (rowY j)
    let V (e : M.Point ℤ) := H (x e) (y e)
    let T := S.reportAfter edges x y (fun _ => μ) P.lambdaMin
    let J (e : M.Point ℤ) := T.approximation (x e) (y e)-T.reportedKernel (x e) (y e)
    let D (e : M.Point ℤ) := U e-V e
    S.additions ≤ P.R → S.GoodFactors P.δ →
    ‖(make (fun e => V e-S.approximation (x e) (y e))).toEuclideanLin.toContinuousLinearMap‖ ≤
      A*(P.K^(-(1/2 : ℝ))+P.K^(-(2/(p : ℝ)))) →
    ‖(make J).toEuclideanLin.toContinuousLinearMap‖^p ≤ C*(μ*∑ e ∈ edges, ‖J e‖^p) →
    μ*(∑ e ∈ edges, ‖D e‖) ≤ θ^p →
    ‖(make D).toEuclideanLin.toContinuousLinearMap‖^p ≤ C*(μ*∑ e ∈ edges, ‖D e‖^p) →
    ‖(make (fun e => U e-T.reportedKernel (x e) (y e))).toEuclideanLin.toContinuousLinearMap‖ ≤
      (2*A+9*C^(1/(p : ℝ))+(C*2^(p-1))^(1/(p : ℝ)))*θ := by
  intro P μ make V T J D hCount hGood hActive hReported hMean hPower
  have hFrozen := M.reportedError edges rowX rowY x y S H hp hθ hθ₁ ht hA hC hCount
    (fun a ha => (hGood a ha).1) (fun a ha => (hGood a ha).2) hActive hReported
  let L := 2*A+9*C^(1/(p : ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  exact M.frozenInput_error edges rowX rowY U V (by omega : 0 < p) ht hθ.le hL hC
    hU (fun e _ => hH (x e) (y e)) hMean hPower (fun e => T.reportedKernel (x e) (y e)) hFrozen

end GradedModel

/-- The data observed at one cell, including the input chosen at its last
freeze and the row bounds needed by the finite cell procedure. -/
structure FrozenIncidenceCell (X Y E : Type*) [Fintype X] [Fintype Y] where
  mass : X → Y → ℝ
  mass_nonneg : ∀ x y, 0 ≤ mass x y
  mass_one : (∑ x, ∑ y, mass x y) = 1
  rowX : X → ℝ
  rowY : Y → ℝ
  rowX_nonneg : ∀ x, 0 ≤ rowX x
  rowY_nonneg : ∀ y, 0 ≤ rowY y
  mass_rowX : ∀ x, ∑ y, mass x y ≤ rowX x
  mass_rowY : ∀ y, ∑ x, mass x y ≤ rowY y
  frozenInput : X → Y → ℂ
  edges : Finset E
  vertexX : E → X
  vertexY : E → Y
  edgeMass : E → ℝ

namespace FrozenIncidenceCell

variable {X Y E C : Type*} [Fintype X] [Fintype Y]

def pass (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) :=
  processCell (incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput) R β S

def choosePass (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) : CellPassResult (IncidenceListState X Y) :=
  let out := c.pass K hδ R β S
  if out.stop = .accepted then out else c.pass K hδ R β (.initial X Y)

def report (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ)
    (S : IncidenceListState X Y) : IncidenceListState X Y :=
  (c.choosePass K hδ R β S).state.reportAfter c.edges c.vertexX c.vertexY c.edgeMass τ

theorem report_preserves (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ)
    (S : IncidenceListState X Y) (hS : S.GoodFactors δ) (hR : S.additions ≤ R) :
    (c.report K hδ R β τ S).GoodFactors δ ∧ (c.report K hδ R β τ S).additions ≤ R := by
  let D := incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput
  have hPass (s : IncidenceListState X Y) (hs : s.GoodFactors δ) (hCount : s.additions ≤ R) :
      (c.pass K hδ R β s).state.GoodFactors δ ∧ (c.pass K hδ R β s).state.additions ≤ R :=
    ⟨(incidenceCellPass_keepsHistory c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
      c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput R β s).2.2.2.2.2 hs,
      processCell_count_le D R β s hCount⟩
  let U := (c.choosePass K hδ R β S).state
  have hBoth : U.GoodFactors δ ∧ U.additions ≤ R := by
    dsimp only [U,choosePass]
    split
    · exact hPass S hS hR
    · exact hPass (.initial X Y) (by simp [IncidenceListState.GoodFactors,IncidenceListState.initial]) (Nat.zero_le _)
  change (U.reportAfter c.edges c.vertexX c.vertexY c.edgeMass τ).GoodFactors δ ∧
    (U.reportAfter c.edges c.vertexX c.vertexY c.edgeMass τ).additions ≤ R
  unfold IncidenceListState.reportAfter
  split <;> exact hBoth

theorem excludedMass_le_vertexMass (c : FrozenIncidenceCell X Y E) (S : IncidenceListState X Y) :
    cellExcludedMass c.mass S ≤ cellExcludedVertexMass c.rowX c.rowY S := by
  classical
  let L (x : X) (y : Y) := if S.activeX x = false then c.mass x y else 0
  let R' (x : X) (y : Y) := if S.activeY y = false then c.mass x y else 0
  have hPoint (x y) : (if S.activeX x && S.activeY y then 0 else c.mass x y) ≤ L x y+R' x y := by
    cases hx : S.activeX x <;> cases hy : S.activeY y <;> simp [L,R',hx,hy,c.mass_nonneg]
  have hL : (∑ x, ∑ y, L x y) ≤ ∑ x ∈ univ.filter (fun x => S.activeX x = false), c.rowX x := by
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : S.activeX x = false
    · simpa [L,hx] using c.mass_rowX x
    · simp [L,hx]
  have hR : (∑ x, ∑ y, R' x y) ≤ ∑ y ∈ univ.filter (fun y => S.activeY y = false), c.rowY y := by
    rw [sum_comm,sum_filter]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : S.activeY y = false
    · simpa [R',hy] using c.mass_rowY y
    · simp [R',hy]
  unfold cellExcludedMass cellExcludedVertexMass
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hPoint x y).trans ?_
  simp only [sum_add_distrib]
  exact add_le_add hL hR

set_option maxHeartbeats 1500000 in
theorem pass_charge_budget (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) :
    let U := (c.pass K hδ R β S).state
    δ^2*(U.additions : ℝ)+K^2*cellExcludedVertexMass c.rowX c.rowY U + residualEnergy c.mass (U.residual c.frozenInput) ≤
      δ^2*(S.additions : ℝ)+K^2*cellExcludedVertexMass c.rowX c.rowY S + residualEnergy c.mass (S.residual c.frozenInput) := by
  intro U
  let D := incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput
  let P (s : IncidenceListState X Y) := δ^2*(s.additions : ℝ)+K^2*cellExcludedVertexMass c.rowX c.rowY s
  let C' := incidenceOperationCharge c.rowX c.rowY K δ
  let out := processCell D R β S
  have hStep (op : CellOperation (IncidenceListState X Y)) (ho : op.valid D) :
      C' op = P op.outgoing-P op.incoming := by
    cases hk : op.kind with
    | prune =>
      have he : op.outgoing = D.prune op.incoming := by simpa [CellOperation.valid,hk] using ho
      have hCount : op.outgoing.additions = op.incoming.additions := by rw [he]; exact D.prune_count _
      dsimp only [C',incidenceOperationCharge,P]
      rw [hk,hCount]
      ring
    | append =>
      obtain ⟨hn,he⟩ : ∃ hn : ¬ D.boundedTests op.incoming, op.outgoing = D.append op.incoming hn := by
        simpa [CellOperation.valid,hk] using ho
      obtain ⟨hCount,hX,hY,_,_⟩ := Classical.choose_spec
        (exists_appendCellState c.mass c.mass_nonneg c.mass_one hδ c.frozenInput op.incoming hn)
      change op.outgoing = Classical.choose (exists_appendCellState c.mass c.mass_nonneg c.mass_one hδ c.frozenInput op.incoming hn) at he
      dsimp only [C',incidenceOperationCharge,P]
      rw [hk,he,hCount,Nat.cast_add,Nat.cast_one,cellExcludedVertexMass,cellExcludedVertexMass,hX,hY]
      ring
  have hTrace : validCellTrace D S out.log U := processCell_trace D R β S
  have hCost (log : List (CellOperation (IncidenceListState X Y))) (s u : IncidenceListState X Y)
      (h : validCellTrace D s log u) : (log.map C').sum = P u-P s := by
    induction log generalizing s with
    | nil =>
      change s = u at h
      subst s
      simp
    | cons op log ih =>
      obtain ⟨rfl,hOp,hNext⟩ := h
      simp only [List.map_cons,List.sum_cons,hStep op hOp,ih _ hNext]
      ring
  have hBudget := incidenceCellPass_charge c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput R β S
  change (out.log.map C').sum ≤ residualEnergy c.mass (S.residual c.frozenInput)-
    residualEnergy c.mass (U.residual c.frozenInput) at hBudget
  rw [hCost _ _ _ hTrace] at hBudget
  change P U+_ ≤ P S+_
  linarith

set_option maxHeartbeats 1100000 in
theorem freshPass_accepted (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β : ℝ)
    (hR : 1 < δ^2*(R : ℝ)) (hβ : 1 < K^2*β) (hF : ∀ x y, ‖c.frozenInput x y‖ ≤ 1) :
    (c.pass K hδ R β (.initial X Y)).stop = .accepted := by
  let S := IncidenceListState.initial X Y
  let out := c.pass K hδ R β S
  let U := out.state
  have hE : residualEnergy c.mass (U.residual c.frozenInput) ≥ 0 := by
    unfold residualEnergy fibreEnergy
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (c.mass_nonneg _ _) (sq_nonneg _)
  have hV : 0 ≤ cellExcludedVertexMass c.rowX c.rowY U :=
    add_nonneg (sum_nonneg fun x _ => c.rowX_nonneg x) (sum_nonneg fun y _ => c.rowY_nonneg y)
  have hInit := initialResidual_energy c.mass c.mass_nonneg c.frozenInput hF
  rw [c.mass_one] at hInit
  have hBudget := c.pass_charge_budget K hδ R β S
  have hInitV : cellExcludedVertexMass c.rowX c.rowY S = 0 := by
    simp [S,IncidenceListState.initial,cellExcludedVertexMass]
  have hInitA : S.additions = 0 := rfl
  rw [hInitA,hInitV,Nat.cast_zero,mul_zero,mul_zero,add_zero,zero_add] at hBudget
  have hSum := hBudget.trans hInit
  have hABound : δ^2*(U.additions : ℝ) ≤ 1 := by
    linarith only [hSum,hE,mul_nonneg (sq_nonneg K) hV]
  have hVBound : K^2*cellExcludedVertexMass c.rowX c.rowY U ≤ 1 := by
    linarith only [hSum,hE,mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) U.additions)]
  let D := incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput
  have hSound := processCell_sound D R β S
  change (match out.stop with
    | .accepted => D.fibreBound U ∧ D.boundedTests U ∧ D.excludedMass U ≤ β
    | .excludedMass => β < D.excludedMass U
    | .additionLimit => R ≤ D.count U) at hSound
  change out.stop = .accepted
  cases h : out.stop with
  | accepted => rfl
  | excludedMass =>
    rw [h] at hSound
    change β < cellExcludedMass c.mass U at hSound
    have h' := hSound.le.trans (c.excludedMass_le_vertexMass U)
    exact False.elim ((not_le_of_gt hβ) ((mul_le_mul_of_nonneg_left h' (sq_nonneg K)).trans hVBound))
  | additionLimit =>
    rw [h] at hSound
    change R ≤ U.additions at hSound
    have h' : (R : ℝ) ≤ U.additions := by exact_mod_cast hSound
    exact False.elim ((not_le_of_gt hR) ((mul_le_mul_of_nonneg_left h' (sq_nonneg δ)).trans hABound))

theorem choosePass_accepted (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) (hR : 1 < δ^2*(R : ℝ)) (hβ : 1 < K^2*β)
    (hF : ∀ x y, ‖c.frozenInput x y‖ ≤ 1) : (c.choosePass K hδ R β S).stop = .accepted := by
  dsimp only [choosePass]
  split
  · assumption
  · exact c.freshPass_accepted K hδ R β hR hβ hF

theorem listParams_fresh_thresholds {θ p : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hp : 0 < p) :
    let P := listParams θ p
    1 < P.δ^2*(P.R : ℝ) ∧ 1 < P.K^2*P.β := by
  intro P
  obtain ⟨hK,hδ,_⟩ := listParams_bounds hθ hθ₁ hp
  have hK₀ : (0 : ℝ) < P.K := by linarith
  have hCeil : 8*(P.δ⁻¹)^2 ≤ (P.R : ℝ) := Nat.le_ceil _
  have h := mul_le_mul_of_nonneg_left hCeil (sq_nonneg P.δ)
  have hCancel : P.δ^2*(8*(P.δ⁻¹)^2) = 8 := by
    calc
      _ = 8*(P.δ*P.δ⁻¹)^2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt hδ)]; norm_num
  have hBeta : P.β = 8*(P.K⁻¹)^2 := rfl
  rw [hCancel] at h
  constructor
  · linarith
  · rw [hBeta]
    have he : P.K^2*(8*(P.K⁻¹)^2) = 8 := by
      calc
        _ = 8*(P.K*P.K⁻¹)^2 := by ring
        _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt hK₀)]; norm_num
    rw [he]
    norm_num

theorem choosePass_conditions (c : FrozenIncidenceCell X Y E) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β : ℝ)
    (S : IncidenceListState X Y) (hR : 1 < δ^2*(R : ℝ)) (hβ : 1 < K^2*β)
    (hF : ∀ x y, ‖c.frozenInput x y‖ ≤ 1) :
    let U := (c.choosePass K hδ R β S).state
    cellFibreBound c.mass c.rowX c.rowY K c.frozenInput U ∧
      cellBoundedTests c.mass δ c.frozenInput U ∧ cellExcludedMass c.mass U ≤ β := by
  let D := incidenceCellPassData c.mass c.mass_nonneg c.mass_one c.rowX c.rowY c.rowX_nonneg
    c.rowY_nonneg c.mass_rowX c.mass_rowY K hδ c.frozenInput
  have hGood (T : IncidenceListState X Y) (hStop : (c.pass K hδ R β T).stop = .accepted) :
      let U := (c.pass K hδ R β T).state
      cellFibreBound c.mass c.rowX c.rowY K c.frozenInput U ∧
        cellBoundedTests c.mass δ c.frozenInput U ∧ cellExcludedMass c.mass U ≤ β := by
    have hSound := processCell_sound D R β T
    change (processCell D R β T).stop = .accepted at hStop
    dsimp only at hSound
    rw [hStop] at hSound
    exact hSound
  dsimp only [choosePass]
  by_cases hStop : (c.pass K hδ R β S).stop = .accepted
  · rw [if_pos hStop]
    exact hGood S hStop
  · rw [if_neg hStop]
    exact hGood _ (c.freshPass_accepted K hδ R β hR hβ hF)

def approximationState (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ) :
    ℕ → C → IncidenceListState X Y
  | 0, c => if retained 0 c then (cell 0 c).report K hδ R β τ (.initial X Y) else .initial X Y
  | j+1, c => if retained (j+1) c then
      (cell (j+1) c).report K hδ R β τ
        (if restarted (j+1) c then .initial X Y
          else approximationState cell parent retained restarted K hδ R β τ j (parent j c))
    else .initial X Y

theorem approximationState_invariants (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ) (j : ℕ) (c : C) :
    let S := approximationState cell parent retained restarted K hδ R β τ j c
    S.GoodFactors δ ∧ S.additions ≤ R := by
  have hInit : (IncidenceListState.initial X Y).GoodFactors δ ∧ (IncidenceListState.initial X Y).additions ≤ R := by
    simp [IncidenceListState.GoodFactors,IncidenceListState.initial]
  induction j generalizing c with
  | zero =>
    dsimp only [approximationState]
    split
    · exact (cell 0 c).report_preserves K hδ R β τ _ hInit.1 hInit.2
    · exact hInit
  | succ j ih =>
    dsimp only [approximationState]
    split
    · split
      · exact (cell (j+1) c).report_preserves K hδ R β τ _ hInit.1 hInit.2
      · exact (cell (j+1) c).report_preserves K hδ R β τ _ (ih (parent j c)).1 (ih (parent j c)).2
    · exact hInit

theorem approximationState_outside (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ)
    (j : ℕ) (c : C) (hc : retained j c = false) :
    (approximationState cell parent retained restarted K hδ R β τ j c).reportedList = [] := by
  cases j <;> simp [approximationState,hc,IncidenceListState.reportedList,IncidenceListState.initial]

def inheritedFreeze (parent : ℕ → C → C) (charge : C → ℕ → ℕ → ℝ) (τ : ℝ) : ℕ → C → ℕ
  | 0, _ => 0
  | j+1, c =>
    let i := inheritedFreeze parent charge τ j (parent j c)
    if τ < charge c i (j+1) then j+1 else i

theorem inheritedFreeze_le (parent : ℕ → C → C) (charge : C → ℕ → ℕ → ℝ) (τ : ℝ)
    (j : ℕ) (c : C) : inheritedFreeze parent charge τ j c ≤ j := by
  induction j generalizing c with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [inheritedFreeze]
    split
    · exact le_rfl
    · exact (ih (parent j c)).trans (Nat.le_succ j)

theorem inheritedFreeze_charge (parent : ℕ → C → C) (charge : C → ℕ → ℕ → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (h0 : ∀ c j, charge c j j = 0) (j : ℕ) (c : C) :
    charge c (inheritedFreeze parent charge τ j c) j ≤ τ := by
  cases j with
  | zero => simpa only [inheritedFreeze,h0]
  | succ j =>
    dsimp only [inheritedFreeze]
    split
    · exact (h0 c (j+1)).le.trans hτ
    · exact le_of_not_gt (by assumption)

def freezeRestart (parent : ℕ → C → C) (charge : C → ℕ → ℕ → ℝ) (τ : ℝ) : ℕ → C → Bool
  | 0, _ => true
  | j+1, c => decide (τ < charge c (inheritedFreeze parent charge τ j (parent j c)) (j+1))

theorem approximationState_unchanged (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ)
    (j : ℕ) (c : C) (hc : retained (j+1) c = true) (hr : restarted (j+1) c = false) :
    let S := approximationState cell parent retained restarted K hδ R β τ j (parent j c)
    let U := ((cell (j+1) c).pass K hδ R β S).state
    ((cell (j+1) c).pass K hδ R β S).stop = .accepted →
    U.additions = S.additions →
    U.reportedGap (cell (j+1) c).edges (cell (j+1) c).vertexX (cell (j+1) c).vertexY
      (cell (j+1) c).edgeMass ≤ τ →
    (approximationState cell parent retained restarted K hδ R β τ (j+1) c).reportedList = S.reportedList := by
  intro S U hAccepted hCount hGap
  dsimp only [approximationState]
  rw [if_pos hc,if_neg (by simp [hr])]
  let A := cell (j+1) c
  have hHistory : S.KeepsHistory δ U :=
    incidenceCellPass_keepsHistory A.mass A.mass_nonneg A.mass_one A.rowX A.rowY A.rowX_nonneg
      A.rowY_nonneg A.mass_rowX A.mass_rowY K hδ A.frozenInput R β S
  change ((A.choosePass K hδ R β S).state.reportAfter A.edges A.vertexX A.vertexY A.edgeMass τ).reportedList = S.reportedList
  dsimp only [choosePass]
  rw [if_pos hAccepted]
  exact reportedList_no_append_no_sync δ hHistory hCount A.edges A.vertexX A.vertexY A.edgeMass hGap

theorem approximationLists_bounds (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (R : ℕ) (β τ : ℝ) (j : ℕ) (c : C) :
    let L := (approximationState cell parent retained restarted K hδ R β τ j c).reportedList
    L.length ≤ R ∧ (∀ q ∈ L, (∀ x, ‖q.1 x‖ ≤ 1) ∧ (∀ y, ‖q.2 y‖ ≤ 1)) ∧
      (retained j c = false → L = []) := by
  intro L
  let S := approximationState cell parent retained restarted K hδ R β τ j c
  obtain ⟨hFactors,hCount⟩ := approximationState_invariants cell parent retained restarted K hδ R β τ j c
  refine ⟨?_,S.reportedKernel_factor_bounds δ hδ.le hδ₁ (fun q hq => (hFactors q hq).1)
    (fun q hq => (hFactors q hq).2),approximationState_outside cell parent retained restarted K hδ R β τ j c⟩
  simp only [L,IncidenceListState.reportedList,List.length_map]
  change S.pairs.length ≤ R
  rw [← S.additions_eq_length]
  exact hCount

def approximationReportChanged (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ) :
    ℕ × C → Prop
  | (0,c) => retained 0 c = true
  | (j+1,c) => retained (j+1) c = true ∧
    (approximationState cell parent retained restarted K hδ R β τ (j+1) c).reportedList ≠
      (approximationState cell parent retained restarted K hδ R β τ j (parent j c)).reportedList

def approximationReportEvent (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ) :
    ℕ × C → Prop
  | (0,c) => retained 0 c = true
  | (j+1,c) => retained (j+1) c = true ∧
    let S := approximationState cell parent retained restarted K hδ R β τ j (parent j c)
    let q := cell (j+1) c
    let out := q.pass K hδ R β S
    restarted (j+1) c = true ∨ out.stop ≠ .accepted ∨ out.state.additions ≠ S.additions ∨
      τ < out.state.reportedGap q.edges q.vertexX q.vertexY q.edgeMass

theorem approximationReportChanged_event (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C)
    (retained restarted : ℕ → C → Bool) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ) (a : ℕ × C) :
    approximationReportChanged cell parent retained restarted K hδ R β τ a →
      approximationReportEvent cell parent retained restarted K hδ R β τ a := by
  rcases a with ⟨j,c⟩
  cases j with
  | zero => exact id
  | succ j =>
    rintro ⟨hc,hChange⟩
    refine ⟨hc,?_⟩
    dsimp only
    by_contra! h
    obtain ⟨hr,hStop,hCount,hGap⟩ := h
    exact hChange (approximationState_unchanged cell parent retained restarted K hδ R β τ j c hc
      (Bool.eq_false_iff.mpr hr) hStop hCount hGap)

set_option maxHeartbeats 1200000 in
/-- The recursive lists inherit the freezing and fixed-input charging bounds.
The certificate consists of the disjoint first roots, variation charges for
later roots, and the fixed-input region bounds. -/
theorem approximationLists_carleson {Ω : Type*} (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (B : Finset Ω)
    (cell : ℕ → C → FrozenIncidenceCell X Y E) (parent : ℕ → C → C) (retained restarted : ℕ → C → Bool)
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (R : ℕ) (β τ : ℝ)
    (cells inherited first later : Finset (ℕ × C)) (points : ℕ × C → Finset Ω) (region : ℕ × C → Finset (ℕ × C))
    {L : ℝ} (hL : 0 ≤ L) (n : ℕ) (steps : ℕ × C → Finset ℕ)
    (d : ℕ → Ω → ℝ) (hd : ∀ i ω, 0 ≤ d i ω) {ε J : ℝ} (hε : 0 < ε) :
    letI : DecidableEq (ℕ × C) := Classical.decEq _
    cells.filter (approximationReportEvent cell parent retained restarted K hδ R β τ) ⊆
      inherited ∪ (first ∪ later).biUnion region →
    (∑ c ∈ inherited, finiteMass μ (points c)) ≤ L*finiteMass μ B →
    (∀ c ∈ first ∪ later, (∑ a ∈ region c, finiteMass μ (points a)) ≤ L*finiteMass μ (points c)) →
    (↑first : Set (ℕ × C)).PairwiseDisjoint points →
    (∀ c ∈ first ∪ later, points c ⊆ B) →
    (∀ c ∈ later, steps c ⊆ range n) →
    (∀ ω ∈ B, (↑(later.filter (fun c => ω ∈ points c)) : Set (ℕ × C)).PairwiseDisjoint steps) →
    (∀ ω ∈ B, (∑ i ∈ range n, d i ω) ≤ J) →
    (∀ c ∈ later, ε*finiteMass μ (points c) ≤ ∑ ω ∈ points c, μ ω*(∑ i ∈ steps c, d i ω)) →
    (∑ c ∈ cells.filter (approximationReportChanged cell parent retained restarted K hδ R β τ),
      finiteMass μ (points c)) ≤ L*(2+J/ε)*finiteMass μ B ∧
      (∑ c ∈ first ∪ later, finiteMass μ (points c)) ≤ (1+J/ε)*finiteMass μ B := by
  letI : DecidableEq (ℕ × C) := Classical.decEq _
  intro hCover hInherit hFixed hFirst hSub hSteps hDis hTotal hCharge
  have hSubEvent : cells.filter (approximationReportChanged cell parent retained restarted K hδ R β τ) ⊆
      cells.filter (approximationReportEvent cell parent retained restarted K hδ R β τ) := by
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,
      approximationReportChanged_event cell parent retained restarted K hδ R β τ c (mem_filter.mp hc).2⟩
  refine ⟨frozenListCarleson μ hμ B first later _ inherited points region (hSubEvent.trans hCover) hL
    hInherit hFixed hFirst hSub n steps hSteps hDis d hd hε hTotal hCharge,
    freezeCarleson μ hμ B first later points hFirst hSub n steps hSteps hDis d hd hε hTotal hCharge⟩

end FrozenIncidenceCell
end NilpotentActions
end
