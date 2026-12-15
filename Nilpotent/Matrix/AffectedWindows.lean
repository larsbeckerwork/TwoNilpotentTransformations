module

public import Nilpotent.Matrix.ColumnVariance

/-!
# Affected windows
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

abbrev TestEntry := ℤ → M.IncidenceRow → ℂ

def testMatrix (t : ℕ) (F : M.TestEntry) (p : M.IncidenceRow × M.IncidenceRow) :=
  if p.1 = M.referenceRow p.1.1 p.2 then (t:ℂ)⁻¹ * F p.1.1 p.2 else 0

variable {J : Type*} [Fintype J]

def leftInputAt (a : ℤ) (F : M.TestEntry) (U : M.IncidenceRow → J → ℂ)
    (r : M.IncidenceRow) (i : ℕ) : EuclideanSpace ℂ J :=
  star (F (a+i) r) • WithLp.toLp 2 (U (M.referenceRow (a+i) r))

theorem testMatrix_sum {t : ℕ} {a : ℤ} {R : Finset M.IncidenceRow} (r : M.IncidenceRow)
    (F : M.TestEntry) (f : M.IncidenceRow → ℂ)
    (hx : ∀ x ∈ Ico a (a+t), M.referenceRow x r ∈ R)
    (hr : ∀ u ∈ R, u.1 ∈ Ico a (a+t)) :
    (∑ u ∈ R, star (M.testMatrix t F (u,r))*f u) =
      ∑ i ∈ range t, star ((t:ℂ)⁻¹ * F (a+i) r)*f (M.referenceRow (a+i) r) := by
  rw [← sum_sample_interval t a (fun x => star ((t:ℂ)⁻¹*F x r)*f (M.referenceRow x r))]
  let e := fun x => M.referenceRow x r
  have hinj : Function.Injective e := by
    intro x y he
    exact congrArg Prod.fst he
  have hsub : (Ico a (a+t)).image e ⊆ R := image_subset_iff.mpr hx
  rw [← sum_subset hsub (f := fun u => star (M.testMatrix t F (u,r))*f u) ?_,
    sum_image hinj.injOn]
  · refine sum_congr rfl fun x _ => ?_
    simp [testMatrix,e,referenceRow]
  · intro x hx hnot
    have hn : x ≠ M.referenceRow x.1 r :=
      fun he => hnot (mem_image.mpr ⟨x.1,hr x hx,he.symm⟩)
    simp [testMatrix,hn]

theorem testMatrix_apply {t : ℕ} {a b : ℤ} {m : M.Vertical (R := ℤ)}
    (ht : 0 < t) (F : M.TestEntry) (U : M.IncidenceRow → J → ℂ)
    (r : M.sampleWindow t a b m) (j : J) :
    ((entryMatrix (M.sampleRectangle t a b m) (M.sampleWindow t a b m) (M.testMatrix t F))ᴴ *
      sampleMatrix (M.sampleRectangle t a b m) U) r j =
      simpleMean t (M.leftInputAt a F U r.val) j := by
  let R := M.sampleRectangle t a b m
  have hr (u) (hu : u ∈ R) : u.1 ∈ Ico a (a+t) := by
    have hm := mem_Ico.mp ((M.mem_sampleRectangle t a b m u).mp hu).1
    rw [mem_Ico]
    omega
  have he := M.testMatrix_sum r.val F (fun u => U u j) (fun x hx =>
    M.sampleWindow_left ht hx r.property) hr
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ (he.trans ?_)
  · rw [← sum_attach R,← univ_eq_attach]
    exact sum_congr rfl fun _ _ => rfl
  · simp only [simpleMean,sampleMean,one_smul,WithLp.ofLp_sum,Finset.sum_apply,leftInputAt,
      PiLp.smul_apply,smul_eq_mul,star_mul,star_inv₀,star_natCast,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable {J : Type*} [Fintype J]

def leftEnergyAt (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) (F : M.TestEntry)
    (U : M.IncidenceRow → J → ℂ) :=
  let R := M.sampleRectangle t a b m
  let W := M.sampleWindow t a b m
  matrixHSsq ((entryMatrix R W (M.testMatrix t F))ᴴ * sampleMatrix R U)/(t:ℝ)^M.rowDimension

theorem leftEnergyAt_eq {t : ℕ} (ht : 0 < t) (a b : ℤ) (m : M.Vertical (R := ℤ))
    (F : M.TestEntry) (U : M.IncidenceRow → J → ℂ) :
    (t:ℝ)^M.homogeneousDimension * M.leftEnergyAt t a b m F U =
      ∑ r ∈ M.sampleWindow t a b m, (t:ℝ)*‖simpleMean t (M.leftInputAt a F U r)‖^2 := by
  let := M.finiteIndex
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  have he : M.homogeneousDimension = M.rowDimension+1 := (Nat.sub_add_cancel hq).symm
  rw [leftEnergyAt,matrixHSsq,he,pow_succ,← sum_attach (M.sampleWindow t a b m),
    ← univ_eq_attach,sum_div,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [M.testMatrix_apply ht,EuclideanSpace.norm_sq_eq]
  field_simp

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def leftWindow (k : ℕ) (b : M.OriginChartIndex) (A : M.TestEntry) (z : ℤ) (old : Bool) :=
  let t := scale L K k
  M.leftEnergyAt t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2 A
    (M.listAtU hL K B.data (sampleState k old) z)

def leftReading (old : Bool) (k : ℕ) (b : M.OriginChartIndex) :=
  M.leftWindow γ hL B k b (H (sampleState k old) - C (sampleState k old))
    (if old then c₀ k b else c k b) old

def leftInput (old : Bool) (k : ℕ) (b : M.OriginChartIndex) :=
  M.leftInputAt (γ.1+b.1.1*scale L K k) (H (sampleState k old) - C (sampleState k old))
    (M.listAtU hL K B.data (sampleState k old) (if old then c₀ k b else c k b))

theorem leftReading_eq (old : Bool) (k : ℕ) :
    M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ old) k =
      columnSquareSum (V k) (M.gridColumnRows γ L K k) (scale L K k)
        (fun _ => 1) (M.leftInput γ hL B H C c c₀ old k) := by
  refine sum_congr rfl fun b _ => ?_
  exact M.leftEnergyAt_eq (truncationScale_pos hL K k) _ _ _
    (H (sampleState k old) - C (sampleState k old))
    (M.listAtU hL K B.data (sampleState k old) (if old then c₀ k b else c k b))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

/-- The child retains the physical row and the parent's column reference. -/
structure LeftPlacement (L K k : ℕ) where
  next : ((Σ _ : M.OriginChartIndex, M.IncidenceRow) × ℕ) →
    (Σ _ : M.OriginChartIndex, M.IncidenceRow)
  mem : ∀ p ∈ columnRows (V k) (M.gridColumnRows γ L K k) ×ˢ range L,
    next p ∈ columnRows (V (k+1)) (M.gridColumnRows γ L K (k+1))
  inj : Set.InjOn next ↑(columnRows (V k) (M.gridColumnRows γ L K k) ×ˢ range L)
  align : ∀ p ∈ columnRows (V k) (M.gridColumnRows γ L K k) ×ˢ range L,
    (next p).2 = p.1.2 ∧
    γ.1+(next p).1.1.1*scale L K (k+1) =
      γ.1+p.1.1.1.1*scale L K k + ↑(p.2 * scale L K (k+1)) ∧
    c₀ (k+1) (next p).1 = c k p.1.1

def leftRefinement (k : ℕ) (P : M.LeftPlacement γ V c c₀ L K k) :
    ColumnRefinement (V k) (V (k+1)) (M.gridColumnRows γ L K k)
      (M.gridColumnRows γ L K (k+1)) L (scale L K (k+1))
      (M.leftInput γ hL B H C c c₀ false k) (M.leftInput γ hL B H C c c₀ true (k+1)) := by
  refine ⟨P.next,P.mem,P.inj,?_⟩
  intro p hp i _
  obtain ⟨hr,ha,hc⟩ := P.align p hp
  simp only [leftInput,leftInputAt,sampleState,if_true,Bool.false_eq_true,if_false,
    hr,ha,hc,Nat.cast_add,add_assoc]

def signedLeftEnergy (e k : ℕ) :=
  columnSquareSum (V k) (M.gridColumnRows γ L K k) (scale L K k)
    (sign e (scale L K k)) (M.leftInput γ hL B H C c c₀ false k)

theorem leftTelescope {e : ℕ} (he : 0 < e) (h : 2^e ∣ L)
    (hp : ∀ k ≤ K, Nonempty (M.LeftPlacement γ V c c₀ L K k)) :
    (∑ k ∈ range (K+1), M.signedLeftEnergy γ hL B H C V c c₀ e k) ≤
      M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ true) (K+1) +
      ∑ k ∈ range K, |M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ true) (k+1) -
        M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ false) (k+1)| := by
  refine frozenTelescope K (M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ false))
    (fun k => M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ true) (k+1))
    (M.signedLeftEnergy γ hL B H C V c c₀ e) ?_ ?_
  · rw [M.leftReading_eq]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  · intro k hk
    obtain ⟨P⟩ := hp k hk
    rw [signedLeftEnergy,M.leftReading_eq,M.leftReading_eq]
    have hv := windowChild_variance (by omega : 0 < L) he h
      (M.leftRefinement γ hL B H C V c c₀ k P)
    rw [← scale_final_step hk] at hv
    exact hv

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def lastLeftOp (A : M.TestEntry) : M.SampleOperators :=
  ⟨M.testMatrix 1 A, 0, 0, 0, 0,
    fun _ => by simp, fun _ => by simp, fun _ => by simp⟩

def FinalLeftCharts (K P : ℕ) (θ : ℝ) : Prop :=
  ∀ b ∈ V (K+1), let x := γ.1+b.1.1
                 let y := γ.2+b.1.2
                 |x+y+c (K+1) b| ≤ (P:ℤ) ∧ |c₀ (K+1) b-c (K+1) b| ≤ (P:ℤ) ∧
                   tileCountingNorm (entryMatrix (M.terminalRectangle γ b)
                     (M.terminalWindow γ b) (M.testMatrix 1 (H (K+1)-C (K+1)))) ≤ θ

set_option maxHeartbeats 1200000 in
theorem leftTerminal_bound {θ : ℝ} {P : ℕ} (hP : 1 ≤ P) (hσ : 0 < σ)
    (hw : M.FinalLeftCharts γ H C V c c₀ K P θ) :
    M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ true) (K+1) ≤
      M.sampleOverlap (M.sampleBallRadius P)*30*θ^2*M.bandVolume N/σ := by
  let A := M.lastLeftOp (H (K+1)-C (K+1))
  have hg (b) (hb : b ∈ V (K+1)) :
      A.Bounded 1 (γ.1+b.1.1) (γ.2+b.1.2) (c (K+1) b) b.2 θ (0*σ) := by
    refine ⟨(hw b hb).2.2,?_⟩
    simp [A,lastLeftOp,tileCountingNorm,entryMatrix]
    rfl
  let a := fun (_ : ℕ) (b : M.OriginChartIndex) => γ.1+b.1.1
  have h := (M.terminalFrozenEnergy hL B γ (V (K+1)) (c (K+1)) (c₀ (K+1))
    (M.lastReference γ a K) (fun _ => A) hP hσ hg
    (fun b hb => ⟨(hw b hb).1,(hw b hb).2.1,
      M.lastReference_mem γ a b (by simp [a])⟩)).1
  refine le_trans (le_of_eq ?_) h
  have ht : scale L K (K+1) = 1 := by simp [scale]
  refine sum_congr rfl fun b _ => ?_
  simp only [leftReading,leftWindow,ht,Nat.cast_one,mul_one,one_pow,one_mul,ite_true]
  simp only [leftEnergyAt,Nat.cast_one,one_pow,div_one]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

theorem leftEnergy_change_list (T : Matrix X Y ℂ) (U U' : Matrix X J ℂ)
    {s C θ σ : ℝ} (hs : 0 < s) (hT : ‖T‖ ≤ θ)
    (hU : ‖U‖^2 ≤ C*σ*s) (hU' : ‖U'‖^2 ≤ C*σ*s) {q : ℕ} (hq : (U-U').rank ≤ q) :
    |matrixHSsq (Tᴴ*U)/s - matrixHSsq (Tᴴ*U')/s| ≤ 4*C*θ^2*σ*q := by
  have h := sampleEnergy_change_list Tᴴ U U' hU hU' hq
  rw [l2_opNorm_conjTranspose] at h
  rw [← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT 2)
    (mul_nonneg (by positivity) ((sq_nonneg _).trans hU))).trans_eq ?_)
  ring

/-- Only the final operator is required to have small norm. -/
theorem split_left_steps (E : Matrix X Y ℂ → Matrix X J ℂ → ℝ)
    (T Tmid T' : Matrix X Y ℂ) (U U' : Matrix X J ℂ) :
    |E T' U' - E T U| ≤ |E T' U'-E Tmid U'| + |E Tmid U'-E T U'| + |E T U'-E T U| :=
  (abs_sub_le _ (E T U') _).trans (add_le_add_left (abs_sub_le _ (E Tmid U') _) _)

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def LeftWindowBound (L K P k : ℕ) (b : M.OriginChartIndex) (θ : ℝ) : Prop :=
  let t := scale L K k
  let a := γ.1+b.1.1*t
  let y := γ.2+b.1.2*t
  |a+y+c k b| ≤ (P:ℤ)*t ∧ |c₀ k b-c k b| ≤ (P:ℤ)*t ∧
    tileCountingNorm (entryMatrix (M.sampleRectangle t a y b.2)
      (M.sampleWindow t a y b.2) (M.testMatrix t (H (k+1)-C (k+1)))) ≤ θ

def frozenReading (A : ℕ → M.TestEntry) (k : ℕ) (b : M.OriginChartIndex) :=
  M.leftWindow γ hL B k b (A k) (c₀ k b) true

def currentTest (H C : ℕ → M.TestEntry) (k : ℕ) := H (k+1) - C (k+1)
def middleTest (H C : ℕ → M.TestEntry) (k : ℕ) := H (k+1) - C k

set_option maxHeartbeats 1400000 in
theorem leftWindow_change {θ : ℝ} {P k : ℕ} {b : M.OriginChartIndex}
    (hP : 1 ≤ P) (hσ : 0 ≤ σ) (hk : k ≤ K)
    (h : M.LeftWindowBound γ H C c c₀ L K P k b θ) :
    |M.leftReading γ hL B H C c c₀ false k b -
      M.frozenReading γ hL B c₀ (M.currentTest H C) k b| ≤
      4*M.sampleCap L P M.rowDimension*M.sampleRankFactor*θ^2*σ*
        M.factorWindowCost .P γ hL (M.sampleBallRadius P) B k b := by
  let t := scale L K k
  let a := γ.1+b.1.1*t
  let y := γ.2+b.1.2*t
  let R := M.sampleRectangle t a y b.2
  let W := M.sampleWindow t a y b.2
  let T := entryMatrix R W (M.testMatrix t (H (k+1)-C (k+1)))
  have ht : 0 < t := truncationScale_pos hL K k
  have hw : M.SampleWindowBounds t P a y (c k b) b.2 := M.sampleWindow_bounds ht hP h.1 _
  have hc : |c k b-c k b| ≤ (P:ℤ)*t := by rw [sub_self,abs_zero]; positivity
  have hR : R ⊆ R := Subset.refl R
  have hU := M.sampleU_cap hL K k B.data hk false B.run hσ hw hc hR
  have hU' := M.sampleU_cap hL K k B.data hk true B.run hσ hw h.2.1 hR
  have hq := (M.compareSamples hL K B.data B.run hk hP (c k b) true
    (γ := γ) (b := b) hw).1 R hR _ _ hc h.2.1
  have he := leftEnergy_change_list T _ _ (s := (t:ℝ)^M.rowDimension)
    (σ := σ) (C := M.sampleCap L P M.rowDimension) (by positivity) h.2.2 hU hU' hq
  refine he.trans_eq ?_
  unfold sampleBudget factorWindowCost
  rw [Nat.cast_mul]
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable {L : ℕ} (hL : 2 ≤ L)

theorem leftTransitions {P : ℕ} (hP : 1 ≤ P) :
    ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ θ : ℝ}
      (B : M.BandFactorization .P hL K N F σ) (H C : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ),
      0 < σ → (∀ k ≤ K, k ≠ 0 → ∀ b ∈ V k, M.LeftWindowBound γ H C c c₀ L K P k b θ) →
      (∑ j ∈ range K,
        |M.windowEnergy L K V (M.frozenReading γ hL B c₀ (M.currentTest H C)) (j+1) -
         M.windowEnergy L K V (M.leftReading γ hL B H C c c₀ false) (j+1)|) ≤
        D*θ^2*M.bandVolume N/σ := by
  have hR := (M.sampleBaseRadius_nonneg P).trans (M.sampleBaseRadius_lt P).le
  obtain ⟨D,hD,h⟩ := M.windowFactorRank_sum .P hL hR
  have hC := M.sampleCap_nonneg L P M.rowDimension
  refine ⟨4*M.sampleCap L P M.rowDimension*M.sampleRankFactor*D*(5/2),by positivity,?_⟩
  intro γ K N F σ θ B H C V c c₀ hσ hw
  have hr := (h γ K (M.matrixBox N)
    (M.factorCharges .P hL K B.data (M.tileBand .P hL K F σ)) V).trans
    (mul_le_mul_of_nonneg_left B.rankBudget hD)
  have ha : 0 ≤ 4*M.sampleCap L P M.rowDimension*M.sampleRankFactor*θ^2*σ := by positivity
  refine (M.windowTransition_le L K V _ _ (M.factorWindowCost .P γ hL (M.sampleBallRadius P) B)
    ha (fun k hk hn b hb => M.leftWindow_change γ hL B H C c c₀ hP hσ.le hk
      (hw k hk hn b hb))).trans ?_
  refine (mul_le_mul_of_nonneg_left hr ha).trans_eq ?_
  field_simp
  <;> ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex)

def windowVariation (E E' : ℕ → M.OriginChartIndex → ℝ) :=
  ∑ j ∈ range K, M.windowEnergy L K V (fun k b => |E k b - E' k b|) (j+1)

theorem windowVariation_bound (E E' : ℕ → M.OriginChartIndex → ℝ) :
    (∑ j ∈ range K, |M.windowEnergy L K V E (j+1)-M.windowEnergy L K V E' (j+1)|) ≤
      M.windowVariation L K V E E' := by
  refine sum_le_sum fun j _ => ?_
  rw [windowEnergy,windowEnergy,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (scale L K (j+1):ℝ)^M.homogeneousDimension)]

theorem windowVariation_split (A B C D : ℕ → M.OriginChartIndex → ℝ) :
    (∑ j ∈ range K, |M.windowEnergy L K V A (j+1)-M.windowEnergy L K V D (j+1)|) ≤
      M.windowVariation L K V A B + M.windowVariation L K V B C +
      ∑ j ∈ range K, |M.windowEnergy L K V C (j+1)-M.windowEnergy L K V D (j+1)| := by
  refine le_trans ?_ (add_le_add (add_le_add (M.windowVariation_bound L K V A B)
    (M.windowVariation_bound L K V B C)) le_rfl)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  exact (abs_sub_le _ (M.windowEnergy L K V C (j+1)) _).trans
    (add_le_add (abs_sub_le _ (M.windowEnergy L K V B (j+1)) _) le_rfl)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)

def rawLeftChange :=
  M.windowVariation L K V (M.leftReading γ hL B H C c c₀ true)
    (M.frozenReading γ hL B c₀ (M.middleTest H C))

def approxLeftChange :=
  M.windowVariation L K V (M.frozenReading γ hL B c₀ (M.middleTest H C))
    (M.frozenReading γ hL B c₀ (M.currentTest H C))

/-- The left variance at sign depth e is bounded by the two testing
kernel changes at fixed sample, plus the cost of changing the sample
and the terminal contribution. Only the current test needs a small norm. -/
theorem leftVarianceSplit {e P : ℕ} (he : 0 < e) (h : 2^e ∣ L) (hP : 1 ≤ P) :
    ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ θ : ℝ}
      (B : M.BandFactorization .P hL K N F σ) (H C : ℕ → M.TestEntry)
      (V : ℕ → Finset M.OriginChartIndex) (c c₀ : ℕ → M.OriginChartIndex → ℤ),
      0 < σ → (∀ k ≤ K, k ≠ 0 → ∀ b ∈ V k, M.LeftWindowBound γ H C c c₀ L K P k b θ) →
      M.FinalLeftCharts γ H C V c c₀ K P θ →
      (∀ k ≤ K, Nonempty (M.LeftPlacement γ V c c₀ L K k)) →
      (∑ k ∈ range (K+1), M.signedLeftEnergy γ hL B H C V c c₀ e k) ≤
        D*θ^2*M.bandVolume N/σ + M.rawLeftChange γ hL B H C V c c₀ +
          M.approxLeftChange γ hL B H C V c₀ := by
  obtain ⟨D,hD,hc⟩ := M.leftTransitions hL hP
  have hR := (M.sampleBaseRadius_nonneg P).trans (M.sampleBaseRadius_lt P).le
  have ho : 0 ≤ M.sampleOverlap (M.sampleBallRadius P) :=
    M.matrixBallConstant_nonneg (mul_nonneg (zero_le_one.trans M.one_le_gaugeConstant)
      (add_nonneg M.productTileRadius_nonneg hR))
  refine ⟨M.sampleOverlap (M.sampleBallRadius P)*30+D,by positivity,?_⟩
  intro γ K N F σ θ B H C V c c₀ hσ hw hf hp
  have hs := M.windowVariation_split L K V (M.leftReading γ hL B H C c c₀ true)
    (M.frozenReading γ hL B c₀ (M.middleTest H C))
    (M.frozenReading γ hL B c₀ (M.currentTest H C)) (M.leftReading γ hL B H C c c₀ false)
  refine (M.leftTelescope γ hL B H C V c c₀ he h hp).trans ?_
  refine (add_le_add (M.leftTerminal_bound γ hL B H C V c c₀ hP hσ hf)
    (hs.trans (add_le_add le_rfl (hc γ B H C V c c₀ hσ hw)))).trans_eq ?_
  unfold rawLeftChange approxLeftChange
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem sampleMap_rows (x : ℤ) (r : M.IncidenceRow) :
    M.incidenceRowX (M.sampleMap (x,r)) = M.referenceRow x r ∧
    M.incidenceRowY (M.sampleMap (x,r)) = r := by
  rcases r with ⟨y,v⟩
  let u := (M.verticalShift (x,y)).symm v
  have he : M.sampleMap (x,(y,v)) = M.rowYX ((x,y),u) := by
    rw [← M.rowXY_verticalShift]
    unfold u
    rw [Equiv.apply_symm_apply]
    rfl
  constructor
  · rw [he]
    change ((M.rowYX.symm (M.rowYX ((x,y),u))).1.1,(M.rowYX.symm (M.rowYX ((x,y),u))).2) = (x,u)
    rw [Equiv.symm_apply_apply]
  · change ((M.rowXY.symm (M.rowXY ((x,y),v))).1.2,(M.rowXY.symm (M.rowXY ((x,y),v))).2) = (y,v)
    rw [Equiv.symm_apply_apply]

def chartTest (F : M.TestEntry) (g : M.Point ℤ) := F (M.sampleMap.symm g).1 (M.sampleMap.symm g).2

theorem testMatrix_incidence (t : ℕ) (a b : ℤ) (m : M.Vertical (R := ℤ)) (F : M.TestEntry) :
    entryMatrix (M.sampleRectangle t a b m) (M.sampleWindow t a b m) (M.testMatrix t F) =
      M.incidenceWindow (M.sampleChart t a b m) (M.chartTest F) t
        (fun x : M.sampleRectangle t a b m => x.val)
        (fun y : M.sampleWindow t a b m => y.val) := by
  ext u r
  let S := M.sampleChart t a b m
  let g := M.sampleMap (u.val.1,r.val)
  have hg : g ∈ S := by
    have hx := mem_Ico.mp ((M.mem_sampleRectangle t a b m u.val).mp u.property).1
    exact mem_map.mpr ⟨(u.val.1,r.val),mem_product.mpr
      ⟨mem_Ico.mpr (by omega),r.property⟩,rfl⟩
  change M.testMatrix t F (u.val,r.val) =
    M.incidenceEntry S (M.chartTest F) (t:ℝ) u.val r.val
  rw [incidenceEntry,sum_eq_single_of_mem g hg]
  · have hx := M.sampleMap_rows u.val.1 r.val
    simp only [g,hx.1,hx.2,chartTest,Equiv.symm_apply_apply,testMatrix,eq_self_iff_true,and_true,
      Complex.ofReal_natCast,div_eq_mul_inv]
    by_cases e : u.val = M.referenceRow u.val.1 r.val
    · rw [if_pos e,if_pos e.symm,mul_comm]
    · rw [if_neg e,if_neg (Ne.symm e)]
  · intro w _ hn
    refine if_neg (fun h => hn ?_)
    apply M.incidenceRowY_opp_injective
    · exact h.2.trans (M.sampleMap_rows u.val.1 r.val).2.symm
    · exact (congrArg Prod.fst h.1).trans (congrArg Prod.fst (M.sampleMap_rows u.val.1 r.val).1.symm)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable [M.BracketLaws]

theorem testMatrix_schatten :
    ∃ p : ℕ, 4 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ {t : ℕ}, 0 < t → ∀ (a b : ℤ)
      (m : M.Vertical (R := ℤ)) (F : M.TestEntry) {A : ℝ}, 0 ≤ A →
      (∀ x ∈ Ico a (a+t), ∀ r ∈ M.sampleWindow t a b m, ‖F x r‖ ≤ A) →
      singularPower (2*p) (entryMatrix (M.sampleRectangle t a b m)
        (M.sampleWindow t a b m) (M.testMatrix t F)).toEuclideanLin ≤ C*A := by
  obtain ⟨p,hp,C,hC,h⟩ := M.band_schatten (le_max_left 1 M.productTileRadius)
  refine ⟨p,hp,C,hC,?_⟩
  intro t ht a b m F A hA hF
  rw [M.testMatrix_incidence]
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  refine h ht' _ (M.latticeReal (M.sampleAnchor t a b m)) _ _ _ ?_
    Subtype.val_injective Subtype.val_injective hA ?_
  · exact fun e he => (M.sampleChart_radius ht he).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro e he
    obtain ⟨⟨x,r⟩,hx,rfl⟩ := mem_map.mp he
    rw [chartTest,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    exact hF x (mem_product.mp hx).1 r (mem_product.mp hx).2

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem affectedTrace_spectral (T : E →ₗ[ℂ] F) (U : H →ₗ[ℂ] F) {p : ℝ} (hp : 1 < p) :
    ‖LinearMap.trace ℂ E ((U.adjoint ∘ₗ T).adjoint ∘ₗ (U.adjoint ∘ₗ T))‖ ≤
      (singularPower (2*p) T)^2 * (‖U.toContinuousLinearMap‖^2)^p⁻¹ *
        (hilbertSchmidtNorm U ^ 2)^(1-p⁻¹) := by
  let x (i : PositiveSingularIndex T) := ‖U.adjoint (singularOutput T i)‖
  let s (i : PositiveSingularIndex T) := T.singularValues i.val ^ 2
  have hv := orthonormal_singularOutput T
  have hx (i) (_ : i ∈ univ) : 0 ≤ x i ∧ x i ≤ ‖U.toContinuousLinearMap‖ := by
    have h := U.adjoint.toContinuousLinearMap.le_opNorm (singularOutput T i)
    refine ⟨norm_nonneg _,h.trans_eq ?_⟩
    rw [LinearMap.adjoint_toContinuousLinearMap,ContinuousLinearMap.adjoint.norm_map,
      hv.norm_eq_one,mul_one]
  have hu := sum_sq_norm_adjoint_orthonormal_le U hv
  have he := scalar_schatten_interpolation univ s x x hp (norm_nonneg _) (norm_nonneg _)
    (U := hilbertSchmidtNorm U) (V := hilbertSchmidtNorm U)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun _ _ => sq_nonneg _) hx hx hu hu
  have hs : (∑ i, s i ^ p) ^ p⁻¹ = singularPower (2*p) T ^ 2 := by
    have heq (i : PositiveSingularIndex T) : s i ^ p = T.singularValues i.val ^ (2*p) := by
      unfold s
      rw [← Real.rpow_natCast_mul (T.singularValues_nonneg _)]
      norm_num
    simp_rw [heq]
    unfold singularPower
    rw [← Real.rpow_mul_natCast (sum_nonneg fun _ _ =>
      Real.rpow_nonneg (T.singularValues_nonneg _) _)]
    congr 1
    push_cast
    field_simp
  rw [hs,← sq ‖U.toContinuousLinearMap‖,← sq (hilbertSchmidtNorm U)] at he
  refine le_trans ?_ he
  have ht : (U.adjoint ∘ₗ T).adjoint ∘ₗ (U.adjoint ∘ₗ T) =
      (U ∘ₗ U.adjoint ∘ₗ T).adjoint ∘ₗ T := by
    simp [LinearMap.adjoint_comp,LinearMap.comp_assoc]
  rw [ht,trace_adjoint_comp_singular]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [LinearMap.comp_apply,← singularOutput_scaled T i,map_smul]
  rw [inner_smul_left,← LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp only [s,x,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (T.singularValues_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)]
  simp [sq,mul_assoc,abs_of_nonneg (T.singularValues_nonneg _)]

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

theorem leftMatrix_trace (U : Matrix X J ℂ) :
    matrixHSsq U =
      (LinearMap.trace ℂ _ (U.toEuclideanLin.adjoint ∘ₗ U.toEuclideanLin)).re := by
  have he : LinearMap.trace ℂ (EuclideanSpace ℂ J) ((Uᴴ*U).toEuclideanLin) = (Uᴴ*U).trace :=
    Matrix.trace_toLin_eq (Uᴴ*U) (EuclideanSpace.basisFun J ℂ).toBasis
  rw [matrixHSsq_trace,← he,toEuclideanLin_mul,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

theorem leftMatrix_hs (U : Matrix X J ℂ) :
    hilbertSchmidtNorm U.toEuclideanLin ^ 2 = matrixHSsq U := by
  rw [leftMatrix_trace,LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ (EuclideanSpace ℂ J)),
    hilbertSchmidtNorm,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),Complex.re_sum]
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]

theorem affectedTrace_matrix (T : Matrix X Y ℂ) (U : Matrix X J ℂ) {p : ℝ} (hp : 1 < p) :
    matrixHSsq (Tᴴ*U) ≤ (singularPower (2*p) T.toEuclideanLin)^2 *
      (‖U‖^2)^p⁻¹ * (matrixHSsq U)^(1-p⁻¹) := by
  have h := affectedTrace_spectral T.toEuclideanLin U.toEuclideanLin hp
  rw [leftMatrix_hs] at h
  rw [← matrixHSsq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    leftMatrix_trace,toEuclideanLin_mul,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (Complex.re_le_norm _).trans h

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq J]

theorem affectedTrace_normalized (T : Matrix X Y ℂ) (U : Matrix X J ℂ)
    {p s C σ K : ℝ} (hp : 1 < p) (hs : 0 < s) (hC : 0 ≤ C) (hσ : 0 ≤ σ)
    (hT : singularPower (2*p) T.toEuclideanLin ≤ K) (hU : ‖U‖^2 ≤ C*σ*s) :
    matrixHSsq (Tᴴ*U)/s ≤ K^2*C^p⁻¹*σ^p⁻¹*(matrixHSsq U/s)^(1-p⁻¹) := by
  have hu := matrixHSsq_nonneg U
  have ha := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  have ht : 0 ≤ singularPower (2*p) T.toEuclideanLin :=
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg
      (T.toEuclideanLin.singularValues_nonneg _) _) _
  rw [div_le_iff₀ hs]
  refine (affectedTrace_matrix T U hp).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ ht hT 2)
      (Real.rpow_le_rpow (sq_nonneg _) hU (by positivity)) (by positivity) (sq_nonneg _))
    (Real.rpow_nonneg hu (1-p⁻¹))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hs.le,Real.mul_rpow hC hσ,
    Real.div_rpow hu hs.le, Real.rpow_sub hs,Real.rpow_one]
  have hpos := Real.rpow_pos_of_pos hs p⁻¹
  field_simp

end NilpotentActions
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)

variable (c₀ : ℕ → M.OriginChartIndex → ℤ) (k : ℕ) (b : M.OriginChartIndex)

def frozenMass :=
  let t := scale L K k
  let R := M.sampleRectangle t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2
  matrixHSsq (sampleMatrix R (M.listAtU hL K B.data k (c₀ k b)))/(t:ℝ)^M.rowDimension

theorem frozenMass_nonneg : 0 ≤ M.frozenMass γ hL B c₀ k b :=
  div_nonneg (matrixHSsq_nonneg _) (by positivity)

theorem frozenMass_eq :
    let t := scale L K k
    let R := M.sampleRectangle t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2
    M.frozenMass γ hL B c₀ k b =
      (∑ r ∈ R, M.rowEnergy .P hL K B.data true k (r,c₀ k b))/(t:ℝ)^M.rowDimension := by
  intro t R
  simp only [frozenMass,matrixHSsq_sampleMatrix]
  rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable [M.BracketLaws] {L : ℕ} (hL : 2 ≤ L)

/-- For p₀ = 2p, the exponent on the frozen mass is 1 − 2/p₀.
The same estimate applies to both testing kernels when the approximation
changes. A bounds the kernel only on the incidence chart. -/
theorem affectedTrace {P : ℕ} (hP : 1 ≤ P) :
    ∃ p : ℕ, 4 ≤ p ∧ ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ),
      0 ≤ σ → ∀ (c₀ : ℕ → M.OriginChartIndex → ℤ) (k : ℕ), k ≤ K →
      ∀ (b : M.OriginChartIndex) (z : ℤ) (G : M.TestEntry) {A : ℝ}, 0 ≤ A →
      let t := scale L K k
      let a := γ.1+b.1.1*t
      let y := γ.2+b.1.2*t
      |a+y+z| ≤ (P:ℤ)*t → |c₀ k b-z| ≤ (P:ℤ)*t →
      (∀ x ∈ Ico a (a+t), ∀ r ∈ M.sampleWindow t a y b.2, ‖G x r‖ ≤ A) →
      M.leftWindow γ hL B k b G (c₀ k b) true ≤
        D*A^2*σ^(p:ℝ)⁻¹*(M.frozenMass γ hL B c₀ k b)^(1-(p:ℝ)⁻¹) := by
  obtain ⟨p,hp,C,hC,h⟩ := M.testMatrix_schatten
  have hCap := M.sampleCap_nonneg L P M.rowDimension
  refine ⟨p,hp,C^2*(M.sampleCap L P M.rowDimension)^(p:ℝ)⁻¹,by positivity,?_⟩
  intro γ K N F σ B hσ c₀ k hk b z G A hA t a y hz hc hG
  have ht : 0 < t := truncationScale_pos hL K k
  have hw := M.sampleWindow_bounds ht hP hz b.2
  have hU := M.sampleU_cap hL K k B.data hk true B.run hσ hw hc
    (Subset.refl (M.sampleRectangle t a y b.2))
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have he := affectedTrace_normalized _ _ (s := (t:ℝ)^M.rowDimension) hp' (by positivity)
    hCap hσ (h ht a y b.2 G hA hG) hU
  rw [mul_pow,mul_right_comm (C^2)] at he
  exact he

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

def priorColumn (L K k : ℕ) (z : ℤ) :=
  let s := scale L K (k-1)
  tileInterval s (z/s)

variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (c₀ : ℕ → M.OriginChartIndex → ℤ) (k : ℕ) (b : M.OriginChartIndex)

theorem priorColumn_row (r : M.IncidenceRow) {z w : ℤ} (hw : w ∈ priorColumn L K k z) :
    M.rowEnergy .P hL K B.data true k (r,w) = M.rowEnergy .P hL K B.data true k (r,z) := by
  let s := scale L K (k-1)
  have hs : 0 < s := truncationScale_pos hL K _
  let i := M.productTileAddress .P hs r z
  have hi : (r,z) ∈ M.productTile .P s i := (M.mem_productTile_iff_address .P hs _ _ _).mpr rfl
  obtain ⟨hr,hz⟩ := mem_product.mp hi
  have hiw : (r,w) ∈ M.productTile .P s i := mem_product.mpr
    ⟨hr,(mem_tileInterval_iff hs w i.col).mpr
      (((mem_tileInterval_iff hs w _).mp hw).trans ((mem_tileInterval_iff hs z _).mp hz))⟩
  have he := (M.mem_productTile_iff_address .P hs _ _ _).mp hiw
  simp only [rowEnergy,levelAddress,ite_true]
  rw [he]

def frozenBox (L K : ℕ) :=
  let t := scale L K k
  let R := M.sampleRectangle t (γ.1+b.1.1*t) (γ.2+b.1.2*t) b.2
  R ×ˢ priorColumn L K k (c₀ k b)

theorem frozenBox_mass (hk : k ≤ K) :
    (scale L K k:ℝ)^M.homogeneousDimension*M.frozenMass γ hL B c₀ k b ≤
      ∑ p ∈ M.frozenBox γ c₀ k b L K, M.runningRowMax .P hL K B.data true p := by
  let := M.finiteIndex
  let t := scale L K k
  let s := scale L K (k-1)
  have ht : 0 < t := truncationScale_pos hL K k
  have hts : t ≤ s := Nat.pow_le_pow_right (by omega : 0 < L) (by omega)
  have hq : 1 ≤ M.homogeneousDimension := by
    unfold homogeneousDimension
    rw [← M.xWeight]
    exact single_le_sum (fun (_ : M.Index) _ => Nat.zero_le _) (mem_univ M.xIndex)
  have he : M.homogeneousDimension = M.rowDimension+1 := (Nat.sub_add_cancel hq).symm
  rw [M.frozenMass_eq,he,pow_succ,frozenBox,sum_product,sum_div,mul_sum]
  refine sum_le_sum fun r _ => ?_
  let v := M.rowEnergy .P hL K B.data true k (r,c₀ k b)
  calc
    _ = (t:ℝ)*v := by
      have hp : 0 < (scale L K k:ℝ) := by exact_mod_cast ht
      unfold v t
      field_simp
    _ ≤ (s:ℝ)*v := mul_le_mul_of_nonneg_right (by exact_mod_cast hts)
      (M.rowEnergy_nonneg .P hL K B.data true _ _)
    _ = ∑ _w ∈ priorColumn L K k (c₀ k b), v := by
      rw [sum_const,nsmul_eq_mul,priorColumn,tileInterval_card]
    _ ≤ _ := by
      refine sum_le_sum fun w hw => ?_
      unfold v
      rw [← M.priorColumn_row hL B k r hw]
      exact M.rowEnergy_le_running .P hL K B.data true (by omega) _

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

theorem priorColumn_dist {L K k : ℕ} (hL : 2 ≤ L) (hk : k ≤ K)
    {z w : ℤ} (hw : w ∈ priorColumn L K k z) :
    |w-z| ≤ (L:ℤ)*scale L K k := by
  let s := scale L K (k-1)
  have hs : 0 < s := truncationScale_pos hL K _
  have hl : s ≤ L*scale L K k := by
    cases k with
    | zero => exact Nat.le_mul_of_pos_left _ (by omega)
    | succ k => exact (scale_final_step (K := K) (L := L) (k := k) (by omega)).le
  have hz := (mem_tileInterval_iff hs z (z / s)).mpr rfl
  change w ∈ tileInterval s (z / s) at hw
  simp only [tileInterval,mem_Ico,add_mul,one_mul] at hz hw
  have hl' : (s:ℤ) ≤ (L:ℤ)*scale L K k := by exact_mod_cast hl
  rw [abs_le]
  omega

variable (γ : ℤ × ℤ) {L K P : ℕ} (hL : 2 ≤ L) (c₀ : ℕ → M.OriginChartIndex → ℤ)
variable {k : ℕ} {b : M.OriginChartIndex}

include hL in
theorem frozenBox_near (hk : k ≤ K) (z : ℤ)
    (hz : |γ.1+b.1.1*scale L K k + (γ.2+b.1.2*scale L K k) + z| ≤
      (P:ℤ)*scale L K k) (hc : |c₀ k b-z| ≤ (P:ℤ)*scale L K k)
    (p : M.MatrixEntry) (hp : p ∈ M.frozenBox γ c₀ k b L K) :
    M.gaugeDist (M.matrixPoint .P p) (M.latticeReal (M.sampleGridAnchor (scale L K k) γ b)) ≤
      M.sampleBallRadius (L+P)*scale L K k := by
  let t := scale L K k
  have ht : 0 < t := truncationScale_pos hL K _
  have hw := M.sampleWindow_bounds ht (show 1 ≤ L+P by omega)
    (hz.trans (mul_le_mul_of_nonneg_right (by omega : (P:ℤ) ≤ ↑(L+P)) (by positivity))) b.2
  obtain ⟨hr,hp'⟩ := mem_product.mp hp
  have hd : |p.2-z| ≤ ((L+P:ℕ):ℤ)*scale L K k := by
    rw [Nat.cast_add,add_mul]
    exact (abs_sub_le _ (c₀ k b) _).trans (add_le_add (priorColumn_dist hL hk hp') hc)
  exact le_of_lt (hw.leftPoint _ hr _ hd)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

def nearbyChanges (T : Finset M.CellLabel) (g : M.Point ℝ) (R : ℝ) :=
  T.filter fun q => (2:ℝ)^q.1 ≤ R ∧ M.meetsCell g R q

def ChangePacking (T : Finset M.CellLabel) (P : ℝ) : Prop :=
  ∀ m p, (∑ q ∈ M.marksUnder T m p, M.cellVolume q) ≤ P*((2:ℝ)^m)^M.homogeneousDimension

/-- Among the cells meeting the ball, take a largest admissible level.
The bound for smaller cells then follows from the packing under each
root of this level. -/
theorem nearbyChanges_bound :
    ∃ D ≥ (0:ℝ), ∀ (T : Finset M.CellLabel) {P : ℝ}, 0 ≤ P → M.ChangePacking T P →
      ∀ (g : M.Point ℝ) {R : ℝ}, 0 ≤ R →
      (∑ q ∈ M.nearbyChanges T g R, M.cellVolume q) ≤ D*P*R^M.homogeneousDimension := by
  obtain ⟨D,hD,h⟩ := M.meetingRoots
  refine ⟨D,hD,?_⟩
  intro T P hp hT g R hR
  let U := M.nearbyChanges T g R
  rcases U.eq_empty_or_nonempty with he|hne
  · change (∑ q ∈ U, M.cellVolume q) ≤ _
    rw [he,sum_empty]
    positivity
  obtain ⟨q,hq,hm⟩ := exists_max_image U Prod.fst hne
  obtain ⟨S,hS,hs⟩ := h q.1 (show (2:ℝ)^q.1 ≤ R from (mem_filter.mp hq).2.1) g
  have hp' (p) : (∑ y ∈ M.marksUnder U q.1 p, M.cellVolume y) ≤
      P*((2:ℝ)^q.1)^M.homogeneousDimension := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => M.cellVolume_nonneg y)) (hT q.1 p)
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hy'⟩
  refine (M.smallMark_sum U S (fun p => (hs p).mpr) hm
    (fun y hy => (mem_filter.mp hy).2.2) hp').trans ?_
  exact (mul_le_mul_of_nonneg_left hS hp).trans_eq (by ring)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

abbrev AffectedIndex := ℕ × M.OriginChartIndex

def windowWeight (L K : ℕ) (i : M.AffectedIndex) : ℝ :=
  (scale L K i.1:ℝ)^M.homogeneousDimension

def meetsChange (L K : ℕ) (i : M.AffectedIndex) (q : M.CellLabel) : Prop :=
  i.1 ≤ K ∧ scale L K i.1 = 2 ^ q.1 ∧
    ∃ x ∈ M.sampleGrid (scale L K i.1) γ i.2, x ∈ M.digitCell q.1 q.2

theorem affectedIndex_inj (hL : 2 ≤ L) (q : M.CellLabel) (S : Finset M.AffectedIndex)
    (hS : ∀ i ∈ S, M.meetsChange γ L K i q) :
    Set.InjOn Prod.snd (↑S : Set M.AffectedIndex) := by
  intro i hi j hj he
  obtain ⟨hi,ha,_⟩ := hS i hi
  obtain ⟨hj,hb,_⟩ := hS j hj
  have hs : K+1-i.1 = K+1-j.1 :=
    (pow_right_strictMono₀ (show 1 < L by omega)).injective (ha.trans hb.symm)
  exact Prod.ext (by omega) he

theorem affectedAnchor {i : M.AffectedIndex} {q : M.CellLabel}
    (hi : M.meetsChange γ L K i q) :
    ∃ x ∈ M.digitCell q.1 q.2, M.gaugeDist (M.latticeReal x)
      (M.latticeReal (M.sampleGridAnchor (scale L K i.1) γ i.2)) ≤ M.productTileRadius*scale L K i.1 := by
  obtain ⟨_,hs,x,hx,hx'⟩ := hi
  have ht : 0 < scale L K i.1 := by rw [hs]; positivity
  exact ⟨x,hx',M.sampleChart_radius ht hx⟩

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

/-- The same changing cell can be charged by only a bounded number of
translated charts, even if one allows all the levels at once. -/
theorem affectedOverlap (hL : 2 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) (K : ℕ) (q : M.CellLabel) (S : Finset M.AffectedIndex),
      (∀ i ∈ S, M.meetsChange γ L K i q) → (S.card:ℝ) ≤ C := by
  obtain ⟨D,hD,hd⟩ := M.realIncidenceCell_diameter
  let A := M.gaugeConstant*(M.productTileRadius+D)
  have hg := zero_le_one.trans M.one_le_gaugeConstant
  have ha := M.productTileRadius_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have ho : 0 ≤ M.sampleOverlap A :=
    M.matrixBallConstant_nonneg (mul_nonneg hg (add_nonneg ha hA))
  refine ⟨M.sampleOverlap A,ho,?_⟩
  intro γ K q S hS
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simpa [h] using ho
  obtain ⟨x,hx,_⟩ := M.affectedAnchor γ (hS i hi)
  rw [← card_image_of_injOn (M.affectedIndex_inj γ hL q S hS)]
  have ht : 0 < (2:ℕ)^q.1 := by positivity
  refine M.sampleGrid_overlap ht γ hA (M.latticeReal x) _ ?_
  intro b hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,hy'⟩ := M.affectedAnchor γ (hS j hj)
  have hxy := hd q.1 q.2 _ _ ((M.latticeReal_mem_realIncidenceCell _ _ _).mpr hy)
    ((M.latticeReal_mem_realIncidenceCell _ _ _).mpr hx)
  rw [(hS j hj).2.1,M.gaugeDist_symm] at hy'
  refine (M.gaugeDist_triangle _ (M.latticeReal y) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hy' hxy) hg).trans_eq ?_
  unfold A
  push_cast
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

def affected (L K : ℕ) (T : Finset M.CellLabel) (i : M.AffectedIndex) : Prop :=
  ∃ q ∈ T, M.meetsChange γ L K i q

theorem affectedWeight (hL : 2 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) (K : ℕ) (T : Finset M.CellLabel) (S : Finset M.AffectedIndex),
      (∀ i ∈ S, M.affected γ L K T i) →
      (∑ i ∈ S, M.windowWeight L K i) ≤ C*∑ q ∈ T, M.cellVolume q := by
  obtain ⟨C,hC,ho⟩ := M.affectedOverlap hL
  refine ⟨C,hC,?_⟩
  intro γ K T S hS
  choose! f hf hm using (show ∀ i ∈ S, ∃ q ∈ T, M.meetsChange γ L K i q from hS)
  rw [← sum_fiberwise_of_maps_to hf,mul_sum]
  refine sum_le_sum fun q _ => ?_
  let W := S.filter fun i => f i = q
  have hw (i) (hi : i ∈ W) : M.meetsChange γ L K i q := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    rw [← e]
    exact hm i h
  calc
    _ = ∑ _i ∈ W, M.cellVolume q := by
      refine sum_congr rfl fun i hi => ?_
      rw [windowWeight,(hw i hi).2.1,cellVolume,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ho γ K q W hw) (M.cellVolume_nonneg q)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

def affectedChartRadius := M.gaugeConstant*(M.productTileRadius+1)

theorem one_le_affectedChartRadius : 1 ≤ M.affectedChartRadius := by
  exact one_le_mul_of_one_le_of_one_le M.one_le_gaugeConstant
    (le_add_of_nonneg_left M.productTileRadius_nonneg)

theorem affected_nearby {S : Finset M.CellLabel} {g : M.Point ℝ} {r : ℝ}
    {i : M.AffectedIndex} (hi : M.affected γ L K S i)
    (hs : (scale L K i.1:ℝ) ≤ r)
    (hc : M.gaugeDist (M.latticeReal (M.sampleGridAnchor (scale L K i.1) γ i.2)) g ≤ r) :
    M.affected γ L K (M.nearbyChanges S g (M.affectedChartRadius*r)) i := by
  obtain ⟨q,hq,hm⟩ := hi
  obtain ⟨x,hx,hx'⟩ := M.affectedAnchor γ hm
  refine ⟨q,mem_filter.mpr ⟨hq,?_,x,hx,?_⟩,hm⟩
  · have he : (2:ℝ)^q.1 = (scale L K i.1:ℝ) := by exact_mod_cast hm.2.1.symm
    rw [he]
    exact hs.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hs) M.one_le_affectedChartRadius)
  · refine (M.gaugeDist_triangle _ (M.latticeReal (M.sampleGridAnchor (scale L K i.1) γ i.2)) g).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (hx'.trans
      (mul_le_mul_of_nonneg_left hs M.productTileRadius_nonneg)) hc)
        (zero_le_one.trans M.one_le_gaugeConstant)).trans_eq ?_
    unfold affectedChartRadius
    ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

/-- A uniform bound for any subfamily meeting changing cells. For the
local bound it suffices that the chart centers and lengths are bounded
by the given radius. The column estimate is frozenBox_mass and its
support lies in the enlarged ball by frozenBox_near. -/
theorem affectedLocalPacking (hL : 2 ≤ L) :
    ∃ D ≥ (0:ℝ), ∃ E ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) (K : ℕ) (T : Finset M.CellLabel) {P V : ℝ},
      0 ≤ P → M.ChangePacking T P → (∑ q ∈ T, M.cellVolume q) ≤ P*V →
      ∀ (S : Finset M.AffectedIndex), (∀ i ∈ S, M.affected γ L K T i) →
      (∑ i ∈ S, M.windowWeight L K i) ≤ D*P*V ∧
      ∀ (g : M.Point ℝ) (r : ℝ), 0 ≤ r →
        (∀ i ∈ S, (scale L K i.1:ℝ) ≤ r ∧
          M.gaugeDist (M.latticeReal (M.sampleGridAnchor (scale L K i.1) γ i.2)) g ≤ r) →
        (∑ i ∈ S, M.windowWeight L K i) ≤ E*P*r^M.homogeneousDimension := by
  obtain ⟨D,hD,hd⟩ := M.affectedWeight hL
  obtain ⟨C,hC,hc⟩ := M.nearbyChanges_bound
  have ha := zero_le_one.trans M.one_le_affectedChartRadius
  refine ⟨D,hD,D*C*M.affectedChartRadius^M.homogeneousDimension,by positivity,?_⟩
  intro γ K T P V hP hT hv S hS
  constructor
  · exact (hd γ K T S hS).trans ((mul_le_mul_of_nonneg_left hv hD).trans_eq (mul_assoc _ _ _).symm)
  · intro g r hr hw
    have h := hd γ K (M.nearbyChanges T g (M.affectedChartRadius*r)) S
      (fun i hi => M.affected_nearby γ (hS i hi) (hw i hi).1 (hw i hi).2)
    refine h.trans ((mul_le_mul_of_nonneg_left (hc T hP hT g (mul_nonneg ha hr)) hD).trans_eq ?_)
    rw [mul_pow]
    ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

/-- Choose disjoint boxes, each with average above ν. Charge the weight
of a skipped box to a meeting box of at least its size. The local weight
estimate is needed only for the subfamilies so obtained. -/
theorem disjointMassSelection {I X : Type*} [Nonempty I] (S : Finset I)
    (s : I → ℕ) (W : I → Finset X) (w : I → ℝ) (f : X → ℝ)
    {A ν : ℝ} (hA : 0 ≤ A) (hν : 0 < ν) (hf : Summable f)
    (hf' : ∀ p, 0 ≤ f p) (hw : ∀ i ∈ S, 0 < w i)
    (h : ∀ i ∈ S, ν*w i ≤ ∑ p ∈ W i, f p)
    (hp : ∀ l ∈ S, ∀ U ⊆ S, (∀ i ∈ U, s i ≤ s l ∧ ∃ p ∈ W i, p ∈ W l) →
      (∑ i ∈ U, w i) ≤ A*w l) :
    (∑ i ∈ S, w i) ≤ A*(∑' p, f p)/ν := by
  have hn (i) (hi : i ∈ S) : (W i).Nonempty := by
    by_contra he
    have ht := (mul_pos hν (hw i hi)).trans_le (h i hi)
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at ht
    exact lt_irrefl _ ht
  obtain ⟨R,hR,hd,hcover⟩ := disjointTileSelection s W S hn
  choose! a ha hs using hcover
  have hu : (∑ i ∈ S, w i) ≤ A*∑ l ∈ R, w l := by
    rw [← sum_fiberwise_of_maps_to ha,mul_sum]
    refine sum_le_sum fun l hl => hp l (hR hl) _ (filter_subset _ _) ?_
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    rw [← e]
    exact hs i hi
  have hr : (∑ l ∈ R, w l)*ν ≤ ∑' p, f p := by
    rw [sum_mul]
    refine le_trans ?_ (hf.sum_le_tsum (R.biUnion W) (fun p _ => hf' p))
    rw [sum_biUnion hd]
    exact sum_le_sum fun l hl => (mul_comm _ ν).le.trans (h l (hR hl))
  rw [le_div_iff₀ hν]
  exact (mul_le_mul_of_nonneg_right hu hν.le).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hr hA))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

def WindowOffsets (L K P : ℕ) (c c₀ : ℕ → M.OriginChartIndex → ℤ) (i : M.AffectedIndex) : Prop :=
  let t := scale L K i.1
  |γ.1+i.2.1.1*t+(γ.2+i.2.1.2*t)+c i.1 i.2| ≤ (P:ℤ)*t ∧
    |c₀ i.1 i.2-c i.1 i.2| ≤ (P:ℤ)*t

def boxExpansion (L P : ℕ) :=
  max 1 (M.gaugeConstant*(M.sampleBallRadius (L+P)+M.sampleBallRadius (L+P)))

theorem boxExpansion_one (L P : ℕ) : 1 ≤ M.boxExpansion L P := le_max_left _ _

theorem frozenBox_meeting (hL : 2 ≤ L) {P : ℕ} {c c₀ : ℕ → M.OriginChartIndex → ℤ}
    {i j : M.AffectedIndex} (hi : i.1 ≤ K) (hj : j.1 ≤ K)
    (hu : M.WindowOffsets γ L K P c c₀ i) (hv : M.WindowOffsets γ L K P c c₀ j)
    (hs : scale L K i.1 ≤ scale L K j.1)
    (hp : ∃ p ∈ M.frozenBox γ c₀ i.1 i.2 L K, p ∈ M.frozenBox γ c₀ j.1 j.2 L K) :
    let r := M.boxExpansion L P * (scale L K j.1:ℝ)
    (scale L K i.1:ℝ) ≤ r ∧
      M.gaugeDist (M.latticeReal (M.sampleGridAnchor (scale L K i.1) γ i.2))
        (M.latticeReal (M.sampleGridAnchor (scale L K j.1) γ j.2)) ≤ r := by
  intro r
  have hs' : (scale L K i.1:ℝ) ≤ scale L K j.1 := by exact_mod_cast hs
  refine ⟨hs'.trans (le_mul_of_one_le_left (by positivity) (M.boxExpansion_one L P)),?_⟩
  obtain ⟨p,hp,hp'⟩ := hp
  have hx := M.frozenBox_near γ hL c₀ hi (c i.1 i.2) hu.1 hu.2 p hp
  have hy := M.frozenBox_near γ hL c₀ hj (c j.1 j.2) hv.1 hv.2 p hp'
  have hR := (M.sampleBaseRadius_nonneg (L+P)).trans (M.sampleBaseRadius_lt _).le
  rw [M.gaugeDist_symm] at hx
  refine (M.gaugeDist_triangle _ (M.matrixPoint .P p) _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (hx.trans (mul_le_mul_of_nonneg_left hs' hR)) hy)
    (zero_le_one.trans M.one_le_gaugeConstant)).trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

variable (hL : 2 ≤ L) {N : ℕ} {F : M.EntryKernel} {σ : ℝ}
variable (B : M.BandFactorization .P hL K N F σ)

theorem frozenMass_weak {P : ℕ} (c c₀ : ℕ → M.OriginChartIndex → ℤ)
    (S : Finset M.AffectedIndex) {ν D : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (hD : 0 ≤ D)
    (hS : ∀ i ∈ S, i.1 ≤ K ∧ M.WindowOffsets γ L K P c c₀ i ∧
      ν ≤ M.frozenMass γ hL B c₀ i.1 i.2)
    (hp : ∀ U ⊆ S, ∀ (g : M.Point ℝ) (r : ℝ), 0 ≤ r →
      (∀ i ∈ U, (scale L K i.1:ℝ) ≤ r ∧
        M.gaugeDist (M.latticeReal (M.sampleGridAnchor (scale L K i.1) γ i.2)) g ≤ r) →
      (∑ i ∈ U, M.windowWeight L K i) ≤ D*r^M.homogeneousDimension) :
    (∑ i ∈ S, M.windowWeight L K i) ≤ D*(M.boxExpansion L P)^M.homogeneousDimension *
      ((5/2)*M.variationConstant L*M.bandVolume N/σ)/ν := by
  let s := fun i : M.AffectedIndex => scale L K i.1
  let W := fun i : M.AffectedIndex => M.frozenBox γ c₀ i.1 i.2 L K
  let f := M.runningRowMax .P hL K B.data true
  obtain ⟨hf,hb⟩ := M.runningRowMax_bound .P hL K B hσ true
  have ha := zero_le_one.trans (M.boxExpansion_one L P)
  have hA : 0 ≤ D*(M.boxExpansion L P)^M.homogeneousDimension := by positivity
  have h0 (p) : 0 ≤ f p := (M.rowEnergy_nonneg .P hL K B.data true 0 p).trans
    (M.rowEnergy_le_running .P hL K B.data true (by omega) p)
  refine le_trans (disjointMassSelection S s W (M.windowWeight L K) f hA hν hf h0 ?_ ?_ ?_)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA) hν.le)
  · intro i _
    have ht := truncationScale_pos hL K i.1
    unfold windowWeight
    positivity
  · intro i hi
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (hS i hi).2.2 ?_)
      (M.frozenBox_mass γ hL B c₀ i.1 i.2 (hS i hi).1)
    unfold windowWeight
    positivity
  · intro l hl U hu h
    refine (hp U hu (M.latticeReal (M.sampleGridAnchor (s l) γ l.2))
      (M.boxExpansion L P*s l) (by positivity) ?_).trans_eq ?_
    · intro i hi
      exact M.frozenBox_meeting γ hL (hS i (hu hi)).1 (hS l hl).1 (hS i (hu hi)).2.1
        (hS l hl).2.1 (h i hi).1 (h i hi).2
    · rw [mul_pow,← mul_assoc]
      rfl

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

theorem affectedWeak (hL : 2 ≤ L) (P : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
      (B : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ (T : Finset M.CellLabel) {A : ℝ}, 0 ≤ A → M.ChangePacking T A →
      (∑ q ∈ T, M.cellVolume q) ≤ A*M.bandVolume N →
      ∀ (c c₀ : ℕ → M.OriginChartIndex → ℤ) (S : Finset M.AffectedIndex),
      (∀ i ∈ S, M.affected γ L K T i ∧ M.WindowOffsets γ L K P c c₀ i) →
      ∀ ν : ℝ, 0 < ν →
      (∑ i ∈ S.filter (fun i => ν < M.frozenMass γ hL B c₀ i.1 i.2), M.windowWeight L K i) ≤
        C*A*M.bandVolume N*min 1 (σ*ν)⁻¹ := by
  obtain ⟨D,hD,E,hE,h⟩ := M.affectedLocalPacking hL
  let H := E*(M.boxExpansion L P)^M.homogeneousDimension*(5/2)*M.variationConstant L
  have hr := zero_le_one.trans (M.boxExpansion_one L P)
  have hv := M.variationConstant_nonneg L
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨D+H,by positivity,?_⟩
  intro γ K N F σ B hσ T A hA ht ha c c₀ S hs ν hν
  let U := S.filter (fun i => ν < M.frozenMass γ hL B c₀ i.1 i.2)
  have hu (i) (hi : i ∈ U) := hs i (mem_filter.mp hi).1
  have hp := h γ K T hA ht ha
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  have hm := M.frozenMass_weak γ hL B c c₀ U hσ hν (mul_nonneg hE hA)
    (P := P) (fun i hi => by
      obtain ⟨q,_,hq⟩ := (hu i hi).1
      exact ⟨hq.1,(hu i hi).2,(mem_filter.mp hi).2.le⟩)
    (fun W hw => (hp W (fun i hi => (hu i (hw hi)).1)).2)
  by_cases hle : 1 ≤ (σ*ν)⁻¹
  · rw [min_eq_left hle,mul_one]
    refine (hp U (fun i hi => (hu i hi).1)).1.trans ?_
    gcongr
    exact le_add_of_nonneg_right hH
  · rw [min_eq_right (le_of_not_ge hle)]
    refine hm.trans (le_trans (le_of_eq ?_) (show H*A*M.bandVolume N*(σ*ν)⁻¹ ≤ _ from ?_))
    · unfold H
      field_simp
      <;> ring
    · gcongr
      exact le_add_of_nonneg_left hD

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

def windowIndices (K : ℕ) (V : ℕ → Finset M.OriginChartIndex) : Finset M.AffectedIndex :=
  (range K).biUnion fun j => (V (j+1)).image (Prod.mk (j+1))

theorem mem_windowIndices (K : ℕ) (V : ℕ → Finset M.OriginChartIndex) (i : M.AffectedIndex) :
    i ∈ M.windowIndices K V ↔ 0 < i.1 ∧ i.1 ≤ K ∧ i.2 ∈ V i.1 := by
  rcases i with ⟨k,b⟩
  constructor
  · intro hi
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
    obtain ⟨r,hr,he⟩ := mem_image.mp hi
    cases he
    exact ⟨by simp,mem_range.mp hj,hr⟩
  · rintro ⟨hp,hk,hb⟩
    cases k with
    | zero => exact (Nat.lt_irrefl _ hp).elim
    | succ k => exact mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_image.mpr ⟨b,hb,rfl⟩⟩

theorem windowIndices_sum (L K : ℕ) (V : ℕ → Finset M.OriginChartIndex)
    (E : M.AffectedIndex → ℝ) :
    (∑ j ∈ range K, M.windowEnergy L K V (fun k b => E (k,b)) (j+1)) =
      ∑ i ∈ M.windowIndices K V, M.windowWeight L K i * E i := by
  rw [windowIndices,sum_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_image (show Function.Injective (Prod.mk (j+1) : M.OriginChartIndex → M.AffectedIndex) from
      fun _ _ h => congrArg Prod.snd h).injOn]
    rfl
  · intro i _ j _ hij
    refine disjoint_left.mpr fun p hi hj => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,he⟩ := mem_image.mp hj
    exact hij (Nat.succ.inj (congrArg Prod.fst he.symm))

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L : ℕ} (hL : 2 ≤ L) {K N : ℕ}
variable {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ)
variable (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
variable (c c₀ : ℕ → M.OriginChartIndex → ℤ)


def chartHolds (L K : ℕ) (i : M.AffectedIndex) (R : ℤ → M.IncidenceRow → Prop) :=
  let t := scale L K i.1
  let a := γ.1+i.2.1.1*t
  ∀ x ∈ Ico a (a+t), ∀ r ∈ M.gridColumnRows γ L K i.1 i.2, R x r

def approxWindowChange (i : M.AffectedIndex) :=
  |M.frozenReading γ hL B c₀ (M.middleTest H C) i.1 i.2 -
    M.frozenReading γ hL B c₀ (M.currentTest H C) i.1 i.2|

theorem approxWindowChange_zero {i : M.AffectedIndex}
    (h : M.chartHolds γ L K i (fun x r => C i.1 x r = C (i.1+1) x r)) :
    M.approxWindowChange γ hL B H C c₀ i = 0 := by
  let t := scale L K i.1
  let a := γ.1+i.2.1.1*t
  let y := γ.2+i.2.1.2*t
  let R := M.sampleRectangle t a y i.2.2
  let W := M.sampleWindow t a y i.2.2
  have he : entryMatrix R W (M.testMatrix t (M.middleTest H C i.1)) =
      entryMatrix R W (M.testMatrix t (M.currentTest H C i.1)) := by
    refine Matrix.ext fun u r => ?_
    have hx := mem_Ico.mp ((M.mem_sampleRectangle t a y i.2.2 u.val).mp u.property).1
    have hu : u.val.1 ∈ Ico a (a+t) := mem_Ico.mpr (by omega)
    simp only [entryMatrix,Matrix.of_apply,testMatrix,middleTest,currentTest,Pi.sub_apply,
      h u.val.1 hu r.val r.property]
  dsimp only [approxWindowChange,frozenReading,leftWindow,leftEnergyAt]
  rw [he,sub_self,abs_zero]

theorem approxLeftChange_eq :
    M.approxLeftChange γ hL B H C V c₀ =
      ∑ i ∈ M.windowIndices K V, M.windowWeight L K i * M.approxWindowChange γ hL B H C c₀ i :=
  M.windowIndices_sum L K V (M.approxWindowChange γ hL B H C c₀)

theorem approxLeftChange_empty (hempty : ∀ k, C k = 0) :
    M.approxLeftChange γ hL B H C V c₀ = 0 := by
  rw [M.approxLeftChange_eq]
  refine sum_eq_zero fun i _ => ?_
  rw [M.approxWindowChange_zero γ hL B H C c₀ (i := i) ?_,mul_zero]
  intro x _ r _
  rw [hempty,hempty]

theorem approxLeftChange_support (T : Finset M.CellLabel)
    (ha : ∀ i ∈ M.windowIndices K V, ¬ M.affected γ L K T i →
      M.chartHolds γ L K i (fun x r => C i.1 x r = C (i.1+1) x r)) :
    M.approxLeftChange γ hL B H C V c₀ =
      ∑ i ∈ (M.windowIndices K V).filter (M.affected γ L K T),
        M.windowWeight L K i * M.approxWindowChange γ hL B H C c₀ i := by
  rw [M.approxLeftChange_eq]
  symm
  refine sum_subset (filter_subset _ _) fun i hi hn => ?_
  rw [M.approxWindowChange_zero γ hL B H C c₀
    (ha i hi (fun h => hn (mem_filter.mpr ⟨hi,h⟩))),mul_zero]

end NilpotentActions.GradedModel
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- The weak bound controls every positive moment below one. No bound
on the total weight of the zero set is needed. -/
theorem scaledWeakMoment {I : Type*} (S : Finset I) (w z : I → ℝ)
    {α A σ : ℝ} (hα : 0 < α) (hα' : α < 1) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i)
    (h : ∀ ν : ℝ, 0 < ν → (∑ i ∈ S.filter (fun i => ν < z i), w i) ≤ A*min 1 (σ*ν)⁻¹) :
    (∑ i ∈ S, w i*(z i)^α) ≤ dyadicMomentConstant α 1*A/σ^α := by
  let U := S.filter (fun i => 0 < z i)
  have hu : U ⊆ S := filter_subset _ _
  have ht : (∑ i ∈ U, w i) ≤ A := by
    rcases U.eq_empty_or_nonempty with he|hne
    · rwa [he,sum_empty]
    obtain ⟨i,hi,hmin⟩ := exists_min_image U z hne
    have hv := half_pos (mem_filter.mp hi).2
    have hsub : U ⊆ S.filter (fun j => z i/2 < z j) :=
      fun j hj => mem_filter.mpr ⟨hu hj,(half_lt_self (mem_filter.mp hi).2).trans_le (hmin j hj)⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => hw j (mem_filter.mp hj).1)).trans ((h _ hv).trans ?_)
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hA).trans_eq (mul_one _)
  have ht' (ν : ℝ) (hν : 0 < ν) :
      (∑ i ∈ U.filter (fun i => ν < σ*z i), w i) ≤ 1*A*min 1 ν⁻¹ := by
    have hsub : U.filter (fun i => ν < σ*z i) ⊆ S.filter (fun i => ν/σ < z i) := by
      intro i hi
      obtain ⟨hi,hz'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hu hi,(div_lt_iff₀ hσ).mpr (hz'.trans_eq (mul_comm _ _))⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => hw j (mem_filter.mp hj).1)).trans ((h _ (div_pos hν hσ)).trans_eq ?_)
    rw [mul_div_cancel₀ _ hσ.ne',one_mul]
  have hd := dyadicMoment w (fun i => σ*z i) U hα hα' zero_le_one hA
    (fun i hi => hw i (hu hi)) (fun i hi => mul_nonneg hσ.le (hz i (hu hi))) ht ht'
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hσ _),sum_mul]
  refine le_trans ?_ hd
  rw [← sum_subset hu ?_]
  · refine sum_le_sum fun i hi => ?_
    rw [mul_assoc,mul_comm ((z i)^α),← Real.mul_rpow hσ.le (hz i (hu hi))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hw i (hu hi))
  · intro i hi hn
    have he : z i = 0 := le_antisymm
      (le_of_not_gt fun h' => hn (mem_filter.mpr ⟨hi,h'⟩)) (hz i hi)
    simp [he,Real.zero_rpow hα.ne']

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions

/-- Combining the two powers gives e − (1 − e) = −1 + 2e.
In the chart application e = 2/p₀. -/
theorem weakPowerCost {I : Type*} (S : Finset I) (w z E : I → ℝ)
    {e A σ D : ℝ} (he : 0 < e) (he' : e < 1) (hA : 0 ≤ A) (hσ : 0 < σ) (hD : 0 ≤ D)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : ∀ i ∈ S, 0 ≤ z i)
    (h : ∀ ν : ℝ, 0 < ν → (∑ i ∈ S.filter (fun i => ν < z i), w i) ≤ A*min 1 (σ*ν)⁻¹)
    (hE : ∀ i ∈ S, E i ≤ D*σ^e*(z i)^(1-e)) :
    (∑ i ∈ S, w i*E i) ≤ D*dyadicMomentConstant (1-e) 1*A*σ^(-1+2*e) := by
  have ht := scaledWeakMoment S w z (sub_pos.mpr he') (sub_lt_self _ he) hA hσ hw hz h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ D*σ^e)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (D*σ^e)]
    exact mul_le_mul_of_nonneg_left (hE i hi) (hw i hi)
  · have hpow : σ^(e-(1-e)) = σ^e/σ^(1-e) := by rw [Real.rpow_sub hσ]
    rw [show -1+2*e = e-(1-e) by ring,hpow]
    ring

end NilpotentActions
end

noncomputable section
open Finset
open scoped Classical
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]
variable (γ : ℤ × ℤ) {L K : ℕ}

theorem affectedSum (hL : 2 ≤ L) (P : ℕ) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∃ C ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ} {F : M.EntryKernel} {σ : ℝ}
      (B : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ (T : Finset M.CellLabel) {A : ℝ}, 0 ≤ A → M.ChangePacking T A →
      (∑ q ∈ T, M.cellVolume q) ≤ A*M.bandVolume N →
      ∀ (c c₀ : ℕ → M.OriginChartIndex → ℤ) (S : Finset M.AffectedIndex),
      (∀ i ∈ S, M.affected γ L K T i ∧ M.WindowOffsets γ L K P c c₀ i) →
      ∀ (E : M.AffectedIndex → ℝ) {D : ℝ}, 0 ≤ D →
      (∀ i ∈ S, E i ≤ D*σ^e*(M.frozenMass γ hL B c₀ i.1 i.2)^(1-e)) →
      (∑ i ∈ S, M.windowWeight L K i * E i) ≤
        C*A*D*M.bandVolume N*σ^(-1+2*e) := by
  obtain ⟨D,hD,h⟩ := M.affectedWeak hL P
  have hp := dyadicMomentConstant_pos (sub_lt_self 1 he) zero_le_one
  refine ⟨D*dyadicMomentConstant (1-e) 1,by positivity,?_⟩
  intro γ K N F σ B hσ T A hA ht hv c c₀ S hs E R hR hE
  have hV : 0 ≤ M.bandVolume N :=
    mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
  refine (weakPowerCost S (M.windowWeight L K)
    (fun i => M.frozenMass γ hL B c₀ i.1 i.2) E he he'
    (show 0 ≤ D*A*M.bandVolume N by positivity) hσ hR
    (fun i _ => by unfold windowWeight; positivity)
    (fun i _ => M.frozenMass_nonneg γ hL B c₀ i.1 i.2)
    (h γ B hσ T hA ht hv c c₀ S hs) hE).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel d) [M.ProductLaws] [M.AxisLaws]

variable [M.BracketLaws] {L : ℕ} (hL : 2 ≤ L)

set_option maxHeartbeats 1100000 in
/-- The cell packing constant is A and the two pointwise bounds are R.
For p₀ = 2p the power of σ is −1 + 4/p₀. The empty approximation is
treated separately in approxLeftChange_empty. -/
theorem affectedPowerCost {P : ℕ} (hP : 1 ≤ P) :
    ∃ p : ℕ, 4 ≤ p ∧ ∃ D ≥ (0:ℝ), ∀ (γ : ℤ × ℤ) {K N : ℕ}
      {F : M.EntryKernel} {σ : ℝ} (B : M.BandFactorization .P hL K N F σ), 0 < σ →
      ∀ (T : Finset M.CellLabel) {A R : ℝ}, 0 ≤ A → 0 ≤ R → M.ChangePacking T A →
      (∑ q ∈ T, M.cellVolume q) ≤ A*M.bandVolume N →
      ∀ (H C : ℕ → M.TestEntry) (V : ℕ → Finset M.OriginChartIndex)
        (c c₀ : ℕ → M.OriginChartIndex → ℤ),
      (∀ i ∈ M.windowIndices K V, M.WindowOffsets γ L K P c c₀ i) →
      (∀ i ∈ M.windowIndices K V, ¬ M.affected γ L K T i →
        M.chartHolds γ L K i (fun x r => C i.1 x r = C (i.1+1) x r)) →
      (∀ i ∈ M.windowIndices K V, M.affected γ L K T i →
        M.chartHolds γ L K i (fun x r => ‖M.middleTest H C i.1 x r‖ ≤ R ∧
          ‖M.currentTest H C i.1 x r‖ ≤ R)) →
      M.approxLeftChange γ hL B H C V c₀ ≤
        D*A*R^2*M.bandVolume N*σ^(-1+2*(p:ℝ)⁻¹) := by
  obtain ⟨p,hp,D,hD,ht⟩ := M.affectedTrace hL hP
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨E,hE,hs⟩ := M.affectedSum hL P (show 0 < (p:ℝ)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hp')
  refine ⟨p,hp,E*(2*D),by positivity,?_⟩
  intro γ K N F σ B hσ T A R hA hR hT hv H C V c c₀ hoff hagree htest
  rw [M.approxLeftChange_support γ hL B H C V c₀ T hagree]
  let S := (M.windowIndices K V).filter (M.affected γ L K T)
  have hS i (hi : i ∈ S) := And.intro (mem_filter.mp hi).2 (hoff i (mem_filter.mp hi).1)
  refine (hs γ B hσ T hA hT hv c c₀ S hS (M.approxWindowChange γ hL B H C c₀)
    (show 0 ≤ 2*D*R^2 by positivity) ?_).trans_eq (by ring)
  intro i hi
  have h := htest i (mem_filter.mp hi).1 (hS i hi).1
  have ho := (hS i hi).2
  have hi' := ((M.mem_windowIndices K V i).mp (mem_filter.mp hi).1).2.1
  have hf := ht γ B hσ.le c₀ i.1 hi' i.2 (c i.1 i.2)
  have hu := hf (M.middleTest H C i.1) hR ho.1 ho.2 (fun x hx r hr => (h x hx r hr).1)
  have hv' := hf (M.currentTest H C i.1) hR ho.1 ho.2 (fun x hx r hr => (h x hx r hr).2)
  unfold approxWindowChange frozenReading
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ M.leftWindow γ hL B i.1 i.2 (M.middleTest H C i.1)
    (c₀ i.1 i.2) true from div_nonneg (matrixHSsq_nonneg _) (by positivity)),
    abs_of_nonneg (show 0 ≤ M.leftWindow γ hL B i.1 i.2 (M.currentTest H C i.1)
    (c₀ i.1 i.2) true from div_nonneg (matrixHSsq_nonneg _) (by positivity))]
  exact (add_le_add hu hv').trans_eq (by ring)

end NilpotentActions.GradedModel
end
