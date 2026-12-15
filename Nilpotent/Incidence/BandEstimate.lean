module

public import Nilpotent.Incidence.ResolutionSum

/-!
# Band estimate
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws]

/-- A single family on each level has a fixed sum of the three grid
indices. The set V is the finite vertical set used in the trilinear form. -/
structure IncidenceFamily (L K : ℕ) where
  γ : Origins
  q : ℕ → ℤ
  R : Finset Triple
  level : ∀ p ∈ R, p.1 ≤ K
  plane : ∀ p ∈ R, p.2.1+p.2.2.1+p.2.2.2 = q p.1
  V : Finset M.SampleVertical
  P : ℕ → M.SampleKernel
  S : ℕ → M.SampleKernel
  input : ℕ → M.SampleKernel
  old : ℕ → M.SampleKernel
  new : ℕ → M.SampleKernel

theorem windowEntries_sub (a : Origins) (t : ℕ) (ξ : M.CutoffVertical)
    (H G : M.SampleKernel) (V : Finset M.SampleVertical) :
    M.windowEntries a t ξ (H-G) V = M.windowEntries a t ξ H V - M.windowEntries a t ξ G V := by
  ext i j
  rw [Matrix.sub_apply]
  unfold windowEntries finiteIncidenceEntries
  simp only [Pi.sub_apply,sub_mul,sub_div]
  split <;> simp

namespace IncidenceFamily

variable {M} {L K B : ℕ} (F : M.IncidenceFamily L K)

def H (k : ℕ) : M.SampleKernel := F.new k - F.old k

def tests (k : ℕ) := F.R.filter fun p => p.1 = k

def entries (k : ℕ) (p : Triple) (ξ : M.CutoffVertical) (G : M.SampleKernel) :=
  M.windowEntries (grid F.γ (scale L K k) p) (scale L K k) ξ G F.V

def T (k : ℕ) (p : Triple) (ξ : M.CutoffVertical) := F.entries k p ξ (F.H k)

/-- Both errors use the same window and the same underlying input.
An empty first list is encoded by old = 0. -/
structure ResidualBounds (θ C : ℝ) : Prop where
  prior : ∀ k, ∀ p ∈ F.tests k, ∀ ξ, ‖F.entries k p ξ (F.input k - F.old k)‖ ≤ C*(2*θ)
  next : ∀ k, ∀ p ∈ F.tests k, ∀ ξ, ‖F.entries k p ξ (F.input k - F.new k)‖ ≤ C*θ

theorem norm_T {θ C : ℝ} (h : F.ResidualBounds θ C) (k : ℕ) (p : Triple) (hp : p ∈ F.tests k)
    (ξ : M.CutoffVertical) : ‖F.T k p ξ‖ ≤ 3*C*θ := by
  have he : F.H k = (F.input k-F.old k) - (F.input k-F.new k) := by unfold H; abel
  unfold T entries
  rw [he,M.windowEntries_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (h.prior k p hp ξ) (h.next k p hp ξ)).trans_eq ?_)
  ring

/-- The two matrices supplied by truncation at the common threshold σ. -/
def Truncated {L : ℕ} (F : M.IncidenceFamily L K) (hL : 2 ≤ L)
    (P S : M.EntryKernel) (σ : ℝ) : Prop :=
  (∀ k x z u, F.P k x z u = M.gramTileKernel .P hL K P σ k ((x,u),z)) ∧
  (∀ k y z v, F.S k y z v = M.gramTileKernel .S hL K S σ k ((y,v),z))

def raw (B : ℕ) (k : ℕ) (p : Triple) :=
  M.windowTrace B (grid F.γ (scale L K k) p) (scale L K k) F.V (F.P k) (F.H k) (F.S k)

def value (p : Triple) :=
  wideForm M.geometry F.V (scale L K p.1) (grid F.γ (scale L K p.1) p)
    (F.P p.1) (F.H p.1) (F.S p.1)

def weight (M : GradedModel.{0} d) (L K k : ℕ) := (scale L K k:ℝ≥0∞)^M.homogeneousDimension

def integralCost (B : ℕ) :=
  letI := M.finiteIndex
  ∑ k ∈ range (K+1), ∑ p ∈ F.tests k,
    weight M L K k * ∫⁻ ξ, ENNReal.ofReal ‖F.raw B k p ξ‖

theorem tests_sum {G : Type*} [AddCommMonoid G] (f : ℕ → Triple → G) :
    (∑ k ∈ range (K+1), ∑ p ∈ F.tests k, f k p) = ∑ p ∈ F.R, f p.1 p := by
  simp only [tests,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (F.level p hp)))]

end IncidenceFamily
end NilpotentActions.GradedModel
end

noncomputable section
open scoped Classical
namespace NilpotentActions

/-- The constants in the six estimates are fixed before selecting any
of the three parameters J, θ and σ. B dominates the polynomial degrees,
including the exponent of the principal cell gain. -/
structure IncidenceRates where
  p : ℝ
  ε : ℝ
  δ : ℝ
  C : ℝ
  B : ℕ
  hp : 1 < p
  he : 0 < ε
  hd : 0 < δ
  hc : 0 < C

namespace IncidenceRates

variable (r : IncidenceRates)

def omega := min (2/r.p) (min (2*r.ε) 1)

theorem omega_pos : 0 < r.omega := by
  have := zero_lt_one.trans r.hp
  have := r.he
  unfold omega
  positivity

/-- P is uniform in Q. R also bounds the terms polynomial in Q. -/
def P (X : ℝ) := r.C * X^r.B

def R (X Q : ℝ) := r.P X * Q^r.B

def principal (X Q θ σ : ℝ) :=
  r.C * (θ + r.P X * Q^(-r.δ)) * (1 + Real.log Q + r.R X Q * σ^(2*r.ε))

def charge (X Q θ σ : ℝ) :=
  r.R X Q * σ^(2/r.p) + r.R X Q * σ^(2/r.p) + r.R X Q * σ +
  r.principal X Q θ σ + r.P X * Q^(-r.δ) +
  (r.P X * Q^(-r.δ/2) + r.R X Q * σ^2)

theorem P_nonneg {X : ℝ} (hx : 0 ≤ X) : 0 ≤ r.P X := mul_nonneg r.hc.le (by positivity)

theorem R_nonneg {X Q : ℝ} (hx : 0 ≤ X) (hq : 0 ≤ Q) : 0 ≤ r.R X Q :=
  mul_nonneg (r.P_nonneg hx) (by positivity)

theorem sigma_le {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ 1) :
    σ^(2/r.p) ≤ σ^r.omega ∧ σ ≤ σ^r.omega ∧
    σ^(2*r.ε) ≤ σ^r.omega ∧ σ^2 ≤ σ^r.omega := by
  have h : ∀ s : ℝ, r.omega ≤ s → σ^s ≤ σ^r.omega :=
    fun _ he => Real.rpow_le_rpow_of_exponent_ge hσ hs he
  have ho : r.omega ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h _ (min_le_left _ _),?_,h _ ((min_le_right _ _).trans (min_le_left _ _)),?_⟩
  · simpa using h _ ho
  · simpa using h 2 (ho.trans (by norm_num))

theorem poly_bound {A : ℕ} {x Q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ Q)
    (hu : Q ≤ 2*(2*x)^A) :
    r.R (2*x) Q ≤ r.C*2^r.B*2^(r.B+A*r.B)*x^(r.B+A*r.B) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hu r.B)
    (r.P_nonneg (by positivity))).trans_eq ?_
  unfold P
  rw [mul_pow (2:ℝ) ((2*x)^A),← pow_mul, mul_assoc, mul_left_comm _ ((2:ℝ)^r.B)]
  rw [← pow_add,mul_pow]
  ring

theorem principal_bound {X Q θ σ K : ℝ}
    (hx : 1 ≤ X) (hq : 1 ≤ Q) (_ht : 0 < θ) (ht' : θ ≤ 1)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hk : 0 ≤ K)
    (hd : r.P X * Q^(-r.δ) ≤ K * θ) :
    r.principal X Q θ σ ≤
      r.C * (1+K) * (θ*(1+Real.log Q) + r.R X Q * σ^r.omega) := by
  have hQ := zero_lt_one.trans_le hq
  have hR := r.R_nonneg (zero_le_one.trans hx) hQ.le
  have hc := r.hc
  have hl := Real.log_nonneg hq
  have hb := (r.sigma_le hσ hs).2.2.1
  have h₁ : θ + r.P X * Q^(-r.δ) ≤ (1+K)*θ := by linarith
  have h₂ : θ * (r.R X Q * σ^(2*r.ε)) ≤ r.R X Q * σ^r.omega :=
    (mul_le_of_le_one_left (by positivity) ht').trans (mul_le_mul_of_nonneg_left hb hR)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc.le)
    (show 0 ≤ 1+Real.log Q+r.R X Q*σ^(2*r.ε) by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (r.C*(1+K)), mul_add θ]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) (by positivity)

theorem charge_bound {X Q θ σ K : ℝ}
    (hx : 1 ≤ X) (hq : 1 ≤ Q) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hk : 0 ≤ K)
    (hd : r.P X * (Q^(-r.δ)+Q^(-r.δ/2))*(1+Real.log Q) ≤ K * θ) :
    r.charge X Q θ σ ≤
      (r.C*(1+K)+K) * (θ*(1+Real.log Q)) +
      (4+r.C*(1+K)) * (r.R X Q * σ^r.omega) := by
  have hl := Real.log_nonneg hq
  have hQ := zero_lt_one.trans_le hq
  have hP := r.P_nonneg (zero_le_one.trans hx)
  have hR := r.R_nonneg (zero_le_one.trans hx) hQ.le
  have h₁ : r.P X * Q^(-r.δ) + r.P X * Q^(-r.δ/2) ≤ K*θ := by
    rw [← mul_add]
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+Real.log Q)).trans hd
  have h₂ : r.P X * Q^(-r.δ) ≤ K*θ := (le_add_of_nonneg_right (by positivity)).trans h₁
  have h₃ := r.principal_bound hx hq ht ht' hσ hs hk h₂
  obtain ⟨ha,hb,_,hc⟩ := r.sigma_le hσ hs
  have h₄ : K*θ ≤ K*(θ*(1+Real.log Q)) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  unfold charge
  linarith only [h₁,h₃,h₄,mul_le_mul_of_nonneg_left ha hR,
    mul_le_mul_of_nonneg_left hb hR,mul_le_mul_of_nonneg_left hc hR]

end IncidenceRates
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

namespace GradedModel.IncidenceFamily

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] (F : M.IncidenceFamily L K)
  (r : IncidenceRates) (X V θ σ C : ℝ) (u : ℕ) (hθ : 0 < θ) (Z : ℝ≥0∞)

/-- The two gains are taken in one joint fit, with a uniform coefficient
on their logarithmic term. The small norm is supplied by subtracting the
two residuals on the corresponding physical window. -/
structure PrincipalControl where
  Ω : Type
  [ms : MeasurableSpace Ω]
  I : Type
  [fi : Fintype I]
  T : TailSum Ω
  A : ℕ → Ω → PrincipalSample I
  n : ℕ
  b : ℕ
  c : ℕ
  H : ℝ
  G : ℝ
  hH : 0 ≤ H
  hG : 0 ≤ G
  uniform : (3*C+H+1)*G ≤ r.C
  window : ∀ k ∈ T.S, ∀ ξ, ∃ p ∈ F.tests k, ∃ z, ‖(A k ξ).T‖ ≤ ‖F.T k p z‖
  valid : ∀ k ∈ T.S, ∀ ξ, ‖(A k ξ).T‖ ≤ 3*C*θ →
    (A k ξ).Valid n (2^u) b c θ (3*C) H (r.P X * ((2:ℝ)^u)^(-r.δ))
  gain : T.total (fun k ξ => (A k ξ).totalGain (wholeEta θ n (2^u) b c)) ≤
    ENNReal.ofReal (G*(1+Real.log ((2:ℝ)^u)+r.R X (2^u)*σ^(2*r.ε))*V)
  covers : Z ≤ T.total (fun k ξ => (A k ξ).contribution (wholeEta_pos hθ n (2^u) b c))

attribute [instance] PrincipalControl.ms PrincipalControl.fi

variable {F r X V θ σ C u hθ Z}

theorem PrincipalControl.bound (A : F.PrincipalControl r X V θ σ C u hθ Z)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hs : 0 < σ) (hc : 0 ≤ C) (ht : θ ≤ 1)
    (hr : F.ResidualBounds θ C) : Z ≤ ENNReal.ofReal (r.principal X (2^u) θ σ * V) := by
  have hp := r.P_nonneg hx
  have hR := r.R_nonneg hx (show 0 ≤ (2:ℝ)^u by positivity)
  have hQ : 0 ≤ Real.log ((2:ℝ)^u) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have ha (k) (hk : k ∈ A.T.S) (ξ) : (A.A k ξ).Valid A.n (2^u) A.b A.c θ (3*C) A.H
      (r.P X * ((2:ℝ)^u)^(-r.δ)) := by
    obtain ⟨p,hp,z,h⟩ := A.window k hk ξ
    exact A.valid k hk ξ (h.trans (F.norm_T hr k p hp z))
  refine A.covers.trans ((principal_total A.T A.A hθ ht (by positivity) A.hH
    (by positivity) ha A.gain).trans (ENNReal.ofReal_le_ofReal ?_))
  let Q := (2:ℝ)^u
  let y := (θ+r.P X*Q^(-r.δ)) * (1+Real.log Q+r.R X Q*σ^(2*r.ε)) * V
  have hy : 0 ≤ y := by unfold y Q; positivity
  calc
    _ = ((3*C+A.H+1)*A.G)*y := by unfold y Q; ring
    _ ≤ r.C*y := mul_le_mul_of_nonneg_right A.uniform hy
    _ = _ := by unfold y Q IncidenceRates.principal; ring

end GradedModel.IncidenceFamily

/-- The two residual energies are bounded on the left and right windows.
All terms independent of σ are bounded before the coarse resolution is chosen. -/
structure FineControl (r : IncidenceRates) (X V σ : ℝ) (u : ℕ) (Z : ℝ≥0∞) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  T : ℕ → TailSum Ω
  W : ℕ → ℕ → Ω → FinerTest
  R : Finset ℕ
  fine : ∀ j ∈ R, u < j
  E : ℝ
  A : ℝ
  B : ℝ
  he : 0 ≤ E
  ha : 0 ≤ A
  hb : 0 ≤ B
  original : 2*E*resolutionConstant (r.δ/2)*A ≤ r.P X
  coarse : 2*E*resolutionConstant (r.δ/2)*B ≤ r.R X (2^u)
  decay : ∀ j ∈ R, ∀ k ∈ (T j).S, ∀ ξ, ‖(W j k ξ).Δ‖ ≤ E*resolutionDecay r.δ j
  regular : ∀ j ∈ R, (T j).Regular (fun k ξ => (W j k ξ).rightEnergy)
  left : ∀ j ∈ R, (T j).total (fun k ξ => (W j k ξ).leftEnergy) ≤
    ENNReal.ofReal ((A+B*σ^2)*((2:ℝ)^j)^(r.δ/2)*V)
  right : ∀ j ∈ R, (T j).total (fun k ξ => (W j k ξ).rightEnergy) ≤
    ENNReal.ofReal ((A+B*σ^2)*((2:ℝ)^j)^(r.δ/2)*V)
  covers : Z ≤ ∑ j ∈ R, (T j).total (fun k ξ => (W j k ξ).cost)

attribute [instance] FineControl.ms

theorem FineControl.bound {r : IncidenceRates} {X V σ : ℝ} {u : ℕ} {Z : ℝ≥0∞}
    (D : FineControl r X V σ u Z) (hv : 0 ≤ V) :
    Z ≤ ENNReal.ofReal ((r.P X*((2:ℝ)^u)^(-r.δ/2) + r.R X (2^u)*σ^2)*V) := by
  refine D.covers.trans ((finer_trace D.R D.fine D.T D.W D.he D.ha D.hb hv r.hd
    D.decay D.regular D.left D.right).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_add, ← mul_assoc _ D.A, ← mul_assoc _ D.B, resolutionDecay, ← neg_div]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right D.original (by positivity))
    (mul_le_mul_of_nonneg_right D.coarse (by positivity))) hv

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.ResolutionLevel

variable {d B t : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] {I J : Type}
  (A : M.ResolutionLevel B t I J)

def traceNorm (h : Triple) (ξ : M.CutoffVertical) :=
  ‖((A.leftData h ξ)ᴴ * A.T h ξ * A.rightData h ξ * resolutionSign t).trace‖

def badNorm (h : Triple) (ξ : M.CutoffVertical) :=
  if A.good h ξ then 0 else A.traceNorm h ξ

variable [Fintype I] [Fintype J] {η : ℝ} (hη : 0 < η)

def fitNorm (h : Triple) (ξ : M.CutoffVertical) :=
  if A.good h ξ then fittedTraceError (A.leftData h ξ) (A.T h ξ) (A.rightData h ξ)
    (resolutionSign t) (A.L h ξ) (A.R h ξ) hη else 0

def mainNorm (u : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  if A.good h ξ then ‖A.traceAt hη h ξ (A.model h ξ u)‖ else 0

def lastNorm (C : ℝ) (p : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  if A.good h ξ then
    ‖A.traceAt hη h ξ (A.T h ξ - A.model h ξ (terminalExponent C p t))‖ else 0

def stepNorm (j : ℕ) (h : Triple) (ξ : M.CutoffVertical) :=
  if A.good h ξ then ‖A.traceAt hη h ξ (A.model h ξ (j+1) - A.model h ξ j)‖ else 0

/-- Once the fitted terms are removed, all three remaining contributions
use the same two residual matrices. -/
theorem trace_split {u p : ℕ} {C : ℝ} (hc : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t u) (h : Triple) (ξ : M.CutoffVertical) :
    A.traceNorm h ξ ≤ A.badNorm h ξ + A.fitNorm hη h ξ + A.mainNorm hη u h ξ +
      A.lastNorm hη C p h ξ +
      ∑ j ∈ Ico u (terminalExponent C p t), A.stepNorm hη j h ξ := by
  by_cases hg : A.good h ξ
  · simp only [badNorm,fitNorm,mainNorm,lastNorm,stepNorm,hg,ite_true,zero_add]
    have hr := A.trace_telescope hη hc hp ha h ξ
    rw [map_sub] at hr
    have hm : ‖A.traceAt hη h ξ (A.T h ξ)‖ ≤
        ‖A.traceAt hη h ξ (A.model h ξ u)‖ +
        (‖A.traceAt hη h ξ (A.T h ξ - A.model h ξ (terminalExponent C p t))‖ +
        ∑ j ∈ Ico u (terminalExponent C p t),
          ‖A.traceAt hη h ξ (A.model h ξ (j+1)-A.model h ξ j)‖) := by
      rw [sub_eq_iff_eq_add'.mp hr]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))))
    unfold traceNorm
    rw [fitted_trace_split _ _ _ _ (A.L h ξ) (A.R h ξ) hη]
    refine (norm_add_le _ _).trans ?_
    rw [add_assoc,add_assoc]
    exact add_le_add (norm_add_le _ _) hm
  · simp [badNorm,fitNorm,mainNorm,lastNorm,stepNorm,hg]

end NilpotentActions.GradedModel.ResolutionLevel
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal
namespace NilpotentActions

theorem incidence_integral_parts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f a b c d : Ω → ℝ} {e : ℕ → Ω → ℝ} {S : Finset ℕ}
    (hf : ∀ ξ, f ξ ≤ a ξ + b ξ + c ξ + d ξ + ∑ j ∈ S, e j ξ)
    (ha : ∀ ξ, 0 ≤ a ξ) (hb : ∀ ξ, 0 ≤ b ξ) (hc : ∀ ξ, 0 ≤ c ξ)
    (hd : ∀ ξ, 0 ≤ d ξ) (he : ∀ j ξ, 0 ≤ e j ξ)
    (mb : AEMeasurable b μ) (mc : AEMeasurable c μ) (md : AEMeasurable d μ)
    (me : ∀ j ∈ S, AEMeasurable (e j) μ) :
    (∫⁻ ξ, ENNReal.ofReal (f ξ) ∂μ) ≤
      (∫⁻ ξ, ENNReal.ofReal (a ξ) ∂μ) + (∫⁻ ξ, ENNReal.ofReal (b ξ) ∂μ) +
      (∫⁻ ξ, ENNReal.ofReal (c ξ) ∂μ) + (∫⁻ ξ, ENNReal.ofReal (d ξ) ∂μ) +
      ∑ j ∈ S, ∫⁻ ξ, ENNReal.ofReal (e j ξ) ∂μ := by
  have ms : AEMeasurable (fun ξ => ∑ j ∈ S, ENNReal.ofReal (e j ξ)) μ :=
    Finset.aemeasurable_fun_sum _ fun j hj => (me j hj).ennreal_ofReal
  rw [← lintegral_finsetSum' S (fun j hj => (me j hj).ennreal_ofReal),
    ← lintegral_add_right' _ mb.ennreal_ofReal, ← lintegral_add_right' _ mc.ennreal_ofReal,
    ← lintegral_add_right' _ md.ennreal_ofReal, ← lintegral_add_right' _ ms]
  refine lintegral_mono fun ξ => (ENNReal.ofReal_le_ofReal (hf ξ)).trans_eq ?_
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (ha ξ) (hb ξ)) (hc ξ)) (hd ξ))
        (sum_nonneg fun j _ => he j ξ),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => he j ξ),
      ENNReal.ofReal_add (add_nonneg (add_nonneg (ha ξ) (hb ξ)) (hc ξ)) (hd ξ),
      ENNReal.ofReal_add (add_nonneg (ha ξ) (hb ξ)) (hc ξ), ENNReal.ofReal_add (ha ξ) (hb ξ)]

namespace GradedModel.ResolutionLevel

variable {d B t u p : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] {I J : Type}
  (A : M.ResolutionLevel B t I J)

def testTotal (f : Triple → M.CutoffVertical → ℝ) :=
  letI := M.finiteIndex
  ∑ h ∈ A.H, (t:ℝ≥0∞)^M.homogeneousDimension * ∫⁻ ξ, ENNReal.ofReal (f h ξ)

variable [Fintype I] [Fintype J] {η C : ℝ} (hη : 0 < η)

def Regular (u p : ℕ) (C : ℝ) : Prop :=
  letI := M.finiteIndex
  ∀ h ∈ A.H, AEMeasurable (A.fitNorm hη h) volume ∧
    AEMeasurable (A.mainNorm hη u h) volume ∧ AEMeasurable (A.lastNorm hη C p h) volume ∧
    ∀ j ∈ Ico u (terminalExponent C p t), AEMeasurable (A.stepNorm hη j h) volume

theorem integrated_split (hc : 1 ≤ C) (hp : 0 < p)
    (ha : ResolutionAllowed C p t u) (hm : A.Regular hη u p C) :
    A.testTotal A.traceNorm ≤
      A.testTotal A.badNorm + A.testTotal (A.fitNorm hη) + A.testTotal (A.mainNorm hη u) +
      A.terminalCost hη C p +
      ∑ j ∈ Ico u (terminalExponent C p t), A.testTotal (A.stepNorm hη j) := by
  let := M.finiteIndex
  unfold testTotal terminalCost
  rw [sum_comm (s := Ico u (terminalExponent C p t)), ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨mb,mc,md,me⟩ := hm h hh
  have he := incidence_integral_parts (A.trace_split hη hc hp ha h)
    (fun ξ => by unfold badNorm traceNorm; split <;> positivity)
    (fun ξ => by unfold fitNorm; split; exact fittedTraceError_nonneg _ _ _ _ _ _ _; exact le_rfl)
    (fun ξ => by unfold mainNorm; split <;> positivity)
    (fun ξ => by unfold lastNorm; split <;> positivity)
    (fun j ξ => by unfold stepNorm; split <;> positivity) mb mc md me
  simpa only [mul_add,mul_sum,lastNorm] using
    mul_le_mul_of_nonneg_left he (bot_le : 0 ≤ (t:ℝ≥0∞)^M.homogeneousDimension)

end GradedModel.ResolutionLevel
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceFamily

variable {d B L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws]
  (F : M.IncidenceFamily L K)

abbrev rows (k : ℕ) := Fin (scale L K k) × F.V
abbrev cols (k : ℕ) (h : Triple) := Fin (scale L K k) ×
  ↥(M.geometry.incidenceOutputWindow F.V (scale L K k) (grid F.γ (scale L K k) h))

/-- The two designs are fixed as the middle resolution varies. -/
structure Design (I J : Type) where
  good : Triple → M.CutoffVertical → Prop
  left : ∀ k, Triple → M.CutoffVertical → Matrix (F.rows k) I ℂ
  right : ∀ k h, M.CutoffVertical → Matrix (F.cols k h) J ℂ
  model : ∀ k h, M.CutoffVertical → ℕ → Matrix (F.rows k) (F.cols k h) ℂ

namespace Design
variable {F} {I J : Type} (A : F.Design I J)

def chart (B k : ℕ) : M.ResolutionLevel B (scale L K k) I J where
  γ := F.γ
  H := F.tests k
  level := k
  q := F.q k
  fixed := fun _ hp => (mem_filter.mp hp).2
  plane := fun h hp => by
    obtain ⟨hr,hk⟩ := mem_filter.mp hp
    rw [F.plane h hr,hk]
  V := fun _ => F.V
  W := fun h => M.geometry.incidenceOutputWindow F.V (scale L K k) (grid F.γ (scale L K k) h)
  P := F.P k
  S := F.S k
  good := A.good
  L := A.left k
  R := A.right k
  T := F.T k
  model := A.model k

theorem raw_eq (B k : ℕ) (h : Triple) (ξ : M.CutoffVertical) :
    ‖F.raw B k h ξ‖ = (A.chart B k).traceNorm h ξ := by
  unfold raw windowTrace ResolutionLevel.traceNorm
  rw [← Matrix.mul_assoc]
  rfl

theorem total_eq (B : ℕ) :
    F.integralCost B = ∑ k ∈ range (K+1), (A.chart B k).testTotal (A.chart B k).traceNorm := by
  let := M.finiteIndex
  unfold integralCost ResolutionLevel.testTotal
  refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
  exact congrArg (weight M L K k * ·)
    (lintegral_congr fun ξ => congrArg ENNReal.ofReal (A.raw_eq B k h ξ))

end Design

def long (L K C p u : ℕ) := (range (K+1)).filter (fun k => C*(2^u)^p ≤ scale L K k)

theorem long_allowed {C p u k : ℕ} (hk : k ∈ long L K C p u) :
    ResolutionAllowed C p (scale L K k) u := by
  unfold ResolutionAllowed
  exact_mod_cast (mem_filter.mp hk).2

theorem split_lengths (C p u : ℕ) {G : Type*} [AddCommMonoid G] (f : ℕ → G) :
    ∑ k ∈ range (K+1), f k = (∑ k ∈ shortLevels L K (K+1) C (2^u) p, f k) +
      ∑ k ∈ long L K C p u, f k := by
  unfold shortLevels long
  rw [← sum_filter_add_sum_filter_not (range (K+1)) (fun k => scale L K k < C*(2^u)^p) f]
  simp only [not_lt]

end NilpotentActions.GradedModel.IncidenceFamily
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceFamily.Design

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] {F : M.IncidenceFamily L K}
  {I J : Type} (A : F.Design I J) (B C p u : ℕ)

def shortCost :=
  ∑ k ∈ shortLevels L K (K+1) C (2^u) p, (A.chart B k).testTotal (A.chart B k).traceNorm

def badCost :=
  ∑ k ∈ long L K C p u, (A.chart B k).testTotal (A.chart B k).badNorm

variable [Fintype I] [Fintype J] {η : ℝ} (hη : 0 < η)

def fittedCost :=
  ∑ k ∈ long L K C p u, (A.chart B k).testTotal ((A.chart B k).fitNorm hη)

def principalCost :=
  ∑ k ∈ long L K C p u, (A.chart B k).testTotal ((A.chart B k).mainNorm hη u)

def endCost :=
  ∑ k ∈ long L K C p u, (A.chart B k).terminalCost hη C p

def activeCost (j : ℕ) :=
  ∑ k ∈ (long L K C p u).filter (fun k => ResolutionAllowed C p (scale L K k) (j+1)),
    (A.chart B k).testTotal ((A.chart B k).stepNorm hη j)

def fineCost :=
  ∑ j ∈ Ico u ((long L K C p u).sup (scale L K)), A.activeCost B C p u hη j

theorem split_bound (hc : 1 ≤ C) (hp : 0 < p)
    (hm : ∀ k ∈ long L K C p u, (A.chart B k).Regular hη u p C) :
    F.integralCost B ≤ A.shortCost B C p u + (A.badCost B C p u + A.fittedCost B C p u hη +
      A.principalCost B C p u hη + A.endCost B C p u hη + A.fineCost B C p u hη) := by
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  rw [A.total_eq B,split_lengths (L := L) C p u]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum fun k hk => (A.chart B k).integrated_split hη hc' hp (long_allowed hk)
    (hm k hk)).trans_eq ?_
  simp only [sum_add_distrib]
  rw [resolution_regroup (fun k j => (A.chart B k).testTotal ((A.chart B k).stepNorm hη j))
    hc' hp (long L K C p u) (scale L K) (fun _ hk => long_allowed hk)]
  rfl

end NilpotentActions.GradedModel.IncidenceFamily.Design
end

noncomputable section
open scoped Classical
namespace NilpotentActions.IncidenceRates

variable (r : IncidenceRates)

theorem log_comparison {X Q : ℝ} {A : ℕ} (hx : 2 ≤ X)
    (hl : Real.log Q ≤ ((A:ℝ)+1)*Real.log X) :
    1+Real.log Q ≤ ((Real.log 2)⁻¹+(A:ℝ)+1)*Real.log X := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
    rw [← div_eq_inv_mul,one_le_div ht]
    exact Real.log_le_log (by norm_num) hx
  linarith

theorem schedule :
    ∃ (D A : ℕ) (U : ℝ), 0 < U ∧
    ∀ {J θ : ℝ}, 1 ≤ J → 0 < θ → θ ≤ 1 →
    ∃ h : ℕ, 0 < h ∧ (2:ℝ)^h < 2*(2*J/θ)^A ∧
    ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
      r.charge (2*J/θ) (2^h) θ σ ≤ U*(θ*Real.log (2*J/θ)+(J/θ)^D * σ^r.omega) := by
  obtain ⟨A,_,_,K,hK,h⟩ := choose_resolution r.B r.hd
  let D := r.B + A*r.B
  let H := K*r.C
  let U := (r.C*(1+H)+H)*((Real.log 2)⁻¹+(A:ℝ)+1)
  let V := (4+r.C*(1+H))*(r.C*2^r.B*2^D)
  have hc := r.hc
  have hh : 0 < H := mul_pos hK hc
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : 0 < U := by unfold U; positivity
  have hv : 0 < V := by unfold V; positivity
  refine ⟨D,A,max U V,lt_max_of_lt_left hu,?_⟩
  intro J θ hJ ht ht'
  have hj := zero_lt_one.trans_le hJ
  let X := 2*J/θ
  have hx : 2 ≤ X := by unfold X; rw [le_div_iff₀ ht]; linarith
  have hx' : 1 ≤ X := by linarith
  have hx₀ := zero_lt_one.trans_le hx'
  obtain ⟨m,hm,hq,hq',_,hl,hb,_⟩ := h hJ ht ht'
  let Q := (2:ℝ)^m
  have hq₁ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have he := hb (r.P_nonneg hx₀.le) hc.le le_rfl
  refine ⟨m,hm,hq',?_⟩
  intro σ hσ hs
  refine (r.charge_bound hx' hq₁ ht ht' hσ hs hh.le he).trans ?_
  have hl' := log_comparison hx hl
  have hp : r.R X Q ≤ r.C*2^r.B*2^D*(J/θ)^D := by
    have hX : X = 2*(J/θ) := (mul_div_assoc _ _ _)
    rw [hX]
    refine r.poly_bound (by positivity) (zero_le_one.trans hq₁) ?_
    rw [← hX]
    exact hq'.le
  have hxlog := Real.log_nonneg hx'
  rw [mul_add (max U V)]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left U V)
      (mul_nonneg ht.le hxlog))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl' ht.le)
      (show 0 ≤ r.C*(1+H)+H by positivity)).trans_eq ?_
    unfold U
    ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right U V) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity))
      (show 0 ≤ 4+r.C*(1+H) by positivity)).trans_eq ?_
    unfold V
    ring

end NilpotentActions.IncidenceRates
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions

namespace GradedModel.IncidenceFamily

variable {d L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (F : M.IncidenceFamily L K)

/-- The parameter u determines the short levels. One value of η applies
on all long levels. The first three bounds control the short, exceptional
and fitted traces on their respective windows. -/
structure ChartBounds (B : ℕ) (r : IncidenceRates) (X V θ σ C₀ : ℝ) (hθ : 0 < θ) (u : ℕ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  A : F.Design I J
  C : ℕ
  p : ℕ
  hc : 1 ≤ C
  hp : 0 < p
  η : ℝ
  hη : 0 < η
  regular : ∀ k ∈ long L K C p u, (A.chart B k).Regular hη u p C
  short : A.shortCost B C p u ≤ ENNReal.ofReal (r.R X (2^u)*σ^(2/r.p)*V)
  exceptional : A.badCost B C p u ≤ ENNReal.ofReal (r.R X (2^u)*σ^(2/r.p)*V)
  fitted : A.fittedCost B C p u hη ≤ ENNReal.ofReal (r.R X (2^u)*σ*V)
  principal : F.PrincipalControl r X V θ σ C₀ u hθ (A.principalCost B C p u hη)
  E : ℝ
  U : ℝ
  W : ℝ
  he : 0 ≤ E
  hu : 0 ≤ U
  hw : 0 ≤ W
  loss : E*(p:ℝ)*resolutionConstant r.δ*(U+W) ≤ r.P X*V
  approx : ∀ k ∈ long L K C p u, (A.chart B k).Approximates C E r.δ p
  left : ∀ k ∈ long L K C p u, ∀ D, M.physicalWindowEnergy (F.P k) D ≤ U
  right : ∀ k ∈ long L K C p u, ∀ D, M.physicalWindowEnergy (F.S k) D ≤ W
  fine : FineControl r X V σ u (A.fineCost B C p u hη)

attribute [instance] ChartBounds.fi ChartBounds.fj

namespace ChartBounds

variable {F} {B u : ℕ} {r : IncidenceRates} {X V θ σ C₀ : ℝ} {hθ : 0 < θ}
  (G : F.ChartBounds B r X V θ σ C₀ hθ u)

theorem terminal_bound (hL : 2 ≤ L) (hB : 0 < B) :
    G.A.endCost B G.C G.p u G.hη ≤ ENNReal.ofReal (r.P X*((2:ℝ)^u)^(-r.δ)*V) := by
  have hc : (1:ℝ) ≤ G.C := by exact_mod_cast G.hc
  refine (M.resolution_terminal_sum hL G.hp hB hc G.he r.hd G.hη (long L K G.C G.p u)
    (fun _ hk => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))
    (fun _ hk => long_allowed hk) (G.A.chart B) G.approx G.hu G.hw G.left G.right).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_right_comm (r.P X)]
  exact mul_le_mul_of_nonneg_right G.loss (resolutionDecay_pos _ _).le

include G in
theorem integral_bound (hL : 2 ≤ L) (hB : 0 < B) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hs : 0 < σ) (hc : 0 ≤ C₀) (ht : θ ≤ 1) (hr : F.ResidualBounds θ C₀) :
    F.integralCost B ≤ ENNReal.ofReal (r.charge X (2^u) θ σ*V) := by
  have h₀ := G.A.split_bound B G.C G.p u G.hη G.hc G.hp G.regular
  have h₁ := G.principal.bound hx hv hs hc ht hr
  have h₂ := G.terminal_bound hL hB
  have h₃ := G.fine.bound hv
  refine h₀.trans ((add_le_add G.short (add_le_add (add_le_add (add_le_add
    (add_le_add G.exceptional G.fitted) h₁) h₂) h₃)).trans_eq ?_)
  have hr₀ := r.R_nonneg hx (show 0 ≤ (2:ℝ)^u by positivity)
  have hp := r.P_nonneg hx
  have hl : 0 ≤ Real.log ((2:ℝ)^u) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hm : 0 ≤ r.principal X (2^u) θ σ := by
    have := r.hc
    unfold IncidenceRates.principal
    positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold IncidenceRates.charge
  ring

end ChartBounds
end GradedModel.IncidenceFamily
end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace NilpotentActions.GradedModel.IncidenceFamily

variable {d B L K : ℕ} {M : GradedModel.{0} d} [M.ProductLaws] [M.AxisLaws]
  (F : M.IncidenceFamily L K)

/-- The factor in front of the incidence cost is the volume of the
fixed cube. It is independent of the length and the number of triples. -/
theorem origin_bound (hB : M.IsIncidenceRadius B) (hL : 2 ≤ L) :
    ENNReal.ofReal (∑ p ∈ F.R, ‖F.value p‖) ≤
      ENNReal.ofReal (M.incidenceCubeMass B) * F.integralCost B := by
  let := M.finiteIndex
  unfold integralCost
  rw [F.tests_sum,ENNReal.ofReal_sum_of_nonneg (fun p _ => norm_nonneg (F.value p)),mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hm := M.incidenceCubeMass_pos hB.1
  have ht := truncationScale_pos hL K p.1
  unfold value weight raw
  rw [M.origin_trace hB _ ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hm.le, ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
  simp only [ofReal_norm]
  exact enorm_integral_le_lintegral_enorm _

theorem abs_sum (hB : M.IsIncidenceRadius B) (hL : 2 ≤ L)
    {U : ℝ} (hu : 0 ≤ U) (h : F.integralCost B ≤ ENNReal.ofReal U) :
    (∑ p ∈ F.R, ‖F.value p‖) ≤ M.incidenceCubeMass B * U := by
  have hm := (M.incidenceCubeMass_pos hB.1).le
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm hu)).mp
  rw [ENNReal.ofReal_mul hm]
  exact (F.origin_bound hB hL).trans (mul_le_mul_of_nonneg_left h bot_le)

end NilpotentActions.GradedModel.IncidenceFamily
end

noncomputable section
open Finset MeasureTheory Matrix
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The losses in the short and exceptional charts are recorded before
inserting σ. The covering inequalities identify the weighted windows
for the exceptional and short levels with the charts in the family. -/
theorem short_chart_bound (r : IncidenceRates) {X V : ℝ}
    {L N B C₀ e u : ℕ} (hL : 2 ≤ L) (hB : 0 < B)
    {C K σ A D U : ℝ} (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    (hA : 0 ≤ A) (hD : 1 ≤ D) (hU : 0 ≤ U)
    (G : ∀ k, M.ShortLevel B (scale L N k))
    (h : ∀ k ∈ shortLevels L N (N+1) C₀ (2^u) e,
      (G k).Bounds r.p C K σ A D (U*D^M.homogeneousDimension))
    {I J : Type} {F : M.IncidenceFamily L N} (T : F.Design I J)
    (hcov : T.shortCost B C₀ e u ≤
      ∑ k ∈ shortLevels L N (N+1) C₀ (2^u) e, (G k).costIntegral)
    (hloss : (shortLevelCount C₀ (2^u) e:ℝ) *
        (2*(M.matrixBallConstant (M.gaugeConstant*(A+A))+U)) *
        (K*(C^2)^r.p⁻¹) * D^M.homogeneousDimension ≤ r.R X (2^u)*V) :
    T.shortCost B C₀ e u ≤ ENNReal.ofReal (r.R X (2^u)*σ^(2/r.p)*V) := by
  refine hcov.trans ((M.short_trace hL le_rfl hB C₀ (2^u) e r.hp hK hσ hA hD hU G h).trans
    (ENNReal.ofReal_le_ofReal ?_))
  unfold bandTraceFactor
  convert mul_le_mul_of_nonneg_right hloss
    (show 0 ≤ σ^(2/r.p) by positivity) using 1 <;> ring

set_option maxHeartbeats 1500000 in
theorem exceptional_chart_bound (r : IncidenceRates) {A c : ℝ} (hA : M.productTileRadius ≤ A) (hc : 0 < c) :
    ∃ B ≥ (0:ℝ), ∀ {L N D : ℕ} {P C K σ : ℝ} (hL : 2 ≤ L),
      scale L N 0 ≤ D → 0 ≤ K → 0 ≤ σ →
      ∀ (E : M.ExceptionalCharts A L N D P) (F G : M.EntryKernel),
      M.entrySupported (M.matrixBox D) F → (∀ q, ‖F q‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ q, ‖G q‖ ≤ 1) →
      let t (j : M.BandKey) := scale L N j.1
      let U (j : M.BandKey) := M.bandNeighborhood A (t j) (E.n j.1) j.2
      let L₁ (j : M.BandKey) := M.truncateLevels .P hL N F σ (j.1+1)
      let L₂ (j : M.BandKey) := M.truncateLevels .S hL N G σ (j.1+1)
      ∀ W : M.BandKey → (M.verticalIndices → ℝ) → M.BandTraceWindow,
      (∀ j ∈ E.J, ∀ ξ ∈ M.verticalOriginCube j.2.2,
        (W j ξ).Near (U j) (c*(t j:ℝ)^M.homogeneousDimension) ∧
        (W j ξ).Bounds (L₁ j) (L₂ j) r.p C K σ) →
      letI := M.finiteIndex
      letI : Fintype M.verticalIndices := Fintype.ofFinite _
      ∀ {I J : Type} {Z : M.IncidenceFamily L N} (T : Z.Design I J)
        {X V : ℝ} {b C₀ e u : ℕ},
      T.badCost b C₀ e u ≤ (∫⁻ ξ, ∑ j ∈ E.J.filter (fun j => j.2.2 = M.originCubeIndex ξ),
        ENNReal.ofReal ((t j:ℝ)^M.homogeneousDimension * (W j ξ).cost (L₁ j) (L₂ j))) →
      B*(P+1)*(K*(C^2)^r.p⁻¹)*(D:ℝ)^M.homogeneousDimension ≤ r.R X (2^u)*V →
      T.badCost b C₀ e u ≤ ENNReal.ofReal (r.R X (2^u)*σ^(2/r.p)*V) := by
  obtain ⟨B,hb,h⟩ := M.exceptional_trace hA hc r.hp
  refine ⟨B,hb,?_⟩
  intro L N D P C K σ hL hD hK hs E F G hf hf' hg hg' t U L₁ L₂ W hw
    I J Z T X V b C₀ e u hcov hloss
  refine hcov.trans ((h hL hD hK hs E F G hf hf' hg hg' W hw).trans
    (ENNReal.ofReal_le_ofReal ?_))
  unfold bandTraceFactor
  convert mul_le_mul_of_nonneg_right hloss
    (show 0 ≤ σ^(2/r.p) by positivity) using 1 <;> ring

set_option maxHeartbeats 1500000 in
theorem fitted_chart_bound (r₀ : IncidenceRates) {B : ℕ} (hB : M.IsIncidenceRadius B) (C₀ : ℕ) :
    letI := M.finiteIndex
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ {L : ℕ} (hL : 2 ≤ L), L₀ ≤ L → 2 ∣ L →
    ∃ C H : ℝ, 0 ≤ C ∧ 0 < H ∧
    ∀ {D K : ℕ}, scale L K 0 ≤ D →
    ∀ F G : M.EntryKernel, M.entrySupported (M.matrixBox D) F → (∀ x, ‖F x‖ ≤ 1) →
      M.entrySupported (M.matrixBox D) G → (∀ x, ‖G x‖ ≤ 1) →
    ∀ {σ η : ℝ}, 0 < σ → ∀ hη : 0 < η, ∀ (γ : Origins) (R : Finset Triple),
    (∀ p ∈ R, Allowed L K C₀ γ p) →
    ∀ {ι κ X Y : Type} [Fintype ι] [Fintype κ] [Fintype X] [Fintype Y] {N r Q : ℕ}
      (W : M.FitFamily B L K γ (Fin r × RetainedLabel ι Q) (Fin r × RetainedLabel κ Q))
      (A : M.LineFamily (Fin r × RetainedLabel ι Q) X N)
      (E : M.LineFamily (Fin r × RetainedLabel κ Q) Y N) {M₀ U V : ℝ},
      0 ≤ M₀ → 0 ≤ U → 0 ≤ V →
      A.Bounds B M₀ (U*M.bandVolume D) (V*M.bandVolume D) →
      E.Bounds B M₀ (U*M.bandVolume D) (V*M.bandVolume D) →
      A.Covers R (M.fitLeftCost W) → E.Covers R (M.fitRightCost W) →
      (∀ p ∈ R, Measurable (M.fitLeftCost W p)) →
    let P := M.gramTileKernel .P hL K F σ
    let S := M.gramTileKernel .S hL K G σ
    let n := r*(Q^(Fintype.card ι+1)+Q^(Fintype.card κ+1))
    let b := C*(n:ℝ)*(2*U+2*(U+2*M₀*V))
    ∀ {I J : Type} [Fintype I] [Fintype J] {Z : M.IncidenceFamily L K} (T : Z.Design I J)
      {X₀ V₀ : ℝ} {C₁ e u : ℕ},
    T.fittedCost B C₁ e u hη ≤ fittedTotal volume R (M.fitError W P S hη) →
    (2*Real.sqrt η)⁻¹*(b+2*H)*M.bandVolume D ≤ r₀.R X₀ (2^u)*V₀ →
    T.fittedCost B C₁ e u hη ≤ ENNReal.ofReal (r₀.R X₀ (2^u)*σ*V₀) := by
  let := M.finiteIndex
  obtain ⟨L₀,hl,h⟩ := M.fitted_trace hB C₀
  refine ⟨L₀,hl,?_⟩
  intro L hL h₀ hd
  obtain ⟨C,H,hc,hh,h⟩ := h hL h₀ hd
  refine ⟨C,H,hc,hh,?_⟩
  intro D K hD F G hf hf' hg hg' σ η hs hη γ R hr ι κ X Y _ _ _ _ N r Q W A E
    M₀ U V hm hu hv ha he hx hy hme P S n b I J _ _ Z T X₀ V₀ C₁ e u hcov hloss
  refine hcov.trans ((h hD F G hf hf' hg hg' hs hη γ R hr W A E hm hu hv ha he hx hy hme).trans
    (ENNReal.ofReal_le_ofReal ?_))
  change (2*Real.sqrt η)⁻¹*(b+2*H)*σ*M.bandVolume D ≤ _
  convert mul_le_mul_of_nonneg_right hloss hs.le using 1 <;> ring

end NilpotentActions.GradedModel
end

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace NilpotentActions.GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The chart estimates give the same incidence exponent on every level
and grid. The resolution is fixed once J₀ and θ are known. -/
theorem incidence_band (r : IncidenceRates) :
    0 < r.omega ∧ ∃ (D A : ℕ) (U : ℝ), 0 < U ∧
    ∀ {J θ : ℝ}, 1 ≤ J → ∀ hθ : 0 < θ, θ ≤ 1 →
    ∃ u : ℕ, 0 < u ∧ (2:ℝ)^u < 2*(2*J/θ)^A ∧
    ∀ {σ V C : ℝ}, 0 < σ → σ ≤ 1 → 0 ≤ V → 0 ≤ C →
    ∀ {L K B : ℕ}, 2 ≤ L → 0 < B → ∀ F : M.IncidenceFamily L K,
    F.ResidualBounds θ C → F.ChartBounds B r (2*J/θ) V θ σ C hθ u →
      F.integralCost B ≤ ENNReal.ofReal (U*(θ*Real.log (2*J/θ) + (J/θ)^D*σ^r.omega)*V) := by
  obtain ⟨D,A,U,hU,hs⟩ := r.schedule
  refine ⟨r.omega_pos,D,A,U,hU,?_⟩
  intro J θ hj ht ht'
  obtain ⟨u,hu,hq,h⟩ := hs hj ht ht'
  refine ⟨u,hu,hq,?_⟩
  intro σ V C hσ hσ' hv hc L K B hL hB F hr G
  have hj₀ := zero_lt_one.trans_le hj
  exact (G.integral_bound hL hB (by positivity) hv hσ hc ht' hr).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h hσ hσ') hv))

/-- The absolute sum of the trilinear forms follows from the window
integral. The constant here also includes the fixed cube mass. -/
theorem incidence_band_form {B : ℕ} (hB : M.IsIncidenceRadius B) (r : IncidenceRates) :
    ∃ (D : ℕ) (U : ℝ), 0 < U ∧
    ∀ {J θ σ V C : ℝ}, 1 ≤ J → ∀ hθ : 0 < θ, θ ≤ 1 →
    0 < σ → σ ≤ 1 → 0 ≤ V → 0 ≤ C →
    ∀ {L K : ℕ}, 2 ≤ L → ∀ F : M.IncidenceFamily L K,
    F.ResidualBounds θ C → (∀ u : ℕ, 0 < u →
      Nonempty (F.ChartBounds B r (2*J/θ) V θ σ C hθ u)) →
    (∑ p ∈ F.R, ‖F.value p‖) ≤ U*V*(θ*Real.log (2*J/θ)+(J/θ)^D*σ^r.omega) := by
  obtain ⟨_,D,A,U,hU,hs⟩ := M.incidence_band r
  have hm := M.incidenceCubeMass_pos hB.1
  refine ⟨D,M.incidenceCubeMass B*U,mul_pos hm hU,?_⟩
  intro J θ σ V C hj ht ht' hσ hσ' hv hc L K hL F hr G
  obtain ⟨u,hu,_,h⟩ := hs hj ht ht'
  have hj₀ := zero_lt_one.trans_le hj
  have hx : 1 ≤ 2*J/θ := by rw [le_div_iff₀ ht]; linarith
  have hl := Real.log_nonneg hx
  refine (F.abs_sum hB hL (by positivity) (h hσ hσ' hv hc hL hB.1 F hr (G u hu).some)).trans_eq ?_
  ring

end NilpotentActions.GradedModel
end
