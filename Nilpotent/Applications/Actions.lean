module

public import Nilpotent.Ergodic.Specializations
public import Nilpotent.Testing.ThreeBands

/-!
# From the chart estimates to the ergodic theorems

This module states the chart hypothesis used to deduce the testing theorem.
It also gives the passage to powers, affine iterates and virtually nilpotent
actions, and treats the lift obstruction and the circle example.
The hypothesis is discharged in `Nilpotent.Main`.
-/

@[expose] public section

noncomputable section
namespace NilpotentActions

/-- For each ratio, the incidence estimate is uniform in the number of levels
and all three grid origins. Its constants may depend on the graded model. -/
def ChartEstimate : Prop :=
  ∀ {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws] [M.BracketLaws],
    2 ≤ d → ∀ {L ℓ : ℕ}, 2 ≤ L → L = 2^ℓ → 2 ∣ L → M.RatioQuartic L →
    2 < (L:ℝ)^((d:ℝ)⁻¹) → ∀ C ≥ 1, ∀ A ≥ (1:ℝ), ∀ B ≥ (1:ℝ),
    ∀ E ≥ (0:ℝ), ∀ W ≥ (0:ℝ), M.ScheduledCharts L ℓ C A B E W

namespace ChartEstimate

/-- The testing estimate. The threshold for the dyadic exponent is chosen before
the offset bound, the number of levels and the test functions. -/
theorem testing (h : ChartEstimate) {d : ℕ} (M : GradedModel.{0} d)
    [M.ProductLaws] [M.AxisLaws] [M.BracketLaws] (hd : 2 ≤ d) : Testing M.geometry := by
  obtain ⟨a,_,_,_,ha⟩ := M.validRatios
  refine M.testing_of_scheduled_charts hd ⟨a,fun ℓ hℓ => ?_⟩
  obtain ⟨hr,_,_,hq⟩ := ha ℓ hℓ
  exact h M hd hr.large rfl hr.even hq (by simpa only [one_div] using hr.growth)

/-- The discrete jump bound. The universal action and the testing estimate use the same
integral Lyndon model in each enlarged class. -/
theorem discreteJumps (h : ChartEstimate) : DiscreteJumps.{u} :=
  WordAlgebra.discreteJumps_of_integralLyndon_testing fun d hd =>
    h.testing (WordAlgebra.integralLyndonModel (show 1 ≤ d by omega)) hd

theorem discreteLimit (h : ChartEstimate) : DiscreteLimit.{u} :=
  discreteLimit_of_discreteJumps h.discreteJumps

/-- The real-time jump bound. Real times are obtained by the common mesh argument. -/
theorem continuousJumps (h : ChartEstimate) : ContinuousJumps.{u} :=
  continuousJumps_of_discreteJumps h.discreteJumps

theorem continuousLimit (h : ChartEstimate) : ContinuousLimit.{u} :=
  continuousLimit_of_continuousJumps h.continuousJumps

end ChartEstimate
end NilpotentActions
end

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
namespace NilpotentActions

/-- The square skew product carries counting measure in the extra coordinate.
No probability measure on the extension is invariant. -/
theorem squareSkewExtension {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {T : Equiv.Perm Ω} (hT : Preserves μ T) :
    Preserves (μ.prod (Measure.count : Measure ℤ)) (squareSkew T) ∧
    (∀ (n : ℕ) (x : Ω) (k : ℤ), (squareSkew T^n) (x,k) = ((T^((n:ℤ)^2+2*k*n)) x,k+n)) ∧
    (∀ (n : ℕ) (x : Ω), (squareSkew T^n) (x,0) = ((T^(n^2)) x,(n:ℤ))) ∧
    (∀ ν : Measure (Ω × ℤ), IsProbabilityMeasure ν → ¬ MeasurePreserving (squareSkew T) ν ν) :=
  ⟨squareSkewPreserves hT,squareSkewPow T,squareSkewPow_zero_level T,
    fun ν h => @noSkewInvariantProbability Ω _ T ν h⟩

section Obstruction

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
  {α : ℝ} {U V : Equiv.Perm Y} {a b : Y → ℂ} {E : Set Y}

/-- The lift obstruction. The base point map need only be defined on E.
The two transformations are arbitrary invertible measure-preserving maps. -/
theorem liftObstruction (hα : Irrational α)
    (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V ν ν)
    (ha : Measurable a) (hb : Measurable b) (he : MeasurableSet E) (hp : 0 < ν E)
    (x₀ : E → UnitAddCircle) :
    ¬ (∀ᵐ y ∂ν.restrict E, ∀ hy : y ∈ E, ∀ n : ℕ, a ((U^n) y) * b ((V^n) y) =
      (circlePositiveTest ((circleRotation α^(n^2)) (x₀ ⟨y,hy⟩)) : ℂ)) := by
  intro h
  apply noProductLift hα hU hV ha hb hp.ne' (fun y => if hy : y ∈ E then x₀ ⟨y,hy⟩ else 0)
  filter_upwards [ae_restrict_mem he,h] with y hy hxy
  simpa only [dite_eq_left hy] using hxy hy

/-- Equality of all the initial averages would imply equality of every term. -/
theorem liftAverageObstruction (hα : Irrational α)
    (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V ν ν)
    (ha : Measurable a) (hb : Measurable b) (he : MeasurableSet E) (hp : 0 < ν E)
    (x₀ : E → UnitAddCircle) :
    ¬ (∀ᵐ y ∂ν.restrict E, ∀ hy : y ∈ E, ∀ N : ℕ, 0 < N →
      disc U V a b y N = squareOrbitAverage α (x₀ ⟨y,hy⟩) N) := by
  intro h
  apply liftObstruction hα hU hV ha hb he hp x₀
  filter_upwards [h] with y hy
  intro hye
  exact congrFun (eq_of_initial_means_eq _ _ (hy hye))

end Obstruction

universe u

/-- A common amplitude bound forces the measures to tend to zero even if
the probability space, transformations and orbit representations all vary with N. -/
theorem finiteLiftVanishing {α C : ℝ} (hα : Irrational α) (hC : 1 ≤ C)
    {Y : ℕ → Type u} [∀ N, MeasurableSpace (Y N)]
    (ν : ∀ N, Measure (Y N)) [∀ N, IsProbabilityMeasure (ν N)]
    (U V : ∀ N, Equiv.Perm (Y N)) (a b : ∀ N, Y N → ℂ) (E : ∀ N, Set (Y N))
    (x₀ : ∀ N, E N → UnitAddCircle)
    (hU : ∀ N, MeasurePreserving (U N) (ν N) (ν N))
    (hV : ∀ N, MeasurePreserving (V N) (ν N) (ν N))
    (ha : ∀ N, Measurable (a N)) (hb : ∀ N, Measurable (b N))
    (hA : ∀ N, ∀ᵐ y ∂ν N, ‖a N y‖ ≤ C) (hB : ∀ N, ∀ᵐ y ∂ν N, ‖b N y‖ ≤ C)
    (he : ∀ N, MeasurableSet (E N))
    (h : ∀ N, ∀ᵐ y ∂(ν N).restrict (E N), ∀ hy : y ∈ E N, ∀ n < N,
      a N ((U N ^ n) y) * b N ((V N ^ n) y) =
        (circlePositiveTest ((circleRotation α^(n^2)) (x₀ N ⟨y,hy⟩)) : ℂ)) :
    Tendsto (fun N => ν N (E N)) atTop (𝓝 0) := by
  have hu : Tendsto (fun N => (ν N (E N)).toReal) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N₀,hN₀⟩ := finiteLiftSmall.{u} hα hC hε
    refine ⟨N₀,fun N hN => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
    apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp
    apply hN₀ N hN (hU N) (hV N) (ha N) (hb N) (hA N) (hB N)
      (fun y => if hy : y ∈ E N then x₀ N ⟨y,hy⟩ else 0)
    filter_upwards [ae_restrict_mem (he N),h N] with y hy hxy
    simpa only [dite_eq_left hy] using hxy hy
  have hconv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
  simpa only [Function.comp_def,ENNReal.ofReal_zero,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hconv

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace NilpotentActions

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem circlePositiveTest_series (x : UnitAddCircle) :
    HasSum (fun k : ℤ => (circleFourierWeight k:ℂ) * fourier k x) (circlePositiveTest x : ℂ) := by
  have h := liftFourierProducts 0 0 (x,0,0)
  simp_rw [liftMode] at h
  simp only [show (0:ℕ)^2 = 0 by rfl,pow_zero,Equiv.Perm.one_apply] at h
  exact h

/-- The coefficients obtained by grouping the two exponential series
coincide with the Haar Fourier coefficients. -/
theorem circleFourierWeight_eq (n : ℤ) :
    fourierCoeff (fun x : UnitAddCircle => (circlePositiveTest x:ℂ)) n = (circleFourierWeight n:ℂ) := by
  let F (k : ℤ) (x : UnitAddCircle) := fourier (-n) x * ((circleFourierWeight k:ℂ) * fourier k x)
  have hmeas (k : ℤ) : AEStronglyMeasurable (F k) circleHaar :=
    ((fourier (-n)).continuous.mul (continuous_const.mul (fourier k).continuous)).aestronglyMeasurable
  have hnorm (k : ℤ) (x : UnitAddCircle) : ‖F k x‖ ≤ circleFourierWeight k := by
    unfold F
    rw [norm_mul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (circleFourierWeight_nonneg k),fourier_apply,fourier_apply,
      Circle.norm_coe,Circle.norm_coe,one_mul,mul_one]
  have hlim (x : UnitAddCircle) :
      HasSum (fun k => F k x) (fourier (-n) x * (circlePositiveTest x:ℂ)) :=
    (circlePositiveTest_series x).mul_left _
  have hsum := hasSum_integral_of_dominated_convergence
    (fun k (_ : UnitAddCircle) => circleFourierWeight k) hmeas
    (fun k => ae_of_all _ (hnorm k))
    (ae_of_all _ (fun _ => hasSum_circleFourierWeight.summable))
    (integrable_const _) (ae_of_all _ hlim)
  have hcoeff (k : ℤ) : (∫ x, F k x ∂circleHaar) =
      (circleFourierWeight k:ℂ) * (Pi.single k 1 : ℤ → ℂ) n := by
    change fourierCoeff (fun x : UnitAddCircle => (circleFourierWeight k:ℂ)*fourier k x) n = _
    rw [fourierCoeff.const_mul,fourierCoeff_fourier]
  refine hsum.tsum_eq.symm.trans ?_
  simp_rw [hcoeff]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [hk.symm]

/-- The tail bound holds uniformly in the rotation, all initial points and every time. -/
theorem liftFourierUniform {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (α : ℝ) (n : ℕ) (p : CircleTriple),
      ‖(circlePositiveTest ((circleRotation α^(n^2)) p.1) : ℂ) -
        ∑ k ∈ Icc (-(m:ℤ)) (m:ℤ), (circleFourierWeight k:ℂ) *
          (liftModeA k ((torusSkewU α^n) p) * liftModeB k ((torusSkewV^n) p))‖ < ε := by
  have h := hasSum_circleFourierWeight
  obtain ⟨s,hs⟩ := eventually_atTop.mp (h.eventually (Metric.ball_mem_nhds _ hε))
  refine ⟨s.sup Int.natAbs,?_⟩
  intro m hm α n p
  let I := Icc (-(m:ℤ)) (m:ℤ)
  have hi : s ⊆ I := by
    intro k hk
    have hu := (le_sup (f := Int.natAbs) hk).trans hm
    exact mem_Icc.mpr (by omega)
  have he := hs I hi
  change dist (∑ k ∈ I, circleFourierWeight k) (Real.exp 1) < ε at he
  rw [← h.tsum_eq,← h.summable.sum_add_tsum_subtype_compl I,Real.dist_eq,
    ← neg_sub,add_sub_cancel_left,abs_neg] at he
  exact (liftFourierProducts_tail α n p I).trans_lt ((le_abs_self _).trans_lt he)

end NilpotentActions
end

noncomputable section
open Finset MeasureTheory
namespace NilpotentActions

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Each orbit value is an absolutely convergent series of products on the three-torus.
Its absolute sum is exp(1), independently of the time and the point. -/
theorem liftedFourierExpansion (α : ℝ) (n : ℕ) (p : CircleTriple) :
    let f := fun x : UnitAddCircle => (circlePositiveTest x:ℂ)
    let b := fun k => fourierCoeff f k *
      (liftModeA k ((torusSkewU α^n) p) * liftModeB k ((torusSkewV^n) p))
    HasSum b (f ((circleRotation α^(n^2)) p.1)) ∧ HasSum (fun k => ‖b k‖) (Real.exp 1) := by
  intro f b
  have hh (k) : fourierCoeff f k = (circleFourierWeight k:ℂ) := circleFourierWeight_eq k
  have hn (k) : ‖b k‖ = circleFourierWeight k := by
    unfold b
    rw [hh,norm_mul,norm_mul,norm_liftModeA,norm_liftModeB,mul_one,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (circleFourierWeight_nonneg k)]
  constructor
  · unfold b
    simp_rw [hh]
    exact liftFourierProducts α n p
  · simp_rw [hn]
    exact hasSum_circleFourierWeight

theorem squareOrbitAverage_fourier (α : ℝ) (N : ℕ) (p : CircleTriple) :
    HasSum (fun k : ℤ => fourierCoeff (fun x : UnitAddCircle => (circlePositiveTest x:ℂ)) k *
      disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p N)
      (squareOrbitAverage α p.1 N) := by
  let f := fun x : UnitAddCircle => (circlePositiveTest x:ℂ)
  let b (n : ℕ) (k : ℤ) := fourierCoeff f k *
    (liftModeA k ((torusSkewU α^n) p) * liftModeB k ((torusSkewV^n) p))
  have h := hasSum_sum (s := range N) (f := b)
    (a := fun n => f ((circleRotation α^(n^2)) p.1)) (fun n _ => (liftedFourierExpansion α n p).1)
  convert h.mul_left (N:ℂ)⁻¹ using 1
  funext k
  simp only [disc,b,mul_sum,f]
  exact sum_congr rfl fun n _ => by ring
  rfl

end NilpotentActions
end

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ENNReal
namespace NilpotentActions

universe u v

def AffineJumps : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C > 0, ∀ {Γ : Type v} [Group Γ]
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Γ →* Equiv.Perm Ω), (∀ a, Preserves μ (ρ a)) →
    ∀ {a b c e : Γ}, ClassLE d {b,e} → ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G →
      JumpBound μ (fun x (N : ℕ) => (N : ℂ)⁻¹ * ∑ n ∈ range N,
        F (ρ (a * b^n) x) * G (ρ (c * e^n) x)) C δ

def AffineLimit : Prop :=
  ∀ {Γ : Type v} [Group Γ] {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ρ : Γ →* Equiv.Perm Ω), (∀ a, Preserves μ (ρ a)) →
    ∀ {d : ℕ} {a b c e : Γ}, ClassLE d {b,e} →
    ∀ {p q : ℝ≥0∞}, Admissible p q → ∀ {F G : Ω → ℂ}, MemLp F p μ → MemLp G q μ →
      ConvergesAE μ (fun x (N : ℕ) => (N : ℂ)⁻¹ * ∑ n ∈ range N,
        F (ρ (a * b^n) x) * G (ρ (c * e^n) x))

/-- The shifts are arbitrary. Only the subgroup generated by the slopes
enters the class bound. -/
theorem ChartEstimate.affine (h : ChartEstimate) : AffineJumps.{u,v} ∧ AffineLimit.{u,v} := by
  constructor
  · intro d δ hδ
    exact affine_discrete_jumps h.discreteJumps d hδ
  · intro Γ _ Ω _ μ _ ρ hρ d a b c e hd p q hpq F G hF hG
    exact affine_discrete_limit h.discreteLimit ρ hρ hd hpq hF hG

def FromOneJumps : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C > 0, ∀ (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U V : Equiv.Perm Ω),
    Preserves μ U → Preserves μ V → ClassLE d {U,V} →
    ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (discFromOne U V F G) C δ

def FromOneLimit : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {U V : Equiv.Perm Ω}, Preserves μ U → Preserves μ V → ClassLE d {U,V} →
    ∀ {p q : ℝ≥0∞}, Admissible p q → ∀ {F G : Ω → ℂ}, MemLp F p μ → MemLp G q μ →
      ConvergesAE μ (discFromOne U V F G)

theorem ChartEstimate.fromOne (h : ChartEstimate) : FromOneJumps.{u} ∧ FromOneLimit.{u} := by
  constructor
  · exact fun d _ hδ => discreteFromOne_jumps h.discreteJumps d hδ
  · intro Ω _ μ _ d U V hU hV hd p q hpq F G hF hG
    exact discreteFromOne_limit h.discreteLimit hU hV hd hpq hF hG

def SampledJumps : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C > 0, ∀ (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T S : Flow μ),
    ClassLE d (Set.range T.act ∪ Set.range S.act) →
    ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G →
      JumpBound μ (fun x (n : ℕ) => (n : ℂ)⁻¹ * ∑ i ∈ range n, F (T.act i x) * G (S.act i x)) C δ

def SampledLimit : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (T S : Flow μ), ClassLE d (Set.range T.act ∪ Set.range S.act) →
    ∀ {p q : ℝ≥0∞}, Admissible p q → ∀ {F G : Ω → ℂ}, MemLp F p μ → MemLp G q μ →
      ConvergesAE μ (fun x (n : ℕ) => (n : ℂ)⁻¹ * ∑ i ∈ range n, F (T.act i x) * G (S.act i x))

theorem ChartEstimate.sampled (h : ChartEstimate) : SampledJumps.{u} ∧ SampledLimit.{u} := by
  constructor
  · exact fun d _ hδ => integer_samples_jumps h.discreteJumps d hδ
  · intro Ω _ μ _ d T S hd p q hpq F G hF hG
    exact integer_samples_limit h.discreteLimit T S hd hpq hF hG

/-- The circle example has class at most one, but integer samples and real
time averages have distinct limits at every point. -/
theorem circle_limits_differ :
    ClassLE 1 (Set.range circleFlow.act ∪ Set.range identityCircleFlow.act) ∧
    ∀ x : CircleState,
      Tendsto (disc (circleFlow.act 1) (identityCircleFlow.act 1) circleObservable
        (fun _ => 1) x) atTop (𝓝 (circleObservable x)) ∧
      Tendsto (cont circleFlow identityCircleFlow circleObservable (fun _ => 1) x)
        atTop (𝓝 0) ∧ circleObservable x ≠ 0 := by
  constructor
  · rw [ClassLE,show (1 : ℕ) = 0+1 by rfl,Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero,Subgroup.commutator_self_eq_bot_iff]
    apply Subgroup.isMulCommutative_closure
    rintro _ (⟨s,rfl⟩ | ⟨s,rfl⟩) _ (⟨t,rfl⟩ | ⟨t,rfl⟩) _
    · exact (circleFlow.add s t).symm.trans
        ((congrArg circleFlow.act (add_comm s t)).trans (circleFlow.add t s))
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  · intro x
    refine ⟨tendsto_const_nhds.congr' ?_,circle_continuous_tendsto x,?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (circle_discrete_constant x hn).symm
    · have hn : ‖circleObservable x‖ = 1 := by
        rw [circleObservable, fourier_one, Circle.norm_coe]
      exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)

def PowerJumps : Prop :=
  ∀ (d r : ℕ), 0 < r → ∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U V : Equiv.Perm Ω),
    Preserves μ U → Preserves μ V → ClassLE d {U^r,V^r} →
    ∀ F G : Ω → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (disc U V F G) C δ

def PowerLimit : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Equiv.Perm Ω}, Preserves μ U → Preserves μ V →
    ∀ {r d : ℕ}, 0 < r → ClassLE d {U^r,V^r} →
    ∀ {p q : ℝ≥0∞}, Admissible p q → ∀ {F G : Ω → ℂ}, MemLp F p μ → MemLp G q μ →
      ConvergesAE μ (disc U V F G)

/-- Powers of the two transformations. The jump constant may depend on the common exponent. -/
theorem ChartEstimate.powers (h : ChartEstimate) : PowerJumps.{u} ∧ PowerLimit.{u} := by
  constructor
  · exact fun d r hr _ hδ => jumpBound_of_pair_powers h.discreteJumps d r hr hδ
  · intro Ω _ μ _ U V hU hV r d hr hd p q hpq F G hF hG
    exact discreteLimit_of_pair_powers h.discreteLimit hU hV hr hd hpq hF hG

def VirtuallyNilpotentLimit : Prop :=
  ∀ {Γ : Type v} [Group Γ] {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ρ : Γ →* Equiv.Perm Ω), (∀ g, Preserves μ (ρ g)) →
    ∀ (H : Subgroup Γ) [H.FiniteIndex] {d : ℕ}, H.lowerCentralSeries d = ⊥ →
    ∀ (a b : Γ) {p q : ℝ≥0∞}, Admissible p q → ∀ {F G : Ω → ℂ}, MemLp F p μ → MemLp G q μ →
      ConvergesAE μ (disc (ρ a) (ρ b) F G)

theorem ChartEstimate.virtuallyNilpotent (h : ChartEstimate) : VirtuallyNilpotentLimit.{u,v} := by
  intro Γ _ Ω _ μ _ ρ hρ H _ d hH a b p q hpq F G hF hG
  exact virtually_nilpotent_discrete_limit h.discreteLimit ρ hρ H hH a b hpq hF hG

/-- Each Fourier mode has the same jump bound. For the square averages the
conclusion concerns the circle observable from the lift obstruction. -/
def LiftedModes : Prop :=
  (∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ (α : ℝ) (k : ℤ), JumpBound circleTripleHaar
    (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k)) C δ) ∧
  (∀ α : ℝ, ∀ᵐ p ∂circleTripleHaar, ∀ k : ℤ, ∃ z : ℂ,
    Tendsto (disc (torusSkewU α) torusSkewV (liftModeA k) (liftModeB k) p) atTop (𝓝 z)) ∧
  (∀ α : ℝ, Irrational α → ConvergesAE circleHaar (squareOrbitAverage α))

theorem ChartEstimate.liftedModes (h : ChartEstimate) : LiftedModes :=
  liftModeLimits h.discreteJumps h.discreteLimit

end NilpotentActions
end

noncomputable section
open MeasureTheory Set
open scoped Convolution
namespace NilpotentActions

/-- The spline approximation. One compactly supported approximation gives the convolution
identity at every positive real scale. For each adjacent pair of dilations
the same primitive works for every scale. -/
theorem splineApproximation (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (W : ℕ) (f : ℝ → ℝ), 0 < W ∧ Continuous f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ici (0 : ℝ) ∧ (∫ x, f x) = 1 ∧ (∫ x, ‖f x - normalizedBox W x‖) ≤ η ∧
      ∀ m : ℕ, 1 ≤ m → ∃ ρ : ℝ → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧
      ∀ t : ℝ, 0 < t →
        dilationDensity (((m+1 : ℕ) : ℝ)*t) f - dilationDensity ((m : ℝ)*t) f =
          dilationDensity t (splineSign d) ⋆ dilationDensity t ρ := by
  obtain ⟨W,B,f,L,hW,hf,hi,hc,hs,hmass,herr,hmom⟩ := exists_moment_kernel d hη
  have hs' : Function.support f ⊆ Icc (0 : ℝ) B :=
    fun x hx => by_contra fun hn => hx (hs x hn)
  have hsub : tsupport f ⊆ Icc (0 : ℝ) B := closure_minimal hs' isClosed_Icc
  refine ⟨W,f,hW,hc,isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hsub,
    fun _ hx => (hsub hx).1,hmass,herr,?_⟩
  intro m hm
  obtain ⟨hcont,hcomp⟩ := splineDifference_primitive_continuous_compact d hm L hf hi hs hmom
  let q := (∫ t, boxSpline d t)⁻¹
  refine ⟨splinePrimitive d m L,continuous_const.mul hcont,?_,fun _ ht => splineDifferences d hm ht L hf⟩
  exact hcomp.mul_left (f := fun _ => q)

namespace GradedModel

variable {d : ℕ} (M : GradedModel.{0} d) [M.ProductLaws] [M.AxisLaws]

/-- The incidence contribution from two successive lists in the dyadic
schedule. Its constants precede the number of spatial levels, grid origins,
initial empty segment and choice of lists. -/
def ScheduledBand (L ℓ C : ℕ) (A B E : ℝ) : Prop :=
  ∃ b : ℕ, ∃ ω > (0:ℝ), ∃ U > (0:ℝ),
  ∀ {K N m l₀ : ℕ} {J : ℝ}, 0 < m → 1 ≤ J → scale L K 0 ≤ N →
  ∀ D : M.IncidenceGrid L K, PlaneAllowed D.γ L K C D.q → M.FullSupport D →
    M.entrySupported (M.matrixBox N) D.P → (∀ p, ‖D.P p‖ ≤ 1) →
    M.entrySupported (M.matrixBox N) D.S → (∀ p, ‖D.S p‖ ≤ 1) →
    M.BoxTest K N J D.H → ∀ T : M.ScheduledLists L ℓ K N m l₀ A B E J D.H,
    (∀ i, D.C i = (T.W i).C) → ∀ n,
    let θ := thresholdSchedule m l₀ (n+1)
    D.cost n ≤ if n+1 ≤ l₀ then 0 else
      U*M.bandVolume N*(θ*Real.log (2*J/θ)+(J/θ)^b*(maskBand n)^ω)

set_option maxHeartbeats 1200000 in
theorem scheduledBand_of_charts [M.BracketLaws] {L ℓ C : ℕ} {A B E : ℝ}
    (hl : L = 2^ℓ) (hA : 0 ≤ A) (h : ∀ W ≥ (0:ℝ), M.ScheduledCharts L ℓ C A B E W) :
    M.ScheduledBand L ℓ C A B E := by
  obtain ⟨W,hw,hr⟩ := M.incidence_residuals
  obtain ⟨R,hR,r,hc⟩ := h W hw
  obtain ⟨b,U,hU,hi⟩ := M.incidence_band_form hR r
  refine ⟨b,r.omega,r.omega_pos,U,hU,?_⟩
  intro K N m l₀ J hm hj hN D hq hv hp hp' hs hs' ht T hT n θ
  split
  next hn =>
    have hinit (i) (hii : i ≤ l₀) (k) (_ : k ≤ K) : D.C i (k+1) = 0 := by
      rw [hT i,T.zero i hii]
      rfl
    exact (D.initial hinit hn).le
  next hn =>
    obtain ⟨D',hc',hh',hcost,hcharts⟩ := hc hm hj hN D hq hv hp hp' hs hs' ht T hT
    have he := hr (l₀ := l₀) (n := n) hl hm hA D' (fun i _ k hk => by
      rw [IncidenceGrid.residual,hc',hh',hT i]
      exact (T.first i).residual k hk)
    have hvol : 0 ≤ M.bandVolume N :=
      mul_nonneg (M.matrixBallConstant_nonneg M.productTileRadius_nonneg) (by positivity)
    rw [← hcost n]
    exact hi hj (incidence_schedule_pos m l₀ (n+1)) (incidence_schedule_le _ _ _)
      (maskBand_pos n) (maskBand_le_one n) hvol (mul_nonneg hw hA) D'.hL (D'.family n) he
      (hcharts n (by omega))

end GradedModel

/-- The incidence estimate for the list differences used by the summation. The scale
threshold depends on the graded model alone. -/
theorem ChartEstimate.incidenceBands (h : ChartEstimate) {d : ℕ} (M : GradedModel.{0} d)
    [M.ProductLaws] [M.AxisLaws] [M.BracketLaws] (hd : 2 ≤ d) :
    ∃ n₀ : ℕ, ∀ ℓ ≥ n₀, ∀ C ≥ 1, ∀ A ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ E ≥ (0:ℝ),
      M.ScheduledBand (2^ℓ) ℓ C A B E := by
  obtain ⟨a,_,_,_,ha⟩ := M.validRatios
  refine ⟨a,?_⟩
  intro ℓ hℓ C hC A hA B hB E hE
  obtain ⟨hr,_,_,hq⟩ := ha ℓ hℓ
  exact M.scheduledBand_of_charts rfl (zero_le_one.trans hA)
    (h M hd hr.large rfl hr.even hq (by simpa only [one_div] using hr.growth)
      C hC A hA B hB E hE)

end NilpotentActions
end
