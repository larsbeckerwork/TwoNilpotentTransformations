module

public import Nilpotent.Applications.Actions
public import Nilpotent.Testing.IncidenceEstimate

/-!
# Pointwise convergence and uniform jump bounds

The chart estimates for the adjacent test approximations give the testing estimate.
The reductions in `Nilpotent.Applications.Actions` then give the main theorems
and their specializations. The four main results have no chart or testing
hypotheses.
-/

@[expose] public section

noncomputable section
namespace NilpotentActions

universe u v

/-- The fine scales and the scheduled lists use the same grid and the same
accuracy parameters. -/
theorem chartEstimate : ChartEstimate := by
  intro d M _ _ _ hd L ℓ hL hl he hq hr C _ A _ B hB E hE W _
  have hb : 0 ≤ B := zero_le_one.trans hB
  refine M.scheduledCharts_of_fine (by omega) hL hl he hq hr C hb hE A W ?_
  intro b H h F D hD
  exact M.grid_fine_supply hL hl he C hb hE H h F D hD

/-- The testing estimate, for both fixed and varying tests. -/
theorem GradedModel.testing {d : ℕ} (M : GradedModel.{0} d)
    [M.ProductLaws] [M.AxisLaws] [M.BracketLaws] (hd : 2 ≤ d) : Testing M.geometry :=
  chartEstimate.testing M hd

/-- The discrete jump estimate. -/
theorem discreteJumps : DiscreteJumps.{u} := chartEstimate.discreteJumps

/-- Discrete convergence over the full admissible exponent range. -/
theorem discreteLimit : DiscreteLimit.{u} := chartEstimate.discreteLimit

/-- The real time jump estimate. -/
theorem continuousJumps : ContinuousJumps.{u} := chartEstimate.continuousJumps

/-- Convergence as the real averaging time tends to infinity. -/
theorem continuousLimit : ContinuousLimit.{u} := chartEstimate.continuousLimit

theorem affine : AffineJumps.{u,v} ∧ AffineLimit.{u,v} := chartEstimate.affine

theorem fromOne : FromOneJumps.{u} ∧ FromOneLimit.{u} := chartEstimate.fromOne

theorem sampled : SampledJumps.{u} ∧ SampledLimit.{u} := chartEstimate.sampled

/-- Powers of the two transformations, with the exponent fixed before the jump constant. -/
theorem powers : PowerJumps.{u} ∧ PowerLimit.{u} := chartEstimate.powers

theorem virtuallyNilpotent : VirtuallyNilpotentLimit.{u,v} := chartEstimate.virtuallyNilpotent

/-- The incidence estimate for the actual dyadic list changes, with constants uniform in the
number of levels and in the three grid origins. -/
theorem GradedModel.incidenceBands {d : ℕ} (M : GradedModel.{0} d)
    [M.ProductLaws] [M.AxisLaws] [M.BracketLaws] (hd : 2 ≤ d) :
    ∃ n₀ : ℕ, ∀ ℓ ≥ n₀, ∀ C ≥ 1, ∀ A ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ E ≥ (0:ℝ),
      M.ScheduledBand (2^ℓ) ℓ C A B E :=
  chartEstimate.incidenceBands M hd

theorem liftedModes : LiftedModes := chartEstimate.liftedModes

end NilpotentActions
end
