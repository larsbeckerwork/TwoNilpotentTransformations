module

public import Nilpotent

/-!
# Pointwise convergence and jump bounds

Each theorem below applies the corresponding theorem of `NilpotentActions`.
The explicit quantifiers display the dependence of the jump bound on the
nilpotency class and the jump size.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NilpotentActions

universe u

/-- Theorem 1. The discrete jump bound is uniform in the system and inputs. -/
theorem discrete_jump_bound :
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
      ∀ F G : X → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (disc U V F G) C δ :=
  discreteJumps.{u}

/-- Theorem 1. The integer averages converge almost everywhere. -/
theorem discrete_convergence :
  ∀ (d : ℕ) (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U V : Equiv.Perm X), Preserves μ U → Preserves μ V → ClassLE d {U,V} →
    ∀ (p q : ℝ≥0∞), Admissible p q → ∀ F G : X → ℂ, MemLp F p μ → MemLp G q μ →
    ConvergesAE μ (disc U V F G) :=
  discreteLimit.{u}

/-- Theorem 2. The real-time jump bound is uniform in the system and inputs. -/
theorem continuous_jump_bound :
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T S : Flow μ), ClassLE d (Set.range T.act ∪ Set.range S.act) →
      ∀ F G : X → ℂ, UnitInput μ F → UnitInput μ G → JumpBound μ (cont T S F G) C δ :=
  continuousJumps.{u}

/-- Theorem 2. The averages converge almost everywhere over all positive real times. -/
theorem continuous_convergence :
  ∀ (d : ℕ) (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T S : Flow μ), ClassLE d (Set.range T.act ∪ Set.range S.act) →
    ∀ (p q : ℝ≥0∞), Admissible p q → ∀ F G : X → ℂ, MemLp F p μ → MemLp G q μ →
    ConvergesAE μ (cont T S F G) :=
  continuousLimit.{u}

end NilpotentActions
