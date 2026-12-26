import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimization over nonpositive correlations

The product uses ordered pairs. Each diagonal contributes one for a
zero-diagonal target, by the convention for zeroth powers.
-/

noncomputable section
namespace GaussianLoops
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Correlation matrices with prescribed zeros and nonpositive off-diagonal entries. -/
def feasible (W : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {K | K.PosSemidef ∧ (∀ i, K i i = 1) ∧ (∀ i j, i ≠ j → K i j ≤ 0) ∧
    (∀ i j, i ≠ j → W i j = 0 → K i j = 0)}

/-- Determinant times the weighted product of coupling strengths. -/
def objective (W K : Matrix ι ι ℝ) : ℝ :=
  K.det * ∏ i, ∏ j, (-K i j) ^ W i j

end GaussianLoops
end
