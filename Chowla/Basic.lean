import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

noncomputable section
namespace Chowla
open Real Finset
def avg (f : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..2 * π, f x) / (2 * π)
def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ := avg fun y => f (x - y) * g y

def heat (A : Finset ℕ) (K t x : ℝ) : ℝ :=
  K + ∑ a ∈ A, 2 * exp (-t * (a : ℝ)^2) * cos ((a : ℝ) * x)
def grad (A : Finset ℕ) (t x : ℝ) : ℝ :=
  ∑ a ∈ A, -(2 * exp (-t * (a : ℝ)^2) * (a : ℝ)) * sin ((a : ℝ) * x)
end Chowla
