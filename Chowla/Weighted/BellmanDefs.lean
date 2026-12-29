import Chowla.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The signed two-speed Bellman function and its first two derivatives.
The quadratic branch extends over the entire half-plane y ≤ x, so the
second heat input need not be nonnegative. -/

noncomputable section
namespace Chowla.Weighted
open Real

def B (x y : ℝ) := if y ≤ x then x^2/2 + 3*y^2 else -x^2/2 + 4*y^2 + 2*x*y*log (x/y)
def Bx (x y : ℝ) := if y ≤ x then x else -x + 2*y*(log (x/y) + 1)
def By (x y : ℝ) := if y ≤ x then 6*y else 8*y + 2*x*(log (x/y) - 1)
def Bxx (x y : ℝ) := if y ≤ x then (1 : ℝ) else 2*y/x - 1
def Bxy (x y : ℝ) := if y ≤ x then (0 : ℝ) else 2*log (x/y)
def Byy (x y : ℝ) := if y ≤ x then (6 : ℝ) else 8 - 2*x/y

end Chowla.Weighted
