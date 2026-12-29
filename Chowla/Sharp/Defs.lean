import Chowla.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Signed two-speed Bellman potential at b = 7/4. -/

noncomputable section
namespace Chowla.Sharp
open Real

def B (x y : ℝ) := if y ≤ x then x^2/2 + 3/4*y^2 else -x^2/2 + 7/4*y^2 + 2*x*y*log (x/y)
def Bx (x y : ℝ) := if y ≤ x then x else -x + 2*y*(log (x/y) + 1)
def By (x y : ℝ) := if y ≤ x then 3/2*y else 7/2*y + 2*x*(log (x/y) - 1)
def Bxx (x y : ℝ) := if y ≤ x then (1 : ℝ) else 2*y/x - 1
def Bxy (x y : ℝ) := if y ≤ x then (0 : ℝ) else 2*log (x/y)
def Byy (x y : ℝ) := if y ≤ x then (3/2 : ℝ) else 7/2 - 2*x/y

end Chowla.Sharp

