import Chowla.Heat
import Chowla.Parametric
import Chowla.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A local form of the two-time diagonal estimate. The spatial derivative
integrates to zero on the circle, and the temporal derivative is kept
in the energy. The two square terms encode the curvature bound and
the tail estimate, respectively.
-/

noncomputable section
namespace Chowla.Diagonal
open Real Set

/-- Time component of the divergence. -/
def correction (t u X : ℝ) : ℝ := t^2 * X^4 / u^2 / 9

def correctionDt (t u X A Z : ℝ) : ℝ :=
  2/9 * t * X^4 / u^2 + 4/9 * t^2 * X^3 * Z / u^2 - 2/9 * t^2 * X^4 * A / u^3

/-- Space component of the divergence. -/
def flux (t u X A Z : ℝ) : ℝ :=
  46/81 * t * (X^3 / u) +
  2/9 * t^2 * (X^2 * Z / u + X^3 * A / u^2 - X^5 / u^3)

def fluxDx (t u X A Z D : ℝ) : ℝ :=
  46/81 * t * (3*X^2*A/u - X^4/u^2) +
  2/9 * t^2 * (X^2*D/u + 2*X*A*Z/u + 3*X^2*A^2/u^2 - 7*X^4*A/u^3 + 3*X^6/u^4)

/-- The remaining expression is diagonal in the Fourier variables. -/
def quad (t X Z R : ℝ) : ℝ :=
  607/486 * (X*X) + (22/81 * t) * (X*Z) + (2/27 * t^2) * (Z*Z) + (81/8/t) * (R*R)

def remainder (t u w A D : ℝ) : ℝ := w - u - 8/9 * t * A - 2/9 * t^2 * D

set_option maxHeartbeats 3000000 in
theorem local_estimate (t u w X A Z D : ℝ) (ht : 0 < t) (hu : 0 < u) :
    w * X^2 / u ≤ quad t X Z (remainder t u w A D) + fluxDx t u X A Z D
      - correctionDt t u X A Z := by
  have h₁ : 0 ≤ 2/3 * (t * (X*A/u - X^3/u^2 + Z/3) + 11/18 * X)^2 := by positivity
  have h₂ : 0 ≤ 2/81 * t * (X^2/u - 81/4 * (remainder t u w A D)/t)^2 := by positivity
  rw [← sub_nonneg]
  convert add_nonneg h₁ h₂ using 1 <;> first | rfl |
    (unfold quad fluxDx correctionDt remainder; field_simp; ring)

set_option maxHeartbeats 1000000 in
theorem correction_deriv {f g : ℝ → ℝ} {t a z : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g z t) (hp : 0 < f t) :
    HasDerivAt (fun s => correction s (f s) (g s)) (correctionDt t (f t) (g t) a z) t := by
  have d := ((((hasDerivAt_id' t).fun_pow 2).fun_mul (hg.fun_pow 4)).fun_div
    (hf.fun_pow 2) (by positivity)).div_const 9
  convert d using 1 <;> first | rfl | (unfold correctionDt; norm_num; field_simp)

set_option maxHeartbeats 2000000 in
theorem flux_deriv {f g a z : ℝ → ℝ} {x d : ℝ} (t : ℝ)
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g (a x) x)
    (ha : HasDerivAt a (z x) x) (hz : HasDerivAt z d x) (hp : 0 < f x) :
    HasDerivAt (fun y => flux t (f y) (g y) (a y) (z y))
      (fluxDx t (f x) (g x) (a x) (z x) d) x := by
  have d₁ := ((hg.fun_pow 3).fun_div hf hp.ne').const_mul (46/81*t)
  have d₂ := ((hg.fun_pow 2).fun_mul hz).fun_div hf hp.ne'
  have d₃ := ((hg.fun_pow 3).fun_mul ha).fun_div (hf.fun_pow 2) (by positivity)
  have d₄ := (hg.fun_pow 5).fun_div (hf.fun_pow 3) (by positivity)
  convert (d₁.add (((d₂.add d₃).sub d₄).const_mul (2/9*t^2))) using 1 <;>
    first | rfl | (unfold fluxDx; norm_num; field_simp; ring)

end Chowla.Diagonal

