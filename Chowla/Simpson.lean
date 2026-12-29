import Chowla.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A Simpson upper bound for a decreasing exponential. -/
noncomputable section
namespace Chowla
open Real Set

private lemma from_zero (f g : ℝ → ℝ) (h : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0, h]
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f g h0
    (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
    (fun y _ => hd y)
  have hgc := hg c hc.1.le
  rw [e, h, sub_zero, sub_zero] at hgc
  simpa using (le_div_iff₀ h0).mp hgc

private lemma exp_aux (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (x-3)*exp (2*x) + 4*x*exp x + x+3 := by
  apply from_zero (fun y => (y-3)*exp (2*y) + 4*y*exp y + y+3)
    (fun y => (2*y-5)*exp (2*y) + 4*(y+1)*exp y + 1) _ _ _ x hx
  · norm_num
  · intro y
    convert ((((((hasDerivAt_id' y).sub_const 3).mul
      ((hasDerivAt_id' y).const_mul 2).exp).add
      (((hasDerivAt_id' y).const_mul 4).mul (Real.hasDerivAt_exp y))).add
      (hasDerivAt_id' y)).add_const 3) using 1 <;> first | rfl | ring
  · apply from_zero _
      (fun y => 4 * exp y * ((y-2)*exp y + y+2))
    · norm_num
    · intro y
      have e : exp (2*y) = exp y * exp y := by rw [two_mul, exp_add]
      convert ((((((hasDerivAt_id' y).const_mul 2).sub_const 5).mul
        ((hasDerivAt_id' y).const_mul 2).exp).add
        ((((hasDerivAt_id' y).add_const 1).const_mul 4).mul
        (Real.hasDerivAt_exp y))).add_const 1) using 1 <;> first | rfl | rw [e]; ring
    · intro y hy
      apply mul_nonneg (by positivity)
      apply from_zero (fun z => (z-2)*exp z + z+2) (fun z => (z-1)*exp z + 1) _ _ _ y hy
      · norm_num
      · intro z
        convert (((((hasDerivAt_id' z).sub_const 2).mul (Real.hasDerivAt_exp z)).add
          (hasDerivAt_id' z)).add_const 2) using 1 <;> first | rfl | ring
      · apply from_zero _ (fun z => z * exp z)
        · norm_num
        · intro z
          convert ((((hasDerivAt_id' z).sub_const 1).mul
            (Real.hasDerivAt_exp z)).add_const 1) using 1 <;> first | rfl | ring
        · intro z hz
          positivity

theorem simpson {y : ℝ} (hy : 0 ≤ y) :
    6 * (1 - Real.exp (-y)) ≤ y * (1 + 4 * Real.exp (-y/2) + Real.exp (-y)) := by
  have h := mul_nonneg (exp_aux (y/2) (by positivity)) (exp_pos (-y)).le
  rw [add_mul, add_mul, add_mul, mul_assoc, ← exp_add, mul_assoc, ← exp_add,
    show 2*(y/2) + -y = 0 by ring, show y/2 + -y = -y/2 by ring, exp_zero] at h
  linarith

end Chowla
