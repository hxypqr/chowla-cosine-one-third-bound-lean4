import Chowla.Simpson
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The two-time heat estimate can be proved with one elementary majorant for
each Fourier coefficient. The primitive below integrates that majorant
exactly, so there is no interchange with an infinite time integral.
-/
noncomputable section
namespace Chowla.Diagonal
open Real Set Filter

/-- A nonnegative upper bound for the remaining energy of one mode. -/
def mode (y : ℝ) : ℝ :=
  (y^3/4 - 343/216 * y^2 + 2933/648 * y - 40969/7776
  + 27/10 * exp (-y/2) + (11/2 - 3/2 * y) * exp (-y)
  - 27/14 * exp (-y) * exp (-y/2) - 27/64 * exp (-y)^2) * exp (-y)^2

def cost (y : ℝ) : ℝ :=
  (y^3/2 - 106/27 * y^2 + 1981/162 * y - 58567/3888
  + 27/4 * exp (-y/2) + (18 - 9/2 * y) * exp (-y)
  - 27/4 * exp (-y) * exp (-y/2) - 27/16 * exp (-y)^2) * exp (-y)^2

theorem mode_zero : mode 0 = 316199/544320 := by norm_num [mode]

set_option maxHeartbeats 1000000 in
theorem mode_deriv (y : ℝ) : HasDerivAt mode (-cost y) y := by
  have h := hasDerivAt_id' y
  have e := h.neg.exp
  have r := (h.neg.div_const 2).exp
  have p := (((((h.fun_pow 3).div_const 4).sub ((h.fun_pow 2).const_mul (343/216))).add
    (h.const_mul (2933/648))).sub_const (40969/7776))
  have q := ((((p.add (r.const_mul (27/10))).add
    (((h.const_mul (3/2)).const_sub (11/2)).fun_mul e)).sub
    ((e.const_mul (27/14)).fun_mul r)).sub ((e.fun_pow 2).const_mul (27/64)))
  convert (q.fun_mul (e.fun_pow 2)) using 1 <;> first | rfl | unfold cost; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring

theorem mode_limit : Tendsto mode atTop (nhds 0) := by
  have e : Tendsto (fun y : ℝ => exp (-y)) atTop (nhds 0) := 
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have r : Tendsto (fun y : ℝ => exp (-y/2)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0:ℝ) < 2))
  have p := tendsto_pow_mul_exp_neg_atTop_nhds_zero
  have y1 : Tendsto (fun y : ℝ => y * exp (-y)) atTop (nhds 0) := by simpa using p 1
  have hp := ((((((p 3).div_const (4:ℝ)).sub ((p 2).const_mul (343/216:ℝ))).add
    (y1.const_mul (2933/648:ℝ))).sub (e.const_mul (40969/7776:ℝ))))
  have hq := (((((r.const_mul (27/10:ℝ)).add
    ((e.const_mul (11/2:ℝ)).sub (y1.const_mul (3/2:ℝ)))).sub
    ((e.const_mul (27/14:ℝ)).mul r)).sub ((e.pow 2).const_mul (27/64:ℝ))))
  convert ((hp.mul e).add (hq.mul (e.pow 2))) using 1
  · funext y
    unfold mode
    ring
  · norm_num

/-- The two orthogonal time modes removed from the residual. -/
def residual (y : ℝ) : ℝ := exp (-y) - 1 + 8/9 * y - 2/9 * y^2

set_option maxHeartbeats 1000000 in
theorem cost_bound {y : ℝ} (hy : 0 < y) :
    (607/486 - 22/81 * y + 2/27 * y^2 + (81/8 / y) * (residual y)^2) * exp (-y)^2
    ≤ cost y := by
  have he : 0 ≤ 1 - exp (-y) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h := mul_le_mul_of_nonneg_right (simpson hy.le) he
  unfold cost residual
  rw [← sub_nonneg]
  convert mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 27/16 * exp (-y)^2 / y by positivity)
    using 1 <;> first | rfl | (field_simp; ring)

theorem cost_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ cost y := by
  have q : 0 ≤ 607/486 - 22/81 * y + 2/27 * y^2 := by
    nlinarith [sq_nonneg (y - 11/6)]
  apply le_trans _ (cost_bound hy)
  exact mul_nonneg (add_nonneg q (by positivity)) (sq_nonneg _)

theorem mode_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ mode y := by
  have hc : Continuous mode := continuous_iff_continuousAt.mpr fun x => (mode_deriv x).continuousAt
  have ha : AntitoneOn mode (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => -cost u)
      (convex_Ici _) hc.continuousOn (fun x _ => (mode_deriv _).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    exact neg_nonpos.mpr (cost_nonneg hx)
  apply le_of_tendsto mode_limit
  exact eventually_atTop.2 ⟨y, fun z hz => ha hy (le_trans hy hz) hz⟩

end Chowla.Diagonal

