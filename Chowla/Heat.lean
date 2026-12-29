import Chowla.Basic

/-! Explicit solutions of the heat equation on the circle, in radians. -/

noncomputable section
namespace Chowla
open Real Finset

def lap (A : Finset ℕ) (t x : ℝ) : ℝ :=
  ∑ a ∈ A, -(2 * exp (-t * (a : ℝ)^2) * (a : ℝ)^2) * cos ((a : ℝ) * x)

def third (A : Finset ℕ) (t x : ℝ) : ℝ :=
  ∑ a ∈ A, (2 * exp (-t * (a : ℝ)^2) * (a : ℝ)^3) * sin ((a : ℝ) * x)

def fourth (A : Finset ℕ) (t x : ℝ) : ℝ :=
  ∑ a ∈ A, (2 * exp (-t * (a : ℝ)^2) * (a : ℝ)^4) * cos ((a : ℝ) * x)

variable (A : Finset ℕ)

theorem continuous_heat (K : ℝ) : Continuous (Function.uncurry (heat A K)) := by
  unfold Function.uncurry heat
  fun_prop

theorem continuous_heat_x (K t : ℝ) : Continuous (heat A K t) :=
  (continuous_heat A K).comp (continuous_const.prodMk continuous_id)

theorem periodic_heat (K t : ℝ) : Function.Periodic (heat A K t) (2 * π) := by
  intro x
  simp only [heat, mul_add, cos_add_nat_mul_two_pi]

theorem continuous_grad : Continuous (Function.uncurry (grad A)) := by
  unfold Function.uncurry grad
  fun_prop

theorem continuous_grad_x (t : ℝ) : Continuous (grad A t) :=
  (continuous_grad A).comp (continuous_const.prodMk continuous_id)

theorem periodic_grad (t : ℝ) : Function.Periodic (grad A t) (2 * π) := by
  intro x
  simp only [grad, mul_add, sin_add_nat_mul_two_pi]

theorem continuous_lap : Continuous (Function.uncurry (lap A)) := by
  unfold Function.uncurry lap
  fun_prop

theorem continuous_lap_x (t : ℝ) : Continuous (lap A t) :=
  (continuous_lap A).comp (continuous_const.prodMk continuous_id)

theorem periodic_lap (t : ℝ) : Function.Periodic (lap A t) (2 * π) := by
  intro x
  simp only [lap, mul_add, cos_add_nat_mul_two_pi]

theorem continuous_third : Continuous (Function.uncurry (third A)) := by
  unfold Function.uncurry third
  fun_prop

theorem continuous_third_x (t : ℝ) : Continuous (third A t) :=
  (continuous_third A).comp (continuous_const.prodMk continuous_id)

theorem periodic_third (t : ℝ) : Function.Periodic (third A t) (2 * π) := by
  intro x
  simp only [third, mul_add, sin_add_nat_mul_two_pi]

theorem continuous_fourth : Continuous (Function.uncurry (fourth A)) := by
  unfold Function.uncurry fourth
  fun_prop

theorem continuous_fourth_x (t : ℝ) : Continuous (fourth A t) :=
  (continuous_fourth A).comp (continuous_const.prodMk continuous_id)

theorem periodic_fourth (t : ℝ) : Function.Periodic (fourth A t) (2 * π) := by
  intro x
  simp only [fourth, mul_add, cos_add_nat_mul_two_pi]

theorem even_heat (K t x : ℝ) : heat A K t (-x) = heat A K t x := by
  simp [heat]

theorem odd_grad (t x : ℝ) : grad A t (-x) = -grad A t x := by
  simp [grad, ← Finset.sum_neg_distrib]

theorem dx_heat (K t x : ℝ) :
    HasDerivAt (heat A K t) (grad A t x) x := by
  unfold heat grad
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro a _
  convert ((((hasDerivAt_id' x).const_mul (a : ℝ)).cos).const_mul (2 * exp (-t * (a : ℝ)^2))) using 1 <;> first | rfl | ring

theorem dx_grad (t x : ℝ) :
    HasDerivAt (grad A t) (lap A t x) x := by
  unfold grad lap
  apply HasDerivAt.fun_sum
  intro a _
  convert ((((hasDerivAt_id' x).const_mul (a : ℝ)).sin).const_mul (-(2 * exp (-t * (a : ℝ)^2) * (a : ℝ)))) using 1 <;> first | rfl | ring

theorem dx_lap (t x : ℝ) :
    HasDerivAt (lap A t) (third A t x) x := by
  unfold lap third
  apply HasDerivAt.fun_sum
  intro a _
  convert ((((hasDerivAt_id' x).const_mul (a : ℝ)).cos).const_mul (-(2 * exp (-t * (a : ℝ)^2) * (a : ℝ)^2))) using 1 <;> first | rfl | ring

theorem dx_third (t x : ℝ) :
    HasDerivAt (third A t) (fourth A t x) x := by
  unfold third fourth
  apply HasDerivAt.fun_sum
  intro a _
  convert ((((hasDerivAt_id' x).const_mul (a : ℝ)).sin).const_mul ((2 * exp (-t * (a : ℝ)^2) * (a : ℝ)^3))) using 1 <;> first | rfl | ring

theorem dt_heat (K t x : ℝ) :
    HasDerivAt (fun s => heat A K s x) (lap A t x) t := by
  unfold heat lap
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro a _
  have e := (((hasDerivAt_id' t).neg.mul_const ((a : ℝ)^2)).exp.const_mul 2)
  convert (e.mul_const (cos ((a : ℝ) * x))) using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem dt_grad (t x : ℝ) :
    HasDerivAt (fun s => grad A s x) (third A t x) t := by
  unfold grad third
  apply HasDerivAt.fun_sum
  intro a _
  have e := (((hasDerivAt_id' t).neg.mul_const ((a : ℝ)^2)).exp.const_mul 2)
  convert ((e.mul_const (a : ℝ)).neg.mul_const (sin ((a : ℝ) * x))) using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

end Chowla
