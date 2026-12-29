import Chowla.Weighted.Heat
import Chowla.Orthogonality
import Chowla.DiagonalFlux
import Chowla.Modal

/-! Orthogonal expansion of the quadratic terms in the two-time estimate. -/
noncomputable section
namespace Chowla.Weighted
open Chowla.Diagonal
open Real Finset

private def xCoeff (d : ℕ → ℝ) (t : ℝ) (a : ℕ) : ℝ := -(2 * d a * exp (-t * (a:ℝ)^2) * (a:ℝ))
private def zCoeff (d : ℕ → ℝ) (t : ℝ) (a : ℕ) : ℝ := 2 * d a * exp (-t * (a:ℝ)^2) * (a:ℝ)^3
private def rCoeff (d : ℕ → ℝ) (t : ℝ) (a : ℕ) : ℝ :=
  2 * d a * exp (-t * (a:ℝ)^2) * Chowla.Diagonal.residual (t * (a:ℝ)^2)

private theorem remainder_expansion (A : Finset ℕ) (d : ℕ → ℝ) (K t x : ℝ) :
    remainder t (heat A d K t x) (heat A d K (2*t) x) (lap A d t x) (fourth A d t x) =
      ∑ a ∈ A, rCoeff d t a * cos ((a:ℝ)*x) := by
  unfold remainder heat lap fourth
  simp only [add_sub_add_left_eq_sub, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold rCoeff Chowla.Diagonal.residual
  rw [show -(2*t) * (a:ℝ)^2 = -t * (a:ℝ)^2 + -t * (a:ℝ)^2 by ring,
    exp_add, neg_mul]
  ring

private theorem split_quad (t : ℝ) {X Z R : ℝ → ℝ}
    (hX : Continuous X) (hZ : Continuous Z) (hR : Continuous R) :
    avg (fun x => quad t (X x) (Z x) (R x)) =
      607/486 * avg (fun x => X x * X x) + (22/81 * t) * avg (fun x => X x * Z x) +
      (2/27 * t^2) * avg (fun x => Z x * Z x) + (81/8/t) * avg (fun x => R x * R x) := by
  unfold quad
  rw [avg_add (by fun_prop) (by fun_prop), avg_add (by fun_prop) (by fun_prop),
      avg_add (by fun_prop) (by fun_prop)]
  simp only [avg_const_mul]

private theorem one_mode (d : ℕ → ℝ) (t : ℝ) (ht : 0 < t) (a : ℕ) (ha : 0 < a) :
    607/486 * (xCoeff d t a * xCoeff d t a / 2) +
        (22/81 * t) * (xCoeff d t a * zCoeff d t a / 2) +
        (2/27 * t^2) * (zCoeff d t a * zCoeff d t a / 2) +
        (81/8/t) * (rCoeff d t a * rCoeff d t a / 2)
      ≤ 2 * (d a)^2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2 := by
  have hy : 0 < t * (a:ℝ)^2 := by positivity
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_bound hy) (by positivity : (0:ℝ) ≤ 2 * (d a)^2))
    (sq_nonneg (a:ℝ))
  refine le_trans (le_of_eq ?_) h
  unfold xCoeff zCoeff rCoeff
  rw [neg_mul]
  field_simp
  ring

theorem avg_quad (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) (ht : 0 < t) :
    avg (fun x => quad t (grad A d t x) (third A d t x)
      (remainder t (heat A d K t x) (heat A d K (2*t) x) (lap A d t x) (fourth A d t x))) ≤
        ∑ a ∈ A, 2 * (d a)^2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2 := by
  simp only [remainder_expansion]
  rw [split_quad t (continuous_grad_x A d t) (continuous_third_x A d t)
    (R := fun x => ∑ a ∈ A, rCoeff d t a * cos ((a:ℝ)*x)) (by fun_prop)]
  unfold grad third
  erw [avg_sin_sum_mul_sin_sum A hA (xCoeff d t) (xCoeff d t),
    avg_sin_sum_mul_sin_sum A hA (xCoeff d t) (zCoeff d t),
    avg_sin_sum_mul_sin_sum A hA (zCoeff d t) (zCoeff d t),
    avg_cos_sum_mul_cos_sum A hA (rCoeff d t) (rCoeff d t)]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a ha => one_mode d t ht a (hA a ha)

end Chowla.Weighted


