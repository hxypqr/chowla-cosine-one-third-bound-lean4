import Chowla.Average
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real trigonometric orthogonality on the circle

The normalization in `avg` makes every positive frequency have squared norm
one half. The lemmas below also evaluate finite Fourier pairings directly.
-/

noncomputable section
namespace Chowla
open Real Finset

private lemma sin_period_nat (a : ℕ) : sin ((a : ℝ) * (2 * π)) = 0 := by
  simpa using sin_add_nat_mul_two_pi 0 a

private theorem avg_cos_aux (r : ℝ) (hr : sin (r * (2 * π)) = 0) :
    avg (fun x => cos (r*x)) = if r = 0 then 1 else 0 := by
  by_cases h : r = 0
  · simpa [h] using avg_const 1
  · rw [if_neg h, avg, intervalIntegral.integral_comp_mul_left cos h, integral_cos]
    simp [hr]

private theorem avg_sin_aux (r : ℝ) (hr : cos (r * (2 * π)) = 1) :
    avg (fun x => sin (r*x)) = 0 := by
  by_cases h : r = 0
  · simpa [h] using avg_const 0
  · rw [avg, intervalIntegral.integral_comp_mul_left sin h, integral_sin]
    simp [hr]

theorem avg_cos_nat (a : ℕ) (ha : 0 < a) :
    avg (fun x => cos ((a:ℝ)*x)) = 0 := by
  rw [avg_cos_aux _ (sin_period_nat _), if_neg (by positivity)]

theorem avg_sin_nat (a : ℕ) :
    avg (fun x => sin ((a:ℝ)*x)) = 0 :=
  avg_sin_aux _ (cos_nat_mul_two_pi a)

private theorem avg_cos_sum_freq (a b : ℕ) (ha : 0 < a) :
    avg (fun x => cos (((a:ℝ)+b)*x)) = 0 := by
  rw [avg_cos_aux, if_neg (by positivity)]
  rw [add_mul, sin_add, sin_period_nat, sin_period_nat]
  ring

private theorem avg_cos_diff_freq (a b : ℕ) :
    avg (fun x => cos (((a:ℝ)-b)*x)) = if a = b then 1 else 0 := by
  rw [avg_cos_aux]
  · simp only [sub_eq_zero, Nat.cast_inj]
  rw [sub_mul, sin_sub, sin_period_nat, sin_period_nat]
  ring

theorem avg_cos_mul_cos (a b : ℕ) (ha : 0 < a) :
    avg (fun x => cos ((a:ℝ)*x) * cos ((b:ℝ)*x)) = if a = b then 1/2 else 0 := by
  have h : (fun x : ℝ => cos ((a:ℝ)*x) * cos ((b:ℝ)*x)) =
      (fun x => (1/2:ℝ) * (cos (((a:ℝ)-b)*x) + cos (((a:ℝ)+b)*x))) := by
    funext x
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  rw [h, avg_const_mul, avg_add (by fun_prop) (by fun_prop),
      avg_cos_diff_freq, avg_cos_sum_freq a b ha]
  split <;> ring

theorem avg_sin_mul_sin (a b : ℕ) (ha : 0 < a) :
    avg (fun x => sin ((a:ℝ)*x) * sin ((b:ℝ)*x)) = if a = b then 1/2 else 0 := by
  have h : (fun x : ℝ => sin ((a:ℝ)*x) * sin ((b:ℝ)*x)) =
      (fun x => (1/2:ℝ) * (cos (((a:ℝ)-b)*x) - cos (((a:ℝ)+b)*x))) := by
    funext x
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  rw [h, avg_const_mul, avg_sub (by fun_prop) (by fun_prop),
      avg_cos_diff_freq, avg_cos_sum_freq a b ha]
  split <;> ring

theorem avg_sin_mul_cos (a b : ℕ) :
    avg (fun x => sin ((a:ℝ)*x) * cos ((b:ℝ)*x)) = 0 := by
  have h : (fun x : ℝ => sin ((a:ℝ)*x) * cos ((b:ℝ)*x)) =
      (fun x => (1/2:ℝ) * (sin (((a:ℝ)-b)*x) + sin (((a:ℝ)+b)*x))) := by
    funext x
    rw [sub_mul, add_mul, sin_sub, sin_add]
    ring
  rw [h, avg_const_mul, avg_add (by fun_prop) (by fun_prop), avg_sin_aux, avg_sin_aux]
  · ring
  · rw [add_mul, cos_add, cos_nat_mul_two_pi, cos_nat_mul_two_pi, sin_period_nat, sin_period_nat]
    ring
  · rw [sub_mul, cos_sub, cos_nat_mul_two_pi, cos_nat_mul_two_pi, sin_period_nat, sin_period_nat]
    ring

theorem avg_cos_mul_sin (a b : ℕ) :
    avg (fun x => cos ((a:ℝ)*x) * sin ((b:ℝ)*x)) = 0 := by
  simpa only [mul_comm (sin _)] using avg_sin_mul_cos b a

theorem avg_mode_sum_mul (A : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → ℝ → ℝ)
    (hv : ∀ a ∈ A, Continuous (v a)) (f : ℝ → ℝ) (hf : Continuous f) :
    avg (fun x => (∑ a ∈ A, c a * v a x) * f x) =
      ∑ a ∈ A, c a * avg (fun x => v a x * f x) := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [avg_sum A (fun a x => c a * (v a x * f x))
    (fun a ha => continuous_const.mul ((hv a ha).mul hf))]
  simp only [avg_const_mul]

theorem avg_mode_mul_sum (A : Finset ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    (c : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (hv : ∀ a ∈ A, Continuous (v a)) :
    avg (fun x => f x * (∑ a ∈ A, c a * v a x)) =
      ∑ a ∈ A, c a * avg (fun x => f x * v a x) := by
  simpa only [mul_comm _ (f _)] using avg_mode_sum_mul A c v hv f hf

theorem avg_cos_mul_cos_sum (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (c : ℕ → ℝ)
    (a : ℕ) (ha : a ∈ A) :
    avg (fun x => cos ((a:ℝ)*x) * (∑ b ∈ A, c b * cos ((b:ℝ)*x))) = c a / 2 := by
  rw [avg_mode_mul_sum A _ (by fun_prop) c (fun b x => cos ((b:ℝ)*x)) (by intros; fun_prop)]
  simp only [avg_cos_mul_cos _ _ (hA a ha), mul_ite, mul_zero, sum_ite_eq, if_pos ha]
  ring

theorem avg_sin_mul_sin_sum (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (c : ℕ → ℝ)
    (a : ℕ) (ha : a ∈ A) :
    avg (fun x => sin ((a:ℝ)*x) * (∑ b ∈ A, c b * sin ((b:ℝ)*x))) = c a / 2 := by
  rw [avg_mode_mul_sum A _ (by fun_prop) c (fun b x => sin ((b:ℝ)*x)) (by intros; fun_prop)]
  simp only [avg_sin_mul_sin _ _ (hA a ha), mul_ite, mul_zero, sum_ite_eq, if_pos ha]
  ring

theorem avg_cos_sum_mul_cos_sum (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (c d : ℕ → ℝ) :
    avg (fun x => (∑ a ∈ A, c a * cos ((a:ℝ)*x)) * (∑ a ∈ A, d a * cos ((a:ℝ)*x))) =
      ∑ a ∈ A, c a * d a / 2 := by
  rw [avg_mode_sum_mul A c (fun a x => cos ((a:ℝ)*x)) (by intros; fun_prop) _ (by fun_prop)]
  refine sum_congr rfl fun a ha => ?_
  rw [avg_cos_mul_cos_sum A hA d a ha]
  ring

theorem avg_sin_sum_mul_sin_sum (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (c d : ℕ → ℝ) :
    avg (fun x => (∑ a ∈ A, c a * sin ((a:ℝ)*x)) * (∑ a ∈ A, d a * sin ((a:ℝ)*x))) =
      ∑ a ∈ A, c a * d a / 2 := by
  rw [avg_mode_sum_mul A c (fun a x => sin ((a:ℝ)*x)) (by intros; fun_prop) _ (by fun_prop)]
  refine sum_congr rfl fun a ha => ?_
  rw [avg_sin_mul_sin_sum A hA d a ha]
  ring

end Chowla
