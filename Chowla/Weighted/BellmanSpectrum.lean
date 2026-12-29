import Chowla.Weighted.Fourier

/-! Endpoint estimates for the two heat inputs. The defect of idempotence
has squared Fourier mass at most 1/10000 of the original squared mass. -/

noncomputable section
namespace Chowla.Weighted
open Real Finset

theorem avg_heat_sq_ge (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    K^2 ≤ avg (fun x => heat A d K t x ^ 2) := by
  let e := fun a : ℕ => d a * exp (-t * (a:ℝ)^2)
  have he : heat A d K t = heat A e K 0 := by
    funext x
    simp only [heat, e, neg_zero, zero_mul, exp_zero, mul_one, mul_assoc]
  rw [he, avg_heat_sq A e hA]
  exact le_add_of_nonneg_right (by positivity)

theorem avg_heat_half_sq (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ) :
    avg (fun x => heat A d K t x ^ 2 / 2) = avg (fun x => heat A d K t x ^ 2) / 2 := by
  simp only [div_eq_mul_inv, avg_mul_const]

theorem avg_defect_sq (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) :
    avg (fun x => heat A (fun a => d a ^ 2 - d a) 0 0 x ^ 2) ≤
      2 * (1/10000 * ∑ a ∈ A, d a ^ 2) := by
  rw [avg_heat_sq A _ hA, zero_pow (by decide : 2 ≠ 0), zero_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have hs : (d a - 1)^2 ≤ 1/10000 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hd a ha).1) (sub_nonneg.mpr (hd a ha).2)]
  rw [show d a ^ 2 - d a = (d a - 1) * d a by ring, mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- The normalized upper envelope for the initial Bellman energy. -/
theorem bellman_majorant_initial (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) :
    (avg (fun x => heat A d K 0 x ^ 2 / 2 +
        4 * (40 * heat A (fun a => d a ^ 2 - d a) 0 0 x)^2) - K^2/2) / 40 ≤
      (3/100) * ∑ a ∈ A, 2 * (d a)^2 := by
  have hu := continuous_heat_x A d K 0
  have hv := continuous_heat_x A (fun a => d a ^ 2 - d a) 0 0
  simp only [mul_pow]
  rw [avg_add (by fun_prop) (by fun_prop), avg_heat_half_sq, avg_heat_sq A d hA,
    avg_const_mul, avg_const_mul, ← mul_sum]
  have hs : 0 ≤ ∑ a ∈ A, d a ^ 2 := by positivity
  linarith only [hs, avg_defect_sq A d hA hd]

end Chowla.Weighted
