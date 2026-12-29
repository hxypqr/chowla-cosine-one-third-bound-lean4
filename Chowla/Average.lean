import Chowla.Basic

/-! Elementary facts on the normalized circle integral. -/

noncomputable section
namespace Chowla
open Real

variable {f g : ℝ → ℝ}

theorem avg_add (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), add_div]

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_div]

theorem avg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_mul_const (f : ℝ → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  unfold avg
  rw [intervalIntegral.integral_mul_const, div_mul_eq_mul_div]

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  unfold avg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact mul_div_cancel_left₀ c (by positivity)

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [intervalIntegral.integral_finsetSum (f := f) (s := s)
    (fun i hi => (hf i hi).intervalIntegrable _ _), Finset.sum_div]

theorem avg_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (intervalIntegral.integral_nonneg (by positivity) (fun x _ => h x)) (by positivity)

theorem avg_le_avg (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono (by positivity) (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) h) (by positivity)

end Chowla
