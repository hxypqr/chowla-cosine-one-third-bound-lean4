import Chowla.Weighted.Defect

/-!
# The scale-invariant second, third and fourth moment criterion

With P = Σd², C = Σd³, Q = Σd⁴, the hypothesis PQ ≤ (1+δ²) C²
bounds the relative variance for the probability weights d²/P.
Multiplying the coefficients by P/C makes the second and third
moments equal. The estimate is homogeneous in the original d.
-/

noncomputable section
namespace Chowla.Weighted
open Finset Real

private theorem normalized_score (A : Finset ℕ) (d : ℕ → ℝ)
    (hC : 0 < ∑ a ∈ A, d a ^ 3)
    (hvar : (∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4) ≤
      (3601/3600) * (∑ a ∈ A, d a ^ 3)^2)
    (r : ℝ) (hr : 0 < r) (hscale : r * (∑ a ∈ A, d a ^ 3) = ∑ a ∈ A, d a ^ 2) :
    (1/91) * r^3 * (∑ a ∈ A, d a ^ 3) ≤ score A (fun a => r * d a) := by
  have hv : r * (∑ a ∈ A, d a ^ 4) ≤ (3601/3600) * (∑ a ∈ A, d a ^ 3) := by
    rw [← hscale] at hvar
    apply le_of_mul_le_mul_right _ hC
    linarith only [hvar]
  have hq := mul_le_mul_of_nonneg_left hv (show 0 ≤ r^3 by positivity)
  have hp := congrArg (fun u : ℝ => r^2 * u) hscale
  have hn : 0 ≤ r^3 * (∑ a ∈ A, d a ^ 3) := by positivity
  simp only [score, defectSq_eq, mul_pow, ← mul_sum]
  linarith only [hp, hq, hn]

/-- A scale-free weighted cube-root estimate. The coefficient vector
may have zeros, with no individual upper bound. -/
theorem ruzsa_moments (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a)
    (hvar : (∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4) ≤
      (3601/3600) * (∑ a ∈ A, d a ^ 3)^2) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/43 : ℝ) * (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ) := by
  by_cases hz : ∀ a ∈ A, d a = 0
  · refine ⟨0, ?_⟩
    rw [sum_eq_zero (fun a ha => by rw [hz a ha, zero_mul]),
      sum_eq_zero (fun a ha => by rw [hz a ha]; norm_num),
      Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0), mul_zero]
  push Not at hz
  obtain ⟨b, hb, hdb⟩ := hz
  have hpos := (hd b hb).lt_of_ne (Ne.symm hdb)
  have hP : 0 < ∑ a ∈ A, d a ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨b, hb, by positivity⟩
  have hC : 0 < ∑ a ∈ A, d a ^ 3 :=
    sum_pos' (fun a ha => pow_nonneg (hd a ha) _) ⟨b, hb, by positivity⟩
  let r := (∑ a ∈ A, d a ^ 2) / (∑ a ∈ A, d a ^ 3)
  have hr : 0 < r := div_pos hP hC
  have hs := normalized_score A d hC hvar r hr (div_mul_cancel₀ _ hC.ne')
  let R := (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ)
  let K := r * (2/43) * R
  have hR : R^3 = ∑ a ∈ A, d a ^ 3 := by
    simpa [R, one_div] using Real.rpow_inv_natCast_pow hC.le (by decide : (3:ℕ) ≠ 0)
  have hk : 108 * K^3 < score A (fun a => r * d a) := by
    dsimp only [K]
    rw [mul_pow, mul_pow, hR]
    linarith only [hs, show 0 < r^3 * (∑ a ∈ A, d a ^ 3) by positivity]
  by_contra! h
  apply (not_le.mpr hk)
  apply score_bound A _ hA (fun a ha => mul_nonneg hr.le (hd a ha))
  intro x
  have hx := mul_lt_mul_of_pos_left (h (x/(2*π))) hr
  have he : heat A (fun a => r * d a) K 0 x =
      K + 2 * (r * ∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * (x/(2*π)))) := by
    rw [heat, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [neg_zero, zero_mul, exp_zero, mul_one,
      show 2 * π * (a:ℝ) * (x / (2 * π)) = (a:ℝ) * x by field_simp]
    ring
  dsimp only [K, R] at he
  linarith only [he, hx]

/-- Bounding the normalized weighted variance by the coefficient interval.
The inequality follows by averaging (d−l)(h−d) against d² and completing
a square. -/
theorem interval_moments (A : Finset ℕ) (d : ℕ → ℝ) (l h : ℝ)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hd : ∀ a ∈ A, l ≤ d a ∧ d a ≤ h) :
    4*l*h * ((∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4)) ≤
      (l+h)^2 * (∑ a ∈ A, d a ^ 3)^2 := by
  have hi : (∑ a ∈ A, d a ^ 4) + l*h * (∑ a ∈ A, d a ^ 2) ≤
      (l+h) * (∑ a ∈ A, d a ^ 3) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have he := mul_nonneg (sub_nonneg.mpr (hd a ha).1) (sub_nonneg.mpr (hd a ha).2)
    linarith only [mul_nonneg he (sq_nonneg (d a))]
  have hm := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*l*h * (∑ a ∈ A, d a ^ 2) by positivity)
  linarith only [hm, sq_nonneg ((l+h) * (∑ a ∈ A, d a ^ 3) - 2*l*h * (∑ a ∈ A, d a ^ 2))]

/-- In particular a full interval of ratio 31/30 works, uniformly in
its scale and independently of the number of distinct weights. -/
theorem ruzsa_ratio (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (l : ℝ) (hl : 0 < l) (hd : ∀ a ∈ A, l ≤ d a ∧ d a ≤ (31/30)*l) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/43 : ℝ) * (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ) := by
  apply ruzsa_moments A d hA (fun a ha => hl.le.trans (hd a ha).1)
  have hi := interval_moments A d l (31/30*l) hl.le (by positivity) hd
  apply le_of_mul_le_mul_left _ (show 0 < l^2 by positivity)
  linarith only [hi, mul_nonneg (sq_nonneg l) (sq_nonneg (∑ a ∈ A, d a ^ 3))]

end Chowla.Weighted
