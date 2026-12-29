import Chowla.Weighted.BellmanDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Bounds and curvature inequality for the signed Bellman function. -/

noncomputable section
namespace Chowla.Weighted
open Real Set

/-- The bound with constant 4 in the potential allows the simpler
inequality log² r ≤ r − 1 in the branch r ≥ 1. -/
private theorem log_sq_aux (r : ℝ) (hr : 1 ≤ r) : log r ^ 2 ≤ r - 1 := by
  let f := fun t => t - 1 - log t ^ 2
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f (1 - 2*log t/t) t := by
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
    convert ((hasDerivAt_id' t).sub_const 1).sub
      ((Real.hasDerivAt_log ht'.ne').fun_pow 2) using 1 <;> first | rfl | (norm_num; ring)
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 1 - 2*log t/t)
      (convex_Ici _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (show 1 ≤ t from interior_subset ht)
    have he := Real.log_le_sub_one_of_pos (div_pos ht' (by norm_num : (0:ℝ) < 2))
    rw [Real.log_div ht'.ne' (by norm_num)] at he
    apply sub_nonneg.mpr
    apply (div_le_iff₀ ht').mpr
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : f 1 ≤ f r := hm self_mem_Ici hr hr
  simp only [f, log_one] at h
  linarith

theorem B_lower (x y : ℝ) (hx : 0 < x) : x^2/2 ≤ B x y := by
  unfold B
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  · have hxy : x < y := lt_of_not_ge h
    have hy := hx.trans hxy
    have hl : log (x/y) = -log (y/x) := by
      rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']
      ring
    rw [hl]
    have ht : 2*x*y*log (y/x) ≤ 2*y^2 - 2*x*y := by
      calc
        _ ≤ 2*x*y*(y/x-1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hy hx)) (by positivity)
        _ = _ := by field_simp
    nlinarith [mul_pos hx (sub_pos.mpr hxy)]

theorem B_upper (x y : ℝ) (hx : 0 < x) : B x y ≤ x^2/2 + 4*y^2 := by
  unfold B
  split_ifs with h
  · nlinarith [sq_nonneg y]
  · have hxy : x < y := lt_of_not_ge h
    have hy := hx.trans hxy
    have hl : log (x/y) ≤ 0 :=
      Real.log_nonpos (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy.le)
    linarith [sq_nonneg x, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*x*y) hl]

theorem B_hessian (x y p q : ℝ) (hx : 0 < x) :
    max y 0 * p^2 / x ≤
      (Bxx x y * p + Bxy x y * q) * p + (Bxy x y * p + Byy x y * q) * (2*q) := by
  unfold Bxx Bxy Byy
  split_ifs with h
  · have hm : max y 0 ≤ x := max_le h hx.le
    calc
      _ ≤ x*p^2 / x := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) hx.le
      _ = p^2 := by field_simp
      _ ≤ _ := by nlinarith [sq_nonneg q]
  · have hxy : x < y := lt_of_not_ge h
    have hy := hx.trans hxy
    have hl : log (x/y) = -log (y/x) := by
      rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']
      ring
    rw [max_eq_left hy.le, hl]
    have h₁ := mul_le_mul_of_nonneg_right
      (log_sq_aux (y/x) ((one_le_div hx).mpr hxy.le)) (sq_nonneg p)
    have h₂ := mul_le_mul_of_nonneg_right ((div_le_one hy).mpr hxy.le) (sq_nonneg q)
    rw [mul_div_right_comm, show 2*y/x = 2*(y/x) by ring, show 2*x/y = 2*(x/y) by ring]
    linarith only [h₁, h₂, sq_nonneg (log (y/x) * p - 3*q), sq_nonneg q]

end Chowla.Weighted

