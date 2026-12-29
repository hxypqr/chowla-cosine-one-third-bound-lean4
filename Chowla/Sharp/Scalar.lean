import Chowla.Sharp.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sharp two-speed Bellman inequality

The same scalar inequality t² − 2t log t ≤ 1 gives the lower bound
for the potential and the logarithmic bound in the Hessian determinant.
For the latter apply it at the fourth root of x/y.
-/

noncomputable section
namespace Chowla.Sharp
open Real Set

private theorem log_aux (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    r^2 - 2*r*log r ≤ 1 := by
  let f := fun t : ℝ => t^2 - 2*t*log t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (2*(t-1-log t)) t := by
    have hi := hasDerivAt_id' t
    convert (hi.fun_pow 2).sub ((hi.const_mul 2).fun_mul (Real.hasDerivAt_log ht.ne'))
      using 1 <;> first | rfl | (norm_num; field_simp; ring)
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2*(t-1-log t))
      (convex_Ioi _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (interior_subset ht)))
  have h : f r ≤ f 1 := hm (show r ∈ Ioi (0:ℝ) from hr) (show (0:ℝ) < 1 from zero_lt_one) hr'
  simpa only [f, log_one, mul_zero, sub_zero, one_pow] using h

theorem B_lower (x y : ℝ) (hx : 0 < x) : x^2/2 ≤ B x y := by
  unfold B
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  · have hxy : x < y := lt_of_not_ge h
    have hy := hx.trans hxy
    have hb := log_aux (x/y) (div_pos hx hy) ((div_le_one hy).mpr hxy.le)
    have h' : x^2 - 2*x*y*log (x/y) ≤ y^2 := by
      convert mul_le_mul_of_nonneg_right hb (sq_nonneg y) using 1 <;>
        first | rfl | field_simp
    linarith only [h', sq_nonneg y]

theorem B_upper (x y : ℝ) (hx : 0 < x) : B x y ≤ x^2/2 + 7/4*y^2 := by
  unfold B
  split_ifs with h
  · nlinarith [sq_nonneg y]
  · have hxy : x < y := lt_of_not_ge h
    have hy := hx.trans hxy
    have hl : log (x/y) ≤ 0 :=
      Real.log_nonpos (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy.le)
    linarith [sq_nonneg x, mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*x*y) hl]

private theorem det_aux (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    9 * s^2 * log (s^2)^2 ≤ (1 - s^2) * (7 - 4*s^2) := by
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have ht' : t ≤ 1 := by
    unfold t
    exact Real.sqrt_le_one.mpr hs'
  have he : t^2 = s := Real.sq_sqrt hs.le
  have hlog : log (s^2) = 4 * log t := by
    rw [← he, Real.log_pow, Real.log_pow]
    norm_num
    ring
  have h₁ : 0 ≤ -(2 * t * log t) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos ht.le ht'))
  have h₂ : -(2 * t * log t) ≤ 1 - s := by linarith only [log_aux t ht ht', he]
  have h₃ : (-(2*t*log t))^2 ≤ (1-s)^2 := pow_le_pow_left₀ h₁ h₂ 2
  have h₄ : 9 * s^2 * log (s^2)^2 ≤ 36 * s * (1-s)^2 := by
    rw [hlog]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 36*s))
    rw [← he]
    ring
  refine h₄.trans ?_
  have h₅ : 0 ≤ (1-s) * (1-2*s)^2 * (7-s) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg _)) (by linarith)
  linarith only [h₅]

private theorem det_bound (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    9 * r * log r^2 ≤ (1-r) * (7-4*r) := by
  simpa only [Real.sq_sqrt hr.le] using det_aux (Real.sqrt r)
    (Real.sqrt_pos.mpr hr) (Real.sqrt_le_one.mpr hr')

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
    have hdet : 9*log (x/y)^2 ≤ (y/x-1)*(7-4*(x/y)) := by
      apply le_of_mul_le_mul_left _ (div_pos hx hy)
      have h := det_bound (x/y) (div_pos hx hy) ((div_le_one hy).mpr hxy.le)
      convert h using 1 <;> first | rfl | field_simp
    have hpos : 0 < y/x-1 := sub_pos.mpr ((one_lt_div hx).mpr hxy)
    rw [max_eq_left hy.le, mul_div_right_comm, show 2*y/x = 2*(y/x) by ring,
      show 2*x/y = 2*(x/y) by ring]
    apply le_of_mul_le_mul_left _ hpos
    have hq := mul_le_mul_of_nonneg_right hdet (sq_nonneg q)
    linarith only [hq, sq_nonneg ((y/x-1)*p + 3*log (x/y)*q)]

end Chowla.Sharp

