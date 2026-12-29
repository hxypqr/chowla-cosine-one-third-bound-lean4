import Chowla.Sharp.BellmanContinuous
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! First and second chain rules for the two-speed Bellman function. -/
noncomputable section
namespace Chowla.Sharp
open Filter Real
open scoped Topology

variable {f g : ℝ → ℝ} {a p q : ℝ}

private theorem glue_deriv {u v : ℝ → ℝ} {m n : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hu : HasDerivAt u m a) (hv : f a ≤ g a → HasDerivAt v n a)
    (he : f a = g a → u a = v a) (hd : f a = g a → m = n) :
    HasDerivAt (fun z => if g z ≤ f z then u z else v z)
      (if g a ≤ f a then m else n) a := by
  rcases lt_trichotomy (f a) (g a) with h|h|h
  · rw [if_neg (not_le.mpr h)]
    apply (hv h.le).congr_of_eventuallyEq
    filter_upwards [hf.eventually_lt hg h] with z hz
    exact if_neg (not_le.mpr hz)
  · rw [if_pos h.ge, hasDerivAt_iff_tendsto_slope]
    have eq : slope (fun z => if g z ≤ f z then u z else v z) a =
        fun z => if g z ≤ f z then slope u a z else slope v a z := by
      funext z
      simp only [slope_def_field, if_pos h.ge]
      split
      · rfl
      · rw [he h]
    rw [eq]
    apply Tendsto.if
    · exact hu.tendsto_slope.mono_left inf_le_left
    · rw [hd h]
      exact (hv h.le).tendsto_slope.mono_left inf_le_left
  · rw [if_pos h.le]
    apply hu.congr_of_eventuallyEq
    filter_upwards [hg.eventually_lt hf h] with z hz
    exact if_pos hz.le

variable (hf : HasDerivAt f p a) (hg : HasDerivAt g q a) (h : 0 < f a)
include hf hg h

private theorem d_log (hle : f a ≤ g a) :
    HasDerivAt (fun z => log (f z / g z)) (p / f a - q / g a) a := by
  have h' := h.trans_le hle
  have d := (hf.fun_div hg h'.ne').log (div_pos h h').ne'
  convert d using 1
  field_simp

theorem d_B :
    HasDerivAt (fun z => B (f z) (g z)) (Bx (f a) (g a) * p + By (f a) (g a) * q) a := by
  have h₀ : HasDerivAt (fun z => f z^2/2 + (3/4)*g z^2) (f a*p + (3/2)*g a*q) a := by
    convert (((hf.fun_pow 2).div_const 2).add ((hg.fun_pow 2).const_mul (3/4))) using 1 <;>
      first | rfl | ring
  have h₁ (hle : f a ≤ g a) :
      HasDerivAt (fun z => -f z^2/2 + (7/4)*g z^2 + 2*f z*g z*log (f z/g z))
        ((-f a + 2*g a*(log (f a/g a) + 1))*p + ((7/2)*g a + 2*f a*(log (f a/g a) - 1))*q) a := by
    have h' := h.trans_le hle
    have d := ((((hf.fun_pow 2).neg.div_const 2).add ((hg.fun_pow 2).const_mul (7/4))).add
      (((hf.const_mul 2).fun_mul hg).fun_mul (d_log hf hg h hle)))
    convert d using 1 <;> first | rfl | (field_simp; ring)
  have d := glue_deriv hf.continuousAt hg.continuousAt h₀ h₁
    (by intro e; rw [← e, div_self h.ne', log_one]; ring)
    (by intro e; rw [← e, div_self h.ne', log_one]; ring)
  convert d using 1 <;> first | rfl | (unfold Bx By; split <;> rfl)

theorem d_Bx :
    HasDerivAt (fun z => Bx (f z) (g z)) (Bxx (f a) (g a) * p + Bxy (f a) (g a) * q) a := by
  have h₁ (hle : f a ≤ g a) :
      HasDerivAt (fun z => -f z + 2*g z*(log (f z/g z) + 1))
        ((2*g a/f a - 1)*p + 2*log (f a/g a)*q) a := by
    have h' := h.trans_le hle
    have d := hf.neg.add ((hg.const_mul 2).fun_mul ((d_log hf hg h hle).add_const 1))
    convert d using 1 <;> first | rfl | (field_simp; ring)
  have d := glue_deriv hf.continuousAt hg.continuousAt hf h₁
    (by intro e; rw [← e, div_self h.ne', log_one]; ring)
    (by intro e; rw [← e, div_self h.ne', log_one]; field_simp; ring)
  convert d using 1 <;> first | rfl | (unfold Bxx Bxy; split <;> ring)

theorem d_By :
    HasDerivAt (fun z => By (f z) (g z)) (Bxy (f a) (g a) * p + Byy (f a) (g a) * q) a := by
  have h₁ (hle : f a ≤ g a) :
      HasDerivAt (fun z => (7/2)*g z + 2*f z*(log (f z/g z) - 1))
        (2*log (f a/g a)*p + (7/2 - 2*f a/g a)*q) a := by
    have h' := h.trans_le hle
    have d := (hg.const_mul (7/2)).add ((hf.const_mul 2).fun_mul ((d_log hf hg h hle).sub_const 1))
    convert d using 1 <;> first | rfl | (field_simp; ring)
  have d := glue_deriv hf.continuousAt hg.continuousAt (hg.const_mul (3/2)) h₁
    (by intro e; rw [← e, div_self h.ne', log_one]; ring)
    (by intro e; rw [← e, div_self h.ne', log_one]; field_simp; ring)
  convert d using 1 <;> first | rfl | (unfold Bxy Byy; split <;> ring)

end Chowla.Sharp

