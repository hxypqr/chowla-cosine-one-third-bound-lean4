import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# A cube-root bound for Chowla's cosine problem

Standalone unweighted proof based on the manuscript of Xiyu Hu.
Lean 4.32.1 and Mathlib v4.32.1. All frequencies are positive and distinct.

The explicit theorem `Chowla.chowla_one_third` and its uniform version
`Chowla.chowla_uniform` are at the end. Both use only Mathlib notation.
Generated from the modular sources by MakeStandalone.py.
-/

/-! ## Chowla.Basic -/

noncomputable section
namespace Chowla
open Real Finset
def avg (f : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..2 * π, f x) / (2 * π)
def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ := avg fun y => f (x - y) * g y

def heat (A : Finset ℕ) (K t x : ℝ) : ℝ :=
  K + ∑ a ∈ A, 2 * exp (-t * (a : ℝ)^2) * cos ((a : ℝ) * x)
def grad (A : Finset ℕ) (t x : ℝ) : ℝ :=
  ∑ a ∈ A, -(2 * exp (-t * (a : ℝ)^2) * (a : ℝ)) * sin ((a : ℝ) * x)
end Chowla

end

/-! ## Chowla.Average -/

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

end

/-! ## Chowla.Orthogonality -/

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

end

/-! ## Chowla.Fourier -/

/-!
# The heat multipliers in the direct proof

On the positive integer frequencies in A the initial Fourier coefficients
are all one. Computing both real coefficients of a test function gives
the convolution identities and the tangent inequality directly.
-/

noncomputable section
namespace Chowla
open Real Finset

def cosCoef (f : ℝ → ℝ) (a : ℕ) := avg fun x => cos ((a:ℝ)*x) * f x

def sinCoef (f : ℝ → ℝ) (a : ℕ) := avg fun x => sin ((a:ℝ)*x) * f x

theorem avg_heat (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    avg (heat A K t) = K := by
  unfold heat
  rw [avg_add (by fun_prop) (by fun_prop), avg_const, avg_sum A
    (fun a x => 2 * exp (-t * (a:ℝ)^2) * cos ((a:ℝ)*x)) (by intros; fun_prop)]
  rw [sum_eq_zero (fun a ha => by rw [avg_const_mul, avg_cos_nat a (hA a ha), mul_zero]), add_zero]

theorem avg_grad (A : Finset ℕ) (t : ℝ) :
    avg (grad A t) = 0 := by
  unfold grad
  rw [avg_sum A (fun a x => -(2 * exp (-t * (a:ℝ)^2) * (a:ℝ)) * sin ((a:ℝ)*x))
    (by intros; fun_prop)]
  exact sum_eq_zero (fun a _ => by rw [avg_const_mul, avg_sin_nat a, mul_zero])

theorem cosCoef_heat (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) (a : ℕ) (ha : a ∈ A) :
    cosCoef (heat A K t) a = exp (-t * (a:ℝ)^2) := by
  unfold cosCoef heat
  simp only [mul_add]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const, avg_cos_nat a (hA a ha),
    avg_cos_mul_cos_sum A hA (fun b => 2 * exp (-t * (b:ℝ)^2)) a ha]
  ring

theorem sinCoef_heat (A : Finset ℕ) (K t : ℝ) (a : ℕ) :
    sinCoef (heat A K t) a = 0 := by
  unfold sinCoef heat
  simp only [mul_add]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const, avg_sin_nat a,
    avg_mode_mul_sum A _ (by fun_prop) (fun b => 2 * exp (-t * (b:ℝ)^2))
      (fun b x => cos ((b:ℝ)*x)) (by intros; fun_prop)]
  simp [avg_sin_mul_cos]

theorem cosCoef_grad (A : Finset ℕ) (t : ℝ) (a : ℕ) :
    cosCoef (grad A t) a = 0 := by
  unfold cosCoef grad
  rw [avg_mode_mul_sum A _ (by fun_prop) (fun b => -(2 * exp (-t * (b:ℝ)^2) * (b:ℝ)))
    (fun b x => sin ((b:ℝ)*x)) (by intros; fun_prop)]
  simp [avg_cos_mul_sin]

theorem sinCoef_grad (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) (a : ℕ) (ha : a ∈ A) :
    sinCoef (grad A t) a = -(exp (-t * (a:ℝ)^2) * (a:ℝ)) := by
  unfold sinCoef grad
  rw [avg_sin_mul_sin_sum A hA (fun b => -(2 * exp (-t * (b:ℝ)^2) * (b:ℝ))) a ha]
  ring

theorem one_le_shift (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (h : A.Nonempty)
    (K : ℝ) (hK : ∀ x, 0 ≤ heat A K 0 x) : 1 ≤ K := by
  obtain ⟨a, ha⟩ := h
  have hc : Continuous (heat A K 0) := by unfold heat; fun_prop
  have hle : cosCoef (heat A K 0) a ≤ avg (heat A K 0) :=
    avg_le_avg (by fun_prop) hc (fun x => mul_le_of_le_one_left (hK x) (cos_le_one _))
  simpa [cosCoef_heat A hA K 0 a ha, avg_heat A hA] using hle

/-- Evaluate convolution with an arbitrary continuous real function. -/
theorem conv_heat (A : Finset ℕ) (K t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    conv (heat A K t) f x = K * avg f + ∑ a ∈ A, 2 * exp (-t * (a:ℝ)^2) *
      (cos ((a:ℝ)*x) * cosCoef f a + sin ((a:ℝ)*x) * sinCoef f a) := by
  unfold conv heat
  simp only [add_mul]
  rw [avg_add (by fun_prop) (by fun_prop), avg_const_mul,
    avg_mode_sum_mul A (fun a => 2 * exp (-t * (a:ℝ)^2)) (fun a y => cos ((a:ℝ)*(x-y)))
      (by intros; fun_prop) f hf]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sub, cos_sub, add_mul, mul_assoc]
  rw [avg_add (by fun_prop) (by fun_prop), avg_const_mul, avg_const_mul]
  rfl


theorem conv_heat_heat (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    conv (heat A K t) (heat A K t) = fun x => heat A K (2*t) x + (K^2-K) := by
  funext x
  rw [conv_heat A K t _ (by unfold heat; fun_prop), avg_heat A hA]
  have he : (∑ a ∈ A, 2 * exp (-t * (a:ℝ)^2) *
      (cos ((a:ℝ)*x) * cosCoef (heat A K t) a + sin ((a:ℝ)*x) * sinCoef (heat A K t) a)) =
      ∑ a ∈ A, 2 * exp (-(2*t) * (a:ℝ)^2) * cos ((a:ℝ)*x) := by
    refine sum_congr rfl fun a ha => ?_
    rw [cosCoef_heat A hA K t a ha, sinCoef_heat,
      show -(2*t) * (a:ℝ)^2 = -t * (a:ℝ)^2 + -t * (a:ℝ)^2 by ring, exp_add]
    ring
  rw [he, heat]
  ring

theorem conv_heat_grad (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    conv (heat A K t) (grad A t) = grad A (2*t) := by
  funext x
  rw [conv_heat A K t _ (by unfold grad; fun_prop), avg_grad, mul_zero, zero_add]
  refine sum_congr rfl fun a ha => ?_
  rw [cosCoef_grad, sinCoef_grad A hA t a ha,
    show -(2*t) * (a:ℝ)^2 = -t * (a:ℝ)^2 + -t * (a:ℝ)^2 by ring, exp_add]
  ring

theorem avg_grad_mul_grad (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (t s : ℝ) :
    avg (fun x => grad A t x * grad A s x) =
      ∑ a ∈ A, 2 * (a:ℝ)^2 * exp (-(t+s)*(a:ℝ)^2) := by
  unfold grad
  rw [avg_sin_sum_mul_sin_sum A hA (fun a => -(2 * exp (-t * (a:ℝ)^2) * (a:ℝ)))
    (fun a => -(2 * exp (-s * (a:ℝ)^2) * (a:ℝ)))]
  refine sum_congr rfl fun a _ => ?_
  rw [show -(t+s)*(a:ℝ)^2 = -t * (a:ℝ)^2 + -s * (a:ℝ)^2 by ring, exp_add]
  ring


/-- Real spectral representation of the heat-convolution pairing. -/
theorem avg_mul_conv_heat (A : Finset ℕ) (K t : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x * conv (heat A K t) g x) =
      avg f * (K * avg g) + ∑ a ∈ A, 2 * exp (-t * (a:ℝ)^2) *
        (cosCoef f a * cosCoef g a + sinCoef f a * sinCoef g a) := by
  simp only [conv_heat A K t g hg, mul_add (f _) (K * avg g)]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const,
    avg_mode_mul_sum A f hf (fun a => 2 * exp (-t * (a:ℝ)^2))
      (fun a x => cos ((a:ℝ)*x) * cosCoef g a + sin ((a:ℝ)*x) * sinCoef g a)
      (by intros; fun_prop)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_add (f _), ← mul_assoc (f _)]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const, avg_mul_const]
  simp only [cosCoef, sinCoef, mul_comm (f _)]

theorem conv_psd (A : Finset ℕ) (K t : ℝ) (hK : 0 ≤ K) (f : ℝ → ℝ) (hf : Continuous f) :
    0 ≤ avg (fun x => f x * conv (heat A K t) f x) := by
  rw [avg_mul_conv_heat A K t f f hf hf, mul_left_comm (avg f) K, ← sq]
  refine add_nonneg (by positivity) (sum_nonneg (fun a _ => ?_))
  exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem tangent (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) (hK : 0 ≤ K)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    avg (fun x => grad A t x * grad A (2*t) x) +
      2 * avg (fun x => (ψ x - grad A t x) * grad A (2*t) x) ≤
    avg (fun x => ψ x * conv (heat A K t) ψ x) := by
  have hc : Continuous (grad A t) := by unfold grad; fun_prop
  rw [← conv_heat_grad A hA K t,
    avg_mul_conv_heat A K t _ _ hc hc,
    avg_mul_conv_heat A K t (fun x => ψ x - grad A t x) _ (hψ.sub hc) hc,
    avg_mul_conv_heat A K t _ _ hψ hψ,
    avg_grad A t, mul_zero, mul_zero, mul_zero, zero_add, zero_add,
    mul_sum, ← sum_add_distrib]
  refine le_add_of_nonneg_of_le (by rw [mul_left_comm, ← sq]; positivity) ?_
  refine sum_le_sum fun a _ => ?_
  have ec : cosCoef (fun x => ψ x - grad A t x) a =
      cosCoef ψ a - cosCoef (grad A t) a := by
    unfold cosCoef
    simp only [mul_sub]
    rw [avg_sub (by fun_prop) (by fun_prop)]
  have es : sinCoef (fun x => ψ x - grad A t x) a =
      sinCoef ψ a - sinCoef (grad A t) a := by
    unfold sinCoef
    simp only [mul_sub]
    rw [avg_sub (by fun_prop) (by fun_prop)]
  rw [ec, es, mul_left_comm 2 (2 * exp _), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (cosCoef ψ a - cosCoef (grad A t) a),
    sq_nonneg (sinCoef ψ a - sinCoef (grad A t) a)]

end Chowla

end

/-! ## Chowla.Heat -/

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

end

/-! ## Chowla.Lifetime -/

/-! The three spectral lifetimes. Work with *remaining* energies so that
the argument needs no interchange of infinite time and space integrals. -/
noncomputable section
namespace Chowla
open Real Finset Filter Set
open scoped Topology

/-- Remaining energy at heat speed p. -/
def lifetime (A : Finset ℕ) (p t : ℝ) : ℝ :=
  ∑ a ∈ A, 2 / p * exp (-(p*t)*(a : ℝ)^2)

theorem continuous_lifetime (A : Finset ℕ) (p : ℝ) : Continuous (lifetime A p) := by
  unfold lifetime
  fun_prop

theorem lifetime_nonneg (A : Finset ℕ) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    0 ≤ lifetime A p t := by
  exact sum_nonneg fun a _ => by positivity

theorem lifetime_zero (A : Finset ℕ) (p : ℝ) : lifetime A p 0 = A.card * (2 / p) := by
  simp [lifetime]

theorem lifetime_limit (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) {p : ℝ} (hp : 0 < p) :
    Tendsto (lifetime A p) atTop (𝓝 0) := by
  have h (a : ℕ) (ha : a ∈ A) :
      Tendsto (fun t : ℝ => 2 / p * exp (-(p*t)*(a : ℝ)^2)) atTop (𝓝 0) := by
    have ha' : 0 < (a : ℝ) := by exact_mod_cast hA a ha
    have hlim := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hp
    have he := tendsto_exp_neg_atTop_nhds_zero.comp (hlim.atTop_mul_const (by positivity : 0 < (a:ℝ)^2))
    simpa [Function.comp_def, neg_mul] using he.const_mul (2 / p)
  unfold lifetime
  simpa only [sum_const_zero] using tendsto_finsetSum A h

theorem dt_lifetime (A : Finset ℕ) (p : ℝ) (hp : 0 < p) (t : ℝ) :
    HasDerivAt (lifetime A p)
      (-(∑ a ∈ A, 2 * (a:ℝ)^2 * exp (-(p*t)*(a:ℝ)^2))) t := by
  unfold lifetime
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  have d := ((((hasDerivAt_id' t).const_mul p).neg.mul_const ((a:ℝ)^2)).exp.const_mul (2 / p))
  convert d using 1 <;> first | rfl | (simp only [Pi.neg_apply]; field_simp)

theorem dt_lifetime_two (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    HasDerivAt (lifetime A 2) (-avg (fun x => grad A t x ^ 2)) t := by
  simp only [sq]
  rw [avg_grad_mul_grad A hA, ← two_mul t]
  exact dt_lifetime A 2 (by norm_num) t

theorem dt_lifetime_three (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    HasDerivAt (lifetime A 3) (-avg (fun x => grad A t x * grad A (2*t) x)) t := by
  rw [avg_grad_mul_grad A hA, show t + 2*t = 3*t by ring]
  exact dt_lifetime A 3 (by norm_num) t

theorem dt_lifetime_four (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    HasDerivAt (lifetime A 4) (-avg (fun x => grad A (2*t) x ^ 2)) t := by
  simp only [sq]
  rw [avg_grad_mul_grad A hA, show 2*t + 2*t = 4*t by ring]
  exact dt_lifetime A 4 (by norm_num) t

end Chowla

end

/-! ## Chowla.Test -/

noncomputable section
namespace Chowla

def test (u X : ℝ → ℝ) (h x : ℝ) : ℝ := u x * X x / (u x + h)

theorem continuous_test {u X : ℝ → ℝ} {h : ℝ} (hu : Continuous u) (hX : Continuous X)
    (hpos : ∀ x, 0 < u x) (hh : 0 ≤ h) : Continuous (test u X h) :=
  (hu.mul hX).div (hu.add continuous_const) fun x => (add_pos_of_pos_of_nonneg (hpos x) hh).ne'

end Chowla

end

/-! ## Chowla.AverageSymmetry -/

/-! Measure-preserving operations on the circle and continuity of convolutions. -/

noncomputable section
namespace Chowla
open Function Real MeasureTheory Set

theorem avg_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  have hi : IntegrableOn (uncurry f) (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  unfold avg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral_intervalIntegral_swap hi]

theorem continuous_avg {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ}
    (hf : Continuous (uncurry f)) : Continuous (fun x => avg (f x)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 (2 * π)).div_const _

variable {f g : ℝ → ℝ}

theorem continuous_conv (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv f g) :=
  continuous_avg (f := fun x y => f (x - y) * g y)
    ((hf.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd))

theorem avg_sub_left (hf : Periodic f (2 * π)) (c : ℝ) :
    avg (fun x => f (c - x)) = avg f := by
  unfold avg
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using
    congrArg (fun a : ℝ => a / (2 * π)) (hf.intervalIntegral_add_eq (c - 2 * π) 0)

theorem avg_add_right (hf : Periodic f (2 * π)) (c : ℝ) :
    avg (fun x => f (x + c)) = avg f := by
  unfold avg
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) c,
    hf.intervalIntegral_add_eq c 0, zero_add]

theorem avg_neg (hf : Periodic f (2 * π)) :
    avg (fun x => f (-x)) = avg f := by
  simpa only [zero_sub] using avg_sub_left hf 0

theorem conv_comm (hf : Periodic f (2 * π)) (hg : Periodic g (2 * π)) :
    conv f g = conv g f := by
  funext x
  have h : Periodic (fun y => f (x - y) * g y) (2 * π) := by
    intro y
    simp only [← sub_sub, hf.sub_eq, hg y]
  unfold conv
  rw [← avg_sub_left h x]
  simp only [sub_sub_cancel, mul_comm]

end Chowla

end

/-! ## Chowla.Square -/

/-! The square on three phases. Integrate the three cyclic summands on
the plane x + y + z = 0 using its first two coordinates. -/

noncomputable section
namespace Chowla
open Real Function

private def pairAvg (f : ℝ → ℝ → ℝ) : ℝ := avg (fun x => avg (f x))

private def rotatePhase (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := f y (-x - y)

private theorem continuous_rotatePhase {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    Continuous (uncurry (rotatePhase f)) :=
  hf.comp₂ continuous_snd (continuous_fst.neg.sub continuous_snd)

private theorem pairAvg_rotate {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (hp : ∀ x, Periodic (f x) (2 * π)) :
    pairAvg (rotatePhase f) = pairAvg f := by
  unfold pairAvg
  rw [avg_swap (continuous_rotatePhase hf)]
  congr 1
  funext y
  have e : (fun x => rotatePhase f x y) = fun x => f y (-y - x) := by
    funext x
    unfold rotatePhase
    congr 1
    ring
  rw [e, avg_sub_left (hp y)]

private theorem pairAvg_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g)) :
    pairAvg (fun x y => f x y + g x y) = pairAvg f + pairAvg g := by
  unfold pairAvg
  rw [← avg_add (continuous_avg hf) (continuous_avg hg)]
  congr 1
  funext x
  exact avg_add (hf.comp₂ (continuous_const (y := x)) continuous_id)
    (hg.comp₂ (continuous_const (y := x)) continuous_id)

private theorem pairAvg_cyclic_nonneg {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (hp : ∀ x, Periodic (f x) (2 * π))
    (hp' : ∀ x, Periodic (fun y => f y x) (2 * π))
    (hn : ∀ x y, 0 ≤ f x y + f y (-x - y) + f (-x - y) x) :
    0 ≤ pairAvg f := by
  have hr := continuous_rotatePhase hf
  have hpr : ∀ x, Periodic (rotatePhase f x) (2 * π) := by
    intro x y
    unfold rotatePhase
    rw [← sub_sub]
    exact (hp' _ y).trans ((hp _).sub_eq _)
  have h : 0 ≤ pairAvg (fun x y => (f x y + rotatePhase f x y) + rotatePhase (rotatePhase f) x y) := by
    apply avg_nonneg
    intro x
    apply avg_nonneg
    intro y
    simp only [rotatePhase]
    rw [show -y - (-x - y) = x by ring]
    exact hn x y
  rw [pairAvg_add (f := fun x y => f x y + rotatePhase f x y) (g := rotatePhase (rotatePhase f))
    (hf.add hr) (continuous_rotatePhase hr), pairAvg_add hf hr,
    pairAvg_rotate hr hpr, pairAvg_rotate hf hp] at h
  linarith

private def phase (u ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ψ x ^ 2 / u x * (u (-x - y) * u y) + 2 * ψ x * (u (-x - y) * ψ y)

private theorem phase_periodic {u ψ : ℝ → ℝ} (hp : Periodic u (2 * π))
    (hψp : Periodic ψ (2 * π)) (x : ℝ) : Periodic (phase u ψ x) (2 * π) := by
  intro y
  unfold phase
  rw [← sub_sub, hp.sub_eq, hp y, hψp y]

private theorem phase_nonneg {u ψ : ℝ → ℝ} (hu : Continuous u) (hp : Periodic u (2 * π))
    (hpos : ∀ x, 0 < u x) (hψ : Continuous ψ) (hψp : Periodic ψ (2 * π)) :
    0 ≤ pairAvg (phase u ψ) := by
  have hne : ∀ x, u x ≠ 0 := fun x => (hpos x).ne'
  refine pairAvg_cyclic_nonneg ?_ (phase_periodic hp hψp) ?_ ?_
  · unfold uncurry phase
    fun_prop (disch := intro x; exact hne _)
  · intro x y
    change phase u ψ (y + 2 * π) x = phase u ψ y x
    unfold phase
    rw [show -(y + 2 * π) - x = -y - x - 2 * π by ring, hp.sub_eq, hp y, hψp y]
  · intro x y
    have hx := hpos x
    have hy := hpos y
    have hz := hpos (-x - y)
    calc
      0 ≤ u x * u y * u (-x - y) *
          (ψ x / u x + ψ y / u y + ψ (-x - y) / u (-x - y)) ^ 2 := by positivity
      _ = phase u ψ x y + phase u ψ y (-x - y) + phase u ψ (-x - y) x := by
        unfold phase
        rw [show -y - (-x - y) = x by ring, show -(-x - y) - x = y by ring]
        field_simp
        ring

/-- The three-phase inequality, first step of Section 3. -/
theorem three_phase {u ψ : ℝ → ℝ} (hu : Continuous u) (hp : Periodic u (2 * π))
    (he : ∀ x, u (-x) = u x) (hpos : ∀ x, 0 < u x)
    (hψ : Continuous ψ) (hψp : Periodic ψ (2 * π)) (hodd : ∀ x, ψ (-x) = -ψ x) :
    2 * avg (fun x => ψ x * conv u ψ x) ≤ avg (fun x => conv u u x * (ψ x)^2 / u x) := by
  have hne : ∀ x, u x ≠ 0 := fun x => (hpos x).ne'
  have h := phase_nonneg hu hp hpos hψ hψp
  have e : (fun x => avg (phase u ψ x)) =
      (fun x => conv u u x * ψ x ^ 2 / u x - 2 * (ψ x * conv u ψ x)) := by
    funext x
    rw [← avg_neg (phase_periodic hp hψp x)]
    have e' : (fun y => phase u ψ x (-y)) =
        (fun y => ψ x ^ 2 / u x * (u (x - y) * u y) - 2 * ψ x * (u (x - y) * ψ y)) := by
      funext y
      unfold phase
      rw [show -x - -y = -(x - y) by ring, he, he y, hodd y]
      ring
    rw [e', avg_sub (by fun_prop) (by fun_prop), avg_const_mul, avg_const_mul]
    unfold conv
    ring
  unfold pairAvg at h
  have hc : Continuous (fun x => conv u u x * ψ x ^ 2 / u x) :=
    ((continuous_conv hu hu).mul (hψ.pow 2)).div hu hne
  have hd : Continuous (fun x => 2 * (ψ x * conv u ψ x)) :=
    continuous_const.mul (hψ.mul (continuous_conv hu hψ))
  rw [e, avg_sub hc hd, avg_const_mul] at h
  exact sub_nonneg.mp h

/-- Set e = ψ − X. The identity h ψ²/u = −e ψ lets us combine
the tangent and cutoff costs in a single square. -/
private theorem upper_scalar {u v h : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hh : 0 ≤ h) (X g : ℝ) :
    (v + h) * (u * X / (u + h)) ^ 2 / u ≤
      v * X ^ 2 / u + 1/172 * X ^ 2 + 2/43 * (X*g) + 4/43 * g^2 +
      42 * (u * X / (u + h) - X) ^ 2 + 4 * ((u * X / (u + h) - X) * g) := by
  have hpos : 0 < u + h := by positivity
  rw [← sub_nonneg]
  calc
    0 ≤ v * X ^ 2 * h * (2 * u + h) / (u * (u + h) ^ 2) +
        (X + 4*g + 86 * (u * X / (u + h) - X)) ^ 2 / 172 := by positivity
    _ = _ := by field_simp; ring

/-- Constant-cutoff upper bound, with the mixed term charged to the
cutoff error using Young's inequality. -/
theorem upper {u X v g : ℝ → ℝ} {h : ℝ}
    (hu : Continuous u) (hp : Periodic u (2 * π)) (he : ∀ x, u (-x) = u x)
    (hpos : ∀ x, 0 < u x) (hX : Continuous X) (hXp : Periodic X (2 * π))
    (hXodd : ∀ x, X (-x) = -X x) (hv : Continuous v) (hnonnegV : ∀ x, 0 ≤ v x)
    (hh : 0 ≤ h) (hconv : conv u u = fun x => v x + h) (hg : Continuous g) :
    2 * avg (fun x => test u X h x * conv u (test u X h) x) ≤
      avg (fun x => v x * X x ^ 2 / u x) + (1/172) * avg (fun x => X x ^ 2) +
      (2/43) * avg (fun x => X x * g x) + (4/43) * avg (fun x => g x ^ 2) +
      42 * avg (fun x => (test u X h x - X x)^2) +
      4 * avg (fun x => (test u X h x - X x) * g x) := by
  have ht := continuous_test hu hX hpos hh
  have htp : Periodic (test u X h) (2 * π) := by
    intro x
    unfold test
    rw [hp x, hXp x]
  have hto : ∀ x, test u X h (-x) = -test u X h x := by
    intro x
    unfold test
    rw [he x, hXodd x, mul_neg, neg_div]
  apply (three_phase hu hp he hpos ht htp hto).trans
  have hne : ∀ x, u x ≠ 0 := fun x => (hpos x).ne'
  have hL := ((continuous_conv hu hu).mul (ht.pow 2)).div hu hne
  have hR₁ := (hv.mul (hX.pow 2)).div hu hne
  have hR₂ := (continuous_const (y := (1/172 : ℝ))).mul (hX.pow 2)
  have hR₃ := (continuous_const (y := (2/43 : ℝ))).mul (hX.mul hg)
  have hR₄ := (continuous_const (y := (4/43 : ℝ))).mul (hg.pow 2)
  have hR₅ := (continuous_const (y := (42 : ℝ))).mul ((ht.sub hX).pow 2)
  have hR₆ := (continuous_const (y := (4 : ℝ))).mul ((ht.sub hX).mul hg)
  have f₂ := hR₁.add hR₂
  have f₃ := f₂.add hR₃
  have f₄ := f₃.add hR₄
  have f₅ := f₄.add hR₅
  erw [← avg_const_mul, ← avg_const_mul, ← avg_const_mul, ← avg_const_mul, ← avg_const_mul,
    ← avg_add hR₁ hR₂, ← avg_add f₂ hR₃, ← avg_add f₃ hR₄, ← avg_add f₄ hR₅, ← avg_add f₅ hR₆]
  apply avg_le_avg hL (f₅.add hR₆)
  intro x
  change conv u u x * test u X h x ^ 2 / u x ≤ _
  rw [hconv]
  exact upper_scalar (hpos x) (hnonnegV x) hh (X x) (g x)

end Chowla

end

/-! ## Chowla.Balance -/

/-! The two bounds on the three-phase test give one monotonicity formula.
At the end only the lifetime at speed three has to be sent to zero. -/

noncomputable section
namespace Chowla
open Real Finset Filter Set
open scoped Topology

/-- Compare the upper bound for the cutoff test with the multiplier tangent
at the untruncated gradient. This estimate is pointwise in time. -/
theorem comparison (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) (hK : 1 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x) (t : ℝ) (ht : 0 ≤ t) :
    (84/43) * avg (fun x => grad A t x * grad A (2*t) x) ≤
      avg (fun x => heat A K (2*t) x * grad A t x ^ 2 / heat A K t x) +
      (1/172) * avg (fun x => grad A t x ^ 2) +
      (4/43) * avg (fun x => grad A (2*t) x ^ 2) +
      42 * avg (fun x => (test (heat A K t) (grad A t) (K^2-K) x - grad A t x)^2) := by
  have hh : 0 ≤ K^2-K := by nlinarith
  have hu := continuous_heat_x A K t
  have hg := continuous_grad_x A t
  have hψ := continuous_test hu hg (hp t ht) hh
  have hlow := tangent A hA K t (by linarith) _ hψ
  have hupp := upper hu (periodic_heat A K t) (even_heat A K t) (hp t ht) hg
    (periodic_grad A t) (odd_grad A t) (continuous_heat_x A K (2*t))
    (fun x => (hp (2*t) (by positivity) x).le) hh (conv_heat_heat A hA K t)
    (continuous_grad_x A (2*t))
  linarith only [hlow, hupp]

/-- Compare the remaining energies. Neither primitive needs any
regularity at infinity beyond its sign. -/
theorem balance (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) (hK : 1 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x)
    (D C : ℝ → ℝ) (hDc : ContinuousOn D (Ici 0)) (hCc : ContinuousOn C (Ici 0))
    (hDp : ∀ t, 0 ≤ t → 0 ≤ D t) (hCp : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hD : ∀ t, 0 < t → DifferentiableAt ℝ D t ∧
      avg (fun x => heat A K (2*t) x * grad A t x ^ 2 / heat A K t x) ≤ -deriv D t)
    (hC : ∀ t, 0 < t → HasDerivAt C
      (-avg (fun x => (test (heat A K t) (grad A t) (K^2-K) x - grad A t x)^2)) t) :
    (5/4 : ℝ) * A.card ≤ D 0 + 42 * C 0 := by
  let B := fun t => D t + 1/172 * lifetime A 2 t + 4/43 * lifetime A 4 t +
    42 * C t - 84/43 * lifetime A 3 t
  have hBc : ContinuousOn B (Ici 0) :=
    (((hDc.add (continuousOn_const.mul (continuous_lifetime A 2).continuousOn)).add
      (continuousOn_const.mul (continuous_lifetime A 4).continuousOn)).add
        (continuousOn_const.mul hCc)).sub (continuousOn_const.mul
          (continuous_lifetime A 3).continuousOn)
  have hBd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ B t ∧ deriv B t ≤ 0 := by
    have hd := (((((hD t ht).1.hasDerivAt.add ((dt_lifetime_two A hA t).const_mul (1/172))).add
      ((dt_lifetime_four A hA t).const_mul (4/43))).add ((hC t ht).const_mul 42)).sub
      ((dt_lifetime_three A hA t).const_mul (84/43)))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show deriv B t = _ from hd.deriv]
    linarith only [(hD t ht).2, comparison A hA K hK hp t ht.le]
  have hmono : AntitoneOn B (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hBc
    · rw [interior_Ici]
      exact fun t ht => (hBd t ht).1.differentiableWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hBd t ht).2
  have hn : 0 ≤ B 0 := by
    have hl : Tendsto (fun t => -(84/43 * lifetime A 3 t)) atTop (𝓝 0) := by
      simpa using ((lifetime_limit A hA (p := 3) (by norm_num)).const_mul (84/43)).neg
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply le_trans _ (hmono (self_mem_Ici) ht ht)
    dsimp only [B]
    linarith only [hDp t ht, hCp t ht, lifetime_nonneg A (p := 2) (by norm_num) t,
      lifetime_nonneg A (p := 4) (by norm_num) t]
  simp only [B, lifetime_zero] at hn
  linarith only [hn]

end Chowla

end

/-! ## Chowla.Parametric -/

noncomputable section
namespace Chowla
open Real Set MeasureTheory Filter

theorem continuousOn_avg {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun t => avg (f t)) (Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  have hc : Continuous (Function.uncurry (fun t : Ici (0:ℝ) => f t)) := by
    apply hf.comp_continuous (f := fun z : Ici (0:ℝ) × ℝ => ((z.1 : ℝ), z.2))
    · fun_prop
    · exact fun z => ⟨z.1.property, mem_univ _⟩
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hc (continuous_const (y := 2 * π))).div_const _

theorem continuous_space_of_continuousOn {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) : Continuous (f t) := by
  exact hf.comp_continuous (f := fun x : ℝ => (t, x))
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ _⟩)

theorem hasDerivAt_avg {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ univ))
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => avg (f s)) (avg (g t)) t := by
  let I := Icc (t/2) (2*t)
  have hI : I ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  have hp : ∀ s ∈ I, 0 < s := fun s hs => lt_of_lt_of_le (by linarith : 0 < t/2) hs.1
  have hcs : ContinuousOn (Function.uncurry g) (I ×ˢ uIcc 0 (2*π)) :=
    hg.mono fun z hz => ⟨(hp _ hz.1).le, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hcs
  have hm : ∀ᶠ s in nhds t, AEStronglyMeasurable (f s) (volume.restrict (uIoc 0 (2 * π))) :=
    eventually_of_mem hI fun s hs =>
      (continuous_space_of_continuousOn hf (hp _ hs).le).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C) hI hm
    ((continuous_space_of_continuousOn hf ht.le).intervalIntegrable _ _)
    (continuous_space_of_continuousOn hg ht.le).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => hC (s, x) ⟨hs, uIoc_subset_uIcc hx⟩)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun x _ s hs => hd s (hp s hs) x)).2.div_const _

end Chowla

end

/-! ## Chowla.Cutoff -/

/-! Constant-cutoff dissipation along the heat equation. The potential
Φₕ has derivative ha/(a+h) and second derivative h²/(a+h)². -/

noncomputable section
namespace Chowla
open Real Set Function

variable (A : Finset ℕ) (K h : ℝ)

private def density (t x : ℝ) : ℝ :=
  h * heat A K t x - h ^ 2 * log (1 + heat A K t x / h)

private def rate (t x : ℝ) : ℝ :=
  h * heat A K t x / (heat A K t x + h) * lap A t x

/-- The mean of the cutoff potential. -/
def cutoffEnergy (t : ℝ) : ℝ := avg (density A K h t)

variable (hh : 0 < h) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x)
include hh hp

private theorem continuousOn_density :
    ContinuousOn (uncurry (density A K h)) (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A K).continuousOn
  have hl : ContinuousOn (fun z : ℝ × ℝ => log (1 + heat A K z.1 z.2 / h)) (Ici 0 ×ˢ univ) := by
    apply (continuousOn_const.add (hc.div_const h)).log
    intro z hz
    exact (add_pos zero_lt_one (div_pos (hp z.1 hz.1 z.2) hh)).ne'
  exact (continuousOn_const.mul hc).sub (continuousOn_const.mul hl)

private theorem continuousOn_rate :
    ContinuousOn (uncurry (rate A K h)) (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A K).continuousOn
  exact ((continuousOn_const.mul hc).div (hc.add continuousOn_const)
    (fun z hz => (add_pos (hp z.1 hz.1 z.2) hh).ne')).mul (continuous_lap A).continuousOn

theorem continuousOn_cutoffEnergy : ContinuousOn (cutoffEnergy A K h) (Ici 0) :=
  continuousOn_avg (continuousOn_density A K h hh hp)

theorem cutoffEnergy_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cutoffEnergy A K h t := by
  apply avg_nonneg
  intro x
  unfold density
  have hx := hp t ht x
  apply sub_nonneg.mpr
  calc
    _ ≤ h ^ 2 * ((1 + heat A K t x / h) - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem cutoffEnergy_le : cutoffEnergy A K h 0 ≤ h * avg (heat A K 0) := by
  rw [← avg_const_mul]
  apply avg_le_avg
    (continuous_space_of_continuousOn (continuousOn_density A K h hh hp) le_rfl)
    (continuous_const.mul (continuous_heat_x A K 0))
  intro x
  unfold density
  have hx := hp 0 le_rfl x
  exact sub_le_self _ (mul_nonneg (sq_nonneg _)
    (log_nonneg (le_add_of_nonneg_right (div_nonneg hx.le hh.le))))

private theorem dt_density (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => density A K h s x) (rate A K h t x) t := by
  have hd := dt_heat A K t x
  have hu := hp t ht.le x
  have hne : 1 + heat A K t x / h ≠ 0 := by positivity
  have hdlog := (((hd.div_const h).const_add 1).log hne).const_mul (h^2)
  unfold density rate
  convert (hd.const_mul h).sub hdlog using 1 <;> first | rfl | field_simp; ring

private theorem dx_flux (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y => h * heat A K t y / (heat A K t y + h) * grad A t y)
      (rate A K h t x + (test (heat A K t) (grad A t) h x - grad A t x)^2) x := by
  have hu := hp t ht x
  have hd := dx_heat A K t x
  have hne : heat A K t x + h ≠ 0 := by positivity
  have hd' := ((hd.const_mul h).fun_div (hd.add_const h) hne).fun_mul (dx_grad A t x)
  unfold rate test
  convert hd' using 1 <;> first | rfl | field_simp; ring

/-- The spatial boundary contribution vanishes by periodicity. -/
private theorem integrated_rate (t : ℝ) (ht : 0 ≤ t) :
    avg (rate A K h t) =
      -avg (fun x => (test (heat A K t) (grad A t) h x - grad A t x)^2) := by
  have hr := continuous_space_of_continuousOn (continuousOn_rate A K h hh hp) ht
  have hg := continuous_grad_x A t
  have hd : Continuous (fun x => (test (heat A K t) (grad A t) h x - grad A t x)^2) :=
    ((continuous_test (continuous_heat_x A K t) hg (hp t ht) hh.le).sub hg).pow 2
  have hu0 : heat A K t (2 * π) = heat A K t 0 := by simpa using periodic_heat A K t 0
  have hg0 : grad A t (2 * π) = grad A t 0 := by simpa using periodic_grad A t 0
  rw [eq_neg_iff_add_eq_zero, ← avg_add hr hd]
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => dx_flux A K h hh hp t ht x) ((hr.add hd).intervalIntegrable _ _),
    hu0, hg0, sub_self, zero_div]

theorem dt_cutoffEnergy (t : ℝ) (ht : 0 < t) :
    HasDerivAt (cutoffEnergy A K h)
      (-avg (fun x => (test (heat A K t) (grad A t) h x - grad A t x)^2)) t := by
  rw [← integrated_rate A K h hh hp t ht.le]
  exact hasDerivAt_avg (continuousOn_density A K h hh hp) (continuousOn_rate A K h hh hp)
    (dt_density A K h hh hp) ht

end Chowla

end

/-! ## Chowla.Simpson -/

/-! A Simpson upper bound for a decreasing exponential. -/
noncomputable section
namespace Chowla
open Real Set

private lemma from_zero (f g : ℝ → ℝ) (h : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0, h]
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f g h0
    (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
    (fun y _ => hd y)
  have hgc := hg c hc.1.le
  rw [e, h, sub_zero, sub_zero] at hgc
  simpa using (le_div_iff₀ h0).mp hgc

private lemma exp_aux (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (x-3)*exp (2*x) + 4*x*exp x + x+3 := by
  apply from_zero (fun y => (y-3)*exp (2*y) + 4*y*exp y + y+3)
    (fun y => (2*y-5)*exp (2*y) + 4*(y+1)*exp y + 1) _ _ _ x hx
  · norm_num
  · intro y
    convert ((((((hasDerivAt_id' y).sub_const 3).mul
      ((hasDerivAt_id' y).const_mul 2).exp).add
      (((hasDerivAt_id' y).const_mul 4).mul (Real.hasDerivAt_exp y))).add
      (hasDerivAt_id' y)).add_const 3) using 1 <;> first | rfl | ring
  · apply from_zero _
      (fun y => 4 * exp y * ((y-2)*exp y + y+2))
    · norm_num
    · intro y
      have e : exp (2*y) = exp y * exp y := by rw [two_mul, exp_add]
      convert ((((((hasDerivAt_id' y).const_mul 2).sub_const 5).mul
        ((hasDerivAt_id' y).const_mul 2).exp).add
        ((((hasDerivAt_id' y).add_const 1).const_mul 4).mul
        (Real.hasDerivAt_exp y))).add_const 1) using 1 <;> first | rfl | rw [e]; ring
    · intro y hy
      apply mul_nonneg (by positivity)
      apply from_zero (fun z => (z-2)*exp z + z+2) (fun z => (z-1)*exp z + 1) _ _ _ y hy
      · norm_num
      · intro z
        convert (((((hasDerivAt_id' z).sub_const 2).mul (Real.hasDerivAt_exp z)).add
          (hasDerivAt_id' z)).add_const 2) using 1 <;> first | rfl | ring
      · apply from_zero _ (fun z => z * exp z)
        · norm_num
        · intro z
          convert ((((hasDerivAt_id' z).sub_const 1).mul
            (Real.hasDerivAt_exp z)).add_const 1) using 1 <;> first | rfl | ring
        · intro z hz
          positivity

theorem simpson {y : ℝ} (hy : 0 ≤ y) :
    6 * (1 - Real.exp (-y)) ≤ y * (1 + 4 * Real.exp (-y/2) + Real.exp (-y)) := by
  have h := mul_nonneg (exp_aux (y/2) (by positivity)) (exp_pos (-y)).le
  rw [add_mul, add_mul, add_mul, mul_assoc, ← exp_add, mul_assoc, ← exp_add,
    show 2*(y/2) + -y = 0 by ring, show y/2 + -y = -y/2 by ring, exp_zero] at h
  linarith

end Chowla

end

/-! ## Chowla.Modal -/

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

end

/-! ## Chowla.DiagonalFlux -/

/-!
A local form of the two-time diagonal estimate. The spatial derivative
integrates to zero on the circle, and the temporal derivative is kept
in the energy. The two square terms encode the curvature bound and
the tail estimate, respectively.
-/

noncomputable section
namespace Chowla.Diagonal
open Real Set

/-- Time component of the divergence. -/
def correction (t u X : ℝ) : ℝ := t^2 * X^4 / u^2 / 9

def correctionDt (t u X A Z : ℝ) : ℝ :=
  2/9 * t * X^4 / u^2 + 4/9 * t^2 * X^3 * Z / u^2 - 2/9 * t^2 * X^4 * A / u^3

/-- Space component of the divergence. -/
def flux (t u X A Z : ℝ) : ℝ :=
  46/81 * t * (X^3 / u) +
  2/9 * t^2 * (X^2 * Z / u + X^3 * A / u^2 - X^5 / u^3)

def fluxDx (t u X A Z D : ℝ) : ℝ :=
  46/81 * t * (3*X^2*A/u - X^4/u^2) +
  2/9 * t^2 * (X^2*D/u + 2*X*A*Z/u + 3*X^2*A^2/u^2 - 7*X^4*A/u^3 + 3*X^6/u^4)

/-- The remaining expression is diagonal in the Fourier variables. -/
def quad (t X Z R : ℝ) : ℝ :=
  607/486 * (X*X) + (22/81 * t) * (X*Z) + (2/27 * t^2) * (Z*Z) + (81/8/t) * (R*R)

def remainder (t u w A D : ℝ) : ℝ := w - u - 8/9 * t * A - 2/9 * t^2 * D

set_option maxHeartbeats 3000000 in
theorem local_estimate (t u w X A Z D : ℝ) (ht : 0 < t) (hu : 0 < u) :
    w * X^2 / u ≤ quad t X Z (remainder t u w A D) + fluxDx t u X A Z D
      - correctionDt t u X A Z := by
  have h₁ : 0 ≤ 2/3 * (t * (X*A/u - X^3/u^2 + Z/3) + 11/18 * X)^2 := by positivity
  have h₂ : 0 ≤ 2/81 * t * (X^2/u - 81/4 * (remainder t u w A D)/t)^2 := by positivity
  rw [← sub_nonneg]
  convert add_nonneg h₁ h₂ using 1 <;> first | rfl |
    (unfold quad fluxDx correctionDt remainder; field_simp; ring)

set_option maxHeartbeats 1000000 in
theorem correction_deriv {f g : ℝ → ℝ} {t a z : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g z t) (hp : 0 < f t) :
    HasDerivAt (fun s => correction s (f s) (g s)) (correctionDt t (f t) (g t) a z) t := by
  have d := ((((hasDerivAt_id' t).fun_pow 2).fun_mul (hg.fun_pow 4)).fun_div
    (hf.fun_pow 2) (by positivity)).div_const 9
  convert d using 1 <;> first | rfl | (unfold correctionDt; norm_num; field_simp)

set_option maxHeartbeats 2000000 in
theorem flux_deriv {f g a z : ℝ → ℝ} {x d : ℝ} (t : ℝ)
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g (a x) x)
    (ha : HasDerivAt a (z x) x) (hz : HasDerivAt z d x) (hp : 0 < f x) :
    HasDerivAt (fun y => flux t (f y) (g y) (a y) (z y))
      (fluxDx t (f x) (g x) (a x) (z x) d) x := by
  have d₁ := ((hg.fun_pow 3).fun_div hf hp.ne').const_mul (46/81*t)
  have d₂ := ((hg.fun_pow 2).fun_mul hz).fun_div hf hp.ne'
  have d₃ := ((hg.fun_pow 3).fun_mul ha).fun_div (hf.fun_pow 2) (by positivity)
  have d₄ := (hg.fun_pow 5).fun_div (hf.fun_pow 3) (by positivity)
  convert (d₁.add (((d₂.add d₃).sub d₄).const_mul (2/9*t^2))) using 1 <;>
    first | rfl | (unfold fluxDx; norm_num; field_simp; ring)

end Chowla.Diagonal

end

/-! ## Chowla.DiagonalEnergy -/

/-!
The energy on the time half-line is a finite Fourier sum plus the
nonnegative time component of the local divergence. The initial value of
the divergence term vanishes identically.
-/

noncomputable section
namespace Chowla
open Real Set Function Diagonal

variable (A : Finset ℕ) (K : ℝ)

/-- A decreasing majorant for the future contribution of the diagonal
term at doubled heat time. -/
def diagonalEnergy (t : ℝ) : ℝ :=
  (∑ a ∈ A, 2 * mode (t * (a : ℝ)^2)) +
  avg (fun x => correction t (heat A K t x) (grad A t x))

theorem diagonalEnergy_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ diagonalEnergy A K t := by
  unfold diagonalEnergy
  refine add_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (by norm_num) (mode_nonneg (mul_nonneg ht (sq_nonneg _)))) (avg_nonneg ?_)
  intro x
  unfold correction
  positivity

theorem diagonalEnergy_initial :
    diagonalEnergy A K 0 = 316199/544320 * (2 * (A.card : ℝ)) := by
  simp only [diagonalEnergy, correction, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
    avg_const, add_zero, mode_zero, Finset.sum_const, nsmul_eq_mul]
  ring

theorem diagonalEnergy_le :
    diagonalEnergy A K 0 ≤ 7/12 * (2 * (A.card : ℝ)) := by
  rw [diagonalEnergy_initial]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem mode_sum_deriv (t : ℝ) :
    HasDerivAt (fun s => ∑ a ∈ A, 2 * mode (s * (a : ℝ)^2))
      (-(∑ a ∈ A, 2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2)) t := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  convert ((mode_deriv (t * (a:ℝ)^2)).comp t
    ((hasDerivAt_id' t).mul_const ((a:ℝ)^2))).const_mul 2 using 1 <;> first | rfl | ring

variable (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x)
include hp

private theorem continuousOn_correction :
    ContinuousOn (uncurry (fun t x => correction t (heat A K t x) (grad A t x)))
      (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A K).continuousOn
  exact (((continuous_fst.continuousOn.pow 2).mul ((continuous_grad A).continuousOn.pow 4)).div
    (hc.pow 2) (fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne')).div_const _

private theorem continuousOn_correctionDt :
    ContinuousOn (uncurry (fun t x =>
      correctionDt t (heat A K t x) (grad A t x) (lap A t x) (third A t x)))
      (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A K).continuousOn
  have hg : ContinuousOn (uncurry (grad A)) (Ici 0 ×ˢ (univ : Set ℝ)) :=
    (continuous_grad A).continuousOn
  have ht : ContinuousOn (fun z : ℝ × ℝ => z.1) (Ici 0 ×ˢ univ) := continuous_fst.continuousOn
  have hne : ∀ n : ℕ, ∀ z ∈ Ici (0:ℝ) ×ˢ (univ : Set ℝ),
      uncurry (heat A K) z ^ n ≠ 0 :=
    fun n z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'
  exact ((((continuousOn_const.mul ht).mul (hg.pow 4)).div (hc.pow 2) (hne 2)).add
    ((((continuousOn_const.mul (ht.pow 2)).mul (hg.pow 3)).mul
      (continuous_third A).continuousOn).div (hc.pow 2) (hne 2))).sub
    ((((continuousOn_const.mul (ht.pow 2)).mul (hg.pow 4)).mul
      (continuous_lap A).continuousOn).div (hc.pow 3) (hne 3))

theorem continuousOn_diagonalEnergy : ContinuousOn (diagonalEnergy A K) (Ici 0) := by
  have hm : Continuous (fun t => ∑ a ∈ A, 2 * mode (t * (a : ℝ)^2)) :=
    continuous_iff_continuousAt.mpr fun t => (mode_sum_deriv A t).continuousAt
  exact hm.continuousOn.add (continuousOn_avg (continuousOn_correction A K hp))

theorem dt_diagonalEnergy (t : ℝ) (ht : 0 < t) :
    HasDerivAt (diagonalEnergy A K)
      (-(∑ a ∈ A, 2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2) +
        avg (fun x => correctionDt t (heat A K t x) (grad A t x) (lap A t x) (third A t x))) t := by
  exact (mode_sum_deriv A t).add (hasDerivAt_avg (continuousOn_correction A K hp)
    (continuousOn_correctionDt A K hp)
    (fun s hs x => correction_deriv (dt_heat A K s x) (dt_grad A s x) (hp s hs.le x)) ht)

theorem differentiableAt_diagonalEnergy (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ (diagonalEnergy A K) t :=
  (dt_diagonalEnergy A K hp t ht).differentiableAt

end Chowla

end

/-! ## Chowla.DiagonalSpace -/

/-! At each positive time, integration of the local estimate removes the
spatial flux by periodicity. The time derivative is kept for the final
energy comparison. -/

noncomputable section
namespace Chowla.Diagonal
open Real

variable (A : Finset ℕ) (K t : ℝ)

private theorem continuous_fluxDx (hp : ∀ x, 0 < heat A K t x) :
    Continuous (fun x => fluxDx t (heat A K t x) (grad A t x) (lap A t x)
      (third A t x) (fourth A t x)) := by
  have hu := continuous_heat_x A K t
  have hg := continuous_grad_x A t
  have hl := continuous_lap_x A t
  have hz := continuous_third_x A t
  have hd := continuous_fourth_x A t
  unfold fluxDx
  fun_prop (disch := intro x; have := hp x; positivity)

theorem avg_fluxDx_zero (hp : ∀ x, 0 < heat A K t x) :
    avg (fun x => fluxDx t (heat A K t x) (grad A t x) (lap A t x)
      (third A t x) (fourth A t x)) = 0 := by
  have hu : heat A K t (2*π) = heat A K t 0 := by simpa using periodic_heat A K t 0
  have hg : grad A t (2*π) = grad A t 0 := by simpa using periodic_grad A t 0
  have hl : lap A t (2*π) = lap A t 0 := by simpa using periodic_lap A t 0
  have hz : third A t (2*π) = third A t 0 := by simpa using periodic_third A t 0
  have hder (x : ℝ) := flux_deriv (g := grad A t) (a := lap A t) (z := third A t) t
    (dx_heat A K t x) (dx_grad A t x) (dx_lap A t x) (dx_third A t x) (hp x)
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    ((continuous_fluxDx A K t hp).intervalIntegrable _ _), hu, hg, hl, hz, sub_self, zero_div]


theorem avg_local_estimate (ht : 0 < t) (hp : ∀ x, 0 < heat A K t x) :
    avg (fun x => heat A K (2*t) x * grad A t x ^ 2 / heat A K t x) ≤
    avg (fun x => quad t (grad A t x) (third A t x)
      (remainder t (heat A K t x) (heat A K (2*t) x) (lap A t x) (fourth A t x))) -
    avg (fun x => correctionDt t (heat A K t x) (grad A t x) (lap A t x) (third A t x)) := by
  have hu := continuous_heat_x A K t
  have hw := continuous_heat_x A K (2*t)
  have hg := continuous_grad_x A t
  have hl := continuous_lap_x A t
  have hz := continuous_third_x A t
  have hd := continuous_fourth_x A t
  have hq : Continuous (fun x => quad t (grad A t x) (third A t x)
      (remainder t (heat A K t x) (heat A K (2*t) x) (lap A t x) (fourth A t x))) := by
    unfold quad remainder
    fun_prop
  have hc : Continuous (fun x =>
      correctionDt t (heat A K t x) (grad A t x) (lap A t x) (third A t x)) := by
    unfold correctionDt
    fun_prop (disch := intro x; have := hp x; positivity)
  have hf := continuous_fluxDx A K t hp
  have hleft := (hw.mul (hg.pow 2)).div hu (fun x => (hp x).ne')
  have h := avg_le_avg hleft ((hq.add hf).sub hc)
    (fun x => local_estimate _ _ _ _ _ _ _ ht (hp x))
  erw [avg_sub (hq.add hf) hc, avg_add hq hf, avg_fluxDx_zero A K t hp, add_zero] at h
  exact h

end Chowla.Diagonal

end

/-! ## Chowla.DiagonalSpatial -/

/-! Orthogonal expansion of the quadratic terms in the two-time estimate. -/
noncomputable section
namespace Chowla.Diagonal
open Real Finset

private def xCoeff (t : ℝ) (a : ℕ) : ℝ := -(2 * exp (-t * (a:ℝ)^2) * (a:ℝ))
private def zCoeff (t : ℝ) (a : ℕ) : ℝ := 2 * exp (-t * (a:ℝ)^2) * (a:ℝ)^3
private def rCoeff (t : ℝ) (a : ℕ) : ℝ :=
  2 * exp (-t * (a:ℝ)^2) * residual (t * (a:ℝ)^2)

private theorem remainder_expansion (A : Finset ℕ) (K t x : ℝ) :
    remainder t (heat A K t x) (heat A K (2*t) x) (lap A t x) (fourth A t x) =
      ∑ a ∈ A, rCoeff t a * cos ((a:ℝ)*x) := by
  unfold remainder heat lap fourth
  simp only [add_sub_add_left_eq_sub, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold rCoeff residual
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

private theorem one_mode (t : ℝ) (ht : 0 < t) (a : ℕ) (ha : 0 < a) :
    607/486 * (xCoeff t a * xCoeff t a / 2) +
        (22/81 * t) * (xCoeff t a * zCoeff t a / 2) +
        (2/27 * t^2) * (zCoeff t a * zCoeff t a / 2) +
        (81/8/t) * (rCoeff t a * rCoeff t a / 2)
      ≤ 2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2 := by
  have hy : 0 < t * (a:ℝ)^2 := by positivity
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_bound hy) (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (a:ℝ))
  refine le_trans (le_of_eq ?_) h
  unfold xCoeff zCoeff rCoeff
  rw [neg_mul]
  field_simp
  ring

theorem avg_quad (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) (ht : 0 < t) :
    avg (fun x => quad t (grad A t x) (third A t x)
      (remainder t (heat A K t x) (heat A K (2*t) x) (lap A t x) (fourth A t x))) ≤
        ∑ a ∈ A, 2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2 := by
  simp only [remainder_expansion]
  rw [split_quad t (continuous_grad_x A t) (continuous_third_x A t)
    (R := fun x => ∑ a ∈ A, rCoeff t a * cos ((a:ℝ)*x)) (by fun_prop)]
  unfold grad third
  erw [avg_sin_sum_mul_sin_sum A hA (xCoeff t) (xCoeff t),
    avg_sin_sum_mul_sin_sum A hA (xCoeff t) (zCoeff t),
    avg_sin_sum_mul_sin_sum A hA (zCoeff t) (zCoeff t),
    avg_cos_sum_mul_cos_sum A hA (rCoeff t) (rCoeff t)]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a ha => one_mode t ht a (hA a ha)

end Chowla.Diagonal

end

/-! ## Chowla.Diagonal -/

/-!
# Diagonal term at doubled heat time

The inequality is local in time. The explicit potential makes the
endpoint at zero accessible by continuity, with no differentiability
required there. It is nonnegative at every finite terminal time.
-/
noncomputable section
namespace Chowla
open Diagonal

theorem diagonal (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x) (t : ℝ) (ht : 0 < t) :
    avg (fun x => heat A K (2*t) x * grad A t x ^ 2 / heat A K t x)
      ≤ -deriv (diagonalEnergy A K) t := by
  rw [(dt_diagonalEnergy A K hp t ht).deriv, neg_add, neg_neg, ← sub_eq_add_neg]
  exact (avg_local_estimate A K t ht (hp t ht.le)).trans
    (sub_le_sub (avg_quad A hA K t ht) le_rfl)

end Chowla

end

/-! ## Chowla.Positivity -/

/-!
# Comparison principle for finite cosine polynomials

At time t ≥ 0 the value at x equals the expectation of the initial
polynomial under the real Gaussian of mean x and variance 2t. This also
covers the possibly degenerate Gaussian at t = 0.
-/

noncomputable section
namespace Chowla
open Real MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma gaussian_cos (a x t : ℝ) (ht : 0 ≤ t) :
    (∫ y : ℝ, cos (a*y) ∂gaussianReal x ⟨2*t, by positivity⟩) =
      exp (-t * a^2) * cos (a*x) := by
  let v : ℝ≥0 := ⟨2*t, by positivity⟩
  have hint : Integrable (fun y : ℝ => Complex.exp ((a:ℂ) * y * Complex.I)) (gaussianReal x v) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall (fun y => ?_))
    simp [Complex.norm_exp]
  have he := integral_re hint
  simp only [← charFun_apply_real, charFun_gaussianReal, RCLike.re_to_complex,
    Complex.exp_re] at he
  have hv : (v : ℝ) = 2*t := rfl
  simp [hv, pow_two, Complex.mul_re, Complex.mul_im] at he
  rw [show -(2*t*(a*a)/2) = -t * a^2 by ring] at he
  exact he

private lemma cos_int (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℕ) :
    Integrable (fun y : ℝ => 2 * cos ((a:ℝ)*y)) μ := by
  apply Integrable.const_mul
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall (fun y => ?_))
  exact (Real.norm_eq_abs _).le.trans (abs_cos_le_one _)

theorem heat_gaussian (A : Finset ℕ) (K t x : ℝ) (ht : 0 ≤ t) :
    heat A K t x = ∫ y : ℝ, heat A K 0 y ∂gaussianReal x ⟨2*t, by positivity⟩ := by
  unfold heat
  simp only [neg_zero, zero_mul, exp_zero, mul_one]
  let μ := gaussianReal x ⟨2*t, by positivity⟩
  have hi := fun (a : ℕ) (_ : a ∈ A) => cos_int μ a
  rw [integral_add (integrable_const _) (integrable_finsetSum A hi), integral_finsetSum A hi]
  simp only [μ, integral_const, probReal_univ, one_smul, integral_const_mul, gaussian_cos _ x t ht,
    mul_assoc]

theorem heat_lb (A : Finset ℕ) (K b : ℝ) (hb : ∀ x, b ≤ heat A K 0 x)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : b ≤ heat A K t x := by
  rw [heat_gaussian A K t x ht]
  let μ := gaussianReal x ⟨2*t, by positivity⟩
  have hi : Integrable (heat A K 0) μ := by
    unfold heat
    simp only [neg_zero, zero_mul, exp_zero, mul_one]
    exact (integrable_const _).add (integrable_finsetSum A (fun a _ => cos_int μ a))
  simpa [μ] using integral_mono (integrable_const b) hi hb

end Chowla

end

/-! ## Chowla.Main -/

/-! # Chowla's cosine problem via the constant cutoff -/
noncomputable section
namespace Chowla
open Finset Real Set Filter
open scoped Topology

/-- The main comparison at a strictly positive shift. -/
theorem strict_shift_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hK : 1 < K) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x) :
    (A.card : ℝ) ≤ 477 * ((K^2-K) * K) := by
  have hh : 0 < K^2-K := by nlinarith
  have he := balance A hA K hK hp (diagonalEnergy A K) (cutoffEnergy A K (K^2-K))
    (continuousOn_diagonalEnergy A K hp) (continuousOn_cutoffEnergy A K _ hh hp)
    (diagonalEnergy_nonneg A K) (cutoffEnergy_nonneg A K _ hh hp)
    (fun t ht => ⟨differentiableAt_diagonalEnergy A K hp t ht, diagonal A hA K hp t ht⟩)
    (dt_cutoffEnergy A K _ hh hp)
  have hc := cutoffEnergy_le A K _ hh hp
  rw [avg_heat A hA] at hc
  rw [diagonalEnergy_initial] at he
  linarith only [he, hc, show 0 ≤ (A.card : ℝ) by positivity]

/-- A closed inequality for every constant making the initial sum nonnegative.
The right limit allows zeros of the shifted sum and handles K = 1. -/
theorem shift_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty)
    (K : ℝ) (hK : ∀ x, 0 ≤ heat A K 0 x) :
    (A.card : ℝ) ≤ 477 * ((K^2-K) * K) := by
  have h1 := one_le_shift A hA hne K hK
  have hc : Continuous (fun s : ℝ => 477 * ((s^2-s)*s)) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi K) (x := K))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hks : K < s := hs
  apply strict_shift_bound A hA s (h1.trans_lt hks)
  have hlo : ∀ x, s-K ≤ heat A s 0 x := by
    intro x
    have hx := hK x
    unfold heat at hx ⊢
    linarith
  exact fun t ht x => (sub_pos.mpr hks).trans_le (heat_lb A s (s-K) hlo t ht x)

/-- The cosine polynomial, with the phase normalized to period one. -/
def cosineSum (A : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ A, Real.cos (2 * Real.pi * (a : ℝ) * x)

theorem heat_zero (A : Finset ℕ) (K x : ℝ) :
    heat A K 0 x = K + 2 * cosineSum A (x / (2 * π)) := by
  unfold heat cosineSum
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [neg_zero, zero_mul, exp_zero, mul_one,
    show 2 * π * (a:ℝ) * (x / (2 * π)) = (a:ℝ) * x by field_simp]

/-- Explicit uniform lower bound for the depth of a negative value. -/
theorem chowla_cosine (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x : ℝ, cosineSum A x ≤ -(1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  let R := (A.card : ℝ) ^ (1/3 : ℝ)
  let K := 2/16 * R
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hR : R^3 = (A.card : ℝ) := by
    simpa [R, one_div] using Real.rpow_inv_natCast_pow hn.le (by decide : (3:ℕ) ≠ 0)
  have hk : K^3 = 8/4096 * (A.card : ℝ) := by
    dsimp only [K]
    rw [mul_pow, hR]
    ring
  by_contra! h
  have h0 : ∀ x, 0 ≤ heat A K 0 x := by
    intro x
    rw [heat_zero]
    have h' : -(1/16 : ℝ)*R < cosineSum A (x / (2*π)) := h _
    dsimp only [K]
    linarith only [h']
  nlinarith only [shift_bound A hA hne K h0, hk, hn, sq_nonneg K]

end Chowla

end

/-! ## Chowla.Circle -/

/-! The theorem on the compact quotient ℝ/ℤ, with an attained minimum. -/
noncomputable section
namespace Chowla
open Real Set

theorem cosineSum_periodic (A : Finset ℕ) : Function.Periodic (cosineSum A) 1 := by
  intro x
  unfold cosineSum
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add, mul_one, mul_comm (2 * π) (a:ℝ), cos_add_nat_mul_two_pi]

/-- The one-periodic cosine sum descends to the additive circle. -/
def circleCosineSum (A : Finset ℕ) : AddCircle (1:ℝ) → ℝ := (cosineSum_periodic A).lift

@[simp] theorem circleCosineSum_coe (A : Finset ℕ) (x : ℝ) :
    circleCosineSum A x = cosineSum A x :=
  (cosineSum_periodic A).lift_coe x

theorem continuous_circleCosineSum (A : Finset ℕ) : Continuous (circleCosineSum A) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
  change Continuous (cosineSum A)
  unfold cosineSum
  fun_prop

theorem chowla_circle_min (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x : AddCircle (1:ℝ), (∀ y, circleCosineSum A x ≤ circleCosineSum A y) ∧
      circleCosineSum A x ≤ -(1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_circleCosineSum A).continuousOn
  obtain ⟨y, hy⟩ := chowla_cosine A hA hne
  have hmin := isMinOn_univ_iff.mp hx
  exact ⟨x, hmin, (hmin y).trans (by simpa only [circleCosineSum_coe] using hy)⟩

theorem chowla_interval_min (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x ∈ Ico (0:ℝ) 1, (∀ y, cosineSum A x ≤ cosineSum A y) ∧
      cosineSum A x ≤ -(1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨z, hmin, hz⟩ := chowla_circle_min A hA hne
  let x := AddCircle.equivIco (1:ℝ) 0 z
  have hx : cosineSum A x = circleCosineSum A z := by
    rw [← circleCosineSum_coe, show ((x:ℝ) : AddCircle (1:ℝ)) = z from AddCircle.coe_equivIco]
  refine ⟨x, by simpa using x.property, fun y => ?_, hx.trans_le hz⟩
  exact hx.trans_le ((hmin y).trans_eq (circleCosineSum_coe A y))

/-- Literal infimum formulation. The infimum is attained by `chowla_circle_min`. -/
theorem chowla_circle (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    (1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) ≤ -sInf (range (circleCosineSum A)) := by
  obtain ⟨x, hmin, hx⟩ := chowla_circle_min A hA hne
  have hleast : IsLeast (range (circleCosineSum A)) (circleCosineSum A x) :=
    ⟨mem_range_self x, by rintro _ ⟨y, rfl⟩; exact hmin y⟩
  rw [hleast.csInf_eq]
  linarith only [hx]

end Chowla

end

/-! ## Chowla.Statements -/

/-! Public statements using only Mathlib definitions. -/
noncomputable section
namespace Chowla
open Finset Real Set

/-- The minimum is attained in the standard half-open unit interval. -/
theorem chowla_one_third (N : ℕ) (hN : 1 ≤ N) (A : Finset ℕ) (ha : 0 ∉ A)
    (hcard : A.card = N) :
    ∃ x ∈ Ico (0:ℝ) 1,
      (∀ y : ℝ, (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) ≤
        ∑ a ∈ A, cos (2 * π * (a:ℝ) * y)) ∧
      (N:ℝ) ^ (1/3:ℝ) / 16 ≤ -(∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) := by
  have hA : ∀ a ∈ A, 0 < a := fun a h => Nat.pos_of_ne_zero fun he => ha (he ▸ h)
  have hne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx, hm, hb⟩ := chowla_interval_min A hA hne
  refine ⟨x, hx, hm, ?_⟩
  unfold cosineSum at hb
  rw [hcard] at hb
  linarith only [hb]

/-- The uniform quantifiers in the manuscript, with all real
representatives of the circle allowed. -/
theorem chowla_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
      c * (N:ℝ) ^ (1/3:ℝ) ≤
      -sInf (range (fun x : ℝ => ∑ a ∈ A, cos (2 * π * (a:ℝ) * x))) := by
  refine ⟨1/16, by norm_num, ?_⟩
  intro N hN A ha hcard
  obtain ⟨x, _, hmin, hx⟩ := chowla_one_third N hN A ha hcard
  let f := fun x : ℝ => ∑ a ∈ A, cos (2 * π * (a:ℝ) * x)
  have he : IsLeast (range f) (f x) := by
    refine ⟨mem_range_self x, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hmin y
  change _ ≤ -sInf (range f)
  rw [he.csInf_eq]
  dsimp only [f]
  linarith only [hx]

end Chowla

end

#check Chowla.chowla_one_third
#print axioms Chowla.chowla_one_third
#print axioms Chowla.chowla_uniform
