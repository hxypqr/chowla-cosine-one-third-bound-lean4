import Chowla.Orthogonality
import Chowla.Weighted.Heat

/-!
# The heat multipliers in the direct proof

Squaring each weight measures how convolution changes the spectrum. Computing both real coefficients of a test function gives
the convolution identities and the tangent inequality directly.
-/

noncomputable section
namespace Chowla.Weighted
open Real Finset

def cosCoef (f : ℝ → ℝ) (a : ℕ) := avg fun x => cos ((a:ℝ)*x) * f x

def sinCoef (f : ℝ → ℝ) (a : ℕ) := avg fun x => sin ((a:ℝ)*x) * f x

theorem avg_heat (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    avg (heat A d K t) = K := by
  unfold heat
  rw [avg_add (by fun_prop) (by fun_prop), avg_const, avg_sum A
    (fun a x => 2 * d a * exp (-t * (a:ℝ)^2) * cos ((a:ℝ)*x)) (by intros; fun_prop)]
  rw [sum_eq_zero (fun a ha => by rw [avg_const_mul, avg_cos_nat a (hA a ha), mul_zero]), add_zero]

theorem avg_grad (A : Finset ℕ) (d : ℕ → ℝ) (t : ℝ) :
    avg (grad A d t) = 0 := by
  unfold grad
  rw [avg_sum A (fun a x => -(2 * d a * exp (-t * (a:ℝ)^2) * (a:ℝ)) * sin ((a:ℝ)*x))
    (by intros; fun_prop)]
  exact sum_eq_zero (fun a _ => by rw [avg_const_mul, avg_sin_nat a, mul_zero])

theorem cosCoef_heat (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) (a : ℕ) (ha : a ∈ A) :
    cosCoef (heat A d K t) a = d a * exp (-t * (a:ℝ)^2) := by
  unfold cosCoef heat
  simp only [mul_add]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const, avg_cos_nat a (hA a ha),
    avg_cos_mul_cos_sum A hA (fun b => 2 * d b * exp (-t * (b:ℝ)^2)) a ha]
  ring

theorem sinCoef_heat (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ) (a : ℕ) :
    sinCoef (heat A d K t) a = 0 := by
  unfold sinCoef heat
  simp only [mul_add]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const, avg_sin_nat a,
    avg_mode_mul_sum A _ (by fun_prop) (fun b => 2 * d b * exp (-t * (b:ℝ)^2))
      (fun b x => cos ((b:ℝ)*x)) (by intros; fun_prop)]
  simp [avg_sin_mul_cos]

theorem cosCoef_grad (A : Finset ℕ) (d : ℕ → ℝ) (t : ℝ) (a : ℕ) :
    cosCoef (grad A d t) a = 0 := by
  unfold cosCoef grad
  rw [avg_mode_mul_sum A _ (by fun_prop) (fun b => -(2 * d b * exp (-t * (b:ℝ)^2) * (b:ℝ)))
    (fun b x => sin ((b:ℝ)*x)) (by intros; fun_prop)]
  simp [avg_cos_mul_sin]

theorem sinCoef_grad (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) (a : ℕ) (ha : a ∈ A) :
    sinCoef (grad A d t) a = -(d a * exp (-t * (a:ℝ)^2) * (a:ℝ)) := by
  unfold sinCoef grad
  rw [avg_sin_mul_sin_sum A hA (fun b => -(2 * d b * exp (-t * (b:ℝ)^2) * (b:ℝ))) a ha]
  ring

theorem coef_le_shift (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hK : ∀ x, 0 ≤ heat A d K 0 x) (a : ℕ) (ha : a ∈ A) : d a ≤ K := by
  have hc : Continuous (heat A d K 0) := by unfold heat; fun_prop
  have hle : cosCoef (heat A d K 0) a ≤ avg (heat A d K 0) :=
    avg_le_avg (by fun_prop) hc (fun x => mul_le_of_le_one_left (hK x) (cos_le_one _))
  simpa [cosCoef_heat A d hA K 0 a ha, avg_heat A d hA] using hle

/-- Evaluate convolution with an arbitrary continuous real function. -/
theorem conv_heat (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    conv (heat A d K t) f x = K * avg f + ∑ a ∈ A, 2 * d a * exp (-t * (a:ℝ)^2) *
      (cos ((a:ℝ)*x) * cosCoef f a + sin ((a:ℝ)*x) * sinCoef f a) := by
  unfold conv heat
  simp only [add_mul]
  rw [avg_add (by fun_prop) (by fun_prop), avg_const_mul,
    avg_mode_sum_mul A (fun a => 2 * d a * exp (-t * (a:ℝ)^2)) (fun a y => cos ((a:ℝ)*(x-y)))
      (by intros; fun_prop) f hf]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sub, cos_sub, add_mul, mul_assoc]
  rw [avg_add (by fun_prop) (by fun_prop), avg_const_mul, avg_const_mul]
  rfl

theorem conv_heat_heat (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    conv (heat A d K t) (heat A d K t) = fun x => heat A d K (2*t) x + (K^2-K) +
      heat A (fun a => d a ^ 2 - d a) 0 (2*t) x := by
  funext x
  rw [conv_heat A d K t _ (by unfold heat; fun_prop), avg_heat A d hA]
  have he : (∑ a ∈ A, 2 * d a * exp (-t * (a:ℝ)^2) *
      (cos ((a:ℝ)*x) * cosCoef (heat A d K t) a + sin ((a:ℝ)*x) * sinCoef (heat A d K t) a)) =
      ∑ a ∈ A, 2 * (d a)^2 * exp (-(2*t) * (a:ℝ)^2) * cos ((a:ℝ)*x) := by
    refine sum_congr rfl fun a ha => ?_
    rw [cosCoef_heat A d hA K t a ha, sinCoef_heat,
      show -(2*t) * (a:ℝ)^2 = -t * (a:ℝ)^2 + -t * (a:ℝ)^2 by ring, exp_add]
    ring
  rw [he, heat, heat, zero_add]
  rw [show ∀ u v : ℝ, K + u + (K^2-K) + v = K*K + (u+v) by intros; ring, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  ring

theorem avg_heat_sq (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) :
    avg (fun x => heat A d K 0 x ^ 2) = K^2 + 2 * ∑ a ∈ A, d a ^ 2 := by
  have h := congrFun (conv_heat_heat A d hA K 0) 0
  simp only [conv, zero_sub, even_heat, mul_zero] at h
  rw [show (fun x => heat A d K 0 x ^ 2) = (fun x => heat A d K 0 x * heat A d K 0 x)
        by funext; rw [sq], h]
  simp only [heat, mul_zero, neg_zero, zero_mul, exp_zero, cos_zero, mul_one,
    mul_sub, sum_sub_distrib, mul_sum]
  ring

theorem conv_heat_grad (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K t : ℝ) :
    conv (heat A d K t) (grad A d t) = grad A (fun a => d a ^ 2) (2*t) := by
  funext x
  rw [conv_heat A d K t _ (by unfold grad; fun_prop), avg_grad, mul_zero, zero_add]
  refine sum_congr rfl fun a ha => ?_
  rw [cosCoef_grad, sinCoef_grad A d hA t a ha,
    show -(2*t) * (a:ℝ)^2 = -t * (a:ℝ)^2 + -t * (a:ℝ)^2 by ring, exp_add]
  ring

theorem avg_grad_mul_grad (A : Finset ℕ) (d e : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (t s : ℝ) :
    avg (fun x => grad A d t x * grad A e s x) =
      ∑ a ∈ A, 2 * d a * e a * (a:ℝ)^2 * exp (-(t+s)*(a:ℝ)^2) := by
  unfold grad
  rw [avg_sin_sum_mul_sin_sum A hA (fun a => -(2 * d a * exp (-t * (a:ℝ)^2) * (a:ℝ)))
    (fun a => -(2 * e a * exp (-s * (a:ℝ)^2) * (a:ℝ)))]
  refine sum_congr rfl fun a _ => ?_
  rw [show -(t+s)*(a:ℝ)^2 = -t * (a:ℝ)^2 + -s * (a:ℝ)^2 by ring, exp_add]
  ring

/-- Real spectral representation of the heat-convolution pairing. -/
theorem avg_mul_conv_heat (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x * conv (heat A d K t) g x) =
      avg f * (K * avg g) + ∑ a ∈ A, 2 * d a * exp (-t * (a:ℝ)^2) *
        (cosCoef f a * cosCoef g a + sinCoef f a * sinCoef g a) := by
  simp only [conv_heat A d K t g hg, mul_add (f _) (K * avg g)]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const,
    avg_mode_mul_sum A f hf (fun a => 2 * d a * exp (-t * (a:ℝ)^2))
      (fun a x => cos ((a:ℝ)*x) * cosCoef g a + sin ((a:ℝ)*x) * sinCoef g a)
      (by intros; fun_prop)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_add (f _), ← mul_assoc (f _)]
  rw [avg_add (by fun_prop) (by fun_prop), avg_mul_const, avg_mul_const]
  simp only [cosCoef, sinCoef, mul_comm (f _)]

theorem conv_psd (A : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ a ∈ A, 0 ≤ d a) (K t : ℝ) (hK : 0 ≤ K) (f : ℝ → ℝ) (hf : Continuous f) :
    0 ≤ avg (fun x => f x * conv (heat A d K t) f x) := by
  rw [avg_mul_conv_heat A d K t f f hf hf, mul_left_comm (avg f) K, ← sq]
  refine add_nonneg (by positivity) (sum_nonneg (fun a ha => ?_))
  have := hd a ha
  exact mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem tangent (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (hd : ∀ a ∈ A, 0 ≤ d a) (K t : ℝ) (hK : 0 ≤ K)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    avg (fun x => grad A d t x * grad A (fun a => d a ^ 2) (2*t) x) +
      2 * avg (fun x => (ψ x - grad A d t x) * grad A (fun a => d a ^ 2) (2*t) x) ≤
    avg (fun x => ψ x * conv (heat A d K t) ψ x) := by
  have hc : Continuous (grad A d t) := by unfold grad; fun_prop
  rw [← conv_heat_grad A d hA K t,
    avg_mul_conv_heat A d K t _ _ hc hc,
    avg_mul_conv_heat A d K t (fun x => ψ x - grad A d t x) _ (hψ.sub hc) hc,
    avg_mul_conv_heat A d K t _ _ hψ hψ,
    avg_grad A d t, mul_zero, mul_zero, mul_zero, zero_add, zero_add,
    mul_sum, ← sum_add_distrib]
  refine le_add_of_nonneg_of_le (by rw [mul_left_comm, ← sq]; positivity) ?_
  refine sum_le_sum fun a ha => ?_
  have := hd a ha
  have ec : cosCoef (fun x => ψ x - grad A d t x) a =
      cosCoef ψ a - cosCoef (grad A d t) a := by
    unfold cosCoef
    simp only [mul_sub]
    rw [avg_sub (by fun_prop) (by fun_prop)]
  have es : sinCoef (fun x => ψ x - grad A d t x) a =
      sinCoef ψ a - sinCoef (grad A d t) a := by
    unfold sinCoef
    simp only [mul_sub]
    rw [avg_sub (by fun_prop) (by fun_prop)]
  rw [ec, es, mul_left_comm 2 (2 * d a * exp _), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (cosCoef ψ a - cosCoef (grad A d t) a),
    sq_nonneg (sinCoef ψ a - sinCoef (grad A d t) a)]

end Chowla.Weighted
