import Chowla.Weighted.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Comparison principle for finite cosine polynomials

At time t ≥ 0 the value at x equals the expectation of the initial
polynomial under the real Gaussian of mean x and variance 2t. This also
covers the possibly degenerate Gaussian at t = 0.
-/

noncomputable section
namespace Chowla.Weighted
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

private lemma cos_int (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℕ → ℝ) (a : ℕ) :
    Integrable (fun y : ℝ => 2 * d a * cos ((a:ℝ)*y)) μ := by
  apply Integrable.const_mul
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall (fun y => ?_))
  exact (Real.norm_eq_abs _).le.trans (abs_cos_le_one _)

theorem heat_gaussian (A : Finset ℕ) (d : ℕ → ℝ) (K t x : ℝ) (ht : 0 ≤ t) :
    heat A d K t x = ∫ y : ℝ, heat A d K 0 y ∂gaussianReal x ⟨2*t, by positivity⟩ := by
  unfold heat
  simp only [neg_zero, zero_mul, exp_zero, mul_one]
  let μ := gaussianReal x ⟨2*t, by positivity⟩
  have hi := fun (a : ℕ) (_ : a ∈ A) => cos_int μ d a
  rw [integral_add (integrable_const _) (integrable_finsetSum A hi), integral_finsetSum A hi]
  simp only [μ, integral_const, probReal_univ, one_smul, integral_const_mul, gaussian_cos _ x t ht,
    mul_assoc]

theorem heat_lb (A : Finset ℕ) (d : ℕ → ℝ) (K b : ℝ) (hb : ∀ x, b ≤ heat A d K 0 x)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : b ≤ heat A d K t x := by
  rw [heat_gaussian A d K t x ht]
  let μ := gaussianReal x ⟨2*t, by positivity⟩
  have hi : Integrable (heat A d K 0) μ := by
    unfold heat
    simp only [neg_zero, zero_mul, exp_zero, mul_one]
    exact (integrable_const _).add (integrable_finsetSum A (fun a _ => cos_int μ d a))
  simpa [μ] using integral_mono (integrable_const b) hi hb

end Chowla.Weighted
