import Chowla.Weighted.Fourier
import Chowla.Weighted.Heat
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The three spectral lifetimes. Work with *remaining* energies so that
the argument needs no interchange of infinite time and space integrals. -/
noncomputable section
namespace Chowla.Weighted
open Real Finset Filter Set
open scoped Topology

/-- Remaining energy at heat speed p. -/
def lifetime (A : Finset ℕ) (d : ℕ → ℝ) (p t : ℝ) : ℝ :=
  ∑ a ∈ A, 2 / p * d a * exp (-(p*t)*(a : ℝ)^2)

theorem continuous_lifetime (A : Finset ℕ) (d : ℕ → ℝ) (p : ℝ) : Continuous (lifetime A d p) := by
  unfold lifetime
  fun_prop

theorem lifetime_nonneg (A : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ a ∈ A, 0 ≤ d a) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    0 ≤ lifetime A d p t := by
  exact sum_nonneg fun a ha => by have := hd a ha; positivity

theorem lifetime_zero (A : Finset ℕ) (d : ℕ → ℝ) (p : ℝ) : lifetime A d p 0 = (2 / p) * ∑ a ∈ A, d a := by
  simp [lifetime, mul_sum]

theorem lifetime_limit (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) {p : ℝ} (hp : 0 < p) :
    Tendsto (lifetime A d p) atTop (𝓝 0) := by
  have h (a : ℕ) (ha : a ∈ A) :
      Tendsto (fun t : ℝ => 2 / p * d a * exp (-(p*t)*(a : ℝ)^2)) atTop (𝓝 0) := by
    have ha' : 0 < (a : ℝ) := by exact_mod_cast hA a ha
    have hlim := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hp
    have he := tendsto_exp_neg_atTop_nhds_zero.comp (hlim.atTop_mul_const (by positivity : 0 < (a:ℝ)^2))
    simpa [Function.comp_def, neg_mul] using he.const_mul (2 / p * d a)
  unfold lifetime
  simpa only [sum_const_zero] using tendsto_finsetSum A h

theorem dt_lifetime (A : Finset ℕ) (d : ℕ → ℝ) (p : ℝ) (hp : 0 < p) (t : ℝ) :
    HasDerivAt (lifetime A d p)
      (-(∑ a ∈ A, 2 * d a * (a:ℝ)^2 * exp (-(p*t)*(a:ℝ)^2))) t := by
  unfold lifetime
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  have hder := ((((hasDerivAt_id' t).const_mul p).neg.mul_const ((a:ℝ)^2)).exp.const_mul (2 / p * d a))
  convert hder using 1 <;> first | rfl | (simp only [Pi.neg_apply]; field_simp)


theorem dt_lifetime_two (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    HasDerivAt (lifetime A (fun a => d a^2) 2) (-avg (fun x => grad A d t x ^ 2)) t := by
  simp only [sq (grad _ _ _ _)]
  rw [avg_grad_mul_grad A d d hA, ← two_mul t]
  convert dt_lifetime A (fun a => d a^2) 2 (by norm_num) t using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem dt_lifetime_three (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    HasDerivAt (lifetime A (fun a => d a^3) 3)
      (-avg (fun x => grad A d t x * grad A (fun a => d a^2) (2*t) x)) t := by
  rw [avg_grad_mul_grad A d _ hA, show t + 2*t = 3*t by ring]
  convert dt_lifetime A (fun a => d a^3) 3 (by norm_num) t using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem dt_lifetime_four (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    HasDerivAt (lifetime A (fun a => d a^4) 4)
      (-avg (fun x => grad A (fun a => d a^2) (2*t) x ^ 2)) t := by
  simp only [sq (grad _ _ _ _)]
  rw [avg_grad_mul_grad A _ _ hA, show 2*t + 2*t = 4*t by ring]
  convert dt_lifetime A (fun a => d a^4) 4 (by norm_num) t using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end Chowla.Weighted
