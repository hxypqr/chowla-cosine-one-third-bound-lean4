import Chowla.Fourier
import Chowla.Heat
import Mathlib.Analysis.Calculus.Deriv.MeanValue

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
