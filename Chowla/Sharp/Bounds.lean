import Chowla.Sharp.Bellman
import Chowla.Weighted.BellmanSpectrum

/-! Endpoint estimates at the curvature parameter 7/4 and scaling 13. -/

noncomputable section
namespace Chowla.Sharp
open Real Finset Chowla.Weighted

private theorem bound_input (A : Finset ℕ) (d : ℕ → ℝ) (t : ℝ) :
    Continuous (bellmanInput A d t) :=
  continuous_const.mul (Weighted.continuous_heat_x A (fun a => d a ^ 2 - d a) 0 (2*t))

private theorem bound_integrand (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ)
    (hp : ∀ x, 0 < Weighted.heat A d K t x) :
    Continuous (fun x => B (Weighted.heat A d K t x) (bellmanInput A d t x)) := by
  exact continuous_iff_continuousAt.mpr (fun x =>
    continuousAt_B (Weighted.continuous_heat_x A d K t).continuousAt (bound_input A d t).continuousAt (hp x))

theorem bellmanEnergy_nonneg (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < Weighted.heat A d K t x)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ bellmanEnergy A d K t := by
  have hu := Weighted.continuous_heat_x A d K t
  have h : avg (fun x => Weighted.heat A d K t x ^ 2 / 2) ≤
      avg (fun x => B (Weighted.heat A d K t x) (bellmanInput A d t x)) :=
    avg_le_avg (by fun_prop) (bound_integrand A d K t (hp t ht))
      (fun x => B_lower _ _ (hp t ht x))
  rw [avg_heat_half_sq] at h
  refine div_nonneg (sub_nonneg.mpr (le_trans ?_ h)) (by norm_num)
  exact div_le_div_of_nonneg_right (avg_heat_sq_ge A d hA K t) (by norm_num)

/-- The squared distance of the coefficient vector from its square. -/
def defectSq (A : Finset ℕ) (d : ℕ → ℝ) : ℝ := ∑ a ∈ A, (d a ^ 2 - d a)^2

theorem defectSq_eq (A : Finset ℕ) (d : ℕ → ℝ) :
    defectSq A d = (∑ a ∈ A, d a ^ 4) - 2 * (∑ a ∈ A, d a ^ 3) + ∑ a ∈ A, d a ^ 2 := by
  rw [defectSq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- Bellman endpoint bound before any restriction on the defect. -/
theorem bellmanEnergy_defect (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hp : ∀ x, 0 < Weighted.heat A d K 0 x) :
    bellmanEnergy A d K 0 ≤ (1/13) * (∑ a ∈ A, d a ^ 2) + (91/2) * defectSq A d := by
  let e := fun a => d a ^ 2 - d a
  have hu := Weighted.continuous_heat_x A d K 0
  have hv := Weighted.continuous_heat_x A e 0 0
  have hv' : Continuous (fun x => 13 * Weighted.heat A e 0 0 x) := continuous_const.mul hv
  have hc : Continuous (fun x => B (Weighted.heat A d K 0 x) (13 * Weighted.heat A e 0 0 x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      continuousAt_B hu.continuousAt hv'.continuousAt (hp x)
  have h : avg (fun x => B (Weighted.heat A d K 0 x) (13 * Weighted.heat A e 0 0 x)) ≤
      avg (fun x => Weighted.heat A d K 0 x ^ 2 / 2 + (7/4) * (13 * Weighted.heat A e 0 0 x)^2) :=
    avg_le_avg hc (by fun_prop) (fun x => B_upper _ _ (hp x))
  simp only [mul_pow] at h
  rw [avg_add (by fun_prop) (by fun_prop), avg_heat_half_sq, avg_heat_sq A d hA,
    avg_const_mul, avg_const_mul, avg_heat_sq A e hA] at h
  simp only [bellmanEnergy, bellmanInput, mul_zero, defectSq]
  unfold e at h
  linarith only [h]

end Chowla.Sharp
