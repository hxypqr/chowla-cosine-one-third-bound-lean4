import Chowla.Weighted.BellmanContinuous
import Chowla.Weighted.BellmanEnergy
import Chowla.Weighted.BellmanScalar
import Chowla.Weighted.BellmanSpectrum

/-! Endpoint control on the Bellman energy. The subtracted constant K²/2
is retained throughout, so the estimate depends only on the nonzero
modes, even when the shift is large. -/

noncomputable section
namespace Chowla.Weighted

private theorem cont_input (A : Finset ℕ) (d : ℕ → ℝ) (t : ℝ) :
    Continuous (bellmanInput A d t) :=
  continuous_const.mul (continuous_heat_x A (fun a => d a ^ 2 - d a) 0 (2*t))

private theorem cont_energy_integrand (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ)
    (hp : ∀ x, 0 < heat A d K t x) :
    Continuous (fun x => B (heat A d K t x) (bellmanInput A d t x)) := by
  exact continuous_iff_continuousAt.mpr (fun x =>
    continuousAt_B (continuous_heat_x A d K t).continuousAt (cont_input A d t).continuousAt (hp x))

theorem bellmanEnergy_nonneg (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ bellmanEnergy A d K t := by
  have hu := continuous_heat_x A d K t
  have h : avg (fun x => heat A d K t x ^ 2 / 2) ≤
      avg (fun x => B (heat A d K t x) (bellmanInput A d t x)) :=
    avg_le_avg (by fun_prop) (cont_energy_integrand A d K t (hp t ht))
      (fun x => B_lower _ _ (hp t ht x))
  rw [avg_heat_half_sq] at h
  refine div_nonneg (sub_nonneg.mpr (le_trans ?_ h)) (by norm_num)
  exact div_le_div_of_nonneg_right (avg_heat_sq_ge A d hA K t) (by norm_num)

theorem bellmanEnergy_le (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) :
    bellmanEnergy A d K 0 ≤ (3/100) * ∑ a ∈ A, 2 * (d a)^2 := by
  have hu := continuous_heat_x A d K 0
  have hv := cont_input A d 0
  have h : avg (fun x => B (heat A d K 0 x) (bellmanInput A d 0 x)) ≤
      avg (fun x => heat A d K 0 x ^ 2 / 2 + 4 * bellmanInput A d 0 x ^ 2) :=
    avg_le_avg (cont_energy_integrand A d K 0 (hp 0 le_rfl)) (by fun_prop)
      (fun x => B_upper _ _ (hp 0 le_rfl x))
  unfold bellmanEnergy
  refine le_trans (div_le_div_of_nonneg_right (sub_le_sub h (le_refl (K^2/2))) (by norm_num)) ?_
  simpa only [bellmanInput, mul_zero] using bellman_majorant_initial A d hA K hd

end Chowla.Weighted
