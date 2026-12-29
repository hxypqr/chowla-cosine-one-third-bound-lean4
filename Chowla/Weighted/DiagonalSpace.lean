import Chowla.Weighted.Heat
import Chowla.DiagonalFlux

/-! At each positive time, integration of the local estimate removes the
spatial flux by periodicity. The time derivative is kept for the final
energy comparison. -/

noncomputable section
namespace Chowla.Weighted
open Chowla.Diagonal
open Real

variable (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ)

private theorem continuous_fluxDx (hp : ∀ x, 0 < heat A d K t x) :
    Continuous (fun x => fluxDx t (heat A d K t x) (grad A d t x) (lap A d t x)
      (third A d t x) (fourth A d t x)) := by
  have hu := continuous_heat_x A d K t
  have hg := continuous_grad_x A d t
  have hl := continuous_lap_x A d t
  have hz := continuous_third_x A d t
  have hd := continuous_fourth_x A d t
  unfold fluxDx
  fun_prop (disch := intro x; have := hp x; positivity)

theorem avg_fluxDx_zero (hp : ∀ x, 0 < heat A d K t x) :
    avg (fun x => fluxDx t (heat A d K t x) (grad A d t x) (lap A d t x)
      (third A d t x) (fourth A d t x)) = 0 := by
  have hu : heat A d K t (2*π) = heat A d K t 0 := by simpa using periodic_heat A d K t 0
  have hg : grad A d t (2*π) = grad A d t 0 := by simpa using periodic_grad A d t 0
  have hl : lap A d t (2*π) = lap A d t 0 := by simpa using periodic_lap A d t 0
  have hz : third A d t (2*π) = third A d t 0 := by simpa using periodic_third A d t 0
  have hder (x : ℝ) := flux_deriv (g := grad A d t) (a := lap A d t) (z := third A d t) t
    (dx_heat A d K t x) (dx_grad A d t x) (dx_lap A d t x) (dx_third A d t x) (hp x)
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    ((continuous_fluxDx A d K t hp).intervalIntegrable _ _), hu, hg, hl, hz, sub_self, zero_div]


theorem avg_local_estimate (ht : 0 < t) (hp : ∀ x, 0 < heat A d K t x) :
    avg (fun x => heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x) ≤
    avg (fun x => quad t (grad A d t x) (third A d t x)
      (remainder t (heat A d K t x) (heat A d K (2*t) x) (lap A d t x) (fourth A d t x))) -
    avg (fun x => correctionDt t (heat A d K t x) (grad A d t x) (lap A d t x) (third A d t x)) := by
  have hu := continuous_heat_x A d K t
  have hw := continuous_heat_x A d K (2*t)
  have hg := continuous_grad_x A d t
  have hl := continuous_lap_x A d t
  have hz := continuous_third_x A d t
  have hd := continuous_fourth_x A d t
  have hq : Continuous (fun x => quad t (grad A d t x) (third A d t x)
      (remainder t (heat A d K t x) (heat A d K (2*t) x) (lap A d t x) (fourth A d t x))) := by
    unfold quad remainder
    fun_prop
  have hc : Continuous (fun x =>
      correctionDt t (heat A d K t x) (grad A d t x) (lap A d t x) (third A d t x)) := by
    unfold correctionDt
    fun_prop (disch := intro x; have := hp x; positivity)
  have hf := continuous_fluxDx A d K t hp
  have hleft := (hw.mul (hg.pow 2)).div hu (fun x => (hp x).ne')
  have h := avg_le_avg hleft ((hq.add hf).sub hc)
    (fun x => local_estimate _ _ _ _ _ _ _ ht (hp x))
  erw [avg_sub (hq.add hf) hc, avg_add hq hf, avg_fluxDx_zero A d K t hp, add_zero] at h
  exact h

end Chowla.Weighted


