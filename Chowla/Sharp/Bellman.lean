import Chowla.Sharp.BellmanEnergy
import Chowla.Sharp.BellmanFlux
import Chowla.Parametric

/-!
# Signed coefficient defect

The second heat input is the signed Fourier defect, at speed two.
The signed extension of B controls its positive part pointwise. No
positivity assumption on this second flow is needed.
-/

noncomputable section
namespace Chowla.Sharp
open Real Set Function

variable (A : Finset ℕ) (d : ℕ → ℝ)

private def bp (t x : ℝ) : ℝ := 13 * Weighted.grad A (fun a => d a ^ 2 - d a) (2*t) x
private def bl (t x : ℝ) : ℝ := 13 * Weighted.lap A (fun a => d a ^ 2 - d a) (2*t) x

private theorem dx_input (t x : ℝ) :
    HasDerivAt (bellmanInput A d t) (bp A d t x) x :=
  (Weighted.dx_heat A (fun a => d a ^ 2 - d a) 0 (2*t) x).const_mul 13

private theorem dx_bp (t x : ℝ) :
    HasDerivAt (bp A d t) (bl A d t x) x :=
  (Weighted.dx_grad A (fun a => d a ^ 2 - d a) (2*t) x).const_mul 13

private theorem dt_input (t x : ℝ) :
    HasDerivAt (fun s => bellmanInput A d s x) (2 * bl A d t x) t := by
  have hd := ((Weighted.dt_heat A (fun a => d a ^ 2 - d a) 0 (2*t) x).comp t
    ((hasDerivAt_id' t).const_mul 2)).const_mul 13
  unfold bl
  convert hd using 1 <;> first | rfl | ring

private theorem cont_input_joint :
    Continuous (uncurry (bellmanInput A d)) :=
  continuous_const.mul ((Weighted.continuous_heat A (fun a => d a ^ 2 - d a) 0).comp₂
    (continuous_const.mul continuous_fst) continuous_snd)

private theorem cont_bl :
    Continuous (uncurry (bl A d)) :=
  continuous_const.mul ((Weighted.continuous_lap A (fun a => d a ^ 2 - d a)).comp₂
    (continuous_const.mul continuous_fst) continuous_snd)

variable (K : ℝ) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < Weighted.heat A d K t x)
include hp

private theorem cont_B :
    ContinuousOn (uncurry (fun t x => B (Weighted.heat A d K t x) (bellmanInput A d t x)))
      (Ici 0 ×ˢ univ) := by
  intro z hz
  exact (continuousAt_B (Weighted.continuous_heat A d K).continuousAt
    (cont_input_joint A d).continuousAt (hp z.1 hz.1 z.2)).continuousWithinAt

private def bellmanRate (t x : ℝ) : ℝ :=
  BFlux (Weighted.heat A d K t x) (bellmanInput A d t x) (Weighted.lap A d t x) (bl A d t x)

private theorem cont_rate :
    ContinuousOn (uncurry (bellmanRate A d K)) (Ici 0 ×ˢ univ) := by
  intro z hz
  exact (continuousAt_BFlux (Weighted.continuous_heat A d K).continuousAt
    (cont_input_joint A d).continuousAt (Weighted.continuous_lap A d).continuousAt
    (cont_bl A d).continuousAt (hp z.1 hz.1 z.2)).continuousWithinAt

theorem continuousOn_bellmanEnergy :
    ContinuousOn (bellmanEnergy A d K) (Ici 0) :=
  ((continuousOn_avg (cont_B A d K hp)).sub continuousOn_const).div_const _

private theorem dt_average (t : ℝ) (ht : 0 < t) :
    HasDerivAt (bellmanEnergy A d K) (avg (bellmanRate A d K t) / 13) t := by
  have h := hasDerivAt_avg (cont_B A d K hp) (cont_rate A d K hp)
    (fun s hs x => d_B (Weighted.dt_heat A d K s x) (dt_input A d s x) (hp s hs.le x)) ht
  exact (h.sub_const (K^2/2)).div_const 13

/-- Dissipation dominates the positive part of the signed defect at speed two. -/
theorem dt_bellmanEnergy (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ (bellmanEnergy A d K) t ∧
    avg (fun x => max (Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
      Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) ≤ -deriv (bellmanEnergy A d K) t := by
  have hdt := dt_average A d K hp t ht
  refine ⟨hdt.differentiableAt, ?_⟩
  have hper : Periodic (bellmanInput A d t) (2*π) := by
    intro x
    unfold bellmanInput
    rw [Weighted.periodic_heat A _ 0 (2*t) x]
  have hper' : Periodic (bp A d t) (2*π) := by
    intro x
    unfold bp
    rw [Weighted.periodic_grad A _ (2*t) x]
  have hc : Continuous (bl A d t) := (cont_bl A d).comp₂ continuous_const continuous_id
  have h := periodic_BFlux (Weighted.dx_heat A d K t) (dx_input A d t)
    (Weighted.dx_grad A d t) (dx_bp A d t) (Weighted.continuous_lap_x A d t) hc
    (Weighted.periodic_heat A d K t) hper (Weighted.periodic_grad A d t) hper' (hp t ht.le)
  have he : (fun x => max (bellmanInput A d t x) 0 * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) =
      (fun x => 13 * (max (Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
        Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x)) := by
    funext x
    unfold bellmanInput
    rw [← mul_div_assoc, ← mul_assoc, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 13), mul_zero]
  rw [he, avg_const_mul] at h
  rw [hdt.deriv, ← neg_div]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 13)).mpr
  rw [mul_comm]
  exact h

end Chowla.Sharp

