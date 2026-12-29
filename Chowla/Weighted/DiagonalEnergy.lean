import Chowla.Weighted.Heat
import Chowla.Modal
import Chowla.DiagonalFlux

/-!
The energy on the time half-line is a finite Fourier sum plus the
nonnegative time component of the local divergence. The initial value of
the divergence term vanishes identically.
-/

noncomputable section
namespace Chowla.Weighted
open Real Set Function Diagonal

variable (A : Finset ℕ) (d : ℕ → ℝ) (K : ℝ)

/-- A decreasing majorant for the future contribution of the diagonal
term at doubled heat time. -/
def diagonalEnergy (t : ℝ) : ℝ :=
  (∑ a ∈ A, 2 * (d a)^2 * mode (t * (a : ℝ)^2)) +
  avg (fun x => correction t (heat A d K t x) (grad A d t x))

theorem diagonalEnergy_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ diagonalEnergy A d K t := by
  unfold diagonalEnergy
  refine add_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (by positivity) (mode_nonneg (mul_nonneg ht (sq_nonneg _)))) (avg_nonneg ?_)
  intro x
  unfold correction
  positivity

theorem diagonalEnergy_initial :
    diagonalEnergy A d K 0 = 316199/544320 * (∑ a ∈ A, 2 * (d a)^2) := by
  simp only [diagonalEnergy, correction, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div,
    avg_const, add_zero, mode_zero]
  rw [← Finset.sum_mul, mul_comm]

theorem diagonalEnergy_le :
    diagonalEnergy A d K 0 ≤ 7/12 * (∑ a ∈ A, 2 * (d a)^2) := by
  rw [diagonalEnergy_initial]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun a _ => by positivity)

private theorem mode_sum_deriv (t : ℝ) :
    HasDerivAt (fun s => ∑ a ∈ A, 2 * (d a)^2 * mode (s * (a : ℝ)^2))
      (-(∑ a ∈ A, 2 * (d a)^2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2)) t := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  convert ((mode_deriv (t * (a:ℝ)^2)).comp t
    ((hasDerivAt_id' t).mul_const ((a:ℝ)^2))).const_mul (2 * (d a)^2) using 1 <;> first | rfl | ring

variable (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
include hp

private theorem continuousOn_correction :
    ContinuousOn (uncurry (fun t x => correction t (heat A d K t x) (grad A d t x)))
      (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A d K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A d K).continuousOn
  exact (((continuous_fst.continuousOn.pow 2).mul ((continuous_grad A d).continuousOn.pow 4)).div
    (hc.pow 2) (fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne')).div_const _

private theorem continuousOn_correctionDt :
    ContinuousOn (uncurry (fun t x =>
      correctionDt t (heat A d K t x) (grad A d t x) (lap A d t x) (third A d t x)))
      (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A d K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A d K).continuousOn
  have hg : ContinuousOn (uncurry (grad A d)) (Ici 0 ×ˢ (univ : Set ℝ)) :=
    (continuous_grad A d).continuousOn
  have ht : ContinuousOn (fun z : ℝ × ℝ => z.1) (Ici 0 ×ˢ univ) := continuous_fst.continuousOn
  have hne : ∀ n : ℕ, ∀ z ∈ Ici (0:ℝ) ×ˢ (univ : Set ℝ),
      uncurry (heat A d K) z ^ n ≠ 0 :=
    fun n z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'
  exact ((((continuousOn_const.mul ht).mul (hg.pow 4)).div (hc.pow 2) (hne 2)).add
    ((((continuousOn_const.mul (ht.pow 2)).mul (hg.pow 3)).mul
      (continuous_third A d).continuousOn).div (hc.pow 2) (hne 2))).sub
    ((((continuousOn_const.mul (ht.pow 2)).mul (hg.pow 4)).mul
      (continuous_lap A d).continuousOn).div (hc.pow 3) (hne 3))

theorem continuousOn_diagonalEnergy : ContinuousOn (diagonalEnergy A d K) (Ici 0) := by
  have hm : Continuous (fun t => ∑ a ∈ A, 2 * (d a)^2 * mode (t * (a : ℝ)^2)) :=
    continuous_iff_continuousAt.mpr fun t => (mode_sum_deriv A d t).continuousAt
  exact hm.continuousOn.add (continuousOn_avg (continuousOn_correction A d K hp))

theorem dt_diagonalEnergy (t : ℝ) (ht : 0 < t) :
    HasDerivAt (diagonalEnergy A d K)
      (-(∑ a ∈ A, 2 * (d a)^2 * cost (t * (a:ℝ)^2) * (a:ℝ)^2) +
        avg (fun x => correctionDt t (heat A d K t x) (grad A d t x) (lap A d t x) (third A d t x))) t := by
  exact (mode_sum_deriv A d t).add (hasDerivAt_avg (continuousOn_correction A d K hp)
    (continuousOn_correctionDt A d K hp)
    (fun s hs x => correction_deriv (dt_heat A d K s x) (dt_grad A d s x) (hp s hs.le x)) ht)

theorem differentiableAt_diagonalEnergy (t : ℝ) (ht : 0 < t) :
    DifferentiableAt ℝ (diagonalEnergy A d K) t :=
  (dt_diagonalEnergy A d K hp t ht).differentiableAt

end Chowla.Weighted



