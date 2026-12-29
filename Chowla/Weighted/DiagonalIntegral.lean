import Chowla.Weighted.Diagonal
import Chowla.Weighted.Positivity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integrated diagonal estimate for finite weighted cosine sums

Here the heat profile is positive at time zero. Its coefficients are
arbitrary real numbers. No positivity or smallness conditions are
imposed on the individual coefficients.
-/

noncomputable section
namespace Chowla.Weighted
open Real Set MeasureTheory Filter Function

/-- Bound the integral of a nonnegative continuous function on the half-line
by a potential which has the prescribed rate of decrease. Both integrability
and the numerical inequality are conclusions. -/
theorem integral_of_potential {F E : ℝ → ℝ}
    (hc : ContinuousOn F (Ici 0)) (he : ContinuousOn E (Ici 0))
    (hF : ∀ t, 0 ≤ t → 0 ≤ F t) (hE : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ E t)
    (hb : ∀ t, 0 < t → F t ≤ -deriv E t) :
    IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) ≤ E 0 := by
  have hi (T : ℝ) : IntegrableOn F (Icc 0 T) :=
    (hc.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  have hr (T : ℝ) (hT : 0 ≤ T) : (∫ t in (0:ℝ)..T, F t) ≤ E 0 := by
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun x => - E x) (g' := fun x => -deriv E x)
      hT (he.mono Icc_subset_Ici_self).fun_neg
      (fun t ht => (hd t ht.1).hasDerivAt.neg.hasDerivWithinAt) (hi T) (fun t ht => hb t ht.1)
    exact h.trans (by linarith only [hE T hT])
  have hint : IntegrableOn F (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (E 0) 0
      (fun T => (hi T).mono_set Ioc_subset_Icc_self) tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    refine le_trans (le_of_eq ?_) (hr T hT)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact Real.norm_of_nonneg (hF t ht.1)
  exact ⟨hint, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
    (eventually_atTop.2 ⟨0, hr⟩)⟩

variable (A : Finset ℕ) (d : ℕ → ℝ) (K : ℝ)

/-- The space average of the doubled-time integrand. -/
def diagonalRate (t : ℝ) : ℝ :=
  avg (fun x => heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x)

theorem diagonalRate_continuousOn (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x) :
    ContinuousOn (diagonalRate A d K) (Ici 0) := by
  have hw : Continuous (uncurry (fun t x => heat A d K (2*t) x)) :=
    (continuous_heat A d K).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  apply continuousOn_avg (f := fun t x =>
    heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x)
  exact (hw.mul ((continuous_grad A d).pow 2)).continuousOn.div
    (continuous_heat A d K).continuousOn (fun z hz => (hp z.1 hz.1 z.2).ne')

theorem diagonalRate_nonneg (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ diagonalRate A d K t :=
  avg_nonneg fun x => div_nonneg
    (mul_nonneg (hp (2*t) (by positivity) x).le (sq_nonneg _)) (hp t ht x).le

/-- An explicit integral estimate, including integrability of the improper integral. -/
theorem diagonal_integral (hA : ∀ a ∈ A, 0 < a)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x) :
    IntegrableOn (diagonalRate A d K) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), diagonalRate A d K t) ≤
      316199/544320 * (∑ a ∈ A, 2 * (d a)^2) := by
  rw [← diagonalEnergy_initial A d K]
  exact integral_of_potential (diagonalRate_continuousOn A d K hp)
    (continuousOn_diagonalEnergy A d K hp) (diagonalRate_nonneg A d K hp)
    (diagonalEnergy_nonneg A d K) (differentiableAt_diagonalEnergy A d K hp)
    (diagonal A d hA K hp)

theorem diagonal_integral_of_lb (hA : ∀ a ∈ A, 0 < a) {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b ≤ heat A d K 0 x) :
    IntegrableOn (diagonalRate A d K) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), diagonalRate A d K t) ≤
      316199/544320 * (∑ a ∈ A, 2 * (d a)^2) :=
  diagonal_integral A d K hA fun t ht x => hb.trans_le (heat_lb A d K b h t ht x)

end Chowla.Weighted

