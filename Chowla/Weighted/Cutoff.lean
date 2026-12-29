import Chowla.Weighted.Heat
import Chowla.Parametric
import Chowla.Test
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Constant-cutoff dissipation along the heat equation. The potential
Φₕ has derivative ha/(a+h) and second derivative h²/(a+h)². -/

noncomputable section
namespace Chowla.Weighted
open Real Set Function

variable (A : Finset ℕ) (d : ℕ → ℝ) (K h : ℝ)

private def density (t x : ℝ) : ℝ :=
  h * heat A d K t x - h ^ 2 * log (1 + heat A d K t x / h)

private def rate (t x : ℝ) : ℝ :=
  h * heat A d K t x / (heat A d K t x + h) * lap A d t x

/-- The mean of the cutoff potential. -/
def cutoffEnergy (t : ℝ) : ℝ := avg (density A d K h t)

variable (hh : 0 < h) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
include hh hp

private theorem continuousOn_density :
    ContinuousOn (uncurry (density A d K h)) (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A d K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A d K).continuousOn
  have hl : ContinuousOn (fun z : ℝ × ℝ => log (1 + heat A d K z.1 z.2 / h)) (Ici 0 ×ˢ univ) := by
    apply (continuousOn_const.add (hc.div_const h)).log
    intro z hz
    exact (add_pos zero_lt_one (div_pos (hp z.1 hz.1 z.2) hh)).ne'
  exact (continuousOn_const.mul hc).sub (continuousOn_const.mul hl)

private theorem continuousOn_rate :
    ContinuousOn (uncurry (rate A d K h)) (Ici 0 ×ˢ univ) := by
  have hc : ContinuousOn (uncurry (heat A d K)) (Ici 0 ×ˢ univ) :=
    (continuous_heat A d K).continuousOn
  exact ((continuousOn_const.mul hc).div (hc.add continuousOn_const)
    (fun z hz => (add_pos (hp z.1 hz.1 z.2) hh).ne')).mul (continuous_lap A d).continuousOn

theorem continuousOn_cutoffEnergy : ContinuousOn (cutoffEnergy A d K h) (Ici 0) :=
  continuousOn_avg (continuousOn_density A d K h hh hp)

theorem cutoffEnergy_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cutoffEnergy A d K h t := by
  apply avg_nonneg
  intro x
  unfold density
  have hx := hp t ht x
  apply sub_nonneg.mpr
  calc
    _ ≤ h ^ 2 * ((1 + heat A d K t x / h) - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem cutoffEnergy_le : cutoffEnergy A d K h 0 ≤ h * avg (heat A d K 0) := by
  rw [← avg_const_mul]
  apply avg_le_avg
    (continuous_space_of_continuousOn (continuousOn_density A d K h hh hp) le_rfl)
    (continuous_const.mul (continuous_heat_x A d K 0))
  intro x
  unfold density
  have hx := hp 0 le_rfl x
  exact sub_le_self _ (mul_nonneg (sq_nonneg _)
    (log_nonneg (le_add_of_nonneg_right (div_nonneg hx.le hh.le))))

private theorem dt_density (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => density A d K h s x) (rate A d K h t x) t := by
  have hd := dt_heat A d K t x
  have hu := hp t ht.le x
  have hne : 1 + heat A d K t x / h ≠ 0 := by positivity
  have hdlog := (((hd.div_const h).const_add 1).log hne).const_mul (h^2)
  unfold density rate
  convert (hd.const_mul h).sub hdlog using 1 <;> first | rfl | field_simp; ring

private theorem dx_flux (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y => h * heat A d K t y / (heat A d K t y + h) * grad A d t y)
      (rate A d K h t x + (test (heat A d K t) (grad A d t) h x - grad A d t x)^2) x := by
  have hu := hp t ht x
  have hd := dx_heat A d K t x
  have hne : heat A d K t x + h ≠ 0 := by positivity
  have hd' := ((hd.const_mul h).fun_div (hd.add_const h) hne).fun_mul (dx_grad A d t x)
  unfold rate test
  convert hd' using 1 <;> first | rfl | field_simp; ring

/-- The spatial boundary contribution vanishes by periodicity. -/
private theorem integrated_rate (t : ℝ) (ht : 0 ≤ t) :
    avg (rate A d K h t) =
      -avg (fun x => (test (heat A d K t) (grad A d t) h x - grad A d t x)^2) := by
  have hr := continuous_space_of_continuousOn (continuousOn_rate A d K h hh hp) ht
  have hg := continuous_grad_x A d t
  have hd : Continuous (fun x => (test (heat A d K t) (grad A d t) h x - grad A d t x)^2) :=
    ((continuous_test (continuous_heat_x A d K t) hg (hp t ht) hh.le).sub hg).pow 2
  have hu0 : heat A d K t (2 * π) = heat A d K t 0 := by simpa using periodic_heat A d K t 0
  have hg0 : grad A d t (2 * π) = grad A d t 0 := by simpa using periodic_grad A d t 0
  rw [eq_neg_iff_add_eq_zero, ← avg_add hr hd]
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => dx_flux A d K h hh hp t ht x) ((hr.add hd).intervalIntegrable _ _),
    hu0, hg0, sub_self, zero_div]

theorem dt_cutoffEnergy (t : ℝ) (ht : 0 < t) :
    HasDerivAt (cutoffEnergy A d K h)
      (-avg (fun x => (test (heat A d K t) (grad A d t) h x - grad A d t x)^2)) t := by
  rw [← integrated_rate A d K h hh hp t ht.le]
  exact hasDerivAt_avg (continuousOn_density A d K h hh hp) (continuousOn_rate A d K h hh hp)
    (dt_density A d K h hh hp) ht

end Chowla.Weighted
