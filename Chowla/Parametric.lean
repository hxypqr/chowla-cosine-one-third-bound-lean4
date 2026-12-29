import Chowla.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
namespace Chowla
open Real Set MeasureTheory Filter

theorem continuousOn_avg {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun t => avg (f t)) (Ici 0) := by
  rw [continuousOn_iff_continuous_restrict]
  have hc : Continuous (Function.uncurry (fun t : Ici (0:ℝ) => f t)) := by
    apply hf.comp_continuous (f := fun z : Ici (0:ℝ) × ℝ => ((z.1 : ℝ), z.2))
    · fun_prop
    · exact fun z => ⟨z.1.property, mem_univ _⟩
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hc (continuous_const (y := 2 * π))).div_const _

theorem continuous_space_of_continuousOn {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) : Continuous (f t) := by
  exact hf.comp_continuous (f := fun x : ℝ => (t, x))
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ _⟩)

theorem hasDerivAt_avg {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ univ))
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => f s x) (g t x) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => avg (f s)) (avg (g t)) t := by
  let I := Icc (t/2) (2*t)
  have hI : I ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  have hp : ∀ s ∈ I, 0 < s := fun s hs => lt_of_lt_of_le (by linarith : 0 < t/2) hs.1
  have hcs : ContinuousOn (Function.uncurry g) (I ×ˢ uIcc 0 (2*π)) :=
    hg.mono fun z hz => ⟨(hp _ hz.1).le, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hcs
  have hm : ∀ᶠ s in nhds t, AEStronglyMeasurable (f s) (volume.restrict (uIoc 0 (2 * π))) :=
    eventually_of_mem hI fun s hs =>
      (continuous_space_of_continuousOn hf (hp _ hs).le).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C) hI hm
    ((continuous_space_of_continuousOn hf ht.le).intervalIntegrable _ _)
    (continuous_space_of_continuousOn hg ht.le).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => hC (s, x) ⟨hs, uIoc_subset_uIcc hx⟩)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun x _ s hs => hd s (hp s hs) x)).2.div_const _

end Chowla

