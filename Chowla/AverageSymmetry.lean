import Chowla.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Measure-preserving operations on the circle and continuity of convolutions. -/

noncomputable section
namespace Chowla
open Function Real MeasureTheory Set

theorem avg_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  have hi : IntegrableOn (uncurry f) (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  unfold avg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral_intervalIntegral_swap hi]

theorem continuous_avg {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ}
    (hf : Continuous (uncurry f)) : Continuous (fun x => avg (f x)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 (2 * π)).div_const _

variable {f g : ℝ → ℝ}

theorem continuous_conv (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv f g) :=
  continuous_avg (f := fun x y => f (x - y) * g y)
    ((hf.comp (continuous_fst.sub continuous_snd)).mul (hg.comp continuous_snd))

theorem avg_sub_left (hf : Periodic f (2 * π)) (c : ℝ) :
    avg (fun x => f (c - x)) = avg f := by
  unfold avg
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel, zero_add] using
    congrArg (fun a : ℝ => a / (2 * π)) (hf.intervalIntegral_add_eq (c - 2 * π) 0)

theorem avg_add_right (hf : Periodic f (2 * π)) (c : ℝ) :
    avg (fun x => f (x + c)) = avg f := by
  unfold avg
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) c,
    hf.intervalIntegral_add_eq c 0, zero_add]

theorem avg_neg (hf : Periodic f (2 * π)) :
    avg (fun x => f (-x)) = avg f := by
  simpa only [zero_sub] using avg_sub_left hf 0

theorem conv_comm (hf : Periodic f (2 * π)) (hg : Periodic g (2 * π)) :
    conv f g = conv g f := by
  funext x
  have h : Periodic (fun y => f (x - y) * g y) (2 * π) := by
    intro y
    simp only [← sub_sub, hf.sub_eq, hg y]
  unfold conv
  rw [← avg_sub_left h x]
  simp only [sub_sub_cancel, mul_comm]

end Chowla
