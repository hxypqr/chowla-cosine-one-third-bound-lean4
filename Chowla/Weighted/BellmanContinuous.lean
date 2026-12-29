import Chowla.Weighted.BellmanDefs

/-! Continuity at the branch boundary. The logarithm is evaluated
only where both coordinates are strictly positive. -/
noncomputable section
namespace Chowla.Weighted
open Real Filter
open scoped Topology

variable {α : Type*} [TopologicalSpace α] {f g : α → ℝ} {a : α}

private theorem glue_cont {u v : α → ℝ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hu : ContinuousAt u a) (hv : f a ≤ g a → ContinuousAt v a)
    (he : f a = g a → u a = v a) :
    ContinuousAt (fun z => if g z ≤ f z then u z else v z) a := by
  rcases lt_trichotomy (f a) (g a) with h|h|h
  · apply (hv h.le).congr
    filter_upwards [hf.eventually_lt hg h] with z hz
    simp [not_le.mpr hz]
  · unfold ContinuousAt
    simp only [if_pos h.ge]
    apply Tendsto.if
    · exact hu.tendsto.mono_left inf_le_left
    · rw [he h]
      exact (hv h.le).tendsto.mono_left inf_le_left
  · apply hu.congr
    filter_upwards [hg.eventually_lt hf h] with z hz
    simp [hz.le]

variable (hf : ContinuousAt f a) (hg : ContinuousAt g a) (h : 0 < f a)
include hf hg h

private theorem cont_log (hle : f a ≤ g a) :
    ContinuousAt (fun z => log (f z / g z)) a :=
  (hf.div hg (h.trans_le hle).ne').log (div_pos h (h.trans_le hle)).ne'

theorem continuousAt_B : ContinuousAt (fun z => B (f z) (g z)) a := by
  unfold B
  apply glue_cont hf hg (by fun_prop)
  · intro hle
    have hl := cont_log hf hg h hle
    fun_prop
  · intro he
    rw [← he, div_self h.ne', log_one]
    ring

theorem continuousAt_Bx : ContinuousAt (fun z => Bx (f z) (g z)) a := by
  unfold Bx
  apply glue_cont hf hg hf
  · intro hle
    have hl := cont_log hf hg h hle
    fun_prop
  · intro he
    rw [← he, div_self h.ne', log_one]
    ring

theorem continuousAt_By : ContinuousAt (fun z => By (f z) (g z)) a := by
  unfold By
  apply glue_cont hf hg (by fun_prop)
  · intro hle
    have hl := cont_log hf hg h hle
    fun_prop
  · intro he
    rw [← he, div_self h.ne', log_one]
    ring

theorem continuousAt_Bxx : ContinuousAt (fun z => Bxx (f z) (g z)) a := by
  unfold Bxx
  apply glue_cont hf hg continuousAt_const
  · intro _
    exact (continuousAt_const.mul hg).div hf h.ne' |>.sub continuousAt_const
  · intro he
    rw [← he]
    field_simp
    ring

theorem continuousAt_Bxy : ContinuousAt (fun z => Bxy (f z) (g z)) a := by
  unfold Bxy
  apply glue_cont hf hg continuousAt_const
  · intro hle
    exact continuousAt_const.mul (cont_log hf hg h hle)
  · intro he
    rw [← he, div_self h.ne', log_one, mul_zero]

theorem continuousAt_Byy : ContinuousAt (fun z => Byy (f z) (g z)) a := by
  unfold Byy
  apply glue_cont hf hg continuousAt_const
  · intro hle
    exact continuousAt_const.sub ((continuousAt_const.mul hf).div hg (h.trans_le hle).ne')
  · intro he
    rw [← he]
    field_simp
    ring

end Chowla.Weighted
