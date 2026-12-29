import Chowla.Circle

/-! Folding signed, nonzero frequencies with no opposite pairs. -/
noncomputable section
namespace Chowla
open Real

variable (A : Finset ℤ) (hA : ∀ a ∈ A, -a ∉ A)

include hA

theorem natAbs_injOn : Set.InjOn Int.natAbs (↑A : Set ℤ) := by
  intro a ha b hb hab
  have h : a = b ∨ -a = b := by omega
  exact h.resolve_right (fun he => hA a ha (he.symm ▸ hb))

theorem natAbs_positive : ∀ n ∈ A.image Int.natAbs, 0 < n := by
  intro n hn
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
  apply Int.natAbs_pos.mpr
  intro he
  subst a
  exact hA 0 ha (by simpa using ha)

/-- Reindex a signed-frequency sum using any coefficients that agree
along the injective absolute-value map. -/
theorem fold_signed (d : ℤ → ℝ) (c : ℕ → ℝ) (hc : ∀ a ∈ A, c a.natAbs = d a) (x : ℝ) :
    (∑ n ∈ A.image Int.natAbs, c n * cos (2 * π * (n:ℝ) * x)) =
      ∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x) := by
  rw [Finset.sum_image (natAbs_injOn A hA)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hc a ha]
  have hor : (a:ℝ) = (a.natAbs:ℝ) ∨ (a:ℝ) = -(a.natAbs:ℝ) := by
    rcases Int.natAbs_eq a with h|h
    · left; simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) h
    · right; simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) h
  rcases hor with h|h
  · rw [h]
  · rw [h, mul_neg, neg_mul, cos_neg]

/-- Signed version. The no-opposites hypothesis excludes zero as well. -/
theorem chowla_integer_min (hne : A.Nonempty) :
    ∃ x ∈ Set.Ico (0:ℝ) 1,
      (∀ y : ℝ, (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) ≤ ∑ a ∈ A, cos (2 * π * (a:ℝ) * y)) ∧
      (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) ≤ -(1/16 : ℝ) * (A.card:ℝ) ^ (1/3:ℝ) := by
  have he (x : ℝ) : cosineSum (A.image Int.natAbs) x =
      ∑ a ∈ A, cos (2 * π * (a:ℝ) * x) := by
    simpa only [cosineSum, one_mul] using
      fold_signed A hA (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) x
  simpa only [he, Finset.card_image_of_injOn (natAbs_injOn A hA)] using
    chowla_interval_min (A.image Int.natAbs) (natAbs_positive A hA) (hne.image Int.natAbs)

end Chowla
