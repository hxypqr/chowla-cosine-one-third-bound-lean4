import Chowla.Main

/-! The theorem on the compact quotient ℝ/ℤ, with an attained minimum. -/
noncomputable section
namespace Chowla
open Real Set

theorem cosineSum_periodic (A : Finset ℕ) : Function.Periodic (cosineSum A) 1 := by
  intro x
  unfold cosineSum
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add, mul_one, mul_comm (2 * π) (a:ℝ), cos_add_nat_mul_two_pi]

/-- The one-periodic cosine sum descends to the additive circle. -/
def circleCosineSum (A : Finset ℕ) : AddCircle (1:ℝ) → ℝ := (cosineSum_periodic A).lift

@[simp] theorem circleCosineSum_coe (A : Finset ℕ) (x : ℝ) :
    circleCosineSum A x = cosineSum A x :=
  (cosineSum_periodic A).lift_coe x

theorem continuous_circleCosineSum (A : Finset ℕ) : Continuous (circleCosineSum A) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
  change Continuous (cosineSum A)
  unfold cosineSum
  fun_prop

theorem chowla_circle_min (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x : AddCircle (1:ℝ), (∀ y, circleCosineSum A x ≤ circleCosineSum A y) ∧
      circleCosineSum A x ≤ -(1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_circleCosineSum A).continuousOn
  obtain ⟨y, hy⟩ := chowla_cosine A hA hne
  have hmin := isMinOn_univ_iff.mp hx
  exact ⟨x, hmin, (hmin y).trans (by simpa only [circleCosineSum_coe] using hy)⟩

theorem chowla_interval_min (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x ∈ Ico (0:ℝ) 1, (∀ y, cosineSum A x ≤ cosineSum A y) ∧
      cosineSum A x ≤ -(1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨z, hmin, hz⟩ := chowla_circle_min A hA hne
  let x := AddCircle.equivIco (1:ℝ) 0 z
  have hx : cosineSum A x = circleCosineSum A z := by
    rw [← circleCosineSum_coe, show ((x:ℝ) : AddCircle (1:ℝ)) = z from AddCircle.coe_equivIco]
  refine ⟨x, by simpa using x.property, fun y => ?_, hx.trans_le hz⟩
  exact hx.trans_le ((hmin y).trans_eq (circleCosineSum_coe A y))

/-- Literal infimum formulation. The infimum is attained by `chowla_circle_min`. -/
theorem chowla_circle (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    (1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) ≤ -sInf (range (circleCosineSum A)) := by
  obtain ⟨x, hmin, hx⟩ := chowla_circle_min A hA hne
  have hleast : IsLeast (range (circleCosineSum A)) (circleCosineSum A x) :=
    ⟨mem_range_self x, by rintro _ ⟨y, rfl⟩; exact hmin y⟩
  rw [hleast.csInf_eq]
  linarith only [hx]

end Chowla
