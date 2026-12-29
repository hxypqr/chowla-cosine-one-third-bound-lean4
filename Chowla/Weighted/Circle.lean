import Chowla.Integer
import Chowla.Weighted.Main

/-! The theorem on the compact quotient ℝ/ℤ, with an attained minimum. -/
noncomputable section
namespace Chowla.Weighted
open Real Set

theorem cosineSum_periodic (A : Finset ℕ) (d : ℕ → ℝ) : Function.Periodic (cosineSum A d) 1 := by
  intro x
  unfold cosineSum
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add, mul_one, mul_comm (2 * π) (a:ℝ), cos_add_nat_mul_two_pi]

/-- The one-periodic cosine sum descends to the additive circle. -/
def circleCosineSum (A : Finset ℕ) (d : ℕ → ℝ) : AddCircle (1:ℝ) → ℝ := (cosineSum_periodic A d).lift

@[simp] theorem circleCosineSum_coe (A : Finset ℕ) (d : ℕ → ℝ) (x : ℝ) :
    circleCosineSum A d x = cosineSum A d x :=
  (cosineSum_periodic A d).lift_coe x

theorem continuous_circleCosineSum (A : Finset ℕ) (d : ℕ → ℝ) : Continuous (circleCosineSum A d) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
  change Continuous (cosineSum A d)
  unfold cosineSum
  fun_prop

theorem ruzsa_circle_min (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty) :
    ∃ x : AddCircle (1:ℝ), (∀ y, circleCosineSum A d x ≤ circleCosineSum A d y) ∧
      circleCosineSum A d x ≤ -(1/26 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_circleCosineSum A d).continuousOn
  obtain ⟨y, hy⟩ := ruzsa_cosine A d hA hd hne
  have hmin := isMinOn_univ_iff.mp hx
  exact ⟨x, hmin, (hmin y).trans (by simpa only [circleCosineSum_coe] using hy)⟩

theorem ruzsa_interval_min (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty) :
    ∃ x ∈ Ico (0:ℝ) 1, (∀ y, cosineSum A d x ≤ cosineSum A d y) ∧
      cosineSum A d x ≤ -(1/26 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨z, hmin, hz⟩ := ruzsa_circle_min A d hA hd hne
  let x := AddCircle.equivIco (1:ℝ) 0 z
  have hx : cosineSum A d x = circleCosineSum A d z := by
    rw [← circleCosineSum_coe, show ((x:ℝ) : AddCircle (1:ℝ)) = z from AddCircle.coe_equivIco]
  refine ⟨x, by simpa using x.property, fun y => ?_, hx.trans_le hz⟩
  exact hx.trans_le ((hmin y).trans_eq (circleCosineSum_coe A d y))

/-- Literal infimum formulation. The infimum is attained by `ruzsa_circle_min`. -/
theorem ruzsa_circle (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty) :
    (1/26 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) ≤ -sInf (range (circleCosineSum A d)) := by
  obtain ⟨x, hmin, hx⟩ := ruzsa_circle_min A d hA hd hne
  have hleast : IsLeast (range (circleCosineSum A d)) (circleCosineSum A d x) :=
    ⟨mem_range_self x, by rintro _ ⟨y, rfl⟩; exact hmin y⟩
  rw [hleast.csInf_eq]
  linarith only [hx]


/-- Ruzsa's minimum on nonzero signed frequencies without opposite pairs. -/
theorem ruzsa_integer_min (A : Finset ℤ) (d : ℤ → ℝ) (hA : ∀ a ∈ A, -a ∉ A)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty) :
    ∃ x ∈ Set.Ico (0:ℝ) 1,
      (∀ y : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
        ∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * y)) ∧
      (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤ -(1/26 : ℝ) * (A.card:ℝ) ^ (1/3:ℝ) := by
  let c := fun n : ℕ => if (n:ℤ) ∈ A then d n else d (-(n:ℤ))
  have hc : ∀ a ∈ A, c a.natAbs = d a := by
    intro a ha
    dsimp only [c]
    rcases Int.natAbs_eq a with h|h
    · rw [← h, if_pos ha]
    · have h' : (a.natAbs:ℤ) = -a := by omega
      rw [h', if_neg (hA _ ha), neg_neg]
  have hb : ∀ n ∈ A.image Int.natAbs, 99/100 ≤ c n ∧ c n ≤ 101/100 := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    rw [hc a ha]
    exact hd a ha
  have he (x : ℝ) : cosineSum (A.image Int.natAbs) c x =
      ∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x) := fold_signed A hA d c hc x
  simpa only [he, Finset.card_image_of_injOn (natAbs_injOn A hA)] using
    ruzsa_interval_min (A.image Int.natAbs) c (natAbs_positive A hA) hb (hne.image Int.natAbs)

end Chowla.Weighted
