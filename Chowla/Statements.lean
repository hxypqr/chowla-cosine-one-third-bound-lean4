import Chowla.Circle

/-! Public statements using only Mathlib definitions. -/
noncomputable section
namespace Chowla
open Finset Real Set

/-- The minimum is attained in the standard half-open unit interval. -/
theorem chowla_one_third (N : ℕ) (hN : 1 ≤ N) (A : Finset ℕ) (ha : 0 ∉ A)
    (hcard : A.card = N) :
    ∃ x ∈ Ico (0:ℝ) 1,
      (∀ y : ℝ, (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) ≤
        ∑ a ∈ A, cos (2 * π * (a:ℝ) * y)) ∧
      (N:ℝ) ^ (1/3:ℝ) / 16 ≤ -(∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) := by
  have hA : ∀ a ∈ A, 0 < a := fun a h => Nat.pos_of_ne_zero fun he => ha (he ▸ h)
  have hne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx, hm, hb⟩ := chowla_interval_min A hA hne
  refine ⟨x, hx, hm, ?_⟩
  unfold cosineSum at hb
  rw [hcard] at hb
  linarith only [hb]

/-- The uniform quantifiers in the manuscript, with all real
representatives of the circle allowed. -/
theorem chowla_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
      c * (N:ℝ) ^ (1/3:ℝ) ≤
      -sInf (range (fun x : ℝ => ∑ a ∈ A, cos (2 * π * (a:ℝ) * x))) := by
  refine ⟨1/16, by norm_num, ?_⟩
  intro N hN A ha hcard
  obtain ⟨x, _, hmin, hx⟩ := chowla_one_third N hN A ha hcard
  let f := fun x : ℝ => ∑ a ∈ A, cos (2 * π * (a:ℝ) * x)
  have he : IsLeast (range f) (f x) := by
    refine ⟨mem_range_self x, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hmin y
  change _ ≤ -sInf (range f)
  rw [he.csInf_eq]
  dsimp only [f]
  linarith only [hx]

end Chowla
