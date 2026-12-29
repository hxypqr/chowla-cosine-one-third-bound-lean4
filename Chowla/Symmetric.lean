import Chowla.Integer

/-! The symmetric exponential-sum formulation used in the manuscript. -/
noncomputable section
namespace Chowla
open Real Finset

/-- Normalized character sum for a finite set of signed frequencies. -/
def characterSum (S : Finset ℤ) (x : ℝ) : ℂ :=
  ∑ a ∈ S, Complex.exp (((2 * π * (a:ℝ) * x : ℝ) : ℂ) * Complex.I)

private theorem exp_pair (t : ℝ) :
    Complex.exp ((t:ℂ) * Complex.I) + Complex.exp ((-t:ℝ) * (Complex.I : ℂ)) =
      ((2 * cos t : ℝ) : ℂ) := by
  simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

/-- For S = −S, zero excluded, the character sum is real everywhere.
The theorem gives a minimizing phase with the exact factor of two
arising from grouping the frequencies into pairs. -/
theorem symmetric_exponential_min (S : Finset ℤ) (hs : ∀ a ∈ S, -a ∈ S)
    (h0 : 0 ∉ S) (hne : S.Nonempty) :
    (∀ y, (characterSum S y).im = 0) ∧
    ∃ x ∈ Set.Ico (0:ℝ) 1, (∀ y, (characterSum S x).re ≤ (characterSum S y).re) ∧
      ((S.card : ℝ) / 2) ^ (1/3 : ℝ) / 8 ≤ -(characterSum S x).re := by
  let A := S.filter (fun a => 0 < a)
  have ha (a : ℤ) : a ∈ A ↔ a ∈ S ∧ 0 < a := mem_filter
  have hsplit : S = A ∪ A.image Neg.neg := by
    ext a
    rw [mem_union, mem_image]
    constructor
    · intro h
      have hne' : a ≠ 0 := fun e => h0 (e ▸ h)
      rcases lt_or_gt_of_ne hne' with hl|hg
      · exact Or.inr ⟨-a, (ha _).mpr ⟨hs a h, by omega⟩, neg_neg a⟩
      · exact Or.inl ((ha _).mpr ⟨h,hg⟩)
    · rintro (h|⟨b,hb,rfl⟩)
      · exact ((ha _).mp h).1
      · exact hs _ ((ha _).mp hb).1
  have hno : ∀ a ∈ A, -a ∉ A := by
    intro a h hh
    have := ((ha _).mp h).2
    have := ((ha _).mp hh).2
    omega
  have hdis : Disjoint A (A.image Neg.neg) := by
    apply disjoint_left.mpr
    intro a h hh
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
    exact hno b hb h
  have hc : S.card = A.card + A.card := by
    rw [hsplit, card_union_of_disjoint hdis, card_image_of_injective _ neg_injective]
  have hAn : A.Nonempty := card_pos.mp (by have := card_pos.mpr hne; omega)
  have he (x : ℝ) : characterSum S x =
      ((2 * (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) : ℝ) : ℂ) := by
    unfold characterSum
    rw [hsplit, sum_union hdis, sum_image (neg_injective.injOn), ← sum_add_distrib,
      mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Int.cast_neg, mul_neg, neg_mul]
    exact exp_pair _
  constructor
  · intro y
    rw [he, Complex.ofReal_im]
  obtain ⟨x,hx,hmin,hb⟩ := chowla_integer_min A hno hAn
  refine ⟨x,hx,fun y => ?_,?_⟩
  · rw [he, he, Complex.ofReal_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (hmin y) (by norm_num)
  · have hcard : (S.card:ℝ) / 2 = (A.card:ℝ) := by rw [hc, Nat.cast_add]; ring
    rw [he, Complex.ofReal_re, hcard]
    linarith only [hb]

end Chowla
