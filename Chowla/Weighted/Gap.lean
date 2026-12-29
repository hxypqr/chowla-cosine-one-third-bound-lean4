import Chowla.Weighted.Balance
import Chowla.Weighted.Cutoff
import Chowla.Weighted.Diagonal
import Chowla.Weighted.Positivity

/-! Uniform control of the numerical gap in the weighted comparison.
A constant cutoff K² suffices for the minimum, including K below one. -/
noncomputable section
namespace Chowla.Weighted
open Finset Real Filter Set
open scoped Topology

private lemma scalar_gap (v : ℝ) (hl : 99/100 ≤ v) (hu : v ≤ 101/100) :
    (1/20 : ℝ) + (7/12 + 3/100) * (2 * v^2) + 1/48 * v^2 + 1/48 * v^4 ≤
      4/3 * v^3 := by
  have h₁ : (99/100 : ℝ)^2 ≤ v^2 := by nlinarith
  have h₂ : v^2 ≤ (101/100 : ℝ)^2 := by nlinarith
  have h₃ : 511/10000 ≤ (4/3) * v - (7/12 + 3/100) * 2 - 1/48 - 1/48 * v^2 := by
    linarith only [hl, h₂]
  nlinarith only [mul_le_mul h₁ h₃ (by norm_num) (sq_nonneg _)]

theorem frequency_gap (A : Finset ℕ) (d : ℕ → ℝ)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) :
    (A.card : ℝ) * (1/20) + (7/12 + 3/100) * (∑ a ∈ A, 2 * (d a)^2) +
      1/48 * (∑ a ∈ A, d a ^ 2) + 1/48 * (∑ a ∈ A, d a ^ 4) ≤
      4/3 * (∑ a ∈ A, d a ^ 3) := by
  have hs := Finset.sum_le_sum (s := A)
    (fun a ha => scalar_gap (d a) (hd a ha).1 (hd a ha).2)
  simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using hs

/-- Combine the differential comparison with the two endpoint bounds.
This lemma isolates the properties of the mixed-term primitive. -/
theorem strict_shift_from_mixed (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100)
    (K : ℝ) (hK : 0 < K) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
    (M : ℝ → ℝ) (hMc : ContinuousOn M (Ici 0))
    (hMp : ∀ t, 0 ≤ t → 0 ≤ M t)
    (hM₀ : M 0 ≤ (3/100) * ∑ a ∈ A, 2 * (d a)^2)
    (hM : ∀ t, 0 < t → DifferentiableAt ℝ M t ∧
      avg (fun x => max (heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
        grad A d t x ^ 2 / heat A d K t x) ≤ -deriv M t) :
    (A.card : ℝ) ≤ 2160 * K^3 := by
  have hdn : ∀ a ∈ A, 0 ≤ d a := fun a ha => le_trans (by norm_num) (hd a ha).1
  have hh : 0 < K^2 := by positivity
  have he := balance A d hdn hA K hK hp (fun t => diagonalEnergy A d K t + M t)
    (cutoffEnergy A d K (K^2))
    ((continuousOn_diagonalEnergy A d K hp).add hMc)
    (continuousOn_cutoffEnergy A d K _ hh hp)
    (fun t ht => add_nonneg (diagonalEnergy_nonneg A d K t ht) (hMp t ht))
    (cutoffEnergy_nonneg A d K _ hh hp) (fun t ht => by
      have hf := differentiableAt_diagonalEnergy A d K hp t ht
      have hm := (hM t ht).1
      refine ⟨hf.add hm, ?_⟩
      rw [deriv_fun_add hf hm, neg_add]
      exact add_le_add (diagonal A d hA K hp t ht) (hM t ht).2)
    (dt_cutoffEnergy A d K _ hh hp)
  have hc := cutoffEnergy_le A d K _ hh hp
  rw [avg_heat A d hA] at hc
  linarith only [he, hc, diagonalEnergy_le A d K, frequency_gap A d hd, hM₀]

end Chowla.Weighted
