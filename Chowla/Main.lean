import Chowla.Balance
import Chowla.Cutoff
import Chowla.Diagonal
import Chowla.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Chowla's cosine problem via the constant cutoff -/
noncomputable section
namespace Chowla
open Finset Real Set Filter
open scoped Topology

/-- The main comparison at a strictly positive shift. -/
theorem strict_shift_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hK : 1 < K) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x) :
    (A.card : ℝ) ≤ 477 * ((K^2-K) * K) := by
  have hh : 0 < K^2-K := by nlinarith
  have he := balance A hA K hK hp (diagonalEnergy A K) (cutoffEnergy A K (K^2-K))
    (continuousOn_diagonalEnergy A K hp) (continuousOn_cutoffEnergy A K _ hh hp)
    (diagonalEnergy_nonneg A K) (cutoffEnergy_nonneg A K _ hh hp)
    (fun t ht => ⟨differentiableAt_diagonalEnergy A K hp t ht, diagonal A hA K hp t ht⟩)
    (dt_cutoffEnergy A K _ hh hp)
  have hc := cutoffEnergy_le A K _ hh hp
  rw [avg_heat A hA] at hc
  rw [diagonalEnergy_initial] at he
  linarith only [he, hc, show 0 ≤ (A.card : ℝ) by positivity]

/-- A closed inequality for every constant making the initial sum nonnegative.
The right limit allows zeros of the shifted sum and handles K = 1. -/
theorem shift_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty)
    (K : ℝ) (hK : ∀ x, 0 ≤ heat A K 0 x) :
    (A.card : ℝ) ≤ 477 * ((K^2-K) * K) := by
  have h1 := one_le_shift A hA hne K hK
  have hc : Continuous (fun s : ℝ => 477 * ((s^2-s)*s)) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi K) (x := K))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hks : K < s := hs
  apply strict_shift_bound A hA s (h1.trans_lt hks)
  have hlo : ∀ x, s-K ≤ heat A s 0 x := by
    intro x
    have hx := hK x
    unfold heat at hx ⊢
    linarith
  exact fun t ht x => (sub_pos.mpr hks).trans_le (heat_lb A s (s-K) hlo t ht x)

/-- The cosine polynomial, with the phase normalized to period one. -/
def cosineSum (A : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ A, Real.cos (2 * Real.pi * (a : ℝ) * x)

theorem heat_zero (A : Finset ℕ) (K x : ℝ) :
    heat A K 0 x = K + 2 * cosineSum A (x / (2 * π)) := by
  unfold heat cosineSum
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [neg_zero, zero_mul, exp_zero, mul_one,
    show 2 * π * (a:ℝ) * (x / (2 * π)) = (a:ℝ) * x by field_simp]

/-- Explicit uniform lower bound for the depth of a negative value. -/
theorem chowla_cosine (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x : ℝ, cosineSum A x ≤ -(1/16 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  let R := (A.card : ℝ) ^ (1/3 : ℝ)
  let K := 2/16 * R
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hR : R^3 = (A.card : ℝ) := by
    simpa [R, one_div] using Real.rpow_inv_natCast_pow hn.le (by decide : (3:ℕ) ≠ 0)
  have hk : K^3 = 8/4096 * (A.card : ℝ) := by
    dsimp only [K]
    rw [mul_pow, hR]
    ring
  by_contra! h
  have h0 : ∀ x, 0 ≤ heat A K 0 x := by
    intro x
    rw [heat_zero]
    have h' : -(1/16 : ℝ)*R < cosineSum A (x / (2*π)) := h _
    dsimp only [K]
    linarith only [h']
  nlinarith only [shift_bound A hA hne K h0, hk, hn, sq_nonneg K]

end Chowla
