import Chowla.Weighted.Gap
import Chowla.Weighted.Bellman
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ruzsa's variable-coefficient minimum

The signed idempotence error is handled by the two-speed Bellman potential.
The cutoff is constant in space and in time.
-/
noncomputable section
namespace Chowla.Weighted
open Finset Real Set Filter
open scoped Topology

/-- A weighted cosine polynomial of period one. -/
def cosineSum (A : Finset ℕ) (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ a ∈ A, d a * Real.cos (2 * Real.pi * (a : ℝ) * x)

theorem heat_zero (A : Finset ℕ) (d : ℕ → ℝ) (K x : ℝ) :
    heat A d K 0 x = K + 2 * cosineSum A d (x / (2 * π)) := by
  unfold heat cosineSum
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [neg_zero, zero_mul, exp_zero, mul_one, mul_assoc,
    show 2 * π * (a:ℝ) * (x / (2 * π)) = (a:ℝ) * x by field_simp]

theorem strict_shift_bound (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100)
    (K : ℝ) (hK : 0 < K) (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x) :
    (A.card : ℝ) ≤ 2160 * K^3 :=
  strict_shift_from_mixed A d hA hd K hK hp (bellmanEnergy A d K)
    (continuousOn_bellmanEnergy A d K hp) (bellmanEnergy_nonneg A d hA K hp)
    (bellmanEnergy_le A d hA K hp hd) (dt_bellmanEnergy A d K hp)

theorem shift_bound (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty)
    (K : ℝ) (hK : ∀ x, 0 ≤ heat A d K 0 x) :
    (A.card : ℝ) ≤ 2160 * K^3 := by
  obtain ⟨a, ha⟩ := hne
  have hk : 0 < K := lt_of_lt_of_le (by linarith [(hd a ha).1]) (coef_le_shift A d hA K hK a ha)
  have hc : Continuous (fun s : ℝ => 2160 * s^3) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi K) (x := K))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hks : K < s := hs
  apply strict_shift_bound A d hA hd s (hk.trans hks)
  have hlo : ∀ x, s-K ≤ heat A d s 0 x := by
    intro x
    have hx := hK x
    unfold heat at hx ⊢
    linarith
  exact fun t ht x => (sub_pos.mpr hks).trans_le (heat_lb A d s (s-K) hlo t ht x)

/-- Explicit uniform lower bound for the depth of a negative value. -/
theorem ruzsa_cosine (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty) :
    ∃ x : ℝ, cosineSum A d x ≤ -(1/26 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  let R := (A.card : ℝ) ^ (1/3 : ℝ)
  let K := 2/26 * R
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hR : R^3 = (A.card : ℝ) := by
    simpa [R, one_div] using Real.rpow_inv_natCast_pow hn.le (by decide : (3:ℕ) ≠ 0)
  have hk : K^3 = 8/17576 * (A.card : ℝ) := by
    dsimp only [K]
    rw [mul_pow, hR]
    ring
  by_contra! h
  have h0 : ∀ x, 0 ≤ heat A d K 0 x := by
    intro x
    rw [heat_zero]
    have h' : -(1/26 : ℝ)*R < cosineSum A d (x / (2*π)) := h _
    dsimp only [K]
    linarith only [h']
  linarith only [shift_bound A d hA hd hne K h0, hk, hn]

end Chowla.Weighted
