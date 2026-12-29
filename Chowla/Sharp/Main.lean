import Chowla.Sharp.Bounds
import Chowla.Sharp.Balance
import Chowla.Weighted.Cutoff
import Chowla.Weighted.Diagonal
import Chowla.Weighted.Positivity

/-! Four-percent interval via normalization by the ratio of the third
and second coefficient moments, as in the weighted argument. -/
noncomputable section
namespace Chowla.Sharp
open Finset Real Filter Set
open scoped Topology

def score (A : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  4/3 * (∑ a ∈ A, d a ^ 3) - (7/6 + 1/13 + 1/320) * (∑ a ∈ A, d a ^ 2)
    - 1/640 * (∑ a ∈ A, d a ^ 4) - (91/2) * defectSq A d

theorem strict_score_bound (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hK : 0 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < Weighted.heat A d K t x) :
    score A d ≤ 1360 * K^3 := by
  have hh : 0 < K^2 := by positivity
  have he := balance A d hd hA K hK hp (fun t => Weighted.diagonalEnergy A d K t + bellmanEnergy A d K t)
    (Weighted.cutoffEnergy A d K (K^2))
    ((Weighted.continuousOn_diagonalEnergy A d K hp).add (continuousOn_bellmanEnergy A d K hp))
    (Weighted.continuousOn_cutoffEnergy A d K _ hh hp)
    (fun t ht => add_nonneg (Weighted.diagonalEnergy_nonneg A d K t ht)
      (bellmanEnergy_nonneg A d hA K hp t ht))
    (Weighted.cutoffEnergy_nonneg A d K _ hh hp) (fun t ht => by
      have hf := Weighted.differentiableAt_diagonalEnergy A d K hp t ht
      have hm := dt_bellmanEnergy A d K hp t ht
      refine ⟨hf.add hm.1, ?_⟩
      rw [deriv_fun_add hf hm.1, neg_add]
      exact add_le_add (Weighted.diagonal A d hA K hp t ht) hm.2)
    (Weighted.dt_cutoffEnergy A d K _ hh hp)
  have hc := Weighted.cutoffEnergy_le A d K _ hh hp
  rw [Weighted.avg_heat A d hA] at hc
  have hD := Weighted.diagonalEnergy_le A d K
  rw [← mul_sum] at hD
  unfold score
  linarith only [he, hc, hD, bellmanEnergy_defect A d hA K (hp 0 le_rfl)]

/-- A nonnegative shift gives a cubic bound on the coefficient score. -/
theorem score_bound (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hK : ∀ x, 0 ≤ Weighted.heat A d K 0 x) :
    score A d ≤ 1360 * K^3 := by
  have hk : 0 ≤ K := by simpa only [Weighted.avg_heat A d hA] using avg_nonneg hK
  have hc : Continuous (fun s : ℝ => 1360 * s^3) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi K) (x := K))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hks : K < s := hs
  apply strict_score_bound A d hA hd s (hk.trans_lt hks)
  have hlo : ∀ x, s-K ≤ Weighted.heat A d s 0 x := by
    intro x
    have hx := hK x
    unfold Weighted.heat at hx ⊢
    linarith
  exact fun t ht x => (sub_pos.mpr hks).trans_le (Weighted.heat_lb A d s (s-K) hlo t ht x)

private theorem normalized_score (A : Finset ℕ) (d : ℕ → ℝ)
    (hC : 0 < ∑ a ∈ A, d a ^ 3)
    (hvar : (∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4) ≤
      (625/624) * (∑ a ∈ A, d a ^ 3)^2)
    (r : ℝ) (hr : 0 < r) (hscale : r * (∑ a ∈ A, d a ^ 3) = ∑ a ∈ A, d a ^ 2) :
    (1/84) * r^3 * (∑ a ∈ A, d a ^ 3) ≤ score A (fun a => r * d a) := by
  have hv : r * (∑ a ∈ A, d a ^ 4) ≤ (625/624) * (∑ a ∈ A, d a ^ 3) := by
    rw [← hscale] at hvar
    apply le_of_mul_le_mul_right _ hC
    linarith only [hvar]
  have hq := mul_le_mul_of_nonneg_left hv (show 0 ≤ r^3 by positivity)
  have hp := congrArg (fun u : ℝ => r^2 * u) hscale
  have hn : 0 ≤ r^3 * (∑ a ∈ A, d a ^ 3) := by positivity
  simp only [score, defectSq_eq, mul_pow, ← mul_sum]
  linarith only [hp, hq, hn]

/-- A scale-free weighted cube-root estimate. The coefficient vector
may have zeros, with no individual upper bound. -/
theorem ruzsa_moments (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a)
    (hvar : (∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4) ≤
      (625/624) * (∑ a ∈ A, d a ^ 3)^2) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/100 : ℝ) * (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ) := by
  by_cases hz : ∀ a ∈ A, d a = 0
  · refine ⟨0, ?_⟩
    rw [sum_eq_zero (fun a ha => by rw [hz a ha, zero_mul]),
      sum_eq_zero (fun a ha => by rw [hz a ha]; norm_num),
      Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0), mul_zero]
  push Not at hz
  obtain ⟨b, hb, hdb⟩ := hz
  have hpos := (hd b hb).lt_of_ne (Ne.symm hdb)
  have hP : 0 < ∑ a ∈ A, d a ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨b, hb, by positivity⟩
  have hC : 0 < ∑ a ∈ A, d a ^ 3 :=
    sum_pos' (fun a ha => pow_nonneg (hd a ha) _) ⟨b, hb, by positivity⟩
  let r := (∑ a ∈ A, d a ^ 2) / (∑ a ∈ A, d a ^ 3)
  have hr : 0 < r := div_pos hP hC
  have hs := normalized_score A d hC hvar r hr (div_mul_cancel₀ _ hC.ne')
  let R := (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ)
  let K := r * (2/100) * R
  have hR : R^3 = ∑ a ∈ A, d a ^ 3 := by
    simpa [R, one_div] using Real.rpow_inv_natCast_pow hC.le (by decide : (3:ℕ) ≠ 0)
  have hk : 1360 * K^3 < score A (fun a => r * d a) := by
    dsimp only [K]
    rw [mul_pow, mul_pow, hR]
    linarith only [hs, show 0 < r^3 * (∑ a ∈ A, d a ^ 3) by positivity]
  by_contra! h
  apply (not_le.mpr hk)
  apply score_bound A _ hA (fun a ha => mul_nonneg hr.le (hd a ha))
  intro x
  have hx := mul_lt_mul_of_pos_left (h (x/(2*π))) hr
  have he : Weighted.heat A (fun a => r * d a) K 0 x =
      K + 2 * (r * ∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * (x/(2*π)))) := by
    rw [Weighted.heat, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [neg_zero, zero_mul, exp_zero, mul_one,
      show 2 * π * (a:ℝ) * (x / (2 * π)) = (a:ℝ) * x by field_simp]
    ring
  rw [he]
  dsimp only [K, R]
  linarith only [hx]

/-- Bounding the normalized weighted variance by the coefficient interval.
The inequality follows by averaging (d−l)(h−d) against d² and completing
a square. -/
theorem interval_moments (A : Finset ℕ) (d : ℕ → ℝ) (l h : ℝ)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hd : ∀ a ∈ A, l ≤ d a ∧ d a ≤ h) :
    4*l*h * ((∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4)) ≤
      (l+h)^2 * (∑ a ∈ A, d a ^ 3)^2 := by
  have hi : (∑ a ∈ A, d a ^ 4) + l*h * (∑ a ∈ A, d a ^ 2) ≤
      (l+h) * (∑ a ∈ A, d a ^ 3) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have he := mul_nonneg (sub_nonneg.mpr (hd a ha).1) (sub_nonneg.mpr (hd a ha).2)
    linarith only [mul_nonneg he (sq_nonneg (d a))]
  have hm := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*l*h * (∑ a ∈ A, d a ^ 2) by positivity)
  linarith only [hm, sq_nonneg ((l+h) * (∑ a ∈ A, d a ^ 3) - 2*l*h * (∑ a ∈ A, d a ^ 2))]

/-- In particular a full interval of ratio 13/12 works, uniformly in
its scale and independently of the number of distinct weights. -/
theorem ruzsa_ratio (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (l : ℝ) (hl : 0 < l) (hd : ∀ a ∈ A, l ≤ d a ∧ d a ≤ (13/12)*l) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/100 : ℝ) * (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ) := by
  apply ruzsa_moments A d hA (fun a ha => hl.le.trans (hd a ha).1)
  have hi := interval_moments A d l (13/12*l) hl.le (by positivity) hd
  apply le_of_mul_le_mul_left _ (show 0 < l^2 by positivity)
  linarith only [hi, mul_nonneg (sq_nonneg l) (sq_nonneg (∑ a ∈ A, d a ^ 3))]


/-- The larger symmetric interval mentioned in the manuscript.
This is the minimum estimate, with all constants explicit. -/
theorem ruzsa_four_percent (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 96/100 ≤ d a ∧ d a ≤ 104/100) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/105 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) := by
  obtain ⟨x,hx⟩ := ruzsa_ratio A d hA (96/100) (by norm_num)
    (fun a ha => ⟨(hd a ha).1, by linarith only [(hd a ha).2]⟩)
  refine ⟨x, hx.trans ?_⟩
  have hs : (A.card : ℝ) * (96/100)^3 ≤ ∑ a ∈ A, d a ^ 3 := by
    simpa only [sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := A) (fun a ha =>
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 96/100) (hd a ha).1 3)
  have hr := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/3)
  have he : (((96/100 : ℝ)^3) ^ (1/3 : ℝ)) = 96/100 := by
    simpa [one_div] using Real.pow_rpow_inv_natCast
      (by norm_num : (0:ℝ) ≤ 96/100) (by decide : (3:ℕ) ≠ 0)
  rw [Real.mul_rpow (by positivity) (by positivity), he] at hr
  linarith only [hr, show 0 ≤ (A.card:ℝ) ^ (1/3:ℝ) by positivity]

end Chowla.Sharp
