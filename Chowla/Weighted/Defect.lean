import Chowla.Weighted.Gap
import Chowla.Weighted.Bellman
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A global coefficient-defect criterion

The pointwise interval restriction can be replaced by a quadratic
condition on the Fourier defect. The comparison first gives a signed
polynomial estimate with no smallness hypothesis. Completing a square
then controls the loss of cubic mass in terms of the quadratic defect.
-/

noncomputable section
namespace Chowla.Weighted
open Finset Real Filter Set
open scoped Topology

/-- The squared distance of the coefficient vector from its square. -/
def defectSq (A : Finset ℕ) (d : ℕ → ℝ) : ℝ := ∑ a ∈ A, (d a ^ 2 - d a)^2

theorem defectSq_eq (A : Finset ℕ) (d : ℕ → ℝ) :
    defectSq A d = (∑ a ∈ A, d a ^ 4) - 2 * (∑ a ∈ A, d a ^ 3) + ∑ a ∈ A, d a ^ 2 := by
  rw [defectSq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- Bellman endpoint bound before any restriction on the defect. -/
theorem bellmanEnergy_defect (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (K : ℝ) (hp : ∀ x, 0 < heat A d K 0 x) :
    bellmanEnergy A d K 0 ≤ (1/40) * (∑ a ∈ A, d a ^ 2) + 320 * defectSq A d := by
  let e := fun a => d a ^ 2 - d a
  have hu := continuous_heat_x A d K 0
  have hv := continuous_heat_x A e 0 0
  have hv' : Continuous (fun x => 40 * heat A e 0 0 x) := continuous_const.mul hv
  have hc : Continuous (fun x => B (heat A d K 0 x) (40 * heat A e 0 0 x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      continuousAt_B hu.continuousAt hv'.continuousAt (hp x)
  have h : avg (fun x => B (heat A d K 0 x) (40 * heat A e 0 0 x)) ≤
      avg (fun x => heat A d K 0 x ^ 2 / 2 + 4 * (40 * heat A e 0 0 x)^2) :=
    avg_le_avg hc (by fun_prop) (fun x => B_upper _ _ (hp x))
  simp only [mul_pow] at h
  rw [avg_add (by fun_prop) (by fun_prop), avg_heat_half_sq, avg_heat_sq A d hA,
    avg_const_mul, avg_const_mul, avg_heat_sq A e hA] at h
  simp only [bellmanEnergy, bellmanInput, mul_zero, defectSq]
  unfold e at h
  linarith only [h]

/-- A certificate using the first three spectral lifetimes, valid for any
nonnegative coefficients. -/
def score (A : Finset ℕ) (d : ℕ → ℝ) : ℝ :=
  (1/10) * (∑ a ∈ A, d a ^ 2) + (31/24) * ((∑ a ∈ A, d a ^ 3) - ∑ a ∈ A, d a ^ 2) -
    (15361/48) * defectSq A d

theorem score_lower (A : Finset ℕ) (d : ℕ → ℝ)
    (hdef : defectSq A d ≤ 1/10000 * ∑ a ∈ A, d a ^ 2) :
    (1/20) * (∑ a ∈ A, d a ^ 2) ≤ score A d := by
  have hb : 0 ≤ ∑ a ∈ A, ((d a ^ 2 - d a) + (1/100) * d a)^2 := by positivity
  have hident : (∑ a ∈ A, ((d a ^ 2 - d a) + (1/100) * d a)^2) =
      defectSq A d + 1/50 * ((∑ a ∈ A, d a ^ 3) - ∑ a ∈ A, d a ^ 2) +
      1/10000 * (∑ a ∈ A, d a ^ 2) := by
    simp only [defectSq, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hident] at hb
  have hn : 0 ≤ ∑ a ∈ A, d a ^ 2 := by positivity
  unfold score
  linarith only [hb, hdef, hn]

theorem strict_score_bound (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hK : 0 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x) :
    score A d ≤ 108 * K^3 := by
  have hh : 0 < K^2 := by positivity
  have he := balance A d hd hA K hK hp (fun t => diagonalEnergy A d K t + bellmanEnergy A d K t)
    (cutoffEnergy A d K (K^2))
    ((continuousOn_diagonalEnergy A d K hp).add (continuousOn_bellmanEnergy A d K hp))
    (continuousOn_cutoffEnergy A d K _ hh hp)
    (fun t ht => add_nonneg (diagonalEnergy_nonneg A d K t ht)
      (bellmanEnergy_nonneg A d hA K hp t ht))
    (cutoffEnergy_nonneg A d K _ hh hp) (fun t ht => by
      have hf := differentiableAt_diagonalEnergy A d K hp t ht
      have hm := dt_bellmanEnergy A d K hp t ht
      refine ⟨hf.add hm.1, ?_⟩
      rw [deriv_fun_add hf hm.1, neg_add]
      exact add_le_add (diagonal A d hA K hp t ht) hm.2)
    (dt_cutoffEnergy A d K _ hh hp)
  have hc := cutoffEnergy_le A d K _ hh hp
  rw [avg_heat A d hA] at hc
  have hD := diagonalEnergy_le A d K
  rw [← mul_sum] at hD
  unfold score
  linarith only [he, hc, hD, bellmanEnergy_defect A d hA K (hp 0 le_rfl), defectSq_eq A d]

/-- A nonnegative shift gives a cubic bound on the coefficient score. -/
theorem score_bound (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hK : ∀ x, 0 ≤ heat A d K 0 x) :
    score A d ≤ 108 * K^3 := by
  have hk : 0 ≤ K := by simpa only [avg_heat A d hA] using avg_nonneg hK
  have hc : Continuous (fun s : ℝ => 108 * s^3) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi K) (x := K))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hks : K < s := hs
  apply strict_score_bound A d hA hd s (hk.trans_lt hks)
  have hlo : ∀ x, s-K ≤ heat A d s 0 x := by
    intro x
    have hx := hK x
    unfold heat at hx ⊢
    linarith
  exact fun t ht x => (sub_pos.mpr hks).trans_le (heat_lb A d s (s-K) hlo t ht x)

private theorem score_cosine (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hgap : 108 * K^3 < score A d) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤ -K/2 := by
  by_contra! h
  apply (not_le.mpr hgap)
  apply score_bound A d hA hd
  intro x
  have hx := h (x/(2*π))
  have he : heat A d K 0 x = K + 2 * ∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * (x/(2*π))) := by
    rw [heat, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [neg_zero, zero_mul, exp_zero, mul_one, mul_assoc,
      show 2 * π * (a:ℝ) * (x / (2 * π)) = (a:ℝ) * x by field_simp]
  linarith only [he, hx]

private theorem zero_mass_cosine (A : Finset ℕ) (d : ℕ → ℝ)
    (hz : (∑ a ∈ A, d a ^ 2) = 0) (c : ℝ) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -c * (∑ a ∈ A, d a ^ 2) ^ (1/3 : ℝ) := by
  have hd : ∀ a ∈ A, d a ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (d a))).mp hz
  refine ⟨0, ?_⟩
  rw [hz, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0), mul_zero]
  exact le_of_eq (sum_eq_zero (fun a ha => by
    rw [show d a = 0 by nlinarith only [hd a ha], zero_mul]))

/-- The one-percent restriction on the coefficients is needed only in
root mean square, with weights proportional to d². No upper or lower
restriction is imposed on any individual nonnegative coefficient. -/
theorem ruzsa_defect (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a)
    (hdef : defectSq A d ≤ 1/10000 * ∑ a ∈ A, d a ^ 2) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/26 : ℝ) * (∑ a ∈ A, d a ^ 2) ^ (1/3 : ℝ) := by
  have hn : 0 ≤ ∑ a ∈ A, d a ^ 2 := by positivity
  rcases hn.eq_or_lt with hz | hn
  · exact zero_mass_cosine A d hz.symm _
  let R := (∑ a ∈ A, d a ^ 2) ^ (1/3 : ℝ)
  have hR : R^3 = ∑ a ∈ A, d a ^ 2 := by
    simpa [R, one_div] using Real.rpow_inv_natCast_pow hn.le (by decide : (3:ℕ) ≠ 0)
  have hgap : 108 * (2/26 * R)^3 < score A d := by
    rw [mul_pow, hR]
    linarith only [hn, score_lower A d hdef]
  rw [show -(1/26 : ℝ) * R = -(2/26*R)/2 by ring]
  exact score_cosine A d hA hd _ hgap


end Chowla.Weighted
