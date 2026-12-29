import Chowla.Square
import Chowla.Weighted.Lifetime

/-! A smaller charge for each of the two gradient energies leaves room
for the defect of idempotence when the coefficients vary. -/
noncomputable section
namespace Chowla.Sharp
open Chowla.Weighted
open Real Function
private theorem upper_scalar {u v h : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hh : 0 ≤ h) (X : ℝ) :
    (v + h) * (u * X / (u + h)) ^ 2 / u ≤
      v * X ^ 2 / u + 1/320 * X ^ 2 + 80 * (u * X / (u + h) - X) ^ 2 := by
  have hpos : 0 < u + h := by positivity
  rw [← sub_nonneg]
  calc
    0 ≤ v * X ^ 2 * h * (2 * u + h) / (u * (u + h) ^ 2) +
        (X + 160 * (u * X / (u + h) - X)) ^ 2 / 320 +
        (u * X / (u + h) - X) ^ 2 := by positivity
    _ = _ := by field_simp; ring

/-- Constant-cutoff upper bound, with the mixed term charged to the
cutoff error using Young's inequality. -/
theorem upper {u X v : ℝ → ℝ} {h : ℝ}
    (hu : Continuous u) (hp : Periodic u (2 * π)) (he : ∀ x, u (-x) = u x)
    (hpos : ∀ x, 0 < u x) (hX : Continuous X) (hXp : Periodic X (2 * π))
    (hXodd : ∀ x, X (-x) = -X x) (hv : Continuous v) (hnonnegV : ∀ x, 0 ≤ v x)
    (hh : 0 ≤ h) (hconv : ∀ x, conv u u x ≤ v x + h) :
    2 * avg (fun x => test u X h x * conv u (test u X h) x) ≤
      avg (fun x => v x * X x ^ 2 / u x) + (1/320) * avg (fun x => X x ^ 2) +
      80 * avg (fun x => (test u X h x - X x)^2) := by
  have ht := continuous_test hu hX hpos hh
  have htp : Periodic (test u X h) (2 * π) := by
    intro x
    unfold test
    rw [hp x, hXp x]
  have hto : ∀ x, test u X h (-x) = -test u X h x := by
    intro x
    unfold test
    rw [he x, hXodd x, mul_neg, neg_div]
  apply (three_phase hu hp he hpos ht htp hto).trans
  have hne : ∀ x, u x ≠ 0 := fun x => (hpos x).ne'
  have hL := ((continuous_conv hu hu).mul (ht.pow 2)).div hu hne
  have hR₁ := (hv.mul (hX.pow 2)).div hu hne
  have hR₂ := (continuous_const (y := (1/320 : ℝ))).mul (hX.pow 2)
  have hR₃ := (continuous_const (y := (80 : ℝ))).mul ((ht.sub hX).pow 2)
  erw [← avg_const_mul, ← avg_const_mul, ← avg_add hR₁ hR₂, ← avg_add (hR₁.add hR₂) hR₃]
  apply avg_le_avg hL ((hR₁.add hR₂).add hR₃)
  intro x
  change conv u u x * test u X h x ^ 2 / u x ≤ _
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hconv x) (sq_nonneg _)) (hpos x).le) ?_
  exact upper_scalar (hpos x) (hnonnegV x) hh (X x)

/-- Young's inequality for the integrated tangent error. -/
theorem young_error {e g : ℝ → ℝ} (he : Continuous e) (hg : Continuous g) :
    -(1280 * avg (fun x => e x^2) + (1/320) * avg (fun x => g x^2)) ≤
      4 * avg (fun x => e x * g x) := by
  have hc := (continuous_const (y := (1280 : ℝ))).mul (he.pow 2)
  have hd := (continuous_const (y := (1/320 : ℝ))).mul (hg.pow 2)
  have hb := (continuous_const (y := (4 : ℝ))).mul (he.mul hg)
  erw [neg_le_iff_add_nonneg', ← avg_const_mul, ← avg_const_mul, ← avg_const_mul,
    ← avg_add hc hd, ← avg_add (hc.add hd) hb]
  apply avg_nonneg
  intro x
  change 0 ≤ 1280 * e x ^ 2 + 1/320 * g x ^ 2 + 4 * (e x * g x)
  nlinarith [sq_nonneg (640 * e x + g x)]

open Real Finset Filter Set
open scoped Topology

/-- Only the positive part of the idempotence defect has to be paid for.
Taking the cutoff K² also covers 0 < K ≤ 1. -/
theorem comparison (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hK : 0 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < Weighted.heat A d K t x) (t : ℝ) (ht : 0 ≤ t) :
    2 * avg (fun x => Weighted.grad A d t x * Weighted.grad A (fun a => d a ^ 2) (2*t) x) ≤
      avg (fun x => Weighted.heat A d K (2*t) x * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) +
      avg (fun x => max (Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
        Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) +
      (1/320) * avg (fun x => Weighted.grad A d t x ^ 2) +
      (1/320) * avg (fun x => Weighted.grad A (fun a => d a ^ 2) (2*t) x ^ 2) +
      1360 * avg (fun x => (test (Weighted.heat A d K t) (Weighted.grad A d t) (K^2) x - Weighted.grad A d t x)^2) := by
  have hu := Weighted.continuous_heat_x A d K t
  have hg := Weighted.continuous_grad_x A d t
  have hψ := continuous_test hu hg (hp t ht) (sq_nonneg K)
  have hlow := Weighted.tangent A d hA hd K t hK.le _ hψ
  have herr := young_error (e := fun x => test (Weighted.heat A d K t) (Weighted.grad A d t) (K^2) x - Weighted.grad A d t x)
    (hψ.sub hg) (Weighted.continuous_grad_x A (fun a => d a ^ 2) (2*t))
  let E := fun x => max (Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0
  have he : Continuous E := (Weighted.continuous_heat_x A _ 0 (2*t)).max continuous_const
  have hv := Weighted.continuous_heat_x A d K (2*t)
  have hne := fun x => (hp t ht x).ne'
  have hsum : avg (fun x => (Weighted.heat A d K (2*t) x + E x) * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x)
      = avg (fun x => Weighted.heat A d K (2*t) x * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) +
        avg (fun x => E x * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) := by
    simp only [add_mul, add_div]
    exact avg_add ((hv.mul (hg.pow 2)).div hu hne) ((he.mul (hg.pow 2)).div hu hne)
  have hconv : ∀ x, conv (Weighted.heat A d K t) (Weighted.heat A d K t) x ≤
      (Weighted.heat A d K (2*t) x + E x) + K^2 := by
    intro x
    rw [Weighted.conv_heat_heat A d hA]
    dsimp only [E]
    linarith only [hK, le_max_left (Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0]
  have hupp := upper hu (Weighted.periodic_heat A d K t) (Weighted.even_heat A d K t) (hp t ht) hg
    (Weighted.periodic_grad A d t) (Weighted.odd_grad A d t) (hv.add he)
    (fun x => add_nonneg (hp (2*t) (by positivity) x).le (le_max_right _ _)) (sq_nonneg K) hconv
  change 2 * _ ≤ avg (fun x => (Weighted.heat A d K (2*t) x + E x) * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) +
      _ + _ at hupp
  rw [hsum] at hupp
  dsimp only [E] at hupp
  linarith only [hlow, herr, hupp]

/-- Compare the remaining energies. Neither primitive needs any
regularity at infinity beyond its sign. -/
theorem balance (A : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ a ∈ A, 0 ≤ d a) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) (hK : 0 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < Weighted.heat A d K t x)
    (D C : ℝ → ℝ) (hDc : ContinuousOn D (Ici 0)) (hCc : ContinuousOn C (Ici 0))
    (hDp : ∀ t, 0 ≤ t → 0 ≤ D t) (hCp : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hD : ∀ t, 0 < t → DifferentiableAt ℝ D t ∧
      avg (fun x => Weighted.heat A d K (2*t) x * Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) +
      avg (fun x => max (Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
        Weighted.grad A d t x ^ 2 / Weighted.heat A d K t x) ≤ -deriv D t)
    (hC : ∀ t, 0 < t → HasDerivAt C
      (-avg (fun x => (test (Weighted.heat A d K t) (Weighted.grad A d t) (K^2) x - Weighted.grad A d t x)^2)) t) :
    (4/3 : ℝ) * (∑ a ∈ A, d a ^ 3) ≤ D 0 + 1/320 * (∑ a ∈ A, d a ^ 2) +
      1/640 * (∑ a ∈ A, d a ^ 4) + 1360 * C 0 := by
  let B := fun t => D t + 1/320 * lifetime A (fun a => d a ^ 2) 2 t + 1/320 * lifetime A (fun a => d a ^ 4) 4 t +
    1360 * C t - 2 * lifetime A (fun a => d a ^ 3) 3 t
  have hBc : ContinuousOn B (Ici 0) :=
    (((hDc.add (continuousOn_const.mul (continuous_lifetime A (fun a => d a ^ 2) 2).continuousOn)).add
      (continuousOn_const.mul (continuous_lifetime A (fun a => d a ^ 4) 4).continuousOn)).add
        (continuousOn_const.mul hCc)).sub (continuousOn_const.mul
          (continuous_lifetime A (fun a => d a ^ 3) 3).continuousOn)
  have hBd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ B t ∧ deriv B t ≤ 0 := by
    have hdt := (((((hD t ht).1.hasDerivAt.add ((dt_lifetime_two A d hA t).const_mul (1/320))).add
      ((dt_lifetime_four A d hA t).const_mul (1/320))).add ((hC t ht).const_mul 1360)).sub
      ((dt_lifetime_three A d hA t).const_mul 2))
    refine ⟨hdt.differentiableAt, ?_⟩
    rw [show deriv B t = _ from hdt.deriv]
    linarith only [(hD t ht).2, comparison A d hA hd K hK hp t ht.le]
  have hmono : AntitoneOn B (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hBc
    · rw [interior_Ici]
      exact fun t ht => (hBd t ht).1.differentiableWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hBd t ht).2
  have hn : 0 ≤ B 0 := by
    have hl : Tendsto (fun t => -(2 * lifetime A (fun a => d a ^ 3) 3 t)) atTop (𝓝 0) := by
      simpa using ((lifetime_limit A (fun a => d a ^ 3) hA (p := 3) (by norm_num)).const_mul 2).neg
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply le_trans _ (hmono (self_mem_Ici) ht ht)
    dsimp only [B]
    linarith only [hDp t ht, hCp t ht, lifetime_nonneg A (fun a => d a ^ 2)
      (fun a _ => by positivity) (p := 2) (by norm_num) t,
      lifetime_nonneg A (fun a => d a ^ 4)
      (fun a _ => by positivity) (p := 4) (by norm_num) t]
  simp only [B, lifetime_zero] at hn
  linarith only [hn]

end Chowla.Sharp
