import Chowla.Square

/-! A smaller charge for each of the two gradient energies leaves room
for the defect of idempotence when the coefficients vary. -/
noncomputable section
namespace Chowla.Weighted
open Real Function
private theorem upper_scalar {u v h : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hh : 0 ≤ h) (X : ℝ) :
    (v + h) * (u * X / (u + h)) ^ 2 / u ≤
      v * X ^ 2 / u + 1/48 * X ^ 2 + 12 * (u * X / (u + h) - X) ^ 2 := by
  have hpos : 0 < u + h := by positivity
  rw [← sub_nonneg]
  calc
    0 ≤ v * X ^ 2 * h * (2 * u + h) / (u * (u + h) ^ 2) +
        (X + 24 * (u * X / (u + h) - X)) ^ 2 / 48 +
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
      avg (fun x => v x * X x ^ 2 / u x) + (1/48) * avg (fun x => X x ^ 2) +
      12 * avg (fun x => (test u X h x - X x)^2) := by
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
  have hR₂ := (continuous_const (y := (1/48 : ℝ))).mul (hX.pow 2)
  have hR₃ := (continuous_const (y := (12 : ℝ))).mul ((ht.sub hX).pow 2)
  erw [← avg_const_mul, ← avg_const_mul, ← avg_add hR₁ hR₂, ← avg_add (hR₁.add hR₂) hR₃]
  apply avg_le_avg hL ((hR₁.add hR₂).add hR₃)
  intro x
  change conv u u x * test u X h x ^ 2 / u x ≤ _
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hconv x) (sq_nonneg _)) (hpos x).le) ?_
  exact upper_scalar (hpos x) (hnonnegV x) hh (X x)

/-- Young's inequality for the integrated tangent error. -/
theorem young_error {e g : ℝ → ℝ} (he : Continuous e) (hg : Continuous g) :
    -(96 * avg (fun x => e x^2) + (1/24) * avg (fun x => g x^2)) ≤
      4 * avg (fun x => e x * g x) := by
  have hc := (continuous_const (y := (96 : ℝ))).mul (he.pow 2)
  have hd := (continuous_const (y := (1/24 : ℝ))).mul (hg.pow 2)
  have hb := (continuous_const (y := (4 : ℝ))).mul (he.mul hg)
  erw [neg_le_iff_add_nonneg', ← avg_const_mul, ← avg_const_mul, ← avg_const_mul,
    ← avg_add hc hd, ← avg_add (hc.add hd) hb]
  apply avg_nonneg
  intro x
  change 0 ≤ 96 * e x ^ 2 + 1/24 * g x ^ 2 + 4 * (e x * g x)
  nlinarith [sq_nonneg (48 * e x + g x)]

end Chowla.Weighted
