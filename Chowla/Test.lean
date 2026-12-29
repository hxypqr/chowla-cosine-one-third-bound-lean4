import Chowla.Average

noncomputable section
namespace Chowla

def test (u X : ℝ → ℝ) (h x : ℝ) : ℝ := u x * X x / (u x + h)

theorem continuous_test {u X : ℝ → ℝ} {h : ℝ} (hu : Continuous u) (hX : Continuous X)
    (hpos : ∀ x, 0 < u x) (hh : 0 ≤ h) : Continuous (test u X h) :=
  (hu.mul hX).div (hu.add continuous_const) fun x => (add_pos_of_pos_of_nonneg (hpos x) hh).ne'

end Chowla
