import Chowla.Basic

noncomputable section
namespace Chowla.Weighted
open Real Finset
def heat (A : Finset ℕ) (d : ℕ → ℝ) (K t x : ℝ) : ℝ :=
  K + ∑ a ∈ A, 2 * d a * exp (-t * (a : ℝ)^2) * cos ((a : ℝ) * x)
def grad (A : Finset ℕ) (d : ℕ → ℝ) (t x : ℝ) : ℝ :=
  ∑ a ∈ A, -(2 * d a * exp (-t * (a : ℝ)^2) * (a : ℝ)) * sin ((a : ℝ) * x)
end Chowla.Weighted
