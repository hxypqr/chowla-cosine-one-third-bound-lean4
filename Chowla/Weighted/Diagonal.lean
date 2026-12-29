import Chowla.Weighted.DiagonalEnergy
import Chowla.Weighted.DiagonalSpace
import Chowla.Weighted.DiagonalSpatial

/-!
# Diagonal term at doubled heat time

The inequality is local in time. The explicit potential makes the
endpoint at zero accessible by continuity, with no differentiability
required there. It is nonnegative at every finite terminal time.
-/
noncomputable section
namespace Chowla.Weighted
open Diagonal

theorem diagonal (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x) (t : ℝ) (ht : 0 < t) :
    avg (fun x => heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x)
      ≤ -deriv (diagonalEnergy A d K) t := by
  rw [(dt_diagonalEnergy A d K hp t ht).deriv, neg_add, neg_neg, ← sub_eq_add_neg]
  exact (avg_local_estimate A d K t ht (hp t ht.le)).trans
    (sub_le_sub (avg_quad A d hA K t ht) le_rfl)

end Chowla.Weighted



