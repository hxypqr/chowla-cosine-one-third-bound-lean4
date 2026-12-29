import Chowla.Weighted.Heat
import Chowla.Sharp.Defs

noncomputable section
namespace Chowla.Sharp

def bellmanInput (A : Finset ℕ) (d : ℕ → ℝ) (t x : ℝ) : ℝ :=
  13 * Weighted.heat A (fun a => d a ^ 2 - d a) 0 (2*t) x

def bellmanEnergy (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ) : ℝ :=
  (avg (fun x => B (Weighted.heat A d K t x) (bellmanInput A d t x)) - K^2/2) / 13

end Chowla.Sharp
