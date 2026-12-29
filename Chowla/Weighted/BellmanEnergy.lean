import Chowla.Weighted.Heat
import Chowla.Weighted.BellmanDefs

noncomputable section
namespace Chowla.Weighted

def bellmanInput (A : Finset ℕ) (d : ℕ → ℝ) (t x : ℝ) : ℝ :=
  40 * heat A (fun a => d a ^ 2 - d a) 0 (2*t) x

def bellmanEnergy (A : Finset ℕ) (d : ℕ → ℝ) (K t : ℝ) : ℝ :=
  (avg (fun x => B (heat A d K t x) (bellmanInput A d t x)) - K^2/2) / 40

end Chowla.Weighted
