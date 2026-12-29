import Chowla.Weighted.BellmanDeriv
import Chowla.Weighted.BellmanScalar
import Chowla.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A periodic integration by parts with unequal heat speeds. -/
noncomputable section
namespace Chowla.Weighted
open Real Function

def BFlux (x y p q : ℝ) : ℝ := Bx x y * p + By x y * (2*q)

private def form (x y p q : ℝ) : ℝ :=
  (Bxx x y * p + Bxy x y * q) * p + (Bxy x y * p + Byy x y * q) * (2*q)

theorem continuousAt_BFlux {α : Type*} [TopologicalSpace α] {f g p q : α → ℝ} {a : α}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hp : ContinuousAt p a) (hq : ContinuousAt q a) (h : 0 < f a) :
    ContinuousAt (fun z => BFlux (f z) (g z) (p z) (q z)) a :=
  ((continuousAt_Bx hf hg h).mul hp).add ((continuousAt_By hf hg h).mul (continuousAt_const.mul hq))

private theorem continuousAt_form {f g p q : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hp : ContinuousAt p a) (hq : ContinuousAt q a) (h : 0 < f a) :
    ContinuousAt (fun z => form (f z) (g z) (p z) (q z)) a :=
  ((((continuousAt_Bxx hf hg h).mul hp).add ((continuousAt_Bxy hf hg h).mul hq)).mul hp).add
    ((((continuousAt_Bxy hf hg h).mul hp).add ((continuousAt_Byy hf hg h).mul hq)).mul
      (continuousAt_const.mul hq))

private theorem d_BFlux {f g p q : ℝ → ℝ} {a u v : ℝ}
    (hf : HasDerivAt f (p a) a) (hg : HasDerivAt g (q a) a)
    (hp : HasDerivAt p u a) (hq : HasDerivAt q v a) (h : 0 < f a) :
    HasDerivAt (fun z => BFlux (f z) (g z) (p z) (q z))
      (form (f a) (g a) (p a) (q a) + BFlux (f a) (g a) u v) a := by
  unfold BFlux form
  convert (((d_Bx hf hg h).fun_mul hp).add
    ((d_By hf hg h).fun_mul (hq.const_mul 2))) using 1 <;> first | rfl | ring

/-- The mixed integral is paid for by the negative derivative of the
mean Bellman function. Here u and v are the unscaled second derivatives. -/
theorem periodic_BFlux {f g p q u v : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (p x) x) (hg : ∀ x, HasDerivAt g (q x) x)
    (hp : ∀ x, HasDerivAt p (u x) x) (hq : ∀ x, HasDerivAt q (v x) x)
    (hu : Continuous u) (hv : Continuous v)
    (hfp : Periodic f (2*π)) (hgp : Periodic g (2*π))
    (hpp : Periodic p (2*π)) (hqp : Periodic q (2*π)) (hpos : ∀ x, 0 < f x) :
    avg (fun x => max (g x) 0 * p x^2 / f x) ≤
      -avg (fun x => BFlux (f x) (g x) (u x) (v x)) := by
  have hF : Continuous (fun x => form (f x) (g x) (p x) (q x)) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_form
      (hf x).continuousAt (hg x).continuousAt (hp x).continuousAt (hq x).continuousAt (hpos x)
  have hB : Continuous (fun x => BFlux (f x) (g x) (u x) (v x)) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_BFlux
      (hf x).continuousAt (hg x).continuousAt hu.continuousAt hv.continuousAt (hpos x)
  have hC : Continuous (fun x => max (g x) 0 * p x^2 / f x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((hg x).continuousAt.max continuousAt_const).mul ((hp x).continuousAt.pow 2)).div
        (hf x).continuousAt (hpos x).ne'
  apply (avg_le_avg hC hF (fun x => B_hessian _ _ _ _ (hpos x))).trans
  apply le_of_eq
  rw [eq_neg_iff_add_eq_zero, ← avg_add hF hB]
  have hper : Periodic (fun x => BFlux (f x) (g x) (p x) (q x)) (2*π) := by
    intro x
    simp only [hfp x, hgp x, hpp x, hqp x]
  have he := hper 0
  simp only [zero_add] at he
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d_BFlux (hf x) (hg x) (hp x) (hq x) (hpos x))
      ((hF.add hB).intervalIntegrable _ _), he, sub_self, zero_div]

end Chowla.Weighted

