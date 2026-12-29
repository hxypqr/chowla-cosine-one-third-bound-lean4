import Chowla.Lifetime
import Chowla.Square

/-! The two bounds on the three-phase test give one monotonicity formula.
At the end only the lifetime at speed three has to be sent to zero. -/

noncomputable section
namespace Chowla
open Real Finset Filter Set
open scoped Topology

/-- Compare the upper bound for the cutoff test with the multiplier tangent
at the untruncated gradient. This estimate is pointwise in time. -/
theorem comparison (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) (hK : 1 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x) (t : ℝ) (ht : 0 ≤ t) :
    (84/43) * avg (fun x => grad A t x * grad A (2*t) x) ≤
      avg (fun x => heat A K (2*t) x * grad A t x ^ 2 / heat A K t x) +
      (1/172) * avg (fun x => grad A t x ^ 2) +
      (4/43) * avg (fun x => grad A (2*t) x ^ 2) +
      42 * avg (fun x => (test (heat A K t) (grad A t) (K^2-K) x - grad A t x)^2) := by
  have hh : 0 ≤ K^2-K := by nlinarith
  have hu := continuous_heat_x A K t
  have hg := continuous_grad_x A t
  have hψ := continuous_test hu hg (hp t ht) hh
  have hlow := tangent A hA K t (by linarith) _ hψ
  have hupp := upper hu (periodic_heat A K t) (even_heat A K t) (hp t ht) hg
    (periodic_grad A t) (odd_grad A t) (continuous_heat_x A K (2*t))
    (fun x => (hp (2*t) (by positivity) x).le) hh (conv_heat_heat A hA K t)
    (continuous_grad_x A (2*t))
  linarith only [hlow, hupp]

/-- Compare the remaining energies. Neither primitive needs any
regularity at infinity beyond its sign. -/
theorem balance (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) (hK : 1 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A K t x)
    (D C : ℝ → ℝ) (hDc : ContinuousOn D (Ici 0)) (hCc : ContinuousOn C (Ici 0))
    (hDp : ∀ t, 0 ≤ t → 0 ≤ D t) (hCp : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hD : ∀ t, 0 < t → DifferentiableAt ℝ D t ∧
      avg (fun x => heat A K (2*t) x * grad A t x ^ 2 / heat A K t x) ≤ -deriv D t)
    (hC : ∀ t, 0 < t → HasDerivAt C
      (-avg (fun x => (test (heat A K t) (grad A t) (K^2-K) x - grad A t x)^2)) t) :
    (5/4 : ℝ) * A.card ≤ D 0 + 42 * C 0 := by
  let B := fun t => D t + 1/172 * lifetime A 2 t + 4/43 * lifetime A 4 t +
    42 * C t - 84/43 * lifetime A 3 t
  have hBc : ContinuousOn B (Ici 0) :=
    (((hDc.add (continuousOn_const.mul (continuous_lifetime A 2).continuousOn)).add
      (continuousOn_const.mul (continuous_lifetime A 4).continuousOn)).add
        (continuousOn_const.mul hCc)).sub (continuousOn_const.mul
          (continuous_lifetime A 3).continuousOn)
  have hBd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ B t ∧ deriv B t ≤ 0 := by
    have hd := (((((hD t ht).1.hasDerivAt.add ((dt_lifetime_two A hA t).const_mul (1/172))).add
      ((dt_lifetime_four A hA t).const_mul (4/43))).add ((hC t ht).const_mul 42)).sub
      ((dt_lifetime_three A hA t).const_mul (84/43)))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show deriv B t = _ from hd.deriv]
    linarith only [(hD t ht).2, comparison A hA K hK hp t ht.le]
  have hmono : AntitoneOn B (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hBc
    · rw [interior_Ici]
      exact fun t ht => (hBd t ht).1.differentiableWithinAt
    · rw [interior_Ici]
      exact fun t ht => (hBd t ht).2
  have hn : 0 ≤ B 0 := by
    have hl : Tendsto (fun t => -(84/43 * lifetime A 3 t)) atTop (𝓝 0) := by
      simpa using ((lifetime_limit A hA (p := 3) (by norm_num)).const_mul (84/43)).neg
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    apply le_trans _ (hmono (self_mem_Ici) ht ht)
    dsimp only [B]
    linarith only [hDp t ht, hCp t ht, lifetime_nonneg A (p := 2) (by norm_num) t,
      lifetime_nonneg A (p := 4) (by norm_num) t]
  simp only [B, lifetime_zero] at hn
  linarith only [hn]

end Chowla
