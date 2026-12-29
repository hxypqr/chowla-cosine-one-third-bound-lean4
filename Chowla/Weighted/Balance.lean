import Chowla.Weighted.Lifetime
import Chowla.Weighted.Square

/-! Weighted energy comparison, retaining the positive part of the signed
defect in the upper bound. -/
noncomputable section
namespace Chowla.Weighted
open Real Finset Filter Set
open scoped Topology

/-- Only the positive part of the idempotence defect has to be paid for.
Taking the cutoff K² also covers 0 < K ≤ 1. -/
theorem comparison (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a) (K : ℝ) (hK : 0 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x) (t : ℝ) (ht : 0 ≤ t) :
    2 * avg (fun x => grad A d t x * grad A (fun a => d a ^ 2) (2*t) x) ≤
      avg (fun x => heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x) +
      avg (fun x => max (heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
        grad A d t x ^ 2 / heat A d K t x) +
      (1/48) * avg (fun x => grad A d t x ^ 2) +
      (1/24) * avg (fun x => grad A (fun a => d a ^ 2) (2*t) x ^ 2) +
      108 * avg (fun x => (test (heat A d K t) (grad A d t) (K^2) x - grad A d t x)^2) := by
  have hu := continuous_heat_x A d K t
  have hg := continuous_grad_x A d t
  have hψ := continuous_test hu hg (hp t ht) (sq_nonneg K)
  have hlow := tangent A d hA hd K t hK.le _ hψ
  have herr := young_error (e := fun x => test (heat A d K t) (grad A d t) (K^2) x - grad A d t x)
    (hψ.sub hg) (continuous_grad_x A (fun a => d a ^ 2) (2*t))
  let E := fun x => max (heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0
  have he : Continuous E := (continuous_heat_x A _ 0 (2*t)).max continuous_const
  have hv := continuous_heat_x A d K (2*t)
  have hne := fun x => (hp t ht x).ne'
  have hsum : avg (fun x => (heat A d K (2*t) x + E x) * grad A d t x ^ 2 / heat A d K t x)
      = avg (fun x => heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x) +
        avg (fun x => E x * grad A d t x ^ 2 / heat A d K t x) := by
    simp only [add_mul, add_div]
    exact avg_add ((hv.mul (hg.pow 2)).div hu hne) ((he.mul (hg.pow 2)).div hu hne)
  have hconv : ∀ x, conv (heat A d K t) (heat A d K t) x ≤
      (heat A d K (2*t) x + E x) + K^2 := by
    intro x
    rw [conv_heat_heat A d hA]
    dsimp only [E]
    linarith only [hK, le_max_left (heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0]
  have hupp := upper hu (periodic_heat A d K t) (even_heat A d K t) (hp t ht) hg
    (periodic_grad A d t) (odd_grad A d t) (hv.add he)
    (fun x => add_nonneg (hp (2*t) (by positivity) x).le (le_max_right _ _)) (sq_nonneg K) hconv
  change 2 * _ ≤ avg (fun x => (heat A d K (2*t) x + E x) * grad A d t x ^ 2 / heat A d K t x) +
      _ + _ at hupp
  rw [hsum] at hupp
  dsimp only [E] at hupp
  linarith only [hlow, herr, hupp]

/-- Compare the remaining energies. Neither primitive needs any
regularity at infinity beyond its sign. -/
theorem balance (A : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ a ∈ A, 0 ≤ d a) (hA : ∀ a ∈ A, 0 < a) (K : ℝ) (hK : 0 < K)
    (hp : ∀ t, 0 ≤ t → ∀ x, 0 < heat A d K t x)
    (D C : ℝ → ℝ) (hDc : ContinuousOn D (Ici 0)) (hCc : ContinuousOn C (Ici 0))
    (hDp : ∀ t, 0 ≤ t → 0 ≤ D t) (hCp : ∀ t, 0 ≤ t → 0 ≤ C t)
    (hD : ∀ t, 0 < t → DifferentiableAt ℝ D t ∧
      avg (fun x => heat A d K (2*t) x * grad A d t x ^ 2 / heat A d K t x) +
      avg (fun x => max (heat A (fun a => d a ^ 2 - d a) 0 (2*t) x) 0 *
        grad A d t x ^ 2 / heat A d K t x) ≤ -deriv D t)
    (hC : ∀ t, 0 < t → HasDerivAt C
      (-avg (fun x => (test (heat A d K t) (grad A d t) (K^2) x - grad A d t x)^2)) t) :
    (4/3 : ℝ) * (∑ a ∈ A, d a ^ 3) ≤ D 0 + 1/48 * (∑ a ∈ A, d a ^ 2) +
      1/48 * (∑ a ∈ A, d a ^ 4) + 108 * C 0 := by
  let B := fun t => D t + 1/48 * lifetime A (fun a => d a ^ 2) 2 t + 1/24 * lifetime A (fun a => d a ^ 4) 4 t +
    108 * C t - 2 * lifetime A (fun a => d a ^ 3) 3 t
  have hBc : ContinuousOn B (Ici 0) :=
    (((hDc.add (continuousOn_const.mul (continuous_lifetime A (fun a => d a ^ 2) 2).continuousOn)).add
      (continuousOn_const.mul (continuous_lifetime A (fun a => d a ^ 4) 4).continuousOn)).add
        (continuousOn_const.mul hCc)).sub (continuousOn_const.mul
          (continuous_lifetime A (fun a => d a ^ 3) 3).continuousOn)
  have hBd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ B t ∧ deriv B t ≤ 0 := by
    have hdt := (((((hD t ht).1.hasDerivAt.add ((dt_lifetime_two A d hA t).const_mul (1/48))).add
      ((dt_lifetime_four A d hA t).const_mul (1/24))).add ((hC t ht).const_mul 108)).sub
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

end Chowla.Weighted
