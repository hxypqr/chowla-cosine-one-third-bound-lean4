import Chowla.Weighted.DiagonalIntegral

/-!
# Passing from positive to nonnegative initial polynomials

The Gaussian transition kernel has full support at every positive time.
A nonzero nonnegative input therefore has positive heat extensions.
We perturb the initial constant by 1/(n+1) and apply Fatou's lemma in
the single time variable after taking the continuous spatial averages.
-/

noncomputable section
namespace Chowla.Weighted
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

/-- Fatou's lemma for a sequence of nonnegative real functions with a
common upper bound on their integrals. -/
theorem integral_bound_of_limit {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hi : ∀ n, Integrable (F n) μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] F n) (hb : ∀ n, (∫ x, F n x ∂μ) ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hh (g : ℝ → ℝ) (hg : Integrable g μ) (hn : 0 ≤ᵐ[μ] g) :
      (∫⁻ x, ‖g x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, g x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg hn]
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx using Real.enorm_of_nonneg hx
  have hlim : liminf (fun n => ∫⁻ x, ‖F n x‖ₑ ∂μ) atTop ≤ ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    apply Frequently.of_forall
    intro n
    rw [hh _ (hi n) (hp n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hf : Integrable f μ := integrable_of_tendsto hl (fun n => (hi n).1)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim)
  have hn : 0 ≤ᵐ[μ] f := by
    filter_upwards [hl, ae_all_iff.mpr hp] with x hx h using ge_of_tendsto' hx h
  refine ⟨hf, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rw [← hh f hf hn]
  exact (lintegral_enorm_le_liminf_of_tendsto hl
    (fun n => (hi n).aemeasurable.enorm)).trans hlim

variable (A : Finset ℕ) (d : ℕ → ℝ) (K : ℝ)

/-- Strict positivity at positive times, including when the initial
polynomial vanishes somewhere. -/
theorem heat_pos_of_nonneg (hn : ∀ x, 0 ≤ heat A d K 0 x)
    (hne : heat A d K 0 ≠ 0) (t : ℝ) (ht : 0 < t) (x : ℝ) :
    0 < heat A d K t x := by
  let v : ℝ≥0 := ⟨2*t, by positivity⟩
  have hv : v ≠ 0 := by
    apply ne_of_gt
    change (0:ℝ) < 2*t
    positivity
  let μ := gaussianReal x v
  have hi : Integrable (heat A d K 0) μ := by
    unfold heat
    apply (integrable_const _).add
    apply integrable_finsetSum
    intro a _
    apply Integrable.const_mul
    exact Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).le.trans (abs_cos_le_one _))
  rw [heat_gaussian A d K t x ht.le]
  refine lt_of_le_of_ne (integral_nonneg hn) fun heq => hne ?_
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp heq.symm
  exact ((continuous_heat_x A d K 0).ae_eq_iff_eq volume continuous_zero).mp
    ((gaussianReal_absolutelyContinuous' x hv).ae_eq hz)

theorem diagonalRate_limit {t : ℝ} (hp : ∀ x, 0 < heat A d K t x) :
    Tendsto (fun n : ℕ => diagonalRate A d (K + 1 / ((n:ℝ) + 1)) t) atTop
      (𝓝 (diagonalRate A d K t)) := by
  have hh (s : ℝ) :
      Continuous (uncurry (fun e x => heat A d (K + e) s x)) := by
    unfold uncurry heat
    fun_prop
  have hc : ContinuousOn (fun e => diagonalRate A d (K + e) t) (Ici 0) := by
    apply continuousOn_avg (f := fun e x =>
      heat A d (K+e) (2*t) x * grad A d t x ^ 2 / heat A d (K+e) t x)
    apply ((hh _).mul (((continuous_grad_x A d t).comp continuous_snd).pow 2)).continuousOn.div
      (hh _).continuousOn
    intro z hz
    have hz' : 0 ≤ z.1 := hz.1
    have hu := hp z.2
    unfold uncurry heat at *
    linarith
  have he : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 ≤ 1 / ((n:ℝ) + 1) by positivity⟩
  simpa only [comp_def, add_zero] using (hc 0 self_mem_Ici).tendsto.comp he

/-- Integrated doubled-time diagonal estimate under the sole initial
nonnegativity condition. The zero polynomial is included. -/
theorem diagonal_integral_of_nonneg (hA : ∀ a ∈ A, 0 < a)
    (hn : ∀ x, 0 ≤ heat A d K 0 x) :
    IntegrableOn (diagonalRate A d K) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), diagonalRate A d K t) ≤
      316199/544320 * (∑ a ∈ A, 2 * (d a)^2) := by
  have hC : 0 ≤ 316199/544320 * (∑ a ∈ A, 2 * (d a)^2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
  by_cases hne : heat A d K 0 = 0
  · have hzero (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : heat A d K t x = 0 := by
      rw [heat_gaussian A d K t x ht, hne]
      simp
    have hz : diagonalRate A d K =ᵐ[volume.restrict (Ioi (0:ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 ≤ t := le_of_lt ht
      simp [diagonalRate, hzero t ht', avg_const]
    refine ⟨(integrable_zero _ _ _).congr hz.symm, ?_⟩
    rw [integral_congr_ae hz]
    simp only [Pi.zero_apply, integral_zero]
    exact hC
  let e := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hp (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : 0 < heat A d (K + e n) t x := by
    have h : 0 < e n := by unfold e; positivity
    have hu := heat_lb A d K 0 hn t ht x
    unfold heat at *
    linarith
  have hi (n : ℕ) := diagonal_integral A d (K + e n) hA (hp n)
  refine integral_bound_of_limit (F := fun n => diagonalRate A d (K + e n))
    hC (fun n => (hi n).1) ?_ (fun n => (hi n).2) ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact diagonalRate_nonneg A d (K + e n) (hp n) t (le_of_lt ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact diagonalRate_limit A d K (heat_pos_of_nonneg A d K hn hne t ht)

end Chowla.Weighted

