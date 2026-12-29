import Chowla.Test
import Chowla.AverageSymmetry

/-! The square on three phases. Integrate the three cyclic summands on
the plane x + y + z = 0 using its first two coordinates. -/

noncomputable section
namespace Chowla
open Real Function

private def pairAvg (f : ℝ → ℝ → ℝ) : ℝ := avg (fun x => avg (f x))

private def rotatePhase (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := f y (-x - y)

private theorem continuous_rotatePhase {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    Continuous (uncurry (rotatePhase f)) :=
  hf.comp₂ continuous_snd (continuous_fst.neg.sub continuous_snd)

private theorem pairAvg_rotate {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (hp : ∀ x, Periodic (f x) (2 * π)) :
    pairAvg (rotatePhase f) = pairAvg f := by
  unfold pairAvg
  rw [avg_swap (continuous_rotatePhase hf)]
  congr 1
  funext y
  have e : (fun x => rotatePhase f x y) = fun x => f y (-y - x) := by
    funext x
    unfold rotatePhase
    congr 1
    ring
  rw [e, avg_sub_left (hp y)]

private theorem pairAvg_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g)) :
    pairAvg (fun x y => f x y + g x y) = pairAvg f + pairAvg g := by
  unfold pairAvg
  rw [← avg_add (continuous_avg hf) (continuous_avg hg)]
  congr 1
  funext x
  exact avg_add (hf.comp₂ (continuous_const (y := x)) continuous_id)
    (hg.comp₂ (continuous_const (y := x)) continuous_id)

private theorem pairAvg_cyclic_nonneg {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (hp : ∀ x, Periodic (f x) (2 * π))
    (hp' : ∀ x, Periodic (fun y => f y x) (2 * π))
    (hn : ∀ x y, 0 ≤ f x y + f y (-x - y) + f (-x - y) x) :
    0 ≤ pairAvg f := by
  have hr := continuous_rotatePhase hf
  have hpr : ∀ x, Periodic (rotatePhase f x) (2 * π) := by
    intro x y
    unfold rotatePhase
    rw [← sub_sub]
    exact (hp' _ y).trans ((hp _).sub_eq _)
  have h : 0 ≤ pairAvg (fun x y => (f x y + rotatePhase f x y) + rotatePhase (rotatePhase f) x y) := by
    apply avg_nonneg
    intro x
    apply avg_nonneg
    intro y
    simp only [rotatePhase]
    rw [show -y - (-x - y) = x by ring]
    exact hn x y
  rw [pairAvg_add (f := fun x y => f x y + rotatePhase f x y) (g := rotatePhase (rotatePhase f))
    (hf.add hr) (continuous_rotatePhase hr), pairAvg_add hf hr,
    pairAvg_rotate hr hpr, pairAvg_rotate hf hp] at h
  linarith

private def phase (u ψ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ψ x ^ 2 / u x * (u (-x - y) * u y) + 2 * ψ x * (u (-x - y) * ψ y)

private theorem phase_periodic {u ψ : ℝ → ℝ} (hp : Periodic u (2 * π))
    (hψp : Periodic ψ (2 * π)) (x : ℝ) : Periodic (phase u ψ x) (2 * π) := by
  intro y
  unfold phase
  rw [← sub_sub, hp.sub_eq, hp y, hψp y]

private theorem phase_nonneg {u ψ : ℝ → ℝ} (hu : Continuous u) (hp : Periodic u (2 * π))
    (hpos : ∀ x, 0 < u x) (hψ : Continuous ψ) (hψp : Periodic ψ (2 * π)) :
    0 ≤ pairAvg (phase u ψ) := by
  have hne : ∀ x, u x ≠ 0 := fun x => (hpos x).ne'
  refine pairAvg_cyclic_nonneg ?_ (phase_periodic hp hψp) ?_ ?_
  · unfold uncurry phase
    fun_prop (disch := intro x; exact hne _)
  · intro x y
    change phase u ψ (y + 2 * π) x = phase u ψ y x
    unfold phase
    rw [show -(y + 2 * π) - x = -y - x - 2 * π by ring, hp.sub_eq, hp y, hψp y]
  · intro x y
    have hx := hpos x
    have hy := hpos y
    have hz := hpos (-x - y)
    calc
      0 ≤ u x * u y * u (-x - y) *
          (ψ x / u x + ψ y / u y + ψ (-x - y) / u (-x - y)) ^ 2 := by positivity
      _ = phase u ψ x y + phase u ψ y (-x - y) + phase u ψ (-x - y) x := by
        unfold phase
        rw [show -y - (-x - y) = x by ring, show -(-x - y) - x = y by ring]
        field_simp
        ring

/-- The three-phase inequality, first step of Section 3. -/
theorem three_phase {u ψ : ℝ → ℝ} (hu : Continuous u) (hp : Periodic u (2 * π))
    (he : ∀ x, u (-x) = u x) (hpos : ∀ x, 0 < u x)
    (hψ : Continuous ψ) (hψp : Periodic ψ (2 * π)) (hodd : ∀ x, ψ (-x) = -ψ x) :
    2 * avg (fun x => ψ x * conv u ψ x) ≤ avg (fun x => conv u u x * (ψ x)^2 / u x) := by
  have hne : ∀ x, u x ≠ 0 := fun x => (hpos x).ne'
  have h := phase_nonneg hu hp hpos hψ hψp
  have e : (fun x => avg (phase u ψ x)) =
      (fun x => conv u u x * ψ x ^ 2 / u x - 2 * (ψ x * conv u ψ x)) := by
    funext x
    rw [← avg_neg (phase_periodic hp hψp x)]
    have e' : (fun y => phase u ψ x (-y)) =
        (fun y => ψ x ^ 2 / u x * (u (x - y) * u y) - 2 * ψ x * (u (x - y) * ψ y)) := by
      funext y
      unfold phase
      rw [show -x - -y = -(x - y) by ring, he, he y, hodd y]
      ring
    rw [e', avg_sub (by fun_prop) (by fun_prop), avg_const_mul, avg_const_mul]
    unfold conv
    ring
  unfold pairAvg at h
  have hc : Continuous (fun x => conv u u x * ψ x ^ 2 / u x) :=
    ((continuous_conv hu hu).mul (hψ.pow 2)).div hu hne
  have hd : Continuous (fun x => 2 * (ψ x * conv u ψ x)) :=
    continuous_const.mul (hψ.mul (continuous_conv hu hψ))
  rw [e, avg_sub hc hd, avg_const_mul] at h
  exact sub_nonneg.mp h

/-- Set e = ψ − X. The identity h ψ²/u = −e ψ lets us combine
the tangent and cutoff costs in a single square. -/
private theorem upper_scalar {u v h : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hh : 0 ≤ h) (X g : ℝ) :
    (v + h) * (u * X / (u + h)) ^ 2 / u ≤
      v * X ^ 2 / u + 1/172 * X ^ 2 + 2/43 * (X*g) + 4/43 * g^2 +
      42 * (u * X / (u + h) - X) ^ 2 + 4 * ((u * X / (u + h) - X) * g) := by
  have hpos : 0 < u + h := by positivity
  rw [← sub_nonneg]
  calc
    0 ≤ v * X ^ 2 * h * (2 * u + h) / (u * (u + h) ^ 2) +
        (X + 4*g + 86 * (u * X / (u + h) - X)) ^ 2 / 172 := by positivity
    _ = _ := by field_simp; ring

/-- Constant-cutoff upper bound, with the mixed term charged to the
cutoff error using Young's inequality. -/
theorem upper {u X v g : ℝ → ℝ} {h : ℝ}
    (hu : Continuous u) (hp : Periodic u (2 * π)) (he : ∀ x, u (-x) = u x)
    (hpos : ∀ x, 0 < u x) (hX : Continuous X) (hXp : Periodic X (2 * π))
    (hXodd : ∀ x, X (-x) = -X x) (hv : Continuous v) (hnonnegV : ∀ x, 0 ≤ v x)
    (hh : 0 ≤ h) (hconv : conv u u = fun x => v x + h) (hg : Continuous g) :
    2 * avg (fun x => test u X h x * conv u (test u X h) x) ≤
      avg (fun x => v x * X x ^ 2 / u x) + (1/172) * avg (fun x => X x ^ 2) +
      (2/43) * avg (fun x => X x * g x) + (4/43) * avg (fun x => g x ^ 2) +
      42 * avg (fun x => (test u X h x - X x)^2) +
      4 * avg (fun x => (test u X h x - X x) * g x) := by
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
  have hR₂ := (continuous_const (y := (1/172 : ℝ))).mul (hX.pow 2)
  have hR₃ := (continuous_const (y := (2/43 : ℝ))).mul (hX.mul hg)
  have hR₄ := (continuous_const (y := (4/43 : ℝ))).mul (hg.pow 2)
  have hR₅ := (continuous_const (y := (42 : ℝ))).mul ((ht.sub hX).pow 2)
  have hR₆ := (continuous_const (y := (4 : ℝ))).mul ((ht.sub hX).mul hg)
  have f₂ := hR₁.add hR₂
  have f₃ := f₂.add hR₃
  have f₄ := f₃.add hR₄
  have f₅ := f₄.add hR₅
  erw [← avg_const_mul, ← avg_const_mul, ← avg_const_mul, ← avg_const_mul, ← avg_const_mul,
    ← avg_add hR₁ hR₂, ← avg_add f₂ hR₃, ← avg_add f₃ hR₄, ← avg_add f₄ hR₅, ← avg_add f₅ hR₆]
  apply avg_le_avg hL (f₅.add hR₆)
  intro x
  change conv u u x * test u X h x ^ 2 / u x ≤ _
  rw [hconv]
  exact upper_scalar (hpos x) (hnonnegV x) hh (X x) (g x)

end Chowla
