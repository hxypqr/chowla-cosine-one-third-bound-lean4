import Chowla

/-!
These statements use only standard mathematical notation from Mathlib.
In particular the sum, the minimum witness and the exponent are visible
without unfolding any project-specific terms. The command at the end
audits every logical declaration in every imported project module.
-/
open Finset Real

example (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ x ∈ Set.Ico (0:ℝ) 1,
      (∀ y : ℝ, (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) ≤
        ∑ a ∈ A, cos (2 * π * (a:ℝ) * y)) ∧
      (∑ a ∈ A, cos (2 * π * (a:ℝ) * x)) ≤ -(1/16 : ℝ) * (A.card:ℝ) ^ (1/3:ℝ) :=
  Chowla.chowla_interval_min A hA hne

example (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 99/100 ≤ d a ∧ d a ≤ 101/100) (hne : A.Nonempty) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/26 : ℝ) * (A.card:ℝ) ^ (1/3:ℝ) :=
  Chowla.Weighted.ruzsa_cosine A d hA hd hne

example (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 0 ≤ d a)
    (hvar : (∑ a ∈ A, d a ^ 2) * (∑ a ∈ A, d a ^ 4) ≤
      (3601/3600) * (∑ a ∈ A, d a ^ 3)^2) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/43 : ℝ) * (∑ a ∈ A, d a ^ 3) ^ (1/3 : ℝ) :=
  Chowla.Weighted.ruzsa_moments A d hA hd hvar

#print axioms Chowla.chowla_one_third
#print axioms Chowla.chowla_uniform
#print axioms Chowla.three_phase
#print axioms Chowla.diagonal
#print axioms Chowla.shift_bound
#print axioms Chowla.chowla_cosine
#print axioms Chowla.chowla_circle
#print axioms Chowla.chowla_interval_min
#print axioms Chowla.chowla_integer_min
#print axioms Chowla.symmetric_exponential_min
#print axioms Chowla.Weighted.diagonal_integral_of_nonneg
#print axioms Chowla.Weighted.dt_bellmanEnergy
#print axioms Chowla.Weighted.ruzsa_cosine
#print axioms Chowla.Weighted.ruzsa_circle
#print axioms Chowla.Weighted.ruzsa_defect
#print axioms Chowla.Weighted.ruzsa_moments
#print axioms Chowla.Weighted.ruzsa_ratio

#print axioms Chowla.Sharp.ruzsa_moments
#print axioms Chowla.Sharp.ruzsa_four_percent

example (A : Finset ℕ) (d : ℕ → ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hd : ∀ a ∈ A, 96/100 ≤ d a ∧ d a ≤ 104/100) :
    ∃ x : ℝ, (∑ a ∈ A, d a * cos (2 * π * (a:ℝ) * x)) ≤
      -(1/105 : ℝ) * (A.card : ℝ) ^ (1/3 : ℝ) :=
  Chowla.Sharp.ruzsa_four_percent A d hA hd

open Lean Elab Command


set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut modules : Nat := 0
  let mut statements : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Chowla).isPrefixOf m do continue
    modules := modules + 1
    for name in data.constNames do
      if seen.contains name then continue
      seen := seen.insert name
      let some decl := env.find? name | throwError "Missing {name} from {m}"
      if decl.isAxiom then throwError "Axiom in the project {name}"
      if decl.isTheorem then statements := statements + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
  if modules == 0 || seen.size == 0 then throwError "No Chowla declarations found"
  logInfo m!"Checked {modules} modules and {seen.size} distinct declarations, including {statements} theorem declarations (generated declarations included)."
  logInfo m!"All axiom dependencies belong to {allowed}."
