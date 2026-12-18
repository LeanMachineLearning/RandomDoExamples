/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, David Ledvinka
-/
module

public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# Rejection sampling

`rejection draw accept` draws from `draw` until `accept` holds, and returns the accepted value.
If a single draw has a positive probability of being accepted, the program returns almost surely.

## Main statements

* `rejection_eq_cond`: the output has the law of a draw conditioned on acceptance.
* `isProbabilityMeasure_rejection`: the program returns with probability one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP
open MeasureTheory.WP ExpectationBounds

set_option experimental.vcgen true

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]
  {α : Type} [MeasurableSpace α]

-- ANCHOR: rejection
/-- Draw from `draw` until `accept` holds, and return the accepted value. -/
def rejection [MeasurableSpaceLoop m] [Inhabited α] (draw : m α) (accept : α → Bool) : m α := rdo
  repeat rdo
    let x ← draw
    if accept x then return x
-- ANCHOR_END: rejection

end Program

-- ANCHOR: rejection_eq_cond
/-- If acceptance has positive probability, the output has the conditional distribution. -/
theorem rejection_eq_cond {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)
    [IsProbabilityMeasure μ] {accept : α → Bool} (h : Measurable accept)
    (hp : 0 < μ {x | accept x}) :
    rejection μ accept = μ[|{x | accept x}] := by
-- ANCHOR_END: rejection_eq_cond
-- ANCHOR: rejection_vcgen
  let A := {x | accept x}
  have hA : MeasurableSet A := h (measurableSet_singleton true)
  refine Measure.eq_of_forall_triple_indicator fun B hB ↦ ?_
  vcgen [rejection, Spec.mBind_earlyReturn, Measure.mForIn_loop_spec_of_geometric] invariants
  -- Before each draw, the probability of eventually returning a value in `B` is `μ[B | A]`.
  -- Once we return `x`, this probability is `1` if `x ∈ B` and `0` otherwise.
  · WhileInvariant.withEarlyReturn (fun _ ↦ exactly μ[B | A]) (fun x ↦ exactly (B.indicator 1 x))
  -- Use the probability of rejection as an upper bound on the chance of another round.
  · { bound := μ Aᶜ }
-- ANCHOR_END: rejection_vcgen
  all_goals try rdo_measurable
  -- Since acceptance has positive probability, the rejection probability is strictly below `1`.
  case vc1 => simpa using prob_compl_lt_one_sub_of_lt_prob hp hA
  -- The invariant is bounded by `1` in every round because `μ[B | A]` is a probability.
  case vc4 => exact ⟨1, prob_le_one⟩
  -- The loop continues precisely on `Aᶜ`, so its probability of continuing is `μ Aᶜ`.
  case vc5 =>
    apply le_of_eq
    calc
      ∫⁻ x, if accept x then 0 else 1 ∂μ
          = (∫⁻ _ in A, 0 ∂μ) + ∫⁻ _ in Aᶜ, 1 ∂μ :=
            lintegral_piecewise hA.nullMeasurableSet (fun _ ↦ 0) (fun _ ↦ 1)
      _ = μ Aᶜ := by simp
  -- One round preserves the invariant in expectation. An accepted draw contributes `1`
  -- if it lies in `B` and `0` otherwise. After a rejection we start over with value `μ[B | A]`.
  case vc8 =>
    symm
    calc
      ∫⁻ x, if accept x then B.indicator 1 x else μ[B | A] ∂μ
          = (∫⁻ x in A, B.indicator 1 x ∂μ) + ∫⁻ _ in Aᶜ, μ[B | A] ∂μ :=
            lintegral_piecewise hA.nullMeasurableSet (B.indicator 1) (fun _ ↦ μ[B | A])
      _ = μ (A ∩ B) + μ[B | A] * μ Aᶜ := by
        rw [lintegral_indicator_one hB, Measure.restrict_apply hB, Set.inter_comm,
          setLIntegral_const]
      _ = μ[B | A] * (μ A + μ Aᶜ) := by rw [mul_add, cond_mul_eq_inter hA]
      _ = μ[B | A] := by rw [prob_add_prob_compl hA, mul_one]

-- ANCHOR: isProbabilityMeasure_rejection
/-- If a draw has a positive chance of being accepted, the loop returns with probability one. -/
theorem isProbabilityMeasure_rejection {α : Type} [MeasurableSpace α] [Inhabited α]
    {μ : Measure α} [IsProbabilityMeasure μ] {accept : α → Bool} (h : Measurable accept)
    (hp : 0 < μ {x | accept x}) : IsProbabilityMeasure (rejection μ accept) := by
  rw [rejection_eq_cond μ h hp]
  exact cond_isProbabilityMeasure hp.ne'
-- ANCHOR_END: isProbabilityMeasure_rejection
