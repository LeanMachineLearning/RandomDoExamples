/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# Reservoir sampling

Reservoir sampling draws an element uniformly from a stream whose length is not known in advance,
keeping a single element in memory: the `n`-th element replaces the one kept with probability
`1 / n`.

## Main definitions

* `reservoir`: the program.

## Main statements

* `reservoir_spec`: the expectation of a function of the output is its mean over the stream. The
  proof uses the tactic `vcgen` with the invariant of the loop.
* `reservoir_eq_sum_dirac`: each element of the stream is returned with the same probability.

## Implementation notes

The tactic `vcgen` is experimental in Lean, hence the option `experimental.vcgen`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal Lean.Order

set_option experimental.vcgen true

/-- The conjunction of two assertions. Mathlib has the same notation for a minimum, so this one has
a higher priority. -/
local infixl:70 (priority := high) " ⊓ " => Lean.Order.meet

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]
  {α : Type} [MeasurableSpace α]

-- ANCHOR: reservoir
/-- Read the stream `a :: xs` once and return one of its elements. The `n`-th element replaces the
one kept with probability `1 / n`. -/
def reservoir [HasUniformInterval m ℕ] (a : α) (xs : List α) : m α := rdo
  let mut kept := a
  let mut n := 1
  for x in xs rdo
    n := n + 1
    let i ← uniformInterval (m := m) 0 n
    if i = 0 then
      kept := x
  return kept
-- ANCHOR_END: reservoir

end Program

namespace Reservoir

variable {α : Type} [MeasurableSpace α]

-- ANCHOR: step
/-- The body of the loop, which reads `x` in the state `(kept, n)`. -/
noncomputable def step (x : α) (s : α × ℕ) : Measure (ForInStep (α × ℕ)) :=
  (uniformInterval 0 (s.2 + 1) : Measure ℕ).bind fun i ↦
    if i = 0 then Measure.dirac (.yield (x, s.2 + 1)) else Measure.dirac (.yield (s.1, s.2 + 1))

/-- The program, as a loop on the state `(kept, n)` started at `(a, 1)`. -/
lemma reservoir_eq_mForIn (a : α) (xs : List α) :
    reservoir (m := Measure) a xs = mForIn xs (a, 1) step >>=ₘ fun s ↦ mPure s.1 := rfl
-- ANCHOR_END: step

@[fun_prop]
lemma measurable_ite_ne_zero {β : Type*} [MeasurableSpace β] {k : β → ℕ} (hk : Measurable k)
    (p q : ExpectationBounds) : Measurable fun x ↦ if ¬k x = 0 then p else q :=
  .ite (hk (.of_discrete : MeasurableSet {i : ℕ | ¬i = 0})) measurable_const measurable_const

/-- The invariant of the loop is preserved by a round that reads an element of value `q`, when the
element kept has value `k` and the remaining ones have sum `S`. -/
lemma mean_eq (n l : ℕ) (q k S : ℝ≥0∞) :
    (n * k + (q + S)) / (n + (l + 1 : ℕ)) =
      (∑ i ∈ Finset.range (n + 1), if i = 0 then ((n + 1 : ℕ) * q + S) / ((n + 1 : ℕ) + l)
        else ((n + 1 : ℕ) * k + S) / ((n + 1 : ℕ) + l)) / (n + 1 : ℕ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ENNReal.div_eq_inv_mul]
  push_cast
  calc _ = ((n : ℝ≥0∞) + 1)⁻¹ * (n + 1) * ((n + (l + 1) : ℝ≥0∞)⁻¹ * (n * k + (q + S))) := by
        rw [ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul]
    _ = _ := by rw [show (n : ℝ≥0∞) + (l + 1) = n + 1 + l by ring]; ring

private theorem lintegral_uniformOn_Ico (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ i, f i ∂uniformOn (Set.Ico 0 n) =
      (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range n, f i := lintegral_uniformInterval n f

-- ANCHOR: reservoir_spec
/-- The expectation of `Q` under the output is the mean of `Q` over the stream. -/
theorem reservoir_spec {Q : α → ℝ≥0∞} (hQ : Measurable Q) (a : α) (xs : List α) :
    ⦃ exactly (((a :: xs).map Q).sum / (a :: xs).length) ⦄ reservoir (m := Measure) a xs
      ⦃ fun x ↦ exactly (Q x) ⦄ := by
  unfold reservoir
  vcgen invariants
  · fun _ rest (kept, n) ↦
      ⌜n ≠ 0⌝ ⊓ exactly ((n * Q kept + (rest.map Q).sum) / (n + rest.length))
-- ANCHOR_END: reservoir_spec
  case vc1 =>
    -- The invariant at the start of the loop.
    simp [add_comm]
  case vc2 n hn =>
    -- The invariant at the end of the loop gives the conclusion.
    simp [ENNReal.mul_div_right_comm, ENNReal.div_self, hn]
  case vc6 _ x rest _ kept k _ =>
    -- The invariant is preserved by a round.
    have hmean := mean_eq k rest.length (Q x) (Q kept) (rest.map Q).sum
    simp (disch := exact measurable_fun_forInStep (by fun_prop) (by fun_prop)) only
      [binderNameHint, wp_ite_mPure, lintegral_uniformOn_Ico, List.map_cons, List.sum_cons,
        List.length_cons, hmean]
    simp [n, apply_ite, ENNReal.div_eq_inv_mul]
  -- The other goals ask that the functions involved are measurable.
  all_goals first
    | fun_prop
    | rdo_measurable
    | exact measurable_fun_forInStep (by fun_prop) (by fun_prop)

end Reservoir

open Reservoir

-- ANCHOR: reservoir_eq_sum_dirac
/-- **Reservoir sampling is uniform**: each element of the stream has the same probability. -/
theorem reservoir_eq_sum_dirac {α : Type} [MeasurableSpace α] (a : α) (xs : List α) :
    reservoir (m := Measure) a xs =
      ((a :: xs).length : ℝ≥0∞)⁻¹ • ((a :: xs).map Measure.dirac).sum := by
-- ANCHOR_END: reservoir_eq_sum_dirac
  refine Measure.eq_of_forall_triple fun Q hQ ↦ ?_
  have h (ys : List α) : ∫⁻ x, Q x ∂(ys.map Measure.dirac).sum = (ys.map Q).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [lintegral_add_measure, lintegral_dirac' _ hQ, ih]
  rw [lintegral_smul_measure, h, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact reservoir_spec hQ a xs
