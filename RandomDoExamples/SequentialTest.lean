/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# A sequential test that may never stop

The test reads data points one by one, multiplies their e-values, and rejects the null hypothesis as
soon as the product reaches `1 / α`. Under the null hypothesis it usually runs forever. The mass of
its measure is the probability that it rejects, and it is at most `α`.

## Main definitions

* `seqTest`: the sequential test, for any source of data and any e-value.
* `gaussianTest`: the test that a Gaussian of variance `1` has mean `0`, with likelihood ratios.

## Main statements

* `seqTest_spec`: the specification behind the next statement, proved with the tactic `vcgen` from
  the invariant of the loop.
* `seqTest_apply_univ_le`: under the null hypothesis, the test rejects with probability at most `α`.
* `gaussianTest_apply_univ_le`: the same for the Gaussian test.

## Implementation notes

The tactic `vcgen` is experimental in Lean, hence the option `experimental.vcgen`.

## References

* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars (1939).
* A. Ramdas, P. Grünwald, V. Vovk and G. Shafer, *Game-theoretic statistics and safe anytime-valid
  inference*, Statistical Science 38 (4), 576–601 (2023).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions UFunc Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal

set_option experimental.vcgen true

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R V : Type}
  [Scalar R] [LE R] [DecidableLE R]

-- ANCHOR: seqTest
/-- Multiply the e-values of the data points drawn from `draw`, and reject when the product reaches
`1 / α`. Return the number of data points used. -/
def seqTest [MeasurableSpaceLoop m] (draw : m R) (eValue : R → R) (α : R) : m ℕ := rdo
  let mut E := 1
  let mut n := 0
  repeat rdo
    let x ← draw
    E := E * eValue x
    n := n + 1
    if 1 ≤ α * E then
      return n
-- ANCHOR_END: seqTest

-- ANCHOR: gaussianTest
/-- Test that the mean of a Gaussian of variance `1` is `0`, with the likelihood ratio of the mean
`δ` against the mean `0` as e-value. The data have mean `μ`. -/
def gaussianTest [MeasurableSpaceLoop m] [One V] [HasGaussian m R V R] (μ δ α : R) : m ℕ :=
  seqTest (gaussian (m := m) μ (1 : V)) (fun x ↦ exp (δ * x - δ * δ / 2)) α
-- ANCHOR_END: gaussianTest

end Program

-- ANCHOR: seqTest_spec
/-- The test rejects with probability at most `α`. The invariant of the loop is an upper bound on
the probability of rejection: `1` once the test has rejected, and `α * E` before. -/
theorem seqTest_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] {eValue : ℝ → ℝ}
    (he : Measurable eValue) (h0 : ∀ x, 0 ≤ eValue x)
    (hμ : ∫⁻ x, ENNReal.ofReal (eValue x) ∂μ ≤ 1) (α : ℝ) :
    ⦃ atMost (ENNReal.ofReal α) ⦄ seqTest μ eValue α ⦃ fun _ ↦ exactly 1 ⦄ := by
  unfold seqTest
  vcgen invariants
  · fun rejected (_, E, _) ↦ atMost (if rejected then 1 else ENNReal.ofReal (α * E))
-- ANCHOR_END: seqTest_spec
  case vc1 => simp
  case vc4 =>
    -- The code after an infinite loop is never reached; here its value has mass `1`.
    rw [lintegral_one]
    exact (prob_le_one : (mPure default : Measure ℕ) Set.univ ≤ 1)
  case vc8 => simp
  case vc9 _ E n =>
    -- `α * E` is a supermartingale, and it is at least `1` when the test rejects.
    simp (disch := exact measurable_fun_forInStep (by fun_prop) (by fun_prop)) only
      [binderNameHint, wp_ite_mPure]
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (α * E) * ENNReal.ofReal (eValue x) ∂μ :=
          lintegral_mono fun x ↦ by
            rw [← ENNReal.ofReal_mul' (h0 x), mul_assoc]
            split_ifs with h
            · simpa using h
            · simp
      _ = ENNReal.ofReal (α * E) * ∫⁻ x, ENNReal.ofReal (eValue x) ∂μ :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (α * E) := by grw [hμ, mul_one]
  all_goals first
    | simp; done
    | fun_prop
    | rdo_measurable

-- ANCHOR: seqTest_apply_univ_le
/-- **Type I error**: if the data follow a law `μ` under which the e-value has expectation at most
`1`, then the test rejects with probability at most `α`, however long it runs. -/
theorem seqTest_apply_univ_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {eValue : ℝ → ℝ}
    (he : Measurable eValue) (h0 : ∀ x, 0 ≤ eValue x)
    (hμ : ∫⁻ x, ENNReal.ofReal (eValue x) ∂μ ≤ 1) (α : ℝ) :
    seqTest μ eValue α Set.univ ≤ ENNReal.ofReal α := by
-- ANCHOR_END: seqTest_apply_univ_le
  simpa using seqTest_spec μ he h0 hμ α

-- ANCHOR: gaussianTest_apply_univ_le
/-- **Type I error of the Gaussian test**: if the mean is `0`, the test rejects with probability at
most `α`, for every choice of `δ`. -/
theorem gaussianTest_apply_univ_le (δ α : ℝ) :
    gaussianTest (m := Measure) (V := ℝ) 0 δ α Set.univ ≤ ENNReal.ofReal α := by
-- ANCHOR_END: gaussianTest_apply_univ_le
  simp only [gaussianTest, HasGaussian.gaussian_measure_def 0 (v := 1) (by norm_num),
    Real.toNNReal_one]
  refine seqTest_apply_univ_le (gaussianReal 0 1) (by fun_prop) (fun x ↦ (Real.exp_pos _).le) ?_ α
  have hint : Integrable (fun x ↦ Real.exp (δ * x - δ * δ / 2)) (gaussianReal 0 1) := by
    simp_rw [Real.exp_sub]
    exact (integrable_exp_mul_gaussianReal δ).div_const _
  change ∫⁻ x, ENNReal.ofReal (Real.exp (δ * x - δ * δ / 2)) ∂gaussianReal 0 1 ≤ 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ (Real.exp_pos _).le)]
  have hmgf : ∫ x, Real.exp (δ * x) ∂gaussianReal 0 1 = Real.exp (δ * δ / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) δ
    simpa [mgf, sq] using this
  simp_rw [Real.exp_sub]
  rw [integral_div, hmgf, div_self (Real.exp_pos _).ne']
  simp
