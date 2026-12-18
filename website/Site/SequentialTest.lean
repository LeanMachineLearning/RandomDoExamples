import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.SequentialTest"

#doc (Page) "A sequential test that may never stop" =>

Can you look at your data after each observation, and stop as soon as they look convincing? Not with a classical test: repeated often enough, it rejects a true hypothesis. With e-values, you can.

An *e-value* for a hypothesis is a nonnegative function of the data whose expectation is at most 1 when the hypothesis is true. The test below multiplies the e-values of the observations, and rejects when the product reaches $`1/\alpha`.

# The program

```anchor seqTest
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
```

The argument `draw` is the source of the data, and may be any program. For Gaussian observations of variance 1 and the hypothesis that their mean is 0, a good e-value is the likelihood ratio of another mean `δ`:

```anchor gaussianTest
/-- Test that the mean of a Gaussian of variance `1` is `0`, with the likelihood ratio of the mean
`δ` against the mean `0` as e-value. The data have mean `μ`. -/
def gaussianTest [MeasurableSpaceLoop m] [One V] [HasGaussian m R V R] (μ δ α : R) : m ℕ :=
  seqTest (gaussian (m := m) μ (1 : V)) (fun x ↦ exp (δ * x - δ * δ / 2)) α
```

When the hypothesis is true, this program usually runs forever. That is what we want, as it returns only to reject.

# Simulation

::::html figure (class := "chart") («data-chart» := "sequentialTest")
:::html figcaption
False alarms on 20,000 sequences of observations of mean 0, with δ = 0.3 and α = 0.05. Both tests are run on at most 1,000 observations.
:::
::::

::::html figure (class := "chart") («data-chart» := "stoppingTime")
:::html figcaption
When the hypothesis is false, the test stops. Here the mean is 0.5, and the 20,000 runs of `gaussianTest` with δ = 0.5 used 26 observations on average.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm seqTest_apply_univ_le
theorem seqTest_apply_univ_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {eValue : ℝ → ℝ}
    (he : Measurable eValue) (h0 : ∀ x, 0 ≤ eValue x)
    (hμ : ∫⁻ x, ENNReal.ofReal (eValue x) ∂μ ≤ 1) (α : ℝ) :
    seqTest μ eValue α Set.univ ≤ ENNReal.ofReal α
```
:::

The mass of the program is the probability that it rejects. If the hypothesis is true, it is at most $`\alpha`, with no bound on the number of observations. This is the guarantee that Ville’s inequality gives. The Gaussian test is an instance:

:::htmlDiv (class := "theorem")
```anchorTerm gaussianTest_apply_univ_le
theorem gaussianTest_apply_univ_le (δ α : ℝ) :
    gaussianTest (m := Measure) (V := ℝ) 0 δ α Set.univ ≤ ENNReal.ofReal α
```
:::

# How the proof goes

Let $`E` be the product of the e-values. The quantity $`\alpha E` is a supermartingale: on average, it does not increase in a round. It starts at $`\alpha`, and is at least 1 when the test rejects. RandomDo turns such a quantity into a bound on the loop, whether or not the loop ends. What remains is to check one round.

# Feature: upper bounds without termination

:::::html div (id := "feature")
A specification can be an upper bound on an expectation, with `atMost`. The expectation of 1 is the probability that the program returns, so here it is the probability that the test rejects. The invariant of the loop is an upper bound that depends on the state: 1 once the test has rejected, and $`\alpha E` before.

```anchor seqTest_spec
/-- The test rejects with probability at most `α`. The invariant of the loop is an upper bound on
the probability of rejection: `1` once the test has rejected, and `α * E` before. -/
theorem seqTest_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] {eValue : ℝ → ℝ}
    (he : Measurable eValue) (h0 : ∀ x, 0 ≤ eValue x)
    (hμ : ∫⁻ x, ENNReal.ofReal (eValue x) ∂μ ≤ 1) (α : ℝ) :
    ⦃ atMost (ENNReal.ofReal α) ⦄ seqTest μ eValue α ⦃ fun _ ↦ exactly 1 ⦄ := by
  unfold seqTest
  vcgen invariants
  · fun rejected (_, E, _) ↦ atMost (if rejected then 1 else ENNReal.ofReal (α * E))
```

For an upper bound, the loop does not have to end, and `vcgen` asks for no proof that it does. What remains to prove is that the invariant does not increase on average in a round. For a lower bound or an exact value, the expectation of the invariant over the runs that are still in the loop must also tend to 0.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/SequentialTest.lean)

[Next: Metropolis–Hastings](metropolis-hastings/)
::::
