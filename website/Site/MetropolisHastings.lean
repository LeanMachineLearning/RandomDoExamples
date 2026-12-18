import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.MetropolisHastings"

#doc (Page) "Metropolis–Hastings" =>

Sample from a density known only up to a constant, as in Bayesian statistics. From the current state, the algorithm proposes a random move, and accepts it with a probability that depends only on the ratio of the densities.

# The program

```anchor mhStep
/-- One step of random-walk Metropolis–Hastings from `x`: propose `y` from a Gaussian of variance
`v` around `x`, and accept it with probability `min 1 (exp (logπ y - logπ x))`. -/
def mhStep (logπ : R → R) (v : V) (x : R) : m R := rdo
  let y ← gaussian (m := m) x v
  let accept ← bernoulli (m := m) (min 1 (exp (logπ y - logπ x)))
  return if accept then y else x
```

```anchor mhChain
/-- `n` steps of random-walk Metropolis–Hastings from `x₀`. -/
def mhChain (logπ : R → R) (v : V) (n : ℕ) (x₀ : R) : m R := rdo
  let mut x := x₀
  for _ in List.range n rdo
    x ← mhStep (m := m) logπ v x
  return x
```

The argument `logπ` is the logarithm of the target density, up to an additive constant.

# Simulation

::::html figure (class := "chart") («data-chart» := "metropolisHastings")
:::html figcaption
The states of one chain of 200,000 steps with proposal variance 4. The target is a mixture of two Gaussians, of means −3 and 3.
:::
::::

::::html figure (class := "chart") («data-chart» := "mhTraces")
:::html figcaption
The first 1,000 steps of two chains on the same target. With small proposals, the chain moves slowly. The theorem below holds for both: it says nothing about the speed of convergence.
:::
::::

# What is proved

The target is the measure with density $`e^{\log \pi}`, which is not assumed to be normalized:

```anchor target
/-- The target measure, with density `exp ∘ logπ` with respect to the Lebesgue measure. -/
noncomputable def target (logπ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (logπ x))
```

A step satisfies *detailed balance*: the mass that it moves from a set `A` to a set `B` equals the mass that it moves from `B` to `A`.

:::htmlDiv (class := "theorem")
```anchorTerm isReversible_mhStep
theorem isReversible_mhStep {logπ : ℝ → ℝ} (hπ : Measurable logπ) (v : ℝ≥0) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, mhStep (m := Measure) logπ (v : ℝ) x B ∂target logπ =
      ∫⁻ x in B, mhStep (m := Measure) logπ (v : ℝ) x A ∂target logπ
```
:::

So the target is invariant: a chain started from the target has the target as its law after any number of steps.

:::htmlDiv (class := "theorem")
```anchorTerm bind_mhChain_target
theorem bind_mhChain_target {logπ : ℝ → ℝ} (hπ : Measurable logπ) (v : ℝ≥0) (n : ℕ) :
    (target logπ).bind (mhChain (m := Measure) logπ (v : ℝ) n) = target logπ
```
:::

# How the proof goes

A rejected move stays in place, which is symmetric in `A` and `B`. An accepted move from $`x` to $`y` has density $`\pi(x) \, \varphi(y - x) \min(1, \pi(y)/\pi(x)) = \min(\pi(x), \pi(y)) \, \varphi(y - x)`, where $`\varphi` is the density of the Gaussian proposal. This is also symmetric.

# Feature: programs as Markov kernels

:::::html div (id := "feature")
In Mathlib, a Markov chain is given by a kernel: a family of measures that depends measurably on a parameter. The tactic `rdo_measurable` proves that a program depends measurably on its argument, which makes it a kernel:

```anchor stepKernel
/-- One step of the chain, as a kernel: `rdo_measurable` proves that the program is measurable. -/
noncomputable def stepKernel (hπ : Measurable logπ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun := mhStep (m := Measure) logπ (v : ℝ)
  measurable' := by rdo_measurable
```

The tactic uses the hypothesis `hπ`, that the log-density is measurable. The results of Mathlib on reversible kernels then apply to the program.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/MetropolisHastings.lean)

[Next: The ε-greedy bandit algorithm](epsilon-greedy/)
::::
