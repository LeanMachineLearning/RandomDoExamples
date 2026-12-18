import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.FairCoin"

#doc (Page) "Random programs, with proofs" =>

[RandomDo](https://github.com/LeanMachineLearning/RandomDo) is a Lean library for random programs. They are written in `rdo` notation, which looks like ordinary imperative code. This site shows classic randomized algorithms written with it.

Each program is written once, and can be read in two ways.

* In the monad `Measure`, with real numbers, the program defines a measure on its outputs. We can prove in [Lean](https://lean-lang.org) that it is a probability distribution by showing `IsProbabilityMeasure`.
* In the monad `VariatesIO`, with floating-point numbers, it draws pseudorandom numbers. We run it.

# An example

Here is von Neumann’s way to draw a fair coin from a biased one:

```anchor fairCoin
/-- Flip a coin of bias `p` twice, until the two flips differ, and return the first one. -/
def fairCoin [MeasurableSpaceLoop m] [HasBernoulli m R] (p : R) : m Bool := rdo
  repeat rdo
    let x ← bernoulli (m := m) p
    let y ← bernoulli (m := m) p
    if x != y then return x
```

Read in `Measure`, it is exactly a fair coin:

:::htmlDiv (class := "theorem")
```anchorTerm fairCoin_eq_bernoulli
theorem fairCoin_eq_bernoulli {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    fairCoin (m := Measure) p = bernoulli (1 / 2 : ℝ)
```
:::

And when it runs, it looks like one:

::::html figure (class := "chart") («data-chart» := "fairCoin")
:::html figcaption
20,000 runs for each value of the bias.
:::
::::

# What the examples illustrate

Each page ends with a short note on a feature of RandomDo.

* *One program, several readings.* A program is generic in its monad and in its scalars, and asks only for the operations that it uses. See [von Neumann’s fair coin](fair-coin/#feature) for the monad, and the [polar method](polar-method/#feature) for the scalars.
* *Imperative notation.* Programs have mutable variables, `for`, `while` and `repeat` loops, and early `return`. See what they become in [reservoir sampling](reservoir/#feature).
* *Loops that may never end.* Every loop has a meaning in `Measure`, without a termination proof, and the mass of a program is the probability that it returns. See [rejection sampling](rejection/#feature) and [gambler’s ruin](gamblers-ruin/#feature).
* *Tactics.* `rdo_measurable`, `rdo_prob` and `rdo_subprob` walk through a program to prove that it depends measurably on its argument, that its mass is 1, or that it is at most 1. See [Metropolis–Hastings](metropolis-hastings/#feature) and [ε-greedy](epsilon-greedy/#feature).
* *Specifications.* The tactic `vcgen` computes or bounds the expectation of a function of the output, from the invariants of the loops. See it prove an exact value for [reservoir sampling](reservoir/#vcgen), an upper bound for the [sequential test](sequential-test/#feature), and a lower bound for [ε-greedy](epsilon-greedy/).
* *Mathlib.* Programs are measures of Mathlib, and its distributions, kernels and theorems apply to them. See the [Gaussian mechanism](gaussian-mechanism/#feature).

The examples do not show everything. For instance, invariants can also be written in the programs, with `decreasing` clauses to prove that loops end. RandomDo also has state monads, and lifts between monads.

# The algorithms

::::htmlDiv (class := "examples")
* [Rejection sampling](rejection/): A positive chance of acceptance gives a sample from the conditional distribution.
* [Von Neumann’s fair coin](fair-coin/): A fair coin from any biased coin.
* [Marsaglia’s polar method](polar-method/): Two independent Gaussians from uniform points of a square.
* [Reservoir sampling](reservoir/): A uniform element of a stream of unknown length.
* [Gambler’s ruin](gamblers-ruin/): The exact probability that a loop terminates.
* [A sequential test that may never stop](sequential-test/): A bound on false alarms, however long the test runs.
* [Metropolis–Hastings](metropolis-hastings/): Detailed balance and stationarity.
* [The ε-greedy bandit algorithm](epsilon-greedy/): Constant exploration costs a linear regret.
* [The Gaussian mechanism](gaussian-mechanism/): Differential privacy of a noisy sum.
::::

# What is checked

Lean checks all the proofs, with no axioms other than the three standard ones. The code and the statements on this site are checked against the sources when the site is built.

The theorems are about exact real numbers and perfect randomness. The simulations use floating-point numbers and the pseudorandom generator PCG-64, through the library [Variates](https://github.com/LeanMachineLearning/Variates). The theorems do not cover these approximations.
