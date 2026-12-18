import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.EpsilonGreedy"

#doc (Page) "The ε-greedy bandit algorithm" =>

In a bandit problem, an algorithm chooses one of $`K` arms at each round and receives a random reward. It must try all the arms, but pull the best one most of the time. The ε-greedy algorithm pulls a random arm with probability $`\varepsilon`, and the arm with the best empirical mean otherwise.

# The program

```anchor greedyArm
/-- The first arm, among the arms `0, …, K - 1`, whose value is the largest. -/
def greedyArm : ℕ → (ℕ → R) → ℕ
  | 0, _ => 0
  | k + 1, value =>
    let best := greedyArm k value
    if value best < value k then k else best
```

```anchor epsGreedy
/-- Play `T` rounds of a bandit with `K` arms, where `reward i` draws a reward of the arm `i`.
Return the number of pulls of each arm. -/
def epsGreedy [HasBernoulli m R] [HasUniformInterval m ℕ] (K : ℕ) (reward : ℕ → m R) (ε : R)
    (T : ℕ) : m (ℕ → ℕ) := rdo
  let mut pulls : ℕ → ℕ := fun _ ↦ 0
  let mut mean : ℕ → R := fun _ ↦ 0
  for _ in List.range T rdo
    let explore ← bernoulli (m := m) ε
    let arm ← if explore then uniformInterval (m := m) 0 K else mPure (greedyArm K mean)
    let x ← reward arm
    let n := pulls arm + 1
    let average := mean arm + (x - mean arm) / n
    pulls := Function.update pulls arm n
    mean := Function.update mean arm average
  return pulls
```

The argument `reward` gives a program for the reward of each arm. The state of the algorithm is made of two functions, the number of pulls and the empirical mean of each arm.

# Simulation

::::html figure (class := "chart") («data-chart» := "epsilonGreedy")
:::html figcaption
Average regret of 500 runs with 5 arms, whose rewards are Gaussian of variance 1 and of means 1, 0.8, 0.6, 0.4 and 0.2. The regret is the total loss, in expected reward, compared to always pulling the best arm.
:::
::::

# What is proved

With a constant $`\varepsilon`, the algorithm never stops exploring. Each arm is pulled a linear number of times, whatever the rewards:

:::htmlDiv (class := "theorem")
```anchorTerm le_lintegral_epsGreedy
theorem le_lintegral_epsGreedy {K : ℕ} (reward : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (reward i)] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (T : ℕ) {i : ℕ}
    (hi : i < K) :
    T * ENNReal.ofReal (ε / K) ≤ ∫⁻ pulls, pulls i ∂epsGreedy (m := Measure) K reward ε T
```
:::

So if each pull of the arm `i` costs `Δ i`, the expected regret is at least linear:

:::htmlDiv (class := "theorem")
```anchorTerm le_lintegral_regret_epsGreedy
theorem le_lintegral_regret_epsGreedy {K : ℕ} (reward : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (reward i)] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (T : ℕ)
    (Δ : ℕ → ℝ≥0∞) :
    T * ENNReal.ofReal (ε / K) * ∑ i ∈ Finset.range K, Δ i ≤
      ∫⁻ pulls, ∑ i ∈ Finset.range K, Δ i * pulls i ∂epsGreedy (m := Measure) K reward ε T
```
:::

# How the proof goes

In each round, the arm $`i` is drawn by the exploration with probability $`\varepsilon / K`, whatever the state of the algorithm. The expected number of pulls of $`i` at the end is then at least its current number of pulls plus $`\varepsilon / K` for each remaining round. In Lean, this lower bound is the invariant that the tactic `vcgen` uses:

```anchor epsGreedy_spec
/-- The expected number of pulls of the arm `i` is at least `T * ε / K`. The invariant of the loop
is a lower bound on this number: the current one, plus `ε / K` for each remaining round. -/
theorem epsGreedy_spec {K : ℕ} (reward : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (reward i)] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (T : ℕ) {i : ℕ}
    (hi : i < K) :
    ⦃ atLeast (T * ENNReal.ofReal (ε / K)) ⦄ epsGreedy (m := Measure) K reward ε T
      ⦃ fun pulls ↦ exactly (pulls i) ⦄ := by
  unfold epsGreedy
  vcgen invariants
  · fun _ rest (pulls, _) ↦ atLeast (pulls i + rest.length * ENNReal.ofReal (ε / K))
```

# Feature: tactics for whole programs

:::::html div (id := "feature")
The tactic `rdo_prob` proves that a program is a probability measure, that is, that it returns with probability 1. It walks through the draws, the branches and the `for` loops, and hands back the facts that it cannot prove. Here it leaves one kind of fact, that updating a table at a random arm is measurable:

```anchor isProbabilityMeasure_epsGreedy
/-- The program returns with probability `1`. -/
theorem isProbabilityMeasure_epsGreedy {K : ℕ} (hK : 0 < K) (reward : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (reward i)] (ε : ℝ) (hε : ε ∈ unitInterval) (T : ℕ) :
    IsProbabilityMeasure (epsGreedy (m := Measure) K reward ε T) := by
  rdo_prob
  -- What is left is that the updates of the two tables are measurable.
  all_goals first
    | exact measurable_updateTables (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    | exact .of_forall fun _ _ ↦
        measurable_updateTables (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
```

Click on `rdo_prob` in the code to see the goals that it leaves. The tactic does not prove that a `while` or `repeat` loop ends: it hands such a loop back.
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/EpsilonGreedy.lean)

[Next: The Gaussian mechanism](gaussian-mechanism/)
::::
