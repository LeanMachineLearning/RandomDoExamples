# RandomDo examples

Classic randomized algorithms written with [RandomDo](https://github.com/LeanMachineLearning/RandomDo), a Lean library for random programs, with theorems about them and simulations.

Website: <https://leanmachinelearning.org/RandomDoExamples/>

Each program is written once, over any monad that can draw random numbers. Read in the monad `Measure` with real numbers, it defines a measure on its outputs. Proving `IsProbabilityMeasure` shows that this measure has total mass one. Read in the monad `VariatesIO` with floating-point numbers, it runs.

| Example | Theorem |
|---|---|
| [Rejection sampling](RandomDoExamples/Rejection.lean) | With positive acceptance probability, the program returns almost surely and samples from the conditional distribution. |
| [Von Neumann's fair coin](RandomDoExamples/FairCoin.lean) | The output is a fair coin, for every bias `0 < p < 1`. |
| [Marsaglia's polar method](RandomDoExamples/PolarMethod.lean) | The output is a pair of independent standard Gaussians. |
| [Reservoir sampling](RandomDoExamples/Reservoir.lean) | Each element of the stream has the same probability. |
| [Gambler's ruin](RandomDoExamples/GamblersRuin.lean) | The probability of ruin is `min 1 (((1 - p) / p) ^ a)`. |
| [A sequential test that may never stop](RandomDoExamples/SequentialTest.lean) | The test rejects a true hypothesis with probability at most `α`. |
| [Metropolis–Hastings](RandomDoExamples/MetropolisHastings.lean) | Detailed balance, and stationarity of the chain. |
| [The ε-greedy bandit algorithm](RandomDoExamples/EpsilonGreedy.lean) | With a constant `ε`, the expected regret is at least linear. |
| [The Gaussian mechanism](RandomDoExamples/GaussianMechanism.lean) | The program is differentially private. |

## Build

```
lake exe cache get
lake build
```

## Simulations

```
lake exe simulate
```

runs the programs and writes the results to `website/static_files/simulations.js`. The seeds are fixed, and the file is committed. Run it again after a change to a program.

## Website

```
cd website
lake exe generate-site
```

writes the site to `website/_site`, with [Verso](https://github.com/leanprover/verso). The code on the pages is checked against the sources: when a program or a statement changes, the build fails and suggests the new text. To look at the site, serve this folder, for instance with `python3 -m http.server -d _site`.
