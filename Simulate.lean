/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples

/-!
# Simulations of the examples

`lake exe simulate` runs the programs of `RandomDoExamples` on `VariatesIO`, with floating-point
numbers, and writes the results to `website/static_files/simulations.js` for the website. The
programs are the ones the theorems are about: only the monad and the type of scalars change.

Some programs run forever with positive probability, so they cannot be run as they are. The programs
`ruinedBefore` and those whose name ends with `Within` are their analogues that always stop.
-/

public section

open MeasureTheory Distributions UFunc

/-! ### Sampling -/

/-- Run `prog` `n` times, with one random generator. -/
def samples {α : Type} [MeasurableSpace α] (n : ℕ) (prog : VariatesIO α) :
    VariatesIO (Array α) := rdo
  let mut xs : Array α := #[]
  for _ in List.range n rdo
    let x ← prog
    xs := xs.push x
  return xs

/-- The numbers of coins of a gambler, for at most `rounds` rounds. It is `ruin` with a bounded
number of rounds, and it also returns the path. -/
def ruinPathWithin (p : Float) (a rounds : ℕ) : VariatesIO (Array ℕ) := rdo
  let mut coins := a
  let mut path := #[a]
  for _ in List.range rounds rdo
    if coins = 0 then
      return path
    let win ← bernoulli (m := VariatesIO) p
    coins := if win then coins + 1 else coins - 1
    path := path.push coins
  return path

/-- Whether a gambler is ruined before owning `goal` coins. It is `ruin` with a second way to stop:
a gambler who owns many coins in a favorable game is almost never ruined. -/
def ruinedBefore (p : Float) (a goal : ℕ) : VariatesIO Bool := rdo
  let mut coins := a
  repeat rdo
    if coins = 0 then
      return true
    if goal ≤ coins then
      return false
    let win ← bernoulli (m := VariatesIO) p
    coins := if win then coins + 1 else coins - 1

/-- The first data point at which `gaussianTest 0 δ α` rejects, among the first `horizon`. The
result is `horizon + 1` if it does not reject. -/
def gaussianTestWithin (δ α : Float) (horizon : ℕ) : VariatesIO ℕ := rdo
  let mut E : Float := 1
  let mut n := 0
  for _ in List.range horizon rdo
    let x ← gaussian (m := VariatesIO) (0 : Float) (1 : Float)
    E := E * exp (δ * x - δ * δ / 2)
    n := n + 1
    if 1 ≤ α * E then
      return n
  return horizon + 1

/-- The first data point at which the classical one-sided test of level `0.05`, repeated after each
data point, rejects a true null hypothesis. The result is `horizon + 1` if it does not reject. -/
def repeatedTestWithin (horizon : ℕ) : VariatesIO ℕ := rdo
  let mut sum : Float := 0
  let mut n := 0
  for _ in List.range horizon rdo
    let x ← gaussian (m := VariatesIO) (0 : Float) (1 : Float)
    sum := sum + x
    n := n + 1
    if 1.6448536 * sqrt n.toFloat < sum then
      return n
  return horizon + 1

/-- The states of a Metropolis–Hastings chain. It runs `mhStep` as `mhChain` does, and records the
states. -/
def mhPath (logπ : Float → Float) (v : Float) (n : ℕ) (x₀ : Float) : VariatesIO (Array Float) := rdo
  let mut x := x₀
  let mut path := #[x₀]
  for _ in List.range n rdo
    x ← mhStep (m := VariatesIO) logπ v x
    path := path.push x
  return path

/-- The log-density of the mixture `0.3 𝒩(-3, 1) + 0.7 𝒩(3, 1)`, up to a constant. -/
def bimodal (x : Float) : Float :=
  log (0.3 * exp (-((x + 3) * (x + 3)) / 2) + 0.7 * exp (-((x - 3) * (x - 3)) / 2))

/-! ### Output -/

/-- Print a number with at most five decimals. -/
def num (x : Float) : String :=
  let s := toString ((x * 1e5).round / 1e5)
  if s.contains '.' then ((s.dropEndWhile '0').dropEndWhile '.').toString else s

/-- A JSON list. -/
def list {α : Type} (f : α → String) (xs : Array α) : String :=
  "[" ++ ", ".intercalate (xs.map f).toList ++ "]"

/-- A JSON object. -/
def object (fields : List (String × String)) : String :=
  "{" ++ ", ".intercalate (fields.map fun (k, v) ↦ s!"\"{k}\": {v}") ++ "}"

/-- The proportion of `xs` that satisfies `p`. -/
def proportion {α : Type} (p : α → Bool) (xs : Array α) : Float :=
  (xs.countP p).toFloat / xs.size.toFloat

/-- The mean of `xs`. -/
def average (xs : Array Float) : Float :=
  xs.foldl (· + ·) 0 / xs.size.toFloat

/-- The histogram of `xs` on `bins` intervals of `[lo, hi)`, normalized as a density. -/
def histogram (lo hi : Float) (bins : ℕ) (xs : Array Float) : String :=
  let width := (hi - lo) / bins.toFloat
  let counts := xs.foldl (init := Array.replicate bins 0) fun counts x ↦
    if lo ≤ x ∧ x < hi then
      counts.modify ((x - lo) / width).floor.toUInt64.toNat (· + 1) else counts
  object [("lo", num lo), ("hi", num hi),
    ("density", list (fun c ↦ num (c.toFloat / (xs.size.toFloat * width))) counts)]

/-- `n + 1` regularly spaced numbers from `lo` to `hi`. -/
def grid (lo hi : Float) (n : ℕ) : Array Float :=
  (Array.range (n + 1)).map fun i ↦ lo + (hi - lo) * i.toFloat / n.toFloat

/-- A point of the plane. -/
def point (p : Float × Float) : String := list num #[p.1, p.2]

/-! ### The simulations -/

/-- The frequency of heads for one flip of a biased coin and for `fairCoin`, for several biases. -/
def simulateFairCoin : IO String := do
  let n := 20000
  let ps := grid 0.05 0.95 18
  let rows ← ps.mapIdxM fun i p ↦ do
    let raw ← (samples n (bernoulli (m := VariatesIO) p)).runWith (100 + i)
    let fair ← (samples n (fairCoin (m := VariatesIO) p)).runWith (200 + i)
    return (p, proportion id raw, proportion id fair)
  return object [("runs", toString n), ("p", list (num ·.1) rows),
    ("biased", list (num ·.2.1) rows), ("fair", list (num ·.2.2) rows)]

/-- A standard Gaussian, rejected until it is larger than `1`. -/
def simulateRejection : IO String := do
  let n := 100000
  let xs ← (samples n (rejection (m := VariatesIO)
    (gaussian (0 : Float) (1 : Float)) (fun x ↦ 1 < x))).runWith 1
  return object [("runs", toString n), ("histogram", histogram 1 4 30 xs)]

/-- The frequency of ruin for several biases, some paths, and the mean duration of `ruin`. -/
def simulateRuin : IO String := do
  let n := 4000
  let goal := 100
  let ps := grid 0.3 0.9 24
  let probs ← ps.mapIdxM fun i p ↦ do
    let xs ← (samples n (ruinedBefore p 5 goal)).runWith (300 + i)
    return proportion id xs
  let paths ← (samples 30 (ruinPathWithin 0.55 5 100)).runWith 5
  -- The number of rounds of `ruin` itself, for a game that is lost almost surely.
  let durations ← (samples n (ruin (m := VariatesIO) (0.4 : Float) 5)).runWith 6
  return object [("runs", toString n), ("goal", toString goal), ("a", "5"), ("p", list num ps),
    ("ruined", list num probs), ("paths", list (list toString) paths),
    ("meanDuration", num (average (durations.map (·.toFloat))))]

/-- The pairs returned by `polarMethod`. -/
def simulatePolar : IO String := do
  let n := 100000
  let zs ← (samples n (polarMethod (m := VariatesIO) (R := Float))).runWith 1
  return object [("runs", toString n), ("histogram", histogram (-4) 4 40 (zs.map (·.1))),
    ("points", list point (zs.extract 0 1500))]

/-- The element of a stream of ten elements returned by `reservoir`. -/
def simulateReservoir : IO String := do
  let n := 100000
  let xs ← (samples n (reservoir (m := VariatesIO) 1 [2, 3, 4, 5, 6, 7, 8, 9, 10])).runWith 1
  return object [("runs", toString n), ("item", list toString (Array.range' 1 10)),
    ("frequency", list (fun i ↦ num (proportion (· == i) xs)) (Array.range' 1 10))]

/-- The false alarms of `gaussianTest` and of a repeated classical test, and the number of data
points that `gaussianTest` uses under an alternative. -/
def simulateSequentialTest : IO String := do
  let n := 20000
  let horizon := 1000
  let times := #[1, 2, 3, 5, 7, 10, 15, 20, 30, 50, 70, 100, 150, 200, 300, 500, 700, 1000]
  let safe ← (samples n (gaussianTestWithin 0.3 0.05 horizon)).runWith 1
  let repeated ← (samples n (repeatedTestWithin horizon)).runWith 2
  -- The number of data points that `gaussianTest` itself uses under an alternative.
  let stop ← (samples n
    (gaussianTest (m := VariatesIO) (V := Float) 0.5 0.5 (0.05 : Float))).runWith 3
  return object [("runs", toString n), ("n", list toString times),
    ("safe", list (fun t ↦ num (proportion (· ≤ t) safe)) times),
    ("repeated", list (fun t ↦ num (proportion (· ≤ t) repeated)) times),
    ("stop", histogram 0 80 40 (stop.map (·.toFloat))),
    ("meanStop", num (average (stop.map (·.toFloat))))]

/-- A long Metropolis–Hastings chain, and two short ones with different proposal variances. -/
def simulateMetropolisHastings : IO String := do
  let n := 200000
  let trace (v : Float) (seed : ℕ) : IO String := do
    let path ← (mhPath bimodal v 1000 0).runWith seed
    return list num path
  let path ← (mhPath bimodal 4 n 0).runWith 1
  return object [("steps", toString n), ("histogram", histogram (-7) 7 56 path),
    ("small", ← trace 0.05 2), ("large", ← trace 4 3)]

/-- The values released by `noisySum` on two neighboring data sets. -/
def simulateGaussianMechanism : IO String := do
  let n := 100000
  -- Two neighboring data sets, with sums `10` and `11`.
  let xs : List Float := List.replicate 10 1
  let one ← (samples n (noisySum (m := VariatesIO) (4 : Float) xs)).runWith 1
  let other ← (samples n (noisySum (m := VariatesIO) (4 : Float) (1 :: xs))).runWith 2
  return object [("runs", toString n), ("without", histogram 2 19 34 one),
    ("with", histogram 2 19 34 other)]

/-- The average regret of `epsGreedy` for two values of `ε`. -/
def simulateEpsilonGreedy : IO String := do
  let n := 500
  let gaps : Array Float := #[0, 0.2, 0.4, 0.6, 0.8]
  let rounds := (Array.range 11).map (· * 100)
  let regret (ε : Float) (seed : ℕ) : IO String := do
    let values ← rounds.mapIdxM fun i T ↦ do
      let runs ← (samples n (epsGreedy (m := VariatesIO) 5
        (fun i ↦ gaussian (1 - gaps[i]!) (1 : Float)) ε T)).runWith (seed + i)
      return average (runs.map fun pulls ↦
        (Array.range 5).foldl (fun r i ↦ r + gaps[i]! * (pulls i).toFloat) 0)
    return list num values
  return object [("runs", toString n), ("T", list toString rounds), ("sumGaps", "2"), ("K", "5"),
    ("low", ← regret 0.1 1000), ("high", ← regret 0.3 2000)]

/-- Run all the simulations and write their results for the website. -/
def main : IO Unit := do
  let file : System.FilePath := "website" / "static_files" / "simulations.js"
  let mut fields := []
  for (name, simulation) in [("fairCoin", simulateFairCoin), ("rejection", simulateRejection),
      ("ruin", simulateRuin), ("polar", simulatePolar), ("reservoir", simulateReservoir),
      ("sequentialTest", simulateSequentialTest),
      ("metropolisHastings", simulateMetropolisHastings),
      ("gaussianMechanism", simulateGaussianMechanism),
      ("epsilonGreedy", simulateEpsilonGreedy)] do
    let start ← IO.monoMsNow
    let value ← simulation
    IO.eprintln s!"{name}: {(← IO.monoMsNow) - start} ms"
    fields := fields ++ [(name, value)]
  IO.FS.writeFile file ("// Written by `lake exe simulate`. Do not edit.\nwindow.simulations = " ++
    object fields ++ ";\n")
  IO.eprintln s!"wrote {file}"
