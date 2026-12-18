import VersoBlog

open Verso Genre Blog
open Verso.Code.External

set_option verso.exampleProject ".."
set_option verso.exampleModule "RandomDoExamples.Rejection"

#doc (Page) "Rejection sampling" =>

Rejection sampling draws repeatedly from the same distribution and keeps the first value that satisfies a condition. If each draw has a positive chance of being accepted, this gives a sample from the conditional distribution.

# The program

```anchor rejection
/-- Draw from `draw` until `accept` holds, and return the accepted value. -/
def rejection [MeasurableSpaceLoop m] [Inhabited α] (draw : m α) (accept : α → Bool) : m α := rdo
  repeat rdo
    let x ← draw
    if accept x then return x
```

Here `m` is any monad that can draw and loop, and `draw` is itself a program. The `repeat` loop has no fixed limit on the number of draws. It exits through `return`.

# Simulation

::::html figure (class := "chart") («data-chart» := "rejection")
:::html figcaption
100,000 runs with floating-point numbers. The program draws from a standard Gaussian until the value is larger than 1.
:::
::::

# What is proved

:::htmlDiv (class := "theorem")
```anchorTerm rejection_eq_cond
theorem rejection_eq_cond {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)
    [IsProbabilityMeasure μ] {accept : α → Bool} (h : Measurable accept)
    (hp : 0 < μ {x | accept x}) :
    rejection μ accept = μ[|{x | accept x}]
```
:::

Let $`A` be the set of accepted values. The hypothesis `hp` says that $`\mu(A) > 0`. The conclusion says that for every measurable set $`B`, the probability of returning a value in $`B` is $`\mu(B \mid A) = \mu(A \cap B) / \mu(A)`.

# How the proof goes

Fix $`B` and write $`c = \mu(B \mid A)`. After a rejection we start over, so we propose the same probability $`c` at the start of every round. This is our loop invariant.

A draw in $`A \cap B` succeeds immediately. A draw in $`A` outside $`B` ends the loop without contributing to the probability we want. A draw outside $`A` gives us another try. These cases preserve the invariant because

$$`\mu(A \cap B) + \mu(A^c)\,c = \mu(A)\,c + \mu(A^c)\,c = c.`

In Lean, `B.indicator 1 x` is one when the returned value `x` belongs to `B` and zero otherwise. Its expectation is the probability we want. Click on `vcgen` to see the proof obligations.

```anchor rejection_vcgen
  let A := {x | accept x}
  have hA : MeasurableSet A := h (measurableSet_singleton true)
  refine Measure.eq_of_forall_triple_indicator fun B hB ↦ ?_
  vcgen [rejection, Spec.mBind_earlyReturn, Measure.mForIn_loop_spec_of_geometric] invariants
  -- Before each draw, the probability of eventually returning a value in `B` is `μ[B | A]`.
  -- Once we return `x`, this probability is `1` if `x ∈ B` and `0` otherwise.
  · WhileInvariant.withEarlyReturn (fun _ ↦ exactly μ[B | A]) (fun x ↦ exactly (B.indicator 1 x))
  -- Use the probability of rejection as an upper bound on the chance of another round.
  · { bound := μ Aᶜ }
```

# Feature: unbounded loops

:::::html div (id := "feature")
The second entry under `invariants` gives the geometric loop rule a bound on the chance of another round. Here we use the probability of rejection, $`q = \mu(A^c)`. Since $`\mu(A) > 0`, we have $`q < 1`. The probability of still waiting after $`n` draws is $`q^n`, which tends to zero.

A program in `Measure` can have total mass less than one. Here the conditional distribution has mass one because $`\mu(A) > 0`. The distribution theorem therefore gives us almost sure termination in two lines.

```anchor isProbabilityMeasure_rejection
/-- If a draw has a positive chance of being accepted, the loop returns with probability one. -/
theorem isProbabilityMeasure_rejection {α : Type} [MeasurableSpace α] [Inhabited α]
    {μ : Measure α} [IsProbabilityMeasure μ] {accept : α → Bool} (h : Measurable accept)
    (hp : 0 < μ {x | accept x}) : IsProbabilityMeasure (rejection μ accept) := by
  rw [rejection_eq_cond μ h hp]
  exact cond_isProbabilityMeasure hp.ne'
```
:::::

::::htmlDiv (class := "pager")
[Source](https://github.com/LeanMachineLearning/RandomDoExamples/blob/main/RandomDoExamples/Rejection.lean)

[Next: Von Neumann’s fair coin](fair-coin/)
::::
