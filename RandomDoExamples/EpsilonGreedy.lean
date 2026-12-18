/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# The ε-greedy bandit algorithm

At each round, the algorithm pulls an arm chosen uniformly with probability `ε`, and the arm with
the best empirical mean otherwise. With a constant `ε` it never stops exploring: it pulls each arm a
linear number of times, so its regret is linear.

## Main definitions

* `greedyArm`: the arm with the best empirical mean.
* `epsGreedy`: the program, which returns the number of pulls of each arm.

## Main statements

* `epsGreedy_spec`: the specification behind the next statement, proved with the tactic `vcgen` from
  the invariant of the loop.
* `le_lintegral_epsGreedy`: each arm is pulled at least `T * ε / K` times on average.
* `le_lintegral_regret_epsGreedy`: the expected regret is at least `T * ε / K * ∑ i, Δ i`.
* `isProbabilityMeasure_epsGreedy`: the program returns with probability `1`.

## Implementation notes

The tactic `vcgen` is experimental in Lean, hence the option `experimental.vcgen`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal

set_option experimental.vcgen true

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R : Type}
  [ScalarArith R] [LT R] [DecidableLT R]

-- ANCHOR: greedyArm
/-- The first arm, among the arms `0, …, K - 1`, whose value is the largest. -/
def greedyArm : ℕ → (ℕ → R) → ℕ
  | 0, _ => 0
  | k + 1, value =>
    let best := greedyArm k value
    if value best < value k then k else best
-- ANCHOR_END: greedyArm

-- ANCHOR: epsGreedy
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
-- ANCHOR_END: epsGreedy

end Program

namespace EpsilonGreedy

@[fun_prop]
lemma measurable_greedyArm (K : ℕ) : Measurable (greedyArm (R := ℝ) K) := by
  induction K with
  | zero => exact measurable_const
  | succ k ih =>
    have h : Measurable fun value : ℕ → ℝ ↦ value (greedyArm k value) :=
      measurable_bind_of_countable (F := fun i value ↦ value i) (fun i ↦ measurable_pi_apply i) ih
    exact .ite (measurableSet_lt h (by fun_prop)) measurable_const ih

@[fun_prop]
lemma measurable_update_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} {x : α → β} (hf : Measurable f) (hx : Measurable x) (i : ℕ) :
    Measurable fun a ↦ Function.update (f a) i (x a) :=
  measurable_update'.comp (hf.prodMk hx)

/-- The end of a round, once the arm is chosen: draw its reward and update the state
`(pulls, mean)`. -/
noncomputable def pull (reward : ℕ → Measure ℝ) (s : (ℕ → ℕ) × (ℕ → ℝ)) (arm : ℕ) :
    Measure (ForInStep ((ℕ → ℕ) × (ℕ → ℝ))) := rdo
  let x ← reward arm
  let n := s.1 arm + 1
  let average := s.2 arm + (x - s.2 arm) / n
  mPure (.yield (Function.update s.1 arm n, Function.update s.2 arm average))

/-- One round of the program, from the state `(pulls, mean)`. -/
noncomputable def playRound (K : ℕ) (reward : ℕ → Measure ℝ) (ε : ℝ) (s : (ℕ → ℕ) × (ℕ → ℝ)) :
    Measure (ForInStep ((ℕ → ℕ) × (ℕ → ℝ))) := rdo
  let explore ← bernoulli (m := Measure) ε
  let arm ← if explore then uniformInterval (m := Measure) 0 K else mPure (greedyArm K s.2)
  pull reward s arm

variable {K : ℕ} {reward : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (reward i)] {ε : ℝ}

@[fun_prop]
lemma measurable_pull : Measurable fun p : ((ℕ → ℕ) × (ℕ → ℝ)) × ℕ ↦ pull reward p.1 p.2 := by
  refine measurable_from_prod_countable_left fun arm ↦ ?_
  unfold pull
  rdo_measurable

lemma measurable_playRound : Measurable (playRound K reward ε) := by
  unfold playRound
  rdo_measurable

omit [∀ i, IsProbabilityMeasure (reward i)] in
lemma playRound_eq_bind (s : (ℕ → ℕ) × (ℕ → ℝ)) :
    playRound K reward ε s = (bernoulli ε : Measure Bool).bind fun explore ↦
      if explore then (uniformInterval 0 K : Measure ℕ).bind (pull reward s)
        else (Measure.dirac (greedyArm K s.2)).bind (pull reward s) := rfl

variable {i : ℕ} {c : ℝ≥0∞} {s : (ℕ → ℕ) × (ℕ → ℝ)}
  {g : ForInStep ((ℕ → ℕ) × (ℕ → ℝ)) → ℝ≥0∞}

lemma le_lintegral_pull (hg : Measurable g) (hgc : ∀ s', s'.1 i + c ≤ g (.yield s')) (arm : ℕ) :
    s.1 i + c + (if arm = i then 1 else 0) ≤ ∫⁻ t, g t ∂pull reward s arm := by
  simp only [pull, mBind_def, mPure_def]
  rw [Measure.lintegral_bind (by fun_prop) hg.aemeasurable]
  simp_rw [lintegral_dirac' _ hg]
  calc _ = ∫⁻ _, (s.1 i + c + (if arm = i then 1 else 0)) ∂reward arm := by simp
    _ ≤ _ := lintegral_mono fun x ↦ (le_of_eq ?_).trans (hgc _)
  rcases eq_or_ne arm i with rfl | h
  · simp only [Function.update_self, ite_true]
    push_cast
    ring
  · simp [h, Function.update_of_ne h.symm]

/-- Exploration: a uniform arm is `i` with probability `1 / K`. -/
lemma le_lintegral_explore (hi : i < K) (hg : Measurable g)
    (hgc : ∀ s', s'.1 i + c ≤ g (.yield s')) :
    s.1 i + c + (K : ℝ≥0∞)⁻¹ ≤
      ∫⁻ t, g t ∂(uniformInterval 0 K : Measure ℕ).bind (pull reward s) := by
  have hK : (K : ℝ≥0∞) ≠ 0 := by simp; lia
  rw [Measure.lintegral_bind (Measurable.of_discrete).aemeasurable hg.aemeasurable,
    lintegral_uniformInterval]
  calc _ = (K : ℝ≥0∞)⁻¹ * ∑ arm ∈ Finset.range K, (s.1 i + c + (if arm = i then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hi),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, ← mul_assoc,
          ENNReal.inv_mul_cancel hK (by simp), one_mul, mul_one]
    _ ≤ _ := by gcongr with arm; exact le_lintegral_pull hg hgc arm

omit [∀ i, IsProbabilityMeasure (reward i)] in
lemma lintegral_playRound (hg : Measurable g) :
    ∫⁻ t, g t ∂playRound K reward ε s = ∫⁻ explore, ∫⁻ t, g t ∂(if explore then
      (uniformInterval 0 K : Measure ℕ).bind (pull reward s)
        else (Measure.dirac (greedyArm K s.2)).bind (pull reward s))
          ∂(bernoulli ε : Measure Bool) := by
  rw [playRound_eq_bind, Measure.lintegral_bind (Measurable.of_discrete).aemeasurable
    hg.aemeasurable]

/-- One round pulls each arm with probability at least `ε / K`. -/
lemma le_lintegral_playRound (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hi : i < K) (hg : Measurable g)
    (hgc : ∀ s', s'.1 i + c ≤ g (.yield s')) :
    s.1 i + c + ENNReal.ofReal (ε / K) ≤ ∫⁻ t, g t ∂playRound K reward ε s := by
  rw [playRound_eq_bind, Measure.lintegral_bind (Measurable.of_discrete).aemeasurable
    hg.aemeasurable, lintegral_bernoulli h0 h1]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [Measure.dirac_bind .of_discrete]
  calc _ = ENNReal.ofReal ε * (s.1 i + c + (K : ℝ≥0∞)⁻¹) +
        ENNReal.ofReal (1 - ε) * (s.1 i + c) := by
        have h : ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) = 1 := by
          rw [← ENNReal.ofReal_add h0 (by linarith)]
          simp
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (by lia : 0 < K)), ENNReal.ofReal_natCast,
          div_eq_mul_inv]
        calc _ = (ENNReal.ofReal ε + ENNReal.ofReal (1 - ε)) * (s.1 i + c) +
              ENNReal.ofReal ε * (K : ℝ≥0∞)⁻¹ := by rw [h, one_mul]
          _ = _ := by ring
    _ ≤ _ := by
        gcongr
        · exact le_lintegral_explore hi hg hgc
        · exact le_self_add.trans (le_lintegral_pull hg hgc _)

end EpsilonGreedy

open EpsilonGreedy

-- ANCHOR: epsGreedy_spec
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
-- ANCHOR_END: epsGreedy_spec
  case vc1 => simp [pulls]
  case vc4 => exact measurable_playRound
  case vc6 _ _ rest _ pulls mean =>
    -- One round pulls the arm `i` with probability at least `ε / K`.
    simp only [binderNameHint, Measure.lb_wp]
    refine (le_of_eq ?_).trans ((le_lintegral_playRound (reward := reward) (s := (pulls, mean))
      (c := rest.length * ENNReal.ofReal (ε / K)) h0 h1 hi ?_ fun s' ↦ ?_).trans_eq
        (lintegral_playRound ?_))
    · push_cast [List.length_cons]
      ring
    · exact measurable_fun_forInStep (by fun_prop) (by fun_prop)
    · exact le_rfl
    · exact measurable_fun_forInStep (by fun_prop) (by fun_prop)
  all_goals first
    | simp; done
    | fun_prop
    | exact measurable_fun_forInStep (by fun_prop) (by fun_prop)

-- ANCHOR: le_lintegral_epsGreedy
/-- **Linear exploration**: whatever the rewards, each arm is pulled at least `T * ε / K` times on
average in `T` rounds. -/
theorem le_lintegral_epsGreedy {K : ℕ} (reward : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (reward i)] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (T : ℕ) {i : ℕ}
    (hi : i < K) :
    T * ENNReal.ofReal (ε / K) ≤ ∫⁻ pulls, pulls i ∂epsGreedy (m := Measure) K reward ε T := by
-- ANCHOR_END: le_lintegral_epsGreedy
  simpa using epsGreedy_spec reward h0 h1 T hi

-- ANCHOR: le_lintegral_regret_epsGreedy
/-- **Linear regret**: if pulling the arm `i` costs `Δ i`, the expected regret of `T` rounds is at
least `T * (ε / K) * ∑ i, Δ i`. -/
theorem le_lintegral_regret_epsGreedy {K : ℕ} (reward : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (reward i)] {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (T : ℕ)
    (Δ : ℕ → ℝ≥0∞) :
    T * ENNReal.ofReal (ε / K) * ∑ i ∈ Finset.range K, Δ i ≤
      ∫⁻ pulls, ∑ i ∈ Finset.range K, Δ i * pulls i ∂epsGreedy (m := Measure) K reward ε T := by
-- ANCHOR_END: le_lintegral_regret_epsGreedy
  rw [lintegral_finsetSum _ (by fun_prop), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]
  gcongr
  exact le_lintegral_epsGreedy reward h0 h1 T (Finset.mem_range.1 hi)

namespace EpsilonGreedy

/-- The two tables of the program, updated at a random arm, depend measurably on the randomness. -/
lemma measurable_updateTables {α : Type*} [MeasurableSpace α] {pulls : α → ℕ → ℕ}
    {mean : α → ℕ → ℝ} {arm : α → ℕ} {x : α → ℝ} (hp : Measurable pulls) (hm : Measurable mean)
    (ha : Measurable arm) (hx : Measurable x) :
    Measurable fun a ↦ ForInStep.yield
      (Function.update (pulls a) (arm a) (pulls a (arm a) + 1),
        Function.update (mean a) (arm a)
          (mean a (arm a) + (x a - mean a (arm a)) / ((pulls a (arm a) + 1 : ℕ) : ℝ))) :=
  measurable_bind_of_countable (F := fun i a ↦ ForInStep.yield
    (Function.update (pulls a) i (pulls a i + 1),
      Function.update (mean a) i (mean a i + (x a - mean a i) / ((pulls a i + 1 : ℕ) : ℝ))))
    (fun i ↦ by fun_prop) ha

end EpsilonGreedy

-- ANCHOR: isProbabilityMeasure_epsGreedy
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
-- ANCHOR_END: isProbabilityMeasure_epsGreedy
