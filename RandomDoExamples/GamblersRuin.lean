/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# Gambler's ruin

A gambler starts with `a` coins, and wins or loses one coin at each round, with probability `p` to
win. The program plays until the gambler is ruined, and returns the number of rounds. It may play
forever: the mass of its measure is the probability of ruin.

## Main definitions

* `ruin`: the program.

## Main statements

* `ruin_apply_univ`: the probability of ruin is `min 1 (((1 - p) / p) ^ a)`.
* `isProbabilityMeasure_ruin`: for `0 < p ≤ 1 / 2`, the gambler is ruined with probability `1`.
* `GamblersRuin.ruin_spec`: an upper bound, for every `p`, proved with the tactic `vcgen`.

## Implementation notes

The tactic `vcgen` is experimental in Lean, hence the option `experimental.vcgen`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions Filter Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal Topology

set_option experimental.vcgen true

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R : Type}

-- ANCHOR: ruin
/-- Start with `a` coins and play until none is left, winning a coin with probability `p` and losing
one otherwise. Return the number of rounds played. -/
def ruin [MeasurableSpaceLoop m] [HasBernoulli m R] (p : R) (a : ℕ) : m ℕ := rdo
  let mut coins := a
  let mut rounds := 0
  while coins ≠ 0 rdo
    let win ← bernoulli (m := m) p
    coins := if win then coins + 1 else coins - 1
    rounds := rounds + 1
  return rounds
-- ANCHOR_END: ruin

end Program

-- ANCHOR: ruin_apply_univ_le_one
/-- The program returns with probability at most `1`, whether or not its loop ends. -/
lemma ruin_apply_univ_le_one (p : ℝ) (a : ℕ) : ruin (m := Measure) p a Set.univ ≤ 1 := by
  rdo_subprob
-- ANCHOR_END: ruin_apply_univ_le_one

namespace GamblersRuin

/-- The body of the loop: one round, from the state `(coins, rounds)`. -/
noncomputable def playRound (p : ℝ) (s : ℕ × ℕ) : Measure (ForInStep (ℕ × ℕ)) :=
  if s.1 ≠ 0 then
    (bernoulli p : Measure Bool).bind fun win ↦
      Measure.dirac (.yield (if win then s.1 + 1 else s.1 - 1, s.2 + 1))
  else Measure.dirac (.done s)

lemma measurable_playRound (p : ℝ) : Measurable (playRound p) := .of_discrete

lemma measurable_forInStep (g : ForInStep (ℕ × ℕ) → ℝ≥0∞) : Measurable g :=
  measurable_fun_forInStep .of_discrete .of_discrete

lemma lintegral_playRound_zero (p : ℝ) (t : ℕ) (g : ForInStep (ℕ × ℕ) → ℝ≥0∞) :
    ∫⁻ s, g s ∂playRound p (0, t) = g (.done (0, t)) := by
  simp [playRound, lintegral_dirac' _ (measurable_forInStep g)]

/-- Integration along one round, for a gambler who is not ruined. -/
lemma lintegral_playRound_succ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n t : ℕ)
    (g : ForInStep (ℕ × ℕ) → ℝ≥0∞) :
    ∫⁻ s, g s ∂playRound p (n + 1, t) = ENNReal.ofReal p * g (.yield (n + 2, t + 1)) +
      ENNReal.ofReal (1 - p) * g (.yield (n, t + 1)) := by
  have hg := measurable_forInStep g
  simp only [playRound, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, ite_true]
  rw [Measure.lintegral_bind (Measurable.of_discrete).aemeasurable hg.aemeasurable,
    lintegral_bernoulli h0 h1]
  simp [lintegral_dirac' _ hg]

/-- The probability of ruin from the state `s`. -/
noncomputable def prob (p : ℝ) (s : ℕ × ℕ) : ℝ≥0∞ := Measure.loop (playRound p) s Set.univ

lemma ruin_univ_eq_prob (p : ℝ) (a : ℕ) : ruin (m := Measure) p a Set.univ = prob p (a, 0) := by
  unfold ruin
  dsimp only [mBind_def, mPure_def, Measure.mForIn_eq_loop]
  rw [Measure.bind_dirac_eq_map _ (by fun_prop), Measure.map_apply (by fun_prop) .univ]
  rfl

lemma prob_eq_lintegral (p : ℝ) (s : ℕ × ℕ) :
    prob p s = ∫⁻ t, ForInStep.elim 1 (prob p) t ∂playRound p s := by
  have h := Measure.lintegral_loop (measurable_playRound p) s (Q := 1) measurable_one
  simp only [Pi.one_apply, lintegral_one] at h
  exact h

lemma prob_zero (p : ℝ) (t : ℕ) : prob p (0, t) = 1 := by
  rw [prob_eq_lintegral, lintegral_playRound_zero]
  simp

/-- The probability of ruin does not depend on the number of rounds already played. -/
lemma prob_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n t : ℕ) : prob p (n, t) = prob p (n, 0) := by
  have h (k n t : ℕ) : Measure.loopExit (playRound p) k (n, t) Set.univ =
      Measure.loopExit (playRound p) k (n, 0) Set.univ := by
    simp_rw [← lintegral_one]
    induction k generalizing n t with
    | zero =>
      simp_rw [Measure.lintegral_loopExit_zero _ _ measurable_const]
      cases n <;> simp [lintegral_playRound_zero, lintegral_playRound_succ h0 h1]
    | succ k ih =>
      simp_rw [Measure.lintegral_loopExit_succ (measurable_playRound p) _ _ measurable_const]
      cases n with
      | zero => simp [lintegral_playRound_zero]
      | succ n =>
        simp only [lintegral_playRound_succ h0 h1, ForInStep.elim_yield]
        rw [ih (n + 2) (t + 1), ih n (t + 1), ih (n + 2) (0 + 1), ih n (0 + 1)]
  simp only [prob, Measure.loop, Measure.sum_apply _ .univ, h _ n t]

/-- Conditioning on the first round. -/
lemma prob_succ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    prob p (n + 1, 0) = ENNReal.ofReal p * prob p (n + 2, 0) +
      ENNReal.ofReal (1 - p) * prob p (n, 0) := by
  rw [prob_eq_lintegral, lintegral_playRound_succ h0 h1]
  simp [prob_eq h0 h1 _ 1]

-- ANCHOR: ruin_spec
/-- The probability of ruin is at most `((1 - p) / p) ^ a`. The invariant of the loop is this bound,
for the current number of coins. -/
lemma ruin_spec {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (a : ℕ) :
    ⦃ atMost (ENNReal.ofReal (((1 - p) / p) ^ a)) ⦄ ruin (m := Measure) p a
      ⦃ fun _ ↦ exactly 1 ⦄ := by
  unfold ruin
  vcgen invariants
  · fun ruined (coins, _) ↦ atMost (if ruined then 1 else ENNReal.ofReal (((1 - p) / p) ^ coins))
-- ANCHOR_END: ruin_spec
  case vc6 => simp
  case vc7 coins _ hcoins =>
    -- The invariant is constant on average in a round.
    simp (disch := exact measurable_fun_forInStep (by fun_prop) (by fun_prop)) only
      [binderNameHint, wp_mPure, lintegral_bernoulli h0.le h1]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hcoins
    have hr : 0 ≤ (1 - p) / p := div_nonneg (by linarith) h0.le
    simp only [ub_atMost, ite_true, Bool.false_eq_true, ite_false, Nat.succ_eq_add_one,
      Nat.add_sub_cancel]
    rw [← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by positivity))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [pow_succ]
    field_simp
    ring
  case vc10 hn => simp_all
  all_goals first
    | simp; done
    | fun_prop

lemma prob_le {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (n : ℕ) :
    prob p (n, 0) ≤ ENNReal.ofReal (((1 - p) / p) ^ n) := by
  simpa [ruin_univ_eq_prob] using ruin_spec h0 h1 n

/-- The bounded solutions of the recursion of `prob_succ`, with value `1` at `0`. -/
private lemma eq_one_sub_geom_sum {h : ℕ → ℝ} {p : ℝ} (h0 : 0 < p) (hz : h 0 = 1)
    (hs : ∀ n, h (n + 1) = p * h (n + 2) + (1 - p) * h n) (n : ℕ) :
    h n = 1 - (1 - h 1) * ∑ i ∈ Finset.range n, ((1 - p) / p) ^ i := by
  have hdiff (n : ℕ) : h n - h (n + 1) = (1 - h 1) * ((1 - p) / p) ^ n := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← ih]
      field_simp
      linarith [hs n]
  induction n with
  | zero => simp [hz]
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← hdiff]; linarith

end GamblersRuin

open GamblersRuin

-- ANCHOR: ruin_apply_univ
/-- **Gambler's ruin**: the program returns with probability `min 1 (((1 - p) / p) ^ a)`. -/
theorem ruin_apply_univ {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (a : ℕ) :
    ruin (m := Measure) p a Set.univ = ENNReal.ofReal (min 1 (((1 - p) / p) ^ a)) := by
-- ANCHOR_END: ruin_apply_univ
  set r := (1 - p) / p with hr_def
  have hr : 0 ≤ r := div_nonneg (by linarith) h0.le
  have hle_one (n : ℕ) : prob p (n, 0) ≤ 1 := by
    rw [← ruin_univ_eq_prob]
    exact ruin_apply_univ_le_one p n
  have htop (n : ℕ) : prob p (n, 0) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one n)
  -- The probability of ruin `h n` from `n` coins, as a real number, and its recursion.
  let h (n : ℕ) : ℝ := (prob p (n, 0)).toReal
  have hh0 (n : ℕ) : 0 ≤ h n := ENNReal.toReal_nonneg
  have hh1 (n : ℕ) : h n ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [hle_one])
  have hgeom := eq_one_sub_geom_sum (h := h) h0 (by simp [h, prob_zero]) fun n ↦ by
    simp only [h]
    rw [prob_succ h0.le h1, ENNReal.toReal_add (by finiteness [htop (n + 2)])
      (by finiteness [htop n]), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (by linarith)]
  rw [← hr_def] at hgeom
  suffices h a = min 1 (r ^ a) by
    rw [ruin_univ_eq_prob, ← this, ENNReal.ofReal_toReal (htop a)]
  rcases lt_or_ge r 1 with hr1 | hr1
  · -- For `r < 1`, `h n ≤ r ^ n` tends to `0`, which gives `h 1 = r`.
    have hlim : Tendsto h atTop (𝓝 0) := by
      refine squeeze_zero hh0 (fun n ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1)
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (prob_le h0 h1 n)
    have hlim' : Tendsto h atTop (𝓝 (1 - (1 - h 1) * (1 - r)⁻¹)) :=
      (((hasSum_geometric_of_lt_one hr hr1).tendsto_sum_nat.const_mul _).const_sub _).congr
        fun n ↦ (hgeom n).symm
    have h1r : 1 - h 1 = 1 - r := by
      have := tendsto_nhds_unique hlim hlim'
      have hne : 1 - r ≠ 0 := by linarith
      field_simp at this
      linarith
    rw [hgeom, h1r, mul_neg_geom_sum, min_eq_right (pow_le_one₀ hr hr1.le)]
    ring
  · -- For `1 ≤ r`, the sum is at least `n`, so `0 ≤ h n` for all `n` gives `h 1 = 1`.
    have hsum (n : ℕ) : (n : ℝ) ≤ ∑ i ∈ Finset.range n, r ^ i := by
      simpa using Finset.card_nsmul_le_sum (Finset.range n) (r ^ ·) 1 fun i _ ↦ one_le_pow₀ hr1
    have h11 : h 1 = 1 := by
      refine le_antisymm (hh1 1) (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - h 1))
      have hpos : 0 < 1 - h 1 := by linarith
      rw [div_lt_iff₀ hpos] at hn
      have := hgeom n
      nlinarith [hh0 n, hsum n]
    rw [hgeom, h11, min_eq_left (one_le_pow₀ hr1)]
    ring

-- ANCHOR: isProbabilityMeasure_ruin
/-- If the game is not favourable, the gambler is ruined almost surely: the loop terminates. -/
theorem isProbabilityMeasure_ruin {p : ℝ} (h0 : 0 < p) (hp : p ≤ 1 / 2) (a : ℕ) :
    IsProbabilityMeasure (ruin (m := Measure) p a) := by
-- ANCHOR_END: isProbabilityMeasure_ruin
  refine ⟨?_⟩
  rw [ruin_apply_univ h0 (by linarith), min_eq_left (one_le_pow₀ ?_), ENNReal.ofReal_one]
  rw [one_le_div h0]
  linarith
