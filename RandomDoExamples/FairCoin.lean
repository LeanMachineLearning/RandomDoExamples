/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDoExamples.ForRandomDo
public import RandomDoExamples.Rejection

/-!
# Von Neumann's fair coin

Von Neumann's trick draws a fair coin from a coin of unknown bias `p`: flip the biased coin twice,
until the two flips differ, and return the first one.

## Main definitions

* `fairCoin`: the program.

## Main statements

* `fairCoin_eq_bernoulli`: the output is a fair coin, for every bias `0 < p < 1`.
* `fairCoin_eq_zero`: for a coin that always gives the same result, the program never returns, and
  its measure is `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions
open scoped ENNReal

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R : Type}

-- ANCHOR: fairCoin
/-- Flip a coin of bias `p` twice, until the two flips differ, and return the first one. -/
def fairCoin [MeasurableSpaceLoop m] [HasBernoulli m R] (p : R) : m Bool := rdo
  repeat rdo
    let x ← bernoulli (m := m) p
    let y ← bernoulli (m := m) p
    if x != y then return x
-- ANCHOR_END: fairCoin

end Program

-- ANCHOR: readings
/-- With real numbers, in the monad `Measure`: for each bias, a measure on `Bool`. -/
noncomputable example : ℝ → Measure Bool := fairCoin (m := Measure)

/-- With floating-point numbers, in the monad `VariatesIO`: for each bias, a sampler. -/
example : Float → VariatesIO Bool := fairCoin (m := VariatesIO)
-- ANCHOR_END: readings

/-- The program returns the first of two flips, conditioned on the flips being different. -/
theorem fairCoin_eq_map_cond (p : ℝ) :
    fairCoin (m := Measure) p =
      (((bernoulli p : Measure Bool).prod (bernoulli p : Measure Bool))[|{x | x.1 != x.2}]).map
        Prod.fst := by
  by_cases hp : p ∈ unitInterval
  · have := HasBernoulli.isProbabilityMeasure hp
    unfold fairCoin
    dsimp only [mBind_def, mPure_def, Measure.mForIn_eq_loop]
    rw [Measure.bind_bind_eq_prod_bind _ _ .of_discrete,
      Measure.loop_reject _ (p := fun x : Bool × Bool ↦ (x.1 != x.2) = true)
        (h := fun x ↦ (some x.1, ())) .of_discrete (by fun_prop),
      Measure.bind_map (by fun_prop) (by fun_prop), ← Measure.bind_dirac_eq_map _ measurable_fst]
  · simp only [fairCoin, mBind_def, mPure_def, Measure.mForIn_eq_loop,
      HasBernoulli.bernoulli_measure_undef hp, Measure.bind_zero_left]
    rw [Measure.loop_eq measurable_const]
    simp [mBind_def, ProbabilityTheory.cond]


/-- The probability that the program returns `b`, before simplification. -/
private lemma fairCoin_singleton {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    fairCoin (m := Measure) p {b} =
      (2 * (ENNReal.ofReal p * ENNReal.ofReal (1 - p)))⁻¹ *
        (ENNReal.ofReal p * ENNReal.ofReal (1 - p)) := by
  have hA : {x : Bool × Bool | (x.1 != x.2) = true} = {(true, false)} ∪ {(false, true)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> simp
  have hAb : {x : Bool × Bool | (x.1 != x.2) = true} ∩ Prod.fst ⁻¹' {b} = {(b, !b)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases b <;> simp
  have hprod (x y : Bool) : ((bernoulli p : Measure Bool).prod (bernoulli p : Measure Bool))
      {(x, y)} = (bernoulli p : Measure Bool) {x} * (bernoulli p : Measure Bool) {y} := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [fairCoin_eq_map_cond, Measure.map_apply measurable_fst .of_discrete,
    cond_apply .of_discrete, hAb, hA, measure_union (by simp) .of_discrete]
  cases b <;>
    simp only [hprod, Bool.not_true, Bool.not_false, bernoulli_singleton_true h0 h1,
      bernoulli_singleton_false h0 h1, mul_comm (ENNReal.ofReal (1 - p)), two_mul]

-- ANCHOR: fairCoin_eq_bernoulli
/-- **Von Neumann's trick**: the output is a fair coin, whatever the bias of the coin flipped. -/
theorem fairCoin_eq_bernoulli {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    fairCoin (m := Measure) p = bernoulli (1 / 2 : ℝ) := by
-- ANCHOR_END: fairCoin_eq_bernoulli
  have hne : ENNReal.ofReal p * ENNReal.ofReal (1 - p) ≠ 0 := by simp [h0, h1]
  have hhalf : (2 * (ENNReal.ofReal p * ENNReal.ofReal (1 - p)))⁻¹ *
      (ENNReal.ofReal p * ENNReal.ofReal (1 - p)) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc, ENNReal.inv_mul_cancel hne (by finiteness)]
    simp [ENNReal.ofReal_inv_of_pos]
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [fairCoin_singleton h0.le h1.le, hhalf]
  cases b
  · rw [bernoulli_singleton_false (by norm_num) (by norm_num)]
    norm_num
  · rw [bernoulli_singleton_true (by norm_num) (by norm_num)]

-- ANCHOR: fairCoin_eq_zero
/-- A coin that always gives the same result: the program never returns, and its measure is `0`. -/
theorem fairCoin_eq_zero {p : ℝ} (hp : p = 0 ∨ p = 1) : fairCoin (m := Measure) p = 0 := by
-- ANCHOR_END: fairCoin_eq_zero
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [fairCoin_singleton (by grind) (by grind)]
  rcases hp with rfl | rfl <;> simp
