/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDo

/-!
# General lemmas used by the examples

These lemmas are about `Measure` and the distributions of `RandomDo`, rather than about an example.

## Main statements

* `MeasureTheory.Measure.bind_bind_eq_prod_bind`: two independent draws are a draw from the product
  measure.
* `lintegral_bernoulli`, `lintegral_uniformInterval`: integration against the distributions
  `bernoulli p` and `uniformInterval 0 n` on `Measure`.
* `measurable_meet`: a conjunction of expectation bounds is measurable.
* `wp_mPure`, `wp_ite_mPure`: the expectation bounds of the end of a round of a loop, in the goals
  that `vcgen` leaves.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal

/-- Two independent draws are a draw from the product measure. -/
theorem MeasureTheory.Measure.bind_bind_eq_prod_bind {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {g : α → β → Measure γ} (hg : Measurable fun z : α × β ↦ g z.1 z.2) :
    (μ.bind fun x ↦ ν.bind fun y ↦ g x y) = (μ.prod ν).bind fun z ↦ g z.1 z.2 := by
  refine Measure.ext_of_lintegral _ fun Q hQ ↦ ?_
  have h (x : α) : AEMeasurable (g x) ν := (hg.comp measurable_prodMk_left).aemeasurable
  have hg' : Measurable fun z : α × β ↦ ∫⁻ c, Q c ∂g z.1 z.2 :=
    (Measure.measurable_lintegral hQ).comp hg
  rw [Measure.lintegral_bind (Measurable.measurable_bind_left hg).aemeasurable hQ.aemeasurable,
    Measure.lintegral_bind hg.aemeasurable hQ.aemeasurable, lintegral_prod _ hg'.aemeasurable]
  simp_rw [Measure.lintegral_bind (h _) hQ.aemeasurable]

/-- Integration against `bernoulli p`, for a probability `p`. -/
theorem lintegral_bernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bernoulli p : Measure Bool) =
      ENNReal.ofReal p * f true + ENNReal.ofReal (1 - p) * f false := by
  rw [HasBernoulli.bernoulli_measure_def (p := p) ⟨h0, h1⟩, bernoulliMeasure_def,
    lintegral_add_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
  congr 2 <;> rw [ENNReal.ofReal] <;> congr 1 <;> ext <;> simp [h0, h1]

theorem bernoulli_singleton_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p : Measure Bool) {true} = ENNReal.ofReal p := by
  simp [← lintegral_indicator_one, lintegral_bernoulli h0 h1]

theorem bernoulli_singleton_false {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by
  simp [← lintegral_indicator_one, lintegral_bernoulli h0 h1]

/-- Integration against the uniform distribution on `{0, …, n - 1}`. -/
theorem lintegral_uniformInterval (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ i, f i ∂(uniformInterval 0 n : Measure ℕ) =
      (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range n, f i := by
  have hset : Set.Ico 0 n = (Finset.range n : Set ℕ) := by ext; simp
  change ∫⁻ i, f i ∂(Measure.count[|Set.Ico 0 n]) = _
  rw [ProbabilityTheory.cond, lintegral_smul_measure, hset, lintegral_finset,
    Measure.count_apply_finset]
  simp

section WP

variable {σ : Type*} [MeasurableSpace σ] {post : σ → ExpectationBounds}

/-- A conjunction of measurable expectation bounds is measurable. -/
@[fun_prop]
theorem measurable_meet {f g : σ → ExpectationBounds} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ Lean.Order.meet (f x) (g x) := by
  have h : (fun x ↦ Lean.Order.meet (f x) (g x)) =
      fun x ↦ between (min (f x).lb (g x).lb) (max (f x).ub (g x).ub) := by
    ext x <;> simp
  rw [h]
  fun_prop

theorem wp_mPure (a : σ) (hpost : Measurable post) (E : EStack⟨⟩) :
    wp (mPure a : Measure σ) post E = post a :=
  Measure.wp_dirac a hpost E

theorem wp_ite_mPure (c : Prop) [Decidable c] (a b : σ) (hpost : Measurable post) (E : EStack⟨⟩) :
    wp (if c then mPure a else mPure b : Measure σ) post E = if c then post a else post b := by
  split_ifs <;> exact wp_mPure _ hpost E

end WP
