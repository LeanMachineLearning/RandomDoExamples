/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, David Ledvinka
-/
module

public import RandomDo

/-!
# General lemmas used by the examples

This file collects lemmas about distributions and `vcgen` rules shared by the examples.

## Main statements

* `MeasureTheory.Measure.bind_bind_eq_prod_bind`: two independent draws are a draw from the product
  measure.
* `lintegral_bernoulli`, `lintegral_uniformInterval`: integration against the distributions
  `bernoulli p` and `uniformInterval 0 n` on `Measure`.
* `measurable_meet`: a conjunction of expectation bounds is measurable.
* `MeasureTheory.WP.Spec.mBind_ite_mPure`: a `vcgen` rule for a draw followed by an `if` whose
  branches both return pure values.
* `MeasureTheory.Measure.eq_of_forall_triple_indicator`: prove equality of measures by verifying
  a triple for each measurable set.
* `MeasureTheory.Measure.mForIn_loop_spec_of_geometric`: a loop rule for `vcgen` when the chance
  of continuing is bounded away from one.
* `MeasureTheory.Measure.loop_reject`: the law of a loop that transforms the first accepted draw.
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

namespace MeasureTheory.WP

open Lean.Order

-- At the head of a goal, `vcgen` splits the meet and introduces each branch's hypothesis.
-- Under an integral, we can simplify the same expression to an `if`.
@[vcgen_simp]
theorem meet_iInf_eq_ite {Pred : Type*} [Lean.Order.CompleteLattice Pred]
    (p : Prop) [Decidable p] (x y : Pred) :
    meet (Lean.Order.iInf (fun _ : p ↦ x)) (Lean.Order.iInf (fun _ : ¬p ↦ y)) =
      if p then x else y := by
  apply PartialOrder.rel_antisymm
  · split_ifs with h
    · exact PartialOrder.rel_trans (meet_le_left _ _) (iInf_le _ h)
    · exact PartialOrder.rel_trans (meet_le_right _ _) (iInf_le _ h)
  · apply le_meet
    · exact le_iInf _ _ fun h ↦ by rw [ite_eq_left h]
    · exact le_iInf _ _ fun h ↦ by rw [ite_eq_right h]

universe u v w w'

/-- If both branches return a pure value, pass the postcondition for each branch directly to
the first action. This takes priority over `Spec.mBind` so that a draw from a measure leaves
an integral of the postcondition. -/
@[spec high]
theorem Spec.mBind_ite_mPure {m : (α : Type u) → [MeasurableSpace α] → Type v}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    {Pred : Type w} {EPred : Type w'} [Assertion Pred] [MeasurableSpace Pred] [Assertion EPred]
    [WPMeasurableSpaceMonad m Pred EPred] {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (x : m α) (p : α → Prop) [∀ a, Decidable (p a)] (f g : α → β)
    {post : β → Pred} {E : EPred}
    (hf : Measurable (fun a ↦
      if p a then (MeasureTheory.mPure (f a) : m β) else MeasureTheory.mPure (g a)))
    (hpost : Measurable post) :
    Triple (x >>=ₘ fun a ↦ if p a then MeasureTheory.mPure (f a) else MeasureTheory.mPure (g a))
      (wp x (fun a ↦ meet (Lean.Order.iInf (fun _ : p a ↦ post (f a)))
        (Lean.Order.iInf (fun _ : ¬p a ↦ post (g a)))) E) post E := by
  refine Triple.mBind _ _ _ (Triple.intro PartialOrder.rel_refl) ?_ hf hpost
  intro a
  rw [meet_iInf_eq_ite]
  split_ifs <;> exact Triple.mPure _ PartialOrder.rel_refl hpost

namespace ExpectationBounds

variable (p : Prop) [Decidable p] (s t : ExpectationBounds)

@[vcgen_simp] theorem lb_ite : (if p then s else t).lb = if p then s.lb else t.lb :=
  apply_ite _ _ _ _

@[vcgen_simp] theorem ub_ite : (if p then s else t).ub = if p then s.ub else t.ub :=
  apply_ite _ _ _ _

end ExpectationBounds

attribute [vcgen_simp] ForInStep.elim_done ForInStep.elim_yield Pi.zero_apply Pi.one_apply

-- A loop with an early return and no mutable variables carries only the optional return value.
-- Specialize `forall_const` so `vcgen` needn't prove that the loop state is nonempty.
@[scoped vcgen_simp]
theorem forall_const_earlyReturn {α : Type*} {p : Prop} : (∀ _ : Option α × Unit, p) ↔ p :=
  forall_const _

end MeasureTheory.WP

namespace MeasureTheory.Measure

open Filter
open scoped NNReal Topology

variable {α : Type*} [MeasurableSpace α]

theorem eq_of_forall_triple_indicator {μ ν : Measure α}
    (h : ∀ B : Set α, MeasurableSet B →
      ⦃ exactly (ν B) ⦄ μ ⦃ fun x ↦ exactly (B.indicator 1 x) ⦄) : μ = ν := by
  ext B hB
  simpa [hB, eq_comm] using h B hB

variable {f : α → Measure (ForInStep α)} {q : ℝ≥0∞}

theorem loopContinue_apply_univ_le_pow (hf : Measurable f)
    (hcontinue : ∀ a, ∫⁻ t, ForInStep.elim 0 1 t ∂f a ≤ q) (n : ℕ) (b : α) :
    loopContinue f n b Set.univ ≤ q ^ n := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [loopContinue_succ_apply_univ hf]
    calc
      _ ≤ ∫⁻ t, q ^ n * ForInStep.elim 0 1 t ∂f b :=
        lintegral_mono fun t ↦ by cases t <;> simp [ih]
      _ = q ^ n * ∫⁻ t, ForInStep.elim 0 1 t ∂f b :=
        lintegral_const_mul _ (by fun_prop)
      _ ≤ q ^ n * q := mul_le_mul' le_rfl (hcontinue b)
      _ = q ^ (n + 1) := (pow_succ _ _).symm

theorem tendsto_loopContinue_of_continue_le (hf : Measurable f) (hq : q < 1)
    (hcontinue : ∀ a, ∫⁻ t, ForInStep.elim 0 1 t ∂f a ≤ q) (b : α) :
    Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (fun _ ↦ bot_le)
    (fun n ↦ loopContinue_apply_univ_le_pow hf hcontinue n b)

/-- Supply a `ContinuationBound` after the loop invariant in the `invariants` clause of `vcgen`
when using `mForIn_loop_spec_of_geometric`. -/
@[spec_invariant_type]
structure ContinuationBound where
  /-- An upper bound on the probability of another round, valid from every loop state. -/
  bound : ℝ≥0∞

/-- If the probability of another round is at most `q < 1` from every state, the probability
of still running after `n` rounds is at most `q ^ n`. For a bounded lower invariant this
discharges the convergence condition in the loop rule. -/
theorem mForIn_loop_spec_of_geometric (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α))
    (inv : WhileInvariant α ExpectationBounds) (q : ContinuationBound)
    (E : EStack⟨⟩) (hq : q.bound < 1) (hf : Measurable (f ())) (hpost : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (hcontinue : ∀ a, ⦃ atMost q.bound ⦄ f () a
      ⦃ fun t ↦ exactly (ForInStep.elim 0 1 t); E ⦄)
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ := by
  refine mForIn_loop_spec_of_bounded l b f inv E hf hpost hbound ?_ step
  apply tendsto_loopContinue_of_continue_le hf hq
  intro a
  simpa using hcontinue a

/-! ## Rejection loops in the fair coin and polar method examples -/

variable {σ Ω : Type*} [MeasurableSpace σ] [MeasurableSpace Ω]

/-- A loop whose body exits with a measure `D`, or goes back to its starting state `b` with
probability `r`, exits with the measure `(1 - r)⁻¹ • D`. -/
theorem loop_eq_smul {f : σ → Measure (ForInStep σ)} (hf : Measurable f) {b : σ} {D : Measure σ}
    {r : ℝ≥0∞} (h : f b = D.map ForInStep.done + r • dirac (ForInStep.yield b)) :
    loop f b = (1 - r)⁻¹ • D := by
  have hlint {Q : ForInStep σ → ℝ≥0∞} (hQ : Measurable Q) :
      ∫⁻ t, Q t ∂f b = ∫⁻ a, Q (.done a) ∂D + r * Q (.yield b) := by
    rw [h, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hQ,
      lintegral_map hQ measurable_forInStep_done, smul_eq_mul]
  have hexit (n : ℕ) : loopExit f n b = r ^ n • D := by
    refine ext_of_lintegral _ fun Q hQ ↦ ?_
    induction n with
    | zero =>
      rw [lintegral_loopExit_zero f b hQ, hlint (hQ.forInStepElim measurable_zero)]
      simp
    | succ n ih =>
      have hm : Measurable (ForInStep.elim 0 fun a ↦ ∫⁻ x, Q x ∂loopExit f n a) :=
        measurable_zero.forInStepElim ((measurable_lintegral hQ).comp (measurable_loopExit hf n))
      rw [lintegral_loopExit_succ hf n b hQ, hlint hm]
      simp [ih, pow_succ', mul_assoc]
  ext s hs
  simp [loop, Measure.sum_apply _ hs, hexit, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- A loop that draws from a probability measure `ρ` until the value drawn satisfies `p` exits with
the measure `ρ` conditioned on `p`. -/
theorem loop_reject (ρ : Measure Ω) [IsProbabilityMeasure ρ] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {h : Ω → σ} (hh : Measurable h) (b : σ) :
    loop (fun _ ↦ ρ.bind fun x ↦
      if p x then dirac (ForInStep.done (h x)) else dirac (ForInStep.yield b)) b =
      (ρ[|{x | p x}]).map h := by
  have hbody : Measurable fun x ↦
      if p x then dirac (ForInStep.done (h x)) else dirac (ForInStep.yield b) :=
    .ite hp (by fun_prop) (by fun_prop)
  rw [loop_eq_smul (D := (ρ.restrict {x | p x}).map h) (r := ρ {x | p x}ᶜ) measurable_const,
    ProbabilityTheory.cond, Measure.map_smul _ hh.aemeasurable, ← prob_compl_eq_one_sub hp.compl,
    compl_compl]
  refine ext_of_lintegral _ fun Q hQ ↦ ?_
  rw [lintegral_bind hbody.aemeasurable hQ.aemeasurable, ← lintegral_add_compl _ hp,
    lintegral_add_measure, map_map measurable_forInStep_done hh,
    lintegral_map hQ (measurable_forInStep_done.comp hh), lintegral_smul_measure,
    lintegral_dirac' _ hQ]
  congr 1
  · refine setLIntegral_congr_fun hp fun x (hx : p x) ↦ ?_
    simp [hx, lintegral_dirac' _ hQ]
  · rw [setLIntegral_congr_fun (g := fun _ ↦ Q (.yield b)) hp.compl fun x (hx : ¬ p x) ↦ ?_]
    · simp [mul_comm]
    · simp [hx, lintegral_dirac' _ hQ]

end MeasureTheory.Measure
