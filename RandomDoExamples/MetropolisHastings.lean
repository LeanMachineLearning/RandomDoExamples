/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import RandomDoExamples.ForRandomDo

/-!
# The random-walk Metropolis–Hastings algorithm

The target is the measure `π(dx) = exp (logπ x) dx` on `ℝ`, given by its log-density, which need not
be normalized. From the current state `x`, one step proposes `y ∼ 𝒩(x, v)` and accepts it with
probability `min 1 (exp (logπ y - logπ x))`; on rejection the chain stays at `x`.

## Main definitions

* `mhStep`, `mhChain`: one step, and `n` steps, of the chain.
* `MetropolisHastings.target`: the target measure.

## Main statements

* `isReversible_mhStep`: **detailed balance** of a step with respect to the target.
* `bind_mhChain_target`: the target is invariant for the chain.

## The proof of detailed balance

The mass that a step sends from a set `A` into a set `B` is the *flow* of accepted moves from `A` to
`B`, plus the mass of `A ∩ B` that stays put on rejection. The second term is symmetric in `A` and
`B`. The flow has density `min (π x) (π y) * φ (y - x)`, which is symmetric in `x` and `y`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions UFunc unitInterval Function
open scoped ENNReal NNReal

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R V : Type}
  [Scalar R] [Min R] [HasGaussian m R V R] [HasBernoulli m R]

-- ANCHOR: mhStep
/-- One step of random-walk Metropolis–Hastings from `x`: propose `y` from a Gaussian of variance
`v` around `x`, and accept it with probability `min 1 (exp (logπ y - logπ x))`. -/
def mhStep (logπ : R → R) (v : V) (x : R) : m R := rdo
  let y ← gaussian (m := m) x v
  let accept ← bernoulli (m := m) (min 1 (exp (logπ y - logπ x)))
  return if accept then y else x
-- ANCHOR_END: mhStep

-- ANCHOR: mhChain
/-- `n` steps of random-walk Metropolis–Hastings from `x₀`. -/
def mhChain (logπ : R → R) (v : V) (n : ℕ) (x₀ : R) : m R := rdo
  let mut x := x₀
  for _ in List.range n rdo
    x ← mhStep (m := m) logπ v x
  return x
-- ANCHOR_END: mhChain

end Program

namespace MetropolisHastings

-- ANCHOR: target
/-- The target measure, with density `exp ∘ logπ` with respect to the Lebesgue measure. -/
noncomputable def target (logπ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (logπ x))
-- ANCHOR_END: target

variable {logπ : ℝ → ℝ} {v : ℝ≥0}

/-- The probability of accepting a move from `x` to `y`. -/
noncomputable def acceptProb (logπ : ℝ → ℝ) (x y : ℝ) : I :=
  ⟨min 1 (Real.exp (logπ y - logπ x)), le_min zero_le_one (Real.exp_nonneg _), min_le_left _ _⟩

@[fun_prop]
lemma measurable_acceptProb {γ : Type*} [MeasurableSpace γ] {f g : γ → ℝ}
    (hπ : Measurable logπ) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c ↦ acceptProb logπ (f c) (g c) :=
  Measurable.subtype_mk (by fun_prop)

/-- A step of the chain is a Gaussian proposal followed by an accept-reject step. -/
lemma mhStep_eq_bind (logπ : ℝ → ℝ) (v : ℝ≥0) (x : ℝ) :
    mhStep (m := Measure) logπ (v : ℝ) x =
      (gaussianReal x v).bind fun y ↦ Ber(y, x, acceptProb logπ x y) := by
  unfold mhStep
  rw [HasGaussian.gaussian_measure_def_coe, mBind_def]
  congr with y : 1
  have hp : min 1 (exp (logπ y - logπ x)) ∈ unitInterval := (acceptProb logπ x y).property
  simp only [HasBernoulli.bernoulli_measure_def hp, mBind_def, mPure_def]
  rw [Measure.bind_dirac_eq_map _ (by fun_prop), map_bernoulliMeasure]
  simp [acceptProb]

section AcceptReject

variable {α : Type*} [MeasurableSpace α]

lemma bernoulliMeasure_apply_eq (y x : α) (q : I) {B : Set α} (hB : MeasurableSet B) :
    Ber(y, x, q) B = toNNReal q * B.indicator 1 y + toNNReal (σ q) * B.indicator 1 x := by
  simp only [bernoulliMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ hB, ENNReal.smul_def, smul_eq_mul]

/-- The mass a proposal from `Q x` followed by an accept-reject step sends into `B`: the accepted
moves into `B`, and, when `x ∈ B`, the rejected ones. -/
lemma acceptReject_apply (Q : Kernel α α) {p : α → α → I} (hp : Measurable (uncurry p))
    (x : α) {B : Set α} (hB : MeasurableSet B) :
    ((Q x).bind fun y ↦ Ber(y, x, p x y)) B
      = ∫⁻ y in B, (toNNReal (p x y) : ℝ≥0∞) ∂Q x
        + B.indicator (fun x ↦ ∫⁻ y, (toNNReal (σ (p x y)) : ℝ≥0∞) ∂Q x) x := by
  have hpx : Measurable (p x) := hp.comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable fun y ↦ Ber(y, x, p x y) :=
    .bernoulliMeasure measurable_id measurable_const hpx
  rw [Measure.bind_apply hB hmeas.aemeasurable]
  simp_rw [bernoulliMeasure_apply_eq _ _ _ hB]
  rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
    ← lintegral_indicator hB]
  congr 1
  · congr with y
    by_cases hy : y ∈ B <;> simp [hy]
  · by_cases hx : x ∈ B <;> simp [hx]

/-- A proposal from `Q` followed by an accept-reject step with acceptance probability `p` satisfies
detailed balance with respect to `π` as soon as its flow of accepted moves is symmetric. -/
lemma isReversible_acceptReject {κ : Kernel α α} (Q : Kernel α α) [IsSFiniteKernel Q]
    {p : α → α → I} (hp : Measurable (uncurry p))
    (hκ : ∀ x, κ x = (Q x).bind fun y ↦ Ber(y, x, p x y)) {π : Measure α}
    (hflow : ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, ∫⁻ y in B, (toNNReal (p x y) : ℝ≥0∞) ∂Q x ∂π
        = ∫⁻ x in B, ∫⁻ y in A, (toNNReal (p x y) : ℝ≥0∞) ∂Q x ∂π) :
    κ.IsReversible π := by
  intro A B hA hB
  simp_rw [hκ, acceptReject_apply Q hp _ hB, acceptReject_apply Q hp _ hA]
  have hrej : Measurable fun x ↦ ∫⁻ y, (toNNReal (σ (p x y)) : ℝ≥0∞) ∂Q x :=
    Measurable.lintegral_kernel_prod_right' (f := fun z ↦ (toNNReal (σ (p z.1 z.2)) : ℝ≥0∞))
      (by fun_prop)
  rw [lintegral_add_right _ (hrej.indicator hB), lintegral_add_right _ (hrej.indicator hA),
    hflow hA hB, lintegral_indicator hB, lintegral_indicator hA, Measure.restrict_restrict hB,
    Measure.restrict_restrict hA, Set.inter_comm]

end AcceptReject

section Flow

lemma coe_toNNReal_eq_ofReal (q : I) : (toNNReal q : ℝ≥0∞) = ENNReal.ofReal q := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_toNNReal]

/-- The density of the flow of accepted moves with respect to the Lebesgue measure on `ℝ × ℝ`:
`min (π x) (π y)` times the Gaussian density. -/
noncomputable def flowDensity (logπ : ℝ → ℝ) (v : ℝ≥0) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min (Real.exp (logπ x)) (Real.exp (logπ y))) * gaussianPDF x v y

lemma flowDensity_comm (x y : ℝ) : flowDensity logπ v x y = flowDensity logπ v y x := by
  simp only [flowDensity, gaussianPDF, gaussianPDFReal, min_comm]
  congr 4
  ring

lemma measurable_flowDensity (hπ : Measurable logπ) :
    Measurable (uncurry (flowDensity logπ v)) := by
  have h : Measurable fun z : ℝ × ℝ ↦ gaussianPDF z.1 v z.2 := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  have h' : Measurable fun z : ℝ × ℝ ↦
      ENNReal.ofReal (min (Real.exp (logπ z.1)) (Real.exp (logπ z.2))) := by fun_prop
  exact h'.mul h

/-- The density of the target at `x`, times the probability of accepting a move from `x` to `y`, is
the smaller of the densities at `x` and `y`. -/
lemma exp_mul_acceptProb (x y : ℝ) :
    ENNReal.ofReal (Real.exp (logπ x)) * (toNNReal (acceptProb logπ x y) : ℝ≥0∞)
      = ENNReal.ofReal (min (Real.exp (logπ x)) (Real.exp (logπ y))) := by
  rw [coe_toNNReal_eq_ofReal, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  simp only [acceptProb]
  rw [mul_min_of_nonneg _ _ (Real.exp_nonneg _), mul_one, ← Real.exp_add, add_sub_cancel]

lemma flow_eq (hπ : Measurable logπ) (hv : v ≠ 0) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, ∫⁻ y in B, (toNNReal (acceptProb logπ x y) : ℝ≥0∞) ∂gaussianReal x v ∂target logπ
      = ∫⁻ x in A, ∫⁻ y in B, flowDensity logπ v x y := by
  rw [target, restrict_withDensity hA, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (by simp)]
  congr with x
  rw [Pi.mul_apply, gaussianReal_of_var_ne_zero _ hv, restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF _ _)
      (by simp [gaussianPDF_lt_top]), ← lintegral_const_mul' _ _ (by simp)]
  congr with y
  rw [flowDensity, ← exp_mul_acceptProb, Pi.mul_apply]
  ring

/-- With zero variance the proposal is the current state, and the flow from `A` to `B` is the
mass of `A ∩ B`. -/
lemma flow_zero_var {A B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ x in A, ∫⁻ y in B, (toNNReal (acceptProb logπ x y) : ℝ≥0∞) ∂gaussianReal x 0 ∂target logπ
      = ∫⁻ x in A ∩ B, (toNNReal (acceptProb logπ x x) : ℝ≥0∞) ∂target logπ := by
  classical
  simp_rw [gaussianReal_zero_var, setLIntegral_dirac]
  rw [Set.inter_comm, ← Measure.restrict_restrict hB, ← lintegral_indicator hB]
  simp only [Set.indicator_apply]

lemma flow_symm (hπ : Measurable logπ) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, ∫⁻ y in B, (toNNReal (acceptProb logπ x y) : ℝ≥0∞) ∂gaussianReal x v ∂target logπ
      = ∫⁻ x in B, ∫⁻ y in A, (toNNReal (acceptProb logπ x y) : ℝ≥0∞) ∂gaussianReal x v
          ∂target logπ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [flow_zero_var hB, flow_zero_var hA, Set.inter_comm]
  rw [flow_eq hπ hv hA hB, flow_eq hπ hv hB hA,
    lintegral_lintegral_swap (measurable_flowDensity hπ).aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ flowDensity_comm x y

end Flow

-- ANCHOR: stepKernel
/-- One step of the chain, as a kernel: `rdo_measurable` proves that the program is measurable. -/
noncomputable def stepKernel (hπ : Measurable logπ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun := mhStep (m := Measure) logπ (v : ℝ)
  measurable' := by rdo_measurable
-- ANCHOR_END: stepKernel

end MetropolisHastings

open MetropolisHastings

-- ANCHOR: isReversible_mhStep
/-- **Detailed balance**: under the target, the mass that a step moves from `A` to `B` equals the
mass that it moves from `B` to `A`. -/
theorem isReversible_mhStep {logπ : ℝ → ℝ} (hπ : Measurable logπ) (v : ℝ≥0) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, mhStep (m := Measure) logπ (v : ℝ) x B ∂target logπ =
      ∫⁻ x in B, mhStep (m := Measure) logπ (v : ℝ) x A ∂target logπ := by
-- ANCHOR_END: isReversible_mhStep
  let Q : Kernel ℝ ℝ := ⟨fun x ↦ gaussianReal x v, by fun_prop⟩
  have : IsMarkovKernel Q := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal x v))⟩
  exact isReversible_acceptReject (κ := stepKernel hπ v) Q (p := acceptProb logπ)
    (measurable_acceptProb hπ measurable_fst measurable_snd) (mhStep_eq_bind logπ v)
    (fun _ _ hA hB ↦ flow_symm hπ hA hB) hA hB

/-- The target is invariant for one step of the chain. -/
theorem bind_mhStep_target {logπ : ℝ → ℝ} (hπ : Measurable logπ) (v : ℝ≥0) :
    (target logπ).bind (mhStep (m := Measure) logπ (v : ℝ)) = target logπ :=
  have : IsMarkovKernel (stepKernel hπ v) :=
    ⟨fun x ↦ show IsProbabilityMeasure (mhStep (m := Measure) logπ (v : ℝ) x) by
      rdo_prob
      exact .of_forall fun y ↦ (acceptProb logπ x y).property⟩
  (show (stepKernel hπ v).IsReversible (target logπ) from
    fun _ _ hA hB ↦ isReversible_mhStep hπ v hA hB).invariant

-- ANCHOR: bind_mhChain_target
/-- **Stationarity**: a chain started from the target has the target as its law after any number of
steps. -/
theorem bind_mhChain_target {logπ : ℝ → ℝ} (hπ : Measurable logπ) (v : ℝ≥0) (n : ℕ) :
    (target logπ).bind (mhChain (m := Measure) logπ (v : ℝ) n) = target logπ := by
-- ANCHOR_END: bind_mhChain_target
  have hstep : Measurable (mhStep (m := Measure) logπ (v : ℝ)) := by rdo_measurable
  -- The loop over a list `l`, whose body ignores the elements of `l`.
  let loop (l : List ℕ) (x : ℝ) : Measure ℝ :=
    mForIn (m := Measure) l x fun _ x ↦
      mhStep (m := Measure) logπ (v : ℝ) x >>=ₘ fun y ↦ mPure (.yield y)
  have hloop (l : List ℕ) : Measurable (loop l) := by
    dsimp only [loop]
    rdo_measurable
  have hcons (i : ℕ) (l : List ℕ) (x : ℝ) :
      loop (i :: l) x = (mhStep (m := Measure) logπ (v : ℝ) x).bind (loop l) := by
    dsimp only [loop]
    simp only [List.mForIn_cons, mBind_def, mPure_def]
    rw [Measure.bind_dirac_eq_map _ measurable_forInStep_yield, Measure.bind_map (by fun_prop)
        (measurable_fun_forInStep (by fun_prop) (hloop l)).aemeasurable]
  have key (l : List ℕ) : (target logπ).bind (loop l) = target logπ := by
    induction l with
    | nil => exact Measure.bind_dirac
    | cons i l ih =>
      rw [funext (hcons i l), ← Measure.bind_bind hstep.aemeasurable (hloop l).aemeasurable,
        bind_mhStep_target hπ, ih]
  have hchain : mhChain (m := Measure) logπ (v : ℝ) n = loop (List.range n) :=
    funext fun x ↦ Measure.bind_dirac
  rw [hchain, key]
