/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import RandomDoExamples.ForRandomDo

import Lean.Elab.Tactic.VCGen

/-!
# The Gaussian mechanism of differential privacy

The program releases the sum of a data set, after clipping each value to `[0, 1]`, with Gaussian
noise. Adding or removing one value of the data set hardly changes the law of the output: the
program is differentially private.

## Main definitions

* `noisySum`: the program.
* `Neighbors`: two data sets that differ by one value.

## Main statements

* `GaussianMechanism.noisySum_eq_gaussianReal`: the law of the output is a Gaussian. The proof uses
  the tactic `vcgen` with the invariant of the loop.
* `noisySum_private`: with noise of variance `v`, the program is `(ε, δ)`-differentially private for
  `δ = exp (-(ε - 1 / (2 * v)) ^ 2 * v / 2)`.

## Implementation notes

The tactic `vcgen` is experimental in Lean, hence the option `experimental.vcgen`.

## References

* C. Dwork and A. Roth, *The algorithmic foundations of differential privacy*, Foundations and
  Trends in Theoretical Computer Science 9 (3–4), 211–407 (2014).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions Set Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal NNReal

set_option experimental.vcgen true

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R V : Type}
  [ScalarArith R] [Min R] [Max R]

-- ANCHOR: noisySum
/-- The sum of the values of `xs`, clipped to `[0, 1]`, plus Gaussian noise of variance `v`. -/
def noisySum [HasGaussian m R V R] (v : V) (xs : List R) : m R := rdo
  let mut total := 0
  for x in xs rdo
    total := total + min 1 (max 0 x)
  let noise ← gaussian (m := m) (0 : R) v
  return total + noise
-- ANCHOR_END: noisySum

end Program

-- ANCHOR: Neighbors
/-- Two data sets are neighbors if one is the other with one more value, in any order. -/
def Neighbors {R : Type} (xs ys : List R) : Prop :=
  ∃ x, ys.Perm (x :: xs) ∨ xs.Perm (x :: ys)
-- ANCHOR_END: Neighbors

namespace GaussianMechanism

-- ANCHOR: clippedSum
/-- The sum of the clipped values. -/
noncomputable def clippedSum (xs : List ℝ) : ℝ := (xs.map fun x ↦ min 1 (max 0 x)).sum
-- ANCHOR_END: clippedSum

-- ANCHOR: noisySum_spec
/-- The invariant of the loop is the expectation of `Q` at the end, from the current `total`. -/
lemma noisySum_spec (v : ℝ≥0) (xs : List ℝ) {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ⦃ exactly (∫⁻ z, Q z ∂gaussianReal (clippedSum xs) v) ⦄ noisySum (m := Measure) (v : ℝ) xs
      ⦃ fun z ↦ exactly (Q z) ⦄ := by
  have hmeas (c : ℝ) : Measurable fun total ↦ ∫⁻ z, Q z ∂gaussianReal (total + c) v :=
    (Measure.measurable_lintegral hQ).comp (by fun_prop)
  unfold noisySum
  vcgen invariants
  · fun _ rest total ↦ exactly (∫⁻ z, Q z ∂gaussianReal (total + clippedSum rest) v)
-- ANCHOR_END: noisySum_spec
  case vc1 => simp
  case vc2 total =>
    have h : ∫⁻ z, Q (total + z) ∂gaussianReal 0 v = ∫⁻ z, Q z ∂gaussianReal total v := by
      rw [← lintegral_map (f := Q) hQ (measurable_const_add total), gaussianReal_map_const_add,
        zero_add]
    simp (disch := fun_prop) [binderNameHint, h, clippedSum]
  case vc7 => simp [total, clippedSum, add_assoc]
  all_goals first
    | fun_prop
    | rdo_measurable

-- ANCHOR: noisySum_eq_gaussianReal
/-- The law of the output is a Gaussian, centered at the sum of the clipped values. -/
lemma noisySum_eq_gaussianReal (v : ℝ≥0) (xs : List ℝ) :
    noisySum (m := Measure) (v : ℝ) xs = gaussianReal (clippedSum xs) v :=
  Measure.eq_of_forall_triple fun _ hQ ↦ noisySum_spec v xs hQ
-- ANCHOR_END: noisySum_eq_gaussianReal

/-- Adding or removing one value changes the sum by at most `1`. -/
lemma abs_clippedSum_sub_le {xs ys : List ℝ} (h : Neighbors xs ys) :
    |clippedSum xs - clippedSum ys| ≤ 1 := by
  have hclip (x : ℝ) : |min 1 (max 0 x)| ≤ 1 := by
    rw [abs_le]
    constructor <;> simp [le_min_iff]
  obtain ⟨x, h | h⟩ := h <;> have := hclip x <;>
    simpa [clippedSum, (h.map _).sum_eq, abs_sub_comm] using this

/-- The privacy loss is sub-Gaussian. -/
lemma hasSubgaussianMGF_gaussianReal (a : ℝ) (v : ℝ≥0) {d : ℝ} (hd : |d| ≤ 1) :
    HasSubgaussianMGF (fun z ↦ d * (z - a)) v (gaussianReal a v) where
  integrable_exp_mul t := by
    have h := (integrable_exp_mul_gaussianReal (μ := a) (v := v) (t * d)).mul_const
      (Real.exp (-(t * d * a)))
    refine h.congr (.of_forall fun z ↦ ?_)
    simp only [← Real.exp_add]
    ring_nf
  mgf_le t := by
    have h : mgf (fun z ↦ d * (z - a)) (gaussianReal a v) t =
        Real.exp (-(t * d * a)) * mgf id (gaussianReal a v) (t * d) := by
      rw [mgf, mgf, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [← Real.exp_add, id]
      ring_nf
    rw [h, mgf_id_gaussianReal, ← Real.exp_add, Real.exp_le_exp]
    have hd2 : d ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one d).2 hd
    have : (v : ℝ) * t ^ 2 * d ^ 2 ≤ v * t ^ 2 * 1 := by gcongr
    nlinarith

/-- The probabilities of an event under `𝒩(a, v)` and `𝒩(b, v)`, for `a` and `b` at distance at
most `1`. The density of `𝒩(a, v)` is at most `exp ε` times that of `𝒩(b, v)`, except on an event of
small probability. -/
lemma gaussianReal_le_of_abs_sub_le {a b ε : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hab : |a - b| ≤ 1)
    (hε : 1 / (2 * v) ≤ ε) (A : Set ℝ) :
    gaussianReal a v A ≤ ENNReal.ofReal (Real.exp ε) * gaussianReal b v A +
      ENNReal.ofReal (Real.exp (-(ε - 1 / (2 * v)) ^ 2 * v / 2)) := by
  have hv0 : (0 : ℝ) < v := by positivity
  set t : ℝ := v * (ε - 1 / (2 * v)) with ht
  have ht0 : 0 ≤ t := mul_nonneg hv0.le (by linarith)
  let G : Set ℝ := {z | (a - b) * (z - a) < t}
  have hG : MeasurableSet G := measurableSet_lt (by fun_prop) (by fun_prop)
  -- Outside `G`, the tail bound of the privacy loss.
  have hbad : gaussianReal a v Gᶜ ≤ ENNReal.ofReal (Real.exp (-(ε - 1 / (2 * v)) ^ 2 * v / 2)) := by
    have h := (hasSubgaussianMGF_gaussianReal a v hab).measure_ge_le ht0
    have hset : Gᶜ = {z | t ≤ (a - b) * (z - a)} := by ext; simp [G]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal a v) _)]
    refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
    congr 1
    rw [ht]
    field_simp
  -- On `G`, the comparison of the densities.
  have hgood : gaussianReal a v (A ∩ G) ≤ ENNReal.ofReal (Real.exp ε) * gaussianReal b v A := by
    refine le_trans ?_ (mul_le_mul_right (measure_mono (inter_subset_left (t := G))) _)
    rw [gaussianReal_apply _ hv, gaussianReal_apply _ hv, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun z hz ↦ ?_
    have hzG : (a - b) * (z - a) < t := hz.2
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    gcongr
    have hab2 : (a - b) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hab
    have hloss : (z - b) ^ 2 - (z - a) ^ 2 ≤ 2 * v * ε := by
      have : t = v * ε - 1 / 2 := by rw [ht]; field_simp
      nlinarith
    rw [← sub_nonneg]
    have : ε + -(z - b) ^ 2 / (2 * v) - -(z - a) ^ 2 / (2 * v) =
        (2 * v * ε - ((z - b) ^ 2 - (z - a) ^ 2)) / (2 * v) := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  calc gaussianReal a v A ≤ gaussianReal a v (A ∩ G) + gaussianReal a v Gᶜ := by
        rw [← measure_inter_add_sdiff A hG]
        gcongr
        exact sdiff_subset_compl A G
    _ ≤ _ := add_le_add hgood hbad

end GaussianMechanism

open GaussianMechanism

-- ANCHOR: noisySum_private
/-- **Differential privacy of the Gaussian mechanism**: on two neighboring data sets, the
probabilities of any event differ at most by a factor `exp ε` and an additive term
`exp (-(ε - 1 / (2 * v)) ^ 2 * v / 2)`, where `v` is the variance of the noise. -/
theorem noisySum_private {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 1 / (2 * v) ≤ ε) {xs ys : List ℝ}
    (h : Neighbors xs ys) (A : Set ℝ) :
    noisySum (m := Measure) (v : ℝ) xs A ≤
      ENNReal.ofReal (Real.exp ε) * noisySum (m := Measure) (v : ℝ) ys A +
        ENNReal.ofReal (Real.exp (-(ε - 1 / (2 * v)) ^ 2 * v / 2)) := by
-- ANCHOR_END: noisySum_private
  rw [noisySum_eq_gaussianReal, noisySum_eq_gaussianReal]
  exact gaussianReal_le_of_abs_sub_le hv (abs_clippedSum_sub_le h) hε A
