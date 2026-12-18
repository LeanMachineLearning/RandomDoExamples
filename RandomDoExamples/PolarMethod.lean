/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import RandomDoExamples.ForRandomDo
public import RandomDoExamples.Rejection

/-!
# Marsaglia's polar method

The polar method draws two independent standard Gaussian variables from uniform variables: draw a
point of the square `[-1, 1) ^ 2` until it is in the unit disc, then rescale it.

## Main definitions

* `polarMethod`: the program.

## Main statements

* `polarMethod_eq_prod_gaussianReal`: the output is a pair of independent standard Gaussians.

## References

* G. Marsaglia and T. A. Bray, *A convenient method for generating normal variables*, SIAM Review
  6 (3), 260–264 (1964).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Distributions UFunc Set
open scoped ENNReal

section Program

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m] {R : Type}
  [Scalar R] [LT R] [DecidableLT R]

-- ANCHOR: polarMethod
/-- Draw a point uniformly in the square until it is in the unit disc, then rescale it. -/
def polarMethod [MeasurableSpaceLoop m] [Inhabited R] [HasUniformInterval m R] : m (R × R) := rdo
  repeat rdo
    let u ← uniformInterval (m := m) (-1 : R) 1
    let v ← uniformInterval (m := m) (-1 : R) 1
    let s := u * u + v * v
    if 0 < s ∧ s < 1 then
      let c := sqrt (-2 * log s / s)
      return (u * c, v * c)
-- ANCHOR_END: polarMethod

end Program

namespace PolarMethod

/-- The square of the distance to the origin. -/
def sqNorm (z : ℝ × ℝ) : ℝ := z.1 * z.1 + z.2 * z.2

/-- The unit disc without its center. -/
def disc : Set (ℝ × ℝ) := {z | 0 < sqNorm z ∧ sqNorm z < 1}

/-- The transformation applied to the points of the disc. -/
noncomputable def rescale (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * √(-2 * Real.log (sqNorm z) / sqNorm z), z.2 * √(-2 * Real.log (sqNorm z) / sqNorm z))

@[fun_prop] lemma measurable_sqNorm : Measurable sqNorm := by unfold sqNorm; fun_prop

@[fun_prop] lemma measurable_rescale : Measurable rescale := by unfold rescale; fun_prop

lemma measurableSet_disc : MeasurableSet disc :=
  measurable_sqNorm measurableSet_Ioo

lemma polarMethod_eq_map_cond :
    polarMethod (m := Measure) (R := ℝ) =
      (((uniformInterval (-1) 1 : Measure ℝ).prod (uniformInterval (-1) 1 : Measure ℝ))[|disc]).map
        rescale := by
  have : IsProbabilityMeasure (uniformInterval (-1) 1 : Measure ℝ) := by rdo_prob
  have hbody : Measurable fun z : ℝ × ℝ ↦
      if 0 < sqNorm z ∧ sqNorm z < 1 then
        Measure.dirac (ForInStep.done (some (rescale z), ()))
      else Measure.dirac (ForInStep.yield (none, ())) :=
    .ite measurableSet_disc (by fun_prop) (by fun_prop)
  unfold polarMethod
  dsimp only [mBind_def, mPure_def, Measure.mForIn_eq_loop]
  rw [Measure.bind_bind_eq_prod_bind _ _ hbody]
  refine (congrArg (Measure.bind · _) (Measure.loop_reject _ measurableSet_disc
    (h := fun z ↦ (some (rescale z), ())) (by fun_prop) _)).trans ?_
  rw [Measure.bind_map (by fun_prop) (by fun_prop),
    ← Measure.bind_dirac_eq_map _ measurable_rescale]
  rfl

/-- The square contains the disc, so the uniform measures on the square and on the plane agree once
conditioned on the disc. -/
lemma cond_disc_uniform :
    ((uniformInterval (-1) 1 : Measure ℝ).prod (uniformInterval (-1) 1 : Measure ℝ))[|disc] =
      (volume : Measure (ℝ × ℝ))[|disc] := by
  have hsub : disc ⊆ Ico (-1) 1 ×ˢ Ico (-1) 1 := by
    rintro ⟨x, y⟩ ⟨-, h⟩
    simp only [sqNorm] at h
    simp only [mem_prod, mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hprod : (uniformInterval (-1) 1 : Measure ℝ).prod (uniformInterval (-1) 1 : Measure ℝ) =
      (volume : Measure (ℝ × ℝ))[|Ico (-1) 1 ×ˢ Ico (-1) 1] := by
    change ((volume : Measure ℝ)[|Ico (-1) 1]).prod ((volume : Measure ℝ)[|Ico (-1) 1]) = _
    simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      Measure.prod_restrict, Measure.volume_eq_prod, Measure.prod_prod]
    rw [ENNReal.mul_inv (by simp) (by simp)]
  rw [hprod, cond_cond_eq_cond_inter' (measurableSet_Ico.prod measurableSet_Ico) measurableSet_disc
    (by simp [Measure.volume_eq_prod, ENNReal.mul_eq_top]), inter_eq_right.2 hsub]

/-- The radius of the rescaled point, as the antitone function of the radius of the point whose
inverse is `t ↦ exp (-t ^ 2 / 4)`. -/
lemma rescale_polarCoord_symm {t θ : ℝ} (ht : 0 < t) :
    rescale (polarCoord.symm (Real.exp (-t ^ 2 / 4), θ)) = polarCoord.symm (t, θ) := by
  have hs : sqNorm (polarCoord.symm (Real.exp (-t ^ 2 / 4), θ)) = Real.exp (-t ^ 2 / 4) ^ 2 := by
    simp only [sqNorm, polarCoord_symm_apply]
    linear_combination Real.exp (-t ^ 2 / 4) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hc : √(-2 * Real.log (Real.exp (-t ^ 2 / 4) ^ 2) / Real.exp (-t ^ 2 / 4) ^ 2) =
      t / Real.exp (-t ^ 2 / 4) := by
    rw [Real.log_pow, Real.log_exp,
      ← Real.sqrt_sq (show 0 ≤ t / Real.exp (-t ^ 2 / 4) by positivity)]
    congr 1
    push_cast
    ring
  rw [rescale, hs, hc]
  simp only [polarCoord_symm_apply, Prod.mk.injEq]
  constructor <;> field_simp

lemma image_exp_Ioi : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) '' Ioi 0 = Ioo 0 1 := by
  ext r
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos ht]⟩
  · rintro ⟨h0, h1⟩
    have hlog : Real.log r < 0 := Real.log_neg h0 h1
    refine ⟨√(-4 * Real.log r), Real.sqrt_pos.2 (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith), show -(-4 * Real.log r) / 4 = Real.log r by ring,
      Real.exp_log h0]

/-- The change of variables `r = exp (-t ^ 2 / 4)` on the radius. -/
lemma lintegral_Ioo_eq (F : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioo 0 1, F r =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t / 2 * Real.exp (-t ^ 2 / 4)) *
        F (Real.exp (-t ^ 2 / 4)) := by
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4))
      (Real.exp (-t ^ 2 / 4) * (-(2 * t) / 4)) t := by
    have h : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-(2 * t) / 4) t := by
      simpa using (hasDerivAt_pow 2 t).neg.div_const 4
    exact h.exp
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) (Ioi 0) := by
    intro a (ha : 0 < a) b _ hab
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [← image_exp_Ioi, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hanti]
  refine lintegral_congr fun t ↦ ?_
  congr 2
  ring

/-- Integration in polar coordinates, with the radius as inner variable. -/
lemma lintegral_eq_lintegral_polarCoord {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi 0,
      ENNReal.ofReal r * f (polarCoord.symm (r, θ)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * f (polarCoord.symm p) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1).mul
      (hf.comp continuous_polarCoord_symm.measurable)
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  simp only [smul_eq_mul]
  rw [lintegral_prod_symm _ hm.aemeasurable]

lemma polarCoord_symm_mem_disc {r θ : ℝ} (hr : 0 < r) :
    polarCoord.symm (r, θ) ∈ disc ↔ r ∈ Ioo 0 1 := by
  have : sqNorm (polarCoord.symm (r, θ)) = r ^ 2 := by
    simp only [sqNorm, polarCoord_symm_apply]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  change 0 < sqNorm _ ∧ sqNorm _ < 1 ↔ _
  rw [this, mem_Ioo]
  constructor <;> rintro ⟨-, h⟩ <;> constructor <;> first | positivity | nlinarith

/-- Integration over the disc, in polar coordinates after rescaling. -/
lemma lintegral_disc {Q : ℝ × ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ z in disc, Q (rescale z) = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ t in Ioi 0,
      ENNReal.ofReal (t / 2 * Real.exp (-t ^ 2 / 2)) * Q (polarCoord.symm (t, θ)) := by
  rw [← lintegral_indicator measurableSet_disc, lintegral_eq_lintegral_polarCoord
    (f := disc.indicator fun z ↦ Q (rescale z))
    ((hQ.comp measurable_rescale).indicator measurableSet_disc)]
  refine lintegral_congr fun θ ↦ ?_
  calc _ = ∫⁻ r in Ioi 0, (Ioo 0 1).indicator
        (fun r ↦ ENNReal.ofReal r * Q (rescale (polarCoord.symm (r, θ)))) r := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        by_cases h : r ∈ Ioo 0 1
        · simp only [indicator_of_mem h, indicator_of_mem ((polarCoord_symm_mem_disc hr).2 h)]
        · simp only [indicator_of_notMem h,
            indicator_of_notMem (mt (polarCoord_symm_mem_disc hr).1 h), mul_zero]
    _ = ∫⁻ r in Ioo 0 1, ENNReal.ofReal r * Q (rescale (polarCoord.symm (r, θ))) := by
        rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (t / 2 * Real.exp (-t ^ 2 / 4)) *
          (ENNReal.ofReal (Real.exp (-t ^ 2 / 4)) *
            Q (rescale (polarCoord.symm (Real.exp (-t ^ 2 / 4), θ)))) :=
        lintegral_Ioo_eq fun r ↦ ENNReal.ofReal r * Q (rescale (polarCoord.symm (r, θ)))
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have h : t / 2 * Real.exp (-t ^ 2 / 4) * Real.exp (-t ^ 2 / 4) =
            t / 2 * Real.exp (-t ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
        rw [rescale_polarCoord_symm ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h]

/-- Integration against two independent standard Gaussians, in polar coordinates. -/
lemma lintegral_gaussian {Q : ℝ × ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ z, Q z ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ t in Ioi 0,
        ENNReal.ofReal (t * ((2 * Real.pi)⁻¹ * Real.exp (-t ^ 2 / 2))) *
          Q (polarCoord.symm (t, θ)) := by
  have hpdf := measurable_gaussianPDF 0 1
  have hm : Measurable fun z : ℝ × ℝ ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity hpdf hpdf,
    lintegral_withDensity_eq_lintegral_mul _ hm hQ, ← Measure.volume_eq_prod,
    lintegral_eq_lintegral_polarCoord (hm.mul hQ)]
  refine lintegral_congr fun θ ↦ setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ht.le]
  congr 3
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp only [polarCoord_symm_apply, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  linear_combination -(t ^ 2 / 2) * Real.sin_sq_add_cos_sq θ

/-- The change of variables of the polar method. -/
lemma lintegral_disc_eq_lintegral_gaussian {Q : ℝ × ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ z in disc, Q (rescale z) = ENNReal.ofReal Real.pi *
      ∫⁻ z, Q z ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [lintegral_disc hQ, lintegral_gaussian hQ, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ ↦ ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun t ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 2
  field_simp

end PolarMethod

open PolarMethod

-- ANCHOR: polarMethod_eq_prod_gaussianReal
/-- **Marsaglia's polar method**: the output is a pair of independent standard Gaussians. -/
theorem polarMethod_eq_prod_gaussianReal :
    polarMethod (m := Measure) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
-- ANCHOR_END: polarMethod_eq_prod_gaussianReal
  have hvol : volume disc = ENNReal.ofReal Real.pi := by
    simpa using lintegral_disc_eq_lintegral_gaussian (Q := fun _ ↦ 1) measurable_const
  have hpi : ENNReal.ofReal Real.pi ≠ 0 := by simp [Real.pi_pos]
  rw [polarMethod_eq_map_cond, cond_disc_uniform]
  refine Measure.ext_of_lintegral _ fun Q hQ ↦ ?_
  rw [lintegral_map hQ measurable_rescale, ProbabilityTheory.cond, lintegral_smul_measure,
    lintegral_disc_eq_lintegral_gaussian hQ, hvol, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hpi (by simp), one_mul]
