module

public import Proof.TransformRealDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- The forward Fourier-Laplace kernel on the complex plane. -/
def smoothKernel (a b : ℝ) (χ : ℝ → ℂ) (w : ℂ) : ℂ :=
  finiteFourierLaplace a b χ (-w)

/-- Convolution of a function with a translated smooth Fourier-Laplace kernel. -/
def smoothConvolution (a b : ℝ) (χ f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, f t * smoothKernel a b χ ((t : ℂ) - z)

lemma continuous_smoothKernel {a b : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ) :
    Continuous (smoothKernel a b χ) := by
  exact (differentiable_finiteFourierLaplace hχ).continuous.comp continuous_neg

/-- The derivative of a translated smooth kernel with respect to the convolution parameter. -/
theorem hasDerivAt_smoothKernel_sub {a b : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => smoothKernel a b χ ((t : ℂ) - z))
      (smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z)) z := by
  have h := hasDerivAt_finiteFourierLaplace (a := a) (b := b) hχ (z - (t : ℂ))
  have hcomp := h.comp z ((hasDerivAt_id z).sub_const (t : ℂ))
  simpa [smoothKernel, Function.comp_def, neg_sub] using hcomp

lemma norm_smoothKernel_le {a b : ℝ} (hab : a ≤ b) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) (w : ℂ) :
    ‖smoothKernel a b χ w‖ ≤
      4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
        Real.exp ((max |a| |b|) * |w.im|) / (1 + |w.re|) ^ 2 := by
  simpa [smoothKernel] using norm_finiteFourierLaplace_le_real_denominator hab hχ hχd ha hb hda hdb (-w)

lemma integrable_inv_one_add_abs_sq_sub (c : ℝ) :
    Integrable fun t : ℝ => ((1 + |t - c|) ^ 2)⁻¹ := by
  have hmajor : Integrable fun t : ℝ => (1 + (t - c) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_right c
  apply Integrable.mono' hmajor (by fun_prop)
  filter_upwards with t
  have hsq : 1 + (t - c) ^ 2 ≤ (1 + |t - c|) ^ 2 := by
    nlinarith [sq_abs (t - c), abs_nonneg (t - c)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa [one_div] using one_div_le_one_div_of_le
    (show 0 < 1 + (t - c) ^ 2 by positivity) hsq

/-- Fixed-parameter integrability of the smooth convolution integrand. -/
theorem integrable_smoothConvolution_integrand {a b : ℝ} (hab : a ≤ b) {χ f : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0)
    (hfm : AEStronglyMeasurable f volume) (hf : ∀ t, ‖f t‖ ≤ 1) (z : ℂ) :
    Integrable fun t : ℝ => f t * smoothKernel a b χ ((t : ℂ) - z) := by
  let K : ℝ := 4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
    Real.exp ((max |a| |b|) * |z.im|)
  have hK : 0 ≤ K := by
    dsimp [K]
    have h0 : 0 ≤ ∫ t in a..b, ‖χ t‖ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∫ t in a..b, ‖deriv (deriv χ) t‖ :=
      intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    positivity
  have hmajor : Integrable fun t : ℝ => K * ((1 + |t - z.re|) ^ 2)⁻¹ :=
    (integrable_inv_one_add_abs_sq_sub z.re).const_mul K
  have hk : Continuous fun t : ℝ => smoothKernel a b χ ((t : ℂ) - z) :=
    (continuous_smoothKernel hχ.continuous).comp (by fun_prop)
  apply Integrable.mono' hmajor (hfm.mul hk.aestronglyMeasurable)
  filter_upwards with t
  have hbound : ‖smoothKernel a b χ ((t : ℂ) - z)‖ ≤ K * ((1 + |t - z.re|) ^ 2)⁻¹ := by
    have h := norm_smoothKernel_le hab hχ hχd ha hb hda hdb ((t : ℂ) - z)
    simpa [K, div_eq_mul_inv, Complex.sub_re, Complex.sub_im, abs_sub_comm] using h
  change ‖f t * smoothKernel a b χ ((t : ℂ) - z)‖ ≤ _
  rw [norm_mul]
  calc
    ‖f t‖ * ‖smoothKernel a b χ ((t : ℂ) - z)‖ ≤
        1 * (K * ((1 + |t - z.re|) ^ 2)⁻¹) :=
      mul_le_mul (hf t) hbound (norm_nonneg _) zero_le_one
    _ = K * ((1 + |t - z.re|) ^ 2)⁻¹ := one_mul _

end Sine
