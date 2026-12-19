module

public import Proof.TransformDecay
public import Mathlib.Tactic

open MeasureTheory Set
open scoped Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- Quadratic decay in the real part with an exponential imaginary-factor. -/
theorem norm_finiteFourierLaplace_le_real_denominator {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hdf : ContDiff ℝ 1 (deriv f)) (hfa : f a = 0) (hfb : f b = 0)
    (hdfa : deriv f a = 0) (hdfb : deriv f b = 0) (z : ℂ) :
    ‖finiteFourierLaplace a b f z‖ ≤
      4 * ((∫ t in a..b, ‖f t‖) + (∫ t in a..b, ‖deriv (deriv f) t‖)) *
        Real.exp ((max |a| |b|) * |z.im|) / (1 + |z.re|) ^ 2 := by
  have hA0 : 0 ≤ ∫ t in a..b, ‖f t‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  have hA2 : 0 ≤ ∫ t in a..b, ‖deriv (deriv f) t‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  have hD : 0 < (1 + |z.re|) ^ 2 := sq_pos_of_pos (by positivity)
  by_cases hsmall : |z.re| ≤ 1
  · have hdirect := norm_finiteFourierLaplace_le hab hf.continuous z
    have hDle : (1 + |z.re|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg z.re]
    apply (le_div_iff₀ hD).mpr
    calc
      ‖finiteFourierLaplace a b f z‖ * (1 + |z.re|) ^ 2 ≤
          ((∫ t in a..b, ‖f t‖) * Real.exp ((max |a| |b|) * |z.im|)) *
            (1 + |z.re|) ^ 2 :=
        mul_le_mul_of_nonneg_right hdirect (sq_nonneg _)
      _ ≤ ((∫ t in a..b, ‖f t‖) * Real.exp ((max |a| |b|) * |z.im|)) * 4 :=
        mul_le_mul_of_nonneg_left hDle
          (mul_nonneg hA0 (Real.exp_pos _).le)
      _ ≤ 4 * ((∫ t in a..b, ‖f t‖) + (∫ t in a..b, ‖deriv (deriv f) t‖)) *
          Real.exp ((max |a| |b|) * |z.im|) := by
        nlinarith [mul_nonneg hA2 (Real.exp_pos ((max |a| |b|) * |z.im|)).le]
  · have hlarge : 1 < |z.re| := lt_of_not_ge hsmall
    have hz : z ≠ 0 := by
      intro h
      subst z
      norm_num at hlarge
    have hdecay := norm_finiteFourierLaplace_le_div_norm_sq hab hf hdf hfa hfb hdfa hdfb hz
    have hsum : 1 + |z.re| ≤ 2 * ‖z‖ := by
      have habs := Complex.abs_re_le_norm z
      linarith
    have hDnorm : (1 + |z.re|) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 1 + |z.re|)
        (by positivity : 0 ≤ 2 * ‖z‖)).mpr hsum
      nlinarith
    calc
      ‖finiteFourierLaplace a b f z‖ ≤
          ((∫ t in a..b, ‖deriv (deriv f) t‖) * Real.exp ((max |a| |b|) * |z.im|)) /
            ‖z‖ ^ 2 := hdecay
      _ ≤ (4 * (∫ t in a..b, ‖deriv (deriv f) t‖) *
          Real.exp ((max |a| |b|) * |z.im|)) / (1 + |z.re|) ^ 2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz)) hD).mpr
        calc
          ((∫ t in a..b, ‖deriv (deriv f) t‖) * Real.exp ((max |a| |b|) * |z.im|)) *
              (1 + |z.re|) ^ 2 ≤
              ((∫ t in a..b, ‖deriv (deriv f) t‖) * Real.exp ((max |a| |b|) * |z.im|)) *
                (4 * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hDnorm
              (mul_nonneg hA2 (Real.exp_pos _).le)
          _ = (4 * (∫ t in a..b, ‖deriv (deriv f) t‖) *
              Real.exp ((max |a| |b|) * |z.im|)) * ‖z‖ ^ 2 := by ring
      _ ≤ 4 * ((∫ t in a..b, ‖f t‖) + (∫ t in a..b, ‖deriv (deriv f) t‖)) *
          Real.exp ((max |a| |b|) * |z.im|) / (1 + |z.re|) ^ 2 := by
        apply div_le_div_of_nonneg_right _ hD.le
        nlinarith [mul_nonneg hA0 (Real.exp_pos ((max |a| |b|) * |z.im|)).le]

end Sine
