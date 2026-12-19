module

public import Proof.TransformIntegration
public import Mathlib.Tactic

open MeasureTheory Set
open scoped Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- Quadratic decay of a finite Fourier-Laplace transform in the full complex norm. -/
theorem norm_finiteFourierLaplace_le_div_norm_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hdf : ContDiff ℝ 1 (deriv f)) (hfa : f a = 0) (hfb : f b = 0)
    (hdfa : deriv f a = 0) (hdfb : deriv f b = 0) {z : ℂ} (hz : z ≠ 0) :
    ‖finiteFourierLaplace a b f z‖ ≤
      ((∫ t in a..b, ‖deriv (deriv f) t‖) * Real.exp ((max |a| |b|) * |z.im|)) / ‖z‖ ^ 2 := by
  rw [finiteFourierLaplace_eq_second_deriv_div a b hf hdf hfa hfb hdfa hdfb hz,
    norm_div, norm_neg, norm_pow]
  exact div_le_div_of_nonneg_right
    (norm_finiteFourierLaplace_le hab hdf.continuous_deriv_one z) (sq_nonneg ‖z‖)

end Sine
