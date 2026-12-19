module

public import Proof.FiniteTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic

open MeasureTheory Set
open scoped Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- The integral transform with exponential kernel parameter `q`. -/
def expTransform (q : ℂ) (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ t in a..b, f t * Complex.exp (q * t)

lemma finiteFourierLaplace_eq_expTransform (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    finiteFourierLaplace a b f z = expTransform (Complex.I * z) a b f := by
  rw [finiteFourierLaplace_def]
  unfold expTransform
  congr 1 with t
  ring

/-- Integration by parts with zero endpoint values. -/
theorem expTransform_mul_eq_neg_deriv (q : ℂ) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfa : f a = 0) (hfb : f b = 0) :
    q * expTransform q a b f = -expTransform q a b (deriv f) := by
  have hu : ∀ x ∈ [[a, b]], HasDerivAt f (deriv f x) x := fun x _ =>
    ((contDiff_one_iff_deriv.mp hf).1 x).hasDerivAt
  have hv : ∀ x ∈ [[a, b]], HasDerivAt (fun t : ℝ => Complex.exp (q * t))
      (q * Complex.exp (q * x)) x := by
    intro x _
    have h := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul q
    simpa [mul_comm] using h.cexp
  have hu' : IntervalIntegrable (deriv f) volume a b :=
    hf.continuous_deriv_one.intervalIntegrable a b
  have hv' : IntervalIntegrable (fun t : ℝ => q * Complex.exp (q * t)) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [expTransform, expTransform, ← intervalIntegral.integral_const_mul]
  have heq : (fun t : ℝ => q * (f t * Complex.exp (q * t))) =
      (fun t : ℝ => f t * (q * Complex.exp (q * t))) := by
    funext t
    ring
  rw [heq]
  simpa [hfa, hfb] using hparts

/-- Two integrations by parts with zero endpoint values for the function and its derivative. -/
theorem expTransform_sq_eq_second_deriv (q : ℂ) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hdf : ContDiff ℝ 1 (deriv f)) (hfa : f a = 0) (hfb : f b = 0)
    (hdfa : deriv f a = 0) (hdfb : deriv f b = 0) :
    q ^ 2 * expTransform q a b f = expTransform q a b (deriv (deriv f)) := by
  have h1 := expTransform_mul_eq_neg_deriv q hf hfa hfb
  have h2 := expTransform_mul_eq_neg_deriv q hdf hdfa hdfb
  calc
    q ^ 2 * expTransform q a b f = q * (q * expTransform q a b f) := by ring
    _ = q * (-expTransform q a b (deriv f)) := by rw [h1]
    _ = -(q * expTransform q a b (deriv f)) := by ring
    _ = -(-expTransform q a b (deriv (deriv f))) := by rw [h2]
    _ = expTransform q a b (deriv (deriv f)) := by ring

/-- The second-derivative representation of a finite Fourier-Laplace transform. -/
theorem finiteFourierLaplace_eq_second_deriv_div (a b : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hdf : ContDiff ℝ 1 (deriv f)) (hfa : f a = 0) (hfb : f b = 0)
    (hdfa : deriv f a = 0) (hdfb : deriv f b = 0) {z : ℂ} (hz : z ≠ 0) :
    finiteFourierLaplace a b f z = -finiteFourierLaplace a b (deriv (deriv f)) z / z ^ 2 := by
  have h := expTransform_sq_eq_second_deriv (Complex.I * z) hf hdf hfa hfb hdfa hdfb
  rw [← finiteFourierLaplace_eq_expTransform, ← finiteFourierLaplace_eq_expTransform] at h
  have hq : (Complex.I * z) ^ 2 = -(z ^ 2) := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hq] at h
  apply (eq_div_iff (pow_ne_zero 2 hz)).mpr
  calc
    finiteFourierLaplace a b f z * z ^ 2 =
        -((-(z ^ 2)) * finiteFourierLaplace a b f z) := by ring
    _ = -finiteFourierLaplace a b (deriv (deriv f)) z := by rw [h]

end Sine
