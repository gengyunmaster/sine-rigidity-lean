module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

open Filter MeasureTheory Set Metric
open scoped Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- The Fourier-Laplace transform of a density on a finite interval. -/
@[expose] def finiteFourierLaplace (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in a..b, f t * Complex.exp (Complex.I * t * z)

private lemma abs_le_of_mem_uIoc {a b t C : ℝ} (hC : C = max |a| |b|) (ht : t ∈ Ι a b) :
    |t| ≤ C := by
  subst C
  rcases le_total a b with hab | hab
  · rw [uIoc_of_le hab] at ht
    exact abs_le_max_abs_abs ht.1.le ht.2
  · rw [uIoc_of_ge hab] at ht
    exact (abs_le_max_abs_abs ht.1.le ht.2).trans_eq (max_comm _ _)

/-- The defining formula for the finite Fourier-Laplace transform. -/
theorem finiteFourierLaplace_def (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    finiteFourierLaplace a b f z = ∫ t in a..b, f t * Complex.exp (Complex.I * t * z) := rfl

/-- Finite-interval Fourier-Laplace transforms of continuous densities are entire. -/
theorem differentiable_finiteFourierLaplace {a b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    Differentiable ℂ (finiteFourierLaplace a b f) := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  intro z₀
  let C := max |a| |b|
  let K := Real.exp (C * (‖z₀‖ + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hexp : ∀ t ∈ Ι a b, ∀ z ∈ ball z₀ 1,
      ‖Complex.exp (Complex.I * t * z)‖ ≤ K := by
    intro t ht z hz
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h := norm_sub_norm_le z z₀
      rw [mem_ball_iff_norm] at hz
      linarith
    have ht' : |t| ≤ C := abs_le_of_mem_uIoc rfl ht
    calc
      (Complex.I * t * z).re = -(t * z.im) := by simp [Complex.mul_re]
      _ ≤ |t| * ‖z‖ := by
        calc
          -(t * z.im) ≤ |t * z.im| := neg_le_abs _
          _ = |t| * |z.im| := abs_mul _ _
          _ ≤ |t| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg _)
      _ ≤ C * (‖z₀‖ + 1) := mul_le_mul ht' hz' (norm_nonneg _) hC
      _ = C * (‖z₀‖ + 1) := rfl
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z t => f t * (Complex.exp (Complex.I * t * z) * (Complex.I * t)))
    (bound := fun t => C * K * ‖f t‖) (ball_mem_nhds z₀ one_pos)
    (.of_forall fun z => hf.aestronglyMeasurable.mul (by fun_prop))
    (hfi.mul_continuousOn (by fun_prop))
    (hf.aestronglyMeasurable.mul (by fun_prop))
    (.of_forall fun t ht z hz => ?_)
    (hfi.norm.const_mul _)
    (.of_forall fun t _ z _ => ?_)).2.differentiableAt
  · rw [norm_mul, norm_mul]
    have ht' : |t| ≤ C := abs_le_of_mem_uIoc rfl ht
    have hkernel : ‖(Complex.I * (t : ℂ) : ℂ)‖ = |t| := by simp [Real.norm_eq_abs]
    rw [hkernel]
    calc
      ‖f t‖ * (‖Complex.exp (Complex.I * t * z)‖ * |t|) ≤ ‖f t‖ * (K * C) := by
        gcongr
        exact hexp t ht z hz
      _ = C * K * ‖f t‖ := by ring
  · have h := ((hasDerivAt_id z).const_mul (Complex.I * (t : ℂ))).cexp.const_mul (f t)
    simpa [mul_assoc] using h

/-- Differentiation under the finite-interval integral, with the derivative expressed as a transform. -/
theorem hasDerivAt_finiteFourierLaplace {a b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) (z₀ : ℂ) :
    HasDerivAt (finiteFourierLaplace a b f)
      (finiteFourierLaplace a b (fun t => f t * (Complex.I * t)) z₀) z₀ := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  let C := max |a| |b|
  let K := Real.exp (C * (‖z₀‖ + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hexp : ∀ t ∈ Ι a b, ∀ z ∈ ball z₀ 1,
      ‖Complex.exp (Complex.I * t * z)‖ ≤ K := by
    intro t ht z hz
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h := norm_sub_norm_le z z₀
      rw [mem_ball_iff_norm] at hz
      linarith
    have ht' : |t| ≤ C := abs_le_of_mem_uIoc rfl ht
    calc
      (Complex.I * t * z).re = -(t * z.im) := by simp [Complex.mul_re]
      _ ≤ |t| * ‖z‖ := by
        calc
          -(t * z.im) ≤ |t * z.im| := neg_le_abs _
          _ = |t| * |z.im| := abs_mul _ _
          _ ≤ |t| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg _)
      _ ≤ C * (‖z₀‖ + 1) := mul_le_mul ht' hz' (norm_nonneg _) hC
  have H : HasDerivAt (fun z : ℂ => ∫ t in a..b, f t * Complex.exp (Complex.I * t * z))
      (∫ t in a..b, f t * (Complex.exp (Complex.I * t * z₀) * (Complex.I * t))) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t => f t * (Complex.exp (Complex.I * t * z) * (Complex.I * t)))
      (bound := fun t => C * K * ‖f t‖) (ball_mem_nhds z₀ one_pos)
      (.of_forall fun z => hf.aestronglyMeasurable.mul (by fun_prop))
      (hfi.mul_continuousOn (by fun_prop))
      (hf.aestronglyMeasurable.mul (by fun_prop))
      (.of_forall fun t ht z hz => ?_)
      (hfi.norm.const_mul _)
      (.of_forall fun t _ z _ => ?_)).2
    · rw [norm_mul, norm_mul]
      have ht' : |t| ≤ C := abs_le_of_mem_uIoc rfl ht
      have hkernel : ‖(Complex.I * (t : ℂ) : ℂ)‖ = |t| := by simp [Real.norm_eq_abs]
      rw [hkernel]
      calc
        ‖f t‖ * (‖Complex.exp (Complex.I * t * z)‖ * |t|) ≤ ‖f t‖ * (K * C) := by
          gcongr
          exact hexp t ht z hz
        _ = C * K * ‖f t‖ := by ring
    · have h := ((hasDerivAt_id z).const_mul (Complex.I * (t : ℂ))).cexp.const_mul (f t)
      simpa [mul_assoc] using h
  change HasDerivAt (fun z : ℂ => ∫ t in a..b, f t * Complex.exp (Complex.I * t * z))
    (finiteFourierLaplace a b (fun t => f t * (Complex.I * t)) z₀) z₀
  rw [finiteFourierLaplace_def]
  have hder : (∫ t in a..b, f t * (Complex.I * t) * Complex.exp (Complex.I * t * z₀)) =
      ∫ t in a..b, f t * (Complex.exp (Complex.I * t * z₀) * (Complex.I * t)) := by
    congr 1 with t
    ring
  rw [hder]
  exact H

/-- The derivative of a finite Fourier-Laplace transform. -/
theorem deriv_finiteFourierLaplace {a b : ℝ} {f : ℝ → ℂ} (hf : Continuous f) (z : ℂ) :
    deriv (finiteFourierLaplace a b f) z =
      finiteFourierLaplace a b (fun t => f t * (Complex.I * t)) z :=
  (hasDerivAt_finiteFourierLaplace hf z).deriv

/-- The finite-interval transform has exponential type determined by the endpoint magnitudes. -/
theorem norm_finiteFourierLaplace_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (hf : Continuous f)
    (z : ℂ) : ‖finiteFourierLaplace a b f z‖ ≤
      (∫ t in a..b, ‖f t‖) * Real.exp ((max |a| |b|) * |z.im|) := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  rw [finiteFourierLaplace, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun t ht => ?_)
    (hfi.norm.mul_const _)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Complex.norm_exp, Real.exp_le_exp]
  have ht' : |t| ≤ max |a| |b| := abs_le_of_mem_uIoc rfl (by rwa [uIoc_of_le hab])
  calc
    (Complex.I * t * z).re = -(t * z.im) := by simp [Complex.mul_re]
    _ ≤ |t| * |z.im| := by
      calc
        -(t * z.im) ≤ |t * z.im| := neg_le_abs _
        _ = |t| * |z.im| := abs_mul _ _
    _ ≤ (max |a| |b|) * |z.im| :=
      mul_le_mul_of_nonneg_right ht' (abs_nonneg _)

end Sine
