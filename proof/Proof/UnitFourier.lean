module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Tactic

open MeasureTheory SchwartzMap FourierTransform
open scoped SchwartzMap Complex FourierTransform

public section

noncomputable section

namespace Sine

/-- Multiplication by the positive unit-frequency conversion factor. -/
@[expose] def unitScale : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))

@[simp] lemma unitScale_apply (x : ℝ) : unitScale x = (2 * Real.pi)⁻¹ * x := by
  simp [unitScale, mul_comm]

/-- The forward Fourier transform with kernel exp(-i*t*x). -/
@[expose] def unitForward (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ unitScale (𝓕 ψ)

/-- The normalized inverse Fourier transform with kernel exp(i*s*x). -/
@[expose] def unitInverse (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (2 * Real.pi : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ unitScale (𝓕⁻ ψ)

lemma unitForward_apply (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    unitForward ψ t = ∫ x : ℝ, Complex.exp (-(t : ℂ) * x * Complex.I) * ψ x := by
  rw [unitForward, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  simp only [Function.comp_apply, unitScale_apply]
  change (𝓕 (ψ : ℝ → ℂ)) ((2 * Real.pi)⁻¹ * t) = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul]
  congr 1
  push_cast
  field_simp [Real.two_pi_pos.ne']

lemma unitInverse_apply (ψ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    unitInverse ψ s = (2 * Real.pi : ℂ)⁻¹ *
      ∫ x : ℝ, Complex.exp ((s : ℂ) * x * Complex.I) * ψ x := by
  rw [unitInverse]
  change (2 * Real.pi : ℂ)⁻¹ *
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ unitScale (𝓕⁻ ψ)) s = _
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  simp only [Function.comp_apply, unitScale_apply]
  rw [SchwartzMap.fourierInv_coe]
  change (2 * Real.pi : ℂ)⁻¹ * (𝓕⁻ (ψ : ℝ → ℂ)) ((2 * Real.pi)⁻¹ * s) = _
  rw [Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, Real.inner_apply]
  congr 1
  push_cast
  field_simp [Real.two_pi_pos.ne']

end Sine
