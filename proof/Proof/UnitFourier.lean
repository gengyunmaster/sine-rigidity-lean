module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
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

lemma unitForward_mathlib (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    unitForward ψ t = (𝓕 (ψ : ℝ → ℂ)) ((2 * Real.pi)⁻¹ * t) := by
  rw [unitForward, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  simp only [Function.comp_apply, unitScale_apply, SchwartzMap.fourier_coe]

lemma unitInverse_mathlib (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    unitInverse ψ x = (2 * Real.pi : ℂ)⁻¹ * (𝓕⁻ (ψ : ℝ → ℂ)) ((2 * Real.pi)⁻¹ * x) := by
  rw [unitInverse]
  change (2 * Real.pi : ℂ)⁻¹ *
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ unitScale (𝓕⁻ ψ)) x = _
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  simp only [Function.comp_apply, unitScale_apply, SchwartzMap.fourierInv_coe]

lemma unitForward_sub (ψ θ : 𝓢(ℝ, ℂ)) :
    unitForward (ψ - θ) = unitForward ψ - unitForward θ := by
  simp [unitForward, map_sub]

/-- The normalized unit-frequency transforms are inverse to each other. -/
theorem unitForward_unitInverse (ψ : 𝓢(ℝ, ℂ)) : unitForward (unitInverse ψ) = ψ := by
  ext t
  let c : ℝ := (2 * Real.pi)⁻¹
  let g : ℝ → ℂ := fun u => (2 * Real.pi : ℂ)⁻¹ *
    (Complex.exp ((↑(-2 * Real.pi * u * t) : ℝ) * Complex.I) * (𝓕⁻ (ψ : ℝ → ℂ)) u)
  rw [unitForward_mathlib, Real.fourier_real_eq_integral_exp_smul]
  have hchange : (∫ x : ℝ, Complex.exp ((↑(-2 * Real.pi * x * (c * t)) : ℝ) * Complex.I) •
      unitInverse ψ x) = ∫ x : ℝ, g (c * x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [unitInverse_mathlib]
    dsimp [g, c]
    push_cast
    field_simp [Real.two_pi_pos.ne']
  rw [hchange, Measure.integral_comp_mul_left g c]
  have hcpos : 0 < c⁻¹ := by dsimp [c]; positivity
  rw [abs_of_pos hcpos, Complex.real_smul]
  have hgint : (∫ u : ℝ, g u) = (2 * Real.pi : ℂ)⁻¹ *
      (𝓕 (𝓕⁻ (ψ : ℝ → ℂ))) t := by
    dsimp [g]
    rw [integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
  rw [hgint]
  have hfactor : ((c⁻¹ : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹ = 1 := by
    dsimp [c]
    push_cast
    field_simp [Real.two_pi_pos.ne']
  rw [← mul_assoc, hfactor, one_mul]
  exact congrFun (ψ.continuous.fourier_fourierInv_eq ψ.integrable (𝓕 ψ).integrable) t

end Sine
