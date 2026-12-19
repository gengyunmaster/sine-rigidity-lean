module

public import Proof.CutoffKernel
public import Proof.BoundedKernelFubini
public import Mathlib.Tactic

open MeasureTheory SchwartzMap Set
open scoped SchwartzMap Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- The smooth convolution represents the original distribution on Schwartz test functions. -/
theorem pairing_eq_smoothConvolution {a b c d : ℝ} {χ f : ℝ → ℂ}
    (hf : IsUnitBandlimited f) (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (hχ : χ.HasTemperateGrowth) (hχi : Integrable χ volume) (hχc : Continuous χ)
    (hχzero : ∀ s, s ∉ Set.Ioc a b → χ s = 0)
    (hχ1 : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ))
    (ha : χ a = 0) (hb : χ b = 0) (hda : deriv χ a = 0) (hdb : deriv χ b = 0)
    (hab : a ≤ b) (hc : c < -1) (hd : 1 < d) (hone : ∀ x ∈ Set.Ioo c d, χ x = 1)
    (φ : 𝓢(ℝ, ℂ)) :
    (∫ t : ℝ, f t * φ t) = ∫ x : ℝ, φ x * smoothConvolution a b χ f (x : ℂ) := by
  let k : ℝ → ℂ := fun u => smoothKernel a b χ (u : ℂ)
  have hki : Integrable k volume := integrable_smoothKernel_real hab hχ1 hχd ha hb hda hdb
  have hkc : Continuous k := (continuous_smoothKernel hχc).comp Complex.continuous_ofReal
  have hswap := integral_bounded_kernel_swap hfm hfb φ.integrable hki φ.continuous hkc
  have hcut := pairing_eq_cutoff hf hfm hfb hχ hc hd hone φ
  have hpoint (t : ℝ) : unitForward (SchwartzMap.smulLeftCLM ℂ χ (unitInverse φ)) t =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, φ x * k (t - x) := by
    simpa [k, Complex.ofReal_sub] using cutoffKernelIntegral hχ hχi hχc hχzero φ t
  calc
    (∫ t : ℝ, f t * φ t) =
        ∫ t : ℝ, f t * unitForward (SchwartzMap.smulLeftCLM ℂ χ (unitInverse φ)) t := hcut
    _ = ∫ t : ℝ, f t * ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, φ x * k (t - x)) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [hpoint]
    _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, f t * ∫ x : ℝ, φ x * k (t - x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, φ x * ∫ t : ℝ, f t * k (t - x) := by rw [hswap]
    _ = ∫ x : ℝ, φ x * smoothConvolution a b χ f (x : ℂ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smoothConvolution, k, Complex.ofReal_sub]
      ring

end Sine
