module

public import Proof.SpectralResidual
public import Proof.SmoothConvolution
public import Proof.FrequencySpaceFubini
public import Mathlib.Tactic

open MeasureTheory SchwartzMap Set
open scoped SchwartzMap Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- The cutoff Fourier transform is the normalized integral against the smooth translation kernel. -/
theorem cutoffKernelIntegral {a b : ℝ} {χ : ℝ → ℂ} (hχ : χ.HasTemperateGrowth)
    (hχi : Integrable χ volume) (hχc : Continuous χ)
    (hχzero : ∀ s, s ∉ Set.Ioc a b → χ s = 0) (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    unitForward (SchwartzMap.smulLeftCLM ℂ χ (unitInverse φ)) t =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, φ x * smoothKernel a b χ ((t : ℂ) - x) := by
  let c : ℂ := (2 * Real.pi : ℂ)⁻¹
  let H : ℝ → ℝ → ℂ := fun s x =>
    χ s * φ x * Complex.exp (Complex.I * s * (x - t))
  have hLHS : unitForward (SchwartzMap.smulLeftCLM ℂ χ (unitInverse φ)) t =
      c * ∫ s : ℝ, ∫ x : ℝ, H s x := by
    rw [unitForward_apply, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    rw [SchwartzMap.smulLeftCLM_apply_apply hχ, unitInverse_apply]
    dsimp [H, c]
    calc
      Complex.exp (-(t : ℂ) * s * Complex.I) *
          (χ s • ((2 * Real.pi : ℂ)⁻¹ *
            ∫ x : ℝ, Complex.exp ((s : ℂ) * x * Complex.I) * φ x)) =
          (2 * Real.pi : ℂ)⁻¹ * (Complex.exp (-(t : ℂ) * s * Complex.I) * χ s *
            ∫ x : ℝ, Complex.exp ((s : ℂ) * x * Complex.I) * φ x) := by
        simp only [smul_eq_mul]
        ring
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ,
          (Complex.exp (-(t : ℂ) * s * Complex.I) * χ s) *
            (Complex.exp ((s : ℂ) * x * Complex.I) * φ x) := by
        congr 1
        exact (integral_const_mul _ _).symm
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ,
          χ s * φ x * Complex.exp (Complex.I * s * (x - t)) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        calc
          Complex.exp (-(t : ℂ) * s * Complex.I) * χ s *
              (Complex.exp ((s : ℂ) * x * Complex.I) * φ x) =
              χ s * φ x * (Complex.exp (-(t : ℂ) * s * Complex.I) *
                Complex.exp ((s : ℂ) * x * Complex.I)) := by ring
          _ = χ s * φ x * Complex.exp (-(t : ℂ) * s * Complex.I + (s : ℂ) * x * Complex.I) := by
            rw [← Complex.exp_add]
          _ = χ s * φ x * Complex.exp (Complex.I * s * (x - t)) := by
            congr 2
            ring
  have hswap := integral_frequency_space_swap hχi φ.integrable hχc φ.continuous t
  have hInner (x : ℝ) : (∫ s : ℝ, H s x) = φ x * smoothKernel a b χ ((t : ℂ) - x) := by
    let K : ℝ → ℂ := fun s => χ s * Complex.exp (Complex.I * s * (x - t))
    have hsupp : Function.support K ⊆ Set.Ioc a b := by
      intro s hs
      change K s ≠ 0 at hs
      by_contra hsIoc
      have hzero := hχzero s hsIoc
      exact hs (by simp [K, hzero])
    have hfull : (∫ s : ℝ, K s) = ∫ s in a..b, K s :=
      (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
    have hkernel : smoothKernel a b χ ((t : ℂ) - x) = ∫ s in a..b, K s := by
      simp [smoothKernel, finiteFourierLaplace_def, K, neg_sub]
    dsimp [H]
    calc
      (∫ s : ℝ, χ s * φ x * Complex.exp (Complex.I * s * (x - t))) =
          φ x * ∫ s : ℝ, K s := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with s
        dsimp [K]
        ring
      _ = φ x * ∫ s in a..b, K s := by rw [hfull]
      _ = φ x * smoothKernel a b χ ((t : ℂ) - x) := by rw [hkernel]
  rw [hLHS]
  have hswap' : (∫ s : ℝ, ∫ x : ℝ, H s x) = ∫ x : ℝ, ∫ s : ℝ, H s x := hswap
  rw [hswap']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact hInner x

end Sine
