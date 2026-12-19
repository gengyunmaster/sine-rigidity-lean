module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Tactic

open MeasureTheory SchwartzMap Set
open scoped SchwartzMap

public section

noncomputable section

namespace Sine

/-- Fubini exchange for a bounded function and two Schwartz factors. -/
theorem integral_bounded_kernel_swap {f φ k : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hφ : Integrable φ volume) (hk : Integrable k volume)
    (hφc : Continuous φ) (hkc : Continuous k) :
    (∫ t : ℝ, f t * ∫ x : ℝ, φ x * k (t - x)) =
      ∫ x : ℝ, φ x * ∫ t : ℝ, f t * k (t - x) := by
  have hmajor : Integrable (fun p : ℝ × ℝ => ‖φ p.2‖ * ‖k (p.1 - p.2)‖)
      (volume.prod volume) :=
    hφ.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk.norm
  have hkcont : Continuous fun p : ℝ × ℝ => k (p.1 - p.2) :=
    hkc.comp (continuous_fst.sub continuous_snd)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 * φ p.2 * k (p.1 - p.2))
      (volume.prod volume) :=
    (hfm.comp_fst.mul hφc.aestronglyMeasurable.comp_snd).mul hkcont.aestronglyMeasurable
  have hint : Integrable (fun p : ℝ × ℝ => f p.1 * φ p.2 * k (p.1 - p.2))
      (volume.prod volume) := by
    apply Integrable.mono' hmajor hmeas
    filter_upwards with p
    change ‖f p.1 * φ p.2 * k (p.1 - p.2)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      (‖f p.1‖ * ‖φ p.2‖) * ‖k (p.1 - p.2)‖ ≤
          (1 * ‖φ p.2‖) * ‖k (p.1 - p.2)‖ := by
        gcongr
        exact hf p.1
      _ = ‖φ p.2‖ * ‖k (p.1 - p.2)‖ := by rw [one_mul]
  have hswap := integral_integral_swap (f := fun t x => f t * φ x * k (t - x)) hint
  calc
    (∫ t : ℝ, f t * ∫ x : ℝ, φ x * k (t - x)) =
        ∫ t : ℝ, ∫ x : ℝ, f t * (φ x * k (t - x)) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [integral_const_mul]
    _ = ∫ x : ℝ, ∫ t : ℝ, f t * (φ x * k (t - x)) := by
      simpa only [mul_assoc] using hswap
    _ = ∫ x : ℝ, φ x * ∫ t : ℝ, f t * k (t - x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring

end Sine
