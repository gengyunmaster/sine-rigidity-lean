module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

open MeasureTheory Set
open scoped Topology Complex

public section

noncomputable section

namespace Sine

/-- Fubini exchange for the frequency-space kernel with integrable continuous factors. -/
theorem integral_frequency_space_swap {χ φ : ℝ → ℂ}
    (hχ : Integrable χ volume) (hφ : Integrable φ volume)
    (hχc : Continuous χ) (hφc : Continuous φ) (t : ℝ) :
    (∫ s : ℝ, ∫ x : ℝ, χ s * φ x * Complex.exp (Complex.I * s * (x - t))) =
      ∫ x : ℝ, ∫ s : ℝ, χ s * φ x * Complex.exp (Complex.I * s * (x - t)) := by
  let M : ℝ × ℝ → ℝ := fun p => ‖χ p.1‖ * ‖φ p.2‖
  have hMc : Continuous M :=
    (hχc.norm.comp continuous_fst).mul (hφc.norm.comp continuous_snd)
  have hM : Integrable M (volume.prod volume) := by
    apply (integrable_prod_iff hMc.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with s
      exact hφ.norm.const_mul ‖χ s‖
    · have heq : (fun s : ℝ => ∫ x : ℝ, ‖M (s, x)‖) =
          fun s : ℝ => ‖χ s‖ * ∫ x : ℝ, ‖φ x‖ := by
        funext s
        have hnorm (x : ℝ) : ‖M (s, x)‖ = M (s, x) :=
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        simp_rw [hnorm]
        dsimp [M]
        rw [integral_const_mul]
      rw [heq]
      exact hχ.norm.mul_const _
  let H : ℝ × ℝ → ℂ := fun p =>
    χ p.1 * φ p.2 * Complex.exp (Complex.I * p.1 * (p.2 - t))
  have hHc : Continuous H := by
    dsimp [H]
    fun_prop
  have hH : Integrable H (volume.prod volume) := by
    apply Integrable.mono' hM hHc.aestronglyMeasurable
    filter_upwards with p
    change ‖χ p.1 * φ p.2 * Complex.exp (Complex.I * p.1 * (p.2 - t))‖ ≤ M p
    rw [norm_mul, norm_mul]
    have hexp : ‖Complex.exp (Complex.I * p.1 * (p.2 - t))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hexp, mul_one]
  exact integral_integral_swap (f := fun s x =>
    χ s * φ x * Complex.exp (Complex.I * s * (x - t))) hH

end Sine
