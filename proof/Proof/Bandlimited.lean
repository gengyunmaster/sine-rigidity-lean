module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Tactic

open MeasureTheory SchwartzMap FourierTransform
open scoped SchwartzMap ENNReal

public section

noncomputable section

namespace Sine

/-- The tempered distribution associated with the complexification of a real L-infinity function. -/
def realTemperedDistribution (f : ℝ → ℝ) (hf : MemLp f ∞) : 𝓢'(ℝ, ℂ) :=
  MeasureTheory.Lp.toTemperedDistribution ((hf.ofReal (K := ℂ)).toLp (fun x => (f x : ℂ)))

@[simp] theorem realTemperedDistribution_apply (f : ℝ → ℝ) (hf : MemLp f ∞)
    (φ : 𝓢(ℝ, ℂ)) : realTemperedDistribution f hf φ = ∫ x, φ x * (f x : ℂ) := by
  rw [realTemperedDistribution, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp] with x hx
  exact congrArg (fun y : ℂ => φ x * y) hx

/-- The bandlimit condition using Mathlib's exp(-2*pi*i*x*xi) Fourier normalization. -/
def IsBandlimited (u : 𝓢'(ℝ, ℂ)) : Prop :=
  Distribution.IsVanishingOn (fun φ : 𝓢(ℝ, ℂ) => (𝓕 u) φ)
    (Set.Icc (-(2 * Real.pi)⁻¹) ((2 * Real.pi)⁻¹) : Set ℝ)ᶜ

/-- The Fourier-bandlimit condition for a real L-infinity function. -/
def IsRealBandlimited (f : ℝ → ℝ) (hf : MemLp f ∞) : Prop :=
  IsBandlimited (realTemperedDistribution f hf)

/-- A measurable function bounded by one belongs to L-infinity. -/
theorem memLp_top_of_norm_le_one {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ᵐ x, ‖f x‖ ≤ 1) : MemLp f ∞ :=
  memLp_top_of_bound hf.aestronglyMeasurable 1 hbound

end Sine
