module

public import Proof.ConvolutionPairing
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Tactic

open MeasureTheory SchwartzMap Set
open scoped SchwartzMap Topology Complex Interval ContDiff

public section

noncomputable section

namespace Sine

/-- The real-line restriction of the smooth convolution agrees with the input almost everywhere. -/
theorem ae_smoothConvolution_eq {a b c d : ℝ} {χ f : ℝ → ℂ}
    (hf : IsUnitBandlimited f) (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (hχ : χ.HasTemperateGrowth) (hχi : Integrable χ volume) (hχc : Continuous χ)
    (hχzero : ∀ s, s ∉ Set.Ioc a b → χ s = 0)
    (hχ1 : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ))
    (ha : χ a = 0) (hb : χ b = 0) (hda : deriv χ a = 0) (hdb : deriv χ b = 0)
    (hab : a ≤ b) (hc : c < -1) (hd : 1 < d) (hone : ∀ x ∈ Set.Ioo c d, χ x = 1)
    (hg : ContDiff ℝ 1 (fun s => χ s * (Complex.I * s)))
    (hgd : ContDiff ℝ 1 (deriv fun s => χ s * (Complex.I * s)))
    (hga : (fun s => χ s * (Complex.I * s)) a = 0)
    (hgb : (fun s => χ s * (Complex.I * s)) b = 0)
    (hgda : deriv (fun s => χ s * (Complex.I * s)) a = 0)
    (hgdb : deriv (fun s => χ s * (Complex.I * s)) b = 0) :
    ∀ᵐ x : ℝ, f x = smoothConvolution a b χ f (x : ℂ) := by
  let C : ℝ → ℂ := fun x => smoothConvolution a b χ f (x : ℂ)
  have hfLi : LocallyIntegrable f volume :=
    (memLp_top_of_bound hfm 1 (.of_forall hfb)).locallyIntegrable (by simp)
  have hCdiff : Differentiable ℂ (smoothConvolution a b χ f) :=
    differentiable_smoothConvolution hab hχ1 hχd ha hb hda hdb hg hgd hga hgb hgda hgdb hfm hfb
  have hCc : Continuous C := hCdiff.continuous.comp Complex.continuous_ofReal
  have hCLi : LocallyIntegrable C volume := hCc.locallyIntegrable
  apply ae_eq_of_integral_contDiff_smul_eq hfLi hCLi
  intro g hgdiff hgsupp
  let φ : 𝓢(ℝ, ℂ) := (hgsupp.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hgdiff)
  have hp := pairing_eq_smoothConvolution hf hfm hfb hχ hχi hχc hχzero hχ1 hχd ha hb hda hdb
    hab hc hd hone φ
  change (∫ x : ℝ, g x • f x) = ∫ x : ℝ, g x • C x
  calc
    (∫ x : ℝ, g x • f x) = ∫ x : ℝ, f x * φ x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [φ, Complex.real_smul, mul_comm]
    _ = ∫ x : ℝ, φ x * C x := by simpa [C] using hp
    _ = ∫ x : ℝ, g x • C x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [φ, Complex.real_smul]

end Sine
