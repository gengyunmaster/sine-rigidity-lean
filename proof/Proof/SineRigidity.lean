import Proof.AETransfer
import Proof.RealRigidity
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology Complex

noncomputable section

namespace Sine

/-- A pointwise bounded representative obtained by truncation to `[-1,1]`. -/
def unitBound (f : ℝ → ℝ) : ℝ → ℝ := fun x => max (-1) (min 1 (f x))

lemma unitBound_aestronglyMeasurable {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (unitBound f) volume := by
  have hcont : Continuous (fun y : ℝ => max (-1) (min 1 y)) := by fun_prop
  exact hcont.comp_aestronglyMeasurable hfm

lemma norm_unitBound_le (f : ℝ → ℝ) (x : ℝ) : ‖unitBound f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma ae_unitBound_eq {f : ℝ → ℝ} (hfb : ∀ᵐ x, ‖f x‖ ≤ 1) : f =ᵐ[volume] unitBound f := by
  filter_upwards [hfb] with x hx
  rw [Real.norm_eq_abs, abs_le] at hx
  simp [unitBound, min_eq_right hx.2, max_eq_right hx.1]

lemma isUnitBandlimited_congr_ae {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g)
    (hf : IsUnitBandlimited f) : IsUnitBandlimited g := by
  intro ψ hψ
  calc
    (∫ t : ℝ, g t * unitForward ψ t) = ∫ t : ℝ, f t * unitForward ψ t := by
      apply integral_congr_ae
      filter_upwards [hfg] with x hx
      rw [hx]
    _ = 0 := hf ψ hψ

/-- The entire representative of an extremal real unit-bandlimited function is complex sine. -/
theorem entireRepresentative_eq_sin {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hfb : ∀ x, ‖f x‖ ≤ 1) (hf : IsUnitBandlimited fun x => (f x : ℂ))
    (hder : HasDerivAt f 1 0) (z : ℂ) : entireRepresentative (fun x => (f x : ℂ)) z = Complex.sin z := by
  let F : ℂ → ℂ := entireRepresentative fun x => (f x : ℂ)
  have hfc : AEStronglyMeasurable (fun x => (f x : ℂ)) volume := Complex.continuous_ofReal.comp_aestronglyMeasurable hfm
  have hbound : ∀ x, ‖(f x : ℂ)‖ ≤ 1 := by simpa using hfb
  have hFdiff : Differentiable ℂ F := differentiable_entireRepresentative hfc hbound
  have hreal : ∀ x : ℝ, (F (x : ℂ)).im = 0 :=
    entireRepresentative_im_real_eq_zero hf hfc hbound (fun _ => by simp)
  have hderivReal : HasDerivAt (fun x : ℝ => F (x : ℂ)) 1 0 :=
    hasDerivAt_entireRepresentative hf hfc hbound hder.ofReal_comp
  have hderiv : deriv F 0 = 1 :=
    ((hFdiff 0).hasDerivAt.comp_ofReal).unique hderivReal
  exact entire_eq_sin_of_real_extremal F hFdiff (norm_entireRepresentative_le hf hfc hbound)
    hderiv hreal z

/-- Sine rigidity for a bounded Lebesgue-measurable function with unit Fourier support. -/
theorem sine_rigidity {f : ℝ → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hfb : ∀ᵐ x, ‖f x‖ ≤ 1) (hf : IsUnitBandlimited fun x => (f x : ℂ))
    (hder : HasDerivAt f 1 0) : ∀ᵐ x : ℝ, f x = Real.sin x := by
  let g : ℝ → ℝ := unitBound f
  have hfg : f =ᵐ[volume] g := ae_unitBound_eq hfb
  have hgm : AEStronglyMeasurable g volume := unitBound_aestronglyMeasurable hfm
  have hgb : ∀ x, ‖g x‖ ≤ 1 := norm_unitBound_le f
  have hg : IsUnitBandlimited fun x => (g x : ℂ) := by
    apply isUnitBandlimited_congr_ae _ hf
    filter_upwards [hfg] with x hx
    exact congrArg (fun y : ℝ => (y : ℂ)) hx
  have hgc : AEStronglyMeasurable (fun x => (g x : ℂ)) volume := Complex.continuous_ofReal.comp_aestronglyMeasurable hgm
  have hgbcomplex : ∀ x, ‖(g x : ℂ)‖ ≤ 1 := by simpa using hgb
  have hfF : (fun x : ℝ => (f x : ℂ)) =ᵐ[volume]
      fun x : ℝ => entireRepresentative (fun x => (g x : ℂ)) (x : ℂ) := by
    filter_upwards [hfg, ae_entireRepresentative_eq hg hgc hgbcomplex] with x hx hxF
    exact (congrArg (fun y : ℝ => (y : ℂ)) hx).trans hxF
  have hFdiff : Differentiable ℂ (entireRepresentative fun x => (g x : ℂ)) :=
    differentiable_entireRepresentative hgc hgbcomplex
  have hderivReal : HasDerivAt
      (fun x : ℝ => entireRepresentative (fun x => (g x : ℂ)) (x : ℂ)) 1 0 :=
    hasDerivAt_zero_of_ae_eq hder.ofReal_comp
      ((hFdiff 0).hasDerivAt.comp_ofReal.differentiableAt) hfF
  have hderiv : deriv (entireRepresentative fun x => (g x : ℂ)) 0 = 1 :=
    ((hFdiff 0).hasDerivAt.comp_ofReal).unique hderivReal
  have hreal : ∀ x : ℝ, (entireRepresentative (fun x => (g x : ℂ)) (x : ℂ)).im = 0 :=
    entireRepresentative_im_real_eq_zero hg hgc hgbcomplex (fun _ => by simp)
  have hFsin : ∀ z : ℂ, entireRepresentative (fun x => (g x : ℂ)) z = Complex.sin z :=
    entire_eq_sin_of_real_extremal _ hFdiff (norm_entireRepresentative_le hg hgc hgbcomplex)
      hderiv hreal
  filter_upwards [hfF] with x hx
  apply Complex.ofReal_inj.mp
  rw [hx, hFsin]
  exact (Complex.ofReal_sin x).symm

/-- The pointwise sine identity for the continuous representative. -/
theorem sine_rigidity_of_continuous {f : ℝ → ℝ} (hfc : Continuous f)
    (hfb : ∀ᵐ x, ‖f x‖ ≤ 1) (hf : IsUnitBandlimited fun x => (f x : ℂ))
    (hder : HasDerivAt f 1 0) (x : ℝ) : f x = Real.sin x := by
  have hae := sine_rigidity hfc.aestronglyMeasurable hfb hf hder
  exact congrFun (Measure.eq_of_ae_eq hae hfc Real.continuous_sin) x

end Sine
