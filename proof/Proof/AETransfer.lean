module

public import Proof.EntireRepresentative
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology Complex

public section

noncomputable section

namespace Sine

/-- A derivative at the origin transfers across almost-everywhere equality to a differentiable function. -/
theorem hasDerivAt_zero_of_ae_eq {f g : ℝ → ℂ} {L : ℂ} (hf : HasDerivAt f L 0)
    (hg : DifferentiableAt ℝ g 0) (hfg : f =ᵐ[volume] g) : HasDerivAt g L 0 := by
  let S : Set ℝ := {x | f x = g x}
  have hdense : Dense S := Measure.dense_of_ae hfg
  have hgood : f =ᶠ[𝓝[S] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx
  have hzero : f 0 = g 0 := by
    haveI : NeBot (𝓝[S] 0) := mem_closure_iff_nhdsWithin_neBot.mp (hdense 0)
    apply tendsto_nhds_unique (f := f) (l := 𝓝[S] 0)
    · exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hgood.symm
  let l : Filter ℝ := 𝓝[≠] 0 ⊓ 𝓟 S
  have hfilter : l = 𝓝[S \ {0}] 0 := by
    simp only [l, nhdsWithin, Set.sdiff_eq]
    rw [← inf_principal]
    ac_rfl
  haveI : NeBot l := by
    rw [hfilter]
    exact mem_closure_iff_nhdsWithin_neBot.mp ((hdense.sdiff_singleton 0) 0)
  have hSl : f =ᶠ[l] g := by
    apply mem_inf_of_right
    filter_upwards [eventually_mem_principal S] with x hx
    exact hx
  have hslope : slope f 0 =ᶠ[l] slope g 0 := by
    filter_upwards [hSl] with x hx
    simp only [slope_def_module, hzero, hx]
  have hfl : Tendsto (slope f 0) l (𝓝 L) := hf.tendsto_slope.mono_left inf_le_left
  have hgl : Tendsto (slope f 0) l (𝓝 (deriv g 0)) :=
    (hg.hasDerivAt.tendsto_slope.mono_left inf_le_left).congr' hslope.symm
  have hL : L = deriv g 0 := tendsto_nhds_unique hfl hgl
  rw [hL]
  exact hg.hasDerivAt

lemma entireRepresentative_im_real_eq_zero {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (hreal : ∀ x, (f x).im = 0) (x : ℝ) : (entireRepresentative f (x : ℂ)).im = 0 := by
  have hae : (fun x : ℝ => (entireRepresentative f (x : ℂ)).im) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [ae_entireRepresentative_eq hf hfm hfb] with x hx
    rw [← hx]
    exact hreal x
  have hcont : Continuous fun x : ℝ => (entireRepresentative f (x : ℂ)).im :=
    Complex.continuous_im.comp
      ((differentiable_entireRepresentative hfm hfb).continuous.comp Complex.continuous_ofReal)
  exact congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) x

lemma hasDerivAt_entireRepresentative {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (hder : HasDerivAt f 1 0) : HasDerivAt (fun x : ℝ => entireRepresentative f (x : ℂ)) 1 0 :=
  hasDerivAt_zero_of_ae_eq hder
    ((differentiable_entireRepresentative hfm hfb) 0).hasDerivAt.comp_ofReal.differentiableAt
    (ae_entireRepresentative_eq hf hfm hfb)

lemma deriv_entireRepresentative {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (hder : HasDerivAt f 1 0) : deriv (entireRepresentative f) 0 = 1 := by
  have hleft := ((differentiable_entireRepresentative hfm hfb) 0).hasDerivAt.comp_ofReal
  exact hleft.unique (hasDerivAt_entireRepresentative hf hfm hfb hder)

end Sine
