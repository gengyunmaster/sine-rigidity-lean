module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Tactic

open Filter Function
open scoped Topology

public section

noncomputable section

namespace Sine

/-- The quotient by cosine, with its removable singularities filled by limits. -/
def cosQuotient (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) (fun w => G w / Complex.cos w)

theorem cosQuotient_eq_div (G : ℂ → ℂ) (hG : Differentiable ℂ G) {z : ℂ}
    (hz : Complex.cos z ≠ 0) : cosQuotient G z = G z / Complex.cos z := by
  have hcont : ContinuousAt (fun w => G w / Complex.cos w) z :=
    (hG z).continuousAt.div Complex.continuous_cos.continuousAt hz
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem cosQuotient_mul_cos (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hzeros : ∀ z, Complex.cos z = 0 → G z = 0) (z : ℂ) :
    cosQuotient G z * Complex.cos z = G z := by
  by_cases hz : Complex.cos z = 0
  · simp [hz, hzeros z hz]
  · rw [cosQuotient_eq_div G hG hz]
    field_simp

private theorem cos_eventually_ne_zero_of_eq_zero {z : ℂ} (hz : Complex.cos z = 0) :
    ∀ᶠ w in 𝓝[≠] z, Complex.cos w ≠ 0 := by
  have hd : deriv Complex.cos z ≠ 0 := by
    rw [Complex.deriv_cos]
    rcases Complex.cos_eq_zero_iff_sin_eq.mp hz with h | h <;> simp [h]
  rcases (Complex.differentiable_cos.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have heq : Complex.cos =ᶠ[𝓝 z] fun _ => 0 := h
    have hd0 : deriv Complex.cos z = 0 := by
      rw [heq.deriv_eq]
      simp
    exact hd hd0
  · exact h

/-- The removable cosine quotient is complex differentiable at every point. -/
theorem differentiableAt_cosQuotient (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hzeros : ∀ z, Complex.cos z = 0 → G z = 0) (z : ℂ) :
    DifferentiableAt ℂ (cosQuotient G) z := by
  by_cases hz : Complex.cos z = 0
  · have hd : deriv Complex.cos z ≠ 0 := by
      rw [Complex.deriv_cos]
      rcases Complex.cos_eq_zero_iff_sin_eq.mp hz with h | h <;> simp [h]
    have hne0 := cos_eventually_ne_zero_of_eq_zero hz
    have hratio : (fun w => G w / Complex.cos w) =ᶠ[𝓝[≠] z]
        fun w => dslope G z w / dslope Complex.cos z w := by
      filter_upwards [hne0, self_mem_nhdsWithin] with w hw hwz
      have hwz' : w ≠ z := by simpa using hwz
      rw [dslope_of_ne G hwz', dslope_of_ne Complex.cos hwz']
      simp only [slope_def_field, hzeros z hz, hz, sub_zero]
      field_simp [sub_ne_zero.mpr hwz', hw]
    have hdsG : Differentiable ℂ (dslope G z) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (by simp)).mpr hG.differentiableOn
    have hdsC : Differentiable ℂ (dslope Complex.cos z) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (by simp)).mpr
        Complex.differentiable_cos.differentiableOn
    have hlimRatio : Tendsto (fun w => dslope G z w / dslope Complex.cos z w)
        (𝓝[≠] z) (𝓝 (deriv G z / deriv Complex.cos z)) := by
      have hnum : Tendsto (dslope G z) (𝓝[≠] z) (𝓝 (dslope G z z)) :=
        (hdsG z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hden : Tendsto (dslope Complex.cos z) (𝓝[≠] z)
          (𝓝 (dslope Complex.cos z z)) :=
        (hdsC z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hbz : dslope Complex.cos z z ≠ 0 := by simpa [dslope_same] using hd
      change Tendsto (dslope G z / dslope Complex.cos z) (𝓝[≠] z)
        (𝓝 (deriv G z / deriv Complex.cos z))
      simpa [dslope_same] using hnum.div hden hbz
    have hlim : Tendsto (fun w => G w / Complex.cos w) (𝓝[≠] z)
        (𝓝 (deriv G z / deriv Complex.cos z)) :=
      hlimRatio.congr' hratio.symm
    have hne := hne0
    rw [eventually_nhdsWithin_iff] at hne
    have hs : {w : ℂ | w ≠ z → Complex.cos w ≠ 0} ∈ 𝓝 z := by
      change ∀ᶠ w in 𝓝 z, w ≠ z → Complex.cos w ≠ 0
      simpa only [Set.mem_compl_singleton_iff] using hne
    have hdOn : DifferentiableOn ℂ (fun w => G w / Complex.cos w)
        ({w : ℂ | w ≠ z → Complex.cos w ≠ 0} \ {z}) := by
      intro w hw
      have hwz : w ≠ z := by simpa using hw.2
      exact ((hG w).fun_div (Complex.differentiable_cos w) (hw.1 hwz)).differentiableWithinAt
    have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] z)
        (norm ∘ fun w => G w / Complex.cos w - G z / Complex.cos z) := by
      simpa [hz, Function.comp_def] using hlim.norm.isBoundedUnder_le
    have ho : (fun w => G w / Complex.cos w - G z / Complex.cos z) =o[𝓝[≠] z]
        fun w => (w - z)⁻¹ :=
      Filter.IsBoundedUnder.isLittleO_sub_self_inv hb
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO hs hdOn ho
    have hupdAt : DifferentiableAt ℂ
        (update (fun w => G w / Complex.cos w) z
          (limUnder (𝓝[≠] z) (fun w => G w / Complex.cos w))) z :=
      hupd.differentiableAt hs
    refine hupdAt.congr_of_eventuallyEq ?_
    filter_upwards [hs] with w hw
    by_cases hwz : w = z
    · subst w
      simp [cosQuotient]
    · rw [Function.update_of_ne hwz]
      exact cosQuotient_eq_div G hG (hw hwz)
  · have hev : ∀ᶠ w in 𝓝 z, Complex.cos w ≠ 0 :=
      Complex.continuous_cos.continuousAt.eventually_ne hz
    have hdiff : DifferentiableAt ℂ (fun w => G w / Complex.cos w) z :=
      (hG z).fun_div (Complex.differentiable_cos z) hz
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    exact cosQuotient_eq_div G hG hw

/-- The removable cosine quotient is an entire function. -/
theorem differentiable_cosQuotient (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hzeros : ∀ z, Complex.cos z = 0 → G z = 0) : Differentiable ℂ (cosQuotient G) :=
  differentiableAt_cosQuotient G hG hzeros

end Sine
