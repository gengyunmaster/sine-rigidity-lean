module

public import Proof.ConvolutionAEEq
public import Proof.BandCutoff
public import Proof.ExponentialEnvelope
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology Complex ContDiff

public section

noncomputable section

namespace Sine

/-- The entire convolution associated with a standard cutoff supported inside `[-B,B]`. -/
@[expose] def bandConvolution (B : ℝ) (hB : 1 < B) (f : ℝ → ℂ) : ℂ → ℂ :=
  smoothConvolution (-integrationRadius B) (integrationRadius B) (bandCutoff B hB) f

lemma differentiable_bandConvolution {B : ℝ} (hB : 1 < B) {f : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) :
    Differentiable ℂ (bandConvolution B hB f) := by
  apply differentiable_smoothConvolution (a := -integrationRadius B) (b := integrationRadius B)
    (by linarith [one_lt_integrationRadius hB])
    (bandCutoff_contDiff_one B hB) (bandCutoff_deriv_contDiff_one B hB)
    (bandCutoff_zero_integrationRadius_left B hB) (bandCutoff_zero_integrationRadius_right B hB)
    (bandCutoff_deriv_integrationRadius_left B hB) (bandCutoff_deriv_integrationRadius_right B hB)
    (bandCutoff_mul_I_contDiff_one B hB) (bandCutoff_mul_I_deriv_contDiff_one B hB)
    (bandCutoff_mul_I_integrationRadius_left B hB) (bandCutoff_mul_I_integrationRadius_right B hB)
    (bandCutoff_mul_I_deriv_integrationRadius_left B hB)
    (bandCutoff_mul_I_deriv_integrationRadius_right B hB) hfm hfb

lemma ae_bandConvolution_eq {B : ℝ} (hB : 1 < B) {f : ℝ → ℂ}
    (hf : IsUnitBandlimited f) (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) :
    ∀ᵐ x : ℝ, f x = bandConvolution B hB f (x : ℂ) := by
  apply ae_smoothConvolution_eq (a := -integrationRadius B) (b := integrationRadius B)
    (c := -cutoffRadius B) (d := cutoffRadius B) hf hfm hfb
    (bandCutoff_temperateGrowth B hB) (bandCutoff_integrable B hB) (bandCutoff_continuous B hB)
    (fun _ hx => bandCutoff_zero_integrationRadius_outside hB hx)
    (bandCutoff_contDiff_one B hB) (bandCutoff_deriv_contDiff_one B hB)
    (bandCutoff_zero_integrationRadius_left B hB) (bandCutoff_zero_integrationRadius_right B hB)
    (bandCutoff_deriv_integrationRadius_left B hB) (bandCutoff_deriv_integrationRadius_right B hB)
    (by linarith [one_lt_integrationRadius hB]) (by linarith [cutoffRadius_gt_one hB])
    (cutoffRadius_gt_one hB) (bandCutoff_one_on_inner hB)
    (bandCutoff_mul_I_contDiff_one B hB) (bandCutoff_mul_I_deriv_contDiff_one B hB)
    (bandCutoff_mul_I_integrationRadius_left B hB) (bandCutoff_mul_I_integrationRadius_right B hB)
    (bandCutoff_mul_I_deriv_integrationRadius_left B hB)
    (bandCutoff_mul_I_deriv_integrationRadius_right B hB)

lemma norm_bandConvolution_real_le {B : ℝ} (hB : 1 < B) {f : ℝ → ℂ}
    (hf : IsUnitBandlimited f) (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (x : ℝ) : ‖bandConvolution B hB f (x : ℂ)‖ ≤ 1 := by
  have hcont : Continuous fun x : ℝ => ‖bandConvolution B hB f (x : ℂ)‖ :=
    ((differentiable_bandConvolution hB hfm hfb).continuous.comp Complex.continuous_ofReal).norm
  have hae : {x : ℝ | ‖bandConvolution B hB f (x : ℂ)‖ ≤ 1} =ᵐ[volume] Set.univ := by
    filter_upwards [ae_bandConvolution_eq hB hf hfm hfb] with x hx
    simp only [mem_univ, iff_true]
    rw [← hx]
    exact hfb x
  have huniv := (isClosed_le hcont continuous_const).ae_eq_univ_iff_eq.mp hae
  exact Set.eq_univ_iff_forall.mp huniv x

/-- Entire functions agreeing on the real line agree on the whole complex plane. -/
theorem entire_eq_of_eq_on_real {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hreal : ∀ x : ℝ, F (x : ℂ) = G (x : ℂ)) : F = G := by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
    (hF.differentiableOn.analyticOnNhd isOpen_univ) (hG.differentiableOn.analyticOnNhd isOpen_univ)
  have hrealFreq : ∃ᶠ x : ℝ in 𝓝[≠] 0, F (x : ℂ) = G (x : ℂ) := .of_forall hreal
  have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact hmap.frequently hrealFreq

lemma bandConvolution_eq {B D : ℝ} (hB : 1 < B) (hD : 1 < D) {f : ℝ → ℂ}
    (hf : IsUnitBandlimited f) (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) :
    bandConvolution B hB f = bandConvolution D hD f := by
  apply entire_eq_of_eq_on_real (differentiable_bandConvolution hB hfm hfb)
    (differentiable_bandConvolution hD hfm hfb)
  intro x
  have hae : (fun x : ℝ => bandConvolution B hB f (x : ℂ)) =ᵐ[volume]
      fun x : ℝ => bandConvolution D hD f (x : ℂ) := by
    filter_upwards [ae_bandConvolution_eq hB hf hfm hfb, ae_bandConvolution_eq hD hf hfm hfb]
      with x hxB hxD
    rw [← hxB, ← hxD]
  exact congrFun (Measure.eq_of_ae_eq hae
    ((differentiable_bandConvolution hB hfm hfb).continuous.comp Complex.continuous_ofReal)
    ((differentiable_bandConvolution hD hfm hfb).continuous.comp Complex.continuous_ofReal)) x

/-- A canonical entire representative of a bounded unit-bandlimited function. -/
@[expose] def entireRepresentative (f : ℝ → ℂ) : ℂ → ℂ := bandConvolution 2 (by norm_num) f

lemma differentiable_entireRepresentative {f : ℝ → ℂ} (hfm : AEStronglyMeasurable f volume)
    (hfb : ∀ t, ‖f t‖ ≤ 1) : Differentiable ℂ (entireRepresentative f) :=
  differentiable_bandConvolution (by norm_num) hfm hfb

lemma ae_entireRepresentative_eq {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) :
    ∀ᵐ x : ℝ, f x = entireRepresentative f (x : ℂ) :=
  ae_bandConvolution_eq (by norm_num) hf hfm hfb

lemma norm_entireRepresentative_real_le {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) (x : ℝ) :
    ‖entireRepresentative f (x : ℂ)‖ ≤ 1 :=
  norm_bandConvolution_real_le (by norm_num) hf hfm hfb x

/-- The constant in the exponential bound for a standard cutoff convolution. -/
def bandConvolutionBound (B : ℝ) (hB : 1 < B) : ℝ :=
  2 * ((∫ t in -integrationRadius B..integrationRadius B, ‖bandCutoff B hB t‖) +
    (∫ t in -integrationRadius B..integrationRadius B,
      ‖deriv (deriv (bandCutoff B hB)) t‖))

lemma bandConvolutionBound_nonneg (B : ℝ) (hB : 1 < B) : 0 ≤ bandConvolutionBound B hB := by
  have hR : -integrationRadius B ≤ integrationRadius B := by
    linarith [one_lt_integrationRadius hB]
  have h0 : 0 ≤ ∫ t in -integrationRadius B..integrationRadius B, ‖bandCutoff B hB t‖ :=
    intervalIntegral.integral_nonneg hR (fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ∫ t in -integrationRadius B..integrationRadius B,
      ‖deriv (deriv (bandCutoff B hB)) t‖ :=
    intervalIntegral.integral_nonneg hR (fun _ _ => norm_nonneg _)
  dsimp [bandConvolutionBound]
  positivity

lemma norm_bandConvolution_le {B : ℝ} (hB : 1 < B) {f : ℝ → ℂ} (hfb : ∀ t, ‖f t‖ ≤ 1)
    (z : ℂ) : ‖bandConvolution B hB f z‖ ≤ bandConvolutionBound B hB *
      Real.exp (integrationRadius B * |z.im|) := by
  have hR : -integrationRadius B ≤ integrationRadius B := by
    linarith [one_lt_integrationRadius hB]
  change ‖smoothConvolution (-integrationRadius B) (integrationRadius B) (bandCutoff B hB) f z‖ ≤ _
  simpa [bandConvolutionBound, abs_of_pos (by linarith [one_lt_integrationRadius hB] :
    0 < integrationRadius B)] using
    norm_smoothConvolution_le hR (bandCutoff_contDiff_one B hB)
      (bandCutoff_deriv_contDiff_one B hB) (bandCutoff_zero_integrationRadius_left B hB)
      (bandCutoff_zero_integrationRadius_right B hB) (bandCutoff_deriv_integrationRadius_left B hB)
      (bandCutoff_deriv_integrationRadius_right B hB) hfb z

lemma entireRepresentative_approx {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖entireRepresentative f z‖ ≤
      C * Real.exp ((1 + ε) * |z.im|) := by
  let B : ℝ := 1 + ε / 4
  have hB : 1 < B := by dsimp [B]; linarith
  let C : ℝ := 1 + bandConvolutionBound B hB
  have hC : 0 < C := by
    dsimp [C]
    linarith [bandConvolutionBound_nonneg B hB]
  refine ⟨C, hC, fun z => ?_⟩
  have hR : integrationRadius B ≤ 1 + ε := by
    dsimp [integrationRadius, B]
    linarith
  have heq : bandConvolution B hB f = entireRepresentative f :=
    bandConvolution_eq hB (by norm_num) hf hfm hfb
  rw [← heq]
  calc
    ‖bandConvolution B hB f z‖ ≤ bandConvolutionBound B hB *
        Real.exp (integrationRadius B * |z.im|) := norm_bandConvolution_le hB hfb z
    _ ≤ C * Real.exp (integrationRadius B * |z.im|) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      dsimp [C]
      linarith
    _ ≤ C * Real.exp ((1 + ε) * |z.im|) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR (abs_nonneg _))

lemma norm_entireRepresentative_le {f : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1) (z : ℂ) :
    ‖entireRepresentative f z‖ ≤ Real.exp |z.im| :=
  unit_envelope_of_approx (entireRepresentative f) (differentiable_entireRepresentative hfm hfb)
    (norm_entireRepresentative_real_le hf hfm hfb) (entireRepresentative_approx hf hfm hfb) z

end Sine
