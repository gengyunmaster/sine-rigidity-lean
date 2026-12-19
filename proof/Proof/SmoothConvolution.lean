module

public import Proof.TransformRealDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

open Filter MeasureTheory Set Metric
open scoped Topology Complex Interval

public section

noncomputable section

namespace Sine

/-- The forward Fourier-Laplace kernel on the complex plane. -/
@[expose] def smoothKernel (a b : ℝ) (χ : ℝ → ℂ) (w : ℂ) : ℂ :=
  finiteFourierLaplace a b χ (-w)

/-- Convolution of a function with a translated smooth Fourier-Laplace kernel. -/
@[expose] def smoothConvolution (a b : ℝ) (χ f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, f t * smoothKernel a b χ ((t : ℂ) - z)

lemma continuous_smoothKernel {a b : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ) :
    Continuous (smoothKernel a b χ) := by
  exact (differentiable_finiteFourierLaplace hχ).continuous.comp continuous_neg

/-- The derivative of a translated smooth kernel with respect to the convolution parameter. -/
theorem hasDerivAt_smoothKernel_sub {a b : ℝ} {χ : ℝ → ℂ} (hχ : Continuous χ) (t : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => smoothKernel a b χ ((t : ℂ) - z))
      (smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z)) z := by
  have h := hasDerivAt_finiteFourierLaplace (a := a) (b := b) hχ (z - (t : ℂ))
  have hcomp := h.comp z ((hasDerivAt_id z).sub_const (t : ℂ))
  simpa [smoothKernel, Function.comp_def, neg_sub] using hcomp

private lemma norm_smoothKernel_le_aux {a b : ℝ} (hab : a ≤ b) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) (w : ℂ) :
    ‖smoothKernel a b χ w‖ ≤
      4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
        Real.exp ((max |a| |b|) * |w.im|) / (1 + |w.re|) ^ 2 := by
  simpa [smoothKernel] using norm_finiteFourierLaplace_le_real_denominator hab hχ hχd ha hb hda hdb (-w)

/-- A uniform kernel bound for parameters in the unit ball around `z₀`. -/
theorem norm_smoothKernel_uniform {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (hgd : ContDiff ℝ 1 (deriv g)) (ha : g a = 0) (hb : g b = 0)
    (hda : deriv g a = 0) (hdb : deriv g b = 0) (z₀ z : ℂ) (hz : z ∈ ball z₀ 1) (t : ℝ) :
    ‖smoothKernel a b g ((t : ℂ) - z)‖ ≤
      16 * ((∫ s in a..b, ‖g s‖) + (∫ s in a..b, ‖deriv (deriv g) s‖)) *
        Real.exp ((max |a| |b|) * (|z₀.im| + 1)) * ((1 + |t - z₀.re|) ^ 2)⁻¹ := by
  let A : ℝ := (∫ s in a..b, ‖g s‖) + (∫ s in a..b, ‖deriv (deriv g) s‖)
  let C : ℝ := 4 * A * Real.exp ((max |a| |b|) * (|z₀.im| + 1))
  have hA : 0 ≤ A := by
    dsimp [A]
    have h0 : 0 ≤ ∫ s in a..b, ‖g s‖ :=
      intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
    have h2 : 0 ≤ ∫ s in a..b, ‖deriv (deriv g) s‖ :=
      intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hznorm : ‖z - z₀‖ < 1 := by rwa [mem_ball_iff_norm] at hz
  have him : |z.im| ≤ |z₀.im| + 1 := by
    have hi := Complex.abs_im_le_norm (z - z₀)
    simp only [Complex.sub_im] at hi
    have htri : |z.im| ≤ |z.im - z₀.im| + |z₀.im| := by
      simpa using abs_add_le (z.im - z₀.im) z₀.im
    linarith
  have hre : |z.re - z₀.re| ≤ 1 := by
    have hr := Complex.abs_re_le_norm (z - z₀)
    simp only [Complex.sub_re] at hr
    linarith
  have hre' : |t - z₀.re| ≤ |t - z.re| + 1 := by
    have htri := abs_add_le (t - z.re) (z.re - z₀.re)
    have heq : t - z₀.re = (t - z.re) + (z.re - z₀.re) := by ring
    rw [heq]
    exact htri.trans (add_le_add_right hre _)
  have hsum : 1 + |t - z₀.re| ≤ 2 * (1 + |t - z.re|) := by
    nlinarith [abs_nonneg (t - z.re)]
  have hDsq : (1 + |t - z₀.re|) ^ 2 ≤ 4 * (1 + |t - z.re|) ^ 2 := by
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 1 + |t - z₀.re|)
      (by positivity : 0 ≤ 2 * (1 + |t - z.re|))).mpr hsum
    nlinarith
  have hDz : 0 < (1 + |t - z.re|) ^ 2 := sq_pos_of_pos (by positivity)
  have hD0 : 0 < (1 + |t - z₀.re|) ^ 2 := sq_pos_of_pos (by positivity)
  have h := norm_smoothKernel_le_aux hab hg hgd ha hb hda hdb ((t : ℂ) - z)
  have hexp : Real.exp ((max |a| |b|) * |((t : ℂ) - z).im|) ≤
      Real.exp ((max |a| |b|) * (|z₀.im| + 1)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ max |a| |b|)
    simpa using him
  have h1 : ‖smoothKernel a b g ((t : ℂ) - z)‖ ≤ C / (1 + |t - z.re|) ^ 2 := by
    apply h.trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * A)
  have h2 : C / (1 + |t - z.re|) ^ 2 ≤ 4 * C / (1 + |t - z₀.re|) ^ 2 := by
    apply (div_le_div_iff₀ hDz hD0).mpr
    calc
      C * (1 + |t - z₀.re|) ^ 2 ≤ C * (4 * (1 + |t - z.re|) ^ 2) :=
        mul_le_mul_of_nonneg_left hDsq hC
      _ = (4 * C) * (1 + |t - z.re|) ^ 2 := by ring
  calc
    _ ≤ C / (1 + |t - z.re|) ^ 2 := h1
    _ ≤ 4 * C / (1 + |t - z₀.re|) ^ 2 := h2
    _ = _ := by dsimp [C, A]; ring

lemma norm_smoothKernel_le {a b : ℝ} (hab : a ≤ b) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) (w : ℂ) :
    ‖smoothKernel a b χ w‖ ≤
      4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
        Real.exp ((max |a| |b|) * |w.im|) / (1 + |w.re|) ^ 2 := by
  simpa [smoothKernel] using norm_finiteFourierLaplace_le_real_denominator hab hχ hχd ha hb hda hdb (-w)

lemma integrable_inv_one_add_abs_sq_sub (c : ℝ) :
    Integrable fun t : ℝ => ((1 + |t - c|) ^ 2)⁻¹ := by
  have hmajor : Integrable fun t : ℝ => (1 + (t - c) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_right c
  apply Integrable.mono' hmajor (by fun_prop)
  filter_upwards with t
  have hsq : 1 + (t - c) ^ 2 ≤ (1 + |t - c|) ^ 2 := by
    nlinarith [sq_abs (t - c), abs_nonneg (t - c)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa [one_div] using one_div_le_one_div_of_le
    (show 0 < 1 + (t - c) ^ 2 by positivity) hsq

/-- Fixed-parameter integrability of the smooth convolution integrand. -/
theorem integrable_smoothConvolution_integrand {a b : ℝ} (hab : a ≤ b) {χ f : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0)
    (hfm : AEStronglyMeasurable f volume) (hf : ∀ t, ‖f t‖ ≤ 1) (z : ℂ) :
    Integrable fun t : ℝ => f t * smoothKernel a b χ ((t : ℂ) - z) := by
  let K : ℝ := 4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
    Real.exp ((max |a| |b|) * |z.im|)
  have hK : 0 ≤ K := by
    dsimp [K]
    have h0 : 0 ≤ ∫ t in a..b, ‖χ t‖ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∫ t in a..b, ‖deriv (deriv χ) t‖ :=
      intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    positivity
  have hmajor : Integrable fun t : ℝ => K * ((1 + |t - z.re|) ^ 2)⁻¹ :=
    (integrable_inv_one_add_abs_sq_sub z.re).const_mul K
  have hk : Continuous fun t : ℝ => smoothKernel a b χ ((t : ℂ) - z) :=
    (continuous_smoothKernel hχ.continuous).comp (by fun_prop)
  apply Integrable.mono' hmajor (hfm.mul hk.aestronglyMeasurable)
  filter_upwards with t
  have hbound : ‖smoothKernel a b χ ((t : ℂ) - z)‖ ≤ K * ((1 + |t - z.re|) ^ 2)⁻¹ := by
    have h := norm_smoothKernel_le hab hχ hχd ha hb hda hdb ((t : ℂ) - z)
    simpa [K, div_eq_mul_inv, Complex.sub_re, Complex.sub_im, abs_sub_comm] using h
  change ‖f t * smoothKernel a b χ ((t : ℂ) - z)‖ ≤ _
  rw [norm_mul]
  calc
    ‖f t‖ * ‖smoothKernel a b χ ((t : ℂ) - z)‖ ≤
        1 * (K * ((1 + |t - z.re|) ^ 2)⁻¹) :=
      mul_le_mul (hf t) hbound (norm_nonneg _) zero_le_one
    _ = K * ((1 + |t - z.re|) ^ 2)⁻¹ := one_mul _

/-- The real-line restriction of a smooth kernel is integrable. -/
theorem integrable_smoothKernel_real {a b : ℝ} (hab : a ≤ b) {χ : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) :
    Integrable (fun x : ℝ => smoothKernel a b χ (x : ℂ)) volume := by
  let K : ℝ := 4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖))
  have hmajor : Integrable fun x : ℝ => K * ((1 + |x|) ^ 2)⁻¹ := by
    simpa using (integrable_inv_one_add_abs_sq_sub 0).const_mul K
  have hcont : Continuous fun x : ℝ => smoothKernel a b χ (x : ℂ) :=
    (continuous_smoothKernel hχ.continuous).comp Complex.continuous_ofReal
  apply Integrable.mono' hmajor hcont.aestronglyMeasurable
  filter_upwards with x
  have h := norm_smoothKernel_le hab hχ hχd ha hb hda hdb (x : ℂ)
  simpa [K, div_eq_mul_inv] using h

/-- Smooth convolutions are entire when the original and derivative kernels satisfy the decay hypotheses. -/
theorem differentiable_smoothConvolution {a b : ℝ} (hab : a ≤ b) {χ f : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0)
    (hg : ContDiff ℝ 1 (fun s => χ s * (Complex.I * s)))
    (hgd : ContDiff ℝ 1 (deriv fun s => χ s * (Complex.I * s)))
    (hga : (fun s => χ s * (Complex.I * s)) a = 0)
    (hgb : (fun s => χ s * (Complex.I * s)) b = 0)
    (hgda : deriv (fun s => χ s * (Complex.I * s)) a = 0)
    (hgdb : deriv (fun s => χ s * (Complex.I * s)) b = 0)
    (hfm : AEStronglyMeasurable f volume) (hf : ∀ t, ‖f t‖ ≤ 1) :
    Differentiable ℂ (smoothConvolution a b χ f) := by
  intro z₀
  let K : ℝ := 16 *
    ((∫ s in a..b, ‖(fun s => χ s * (Complex.I * s)) s‖) +
      (∫ s in a..b, ‖deriv (deriv fun s => χ s * (Complex.I * s)) s‖)) *
    Real.exp ((max |a| |b|) * (|z₀.im| + 1))
  have hmajor : Integrable fun t : ℝ => K * ((1 + |t - z₀.re|) ^ 2)⁻¹ :=
    (integrable_inv_one_add_abs_sq_sub z₀.re).const_mul K
  have hmeas (z : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => f t * smoothKernel a b χ ((t : ℂ) - z)) volume :=
    hfm.mul ((continuous_smoothKernel hχ.continuous).comp (by fun_prop)).aestronglyMeasurable
  have hmeasDeriv : AEStronglyMeasurable
      (fun t : ℝ => f t * smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z₀)) volume :=
    hfm.mul ((continuous_smoothKernel hg.continuous).comp (by fun_prop)).aestronglyMeasurable
  have hInt : HasDerivAt
      (fun z : ℂ => ∫ t : ℝ, f t * smoothKernel a b χ ((t : ℂ) - z))
      (∫ t : ℝ, f t * smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z₀)) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t => f t * smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z))
      (bound := fun t => K * ((1 + |t - z₀.re|) ^ 2)⁻¹)
      (ball_mem_nhds z₀ one_pos)
      (.of_forall hmeas)
      (integrable_smoothConvolution_integrand hab hχ hχd ha hb hda hdb hfm hf z₀)
      hmeasDeriv
      (.of_forall fun t z hz => ?_)
      hmajor
      (.of_forall fun t z _ => ?_)).2
    · have hk := norm_smoothKernel_uniform hab hg hgd hga hgb hgda hgdb z₀ z hz t
      change ‖f t * smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z)‖ ≤ _
      rw [norm_mul]
      calc
        ‖f t‖ * ‖smoothKernel a b (fun s => χ s * (Complex.I * s)) ((t : ℂ) - z)‖ ≤
            1 * (K * ((1 + |t - z₀.re|) ^ 2)⁻¹) :=
          mul_le_mul (hf t) (by simpa [K] using hk) (norm_nonneg _) zero_le_one
        _ = K * ((1 + |t - z₀.re|) ^ 2)⁻¹ := one_mul _
    · exact (hasDerivAt_smoothKernel_sub (a := a) (b := b) hχ.continuous t z).const_mul (f t)
  have h := hInt.const_mul (2 * Real.pi : ℂ)⁻¹
  change DifferentiableAt ℂ (fun z : ℂ => (2 * Real.pi : ℂ)⁻¹ *
    ∫ t : ℝ, f t * smoothKernel a b χ ((t : ℂ) - z)) z₀
  exact h.differentiableAt

lemma integral_inv_one_add_abs_sq_sub_le (c : ℝ) :
    (∫ t : ℝ, ((1 + |t - c|) ^ 2)⁻¹) ≤ Real.pi := by
  have hfi := integrable_inv_one_add_abs_sq_sub c
  have hmajor : Integrable fun t : ℝ => (1 + (t - c) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_right c
  calc
    (∫ t : ℝ, ((1 + |t - c|) ^ 2)⁻¹) ≤ ∫ t : ℝ, (1 + (t - c) ^ 2)⁻¹ := by
      apply integral_mono hfi hmajor
      intro t
      have hsq : 1 + (t - c) ^ 2 ≤ (1 + |t - c|) ^ 2 := by
        nlinarith [sq_abs (t - c), abs_nonneg (t - c)]
      simpa [one_div] using one_div_le_one_div_of_le
        (show 0 < 1 + (t - c) ^ 2 by positivity) hsq
    _ = Real.pi := by
      rw [integral_sub_right_eq_self (μ := volume) (fun x : ℝ => (1 + x ^ 2)⁻¹) c]
      exact integral_univ_inv_one_add_sq

/-- The smooth convolution has exponential growth in the imaginary direction only. -/
theorem norm_smoothConvolution_le {a b : ℝ} (hab : a ≤ b) {χ f : ℝ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχd : ContDiff ℝ 1 (deriv χ)) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) (hf : ∀ t, ‖f t‖ ≤ 1) (z : ℂ) :
    ‖smoothConvolution a b χ f z‖ ≤
      2 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
        Real.exp ((max |a| |b|) * |z.im|) := by
  let K : ℝ := 4 * ((∫ t in a..b, ‖χ t‖) + (∫ t in a..b, ‖deriv (deriv χ) t‖)) *
    Real.exp ((max |a| |b|) * |z.im|)
  have hK : 0 ≤ K := by
    dsimp [K]
    have h0 : 0 ≤ ∫ t in a..b, ‖χ t‖ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∫ t in a..b, ‖deriv (deriv χ) t‖ :=
      intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
    positivity
  have hmajor : Integrable fun t : ℝ => K * ((1 + |t - z.re|) ^ 2)⁻¹ :=
    (integrable_inv_one_add_abs_sq_sub z.re).const_mul K
  have hInt : ‖∫ t : ℝ, f t * smoothKernel a b χ ((t : ℂ) - z)‖ ≤ K * Real.pi := by
    calc
      _ ≤ ∫ t : ℝ, K * ((1 + |t - z.re|) ^ 2)⁻¹ := by
        apply norm_integral_le_of_norm_le hmajor
        filter_upwards with t
        have hbound : ‖smoothKernel a b χ ((t : ℂ) - z)‖ ≤ K * ((1 + |t - z.re|) ^ 2)⁻¹ := by
          have h := norm_smoothKernel_le hab hχ hχd ha hb hda hdb ((t : ℂ) - z)
          simpa [K, div_eq_mul_inv, Complex.sub_re, Complex.sub_im, abs_sub_comm] using h
        change ‖f t * smoothKernel a b χ ((t : ℂ) - z)‖ ≤ _
        rw [norm_mul]
        calc
          _ ≤ 1 * (K * ((1 + |t - z.re|) ^ 2)⁻¹) :=
            mul_le_mul (hf t) hbound (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      _ = K * ∫ t : ℝ, ((1 + |t - z.re|) ^ 2)⁻¹ := by rw [integral_const_mul]
      _ ≤ K * Real.pi := mul_le_mul_of_nonneg_left (integral_inv_one_add_abs_sq_sub_le z.re) hK
  have hconst : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  rw [smoothConvolution, norm_mul, hconst]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, f t * smoothKernel a b χ ((t : ℂ) - z)‖ ≤
        (2 * Real.pi)⁻¹ * (K * Real.pi) :=
      mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr (by positivity))
    _ = K / 2 := by field_simp [Real.pi_ne_zero]
    _ = _ := by dsimp [K]; ring

end Sine
