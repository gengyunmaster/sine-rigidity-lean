import Proof.Interpolation
import Mathlib.Basic.Complex.BigOperators

set_option maxHeartbeats 800000

open Filter Finset Metric
open scoped Topology BigOperators

noncomputable section

namespace Sine

private def bernDeficit (F : ℂ → ℂ) (a : ℂ) : ℝ :=
  (F a / deriv Complex.cos a / a ^ 2).re + ‖a‖⁻¹ ^ 2

private theorem bernDeficit_nonneg {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n)
    (F : ℂ → ℂ) (hF : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) : 0 ≤ bernDeficit F a := by
  have hnorm := bernNodes_norm_term_le ha F hF
  have hre := (abs_le.mp (Complex.abs_re_le_norm (F a / deriv Complex.cos a / a ^ 2))).1
  dsimp [bernDeficit]
  linarith

private theorem sum_bernDeficit (F : ℂ → ℂ) (n : ℕ) :
    (∑ a ∈ bernNodes n, bernDeficit F a) =
      (∑ a ∈ bernNodes n, F a / deriv Complex.cos a / a ^ 2).re +
        ∑ a ∈ bernNodes n, ‖a‖⁻¹ ^ 2 := by
  simp only [bernDeficit, Finset.sum_add_distrib, Complex.re_sum]

private theorem sum_bernDeficit_le (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hderiv : deriv F 0 = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ a ∈ bernNodes n, bernDeficit F a) ≤ 2 * (8 / ((n : ℝ) * Real.pi)) := by
  have hfin := bernstein_finite_residue_estimate F hF hEnvelope n hn
  rw [hderiv] at hfin
  have hreF := (Complex.abs_re_le_norm
    (1 + ∑ a ∈ bernNodes n, F a / deriv Complex.cos a / a ^ 2)).trans hfin
  have hhighF := (abs_le.mp hreF).2
  simp only [Complex.add_re, Complex.one_re] at hhighF
  have hsin := bernstein_finite_residue_estimate Complex.sin Complex.differentiable_sin
    bernstein_sine_envelope n hn
  rw [Complex.deriv_sin, Complex.cos_zero, bernNodes_sine_sum] at hsin
  have hreS := (Complex.abs_re_le_norm
    (1 + -((∑ a ∈ bernNodes n, ‖a‖⁻¹ ^ 2 : ℝ) : ℂ))).trans hsin
  have hlowS := (abs_le.mp hreS).1
  simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re] at hlowS
  rw [sum_bernDeficit]
  linarith only [hhighF, hlowS]

private theorem eventually_mem_bernNodes {a : ℂ} (ha : Complex.cos a = 0) :
    ∀ᶠ n : ℕ in atTop, a ∈ bernNodes n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop atTop :=
    Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ‖a‖)] with n hn
  apply bernNodes_mem_of_cos_zero_closedBall ha
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hn

private theorem bernDeficit_eq_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hderiv : deriv F 0 = 1)
    {a : ℂ} (ha : Complex.cos a = 0) : bernDeficit F a = 0 := by
  let err := fun n : ℕ => 8 / ((n : ℝ) * Real.pi)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop atTop :=
    Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
  have he : Tendsto err atTop (𝓝 0) := ht.const_div_atTop 8
  have he2 : Tendsto (fun n => 2 * err n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul he
  have hle : bernDeficit F a ≤ 0 := by
    apply ge_of_tendsto he2
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mem_bernNodes ha] with n hn han
    exact (Finset.single_le_sum (fun b hb => bernDeficit_nonneg hb F hEnvelope) han).trans
      (sum_bernDeficit_le F hF hEnvelope hderiv n hn)
  obtain ⟨n, hn⟩ := (eventually_mem_bernNodes ha).exists
  exact le_antisymm hle (bernDeficit_nonneg hn F hEnvelope)

private theorem eq_sin_of_mem_bernNodes_of_deficit_eq_zero {n : ℕ} {a : ℂ}
    (ha : a ∈ bernNodes n) (F : ℂ → ℂ) (hF : ∀ z, ‖F z‖ ≤ Real.exp |z.im|)
    (hdef : bernDeficit F a = 0) : F a = Complex.sin a := by
  have hre : (F a / deriv Complex.cos a / a ^ 2).re = -(‖a‖⁻¹ ^ 2) := by
    dsimp [bernDeficit] at hdef
    linarith
  have hnorm := bernNodes_norm_term_le ha F hF
  have hw : 0 ≤ ‖a‖⁻¹ ^ 2 := by positivity
  have himsq : (F a / deriv Complex.cos a / a ^ 2).im ^ 2 ≤ 0 := by
    have hid := Complex.sq_norm_sub_sq_re (F a / deriv Complex.cos a / a ^ 2)
    rw [hre] at hid
    have hnormsq : ‖F a / deriv Complex.cos a / a ^ 2‖ ^ 2 ≤ (‖a‖⁻¹ ^ 2) ^ 2 := by
      nlinarith [norm_nonneg (F a / deriv Complex.cos a / a ^ 2)]
    nlinarith
  have him : (F a / deriv Complex.cos a / a ^ 2).im = 0 := by
    nlinarith [sq_nonneg (F a / deriv Complex.cos a / a ^ 2).im]
  have ht : F a / deriv Complex.cos a / a ^ 2 = -((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.neg_re, Complex.ofReal_re] using hre
    · simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero] using him
  have htrans : F a / deriv Complex.cos a / a ^ 2 =
      Complex.sin a / deriv Complex.cos a / a ^ 2 :=
    ht.trans (bernNodes_sine_term ha).symm
  have hd : deriv Complex.cos a ≠ 0 := by
    rw [Complex.deriv_cos]
    rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with h | h <;> simp [h]
  exact (div_left_inj₀ hd).mp
    ((div_left_inj₀ (pow_ne_zero 2 (bernNodes_nonzero ha))).mp htrans)

/-- Equality in the unit first-derivative bound forces the values at all cosine zeros. -/
theorem eq_sin_of_cos_zero_of_deriv_eq_one (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hderiv : deriv F 0 = 1)
    {a : ℂ} (ha : Complex.cos a = 0) : F a = Complex.sin a := by
  obtain ⟨n, hn⟩ := (eventually_mem_bernNodes ha).exists
  exact eq_sin_of_mem_bernNodes_of_deficit_eq_zero hn F hEnvelope
    (bernDeficit_eq_zero F hF hEnvelope hderiv ha)

end Sine
