import Proof.RegularizedQuotient
import Proof.PoleIntegral

open Filter Finset Metric
open scoped Topology BigOperators

set_option maxHeartbeats 800000

noncomputable section

namespace Sine

private lemma circleIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (r : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) 0 r) :
    circleIntegral (fun z => ∑ i ∈ s, f i z) 0 r = ∑ i ∈ s, circleIntegral (f i) 0 r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    have hsum : CircleIntegrable (fun z => ∑ j ∈ s, f j z) 0 r := by
      have heq : (∑ j ∈ s, f j) = fun z => ∑ j ∈ s, f j z := by
        funext z
        exact Finset.sum_apply z s f
      rw [← heq]
      exact CircleIntegrable.sum s hs
    simp only [sum_insert hi]
    rw [circleIntegral.integral_add (hf i (mem_insert_self _ _)) hsum, ih hs]

/-- The finite Riesz interpolation identity, with an explicit circular-contour error. -/
theorem bernstein_finite_residue_estimate (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (n : ℕ) (hn : 1 ≤ n) :
    ‖deriv F 0 + ∑ a ∈ bernNodes n, F a / deriv Complex.cos a / a ^ 2‖ ≤
      8 / ((n : ℝ) * Real.pi) := by
  let r : ℝ := (n : ℝ) * Real.pi
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := mul_pos hn0 Real.pi_pos
  have hreg (z : ℂ) (hz : z ∈ closedBall 0 r) :
      DifferentiableAt ℂ (regularizedCosQuotient F (bernNodes n)) z :=
    regularized_differentiableAt F hF (bernNodes n) (fun _ ha => bernNodes_cos ha) z
      (fun hcos => bernNodes_mem_of_cos_zero_closedBall hcos hz)
  have hreg' : DiffContOnCl ℂ (regularizedCosQuotient F (bernNodes n)) (ball 0 r) := by
    refine ⟨fun z hz => (hreg z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    have hcont : ContinuousOn (regularizedCosQuotient F (bernNodes n)) (closedBall 0 r) :=
      fun z hz => (hreg z hz).continuousAt.continuousWithinAt
    exact hcont.mono closure_ball_subset_closedBall
  let K : ℂ → ℂ := fun z => (z ^ 2)⁻¹ * (F z / Complex.cos z)
  let J : ℂ → ℂ := fun z => ∑ a ∈ bernNodes n, (z ^ 2)⁻¹ * polePart F a z
  have hnorm (z : ℂ) (hz : z ∈ sphere 0 r) : ‖z‖ = r := by
    simpa [mem_sphere, dist_zero_right] using hz
  have hz0 (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ 0 := by
    intro h
    have hz' := hnorm z hz
    rw [h, norm_zero] at hz'
    exact hr.ne' hz'.symm
  have hcosLower (z : ℂ) (hz : z ∈ sphere 0 r) :
      Real.exp |z.im| ≤ 8 * ‖Complex.cos z‖ :=
    exp_abs_im_le_eight_norm_cos_on_circle hn (hnorm z hz)
  have hcos (z : ℂ) (hz : z ∈ sphere 0 r) : Complex.cos z ≠ 0 := by
    intro h
    have hl := hcosLower z hz
    rw [h, norm_zero, mul_zero] at hl
    exact (not_lt_of_ge hl) (Real.exp_pos _)
  have hInt : circleIntegral
      (fun z => (1 / (z - 0) ^ 2) • regularizedCosQuotient F (bernNodes n) z) 0 r =
      circleIntegral (K - J) 0 r := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hzA : z ∉ bernNodes n := fun h =>
      sphere_disjoint_ball.ne_of_mem hz (bernNodes_ball h) rfl
    simp only [regularizedCosQuotient, if_neg hzA, sub_zero, one_div, zpow_ofNat,
      smul_eq_mul, Pi.sub_apply, K, J, Finset.mul_sum, mul_sub]
  have hCauchy : deriv (regularizedCosQuotient F (bernNodes n)) 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (K - J) 0 r := by
    have hf := hreg'.deriv_eq_smul_circleIntegral hr
    rw [hInt, smul_eq_mul] at hf
    rw [hf]
    field_simp [Real.pi_ne_zero]
  have hKi : CircleIntegrable K 0 r := by
    have h1 : ContinuousOn (fun z : ℂ => (z ^ 2)⁻¹) (sphere 0 r) :=
      (continuousOn_id.pow 2).inv₀ fun z hz => pow_ne_zero _ (hz0 z hz)
    have h2 : ContinuousOn (fun z : ℂ => F z / Complex.cos z) (sphere 0 r) :=
      hF.continuous.continuousOn.div Complex.continuous_cos.continuousOn hcos
    exact (h1.mul h2).circleIntegrable hr.le
  have hpole (a : ℂ) (ha : a ∈ bernNodes n) :
      CircleIntegrable (fun z => (z ^ 2)⁻¹ * polePart F a z) 0 r ∧
      circleIntegral (fun z => (z ^ 2)⁻¹ * polePart F a z) 0 r = 0 := by
    have ha' : a ∈ ball 0 r := bernNodes_ball ha
    exact ⟨by simpa [polePart] using weighted_pole_circleIntegrable ha' (F a / deriv Complex.cos a),
      by simpa [polePart] using
        weighted_pole_circleIntegral ha' (bernNodes_nonzero ha) (F a / deriv Complex.cos a)⟩
  have hJi : CircleIntegrable J 0 r := by
    have heq : (∑ a ∈ bernNodes n, fun z => (z ^ 2)⁻¹ * polePart F a z) = J := by
      funext z
      exact Finset.sum_apply z (bernNodes n) _
    rw [← heq]
    exact CircleIntegrable.sum (bernNodes n) fun a ha => (hpole a ha).1
  have hJ0 : circleIntegral J 0 r = 0 := by
    dsimp [J]
    rw [circleIntegral_sum (bernNodes n) _ r fun a ha => (hpole a ha).1]
    exact sum_eq_zero fun a ha => (hpole a ha).2
  rw [show K - J = (fun z => K z - J z) by rfl,
    circleIntegral.integral_sub hKi hJi, hJ0, sub_zero] at hCauchy
  rw [← regularized_deriv_zero F hF (bernNodes n) (fun _ ha => bernNodes_cos ha), hCauchy]
  have hKbound (z : ℂ) (hz : z ∈ sphere 0 r) : ‖K z‖ ≤ 8 / r ^ 2 := by
    simp only [K, norm_mul, norm_inv, norm_pow, norm_div, hnorm z hz]
    rw [show 8 / r ^ 2 = (r ^ 2)⁻¹ * 8 by ring]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg r))
    exact (div_le_iff₀ (norm_pos_iff.mpr (hcos z hz))).mpr
      ((hEnvelope z).trans (hcosLower z hz))
  calc
    _ ≤ r * (8 / r ^ 2) := by
      simpa only [smul_eq_mul] using
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hKbound
    _ = 8 / ((n : ℝ) * Real.pi) := by dsimp [r]; field_simp [hr.ne']

end Sine
