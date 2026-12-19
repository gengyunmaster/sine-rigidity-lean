import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

set_option maxHeartbeats 800000

open Metric
open scoped Topology

noncomputable section

namespace Sine

private lemma radius_pos_of_mem_ball {a : ℂ} {r : ℝ} (ha : a ∈ ball 0 r) : 0 < r := by
  have ha' : ‖a‖ < r := by simpa only [mem_ball, dist_zero_right] using ha
  exact (norm_nonneg a).trans_lt ha'

private lemma sphere_avoids_points {a : ℂ} {r : ℝ} (ha : a ∈ ball 0 r)
    {z : ℂ} (hz : z ∈ sphere 0 r) : z ≠ 0 ∧ z - a ≠ 0 := by
  have hz' : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
  have ha' : ‖a‖ < r := by simpa [mem_ball, dist_zero_right] using ha
  have hr : 0 < r := radius_pos_of_mem_ball ha
  constructor
  · intro h
    rw [h, norm_zero] at hz'
    exact hr.ne' hz'.symm
  · intro h
    have hza : z = a := sub_eq_zero.mp h
    rw [hza] at hz'
    exact ha'.ne hz'

lemma weighted_pole_circleIntegrable {a : ℂ} {r : ℝ} (ha : a ∈ ball 0 r) (c : ℂ) :
    CircleIntegrable (fun z : ℂ => (z ^ 2)⁻¹ * (c / (z - a))) 0 r := by
  have hr : 0 < r := radius_pos_of_mem_ball ha
  apply ContinuousOn.circleIntegrable hr.le
  have h1 : ContinuousOn (fun z : ℂ => (z ^ 2)⁻¹) (sphere 0 r) :=
    (continuousOn_id.pow 2).inv₀ fun z hz =>
      pow_ne_zero _ (sphere_avoids_points ha hz).1
  have h2 : ContinuousOn (fun z : ℂ => c / (z - a)) (sphere 0 r) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun z hz => (sphere_avoids_points ha hz).2
  exact h1.mul h2

/-- The weighted simple-pole contribution has zero integral over an enclosing circle. -/
lemma weighted_pole_circleIntegral {a : ℂ} {r : ℝ} (ha : a ∈ ball 0 r) (ha0 : a ≠ 0)
    (c : ℂ) : circleIntegral (fun z : ℂ => (z ^ 2)⁻¹ * (c / (z - a))) 0 r = 0 := by
  have hr : 0 < r := radius_pos_of_mem_ball ha
  let A := c / a ^ 2
  let B := c / a
  let f1 : ℂ → ℂ := fun z => A * (z - a)⁻¹
  let f2 : ℂ → ℂ := fun z => A * z⁻¹
  let f3 : ℂ → ℂ := fun z => B * (z ^ 2)⁻¹
  have hi1 : CircleIntegrable f1 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz => (sphere_avoids_points ha hz).2)
  have hi2 : CircleIntegrable f2 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul (continuousOn_id.inv₀
      fun z hz => (sphere_avoids_points ha hz).1)
  have hi3 : CircleIntegrable f3 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
      fun z hz => pow_ne_zero _ (sphere_avoids_points ha hz).1)
  have hdecomp : ∀ z ∈ sphere 0 r,
      (z ^ 2)⁻¹ * (c / (z - a)) = f1 z - f2 z - f3 z := by
    intro z hz
    have h := sphere_avoids_points ha hz
    dsimp [f1, f2, f3, A, B]
    field_simp [ha0, h.1, h.2]
    ring
  rw [circleIntegral.integral_congr hr.le hdecomp]
  rw [circleIntegral.integral_sub (f := fun z => f1 z - f2 z) (g := f3) (hi1.sub hi2) hi3,
    circleIntegral.integral_sub (f := f1) (g := f2) hi1 hi2]
  have hi1val := circleIntegral.integral_sub_inv_of_mem_ball ha
  have hi2val : circleIntegral (fun z : ℂ => z⁻¹) 0 r = 2 * (Real.pi : ℂ) * Complex.I := by
    simpa only [sub_zero] using
      (circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne')
  have hi3val : circleIntegral (fun z : ℂ => (z ^ 2)⁻¹) 0 r = 0 := by
    simpa only [sub_zero, zpow_neg, zpow_ofNat] using
      circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2 : ℤ) ≠ -1) 0 0 r
  simp only [f1, f2, f3, circleIntegral.integral_const_mul, hi1val, hi2val, hi3val,
    mul_zero, sub_self]

end Sine
