import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

open Metric
open scoped Topology

noncomputable section

namespace Sine

/-- The complex sine satisfies the unit exponential envelope. -/
theorem bernstein_sine_envelope (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp, Complex.norm_exp]
  have hp : (-z * Complex.I).re = z.im := by simp [Complex.mul_re]
  have hm : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
  rw [hp, hm]
  have h₁ := Real.exp_le_exp.mpr (le_abs_self z.im)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.im)
  linarith

private lemma real_cos_le_complex_norm (z : ℂ) : |Real.cos z.re| ≤ ‖Complex.cos z‖ := by
  have hre : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    conv_lhs => rw [← Complex.re_add_im z, Complex.cos_add_mul_I]
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re]
  calc
    |Real.cos z.re| = |Real.cos z.re| * 1 := by simp
    _ ≤ |Real.cos z.re| * |Real.cosh z.im| :=
      mul_le_mul_of_nonneg_left ((Real.one_le_cosh _).trans (le_abs_self _)) (abs_nonneg _)
    _ = |(Complex.cos z).re| := by rw [hre, abs_mul]
    _ ≤ ‖Complex.cos z‖ := Complex.abs_re_le_norm _

private lemma radial_gap {z : ℂ} {r : ℝ} (hr : 1 ≤ r) (hz : ‖z‖ = r)
    (hi : |z.im| ≤ 1) : 0 ≤ r - |z.re| ∧ r - |z.re| ≤ 1 := by
  have hre : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans_eq hz
  have hsq : r ^ 2 - |z.re| ^ 2 = |z.im| ^ 2 := by
    simpa [hz] using Complex.sq_norm_sub_sq_re z
  have hi_sq : |z.im| ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ |z.im| + 1 from by positivity)]
  have hgap : 0 ≤ r - |z.re| := sub_nonneg.mpr hre
  have hprod := mul_nonneg hgap (show 0 ≤ r + |z.re| - 1 by linarith [abs_nonneg z.re])
  exact ⟨hgap, by nlinarith only [hsq, hi_sq, hprod]⟩

private lemma exp_large_im_lower_bound {z : ℂ} (hi : 1 ≤ |z.im|) :
    Real.exp |z.im| ≤ 8 * ‖Complex.cos z‖ := by
  have hdecay : 2 * Real.exp (-|z.im|) ≤ Real.exp |z.im| := by
    have hlinear : (2 : ℝ) ≤ Real.exp (|z.im| + |z.im|) :=
      (show (2 : ℝ) ≤ |z.im| + |z.im| + 1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (|z.im| + |z.im|) * Real.exp (-|z.im|) :=
        mul_le_mul_of_nonneg_right hlinear (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnorm1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hnorm2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hcos : 2 * ‖Complex.cos z‖ =
      ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
    rw [← Complex.two_cos, norm_mul]
    norm_num
  have hdiff : Real.exp |z.im| - Real.exp (-|z.im|) ≤ 2 * ‖Complex.cos z‖ := by
    rw [hcos]
    by_cases hy : 0 ≤ z.im
    · rw [abs_of_nonneg hy, ← hnorm2, ← hnorm1, add_comm]
      simpa using norm_sub_norm_le (Complex.exp (-z * Complex.I)) (-Complex.exp (z * Complex.I))
    · rw [abs_of_neg (lt_of_not_ge hy), neg_neg, ← hnorm1, ← hnorm2]
      simpa using norm_sub_norm_le (Complex.exp (z * Complex.I)) (-Complex.exp (-z * Complex.I))
  linarith [norm_nonneg (Complex.cos z)]

/-- Cosine has a uniform exponential lower bound on the selected circles. -/
theorem exp_abs_im_le_eight_norm_cos_on_circle {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : ‖z‖ = (n : ℝ) * Real.pi) :
    Real.exp |z.im| ≤ 8 * ‖Complex.cos z‖ := by
  by_cases hi : |z.im| ≤ 1
  · have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr : (1 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
    let u := (n : ℝ) * Real.pi - |z.re|
    have hu := radial_gap hr hz hi
    have hcos_u : (1 : ℝ) / 2 ≤ Real.cos u := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos])
        (by linarith [hu.2, Real.pi_gt_three])
    have hcos_re : |Real.cos z.re| = |Real.cos u| := by
      rw [← Real.cos_abs, show |z.re| = (n : ℝ) * Real.pi - u by dsimp [u]; ring,
        Real.cos_nat_mul_pi_sub, abs_mul, abs_pow]
      norm_num
    have hcos_norm : (1 : ℝ) / 2 ≤ ‖Complex.cos z‖ := by
      rw [← abs_of_nonneg (show 0 ≤ Real.cos u by linarith)] at hcos_u
      exact (hcos_u.trans_eq hcos_re.symm).trans (real_cos_le_complex_norm z)
    have hexp := (Real.exp_le_exp.mpr hi).trans_lt Real.exp_one_lt_d9
    linarith
  · exact exp_large_im_lower_bound (lt_of_not_ge hi).le

end Sine
