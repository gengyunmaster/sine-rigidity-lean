module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Tactic

open Filter Set Asymptotics Bornology
open scoped Topology

public section

noncomputable section

namespace Sine

private theorem upper_exp_bound_of_approx (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, ‖F (x : ℂ)‖ ≤ 1)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ z, ‖F z‖ ≤ C * Real.exp ((1 + ε) * |z.im|))
    (z : ℂ) (hz : 0 ≤ z.im) : ‖F z‖ ≤ Real.exp z.im := by
  have ht : Tendsto (fun ε : ℝ => Real.exp ((1 + ε) * z.im)) (𝓝[>] 0)
      (𝓝 (Real.exp z.im)) := by
    have hcont : ContinuousAt (fun ε : ℝ => Real.exp ((1 + ε) * z.im)) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := by simpa using hε
  obtain ⟨C, hC, hbound⟩ := happrox ε hε'
  let a : ℝ := 1 + ε
  let g : ℂ → ℂ := fun w => F (Complex.I * w) * Complex.exp (-(a : ℂ) * w)
  have ha : 0 < a := by dsimp [a]; linarith
  have hg : Differentiable ℂ g := by
    dsimp [g]
    fun_prop
  have hg_bound (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ C := by
    have h := hbound (Complex.I * w)
    have him : (Complex.I * w).im = w.re := by simp [Complex.mul_im]
    rw [him, abs_of_nonneg hw] at h
    have hre : (-(a : ℂ) * w).re = -a * w.re := by simp [Complex.mul_re]
    dsimp [g]
    rw [norm_mul, Complex.norm_exp, hre]
    calc
      ‖F (Complex.I * w)‖ * Real.exp (-a * w.re) ≤
          (C * Real.exp (a * w.re)) * Real.exp (-a * w.re) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add]; simp
  have hexp : ∃ c < (2 : ℝ), ∃ B,
      g =O[cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨0, by norm_num, Real.log C, Asymptotics.IsBigO.of_bound' ?_⟩
    refine eventually_inf_principal.2 <| Eventually.of_forall fun w hw => ?_
    simpa [Real.exp_log hC, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hC] using
      hg_bound w hw.le
  have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖g x‖ := by
    refine ⟨C, eventually_map.2 ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hg_bound (x : ℂ) (by simpa using hx)
  have him : ∀ x : ℝ, ‖g (x * Complex.I)‖ ≤ 1 := by
    intro x
    have h := hreal (-x)
    have hIw : Complex.I * (x * Complex.I) = ((-x : ℝ) : ℂ) := by
      push_cast
      ring_nf
      simp
    have hrexp : (-(a : ℂ) * (x * Complex.I)).re = 0 := by simp [Complex.mul_re]
    dsimp [g]
    rw [hIw, norm_mul, Complex.norm_exp, hrexp, Real.exp_zero, mul_one]
    exact h
  have hg_one (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ 1 :=
    PhragmenLindelof.right_half_plane_of_bounded_on_real hg.diffContOnCl hexp hre him hw
  have h := hg_one (-Complex.I * z) (by simpa [Complex.mul_re] using hz)
  have hIw : Complex.I * (-Complex.I * z) = z := by
    rw [show Complex.I * (-Complex.I * z) = -(Complex.I ^ 2) * z by ring, Complex.I_sq]
    simp
  dsimp [g] at h
  rw [hIw, norm_mul, Complex.norm_exp] at h
  have hre : (-(a : ℂ) * (-Complex.I * z)).re = -a * z.im := by
    simp [Complex.mul_re]
  rw [hre] at h
  calc
    ‖F z‖ = (‖F z‖ * Real.exp (-a * z.im)) * Real.exp (a * z.im) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ 1 * Real.exp (a * z.im) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp ((1 + ε) * z.im) := by simp [a]

/-- The optimal unit exponential envelope follows from all slightly weaker envelopes. -/
theorem unit_envelope_of_approx (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, ‖F (x : ℂ)‖ ≤ 1)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ z, ‖F z‖ ≤ C * Real.exp ((1 + ε) * |z.im|))
    (z : ℂ) : ‖F z‖ ≤ Real.exp |z.im| := by
  by_cases hz : 0 ≤ z.im
  · rw [abs_of_nonneg hz]
    exact upper_exp_bound_of_approx F hF hreal happrox z hz
  · have hz' : 0 ≤ (-z).im := by simp; linarith
    let G : ℂ → ℂ := fun w => F (-w)
    have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
    have hGreal : ∀ x : ℝ, ‖G (x : ℂ)‖ ≤ 1 := by
      intro x
      simpa [G] using hreal (-x)
    have hGapprox : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ w, ‖G w‖ ≤ C * Real.exp ((1 + ε) * |w.im|) := by
      intro ε hε
      obtain ⟨C, hC, hbound⟩ := happrox ε hε
      exact ⟨C, hC, fun w => by simpa [G] using hbound (-w)⟩
    have h := upper_exp_bound_of_approx G hG hGreal hGapprox (-z) hz'
    simpa [G, abs_of_neg (lt_of_not_ge hz)] using h

end Sine
