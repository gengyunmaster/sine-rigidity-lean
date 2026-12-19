import Proof.EntireRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open scoped Topology

noncomputable section

namespace Sine

/-- A real-valued extremal entire function is exactly sine. -/
theorem entire_eq_sin_of_real_extremal (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hderiv : deriv F 0 = 1)
    (hreal : ∀ x : ℝ, (F (x : ℂ)).im = 0) : ∀ z, F z = Complex.sin z := by
  obtain ⟨c, hc⟩ := exists_eq_sin_add_cos_of_extremal F hF hEnvelope hderiv
  have hc0 : F 0 = c := by simpa using hc 0
  have hcim : c.im = 0 := by
    have h := hreal 0
    simp only [Complex.ofReal_zero] at h
    rw [hc0] at h
    exact h
  have hcreal : c = (c.re : ℂ) := by
    apply Complex.ext <;> simp [hcim]
  have hbound (x : ℝ) : ‖F (x : ℂ)‖ ≤ 1 := by
    simpa using hEnvelope (x : ℂ)
  have hsqrt_pos : 0 < Real.sqrt (1 + c.re ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hsqrt_sq : Real.sqrt (1 + c.re ^ 2) ^ 2 = 1 + c.re ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hval : Real.sin (Real.pi / 2 - Real.arctan c.re) +
      c.re * Real.cos (Real.pi / 2 - Real.arctan c.re) = Real.sqrt (1 + c.re ^ 2) := by
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
    field_simp [ne_of_gt hsqrt_pos]
    nlinarith [hsqrt_sq]
  have hx : F ((Real.pi / 2 - Real.arctan c.re : ℝ) : ℂ) =
      ((Real.sin (Real.pi / 2 - Real.arctan c.re) +
        c.re * Real.cos (Real.pi / 2 - Real.arctan c.re) : ℝ) : ℂ) := by
    rw [hc, hcreal, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp
  have hsqrt_le : Real.sqrt (1 + c.re ^ 2) ≤ 1 := by
    have h := hbound (Real.pi / 2 - Real.arctan c.re)
    rw [hx, hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos] at h
    exact h
  have hre0 : c.re = 0 := by
    nlinarith [sq_nonneg c.re]
  have hczero : c = 0 := by
    rw [hcreal, hre0]
    simp
  intro z
  have hz := hc z
  rw [hczero] at hz
  simpa using hz

end Sine
