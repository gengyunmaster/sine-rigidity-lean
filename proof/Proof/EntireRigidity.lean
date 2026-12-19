import Proof.NodeEquality
import Proof.CosQuotient
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

open Filter Finset Metric
open scoped Topology BigOperators

noncomputable section

namespace Sine

/-- An extremal entire function is sine plus a constant multiple of cosine. -/
theorem exists_eq_sin_add_cos_of_extremal (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (hderiv : deriv F 0 = 1) :
    ∃ c : ℂ, ∀ z, F z = Complex.sin z + c * Complex.cos z := by
  let G : ℂ → ℂ := fun z => F z - Complex.sin z
  have hG : Differentiable ℂ G := hF.sub Complex.differentiable_sin
  have hzeros : ∀ z, Complex.cos z = 0 → G z = 0 := by
    intro z hz
    exact sub_eq_zero.mpr (eq_sin_of_cos_zero_of_deriv_eq_one F hF hEnvelope hderiv hz)
  have hH : Differentiable ℂ (cosQuotient G) := differentiable_cosQuotient G hG hzeros
  have hG_envelope (z : ℂ) : ‖G z‖ ≤ 2 * Real.exp |z.im| := by
    dsimp [G]
    calc
      ‖F z - Complex.sin z‖ ≤ ‖F z‖ + ‖Complex.sin z‖ := norm_sub_le _ _
      _ ≤ Real.exp |z.im| + Real.exp |z.im| :=
        add_le_add (hEnvelope z) (bernstein_sine_envelope z)
      _ = 2 * Real.exp |z.im| := by ring
  have hH_circle {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
      (hz : z ∈ sphere 0 ((n : ℝ) * Real.pi)) : ‖cosQuotient G z‖ ≤ 16 := by
    have hzNorm : ‖z‖ = (n : ℝ) * Real.pi := by
      simpa [mem_sphere, dist_zero_right] using hz
    have hcosLower := exp_abs_im_le_eight_norm_cos_on_circle hn hzNorm
    have hcos : Complex.cos z ≠ 0 := by
      intro h
      rw [h, norm_zero, mul_zero] at hcosLower
      exact (not_lt_of_ge hcosLower) (Real.exp_pos _)
    rw [cosQuotient_eq_div G hG hcos, norm_div]
    calc
      ‖G z‖ / ‖Complex.cos z‖ ≤ 2 * Real.exp |z.im| / ‖Complex.cos z‖ :=
        div_le_div_of_nonneg_right (hG_envelope z) (norm_nonneg _)
      _ ≤ 16 := by
        apply (div_le_iff₀ (norm_pos_iff.mpr hcos)).2
        linarith
  have hH_bound (z : ℂ) : ‖cosQuotient G z‖ ≤ 16 := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop atTop :=
      Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, hzn⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (ht.eventually (eventually_ge_atTop (‖z‖ + 1)))).exists
    let r : ℝ := (n : ℝ) * Real.pi
    have hr : 0 < r := by
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact mul_pos hn' Real.pi_pos
    have hzball : z ∈ ball 0 r := by
      rw [mem_ball, dist_zero_right]
      change ‖z‖ + 1 ≤ r at hzn
      linarith
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 r)
      Metric.isBounded_ball hH.diffContOnCl ?_ (subset_closure hzball)
    intro w hw
    exact hH_circle hn (frontier_ball_subset_sphere hw)
  have hbounded : Bornology.IsBounded (Set.range (cosQuotient G)) :=
    isBounded_iff_forall_norm_le.mpr ⟨16, by
      rintro _ ⟨z, rfl⟩
      exact hH_bound z⟩
  obtain ⟨c, hc⟩ := hH.exists_const_forall_eq_of_bounded hbounded
  refine ⟨c, fun z => ?_⟩
  have hid := cosQuotient_mul_cos G hG hzeros z
  rw [hc z] at hid
  calc
    F z = G z + Complex.sin z := by dsimp [G]; ring
    _ = c * Complex.cos z + Complex.sin z := by rw [hid]
    _ = Complex.sin z + c * Complex.cos z := by ring

end Sine
