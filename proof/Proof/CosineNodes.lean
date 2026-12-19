import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Tactic

open Finset Metric
open scoped BigOperators

noncomputable section

namespace Sine

/-- The real cosine zero indexed by an integer. -/
def cosineNode (k : ℤ) : ℂ :=
  (((k : ℝ) + 1 / 2) * Real.pi : ℝ)

/-- The cosine zeros enclosed by the circle of radius `n * pi`. -/
def bernNodes (n : ℕ) : Finset ℂ :=
  (Finset.Ico (-(n : ℤ)) (n : ℤ)).image cosineNode

private lemma cosineNode_standard_form (k : ℤ) :
    cosineNode k = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 := by
  simp only [cosineNode]
  push_cast
  ring

private lemma cosineNode_norm (k : ℤ) :
    ‖cosineNode k‖ = |(k : ℝ) + 1 / 2| * Real.pi := by
  rw [cosineNode, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]

lemma bernNodes_im_zero {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) : a.im = 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  simp [cosineNode]

lemma bernNodes_cos {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) : Complex.cos a = 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  exact Complex.cos_eq_zero_iff.mpr ⟨k, cosineNode_standard_form k⟩

lemma bernNodes_nonzero {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) : a ≠ 0 := by
  intro h
  have hcos := bernNodes_cos ha
  rw [h] at hcos
  simp at hcos

lemma bernNodes_ball {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    a ∈ Metric.ball 0 ((n : ℝ) * Real.pi) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
  rw [Finset.mem_Ico] at hk
  have hlo : -(n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hhi : (k : ℝ) + 1 ≤ (n : ℝ) := by
    have : k + 1 ≤ (n : ℤ) := by omega
    exact_mod_cast this
  rw [Metric.mem_ball, dist_zero_right, cosineNode_norm]
  apply (mul_lt_mul_iff_left₀ Real.pi_pos).mpr
  rw [abs_lt]
  constructor <;> linarith

lemma bernNodes_mem_of_cos_zero_closedBall {n : ℕ} {a : ℂ}
    (hcos : Complex.cos a = 0) (ha : a ∈ Metric.closedBall 0 ((n : ℝ) * Real.pi)) :
    a ∈ bernNodes n := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hak : a = cosineNode k := hk.trans (cosineNode_standard_form k).symm
  rw [hak] at ha ⊢
  rw [Metric.mem_closedBall, dist_zero_right, cosineNode_norm] at ha
  have habs := (mul_le_mul_iff_left₀ Real.pi_pos).mp ha
  rw [abs_le] at habs
  apply Finset.mem_image.mpr
  refine ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
  · by_contra! h
    have hk' : k + 1 ≤ -(n : ℤ) := by omega
    have hr : (k : ℝ) + 1 ≤ -(n : ℝ) := by exact_mod_cast hk'
    linarith
  · by_contra! h
    have hr : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    linarith

private lemma deriv_cos_norm_at_node {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    ‖deriv Complex.cos a‖ = 1 := by
  rw [Complex.deriv_cos]
  rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with h | h <;> simp [h]

private lemma ofReal_inv_sq_eq {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    ((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) = (a ^ 2)⁻¹ := by
  have hre : (a.re : ℂ) = a := by
    apply Complex.ext
    · simp
    · simp [bernNodes_im_zero ha]
  rw [← hre]
  simp only [Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  push_cast
  rfl

lemma bernNodes_sine_term {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    Complex.sin a / deriv Complex.cos a / a ^ 2 = -((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) := by
  have hsin : Complex.sin a ≠ 0 := by
    rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with h | h <;> simp [h]
  rw [Complex.deriv_cos, div_neg, div_self hsin, ofReal_inv_sq_eq ha]
  simp [div_eq_mul_inv]

lemma bernNodes_sine_sum (n : ℕ) :
    (∑ a ∈ bernNodes n, Complex.sin a / deriv Complex.cos a / a ^ 2) =
      -((∑ a ∈ bernNodes n, ‖a‖⁻¹ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = ∑ a ∈ bernNodes n, -((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun a ha => bernNodes_sine_term ha
    _ = _ := by rw [Complex.ofReal_sum, Finset.sum_neg_distrib]

lemma bernNodes_norm_term_le {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) (F : ℂ → ℂ)
    (hF : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) :
    ‖F a / deriv Complex.cos a / a ^ 2‖ ≤ ‖a‖⁻¹ ^ 2 := by
  have hval := hF a
  rw [bernNodes_im_zero ha, abs_zero, Real.exp_zero] at hval
  rw [norm_div, norm_div, deriv_cos_norm_at_node ha, div_one, norm_pow, inv_pow]
  simpa only [one_div] using div_le_div_of_nonneg_right hval (sq_nonneg ‖a‖)

end Sine
