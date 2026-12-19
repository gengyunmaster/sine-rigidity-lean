import Proof.CosineNodes
import Proof.ContourBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

set_option maxHeartbeats 800000

open Filter Finset Metric
open scoped Topology BigOperators

noncomputable section

namespace Sine

def polePart (F : ℂ → ℂ) (a z : ℂ) : ℂ :=
  (F a / deriv Complex.cos a) / (z - a)

def regularizedCosQuotient (F : ℂ → ℂ) (A : Finset ℂ) (z : ℂ) : ℂ :=
  if z ∈ A then
    dslope (fun w => F w / dslope Complex.cos z w) z z -
      ∑ a ∈ A.erase z, polePart F a z
  else
    F z / Complex.cos z - ∑ a ∈ A, polePart F a z

private lemma polePart_differentiable (F : ℂ → ℂ) {a z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (polePart F a) z := by
  exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr h)

private lemma cos_factorization {a z : ℂ} (ha : Complex.cos a = 0) (hz : z ≠ a) :
    Complex.cos z = (z - a) * dslope Complex.cos a z := by
  rw [dslope_of_ne Complex.cos hz, slope_def_field, ha, sub_zero]
  field_simp [sub_ne_zero.mpr hz]

lemma regularized_differentiableAt (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (A : Finset ℂ) (hA : ∀ a ∈ A, Complex.cos a = 0) (z : ℂ)
    (hzero : Complex.cos z = 0 → z ∈ A) :
    DifferentiableAt ℂ (regularizedCosQuotient F A) z := by
  classical
  by_cases hzA : z ∈ A
  · let B : ℂ → ℂ := fun w => F w / dslope Complex.cos z w
    have hcosz := hA z hzA
    have hcoderiv : deriv Complex.cos z ≠ 0 := by
      rw [Complex.deriv_cos]
      rcases Complex.cos_eq_zero_iff_sin_eq.mp hcosz with h | h <;> simp [h]
    have hcosSlope : Differentiable ℂ (dslope Complex.cos z) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (by simp)).mpr
        Complex.differentiable_cos.differentiableOn
    have hden0 : dslope Complex.cos z z ≠ 0 := by simpa [dslope_same] using hcoderiv
    have hden : ∀ᶠ w in 𝓝 z, dslope Complex.cos z w ≠ 0 :=
      (hcosSlope z).continuousAt.eventually_ne hden0
    have hB : DifferentiableOn ℂ B {w | dslope Complex.cos z w ≠ 0} := fun w hw =>
      ((hF w).div (hcosSlope w) hw).differentiableWithinAt
    have hBslope : DifferentiableAt ℂ (dslope B z) z :=
      ((Complex.differentiableOn_dslope hden).mpr hB).differentiableAt hden
    have hnot : z ∉ A.erase z := by simp
    have havoid : ∀ᶠ w in 𝓝 z, w ∉ A.erase z :=
      (A.erase z).isClosed.isOpen_compl.mem_nhds hnot
    have hsum : DifferentiableAt ℂ (fun w => ∑ a ∈ A.erase z, polePart F a w) z :=
      DifferentiableAt.fun_sum fun a ha =>
        polePart_differentiable F (fun h => hnot (h ▸ ha))
    refine (hBslope.sub hsum).congr_of_eventuallyEq ?_
    filter_upwards [havoid, hden] with w hw hwd
    by_cases hwz : w = z
    · subst w
      simp [regularizedCosQuotient, hzA, B]
    · have hwA : w ∉ A := fun h => hw (mem_erase.mpr ⟨hwz, h⟩)
      change regularizedCosQuotient F A w = dslope B z w - ∑ a ∈ A.erase z, polePart F a w
      rw [regularizedCosQuotient, if_neg hwA, ← sum_erase_add A (fun a => polePart F a w) hzA,
        dslope_of_ne B hwz, slope_def_field, cos_factorization hcosz hwz]
      dsimp [B, polePart]
      rw [dslope_same]
      field_simp [sub_ne_zero.mpr hwz, hwd, hcoderiv]
      ring
  · have havoid : ∀ᶠ w in 𝓝 z, w ∉ A := A.isClosed.isOpen_compl.mem_nhds hzA
    have hcos : Complex.cos z ≠ 0 := mt hzero hzA
    have hsum : DifferentiableAt ℂ (fun w => ∑ a ∈ A, polePart F a w) z :=
      DifferentiableAt.fun_sum fun a ha =>
        polePart_differentiable F (fun h => hzA (h ▸ ha))
    refine (((hF z).div (Complex.differentiable_cos z) hcos).sub hsum).congr_of_eventuallyEq ?_
    filter_upwards [havoid] with w hw
    simp [regularizedCosQuotient, hw]

lemma regularized_deriv_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (A : Finset ℂ) (hA : ∀ a ∈ A, Complex.cos a = 0) :
    deriv (regularizedCosQuotient F A) 0 =
      deriv F 0 + ∑ a ∈ A, (F a / deriv Complex.cos a) / a ^ 2 := by
  classical
  have hne (a : ℂ) (ha : a ∈ A) : a ≠ 0 := by
    intro h
    subst a
    simpa using hA 0 ha
  have h0 : (0 : ℂ) ∉ A := fun h => hne 0 h rfl
  have havoid : ∀ᶠ w in 𝓝 (0 : ℂ), w ∉ A := A.isClosed.isOpen_compl.mem_nhds h0
  have hlocal : regularizedCosQuotient F A =ᶠ[𝓝 0]
      fun w => F w / Complex.cos w - ∑ a ∈ A, polePart F a w := by
    filter_upwards [havoid] with w hw
    simp [regularizedCosQuotient, hw]
  have hQdiff : DifferentiableAt ℂ (fun w => F w / Complex.cos w) 0 :=
    (hF 0).fun_div (Complex.differentiable_cos 0) (by simp)
  have hQval : deriv (fun w => F w / Complex.cos w) 0 = deriv F 0 := by
    change deriv (F / Complex.cos) 0 = deriv F 0
    rw [deriv_div (hF 0) (Complex.differentiable_cos 0) (by simp)]
    simp [Complex.deriv_cos]
  have hQ : HasDerivAt (fun w => F w / Complex.cos w) (deriv F 0) 0 := by
    rw [← hQval]
    exact hQdiff.hasDerivAt
  have hP : ∀ a ∈ A, HasDerivAt (polePart F a)
      (-(F a / deriv Complex.cos a / a ^ 2)) 0 := by
    intro a ha
    have h := (hasDerivAt_const (0 : ℂ) (F a / deriv Complex.cos a)).div
      ((hasDerivAt_id (0 : ℂ)).sub_const a) (by simpa using hne a ha)
    convert h using 1
    · rfl
    · simp only [id_eq, zero_mul, zero_sub]
      ring
  have hs : HasDerivAt (fun w => ∑ a ∈ A, polePart F a w)
      (∑ a ∈ A, -(F a / deriv Complex.cos a / a ^ 2)) 0 := HasDerivAt.fun_sum hP
  rw [hlocal.deriv_eq]
  change deriv ((fun w => F w / Complex.cos w) - fun w => ∑ a ∈ A, polePart F a w) 0 = _
  rw [(hQ.sub hs).deriv, sum_neg_distrib, sub_neg_eq_add]

end Sine
