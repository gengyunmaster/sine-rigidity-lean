module

public import Proof.UnitFourier
public import Mathlib.Tactic

open MeasureTheory SchwartzMap Set
open scoped SchwartzMap

public section

noncomputable section

namespace Sine

/-- The spectral vanishing form of the bandlimit condition for a complex-valued function. -/
def IsUnitBandlimited (f : ℝ → ℂ) : Prop :=
  ∀ ψ : 𝓢(ℝ, ℂ), tsupport ψ ⊆ (Set.Icc (-1) 1)ᶜ →
    ∫ t : ℝ, f t * unitForward ψ t = 0

/-- The residual obtained by removing a frequency cutoff from a test function. -/
def spectralResidual (χ : ℝ → ℂ) (η : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  η - SchwartzMap.smulLeftCLM ℂ χ η

lemma spectralResidual_apply {χ : ℝ → ℂ} (hχ : χ.HasTemperateGrowth)
    (η : 𝓢(ℝ, ℂ)) (x : ℝ) : spectralResidual χ η x = η x - χ x * η x := by
  simp [spectralResidual, hχ]

lemma tsupport_spectralResidual_subset {χ : ℝ → ℂ} (hχ : χ.HasTemperateGrowth)
    {a b : ℝ} (ha : a < -1) (hb : 1 < b) (hone : ∀ x ∈ Set.Ioo a b, χ x = 1)
    (η : 𝓢(ℝ, ℂ)) : tsupport (spectralResidual χ η) ⊆ (Set.Icc (-1) 1)ᶜ := by
  have hzero (x : ℝ) (hx : x ∈ Set.Ioo a b) : spectralResidual χ η x = 0 := by
    rw [spectralResidual_apply hχ, hone x hx]
    ring
  have hsupp : Function.support (spectralResidual χ η) ⊆ (Set.Ioo a b)ᶜ := by
    intro x hx
    change spectralResidual χ η x ≠ 0 at hx
    simp only [Set.mem_compl_iff]
    intro hxU
    exact hx (hzero x hxU)
  have hts : tsupport (spectralResidual χ η) ⊆ (Set.Ioo a b)ᶜ :=
    closure_minimal hsupp isOpen_Ioo.isClosed_compl
  apply hts.trans
  apply Set.compl_subset_compl.mpr
  intro x hx
  exact ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩

/-- Spectral vanishing eliminates the residual cutoff pairing. -/
theorem spectralResidual_pairing {f χ : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hχ : χ.HasTemperateGrowth) {a b : ℝ} (ha : a < -1) (hb : 1 < b)
    (hone : ∀ x ∈ Set.Ioo a b, χ x = 1) (η : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, f t * unitForward (spectralResidual χ η) t = 0 :=
  hf _ (tsupport_spectralResidual_subset hχ ha hb hone η)

/-- The original test pairing agrees with the pairing after applying the frequency cutoff. -/
theorem pairing_eq_cutoff {f χ : ℝ → ℂ} (hf : IsUnitBandlimited f)
    (hfm : AEStronglyMeasurable f volume) (hfb : ∀ t, ‖f t‖ ≤ 1)
    (hχ : χ.HasTemperateGrowth) {a b : ℝ} (ha : a < -1) (hb : 1 < b)
    (hone : ∀ x ∈ Set.Ioo a b, χ x = 1) (φ : 𝓢(ℝ, ℂ)) :
    (∫ t : ℝ, f t * φ t) =
      ∫ t : ℝ, f t * unitForward (SchwartzMap.smulLeftCLM ℂ χ (unitInverse φ)) t := by
  let B : 𝓢(ℝ, ℂ) := unitForward (SchwartzMap.smulLeftCLM ℂ χ (unitInverse φ))
  have hIA : Integrable fun t : ℝ => f t * φ t :=
    φ.integrable.bdd_mul hfm (.of_forall hfb)
  have hIB : Integrable fun t : ℝ => f t * B t :=
    B.integrable.bdd_mul hfm (.of_forall hfb)
  have hzero := spectralResidual_pairing hf hχ ha hb hone (unitInverse φ)
  have hfun : (fun t : ℝ => f t * unitForward (spectralResidual χ (unitInverse φ)) t) =
      (fun t : ℝ => f t * φ t - f t * B t) := by
    funext t
    dsimp [B, spectralResidual]
    rw [unitForward_sub, unitForward_unitInverse]
    simp [mul_sub]
  rw [hfun, integral_sub hIA hIB] at hzero
  exact sub_eq_zero.mp hzero

end Sine
