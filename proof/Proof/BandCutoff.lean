module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

open MeasureTheory Set Metric
open scoped Topology Complex ContDiff

public section

noncomputable section

namespace Sine

/-- The inner radius of the standard frequency cutoff. -/
@[expose] def cutoffRadius (B : ℝ) : ℝ := (1 + B) / 2

/-- A smooth radial cutoff with inner radius `(1+B)/2` and outer radius `B`. -/
@[expose] def cutoffBump (B : ℝ) (hB : 1 < B) : ContDiffBump (0 : ℝ) where
  rIn := cutoffRadius B
  rOut := B
  rIn_pos := by dsimp [cutoffRadius]; linarith
  rIn_lt_rOut := by dsimp [cutoffRadius]; linarith

/-- The complex-valued standard frequency cutoff. -/
@[expose] def bandCutoff (B : ℝ) (hB : 1 < B) : ℝ → ℂ := fun x => ((cutoffBump B hB : ℝ → ℝ) x : ℂ)

lemma cutoffRadius_pos {B : ℝ} (hB : 1 < B) : 0 < cutoffRadius B := by
  dsimp [cutoffRadius]
  linarith

lemma cutoffRadius_gt_one {B : ℝ} (hB : 1 < B) : 1 < cutoffRadius B := by
  dsimp [cutoffRadius]
  linarith

lemma bandCutoff_contDiff (B : ℝ) (hB : 1 < B) : ContDiff ℝ ∞ (bandCutoff B hB) :=
  Complex.ofRealCLM.contDiff.comp (cutoffBump B hB).contDiff

lemma bandCutoff_continuous (B : ℝ) (hB : 1 < B) : Continuous (bandCutoff B hB) :=
  (bandCutoff_contDiff B hB).continuous

lemma bandCutoff_hasCompactSupport (B : ℝ) (hB : 1 < B) :
    HasCompactSupport (bandCutoff B hB) :=
  (cutoffBump B hB).hasCompactSupport.comp_left rfl

lemma bandCutoff_integrable (B : ℝ) (hB : 1 < B) : Integrable (bandCutoff B hB) volume :=
  (bandCutoff_continuous B hB).integrable_of_hasCompactSupport (bandCutoff_hasCompactSupport B hB)

lemma bandCutoff_temperateGrowth (B : ℝ) (hB : 1 < B) :
    (bandCutoff B hB).HasTemperateGrowth :=
  (bandCutoff_hasCompactSupport B hB).hasTemperateGrowth (bandCutoff_contDiff B hB)

lemma bandCutoff_zero_of_abs_ge {B : ℝ} (hB : 1 < B) {x : ℝ} (hx : B ≤ |x|) :
    bandCutoff B hB x = 0 := by
  have hdist : (cutoffBump B hB).rOut ≤ dist x 0 := by
    simpa [cutoffBump, Real.dist_eq] using hx
  rw [bandCutoff, (cutoffBump B hB).zero_of_le_dist hdist]
  simp

lemma bandCutoff_zero_outside {B : ℝ} (hB : 1 < B) {x : ℝ}
    (hx : x ∉ Set.Ioc (-B) B) : bandCutoff B hB x = 0 := by
  apply bandCutoff_zero_of_abs_ge hB
  by_cases hleft : x ≤ -B
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · have hleft' : -B < x := lt_of_not_ge hleft
    have hright : B < x := by
      by_contra h
      exact hx ⟨hleft', by linarith⟩
    rw [abs_of_pos (by linarith)]
    linarith

lemma bandCutoff_one_of_abs_lt {B : ℝ} (hB : 1 < B) {x : ℝ}
    (hx : |x| < cutoffRadius B) : bandCutoff B hB x = 1 := by
  have hmem : x ∈ Metric.closedBall 0 (cutoffBump B hB).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hx.le
  rw [bandCutoff, (cutoffBump B hB).one_of_mem_closedBall hmem]
  simp

lemma bandCutoff_one_on_inner {B : ℝ} (hB : 1 < B) :
    ∀ x ∈ Set.Ioo (-cutoffRadius B) (cutoffRadius B), bandCutoff B hB x = 1 := by
  intro x hx
  apply bandCutoff_one_of_abs_lt hB
  rw [abs_lt]
  exact hx

lemma bandCutoff_deriv_zero_of_abs_gt {B : ℝ} (hB : 1 < B) {x : ℝ} (hx : B < |x|) :
    deriv (bandCutoff B hB) x = 0 := by
  have hmem : x ∉ tsupport (cutoffBump B hB) := by
    rw [(cutoffBump B hB).tsupport_eq]
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
    simpa [cutoffBump] using hx
  have h := (HasDerivAt.of_notMem_tsupport hmem).ofReal_comp
  change deriv (fun y : ℝ => (((cutoffBump B hB : ℝ → ℝ) y : ℝ) : ℂ)) x = 0
  exact h.deriv

/-- The integration radius leaves a positive margin outside the cutoff's support. -/
@[expose] def integrationRadius (B : ℝ) : ℝ := 2 * B - 1

lemma integrationRadius_gt {B : ℝ} (hB : 1 < B) : B < integrationRadius B := by
  dsimp [integrationRadius]
  linarith

lemma one_lt_integrationRadius {B : ℝ} (hB : 1 < B) : 1 < integrationRadius B := by
  dsimp [integrationRadius]
  linarith

lemma cutoffRadius_le_integrationRadius {B : ℝ} (hB : 1 < B) :
    cutoffRadius B ≤ integrationRadius B := by
  dsimp [cutoffRadius, integrationRadius]
  linarith

lemma bandCutoff_zero_integrationRadius_left (B : ℝ) (hB : 1 < B) :
    bandCutoff B hB (-integrationRadius B) = 0 := by
  apply bandCutoff_zero_of_abs_ge hB
  rw [abs_neg, abs_of_pos (by linarith [one_lt_integrationRadius hB] : 0 < integrationRadius B)]
  exact (integrationRadius_gt hB).le

lemma bandCutoff_zero_integrationRadius_right (B : ℝ) (hB : 1 < B) :
    bandCutoff B hB (integrationRadius B) = 0 := by
  apply bandCutoff_zero_of_abs_ge hB
  rw [abs_of_pos (by linarith [one_lt_integrationRadius hB] : 0 < integrationRadius B)]
  exact (integrationRadius_gt hB).le

lemma bandCutoff_deriv_integrationRadius_left (B : ℝ) (hB : 1 < B) :
    deriv (bandCutoff B hB) (-integrationRadius B) = 0 := by
  apply bandCutoff_deriv_zero_of_abs_gt hB
  rw [abs_neg, abs_of_pos (by linarith [one_lt_integrationRadius hB] : 0 < integrationRadius B)]
  exact integrationRadius_gt hB

lemma bandCutoff_deriv_integrationRadius_right (B : ℝ) (hB : 1 < B) :
    deriv (bandCutoff B hB) (integrationRadius B) = 0 := by
  apply bandCutoff_deriv_zero_of_abs_gt hB
  rw [abs_of_pos (by linarith [one_lt_integrationRadius hB] : 0 < integrationRadius B)]
  exact integrationRadius_gt hB

lemma bandCutoff_zero_integrationRadius_outside {B : ℝ} (hB : 1 < B) {x : ℝ}
    (hx : x ∉ Set.Ioc (-integrationRadius B) (integrationRadius B)) : bandCutoff B hB x = 0 := by
  apply bandCutoff_zero_of_abs_ge hB
  by_contra habs
  have hlt : |x| < integrationRadius B :=
    (lt_of_not_ge habs).trans (integrationRadius_gt hB)
  rw [abs_lt] at hlt
  exact hx ⟨hlt.1, hlt.2.le⟩

lemma bandCutoff_contDiff_one (B : ℝ) (hB : 1 < B) : ContDiff ℝ 1 (bandCutoff B hB) :=
  (bandCutoff_contDiff B hB).of_le (by norm_num)

lemma bandCutoff_deriv_contDiff_one (B : ℝ) (hB : 1 < B) :
    ContDiff ℝ 1 (deriv (bandCutoff B hB)) := by
  have htwo : ContDiff ℝ 2 (bandCutoff B hB) := (bandCutoff_contDiff B hB).of_le (by norm_num)
  exact htwo.deriv'

lemma hasDerivAt_bandCutoff_mul_I (B : ℝ) (hB : 1 < B) (x : ℝ) :
    HasDerivAt (fun s : ℝ => bandCutoff B hB s * (Complex.I * s))
      (deriv (bandCutoff B hB) x * (Complex.I * x) + bandCutoff B hB x * Complex.I) x := by
  have h := ((bandCutoff_contDiff B hB).differentiable (by simp) x).hasDerivAt.mul
    (((hasDerivAt_id x).ofReal_comp).const_mul Complex.I)
  convert h using 1 <;> simp
  funext y
  rfl

lemma bandCutoff_mul_I_contDiff_one (B : ℝ) (hB : 1 < B) :
    ContDiff ℝ 1 (fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) :=
  (bandCutoff_contDiff_one B hB).mul (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma bandCutoff_mul_I_deriv_contDiff_one (B : ℝ) (hB : 1 < B) :
    ContDiff ℝ 1 (deriv fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) := by
  have htwo : ContDiff ℝ 2 (fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) :=
    (bandCutoff_contDiff B hB).of_le (by norm_num) |>.mul
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact htwo.deriv'

lemma bandCutoff_mul_I_integrationRadius_left (B : ℝ) (hB : 1 < B) :
    (fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) (-integrationRadius B) = 0 := by
  simp [bandCutoff_zero_integrationRadius_left B hB]

lemma bandCutoff_mul_I_integrationRadius_right (B : ℝ) (hB : 1 < B) :
    (fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) (integrationRadius B) = 0 := by
  simp [bandCutoff_zero_integrationRadius_right B hB]

lemma bandCutoff_mul_I_deriv_integrationRadius_left (B : ℝ) (hB : 1 < B) :
    deriv (fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) (-integrationRadius B) = 0 := by
  rw [(hasDerivAt_bandCutoff_mul_I B hB (-integrationRadius B)).deriv,
    bandCutoff_deriv_integrationRadius_left, bandCutoff_zero_integrationRadius_left]
  ring

lemma bandCutoff_mul_I_deriv_integrationRadius_right (B : ℝ) (hB : 1 < B) :
    deriv (fun s : ℝ => bandCutoff B hB s * (Complex.I * s)) (integrationRadius B) = 0 := by
  rw [(hasDerivAt_bandCutoff_mul_I B hB (integrationRadius B)).deriv,
    bandCutoff_deriv_integrationRadius_right, bandCutoff_zero_integrationRadius_right]
  ring

end Sine