/- SPDX-License-Identifier: MIT -/
import OneModePowerMassDCT
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate

def cutActualPower (p : ℝ) (n : ℕ) : ℝ→ℝ :=
  (microWindow n).indicator (fun y=>|cosTailError n (y/n)|^p)
def cutProfilePower (p : ℝ) (n : ℕ) : ℝ→ℝ :=
  (microWindow n).indicator (fun y=>|cosTailErrorProfile y|^p)
def oneModeMicroMass (p : ℝ) (n : ℕ) : ℝ :=
  ∫ y, cutActualPower p n y
def oneModeProfileMass (p : ℝ) : ℝ :=
  ∫ y, |cosTailErrorProfile y|^p

theorem cutActualPower_eq (p : ℝ) (n : ℕ) (hn : 2≤n) :
    cutActualPower p n = fun y=>(n:ℝ)⁻¹*truncatedPowerCorrection p n y+cutProfilePower p n y := by
  funext y
  unfold cutActualPower truncatedPowerCorrection cutProfilePower scaledPowerCorrection
  by_cases h : y∈microWindow n
  · simp only [indicator_of_mem h]
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    field_simp
    ring
  · simp [indicator_of_notMem h]

theorem cutActualPower_integrable (p : ℝ) (hp : 2<p) (n : ℕ) (hn : 2≤n) :
    Integrable (cutActualPower p n) := by
  rw [cutActualPower_eq p n hn]
  exact ((truncatedPowerCorrection_integrable p hp n hn).const_mul _).add
    ((profile_power_integrable p (by linarith)).indicator measurableSet_Icc)

theorem truncCorrection_integral_eq (p : ℝ) (hp : 2<p) (n : ℕ) (hn : 2≤n) :
    (∫ y,truncatedPowerCorrection p n y) =
      (n:ℝ)*(oneModeMicroMass p n - ∫ y,cutProfilePower p n y) := by
  have he : truncatedPowerCorrection p n = fun y=>(n:ℝ)*(cutActualPower p n y-cutProfilePower p n y) := by
    funext y
    unfold cutActualPower truncatedPowerCorrection cutProfilePower scaledPowerCorrection
    by_cases h : y∈microWindow n
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  have hP : Integrable (cutProfilePower p n) volume := by
    unfold cutProfilePower
    exact (profile_power_integrable p (by linarith)).indicator measurableSet_Icc
  rw [he,integral_const_mul,integral_sub (cutActualPower_integrable p hp n hn) hP,oneModeMicroMass]

theorem truncTail_integral_eq (p : ℝ) (hp : 2<p) (n : ℕ) :
    (∫ y,truncatedProfileTail p n y) =
      (n:ℝ)*(oneModeProfileMass p - ∫ y,cutProfilePower p n y) := by
  unfold truncatedProfileTail cutProfilePower oneModeProfileMass
  have hs : MeasurableSet (microWindow n) := measurableSet_Icc
  rw [integral_indicator hs.compl,integral_const_mul,integral_indicator hs]
  have h := integral_add_compl (μ:=volume) hs (profile_power_integrable p (by linarith))
  congr 1
  linarith

/-- Unconditional first correction to actual microscopic total mass. -/
theorem oneModeMicroMass_first_correction (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*(oneModeMicroMass p n-oneModeProfileMass p)) atTop
      (𝓝 (∫ y,powerCorrectionLimit p y)) := by
  have h := (truncatedPowerCorrection_integral_tendsto p hp).sub
    (truncatedProfileTail_integral_tendsto_zero p hp)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [truncCorrection_integral_eq p hp n hn,truncTail_integral_eq p hp n]
  ring

#print axioms oneModeMicroMass_first_correction
end SingleModeSuperquadratic
