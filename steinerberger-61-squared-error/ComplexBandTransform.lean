/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Fourier.Inversion
import ActualBandCosTransform
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform ENNReal
namespace SineResonance

theorem bandKernel_even (a b : ℝ) : Function.Even (bandKernel a b) := by
  intro x; simp [bandKernel]

theorem bandKernel_integrable (a b : ℝ) (ha : 0<a) : Integrable (bandKernel a b) := by
  let R := Icc (-b) b
  have hi : Integrable (R.indicator (fun _ : ℝ => (2*a)⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  apply hi.mono' (bandKernel_measurable a b).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (bandKernel_nonneg _ _ _)]
  by_cases h : t∈R
  · rw [indicator_of_mem h]
    exact bandKernel_le a b t ha
  · rw [indicator_of_notMem h]
    unfold bandKernel
    rw [if_neg (fun hh=>h (abs_le.mp hh.2))]

def complexBand (a b : ℝ) (x : ℝ) : ℂ := bandKernel a b x

theorem complexBand_norm (a b x : ℝ) : ‖complexBand a b x‖=bandKernel a b x := by
  simp [complexBand, abs_of_nonneg (bandKernel_nonneg _ _ _)]

theorem complexBand_integrable (a b : ℝ) (ha : 0<a) : Integrable (complexBand a b) := by
  exact (bandKernel_integrable a b ha).ofReal

theorem complexBand_measurable (a b : ℝ) : Measurable (complexBand a b) := by
  exact Complex.continuous_ofReal.measurable.comp (bandKernel_measurable a b)

theorem complexBand_even (a b : ℝ) : Function.Even (complexBand a b) := by
  intro x
  unfold complexBand
  rw [bandKernel_even a b x]

/-- Full complex Fourier transform is exactly the real cosine transform of
the symmetric reciprocal-frequency band. -/
theorem complexBand_fourier_cos (a b y : ℝ) (ha : 0<a) :
    𝓕 (complexBand a b) y =
      (↑(∫ t, bandKernel a b t * Real.cos (2*Real.pi*y*t)) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let f (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*y)*Complex.I) * complexBand a b t
  change (∫ t,f t) = _
  have hf : Integrable f := by
    apply (bandKernel_integrable a b ha).mono'
    · unfold f
      have h := complexBand_measurable a b
      exact (show Measurable _ by fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      unfold f
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,complexBand_norm]
  apply Complex.ext
  · rw [show (∫ t,f t).re=(∫ t,(f t).re) from (integral_re hf).symm]
    simp only [Complex.ofReal_re]
    apply integral_congr_ae
    filter_upwards with t
    unfold f complexBand
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re]
    rw [show -2*Real.pi*t*y=-(2*Real.pi*y*t) by ring,Real.cos_neg,mul_comm]
  · rw [show (∫ t,f t).im=(∫ t,(f t).im) from (integral_im hf).symm]
    simp only [Complex.ofReal_im]
    have he (t : ℝ) : (f (-t)).im=-(f t).im := by
      unfold f
      rw [complexBand_even a b t]
      unfold complexBand
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
        Complex.exp_ofReal_mul_I_im]
      rw [show -2*Real.pi*(-t)*y=-(-2*Real.pi*t*y) by ring,Real.sin_neg]
      ring
    have h := integral_neg_eq_self (fun t : ℝ=>(f t).im) volume
    simp_rw [he,integral_neg] at h
    linarith

theorem complexBand_fourier_profile (a b : ℕ) (ha : 0<a) (hab : a≤b) (y : ℝ) (hy : y≠0) :
    𝓕 (complexBand a b) y = (bandProfile a b y:ℂ) := by
  rw [complexBand_fourier_cos _ _ _ (by exact_mod_cast ha),actual_band_cos_transform_profile a b ha hab y hy]

#print axioms complexBand_integrable
#print axioms complexBand_fourier_cos
#print axioms complexBand_fourier_profile
end SineResonance
