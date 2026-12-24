/- SPDX-License-Identifier: MIT -/
import ComplexBandTriple
import ActualBandInverseTransfer
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform
namespace SineResonance
open SineSquareTail

theorem bandProfile_cube_integrable (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    Integrable (fun y=>(bandProfile a b y:ℂ)^3) := by
  apply ((localLpEnvelope_integrable 3 (by norm_num)).const_mul (8:ℝ)).mono'
  · unfold bandProfile
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    have h := bandProfile_cube_cos_dom a b ha hb y 0 hy
    simpa only [mul_zero,zero_mul,Real.cos_zero,mul_one,←Complex.ofReal_pow,
      Complex.norm_real] using h

theorem complexTriple_fourier_integrable (a b : ℕ) (ha : 0<a) (hab : a≤b) :
    Integrable (𝓕 (complexTriple a b)) := by
  apply (bandProfile_cube_integrable a b ha (ha.trans_le hab)).congr
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  rw [complexTriple_fourier _ _ (by exact_mod_cast ha),complexBand_fourier_profile a b ha hab y hy]

/-- Exact finite-band Fourier inversion, all frequencies. -/
theorem finite_band_fourier_inverse (a b : ℕ) (ha : 0<a) (hab : a≤b) (ξ : ℝ) :
    (∫ y,bandProfile a b y^3*Real.cos (2*Real.pi*ξ*y)) = bandTriple a b ξ := by
  have hInv := (complexTriple_integrable (a:ℝ) (b:ℝ) (by exact_mod_cast ha)).fourierInv_fourier_eq
    (complexTriple_fourier_integrable a b ha hab) (complexTriple_continuous a b (by exact_mod_cast ha)).continuousAt
    (v:=ξ)
  rw [complexTriple_eq _ _ _ (by exact_mod_cast ha),Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul] at hInv
  let F (y : ℝ) := Complex.exp (↑(-2*Real.pi*y*(-ξ))*Complex.I) * 𝓕 (complexTriple a b) y
  have hF : Integrable F := by
    apply (complexTriple_fourier_integrable a b ha hab).bdd_mul
    · exact (show Continuous (fun y : ℝ=>Complex.exp (↑(-2*Real.pi*y*(-ξ))*Complex.I)) by fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro y
      rw [Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ y,F y).re = bandTriple a b ξ := by
    change (∫ y,F y) = (bandTriple a b ξ:ℂ) at hInv
    rw [hInv,Complex.ofReal_re]
  rw [show (∫ y,F y).re=(∫ y,(F y).re) from (integral_re hF).symm] at hre
  rw [←hre]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  unfold F
  rw [complexTriple_fourier _ _ (by exact_mod_cast ha),complexBand_fourier_profile a b ha hab y hy]
  rw [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re]
  rw [show -2*Real.pi*y*(-ξ)=2*Real.pi*ξ*y by ring,mul_comm]

/-- Strict positivity of the actual infinite profile's cubic Fourier cosine
coefficient, all real frequencies. No finite-band approximation remains. -/
theorem actual_profile_cube_cos_positive (a : ℕ) (ha : 0<a) (ξ : ℝ) :
    0 < ∫ y,(-cosTailErrorProfile ((a:ℝ)*y))^3*Real.cos (2*Real.pi*ξ*y) := by
  apply actual_profile_cube_cos_positive_of_finite_inversion a ha ξ
  exact Eventually.of_forall (fun n=>finite_band_fourier_inverse a (a+n) ha (Nat.le_add_right a n) ξ)

#print axioms finite_band_fourier_inverse
#print axioms actual_profile_cube_cos_positive
end SineResonance
