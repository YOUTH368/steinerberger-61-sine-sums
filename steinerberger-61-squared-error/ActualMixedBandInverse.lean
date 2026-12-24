/- SPDX-License-Identifier: MIT -/
import MixedComplexBandTriple
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology FourierTransform
namespace SineResonance
open SineSquareTail Stein61Rate

theorem mixed_band_profile_integrable (a₁ a₂ a₃ b : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃) (hb : 0<b) :
    Integrable (fun y=>(bandProfile a₁ b y:ℂ)*(bandProfile a₂ b y:ℂ)*(bandProfile a₃ b y:ℂ)) := by
  apply ((localLpEnvelope_integrable 3 (by norm_num)).const_mul (8:ℝ)).mono'
  · unfold bandProfile
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    have h := mixed_band_profile_dom a₁ a₂ a₃ b h₁ h₂ h₃ hb y 0 hy
    simpa only [mul_zero,zero_mul,Real.cos_zero,mul_one,←Complex.ofReal_mul,
      Complex.norm_real] using h

theorem mixedComplexTriple_fourier_integrable (a₁ a₂ a₃ b : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃)
    (hb₁ : a₁≤b) (hb₂ : a₂≤b) (hb₃ : a₃≤b) :
    Integrable (𝓕 (mixedComplexTriple a₁ a₂ a₃ b)) := by
  apply (mixed_band_profile_integrable a₁ a₂ a₃ b h₁ h₂ h₃ (h₁.trans_le hb₁)).congr
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  rw [mixedComplexTriple_fourier _ _ _ _ (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃),
    complexBand_fourier_profile a₁ b h₁ hb₁ y hy, complexBand_fourier_profile a₂ b h₂ hb₂ y hy,
    complexBand_fourier_profile a₃ b h₃ hb₃ y hy]

theorem mixed_finite_band_inverse (a₁ a₂ a₃ b : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃)
    (hb₁ : a₁≤b) (hb₂ : a₂≤b) (hb₃ : a₃≤b) (ξ : ℝ) :
    (∫ y,bandProfile a₁ b y*bandProfile a₂ b y*bandProfile a₃ b y*Real.cos (2*Real.pi*ξ*y)) =
      mixedBandTriple a₁ a₂ a₃ b ξ := by
  have hInv := (mixedComplexTriple_integrable (a₁:ℝ) (a₂:ℝ) (a₃:ℝ) (b:ℝ)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)).fourierInv_fourier_eq
    (mixedComplexTriple_fourier_integrable a₁ a₂ a₃ b h₁ h₂ h₃ hb₁ hb₂ hb₃)
    (mixedComplexTriple_continuous a₁ a₂ a₃ b (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)).continuousAt (v:=ξ)
  rw [mixedComplexTriple_eq _ _ _ _ _ (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃),
    Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hInv
  let F (y : ℝ) := Complex.exp (↑(-2*Real.pi*y*(-ξ))*Complex.I) * 𝓕 (mixedComplexTriple a₁ a₂ a₃ b) y
  have hF : Integrable F := by
    apply (mixedComplexTriple_fourier_integrable a₁ a₂ a₃ b h₁ h₂ h₃ hb₁ hb₂ hb₃).bdd_mul
    · exact (show Continuous (fun y : ℝ=>Complex.exp (↑(-2*Real.pi*y*(-ξ))*Complex.I)) by fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro y
      rw [Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ y,F y).re = mixedBandTriple a₁ a₂ a₃ b ξ := by
    change (∫ y,F y) = (mixedBandTriple a₁ a₂ a₃ b ξ:ℂ) at hInv
    rw [hInv,Complex.ofReal_re]
  rw [show (∫ y,F y).re=(∫ y,(F y).re) from (integral_re hF).symm] at hre
  rw [←hre]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  unfold F
  rw [mixedComplexTriple_fourier _ _ _ _ (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃),
    complexBand_fourier_profile a₁ b h₁ hb₁ y hy, complexBand_fourier_profile a₂ b h₂ hb₂ y hy,
    complexBand_fourier_profile a₃ b h₃ hb₃ y hy]
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re]
  rw [show -2*Real.pi*y*(-ξ)=2*Real.pi*ξ*y by ring,mul_comm]

def positiveProfile (a : ℕ) (y : ℝ) : ℝ := -cosTailErrorProfile ((a:ℝ)*y)

theorem mixed_profile_pointwise (a : ℕ) (ha : 0<a) (B : ℕ→ℕ) (hB : Tendsto B atTop atTop)
    (y : ℝ) (hy : y≠0) :
    Tendsto (fun n=>bandProfile a (B n) y) atTop (𝓝 (positiveProfile a y)) := by
  have hh := (actual_profile_band_tendsto (a:ℝ) y (by exact_mod_cast ha) hy).comp
    (tendsto_natCast_atTop_atTop.comp hB)
  apply hh.congr'
  filter_upwards [hB.eventually (eventually_ge_atTop a)] with n hn
  exact actual_profile_band_integral (a:ℝ) (B n:ℝ) y (by exact_mod_cast ha) (by exact_mod_cast hn) hy

theorem mixed_profile_integral_tendsto (a₁ a₂ a₃ : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃)
    (B : ℕ→ℕ) (hB : Tendsto B atTop atTop) (ξ : ℝ) :
    Tendsto (fun n=>∫ y,bandProfile a₁ (B n) y*bandProfile a₂ (B n) y*bandProfile a₃ (B n) y*Real.cos (2*Real.pi*ξ*y))
      atTop (𝓝 (∫ y,positiveProfile a₁ y*positiveProfile a₂ y*positiveProfile a₃ y*Real.cos (2*Real.pi*ξ*y))) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y=>8*localLpEnvelope 3 y)
  · apply Eventually.of_forall
    intro n
    unfold bandProfile
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [hB.eventually (eventually_ge_atTop 1)] with n hn
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact mixed_band_profile_dom a₁ a₂ a₃ (B n) h₁ h₂ h₃ (by omega) y ξ hy
  · exact (localLpEnvelope_integrable 3 (by norm_num)).const_mul _
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact (((mixed_profile_pointwise a₁ h₁ B hB y hy).mul (mixed_profile_pointwise a₂ h₂ B hB y hy)).mul
      (mixed_profile_pointwise a₃ h₃ B hB y hy)).mul_const _

/-- Every triple of positive integer dilations of the actual positive-tail
profile has strictly positive Fourier cosine coefficient, at all real ξ. -/
theorem actual_mixed_profile_cos_positive (a₁ a₂ a₃ : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃) (ξ : ℝ) :
    0<∫ y,positiveProfile a₁ y*positiveProfile a₂ y*positiveProfile a₃ y*Real.cos (2*Real.pi*ξ*y) := by
  let B (n : ℕ) := max a₁ (max a₂ a₃)+n
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_add_left n _) tendsto_id
  have hB₁ (n : ℕ) : a₁≤B n := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hB₂ (n : ℕ) : a₂≤B n := (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
  have hB₃ (n : ℕ) : a₃≤B n := (le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨c,hc,hpos⟩ := mixedBand_eventually_positive (a₁:ℝ) (a₂:ℝ) (a₃:ℝ) ξ
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
  have hL := mixed_profile_integral_tendsto a₁ a₂ a₃ h₁ h₂ h₃ B hB ξ
  refine hc.trans_le (ge_of_tendsto hL ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hB).eventually hpos] with n hn
  rw [mixed_finite_band_inverse a₁ a₂ a₃ (B n) h₁ h₂ h₃ (hB₁ n) (hB₂ n) (hB₃ n) ξ]
  exact hn

#print axioms mixed_finite_band_inverse
#print axioms mixed_profile_integral_tendsto
#print axioms actual_mixed_profile_cos_positive
end SineResonance
