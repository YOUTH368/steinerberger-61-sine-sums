/- SPDX-License-Identifier: MIT -/
import ActualBandProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology Interval
namespace SineResonance
open SineSquareTail Stein61Rate

def bandProfile (a b : ℕ) (y : ℝ) : ℝ :=
  cosTailErrorProfile ((b:ℝ)*y)-cosTailErrorProfile ((a:ℝ)*y)

theorem bandProfile_cube_cos_dom (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (y ξ : ℝ) (hy : y≠0) :
    ‖bandProfile a b y^3 * Real.cos (2*Real.pi*ξ*y)‖≤8*localLpEnvelope 3 y := by
  have h1 := profile_power_bound_dilated 3 y (by norm_num) hy a ha
  have h2 := profile_power_bound_dilated 3 y (by norm_num) hy b hb
  have h3 (x : ℝ) : x^(3:ℝ)=x^(3:ℕ) := Real.rpow_natCast x 3
  rw [h3] at h1 h2
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _≤|bandProfile a b y|^3 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _≤4*(|cosTailErrorProfile ((a:ℝ)*y)|^3+|cosTailErrorProfile ((b:ℝ)*y)|^3) := by
      have he : |bandProfile a b y|≤|cosTailErrorProfile ((a:ℝ)*y)|+|cosTailErrorProfile ((b:ℝ)*y)| := by
        unfold bandProfile
        rw [abs_sub_comm]
        rw [sub_eq_add_neg]; simpa only [abs_neg] using abs_add_le (cosTailErrorProfile ((a:ℝ)*y)) (-cosTailErrorProfile ((b:ℝ)*y))
      have hA := abs_nonneg (cosTailErrorProfile ((a:ℝ)*y))
      have hB := abs_nonneg (cosTailErrorProfile ((b:ℝ)*y))
      have h : |bandProfile a b y|^3≤(|cosTailErrorProfile ((a:ℝ)*y)|+|cosTailErrorProfile ((b:ℝ)*y)|)^3 := pow_le_pow_left₀ (abs_nonneg _) he 3
      nlinarith [mul_nonneg (sq_nonneg (|cosTailErrorProfile ((a:ℝ)*y)|-|cosTailErrorProfile ((b:ℝ)*y)|))
        (add_nonneg hA hB)]
    _≤_ := by linarith

/-- Cubic cosine coefficient convergence for true finite reciprocal bands to
the actual infinite-tail profile. This closes the infinite-band DCT step;
it does not assert the remaining finite-band Fourier inversion identity. -/
theorem actual_band_cubic_cos_tendsto (a : ℕ) (ha : 0<a) (ξ : ℝ) :
    Tendsto (fun n : ℕ=>∫ y,bandProfile a (a+n) y^3*Real.cos (2*Real.pi*ξ*y))
      atTop (𝓝 (∫ y,(-cosTailErrorProfile ((a:ℝ)*y))^3*Real.cos (2*Real.pi*ξ*y))) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y=>8*localLpEnvelope 3 y)
  · apply Eventually.of_forall
    intro n
    unfold bandProfile
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact bandProfile_cube_cos_dom a (a+n) ha (by omega) y ξ hy
  · exact (localLpEnvelope_integrable 3 (by norm_num)).const_mul _
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    have hn : Tendsto (fun n : ℕ=>((a+n:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n=>Nat.le_add_left n a) tendsto_id)
    have hh := (actual_profile_band_tendsto (a:ℝ) y (by exact_mod_cast ha) hy).comp hn
    have hB : Tendsto (fun n : ℕ=>bandProfile a (a+n) y) atTop (𝓝 (-cosTailErrorProfile ((a:ℝ)*y))) := by
      apply hh.congr
      intro n
      unfold bandProfile
      exact actual_profile_band_integral (a:ℝ) ((a+n:ℕ):ℝ) y (by exact_mod_cast ha) (by exact_mod_cast Nat.le_add_right a n) hy
    exact (hB.pow 3).mul_const _

#print axioms bandProfile_cube_cos_dom
#print axioms actual_band_cubic_cos_tendsto
end SineResonance
