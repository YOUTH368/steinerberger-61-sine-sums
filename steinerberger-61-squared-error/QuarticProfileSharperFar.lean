/- SPDX-License-Identifier: MIT -/
import QuarticProfileSharpBounds
set_option warningAsError true
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Interval Topology
namespace SineResonance
open SineSquareTail Stein61Rate SuperquadraticMidpointActual

def cosineTailSecondRemainder (A x:ℝ) : ℝ := 2*(x^3)⁻¹*(Real.cos (A*x)/(A^2))

theorem cosineTailSecondRemainder_integrableOn (A:ℝ) :
    IntegrableOn (cosineTailSecondRemainder A) (Ioi (1:ℝ)) volume := by
  have hI : IntegrableOn (fun x : ℝ=>x^(-3:ℝ)) (Ioi (1:ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  apply (hI.const_mul (2*|(A^2)⁻¹|)).mono'
  · exact (by unfold cosineTailSecondRemainder; fun_prop : Measurable (cosineTailSecondRemainder A)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0<x := zero_lt_one.trans hx
    unfold cosineTailSecondRemainder
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity:0≤(2:ℝ)),
      abs_of_nonneg (inv_nonneg.mpr (by positivity:0≤x^3)),div_eq_mul_inv,abs_mul,
      Real.rpow_neg hx0.le, show x^(3:ℝ)=x^3 by norm_cast]
    calc
      _ ≤ 2*(x^3)⁻¹*(1*|(A^2)⁻¹|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (A*x)) (abs_nonneg _)) (by positivity)
      _ = _ := by ring

/-- A second, genuine integration by parts on a finite interval. -/
theorem cosine_remainder_second_parts (A b:ℝ) (hA:A≠0) (hb:1≤b) :
    (∫ x in (1:ℝ)..b,cosineTailRemainder A x) =
      -(b^2)⁻¹*(Real.cos (A*b)/(A^2))+Real.cos A/(A^2)-
      (∫ x in (1:ℝ)..b,cosineTailSecondRemainder A x) := by
  have hpos : ∀ x∈uIcc (1:ℝ) b,0<x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact zero_lt_one.trans_le hx.1
  have hu : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc (1:ℝ) b) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have hv : Continuous (fun x : ℝ => -(Real.cos (A*x)/(A^2))) := by fun_prop
  have huu (x : ℝ) (hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt (fun x : ℝ => (x^2)⁻¹) (-2*(x^3)⁻¹) x := by
    have hx0 := (hpos x (Ioo_subset_Icc_self hx)).ne'
    have h := ((hasDerivAt_id x).pow 2).inv (pow_ne_zero 2 hx0)
    change HasDerivAt (fun t : ℝ => (t^2)⁻¹) (-(2*x^(2-1)*1)/(x^2)^2) x at h
    have h' : HasDerivAt (fun t : ℝ => (t^2)⁻¹) (-(2*x)/(x^2)^2) x := by
      simpa using h
    have he : -(2*x)/(x^2)^2=-2*(x^3)⁻¹ := by field_simp [hx0]
    rwa [he] at h' 
  have hvv (x : ℝ) (_hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt (fun x : ℝ => -(Real.cos (A*x)/(A^2))) (Real.sin (A*x)/A) x := by
    have h := (((Real.hasDerivAt_cos (A*x)).comp x ((hasDerivAt_id x).const_mul A)).div_const (A^2)).neg
    change HasDerivAt (fun t : ℝ => -(Real.cos (A*t)/(A^2))) (-(-Real.sin (A*x)*(A*1)/(A^2))) x at h
    have h' : HasDerivAt (fun t : ℝ => -(Real.cos (A*t)/(A^2))) (-(-Real.sin (A*x)*A/(A^2))) x := by
      simpa using h
    have he : -(-Real.sin (A*x)*A/(A^2))=Real.sin (A*x)/A := by field_simp [hA]
    rwa [he] at h' 
  have hu' : IntervalIntegrable (fun x : ℝ => -2*(x^3)⁻¹) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ (fun x hx => pow_ne_zero 3 (hpos x hx).ne'))
  have hv' : IntervalIntegrable (fun x : ℝ => Real.sin (A*x)/A) volume 1 b :=
    (by fun_prop : Continuous (fun x : ℝ => Real.sin (A*x)/A)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn huu hvv hu' hv'
  have hR : (fun x : ℝ => -2*(x^3)⁻¹*(-(Real.cos (A*x)/(A^2))))=cosineTailSecondRemainder A := by
    funext x
    unfold cosineTailSecondRemainder
    ring
  rw [hR] at h
  simp only [cosineTailRemainder, one_pow, inv_one, one_mul, mul_one] at h ⊢
  linarith

theorem cosine_remainder_second_identity (A:ℝ) (hA:A≠0) :
    (∫ x in Ioi (1:ℝ),cosineTailRemainder A x) =
      Real.cos A/(A^2)-(∫ x in Ioi (1:ℝ),cosineTailSecondRemainder A x) := by
  have hb : Tendsto (fun b : ℝ => -(b^2)⁻¹*(Real.cos (A*b)/(A^2))) atTop (𝓝 0) := by
    have hi : Tendsto (fun b : ℝ => (b^2)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow,zero_pow (by norm_num:2≠0)] using
        ((tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0)).pow 2)
    have hh : Tendsto (fun b : ℝ => (b^2)⁻¹*|(A^2)⁻¹|) atTop (𝓝 0) := by
      simpa only [zero_mul] using hi.mul_const |(A^2)⁻¹|
    apply squeeze_zero_norm' _ hh
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b _hb
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),div_eq_mul_inv,abs_mul]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (A*b)) (abs_nonneg ((A^2)⁻¹))) (by positivity)
  have hR := intervalIntegral_tendsto_integral_Ioi (1:ℝ) (cosineTailSecondRemainder_integrableOn A) tendsto_id
  have hL := intervalIntegral_tendsto_integral_Ioi (1:ℝ) (cosineTailRemainder_integrableOn A) tendsto_id
  have h := (hb.add_const (Real.cos A/(A^2))).sub hR
  have h' : Tendsto (fun b : ℝ => ∫ x in (1:ℝ)..b,cosineTailRemainder A x) atTop
      (𝓝 (Real.cos A/(A^2)-(∫ x in Ioi (1:ℝ),cosineTailSecondRemainder A x))) := by
    apply (show Tendsto (fun b : ℝ => -(b^2)⁻¹*(Real.cos (A*b)/(A^2))+
      Real.cos A/(A^2)-(∫ x in (1:ℝ)..b,cosineTailSecondRemainder A x)) atTop
      (𝓝 (Real.cos A/(A^2)-(∫ x in Ioi (1:ℝ),cosineTailSecondRemainder A x))) by simpa using h).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    exact (cosine_remainder_second_parts A b hA hb).symm
  exact tendsto_nhds_unique hL h'

theorem cosine_remainder_second_abs_integral (A:ℝ) :
    (∫ x in Ioi (1:ℝ),|cosineTailSecondRemainder A x|)≤|(A^2)⁻¹| := by
  have hI : IntegrableOn (fun x : ℝ=>x^(-3:ℝ)) (Ioi (1:ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have he : (∫ x in Ioi (1:ℝ),x^(-3:ℝ))=1/2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  have h : (∫ x in Ioi (1:ℝ),|cosineTailSecondRemainder A x|)≤
      ∫ x in Ioi (1:ℝ),(2*|(A^2)⁻¹|)*x^(-3:ℝ) := by
    apply setIntegral_mono_on (cosineTailSecondRemainder_integrableOn A).abs (hI.const_mul _) measurableSet_Ioi
    intro x hx
    have hx0 : 0<x := zero_lt_one.trans hx
    unfold cosineTailSecondRemainder
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity:0≤(2:ℝ)),
      abs_of_nonneg (inv_nonneg.mpr (by positivity:0≤x^3)),div_eq_mul_inv,abs_mul,
      Real.rpow_neg hx0.le, show x^(3:ℝ)=x^3 by norm_cast]
    calc
      _ ≤ 2*(x^3)⁻¹*(1*|(A^2)⁻¹|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (A*x)) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [MeasureTheory.integral_const_mul,he] at h
  linarith

/-- Sharper actual scalar profile bound: second integration by parts. -/
theorem actual_positive_profile_abs_sharper_far (y:ℝ) (hy:y≠0) :
    |cosTailErrorProfile y|≤|(2*Real.pi*y)⁻¹|+2*|((2*Real.pi*y)^2)⁻¹| := by
  let A := 2*Real.pi*y
  have hA : A≠0 := mul_ne_zero (by positivity : (2*Real.pi:ℝ)≠0) hy
  rw [←abs_neg,←cosineImproperFromOne_eq_neg_profile y hy]
  change |cosineImproperFromOne A|≤|A⁻¹|+2*|(A^2)⁻¹|
  rw [cosineImproperFromOne,cosine_remainder_second_identity A hA]
  have hT : |Real.sin A/A|≤|A⁻¹| := by
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one A) (abs_nonneg _)).trans_eq (one_mul _)
  have hT2 : |Real.cos A/(A^2)|≤|(A^2)⁻¹| := by
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one A) (abs_nonneg _)).trans_eq (one_mul _)
  calc
    _≤|- (Real.sin A/A)|+|Real.cos A/(A^2)-(∫ x in Ioi (1:ℝ),cosineTailSecondRemainder A x)| := abs_add_le _ _
    _≤|A⁻¹|+(|Real.cos A/(A^2)|+|∫ x in Ioi (1:ℝ),cosineTailSecondRemainder A x|) :=
      add_le_add (by simpa only [abs_neg] using hT) (by simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le (Real.cos A/(A^2)) (-(∫ x in Ioi (1:ℝ),cosineTailSecondRemainder A x))))
    _≤|A⁻¹|+(|(A^2)⁻¹|+|(A^2)⁻¹|) :=
      add_le_add_right (add_le_add hT2 (abs_integral_le_integral_abs.trans (cosine_remainder_second_abs_integral A))) _
    _=_ := by ring

theorem actual_positive_profile_scaled_abs_sharper_far (z:ℝ) (hz:0<z) :
    |cosTailErrorProfile (z/(2*Real.pi))|≤1/z+2/z^2 := by
  have hπ : (2*Real.pi:ℝ)≠0 := by positivity
  have h := actual_positive_profile_abs_sharper_far (z/(2*Real.pi)) (div_ne_zero hz.ne' hπ)
  rw [show 2*Real.pi*(z/(2*Real.pi))=z by field_simp,abs_of_pos (inv_pos.mpr hz),abs_of_nonneg (inv_nonneg.mpr (sq_nonneg z))] at h
  simpa only [one_div,div_eq_mul_inv,one_mul] using h

#print axioms cosine_remainder_second_identity
#print axioms actual_positive_profile_abs_sharper_far
#print axioms actual_positive_profile_scaled_abs_sharper_far
end SineResonance
