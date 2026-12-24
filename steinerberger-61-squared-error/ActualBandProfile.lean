/- SPDX-License-Identifier: MIT -/
import FiniteResonantMassP4
import PositiveBandTriple
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology Interval
namespace SineResonance
open SineSquareTail Stein61Rate

/-- Exact cosine-band integration identity with the actual public profile.
No Fourier inversion theorem is used in this identity. -/
theorem actual_profile_band_integral (a b y : ℝ) (ha : 0<a) (hab : a≤b) (hy : y≠0) :
    (∫ t in a..b, Real.cos (2*Real.pi*y*t)/t) =
      cosTailErrorProfile (b*y)-cosTailErrorProfile (a*y) := by
  have hc : ContinuousOn (fun t : ℝ=>Real.cos (2*Real.pi*y*t)/t) (uIcc a b) := by
    apply ContinuousOn.div (by fun_prop) continuous_id.continuousOn
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact ne_of_gt (ha.trans_le ht.1)
  have hd (t : ℝ) (ht : t∈uIcc a b) :
      HasDerivAt (fun t : ℝ=>cosTailErrorProfile (t*y)) (Real.cos (2*Real.pi*y*t)/t) t := by
    rw [uIcc_of_le hab] at ht
    have ht0 := ne_of_gt (ha.trans_le ht.1)
    have hh := (actualProfile_hasDerivAt (t*y) (mul_ne_zero ht0 hy)).comp t
      ((hasDerivAt_id t).mul_const y)
    have he : Real.cos (2*Real.pi*y*t)/t = Real.cos (2*Real.pi*(t*y))/(t*y)*(1*y) := by
      rw [show 2*Real.pi*y*t=2*Real.pi*(t*y) by ring]
      field_simp [ht0,hy]
    rw [he]
    exact hh
  exact integral_eq_sub_of_hasDerivAt (fun t ht=>hd t ht) hc.intervalIntegrable

theorem actual_profile_band_tendsto (a y : ℝ) (ha : 0<a) (hy : y≠0) :
    Tendsto (fun b=>∫ t in a..b, Real.cos (2*Real.pi*y*t)/t) atTop
      (𝓝 (-cosTailErrorProfile (a*y))) := by
  have hAbs : Tendsto (fun b : ℝ=>|b*y|) atTop atTop := by
    simp_rw [abs_mul]
    have hh : Tendsto (fun b : ℝ=>|b|) atTop atTop := by
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      simp [abs_of_nonneg hb]
    exact hh.atTop_mul_const (abs_pos.mpr hy)
  have hz : Tendsto (fun b : ℝ=>cosTailErrorProfile (b*y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun b : ℝ=>|b*y|⁻¹) (Eventually.of_forall (fun _=>norm_nonneg _))
    · filter_upwards [hAbs.eventually (eventually_gt_atTop (1:ℝ))] with b hb
      have h := cosTailErrorProfile_power_bound 1 (by norm_num) (b*y)
        (fun hh=>by rw [hh,abs_zero] at hb; linarith)
      unfold localLpEnvelope at h
      rw [if_neg (not_le_of_gt hb)] at h
      rw [Real.norm_eq_abs]
      simpa only [Real.rpow_one,Real.rpow_neg_one] using h
    · exact tendsto_inv_atTop_zero.comp hAbs
  have hh := hz.sub (tendsto_const_nhds (x:=cosTailErrorProfile (a*y)))
  rw [zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (actual_profile_band_integral a b y ha hb hy).symm

#print axioms actual_profile_band_integral
#print axioms actual_profile_band_tendsto
end SineResonance
