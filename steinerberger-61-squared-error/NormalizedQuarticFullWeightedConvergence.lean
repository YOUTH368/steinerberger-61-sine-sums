/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTruncatedBounds
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

/-- Weighted L4 moment convergence for actual normalized resonance profiles,
under increasing positive Fourier prefixes; no bound on the limiting
weighted integral is assumed or asserted. -/
theorem fullResWeightedFourth_tendsto (q : ℕ) (hq : 0<q) :
    Tendsto (fun N=>∫ y,|y| * |finiteResProfile (prefixModes N) (fullResWeight q) y|^4)
      atTop (𝓝 (∫ y,|y| * |fullResProfile q y|^4)) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y=>localLpEnvelope 4 y+localLpEnvelope 3 y)
  · apply Eventually.of_forall
    intro N
    simp_rw [finiteResProfile_eq_positive_sum,positiveProfile]
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro N
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have h := prefixPower_dom q N 4 hq (by decide) y hy
    have hw := singleMode_weightedEnvelope_le 4 y (by norm_num)
    norm_num at h hw ⊢
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg y)).trans hw
  · exact (localLpEnvelope_integrable 4 (by norm_num)).add (localLpEnvelope_integrable 3 (by norm_num))
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact ((prefixResProfile_tendsto q hq y hy).abs.pow 4).const_mul |y|

def truncatedFirst (M q : ℕ) : ℝ := ∫ y,|y| * truncatedResProfile M q y^4

def actualFirst (q : ℕ) : ℝ := ∫ y,|y| * actualResProfile q y^4

theorem truncatedFirst_scaling (M q : ℕ) (hq:0<q) :
    truncatedFirst M q=(qWeightMass q)^4/(q:ℝ)^2*
      (∫ t,|t| * |finiteResProfile (prefixModes (M/q)) (fullResWeight q) t|^4) := by
  let f (t:ℝ) := |t| * |finiteResProfile (prefixModes (M/q)) (fullResWeight q) t|^4
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have he : (fun y=>|y| * truncatedResProfile M q y^4) =
      (fun y=>(qWeightMass q)^4/(q:ℝ) * f ((q:ℝ)*y)) := by
    funext y
    rw [truncatedResProfile_eq_scaled M q hq,mul_pow]
    unfold f
    rw [abs_mul,abs_of_pos hqR]
    have habs (z:ℝ) : |z|^4=z^4 := by rw [←abs_pow,abs_of_nonneg (by positivity)]
    rw [habs]
    field_simp
  unfold truncatedFirst
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f]
  rw [abs_of_pos (inv_pos.mpr hqR),smul_eq_mul]
  unfold f
  ring

theorem actualFirst_scaling (q : ℕ) (hq:0<q) :
    actualFirst q=(qWeightMass q)^4/(q:ℝ)^2*
      (∫ t,|t| * |fullResProfile q t|^4) := by
  let f (t:ℝ) := |t| * |fullResProfile q t|^4
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have he : (fun y=>|y| * actualResProfile q y^4) =
      (fun y=>(qWeightMass q)^4/(q:ℝ) * f ((q:ℝ)*y)) := by
    funext y
    rw [actualResProfile_eq_scaled q hq,mul_pow]
    unfold f
    rw [abs_mul,abs_of_pos hqR]
    have habs (z:ℝ) : |z|^4=z^4 := by rw [←abs_pow,abs_of_nonneg (by positivity)]
    rw [habs]
    field_simp
  unfold actualFirst
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f]
  rw [abs_of_pos (inv_pos.mpr hqR),smul_eq_mul]
  unfold f
  ring

theorem truncatedFirst_tendsto_one : Tendsto (fun M=>truncatedFirst M 1) atTop (𝓝 (actualFirst 1)) := by
  simp_rw [truncatedFirst_scaling _ 1 (by decide),actualFirst_scaling 1 (by decide)]
  simp only [Nat.div_one,Nat.cast_one,one_pow,div_one]
  exact (fullResWeightedFourth_tendsto 1 (by decide)).const_mul _

#print axioms fullResWeightedFourth_tendsto
#print axioms truncatedFirst_scaling
#print axioms actualFirst_scaling
#print axioms truncatedFirst_tendsto_one
end NormalizedQuarticGap
