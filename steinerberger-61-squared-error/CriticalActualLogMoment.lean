/- SPDX-License-Identifier: MIT -/
import CriticalProfileLogMoment
import OneModeActualCircleMoment
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open Stein61 Stein61Rate SuperquadraticMidpointActual SingleModeSuperquadratic

def criticalActualMomentFun (n : ℕ) (y : ℝ) : ℝ :=
  y*(cosTailError n (y/(n:ℝ)))^2

theorem criticalActualMomentFun_measurable (n : ℕ) :
    Measurable (criticalActualMomentFun n) := by
  have hmeas : Measurable (cosTailError n) := by
    unfold cosTailError
    apply Measurable.add
    · unfold Stein61.cosHarmonic
      fun_prop
    · exact Real.measurable_log.comp (by fun_prop)
  unfold criticalActualMomentFun
  fun_prop

theorem criticalActualMoment_bound (n : ℕ) (hn : 0<n) (y : ℝ) (hy : y ≠ 0)
    (hc : |y|/(n:ℝ)≤1/2) :
    |criticalActualMomentFun n y| ≤ |y| * localLpEnvelope 2 y := by
  have h := cosTailError_scaled_power_bound n hn 2 (by norm_num) y hy hc
  rw [Real.rpow_two, sq_abs] at h
  unfold criticalActualMomentFun
  rw [abs_mul,abs_of_nonneg (sq_nonneg (cosTailError n (y/(n:ℝ))))]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem criticalActualMoment_intervalIntegrable (n : ℕ) (hn : 0<n) (R : ℝ)
    (hR : 0≤R) (hRn : R≤(n:ℝ)/2) :
    IntervalIntegrable (criticalActualMomentFun n) volume 0 R := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hR).2
  have henv : IntegrableOn (fun y => R*localLpEnvelope 2 y) (Icc 0 R) :=
    ((localLpEnvelope_integrable 2 (by norm_num)).const_mul R).integrableOn
  apply henv.mono'
  · exact (criticalActualMomentFun_measurable n).aestronglyMeasurable
  · have hz : ∀ᵐ y : ℝ ∂volume.restrict (Icc 0 R), y≠0 :=
      ae_restrict_of_ae (by rw [ae_iff];simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc,hz] with y hy hz
    have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have hc : |y|/(n:ℝ)≤1/2 := by rw [abs_of_nonneg hy.1];exact (div_le_iff₀ hn0).2 (by linarith [hy.2])
    rw [Real.norm_eq_abs]
    exact (criticalActualMoment_bound n hn y hz hc).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hy.1];exact hy.2)
        (localLpEnvelope_nonneg 2 y (by norm_num)))

theorem criticalActualMoment_near_bound (n : ℕ) (hn : 4≤n) :
    |∫ y in (0:ℝ)..2, criticalActualMomentFun n y| ≤
      2*(∫ y : ℝ, localLpEnvelope 2 y) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hi := (localLpEnvelope_integrable 2 (by norm_num)).const_mul (2:ℝ)
  have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff];simp
  have hbound : ∀ᵐ y : ℝ ∂volume, y∈Ioc 0 2 → ‖criticalActualMomentFun n y‖≤2*localLpEnvelope 2 y := by
    filter_upwards [hz] with y hz hy
    have hc : |y|/(n:ℝ)≤1/2 := by rw [abs_of_pos hy.1]; exact (div_le_iff₀ hn0).2 (by linarith [hy.2])
    rw [Real.norm_eq_abs]
    exact (criticalActualMoment_bound n (by omega) y hz hc).trans
      (mul_le_mul_of_nonneg_right (by rw [abs_of_pos hy.1];exact hy.2) (localLpEnvelope_nonneg 2 y (by norm_num)))
  have hb := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ)≤2) hbound hi.intervalIntegrable
  simp only [Real.norm_eq_abs,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)] at hb
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)]
  exact hb.trans ((setIntegral_le_integral hi (Eventually.of_forall fun y=>mul_nonneg (by norm_num) (localLpEnvelope_nonneg 2 y (by norm_num)))).trans_eq
    (integral_const_mul _ _))

def criticalMidpointConst : ℝ := 1+Real.pi^2/24

theorem criticalActualMoment_far_pointwise (n : ℕ) (hn : 4≤n) (y : ℝ)
    (hy : 2≤y) (hyn : y≤(n:ℝ)/2) :
    |criticalActualMomentFun n y-y*(cosTailErrorProfile y)^2| ≤
      2*criticalMidpointConst/(n:ℝ) := by
  have hy0 : 0<y := by linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hc : |y|/(n:ℝ)≤1/2 := by rw [abs_of_pos hy0];exact (div_le_iff₀ hn0).2 (by linarith)
  have hb := cosineTailError_uniform_midpoint n (by omega) y hy0.ne' hc
  have hp := cosTailErrorProfile_power_bound 1 (by norm_num) y hy0.ne'
  have ha := cosTailError_scaled_power_bound n (by omega) 1 (by norm_num) y hy0.ne' hc
  unfold localLpEnvelope at hp ha
  rw [abs_of_pos hy0,if_neg (by linarith : ¬y≤1),Real.rpow_one,Real.rpow_neg_one] at hp ha
  let a := cosTailError n (y/(n:ℝ))
  let b := cosTailErrorProfile y
  have hsum : |a+b|≤2*y⁻¹ := (abs_add_le _ _).trans (by dsimp [a,b];linarith)
  unfold criticalActualMomentFun
  change |y*a^2-y*b^2|≤_
  rw [show y*a^2-y*b^2=y*((a-b)*(a+b)) by ring,abs_mul,abs_mul,abs_of_pos hy0]
  calc
    _ ≤ y*((criticalMidpointConst/(n:ℝ))*(2*y⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hb hsum (abs_nonneg _) (by unfold criticalMidpointConst; positivity)) hy0.le
    _ = _ := by field_simp

theorem criticalActualMoment_far_bound (n : ℕ) (hn : 4≤n) :
    |(∫ y in (2:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) -
      ∫ y in (2:ℝ)..(n:ℝ)/2,y*(cosTailErrorProfile y)^2| ≤ criticalMidpointConst := by
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hR : (2:ℝ)≤(n:ℝ)/2 := by linarith
  have hi := criticalActualMoment_intervalIntegrable n (by omega) ((n:ℝ)/2) (by positivity) le_rfl
  have hi' : IntervalIntegrable (criticalActualMomentFun n) volume 2 ((n:ℝ)/2) :=
    hi.mono_set (by rw [uIcc_of_le hR,uIcc_of_le (by positivity : 0≤(n:ℝ)/2)]; exact Icc_subset_Icc_left (by norm_num))
  have hj : IntervalIntegrable (fun y : ℝ=>y*(cosTailErrorProfile y)^2) volume 2 ((n:ℝ)/2) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.mul
    apply ContinuousOn.pow
    intro y hy
    rw [uIcc_of_le hR] at hy
    exact (actualProfile_hasDerivAt y (by linarith [hy.1] : y≠0)).continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_sub hi' hj]
  have hh : ∀ y∈uIoc (2:ℝ) ((n:ℝ)/2),
      ‖criticalActualMomentFun n y-y*(cosTailErrorProfile y)^2‖≤2*criticalMidpointConst/(n:ℝ) := by
    intro y hy
    rw [uIoc_of_le hR] at hy
    rw [Real.norm_eq_abs]
    exact criticalActualMoment_far_pointwise n hn y hy.1.le hy.2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(n:ℝ)/2-2)] at h
  refine h.trans ?_
  have hC : 0≤2*criticalMidpointConst/(n:ℝ) := by unfold criticalMidpointConst;positivity
  calc
    _ ≤ (2*criticalMidpointConst/(n:ℝ))*((n:ℝ)/2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by field_simp

/-- Uniform O(1) remainder for the actual one-mode positive half-cell critical moment. -/
theorem criticalActualMoment_log_bound (n : ℕ) (hn : 4≤n) :
    |(∫ y in (0:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) -
      Real.log ((n:ℝ)/4)/(2*(2*Real.pi)^2)| ≤
      2*(∫ y : ℝ,localLpEnvelope 2 y)+criticalMidpointConst+3 := by
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hR : (2:ℝ)≤(n:ℝ)/2 := by linarith
  have hN := criticalActualMoment_near_bound n hn
  have hF := criticalActualMoment_far_bound n hn
  have hP := critical_profile_log_moment ((n:ℝ)/2) hR
  rw [show (n:ℝ)/2/2=(n:ℝ)/4 by ring] at hP
  have hi := criticalActualMoment_intervalIntegrable n (by omega) 2 (by norm_num) hR
  have hj := criticalActualMoment_intervalIntegrable n (by omega) ((n:ℝ)/2) (by positivity) le_rfl
  have hj' : IntervalIntegrable (criticalActualMomentFun n) volume 2 ((n:ℝ)/2) :=
    hj.mono_set (by rw [uIcc_of_le hR,uIcc_of_le (by positivity : 0≤(n:ℝ)/2)]; exact Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj']
  have htriangle := abs_sub_le (∫ y in (2:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y)
    (∫ y in (2:ℝ)..(n:ℝ)/2,y*(cosTailErrorProfile y)^2)
    (Real.log ((n:ℝ)/4)/(2*(2*Real.pi)^2))
  rw [show (∫ y in (0:ℝ)..2,criticalActualMomentFun n y) +
    (∫ y in (2:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) - _ =
    (∫ y in (0:ℝ)..2,criticalActualMomentFun n y) +
    ((∫ y in (2:ℝ)..(n:ℝ)/2,criticalActualMomentFun n y) -
      Real.log ((n:ℝ)/4)/(2*(2*Real.pi)^2)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

#print axioms criticalActualMoment_log_bound
end SineSquareTail
