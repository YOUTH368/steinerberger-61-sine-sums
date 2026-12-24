/- SPDX-License-Identifier: MIT -/
import GeneralLpEnvelope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option warningAsError true
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate

/-- The first-moment envelope is integrable in the superquadratic range. -/
theorem singleMode_weightedEnvelope_le (p y : ℝ) (hp : 2<p) :
    |y| *localLpEnvelope p y ≤ localLpEnvelope p y + localLpEnvelope (p-1) y := by
  have hp0 : 0<p := by linarith
  have hp1 : 0<p-1 := by linarith
  by_cases hy : |y|≤1
  · exact (mul_le_of_le_one_left (localLpEnvelope_nonneg p y hp0) hy).trans
      (le_add_of_nonneg_right (localLpEnvelope_nonneg (p-1) y hp1))
  · have hypos : 0 < |y| := by linarith
    unfold localLpEnvelope
    rw [if_neg hy,if_neg hy]
    have he : |y| * |y|^(-p:ℝ)=|y|^(-(p-1):ℝ) := by
      nth_rw 1 [← Real.rpow_one |y|]
      rw [← Real.rpow_add hypos]
      congr 1
      ring
    rw [he]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg y) _)

theorem singleMode_actualProfile_firstMoment_integrable (p : ℝ) (hp : 2<p) :
    Integrable (fun y : ℝ => |y| * |cosTailErrorProfile y|^p) := by
  have hB := (localLpEnvelope_integrable p (by linarith)).add
    (localLpEnvelope_integrable (p-1) (by linarith))
  apply hB.mono'
  · have hm := cosTailErrorProfile_measurable
    exact (by fun_prop : Measurable (fun y : ℝ => |y| * |cosTailErrorProfile y|^p)).aestronglyMeasurable
  · have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
    exact (mul_le_mul_of_nonneg_left (cosTailErrorProfile_power_bound p (by linarith) y hy)
      (abs_nonneg y)).trans (singleMode_weightedEnvelope_le p y hp)

def singleModeRescaledMoment (n : ℕ) (p y : ℝ) : ℝ :=
  if |y|≤(n:ℝ)/2 then |y| * |cosTailError n (y/(n:ℝ))|^p else 0

/-- Exact convergence of the first absolute moment on the expanding
microscopic half-cell, with the actual formal cosine-tail definitions. -/
theorem singleMode_actual_firstMoment_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ => ∫ y : ℝ, singleModeRescaledMoment n p y) atTop
      (𝓝 (∫ y : ℝ, |y| * |cosTailErrorProfile y|^p)) := by
  have hp1 : 1<p := by linarith
  have hB := (localLpEnvelope_integrable p hp1).add
    (localLpEnvelope_integrable (p-1) (by linarith : 1<p-1))
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun y => localLpEnvelope p y + localLpEnvelope (p-1) y)
  · refine Eventually.of_forall fun n => ?_
    have hmeas : Measurable (cosTailError n) := by
      unfold cosTailError
      apply Measurable.add
      · unfold Stein61.cosHarmonic
        fun_prop
      · exact Real.measurable_log.comp (by fun_prop)
    unfold singleModeRescaledMoment
    exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) measurable_const).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    unfold singleModeRescaledMoment
    by_cases hc : |y|≤(n:ℝ)/2
    · rw [if_pos hc,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
      have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hc' : |y|/(n:ℝ)≤1/2 := (div_le_iff₀ hnR).2 (by linarith)
      exact (mul_le_mul_of_nonneg_left
        (cosTailError_scaled_power_bound n (by omega) p (by linarith) y hy hc')
        (abs_nonneg _)).trans (singleMode_weightedEnvelope_le p y hp)
    · rw [if_neg hc,norm_zero]
      exact add_nonneg (localLpEnvelope_nonneg p y (by linarith))
        (localLpEnvelope_nonneg (p-1) y (by linarith))
  · exact hB
  · have hz : ∀ᵐ y : ℝ ∂volume, y≠0 := by rw [ae_iff]; simp
    filter_upwards [hz] with y hy
    have ht := (Real.continuousAt_rpow_const (|cosTailErrorProfile y|) p
      (Or.inr (by linarith : 0≤p))).tendsto.comp (cosTailError_scaled_tendsto y hy).abs
    have hlim := ht.const_mul |y|
    apply hlim.congr'
    have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (show (0:ℝ)<1/2 by norm_num)
    filter_upwards [tendsto_atTop.1 hN |y|] with n hn
    have hw : |y|≤(n:ℝ)/2 := by linarith
    simp [singleModeRescaledMoment,hw]

#print axioms singleMode_weightedEnvelope_le
#print axioms singleMode_actualProfile_firstMoment_integrable
#print axioms singleMode_actual_firstMoment_tendsto
end SineSquareTail
