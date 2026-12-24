/- SPDX-License-Identifier: MIT -/
import QuarticTupleLimit
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def quartetLimitConst : ℝ := ∫ y,localLpEnvelope 4 y

theorem quartetLimitConst_nonneg : 0≤quartetLimitConst :=
  integral_nonneg fun y=>localLpEnvelope_nonneg 4 y (by norm_num)

theorem quartet_profile_abs_bound (a : Fin 4→ℕ) (ha : ∀i,0<a i) (y : ℝ) (hy : y≠0) :
    |∏ i,quartetProfile (a i) y|≤localLpEnvelope 4 y := by
  have h := four_product_abs_le (fun i=>quartetProfile (a i) y) (sharpGroupEnvelope 4 y)
    (fun i=>(quartet_scalar_bounds 2 (a i) (by norm_num) (ha i) (quartet_actual_midpoint 2 (by norm_num)) y hy).2.2)
  have he := sharpGroupEnvelope_power 4 y (by norm_num)
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at he
  exact h.trans_eq he

theorem quartet_profile_product_integrable (a : Fin 4→ℕ) (ha : ∀i,0<a i) :
    Integrable (fun y=>∏ i,quartetProfile (a i) y) := by
  apply (localLpEnvelope_integrable 4 (by norm_num)).mono'
  · have h (i : Fin 4) := quartetProfile_measurable (a i)
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs]
    exact quartet_profile_abs_bound a ha y hy

theorem quartet_profile_abs_integral_bound (a : Fin 4→ℕ) (ha : ∀i,0<a i) :
    (∫ y,|∏ i,quartetProfile (a i) y|)≤quartetLimitConst := by
  apply integral_mono_ae (quartet_profile_product_integrable a ha).abs (localLpEnvelope_integrable 4 (by norm_num))
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  exact quartet_profile_abs_bound a ha y hy

theorem quartetLimitTest_abs_le (a : Fin 4→ℕ) (ha : ∀i,0<a i) (ψ : ℝ→ℝ)
    (hb : ∀x,|ψ x|≤1) :
    |quartetLimitTest a ψ|≤quartetLimitConst*min (a 0:ℝ) (a 1:ℝ) := by
  unfold quartetLimitTest
  have h (r : ℝ) : |ψ r*(∫ y,∏ i,quartetProfile (a i) y)|≤quartetLimitConst := by
    rw [abs_mul]
    refine ((mul_le_mul_of_nonneg_right (hb r) (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
    exact abs_integral_le_integral_abs.trans (quartet_profile_abs_integral_bound a ha)
  calc
    _≤∑ r∈quartetCommonRoots a,|ψ r*(∫ y,∏ i,quartetProfile (a i) y)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _r∈quartetCommonRoots a,quartetLimitConst := sum_le_sum fun r _=>h r
    _≤_ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_min (quartetCommonRoots_card a 0) (quartetCommonRoots_card a 1)) quartetLimitConst_nonneg

theorem quartetWeightedLimit_summable (ψ : ℝ→ℝ) (hb : ∀x,|ψ x|≤1) :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*quartetLimitTest (quartetIndex z) ψ) := by
  apply Summable.of_norm
  apply (quartet_weighted_min_summable.mul_left quartetLimitConst).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (quartetCoeff_nonneg z)]
  have hh := quartetLimitTest_abs_le (quartetIndex z) (fun i=>Nat.succ_pos _) ψ hb
  refine (mul_le_mul_of_nonneg_left hh (quartetCoeff_nonneg z)).trans_eq ?_
  unfold quartetIndex
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem quartetWeightedFinite_summable (n : ℕ) (hn : 2≤n)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    Summable (fun z : Fin 4→ℕ=>quartetCoeff z*quartetFiniteTest n (quartetIndex z) ψ) := by
  apply Summable.of_norm
  apply ((quartetWeightedMajorant_summable.mul_left ((n:ℝ)⁻¹)).add
     (quartet_weighted_min_summable.mul_left quartetLimitConst)).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro z
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (quartetCoeff_nonneg z)]
  have h₁ := quartetFinite_test_error_bound n hn (quartetIndex z) (fun i=>Nat.succ_pos _) ψ hψ hper hb hl
  have h₂ := quartetLimitTest_abs_le (quartetIndex z) (fun i=>Nat.succ_pos _) ψ hb
  have h₃ : |quartetFiniteTest n (quartetIndex z) ψ|≤
      quartetGlobalMajorant (quartetIndex z)/(n:ℝ)+quartetLimitConst*min (quartetIndex z 0:ℝ) (quartetIndex z 1:ℝ) := by
    rw [show quartetFiniteTest n (quartetIndex z) ψ =
        (quartetFiniteTest n (quartetIndex z) ψ-quartetLimitTest (quartetIndex z) ψ)+quartetLimitTest (quartetIndex z) ψ by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  refine (mul_le_mul_of_nonneg_left h₃ (quartetCoeff_nonneg z)).trans_eq ?_
  unfold quartetWeightedMajorant quartetIndex
  simp only [Nat.cast_add,Nat.cast_one]
  ring

#print axioms quartet_profile_abs_integral_bound
#print axioms quartetWeightedLimit_summable
#print axioms quartetWeightedFinite_summable
end SineSquareTail
