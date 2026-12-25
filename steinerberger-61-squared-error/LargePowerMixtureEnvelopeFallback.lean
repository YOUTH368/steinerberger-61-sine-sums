/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullCubicQ3
import LargePowerScalarEnvelope
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap SineResonance SineSquareTail Stein61Rate

theorem positive_mode_log_envelope (k:ℕ) (hk:0<k) (y:ℝ) (hy:y≠0) :
    |positiveProfile k y|≤max (-Real.log |y|-2) 1 := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  unfold positiveProfile
  rw [abs_neg]
  have hh := scalar_profile_log_envelope ((k:ℝ)*y) (mul_ne_zero hkR.ne' hy)
  rw [abs_mul,abs_of_pos hkR] at hh
  have hL : -Real.log ((k:ℝ)*|y|)≤-Real.log |y| := by
    apply neg_le_neg
    exact Real.log_le_log (abs_pos.mpr hy) (by simpa using mul_le_mul_of_nonneg_right hk1 (abs_nonneg y))
  exact hh.trans (max_le_max (sub_le_sub_right hL _) le_rfl)

theorem fullResProfile_abs_bound_of_modes (q:ℕ) (hq:0<q) (y C:ℝ) (hy:y≠0)
    (hmode:∀k:ℕ, |positiveProfile (k+1) y|≤C) :
    |fullResProfile q y|≤C := by
  have hw := (fullResWeight_summable q hq).mul_right C
  have hs := fullResProfile_summable q hq y hy
  have hUpperPt (k:ℕ) : fullResWeight q (k+1)*positiveProfile (k+1) y ≤ fullResWeight q (k+1)*C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hmode k)) (fullResWeight_nonneg _ _ hq)
  have hLowerPt (k:ℕ) : -(fullResWeight q (k+1)*C) ≤ fullResWeight q (k+1)*positiveProfile (k+1) y := by
    rw [←mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_neg (hmode k)).trans (neg_abs_le _)) (fullResWeight_nonneg _ _ hq)
  have hUpper := hs.tsum_le_tsum hUpperPt hw
  have hLower := hw.neg.tsum_le_tsum hLowerPt hs
  rw [tsum_mul_right,fullResWeight_tsum q hq,one_mul] at hUpper
  rw [tsum_neg,tsum_mul_right,fullResWeight_tsum q hq,one_mul] at hLower
  exact abs_le.mpr ⟨hLower,hUpper⟩

theorem fullResProfile_log_envelope (q:ℕ) (hq:0<q) (y:ℝ) (hy:y≠0) :
    |fullResProfile q y|≤max (-Real.log |y|-2) 1 := by
  exact fullResProfile_abs_bound_of_modes q hq y _ hy
    (fun k=>positive_mode_log_envelope _ (by omega) y hy)

theorem fullResProfile_far_envelope (q:ℕ) (hq:0<q) (y:ℝ) (hy:y≠0) :
    |fullResProfile q y|≤1/|y| := by
  apply fullResProfile_abs_bound_of_modes q hq y _ hy
  intro k
  unfold positiveProfile
  rw [abs_neg]
  have hk : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  have hk1 : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
  have h := actual_positive_profile_abs_far _ (mul_ne_zero hk.ne' hy)
  rw [abs_mul,abs_of_pos hk] at h
  refine h.trans (one_div_le_one_div_of_le (abs_pos.mpr hy) ?_)
  calc
    _≤1*|y| := by simp
    _≤(Real.pi*((k+1:ℕ):ℝ))*|y| := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) hk1) (abs_nonneg _)
    _=_ := by ring



#print axioms fullResProfile_log_envelope
#print axioms fullResProfile_far_envelope
end SineLargePower
