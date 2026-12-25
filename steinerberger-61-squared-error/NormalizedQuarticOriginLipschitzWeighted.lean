/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginScalarScaled
set_option warningAsError true
noncomputable section
open Set Filter Finset
namespace NormalizedQuarticGap
theorem originProfile_relative_difference_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |originProfile b-originProfile a| ≤ 2*(b-a)/a := by
  let f := fun k : ℕ => originWeight k * originScalar (((k+1:ℕ):ℝ)*b) -
      originWeight k * originScalar (((k+1:ℕ):ℝ)*a)
  let D : ℝ := (b-a)/a
  have hm : Summable (fun k : ℕ => originWeight k * D) :=
    originWeight_summable.mul_right D
  have hle : ∀ k, |f k| ≤ originWeight k * D := by
    intro k
    have hk : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    change |originWeight k * originScalar (((k+1:ℕ):ℝ)*b) -
      originWeight k * originScalar (((k+1:ℕ):ℝ)*a)| ≤ originWeight k*D
    rw [←mul_sub,abs_mul,abs_of_nonneg (originWeight_nonneg k)]
    apply mul_le_mul_of_nonneg_left _ (originWeight_nonneg k)
    have h := originScalar_relative_difference_le (((k+1:ℕ):ℝ)*a) (((k+1:ℕ):ℝ)*b)
      (mul_pos hk ha) (mul_le_mul_of_nonneg_left hab hk.le)
    exact h.trans_eq (by unfold D; field_simp [hk.ne',ha.ne'])
  have hs := hm.of_nonneg_of_le (fun _=>abs_nonneg _) hle
  rw [originProfile_eq_tsum b,originProfile_eq_tsum a,←Summable.tsum_sub
    (originTerm_summable b (ha.trans_le hab)) (originTerm_summable a ha)]
  change |∑' k : ℕ, f k| ≤ 2*(b-a)/a
  have h := norm_tsum_le_tsum_norm (f:=f) (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at h
  refine h.trans ((hs.tsum_le_tsum hle hm).trans_eq ?_)
  rw [tsum_mul_right,originWeight_sum]
  unfold D
  ring

/-- Certified left endpoint enclosure extends to every point in a real cell. -/
theorem originProfile_abs_le_cell (a b x M : ℝ) (ha : 0 < a)
    (hx : x ∈ Icc a b) (hM : |originProfile a| ≤ M) :
    |originProfile x| ≤ M + 2*(b-a)/a := by
  calc
    |originProfile x| = |(originProfile x-originProfile a)+originProfile a| := by
      congr 1
      ring
    _ ≤ |originProfile x-originProfile a|+|originProfile a| := abs_add_le _ _
    _ ≤ 2*(x-a)/a+M :=
      add_le_add (originProfile_relative_difference_le a x ha hx.1) hM
    _ ≤ M+2*(b-a)/a := by
      have H : 2*(x-a)/a ≤ 2*(b-a)/a :=
        div_le_div_of_nonneg_right (by linarith [hx.2]) ha.le
      linarith

#print axioms originProfile_abs_le_cell
#print axioms originProfile_relative_difference_le
end NormalizedQuarticGap
