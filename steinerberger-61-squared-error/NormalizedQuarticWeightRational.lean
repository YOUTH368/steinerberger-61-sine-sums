/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticElementary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Actual q3 algebra once the summation upper bound W≤2π/105 is supplied.
The correction retained in the denominator enables the compressed integer
box certificate. -/
theorem q3_weight_floor (k W : ℝ) (hk : 1≤k) (hW0 : 0<W)
    (hW : W≤2*Real.pi/105) :
    (59/100)*36/(36*k^2-1)≤(4/(Real.pi*(36*k^2-1)))/W := by
  have hd : 0<36*k^2-1 := by nlinarith
  have hπ2 : 0<Real.pi^2 := by positivity
  have hp := pow_le_pow_left₀ Real.pi_pos.le pi_lt22over7.le 2
  have hcoef : (59/100:ℝ)*36≤210/Real.pi^2 :=
    (le_div_iff₀ hπ2).2 (by nlinarith)
  calc
    _ ≤ (210/Real.pi^2)/(36*k^2-1) := div_le_div_of_nonneg_right hcoef hd.le
    _ = (4/(Real.pi*(36*k^2-1)))/(2*Real.pi/105) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hW0 hW

/-- Actual q2 algebra under its reciprocal-series upper bound W≤2π/45. -/
theorem q2_weight_floor (k W : ℝ) (hk : 1≤k) (hW0 : 0<W)
    (hW : W≤2*Real.pi/45) :
    (56/100)/k^2≤(4/(Real.pi*(16*k^2-1)))/W := by
  have hk2 : 0<k^2 := by positivity
  have hd : 0<16*k^2-1 := by nlinarith
  have hπ2 : 0<Real.pi^2 := by positivity
  have hp := pow_le_pow_left₀ Real.pi_pos.le pi_lt22over7.le 2
  have hcoef : (56/100:ℝ)≤90/(16*Real.pi^2) :=
    (le_div_iff₀ (by positivity)).2 (by nlinarith)
  calc
    _ ≤ (90/(16*Real.pi^2))/k^2 := div_le_div_of_nonneg_right hcoef hk2.le
    _ = 90/(Real.pi^2*(16*k^2)) := by ring
    _ ≤ 90/(Real.pi^2*(16*k^2-1)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hπ2.le)
    _ = (4/(Real.pi*(16*k^2-1)))/(2*Real.pi/45) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hW0 hW

#print axioms q3_weight_floor
#print axioms q2_weight_floor
end NormalizedQuarticGap
