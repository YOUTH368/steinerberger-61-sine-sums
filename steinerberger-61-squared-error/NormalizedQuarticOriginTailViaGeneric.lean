/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginGenericWeightedEnvelope
import NormalizedQuarticOriginScalarTailOnly
import NormalizedQuarticOriginProfile
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem originScalar_sharper_tail (z:ℝ) (hz:16≤z) :
    |originScalar z|≤(9/8:ℝ)/z := by
  unfold originScalar
  rw [abs_neg]
  exact actualScaledScalar_sharper_tail_16 z hz

theorem originProfile_sharper_tail (z:ℝ) (hz:16≤z) :
    |originProfile z|≤(15/8:ℝ)/z := by
  have hz0 : 0<z := by linarith
  let f := fun k:ℕ=>originScalar (((k+1:ℕ):ℝ)*z)
  have hf0 : |f 0|≤(9/8:ℝ)/z := by
    simpa only [f,Nat.zero_add,Nat.cast_one,one_mul] using originScalar_sharper_tail z hz
  have hft : ∀ k:ℕ, |f (k+1)|≤(9/16:ℝ)/z := by
    intro k
    let y := (((k+1+1:ℕ):ℝ)*z)
    have hk : (2:ℝ)≤((k+1+1:ℕ):ℝ) := by exact_mod_cast (show 2≤k+1+1 by omega)
    have hy : 2*z≤y := mul_le_mul_of_nonneg_right hk hz0.le
    have hy16 : 16≤y := by linarith
    change |originScalar y|≤_
    refine (originScalar_sharper_tail y hy16).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤9/8) (by positivity : 0<2*z) hy).trans_eq ?_
    ring
  have h := weighted_real_series_abs_bound_first originWeight f ((9/8:ℝ)/z) ((9/16:ℝ)/z)
    originWeight_summable originWeight_nonneg (originTerm_summable z hz0) hf0 hft
  rw [originProfile_eq_tsum]
  change |∑' k:ℕ,originWeight k*f k|≤_
  refine h.trans_eq ?_
  have hw0 : originWeight 0=(4/3:ℝ) := by rw [originWeight_eq]; norm_num
  rw [hw0,originWeight_tail]
  norm_num
  ring

#print axioms originProfile_sharper_tail
end NormalizedQuarticGap
