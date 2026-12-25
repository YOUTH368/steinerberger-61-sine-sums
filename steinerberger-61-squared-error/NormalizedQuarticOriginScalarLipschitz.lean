/- SPDX-License-Identifier: MIT -/
import SingleModeActualProfileDerivative
import Mathlib.Analysis.Calculus.MeanValue
set_option warningAsError true
noncomputable section
open Set
namespace NormalizedQuarticGap
open SineSquareTail Stein61Rate

theorem actualProfile_positive_difference_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |cosTailErrorProfile b-cosTailErrorProfile a| ≤ (b-a)/a := by
  have hder : ∀ t ∈ Icc a b, HasDerivWithinAt cosTailErrorProfile (Real.cos (2*Real.pi*t)/t) (Icc a b) t := by
    intro t ht
    exact (actualProfile_hasDerivAt t (ha.trans_le ht.1).ne').hasDerivWithinAt
  have hbound : ∀ t ∈ Ico a b, ‖Real.cos (2*Real.pi*t)/t‖ ≤ a⁻¹ := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht0,←one_div]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) ht0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) ha ht.1)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound b ⟨hab,le_rfl⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

#print axioms actualProfile_positive_difference_le
end NormalizedQuarticGap
