/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticOriginScalarLipschitz
import NormalizedQuarticOriginProfile
set_option warningAsError true
noncomputable section
open Set Filter Finset
namespace NormalizedQuarticGap
open SineSquareTail Stein61Rate

theorem originScalar_relative_difference_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |originScalar b-originScalar a| ≤ (b-a)/a := by
  have hπ : 0 < 2*Real.pi := by positivity
  have h := actualProfile_positive_difference_le (a/(2*Real.pi)) (b/(2*Real.pi))
    (div_pos ha hπ) (div_le_div_of_nonneg_right hab hπ.le)
  unfold originScalar
  rw [show -cosTailErrorProfile (b/(2*Real.pi))- -cosTailErrorProfile (a/(2*Real.pi)) =
      -(cosTailErrorProfile (b/(2*Real.pi))-cosTailErrorProfile (a/(2*Real.pi))) by ring,abs_neg]
  exact h.trans_eq (by field_simp [ha.ne',hπ.ne'])

#print axioms originScalar_relative_difference_le
end NormalizedQuarticGap
