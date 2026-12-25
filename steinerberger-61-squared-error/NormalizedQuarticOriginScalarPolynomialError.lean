/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticScalarPoint
import NormalizedQuarticOriginProfile
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate
/-- Separate the actual scalar profile identity/error from the computational
    interval arithmetic. -/
theorem originScalar_polynomial_error (z : ℝ) (hz : 0<z) (hz16 : z≤16) :
    |originScalar z-(correctionPolynomial z 31 + -Real.log z + -Real.eulerMascheroniConstant)| ≤ 2/10^12 := by
  have h := profile_eq_correction (z/(2*Real.pi)) (by positivity : 0≤z/(2*Real.pi))
  rw [show 2*Real.pi*(z/(2*Real.pi))=z by field_simp] at h
  unfold originScalar
  rw [h]
  rw [show profileCorrection z-Real.eulerMascheroniConstant-Real.log z-
    (correctionPolynomial z 31 + -Real.log z + -Real.eulerMascheroniConstant)=
    profileCorrection z-correctionPolynomial z 31 by ring]
  exact correctionPolynomial_error z hz.le hz16
#print axioms originScalar_polynomial_error
end NormalizedQuarticGap
