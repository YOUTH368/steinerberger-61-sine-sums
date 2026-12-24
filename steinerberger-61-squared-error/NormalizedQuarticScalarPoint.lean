/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCorrectionIntegral
import NormalizedQuarticGammaApprox
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap
open SineSquareTail Stein61Rate

/-- The actual signed positive cosine-tail value lies in the interval
certified by each log and correction polynomial enclosure. -/
theorem scalarPoint_of_intervals (z:ℝ) (hz:0<z) (hz16:z≤16)
    (lLo lHi pLo pHi:ℝ)
    (hlLo:lLo≤Real.log z) (hlHi:Real.log z≤lHi)
    (hpLo:pLo≤correctionPolynomial z 31) (hpHi:correctionPolynomial z 31≤pHi) :
    pLo-lHi-578/1000-2/10^12 ≤ -cosTailErrorProfile (z/(2*Real.pi)) ∧
    -cosTailErrorProfile (z/(2*Real.pi)) ≤ pHi-lLo-576/1000+2/10^12 := by
  have hx : 0≤z/(2*Real.pi) := by positivity
  have h := profile_eq_correction (z/(2*Real.pi)) hx
  rw [show 2*Real.pi*(z/(2*Real.pi))=z by field_simp] at h
  have hp := abs_le.mp (correctionPolynomial_error z hz.le hz16)
  rw [h]
  constructor <;> linarith [gamma_bounds_tight.1,gamma_bounds_tight.2,hp.1,hp.2]

/-- Same interval using dyadically reduced log polynomial intervals,
with explicit conservative error. -/
theorem scalarPoint_dyadic (z u:ℝ) (j:ℤ) (hz:0<z) (hz16:z≤16)
    (hu:1≤u) (hu2:u≤2) (he:z=2^j*u)
    (pLo pHi lLo lHi:ℝ)
    (hpLo:pLo≤correctionPolynomial z 31) (hpHi:correctionPolynomial z 31≤pHi)
    (hlLo:lLo≤logUnitPolynomial u+(j:ℝ)*logUnitPolynomial 2)
    (hlHi:logUnitPolynomial u+(j:ℝ)*logUnitPolynomial 2≤lHi) :
    pLo-lHi-(1+|(j:ℝ)|)/10^12-578/1000-2/10^12 ≤ -cosTailErrorProfile (z/(2*Real.pi)) ∧
    -cosTailErrorProfile (z/(2*Real.pi)) ≤ pHi-lLo+(1+|(j:ℝ)|)/10^12-576/1000+2/10^12 := by
  have h := abs_le.mp (logDyadicPolynomial_bounds z u j hu hu2 he)
  have hL : lLo-(1+|(j:ℝ)|)/10^12≤Real.log z := by linarith [h.1]
  have hU : Real.log z≤lHi+(1+|(j:ℝ)|)/10^12 := by linarith [h.2]
  have H := scalarPoint_of_intervals z hz hz16 _ _ pLo pHi hL hU hpLo hpHi
  constructor <;> linarith [H.1,H.2]

#print axioms scalarPoint_of_intervals
#print axioms scalarPoint_dyadic
end NormalizedQuarticGap
