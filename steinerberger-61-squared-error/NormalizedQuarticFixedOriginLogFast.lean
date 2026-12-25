/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedLogFast
import NormalizedQuarticFixedOriginPrefix
set_option warningAsError true
namespace NormalizedQuarticGap

/-- Fast log recurrence substituted into the previously certified scalar
and actual origin program, without changing any integer endpoint. -/
def fixedScalarNearLogFast (n d un ud j : ℤ) : FixedEnclosure :=
  ((fixedCorrectionRecPoly n d).add (fixedLogDyadicFast un ud j).neg).add fixedGamma.neg |>.widen 2

theorem fixedScalarNearLogFast_eq (n d un ud j : ℤ) :
    fixedScalarNearLogFast n d un ud j = fixedScalarNear n d un ud j := by
  simp only [fixedScalarNearLogFast, fixedScalarNear, fixedLogDyadicFast_eq]

def fixedModeLogFast (m j : ℕ) : FixedEnclosure :=
  if (m : ℤ)*2^j ≤ 16*1048576 then
    fixedScalarNearLogFast ((m : ℤ)*2^j) 1048576 m (fixedDyadicDen m) (fixedDyadicExp m j)
  else fixedScalarFar ((m : ℤ)*2^j) 1048576

theorem fixedModeLogFast_eq (m j : ℕ) : fixedModeLogFast m j = fixedModeScalar m j := by
  simp only [fixedModeLogFast, fixedModeScalar, fixedScalarNearLogFast_eq]

def fixedOriginPrefixLogFast (j i N : ℕ) : FixedEnclosure :=
  FixedEnclosure.sum (fun k =>
    (fixedModeLogFast ((256+i)*(k+1)) j).scale fixedLogD 4 (4*((k+1:ℕ):ℤ)^2-1)) N

theorem fixedOriginPrefixLogFast_eq (j i N : ℕ) : fixedOriginPrefixLogFast j i N = fixedOriginPrefix j i N := by
  simp only [fixedOriginPrefixLogFast, fixedOriginPrefix, fixedModeLogFast_eq]

def fixedActualOriginLogFast (j i N : ℕ) : FixedEnclosure :=
  (fixedOriginPrefixLogFast j i N).widen (fixedOriginTailRadius j i N)

theorem fixedActualOriginLogFast_eq (j i N : ℕ) : fixedActualOriginLogFast j i N = fixedActualOrigin j i N := by
  simp only [fixedActualOriginLogFast,fixedActualOrigin,fixedOriginPrefixLogFast_eq]

#print axioms fixedActualOriginLogFast_eq
end NormalizedQuarticGap
