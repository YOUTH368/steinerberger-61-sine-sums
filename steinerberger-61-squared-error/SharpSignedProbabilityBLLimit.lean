/- SPDX-License-Identifier: MIT -/
import SharpSignedProbabilityScalarLimit
import SharpSignedNormalizedMeasures
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower
open SineSquareTail

theorem signedProbabilityBLTestError_measure (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) (n : ℕ) (hm : 0<signedSquareFiniteMass b n) (ψ : ℝ→ℝ) :
    signedProbabilityBLTestError b n ψ=(∫ x,ψ x ∂normalizedSignedErrorMeasure b n)-
      (∫ x,ψ x ∂normalizedSignedTargetMeasure b) := by
  unfold signedProbabilityBLTestError
  rw [normalizedSignedErrorMeasure_integral b hb n hm ψ,normalizedSignedTargetMeasure_integral b hb hNZ ψ]

#print axioms signedProbabilityBLTestError_measure

def normalizedSignedBLNormMeasure (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧
    r=|(∫ x,ψ x ∂normalizedSignedErrorMeasure b n)-
      (∫ x,ψ x ∂normalizedSignedTargetMeasure b)|}

theorem normalizedSignedBLNormMeasure_eq (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) (n : ℕ) (hm : 0<signedSquareFiniteMass b n) :
    normalizedSignedBLNormMeasure b n=signedProbabilityBLNorm b n := by
  unfold normalizedSignedBLNormMeasure signedProbabilityBLNorm signedProbabilityBLValues
  simp only [signedProbabilityBLTestError_measure b hb hNZ n hm]

/-- Exact sharp BL constant for the two genuine probability measures
associated with any nonzero signed coefficient sequence satisfying
the absolute logarithmic moment condition. -/
theorem signed_normalized_probability_BL_exact_limit (b : ℕ→ℝ)
    (hSb : Summable (fun i=>|b i|)) (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) (hNZ : ∃ i,b i≠0) :
    Tendsto (fun n : ℕ=>blScale n*normalizedSignedBLNormMeasure b n) atTop
      (𝓝 (signedBLConstant b/signedGroupedTotalMass b)) := by
  refine (signed_probability_BL_norm_exact_limit b hSb hLb hNZ).congr' ?_
  filter_upwards [signedSquareFiniteMass_eventually_pos b hSb hNZ] with n hm
  rw [normalizedSignedBLNormMeasure_eq b hSb hNZ n hm]

#print axioms signed_normalized_probability_BL_exact_limit
end SineSharpLower
