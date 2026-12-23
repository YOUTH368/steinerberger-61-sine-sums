/- SPDX-License-Identifier: MIT -/
import SharpProbabilityMeasures
import SharpProbabilityBLLimit
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower
open SineSquareTail

/-- Genuine BL norm directly between the two normalized probability
measures, when the finite mass is positive. -/
def normalizedSquareBLNormMeasure (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧
    r=|(∫ x,ψ x ∂normalizedSquareErrorMeasure n)-
      (∫ x,ψ x ∂normalizedSquareTargetMeasure)|}

theorem normalizedSquareBLNormMeasure_eq (n : ℕ) (hn : 0<n) (hm : 0<actualSquareMass n) :
    normalizedSquareBLNormMeasure n=actualProbabilityBLNorm n := by
  unfold normalizedSquareBLNormMeasure actualProbabilityBLNorm actualProbabilityBLValues
  simp only [actualProbabilityBLTestError_measure n hn hm]

/-- Exact closed constant for the genuine normalized probability-law BL
distance. Both laws are probabilities for all sufficiently large n. -/
theorem actual_normalized_probability_BL_norm_exact_limit :
    Tendsto (fun n : ℕ=>blScale n*normalizedSquareBLNormMeasure n) atTop
      (𝓝 (((6-8*Real.log 2)/Real.pi^4)/centeredSquareConstant)) := by
  have h := actual_probability_BL_norm_exact_limit_closed
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ),actualSquareMass_eventually_pos] with n hn hm
  rw [normalizedSquareBLNormMeasure_eq n (by omega) hm]
  rfl

#print axioms normalizedSquareBLNormMeasure_eq
#print axioms actual_normalized_probability_BL_norm_exact_limit
end SineSharpLower
