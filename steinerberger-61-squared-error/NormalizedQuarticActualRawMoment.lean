/- SPDX-License-Identifier: MIT -/
import ActualFiniteModeGlobalBL
import SharpRationalPrefixIndex
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate SingleModeSuperquadratic

/-- Genuine unnormalized first absolute moment of the quartic profiles
on the canonical finite grid, before dividing by total atom mass. -/
def canonicalQuarticRawFirstMoment (N : ℕ) : ℝ :=
  ∑ r∈rationalGrid (2*Nat.factorial N),
    gridFirstMoment (sharpPositivePrefix N) sharpFourierWeight (2*Nat.factorial N) 4 r

theorem canonicalQuarticRawFirstMoment_nonneg (N : ℕ) :
    0≤canonicalQuarticRawFirstMoment N := by
  unfold canonicalQuarticRawFirstMoment
  apply sum_nonneg
  intro r _
  unfold gridFirstMoment
  exact integral_nonneg (fun y=>mul_nonneg (abs_nonneg y) (Real.rpow_nonneg (abs_nonneg _) _))

#print axioms canonicalQuarticRawFirstMoment_nonneg
end SineResonance
