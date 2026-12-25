/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullWeightedConvergence
import QuarticFiniteDenominatorCounting
import NormalizedQuarticActualRawMoment
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic QuarticProfiniteTransfer

theorem truncatedFirst_zero (M q : ℕ) (h : M<q) :
    truncatedFirst M q=0 := by
  unfold truncatedFirst
  simp only [truncatedResProfile_zero M q h,zero_pow (by decide : 4≠0),mul_zero,integral_zero]

theorem truncatedFirst_grid_eq (M Q : ℕ) (hQ:0<Q) (r:ℝ) :
    truncatedFirst M (gridDenom Q r) =
      gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight Q 4 r := by
  unfold truncatedFirst gridDenom gridFirstMoment
  simp_rw [truncatedResProfile_grid_eq M Q _ hQ]
  unfold gridProfile finiteModeProfile
  apply integral_congr_ae
  filter_upwards with y
  rw [actual_microscopic_sum_eq,abs_neg,Real.rpow_ofNat,show (4:ℕ)=2*2 by decide]
  simp only [pow_mul,sq_abs]

theorem canonicalFirst_sum_denominator (M:ℕ) :
    (∑ r∈rationalGrid (modulus M),
      gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (modulus M) 4 r) =
    ∑ q∈Finset.Icc 1 M,(Nat.totient q:ℝ)*truncatedFirst M q := by
  simp_rw [←truncatedFirst_grid_eq M _ (modulus_pos M)]
  exact gridDenom_sum_canonical M (truncatedFirst M) (truncatedFirst_zero M)

theorem canonicalQuarticRawFirstMoment_denominator (M:ℕ) :
    canonicalQuarticRawFirstMoment M =
    ∑ q∈Finset.Icc 1 M,(Nat.totient q:ℝ)*truncatedFirst M q := by
  exact canonicalFirst_sum_denominator M

#print axioms truncatedFirst_zero
#print axioms truncatedFirst_grid_eq
#print axioms canonicalQuarticRawFirstMoment_denominator
end NormalizedQuarticGap
