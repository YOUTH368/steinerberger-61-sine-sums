/- SPDX-License-Identifier: MIT -/
import QuarticFiniteDenominatorAggregates
import NormalizedQuarticActualRawMoment
import NormalizedQuarticSumRationalCaps
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

theorem canonicalQuarticNormalizedMoment_eq (N : ℕ) :
    (∑ r∈rationalGrid (modulus N),
      gridNormalizedFirstMoment (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 r)
      = canonicalQuarticRawFirstMoment N/canonicalGridMtotal N := by
  unfold gridNormalizedFirstMoment canonicalQuarticRawFirstMoment canonicalGridMtotal
  rw [←Finset.sum_div]
  rfl

theorem canonicalGridNuOut_eq (N : ℕ) (hM:0<canonicalGridMtotal N) :
    1-canonicalGridAtomProb N 0=canonicalGridOtail N/canonicalGridMtotal N := by
  have h0 := (grid_zero_mem_and_den (modulus N) (modulus_pos N)).1
  have h := canonicalGridAtomProb_sum N hM
  rw [←Finset.sum_erase_add _ _ h0] at h
  have he : (∑ r∈(rationalGrid (modulus N)).erase 0,canonicalGridAtomProb N r)=
      canonicalGridOtail N/canonicalGridMtotal N := by
    unfold canonicalGridAtomProb finiteGridAtomProbability
    rw [←Finset.sum_div]
    rfl
  rw [he] at h
  linarith

theorem canonicalGridNuOut_cap (N : ℕ) (hM:(3/8:ℝ)<canonicalGridMtotal N) :
    1-canonicalGridAtomProb N 0 ≤ sumNuOutBar := by
  have hp : 0<canonicalGridMtotal N := by linarith
  rw [canonicalGridNuOut_eq N hp]
  apply (div_le_iff₀ hp).2
  have hO := canonicalGridOtail_bounds N
  have hOb : 0≤Obar := hO.1.trans hO.2
  unfold sumNuOutBar
  nlinarith [mul_le_mul_of_nonneg_right hM.le hOb]

#print axioms canonicalQuarticNormalizedMoment_eq
#print axioms canonicalGridNuOut_eq
#print axioms canonicalGridNuOut_cap
end SineResonance
