/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCanonicalGridUtilities
import NormalizedQuarticTruncatedBounds
import NormalizedQuarticTruncatedCorrection
import QuarticFiniteDenominatorPhase
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing Stein61 Stein61Rate SingleModeSuperquadratic NormalizedQuarticGap QuarticProfiniteTransfer

/-- Actual canonical finite grid separation from bounded aggregate scalar
sums. The exact phase signs, finite q2/q3 lower bounds, and normalization
transport are discharged using the truncated actual Fourier profiles. -/
theorem canonicalQuarticGrid_gap_from_aggregates (N : ℕ) (hN:390 ≤ N)
    (hM₁ : (3:ℝ)/8 < truncatedM N 1)
    (hO : (∑ r∈(rationalGrid (modulus N)).erase 0,
      gridAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 r)≤Obar)
    (hBcap : (∑ r∈rationalGrid (modulus N),truncatedB N (gridDenom (modulus N) r))≤Bbar)
    (hTcap : (∑ r∈canonicalQuarticTailGrid N,truncatedB N (gridDenom (modulus N) r))≤Tbar) :
    normalizedWeakGap ≤ quarticNormalizedResidueLP false N 0-quarticNormalizedResidueLP false N 2 := by
  let Q := modulus N
  let S := sharpPositivePrefix N
  let B := finiteGridPhaseCorrection S sharpFourierWeight Q 0
  let D := finiteGridPhaseCorrection S sharpFourierWeight Q 2
  let t := canonicalQuarticTailGrid N
  have hQ : 0 < Q := modulus_pos N
  have hspecial := canonicalQuarticGrid_special N (by omega)
  have htd := canonicalQuarticTailGrid_subset_disjoint N (by omega)
  have hBphase (r:ℝ) : B r=truncatedB N (gridDenom Q r) :=
    actual_finite_grid_phase_bridge_zero N Q hQ r
  have hDphase (r:ℝ) : D r=truncatedD2 N (gridDenom Q r) (gridNumer Q r) :=
    actual_finite_grid_phase_bridge_two N Q hQ r
  have hb : L2≤truncatedB N 2 := truncatedB_two_lower N (by omega)
  have hc : L3 (1/3)≤truncatedB N 3 := truncatedB_three_lower N hN
  have hBnonneg : ∀ r∈rationalGrid Q,0≤B r := by
    intro r _
    rw [hBphase]
    exact truncatedB_nonneg N _ (gridDenom_pos Q hQ r)
  have hBs : B (1/2)=truncatedB N 2 ∧ B (1/3)=truncatedB N 3 ∧ B (2/3)=truncatedB N 3 := by
    rw [hBphase,hBphase,hBphase]
    change truncatedB N (gridDenom (modulus N) (1/2))=_ ∧
      truncatedB N (gridDenom (modulus N) (1/3))=_ ∧
      truncatedB N (gridDenom (modulus N) (2/3))=_
    rw [hspecial.2.2.1,hspecial.2.2.2.1,hspecial.2.2.2.2.1]
    exact ⟨rfl,rfl,rfl⟩
  have hDs : D (1/2)=truncatedB N 2 ∧ D (1/3)= -truncatedB N 3 ∧ D (2/3)= -truncatedB N 3 := by
    rw [hDphase,hDphase,hDphase]
    change truncatedD2 N (gridDenom (modulus N) (1/2)) (gridNumer Q (1/2))=_ ∧
      truncatedD2 N (gridDenom (modulus N) (1/3)) (gridNumer Q (1/3))=_ ∧
      truncatedD2 N (gridDenom (modulus N) (2/3)) (gridNumer Q (2/3))=_
    rw [hspecial.2.2.1,hspecial.2.2.2.1,hspecial.2.2.2.2.1]
    refine ⟨truncatedD2_q2 N _ ?_,truncatedD2_q3 N _ ?_,truncatedD2_q3 N _ ?_⟩
    · simpa only [Q,hspecial.2.2.1] using gridDenomNumer_coprime Q hQ (1/2)
    · simpa only [Q,hspecial.2.2.2.1] using gridDenomNumer_coprime Q hQ (1/3)
    · simpa only [Q,hspecial.2.2.2.2.1] using gridDenomNumer_coprime Q hQ (2/3)
  have hDabs : ∀ r∈rationalGrid Q, |D r|≤B r+4*(if r∈t then B r else 0) := by
    intro r hr
    let q := gridDenom Q r
    let a := gridNumer Q r
    have hq : 0 < q := gridDenom_pos Q hQ r
    have hcop : Nat.Coprime q a := gridDenomNumer_coprime Q hQ r
    by_cases h7 : 7 ≤ q
    · have hrt : r∈t := mem_filter.mpr ⟨hr,h7⟩
      rw [if_pos hrt,hDphase,hBphase]
      change |truncatedD2 N q a|≤truncatedB N q+4*truncatedB N q
      linarith [truncatedD2_abs_le_five N q a hq]
    · have hnrt : r∉t := fun hh=>h7 (mem_filter.mp hh).2
      rw [if_neg hnrt,hDphase,hBphase,mul_zero,add_zero]
      change |truncatedD2 N q a|≤truncatedB N q
      have hqcases : q=1∨q=2∨q=3∨(4≤q∧q≤6) := by omega
      rcases hqcases with h1|h2|h3|⟨h4,h6⟩
      · rw [h1,truncatedD2_one,truncatedB_one,abs_zero]
      · rw [h2] at hcop ⊢
        rw [truncatedD2_q2 N a hcop,abs_of_nonneg (truncatedB_nonneg N 2 (by decide))]
      · rw [h3] at hcop ⊢
        rw [truncatedD2_q3 N a hcop,abs_neg,abs_of_nonneg (truncatedB_nonneg N 3 (by decide))]
      · exact truncatedD2_small_abs N q a h4 h6
  have hMlow := canonicalQuarticGrid_mass_lower N hM₁
  have hMpos : 0 < gridTotalAtomMass S sharpFourierWeight Q 4 := by
    change 0 < gridTotalAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4
    linarith
  have hM1cap : gridAtomMass S sharpFourierWeight Q 4 0≤(13/2)*(100/157:ℝ)^4 := by
    change gridAtomMass (sharpPositivePrefix N) sharpFourierWeight (modulus N) 4 0≤_
    rw [canonicalQuarticGrid_mass_eq,hspecial.2.2.2.2.2]
    have hu := truncatedM_upper N 1 (by decide)
    norm_num at hu
    have hw := pow_le_pow_left₀ (qWeightMass_pos 1 (by decide)).le W1_bounds.2.le 4
    exact hu.trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hMbar := finiteGridMass_cap S sharpFourierWeight Q hspecial.2.1 hM1cap hO
  have he := (finiteGridOriginMean_cap S sharpFourierWeight Q hMlow hO).2
  have hν := finiteGridAtomProbability_props S sharpFourierWeight Q hMpos
  have hBcap' : (∑ r∈rationalGrid Q,B r)≤Bbar := by
    simp_rw [hBphase]
    exact hBcap
  have hTcap' : (∑ r∈t,B r)≤Tbar := by
    simp_rw [hBphase]
    exact hTcap
  exact canonical_normalized_grid_gap_of_bounds N t (truncatedB N 2) (truncatedB N 3)
    hspecial.1 hspecial.2.1 htd.1 htd.2 hν.1 hν.2 hBnonneg hb hc
    hMpos hMbar (canonicalQuarticGrid_firstMoment_nonneg N hMpos)
    hBs hDs hDabs hBcap' hTcap' he

#print axioms canonicalQuarticGrid_gap_from_aggregates
end SineResonance
