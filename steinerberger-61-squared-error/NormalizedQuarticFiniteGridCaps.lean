/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFiniteProxyBridge
import NormalizedQuarticTailRational
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators Topology
namespace SineResonance
open SineSquareTail Stein61Rate Stein61 SingleModeSuperquadratic NormalizedQuarticGap

theorem quarticGridAtomMass_nonneg (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ) (r : ℝ) :
    0 ≤ gridAtomMass S b Q 4 r := by
  unfold gridAtomMass
  exact integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem finiteGridAtomProbability_props (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (hM : 0 < gridTotalAtomMass S b Q 4) :
    (∀r∈rationalGrid Q, 0 ≤ finiteGridAtomProbability S b Q r) ∧
      (∑ r∈rationalGrid Q, finiteGridAtomProbability S b Q r)=1 := by
  constructor
  · intro r _
    exact div_nonneg (quarticGridAtomMass_nonneg S b Q r) hM.le
  · unfold finiteGridAtomProbability
    rw [←Finset.sum_div]
    change gridTotalAtomMass S b Q 4 / gridTotalAtomMass S b Q 4 = 1
    exact div_self hM.ne'

theorem finiteGridOriginMean_cap (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (hM : (3:ℝ)/8 < gridTotalAtomMass S b Q 4)
    (hO : (∑ r∈(rationalGrid Q).erase 0, gridAtomMass S b Q 4 r)≤Obar) :
    0 ≤ originMean (rationalGrid Q) (finiteGridAtomProbability S b Q) ∧
    originMean (rationalGrid Q) (finiteGridAtomProbability S b Q) ≤ Ebar := by
  have hM0 : 0 < gridTotalAtomMass S b Q 4 := by linarith
  have hp := (finiteGridAtomProbability_props S b Q hM0).1
  constructor
  · exact sum_nonneg (fun r hr=>mul_nonneg (hp r hr) (circleGap_bounds r).1)
  · unfold originMean
    have hzero : circleGap (0:ℝ) = 0 := by
      rw [gap_abs_half 0 (by norm_num)]
      norm_num
    have hs : (∑ r∈rationalGrid Q, finiteGridAtomProbability S b Q r * circleGap r)=
        ∑ r∈(rationalGrid Q).erase 0, finiteGridAtomProbability S b Q r * circleGap r := by
      by_cases hr : (0:ℝ) ∈ rationalGrid Q
      · rw [←Finset.sum_erase_add _ _ hr,hzero,mul_zero,add_zero]
      · rw [Finset.erase_eq_of_notMem hr]
    rw [hs]
    have ho0 : 0 ≤ (∑ r∈(rationalGrid Q).erase 0, gridAtomMass S b Q 4 r) :=
      sum_nonneg (fun r _=> quarticGridAtomMass_nonneg S b Q r)
    calc
      _ ≤ ∑ r∈(rationalGrid Q).erase 0, finiteGridAtomProbability S b Q r * (1/2:ℝ) :=
        sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (circleGap_bounds r).2
          (hp r (Finset.mem_of_mem_erase hr)))
      _ = (∑ r∈(rationalGrid Q).erase 0, gridAtomMass S b Q 4 r) /
          (2*gridTotalAtomMass S b Q 4) := by
        unfold finiteGridAtomProbability
        rw [←Finset.sum_mul,←Finset.sum_div]
        ring
      _ ≤ Obar / (2*gridTotalAtomMass S b Q 4) :=
        div_le_div_of_nonneg_right hO (by positivity)
      _ ≤ Ebar := by
        unfold Ebar
        apply (div_le_iff₀ (by positivity : 0<2*gridTotalAtomMass S b Q 4)).2
        nlinarith [mul_le_mul_of_nonneg_right hM.le (ho0.trans hO)]

theorem finiteGridMass_cap (S : Finset ℕ) (b : ℕ→ℝ) (Q : ℕ)
    (h0 : (0:ℝ)∈rationalGrid Q)
    (h1 : gridAtomMass S b Q 4 0 ≤ (13/2)*(100/157:ℝ)^4)
    (hO : (∑ r∈(rationalGrid Q).erase 0, gridAtomMass S b Q 4 r) ≤ Obar) :
    gridTotalAtomMass S b Q 4≤Mbar := by
  change (∑ r∈rationalGrid Q,gridAtomMass S b Q 4 r)≤Mbar
  rw [←Finset.sum_erase_add _ _ h0]
  unfold Mbar
  linarith
#print axioms finiteGridAtomProbability_props
#print axioms finiteGridOriginMean_cap
#print axioms finiteGridMass_cap
end SineResonance
