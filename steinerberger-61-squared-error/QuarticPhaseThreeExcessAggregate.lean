/- SPDX-License-Identifier: MIT -/
import QuarticFiniteDenominatorAggregates
import NormalizedQuarticTruncatedPhaseThree
import NormalizedQuarticPhaseThreeMargin
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped BigOperators Topology
namespace SineResonance
open SineSquareTail SingleModeSuperquadratic Stein61 Stein61Rate NormalizedQuarticGap QuarticProfiniteTransfer

theorem canonicalGrid_phaseThreeExcess_bound (N:ℕ) (hN:9≤N) :
    (∑ r∈rationalGrid (modulus N),phaseThreeExcess N (gridDenom (modulus N) r))≤X3bar := by
  let F := truncatedB N
  let b := (27/10:ℝ)
  have h5 : 4*F 5≤X5bar := by
    have hp := pow_le_pow_left₀ (qWeightMass_pos 5 (by decide)).le
      (qWeightMass_tail_bound4 5 (by decide)) 3
    unfold X5bar
    calc
      _≤4*(b*(qWeightMass 5)^3/(5:ℝ)) := mul_le_mul_of_nonneg_left (truncatedB_upper N 5 (by decide)) (by norm_num)
      _≤4*(b*((267/500:ℝ)/(5:ℝ)^2)^3/5) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by norm_num [b])) (by norm_num)) (by norm_num)
      _=_ := by unfold b; ring
  have ht := (denominator_aggregate_tail_bound F 9 3 b (66/125)
    (by decide) (by decide) (by norm_num [b]) (by norm_num)
    (fun q hq=>truncatedB_nonneg N q (by omega))
    (fun q hq=>truncatedB_upper N q (by omega))
    (fun q hq=>qWeightMass_tail_bound7 q (by omega))).2
  change denominatorAggregate F 9≤_ at ht
  have ht' : denominatorAggregate F 9≤T9bar := by
    norm_num [T9bar,b] at ht ⊢
    exact ht

  have hz : ∀ q>N,phaseThreeExcess N q=0 := by
    intro q hq
    simp [phaseThreeExcess,truncatedB_zero N q hq]
  rw [gridDenom_sum_canonical N _ hz]
  have hsplit : (∑ q∈Icc 1 N,(Nat.totient q:ℝ)*phaseThreeExcess N q) =
      (∑ q∈Icc 1 N,if q=5 then (Nat.totient q:ℝ)*F q else 0) +
      6*(∑ q∈Icc 1 N,if 9≤q then (Nat.totient q:ℝ)*F q else 0) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    unfold phaseThreeExcess F
    by_cases hq5:q=5
    · subst q; norm_num
    · by_cases hq9:9≤q
      · simp [hq5,hq9]; ring
      · simp [hq5,hq9]
  rw [hsplit]
  have hsingle : (∑ q∈Icc 1 N,if q=5 then (Nat.totient q:ℝ)*F q else 0)=4*F 5 := by
    rw [Finset.sum_eq_single 5]
    · rw [if_pos rfl,show Nat.totient 5=4 by decide]
      norm_num
    · intro k hk hne; simp [hne]
    · intro hn; exact (False.elim (hn (mem_Icc.mpr ⟨by decide,by omega⟩)))
  have htail : (∑ q∈Icc 1 N,if 9≤q then (Nat.totient q:ℝ)*F q else 0) =
      denominatorAggregate F 9 := by
    rw [←Finset.sum_filter]
    rw [show (Finset.Icc 1 N).filter (fun q=>9≤q)=Finset.Icc 9 N by ext q; simp; omega]
    exact finiteDenominatorAggregate_eq N 9 F (truncatedB_zero N)
  rw [hsingle,htail]
  unfold X3bar
  linarith [h5,ht']

#print axioms canonicalGrid_phaseThreeExcess_bound
end SineResonance
