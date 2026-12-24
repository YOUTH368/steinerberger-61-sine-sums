/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualB
import NormalizedQuarticElementary
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem qWeightMass_two_lower : (3:ℝ)/22≤qWeightMass 2 := by
  rw [qWeightMass_two_exact]
  have h : (7:ℝ)/11≤2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [pi_lt22over7]
  linarith

theorem qWeightMass_three_lower : (157:ℝ)/2700≤qWeightMass 3 := by
  have h: (157:ℝ)/2700≤Real.pi/(6*(3:ℝ)^2) := by
    norm_num
    linarith [Real.pi_gt_d4]
  exact h.trans ((qWeightMass_bounds 3 (by decide)).1)

theorem qWeight_one_zero_lower : (14:ℝ)/33≤qWeight 1 0 := by
  unfold qWeight
  norm_num
  apply (le_div_iff₀ (by positivity)).2
  linarith [pi_lt22over7]

theorem qWeight_one_one_lower : (14:ℝ)/165≤qWeight 1 1 := by
  unfold qWeight
  norm_num
  apply (le_div_iff₀ (by positivity)).2
  linarith [pi_lt22over7]

theorem actualB_two_lower : L2≤actualB 2 := by
  have hterm : qWeight 1 0*(qWeightMass 2)^3/20≤actualBTerm 2 0 := by
    unfold actualBTerm
    rw [if_neg (by decide : ¬2∣0+1)]
    have h := actualResProfile_q2_cubic_lower
    have h' : (qWeightMass 2)^3/20≤actualCubicCoefficient 2 1 := by
      unfold actualCubicCoefficient
      simpa only [Nat.cast_one,mul_one] using h
    calc
      _ = qWeight 1 0*((qWeightMass 2)^3/20) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by linarith [qWeight_one_zero_lower])
  have hs : actualBTerm 2 0≤∑' k,actualBTerm 2 k :=
    (actualBTerm_summable 2 (by decide)).le_tsum 0 (fun k _=>(actualBTerm_bounds _ _ (by decide)).1)
  have hW := qWeightMass_two_lower
  have hpow : ((3:ℝ)/22)^3≤(qWeightMass 2)^3 :=
    pow_le_pow_left₀ (by norm_num) hW _
  unfold actualB L2
  calc
    _ = (2:ℝ)*((14/33)*((3/22)^3)/20) := by ring
    _ ≤ 2*(qWeight 1 0*(qWeightMass 2)^3/20) := by
      have hm := mul_le_mul qWeight_one_zero_lower hpow (by norm_num) (by linarith [qWeight_one_zero_lower])
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (hterm.trans hs) (by norm_num)

theorem actualB_three_lower : L3 (1/3)≤actualB 3 := by
  have hterm (k : ℕ) (hk : k=0∨k=1) :
      qWeight 1 k*(qWeightMass 3)^3/9≤actualBTerm 3 k := by
    have hv : ¬3∣k+1 := by rcases hk with rfl|rfl <;> decide
    unfold actualBTerm
    rw [if_neg hv]
    have h' : (qWeightMass 3)^3/9≤actualCubicCoefficient 3 (k+1) :=
      actualResProfile_q3_cubic_lower (k+1) (by rcases hk with rfl|rfl <;> simp)
    calc
      _ = qWeight 1 k*((qWeightMass 3)^3/9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' ((mul_nonneg (by positivity) (by positivity)).trans
              (qWeight_pointwise 1 k (by decide)).1)
  have h0 := hterm 0 (Or.inl rfl)
  have h1 := hterm 1 (Or.inr rfl)
  have hs := (actualBTerm_summable 3 (by decide)).sum_le_tsum (Finset.range 2)
    (fun k _=>(actualBTerm_bounds _ _ (by decide)).1)
  norm_num [Finset.sum_range_succ] at hs
  have hW := qWeightMass_three_lower
  have hpow : ((157:ℝ)/2700)^3≤(qWeightMass 3)^3 :=
    pow_le_pow_left₀ (by norm_num) hW _
  have hww : (28:ℝ)/55≤qWeight 1 0+qWeight 1 1 := by linarith [qWeight_one_zero_lower,qWeight_one_one_lower]
  have hmul := mul_le_mul hww hpow (by norm_num) (by linarith [hww])
  unfold actualB L3
  calc
    _ = 2*((28/55)*((157:ℝ)/2700)^3/9) := by ring
    _≤2*((qWeight 1 0+qWeight 1 1)*(qWeightMass 3)^3/9) := by linarith
    _≤_ := by nlinarith [h0,h1,hs]

#print axioms actualB_two_lower
#print axioms actualB_three_lower
end NormalizedQuarticGap
