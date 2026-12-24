/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTruncatedBounds
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

theorem truncatedBTerm_bounds (M q k : ℕ) (hq:0<q) :
    0≤truncatedBTerm M q k ∧
      truncatedBTerm M q k≤qWeight 1 k*((21/10)*(qWeightMass q)^3/(q:ℝ)) := by
  have hW1 : 0≤qWeight 1 k :=
    (mul_nonneg (by positivity) (by positivity)).trans (qWeight_pointwise 1 k (by decide)).1
  have hWq := qWeightMass_pos q hq
  have h:= truncatedCubicCoefficient_upper M q (k+1) hq
  unfold truncatedBTerm
  split
  · exact ⟨le_rfl,by positivity⟩
  · exact ⟨mul_nonneg hW1 h.1,mul_le_mul_of_nonneg_left h.2 hW1⟩

theorem truncatedB_nonneg (M q : ℕ) (hq:0<q) : 0≤truncatedB M q := by
  unfold truncatedB
  exact mul_nonneg (by norm_num) (sum_nonneg fun k _=>(truncatedBTerm_bounds M q k hq).1)

theorem truncatedB_upper (M q : ℕ) (hq:0<q) :
    truncatedB M q≤(27/10)*(qWeightMass q)^3/(q:ℝ) := by
  have hWq:=qWeightMass_pos q hq
  have hS : (∑ k∈range M,qWeight 1 k)≤qWeightMass 1 :=
    (qWeight_summable 1 (by decide)).sum_le_tsum (range M)
      (fun k _=>(mul_nonneg (by positivity) (by positivity)).trans (qWeight_pointwise 1 k (by decide)).1)
  rw [qWeightMass_one_exact] at hS
  unfold truncatedB
  let C := (21/10)*(qWeightMass q)^3/(q:ℝ)
  have hA : 0≤C := by unfold C; positivity
  have h := sum_le_sum (fun k (_:k∈range M)=>(truncatedBTerm_bounds M q k hq).2)
  change (∑ k∈range M,truncatedBTerm M q k)≤∑ k∈range M,qWeight 1 k*C at h
  rw [←Finset.sum_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hS hA)
  have hC : 2*(2/Real.pi)*(21/10)≤27/10 := by
    have hh : (2:ℝ)/Real.pi≤100/157 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d4]
    linarith
  calc
    _ ≤ 2*((2/Real.pi)*C) := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = (2*(2/Real.pi)*(21/10))*((qWeightMass q)^3/(q:ℝ)) := by unfold C; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)

theorem truncatedB_two_lower (M : ℕ) (hM:260≤M) : L2≤truncatedB M 2 := by
  have hterm : qWeight 1 0*(qWeightMass 2)^3/20≤truncatedBTerm M 2 0 := by
    unfold truncatedBTerm
    rw [if_neg (by decide : ¬2∣0+1)]
    calc
      _ = qWeight 1 0*((qWeightMass 2)^3/20) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (truncatedCubicCoefficient_q2_lower M hM)
        (by linarith [qWeight_one_zero_lower])
  have hs : truncatedBTerm M 2 0≤∑ k∈range M,truncatedBTerm M 2 k :=
    single_le_sum (fun k _=>(truncatedBTerm_bounds M 2 k (by decide)).1)
      (Finset.mem_range.mpr (by omega))
  have hW := qWeightMass_two_lower
  have hpow : ((3:ℝ)/22)^3≤(qWeightMass 2)^3 :=
    pow_le_pow_left₀ (by norm_num) hW _
  unfold truncatedB L2
  calc
    _ = (2:ℝ)*((14/33)*((3/22)^3)/20) := by ring
    _ ≤ 2*(qWeight 1 0*(qWeightMass 2)^3/20) := by
      have hm := mul_le_mul qWeight_one_zero_lower hpow (by norm_num) (by linarith [qWeight_one_zero_lower])
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (hterm.trans hs) (by norm_num)

theorem truncatedB_three_lower (M : ℕ) (hM:390≤M) : L3 (1/3)≤truncatedB M 3 := by
  have hterm (k : ℕ) (hk:k=0∨k=1) :
      qWeight 1 k*(qWeightMass 3)^3/9≤truncatedBTerm M 3 k := by
    have hv : ¬3∣k+1 := by rcases hk with rfl|rfl <;> decide
    unfold truncatedBTerm
    rw [if_neg hv]
    calc
      _ = qWeight 1 k*((qWeightMass 3)^3/9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (truncatedCubicCoefficient_q3_lower M (k+1) hM (by rcases hk with rfl|rfl <;> simp))
        ((mul_nonneg (by positivity) (by positivity)).trans (qWeight_pointwise 1 k (by decide)).1)
  have h0 := hterm 0 (Or.inl rfl)
  have h1 := hterm 1 (Or.inr rfl)
  have hs := sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show 2≤M by omega))
      (f:=truncatedBTerm M 3) (fun k _ _=>(truncatedBTerm_bounds M 3 k (by decide)).1)
  norm_num [Finset.sum_range_succ] at hs
  have hW := qWeightMass_three_lower
  have hpow : ((157:ℝ)/2700)^3≤(qWeightMass 3)^3 :=
    pow_le_pow_left₀ (by norm_num) hW _
  have hww : (28:ℝ)/55≤qWeight 1 0+qWeight 1 1 := by
    linarith [qWeight_one_zero_lower,qWeight_one_one_lower]
  have hmul := mul_le_mul hww hpow (by norm_num) (by linarith [hww])
  unfold truncatedB L3
  calc
    _ = 2*((28/55)*((157:ℝ)/2700)^3/9) := by ring
    _≤2*((qWeight 1 0+qWeight 1 1)*(qWeightMass 3)^3/9) := by linarith
    _≤_ := by nlinarith [h0,h1,hs]

theorem truncatedD2_q2 (M a : ℕ) (ha:Nat.Coprime 2 a) :
    truncatedD2 M 2 a=truncatedB M 2 := by
  unfold truncatedD2 truncatedB
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases h : 2∣k+1
  · simp [truncatedBTerm,h]
  · have hn : ¬2∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
    norm_num only [Nat.cast_ofNat]
    rw [phaseFive_q2 _ (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 2 _ (by decide) hn),mul_one]

theorem truncatedD2_q3 (M a : ℕ) (ha:Nat.Coprime 3 a) :
    truncatedD2 M 3 a= -truncatedB M 3 := by
  unfold truncatedD2 truncatedB
  rw [←mul_neg,←Finset.sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases h : 3∣k+1
  · simp [truncatedBTerm,h]
  · have hn : ¬3∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
    norm_num only [Nat.cast_ofNat]
    rw [phaseFive_q3 _ (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 3 _ (by decide) hn),mul_neg_one]

theorem truncatedD2_abs_le_five (M q a : ℕ) (hq:0<q) :
    |truncatedD2 M q a|≤5*truncatedB M q := by
  unfold truncatedD2 truncatedB
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h := Finset.abs_sum_le_sum_abs (fun k=>truncatedBTerm M q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))) (range M)
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  have hterm (k:ℕ) : |truncatedBTerm M q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))|≤5*truncatedBTerm M q k := by
    rw [abs_mul,abs_of_nonneg (truncatedBTerm_bounds M q k hq).1,mul_comm (5:ℝ)]
    exact mul_le_mul_of_nonneg_left (phaseFive_abs_le _) (truncatedBTerm_bounds M q k hq).1
  have hh := sum_le_sum (fun k (_:k∈range M)=>hterm k)
  rw [←Finset.mul_sum] at hh
  linarith

theorem truncatedD2_small_abs (M q a : ℕ) (h4:4≤q) (h6:q≤6) :
    |truncatedD2 M q a|≤truncatedB M q := by
  have hq : 0<q := by omega
  have hphase (k:ℕ) : |phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))|≤1 := by
    have h : q=4∨q=5∨q=6 := by omega
    rcases h with rfl|rfl|rfl
    · exact phaseFive_q4 _
    · norm_num only [Nat.cast_ofNat]
      rw [phaseFive_q5 _]
      norm_num
    · exact phaseFive_q6 _
  unfold truncatedD2 truncatedB
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h := Finset.abs_sum_le_sum_abs (fun k=>truncatedBTerm M q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))) (range M)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine h.trans ?_
  apply sum_le_sum
  intro k _
  rw [abs_mul,abs_of_nonneg (truncatedBTerm_bounds M q k hq).1]
  exact mul_le_of_le_one_right (truncatedBTerm_bounds M q k hq).1 (hphase k)

#print axioms truncatedB_upper
#print axioms truncatedB_two_lower
#print axioms truncatedB_three_lower
#print axioms truncatedD2_q2
#print axioms truncatedD2_q3
#print axioms truncatedD2_small_abs
#print axioms truncatedD2_abs_le_five
end NormalizedQuarticGap
