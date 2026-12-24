/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticSumProxyMetric
set_option warningAsError true
noncomputable section
open Finset Set Filter MeasureTheory
namespace NormalizedQuarticGap
open SingleModeSuperquadratic Stein61

theorem sumRootTest_fixed_boost (s : Finset ℝ) (ν B : ℝ→ℝ) (M I b c : ℝ)
    (hs : proxySpecial⊆s) (h0 : 0∈s) (hν : ∀r∈s,0≤ν r)
    (hνsum : (∑ r∈s,ν r)=1) (hB : ∀r∈s,0≤B r) (hM : 0<M)
    (hBs : B (1/2)=b ∧ B (1/3)=c ∧ B (2/3)=c) :
    (2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0))/(7*M)+(6/7)*I
      ≤LPOptimal true s (proxyCoeff s ν B M) I := by
  let G : ℝ := 1/7
  let L : ℝ := 6/7
  have hbudget : BLBudget true G L := by norm_num [BLBudget,G,L]
  have low := sumRootTest_objective s ν B M I G L hbudget hνsum
  have hBsum : 0≤∑ r∈s,B r := Finset.sum_nonneg hB
  have hf : (∑ r∈s,B r*sumTrunc G L r)≥(2/7)*(b+2*c) := by
    have hh : (∑ r∈proxySpecial,B r*sumTrunc G L r)≤
        ∑ r∈s,B r*sumTrunc G L r :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun r hr _=>
        mul_nonneg (hB r hr) (sumTrunc_nonneg G L r (by norm_num [G]) (by norm_num [L])))
    rw [proxySpecial_sum,hBs.1,hBs.2.1,hBs.2.2] at hh
    have hhalf : sumTrunc G L (1/2)=2/7 := by unfold sumTrunc; rw [proxySpecial_values.1]; norm_num [G,L,min_def]
    have hthird : sumTrunc G L (1/3)=2/7 := by unfold sumTrunc; rw [proxySpecial_values.2.1]; norm_num [G,L,min_def]
    have hthird2 : sumTrunc G L (2/3)=2/7 := by unfold sumTrunc; rw [proxySpecial_values.2.2.1]; norm_num [G,L,min_def]
    rw [hhalf,hthird,hthird2] at hh
    linarith
  have hm : (∑ r∈s,ν r*sumTrunc G L r)≤(2/7)*(1-ν 0) := by
    rw [←Finset.sum_erase_add _ _ h0,sumTrunc_zero G L (by norm_num [G]),mul_zero,add_zero]
    have hsum : (∑ r∈s.erase 0,ν r)=1-ν 0 := by
      have h := Finset.sum_erase_add s ν h0
      rw [hνsum] at h
      linarith
    calc
      _≤∑ r∈s.erase 0,ν r*(2/7) := by
        apply sum_le_sum
        intro r hr
        apply mul_le_mul_of_nonneg_left _ (hν r (Finset.mem_of_mem_erase hr))
        exact (min_le_right _ _).trans_eq (by norm_num [G])
      _=_ := by rw [←Finset.sum_mul,hsum]; ring
  have hh := mul_le_mul_of_nonneg_left hm hBsum
  have hh2 : (2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0))/(7*M)≤
      ((∑ r∈s,B r*sumTrunc G L r)-(∑ r∈s,B r)*(∑ r∈s,ν r*sumTrunc G L r))/M := by
    rw [show (2*(b+2*c)-2*(∑ r∈s,B r)*(1-ν 0))/(7*M)=
      ((2/7)*(b+2*c)-(∑ r∈s,B r)*((2/7)*(1-ν 0)))/M by ring]
    exact div_le_div_of_nonneg_right (by linarith) hM.le
  exact (add_le_add hh2 (le_refl ((6/7)*I))).trans (by simpa [L] using low)

#print axioms sumRootTest_fixed_boost
end NormalizedQuarticGap
