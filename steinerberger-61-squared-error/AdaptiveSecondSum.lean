/- SPDX-License-Identifier: MIT -/
import AdaptivePowerSums
set_option warningAsError true
noncomputable section
open Finset
namespace SineSquareTail

def adaptiveRescaledRadius (n M q : ℕ) : ℝ := (n:ℝ)/(8*(q:ℝ)*(M:ℝ))

def adaptiveJ (p R : ℝ) : ℝ := ((max 1 R)^(2-p)-1)/(2-p)

def adaptiveLinearSecondSum (n M : ℕ) (p : ℝ) : ℝ :=
  ∑ q∈positiveDenominators M, (q:ℝ)^(linearSecondExponent p)*
    adaptiveJ p (adaptiveRescaledRadius n M q)

theorem adaptiveJ_nonneg {p R : ℝ} (hp : p≠2) : 0≤adaptiveJ p R := by
  unfold adaptiveJ
  have hmax : (1:ℝ)≤max 1 R := le_max_left _ _
  by_cases ht : p<2
  · have hpow := Real.one_le_rpow hmax (show 0≤2-p by linarith)
    exact div_nonneg (sub_nonneg.mpr hpow) (by linarith)
  · have hneg : 2-p<0 := by linarith [lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hp)]
    have hpow : (max 1 R)^(2-p)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hmax hneg.le
    rw [div_eq_mul_inv]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpow) (inv_nonpos.mpr hneg.le)

theorem adaptiveJ_small_p {p R : ℝ} (hp : p<2) (hR : 1≤R) :
    adaptiveJ p R≤R^(2-p)/(2-p) := by
  unfold adaptiveJ
  rw [max_eq_right hR]
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)

theorem adaptiveJ_large_p {p R : ℝ} (hp : 2<p) :
    adaptiveJ p R≤1/(p-2) := by
  unfold adaptiveJ
  have h : 2-p= -(p-2) := by ring
  rw [h,div_neg]
  rw [← neg_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hh : 0≤(max 1 R)^(2-p) := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  -- after rewriting exponent, the same nonnegativity holds
  rw [h] at hh
  linarith

theorem adaptiveRescaledRadius_ge_one {n M q : ℕ} (hM : 0<M) (hq : 0<q)
    (hqM : q≤M) (h : 1≤(n:ℝ)/(8*(M:ℝ)^2)) :
    1≤adaptiveRescaledRadius n M q := by
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hqR : (q:ℝ)≤(M:ℝ) := by exact_mod_cast hqM
  unfold adaptiveRescaledRadius
  apply (le_div_iff₀ (by positivity)).2
  have hn := (le_div_iff₀ (show 0<8*(M:ℝ)^2 by positivity)).mp h
  have hmul := mul_le_mul_of_nonneg_right hqR hM0.le
  nlinarith

theorem secondSlack_sumability (p : ℝ) (hp : 1<p) :
    (linearSecondExponent p-(2-p))-(2-p) < -1 := by
  have hp0 : 0<p := by linarith
  unfold linearSecondExponent
  have h : 2<p+1/p := by
    have ht : 0<(p-1)^2 := sq_pos_of_pos (sub_pos.mpr hp)
    have he : (p+1/p-2)*p=(p-1)^2 := by field_simp [hp0.ne']; ring
    have hh : 0<(p+1/p-2)*p := by rw [he]; exact ht
    have hpos := (mul_pos_iff_of_pos_right hp0).mp hh
    linarith
  linarith

/-- For p<2, the large-radius factor in the local integral is paid by the
exterior n^{1-p} scale. The denominator power series is convergent after
factoring M^(2-p), exactly cancelling the M^{p-2} factor. -/
theorem adaptive_linear_second_small_p (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (hR : 1≤(n:ℝ)/(8*(M:ℝ)^2)) (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    adaptiveLinearSecondSum n M p/(n:ℝ) ≤
      (powerSeriesConst ((linearSecondExponent p-(2-p))-(2-p))/(2-p))*
        (n:ℝ)^(1-p) := by
  let k := 2-p
  let s := linearSecondExponent p-k
  have hk : 0<k := by unfold k; linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  let A := (n:ℝ)^k/((M:ℝ)^k*k)
  have hA : 0≤A := by unfold A; positivity
  have hpoint (q : ℕ) (hq : q∈positiveDenominators M) :
      (q:ℝ)^(linearSecondExponent p)*adaptiveJ p (adaptiveRescaledRadius n M q)≤
        A*(q:ℝ)^s := by
    have ⟨hq0,hqM⟩ := positiveDenominators_bounds hq
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq0
    have hR1 := adaptiveRescaledRadius_ge_one hM hq0 hqM hR
    have hRle : adaptiveRescaledRadius n M q≤(n:ℝ)/((q:ℝ)*(M:ℝ)) := by
      unfold adaptiveRescaledRadius
      exact div_le_div_of_nonneg_left hn0.le (by positivity) (by nlinarith)
    have hRpow : (adaptiveRescaledRadius n M q)^k≤((n:ℝ)/((q:ℝ)*(M:ℝ)))^k :=
      Real.rpow_le_rpow (by linarith) hRle hk.le
    have hJ : adaptiveJ p (adaptiveRescaledRadius n M q)≤
        ((n:ℝ)/((q:ℝ)*(M:ℝ)))^k/k :=
      (adaptiveJ_small_p hp2 hR1).trans (div_le_div_of_nonneg_right hRpow hk.le)
    calc
      _ ≤ (q:ℝ)^(linearSecondExponent p)*(((n:ℝ)/((q:ℝ)*(M:ℝ)))^k/k) :=
        mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hqR.le _)
      _ = _ := by
        unfold A s
        rw [Real.div_rpow hn0.le (mul_nonneg hqR.le hM0.le),
          Real.mul_rpow hqR.le hM0.le,Real.rpow_sub hqR]
        field_simp [(Real.rpow_pos_of_pos hqR k).ne',(Real.rpow_pos_of_pos hM0 k).ne',hk.ne']
        ring_nf
        rw [← Real.rpow_add hqR,← Real.rpow_add hqR]
        congr 1
        unfold k
        ring
  have hsum : adaptiveLinearSecondSum n M p≤A*denominatorPowerSum M s := by
    unfold adaptiveLinearSecondSum denominatorPowerSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hpower := denominatorPowerSum_le M hM s k hk.le (secondSlack_sumability p hp)
  calc
    _ ≤ A*denominatorPowerSum M s/(n:ℝ) := div_le_div_of_nonneg_right hsum hn0.le
    _ ≤ A*((M:ℝ)^k*powerSeriesConst (s-k))/(n:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hA) hn0.le
    _ = _ := by
      change A*((M:ℝ)^k*powerSeriesConst (s-k))/(n:ℝ)=
        (powerSeriesConst (s-k)/k)*(n:ℝ)^(1-p)
      unfold A
      have he : k=(1-p)+1 := by unfold k; ring
      have hnpow : (n:ℝ)^k=(n:ℝ)^(1-p)*(n:ℝ) := by
        rw [he,Real.rpow_add hn0,Real.rpow_one]
      rw [hnpow]
      field_simp [(Real.rpow_pos_of_pos hM0 k).ne',hn0.ne',hk.ne']

/-- For p>2, the second linear contribution is bounded by O_p(1/n)
even in windows of rescaled radius below one. -/
theorem adaptive_linear_second_large_p (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (p : ℝ) (hp : 2<p) :
    adaptiveLinearSecondSum n M p/(n:ℝ)≤
      (powerSeriesConst (linearSecondExponent p)/(p-2))/(n:ℝ) := by
  have hp0 : 0<p := by linarith
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : linearSecondExponent p < -1 := by
    unfold linearSecondExponent
    linarith [show 0<1/p by positivity]
  have hsum := denominatorPowerSum_le M hM (linearSecondExponent p) 0 (by norm_num)
    (by simpa only [sub_zero] using hs)
  simp only [Real.rpow_zero,one_mul,sub_zero] at hsum
  have hbound : adaptiveLinearSecondSum n M p≤denominatorPowerSum M (linearSecondExponent p)/(p-2) := by
    unfold adaptiveLinearSecondSum denominatorPowerSum
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q _
    rw [← one_div]
    exact mul_le_mul_of_nonneg_left (adaptiveJ_large_p hp) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact div_le_div_of_nonneg_right (hbound.trans (div_le_div_of_nonneg_right hsum (by linarith))) hn0.le

#print axioms secondSlack_sumability
#print axioms adaptive_linear_second_small_p
#print axioms adaptive_linear_second_large_p
end SineSquareTail
