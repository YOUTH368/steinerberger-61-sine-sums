/- SPDX-License-Identifier: MIT -/
import TotientPowerConvolution
import Mathlib.Analysis.Normed.Group.Tannery
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory
open scoped Topology
namespace SineGeneralP

theorem nat_div_cast_bounds (Q d : ℕ) (hd : 0<d) :
    ((Q/d:ℕ):ℝ) ≤ (Q:ℝ)/(d:ℝ) ∧ (Q:ℝ)/(d:ℝ) ≤ ((Q/d:ℕ):ℝ)+1 := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).2
    exact_mod_cast Nat.div_mul_le_self Q d
  · apply (div_le_iff₀ hdR).2
    have h := (Nat.lt_mul_div_succ Q hd).le
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm] using (show (Q:ℝ)≤(d:ℝ)*(((Q/d:ℕ):ℝ)+1) by exact_mod_cast h)

theorem scaled_discretePowerTail_approx {s x : ℝ} (hs : 1<s) (hx : 0<x) (N : ℕ)
    (hlo : (N:ℝ)≤x) (hhi : x≤(N:ℝ)+1) :
    |x^(s-1)*discretePowerTail s N-1/(s-1)|≤x⁻¹ := by
  have he : x^(s-1)*tailIntegralValue s x = 1/(s-1) := by
    unfold tailIntegralValue
    rw [mul_div_assoc',← Real.rpow_add hx,show s-1+(1-s)=0 by ring,Real.rpow_zero]
  rw [← he,← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  calc
    _ ≤ x^(s-1)*x^(-s) := mul_le_mul_of_nonneg_left (discretePowerTail_approx hs hx N hlo hhi) (Real.rpow_nonneg hx.le _)
    _ = x⁻¹ := by rw [← Real.rpow_add hx,show s-1+(-s)=(-1:ℝ) by ring,Real.rpow_neg_one]

def scaledMoebiusTailTerm (s : ℝ) (Q d : ℕ) : ℝ :=
  (Q:ℝ)^(s-1)*moebiusPower (s+1) d*discretePowerTail s (Q/d)

theorem scaledMoebiusTailTerm_factor {s : ℝ} {Q d : ℕ} (hd : 0<d) :
    scaledMoebiusTailTerm s Q d =
      moebiusPower 2 d*(((Q:ℝ)/(d:ℝ))^(s-1)*discretePowerTail s (Q/d)) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have he : (d:ℝ)^(-(2:ℝ))/(d:ℝ)^(s-1)=(d:ℝ)^(-(s+1)) := by
    rw [← Real.rpow_sub hdR]
    congr 1
    ring
  unfold scaledMoebiusTailTerm moebiusPower
  rw [Real.div_rpow (Nat.cast_nonneg Q) hdR.le,← he]
  ring

theorem scaledMoebiusTailTerm_domination {s : ℝ} (hs : 1<s) {Q : ℕ} (hQ : 0<Q) (d : ℕ) :
    ‖scaledMoebiusTailTerm s Q d‖ ≤ (1+1/(s-1))*(d:ℝ)^(-2:ℝ) := by
  by_cases hd : d=0
  · subst d
    simp [scaledMoebiusTailTerm,moebiusPower,realMoebius]
  · have hd0 := Nat.pos_of_ne_zero hd
    have hQd : 0<(Q:ℝ)/(d:ℝ) := by positivity
    rw [scaledMoebiusTailTerm_factor hd0, norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hR : 0≤discretePowerTail s (Q/d) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hB := discretePowerTail_scaled_upper hs hQd (Q/d) (nat_div_cast_bounds Q d hd0).2
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hQd.le _) hR)]
    have hm : |moebiusPower 2 d|≤(d:ℝ)^(-2:ℝ) := by
      unfold moebiusPower
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (realMoebius_abs_le_one d)
    calc
      _ ≤ (d:ℝ)^(-2:ℝ)*(1+1/(s-1)) := mul_le_mul hm hB (mul_nonneg (Real.rpow_nonneg hQd.le _) hR) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := mul_comm _ _

theorem scaledMoebiusTailTerm_tendsto {s : ℝ} (hs : 1<s) (d : ℕ) :
    Tendsto (fun Q : ℕ => scaledMoebiusTailTerm s Q d) atTop
      (𝓝 (moebiusPower 2 d/(s-1))) := by
  by_cases hd : d=0
  · subst d
    simp [scaledMoebiusTailTerm,moebiusPower,realMoebius]
  · have hd0 := Nat.pos_of_ne_zero hd
    have hdR : 0<(d:ℝ) := by exact_mod_cast hd0
    let F (Q : ℕ) := ((Q:ℝ)/(d:ℝ))^(s-1)*discretePowerTail s (Q/d)
    have hF : Tendsto F atTop (𝓝 (1/(s-1))) := by
      have hh : Tendsto (fun Q : ℕ => (d:ℝ)/(Q:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have herr : ∀ᶠ Q : ℕ in atTop, ‖F Q-1/(s-1)‖ ≤ (d:ℝ)/(Q:ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with Q hQ
        have hQd : 0<(Q:ℝ)/(d:ℝ) := by positivity
        have h := scaled_discretePowerTail_approx hs hQd (Q/d)
          (nat_div_cast_bounds Q d hd0).1 (nat_div_cast_bounds Q d hd0).2
        change |F Q-1/(s-1)|≤_ at h
        rw [Real.norm_eq_abs]
        simpa only [inv_div] using h
      have h0 := squeeze_zero_norm' herr hh
      have he : (fun Q : ℕ => 1/(s-1)+(F Q-1/(s-1))) = F := by funext Q; ring
      simpa only [he,add_zero] using h0.const_add (1/(s-1))
    have h := hF.const_mul (moebiusPower 2 d)
    have he : (fun Q : ℕ => moebiusPower 2 d*F Q) = fun Q => scaledMoebiusTailTerm s Q d := by
      funext Q; exact (scaledMoebiusTailTerm_factor hd0).symm
    rw [he] at h
    simpa only [div_eq_mul_inv,one_mul] using h

/-- Sharp asymptotic for the ordinary totient power tail, with s>1. -/
theorem totientPowerTail_sharp_limit {s : ℝ} (hs : 1<s) :
    Tendsto (fun Q : ℕ => (Q:ℝ)^(s-1)*totientPowerTail s Q) atTop
      (𝓝 (6/(Real.pi^2*(s-1)))) := by
  have hsum : Summable (fun d : ℕ => (1+1/(s-1))*(d:ℝ)^(-2:ℝ)) :=
    ((Real.summable_nat_rpow (p := -2)).mpr (by norm_num)).mul_left _
  have hb : ∀ᶠ Q : ℕ in atTop, ∀ d, ‖scaledMoebiusTailTerm s Q d‖ ≤
      (1+1/(s-1))*(d:ℝ)^(-2:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with Q hQ d
    exact scaledMoebiusTailTerm_domination hs hQ d
  have h := tendsto_tsum_of_dominated_convergence hsum (scaledMoebiusTailTerm_tendsto hs) hb
  have hleft (Q : ℕ) : (∑' d,scaledMoebiusTailTerm s Q d)=(Q:ℝ)^(s-1)*totientPowerTail s Q := by
    unfold scaledMoebiusTailTerm
    simp_rw [mul_assoc]
    rw [tsum_mul_left,totientPowerTail_convolution hs]
  have hright : (∑' d : ℕ,moebiusPower 2 d/(s-1))=6/(Real.pi^2*(s-1)) := by
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right,moebiusPower_two_tsum]
    field_simp [Real.pi_ne_zero,show s-1≠0 by linarith]
  simp_rw [hleft,hright] at h
  exact h

#print axioms scaled_discretePowerTail_approx
#print axioms scaledMoebiusTailTerm_domination
#print axioms totientPowerTail_sharp_limit
end SineGeneralP
