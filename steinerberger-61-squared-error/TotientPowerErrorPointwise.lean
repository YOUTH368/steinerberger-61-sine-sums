/- SPDX-License-Identifier: MIT -/
import TotientPowerAsymptotic
set_option warningAsError true
set_option maxHeartbeats 100000
noncomputable section
open Filter Topology MeasureTheory
open scoped Topology
namespace SineGeneralP

def scaledMoebiusTailError (s : ℝ) (Q d : ℕ) : ℝ :=
  |scaledMoebiusTailTerm s Q d-moebiusPower 2 d/(s-1)|

theorem scaledMoebiusTailError_small {s : ℝ} (hs : 1<s) {Q : ℕ} (hQ : 0<Q) (d : ℕ) :
    scaledMoebiusTailError s Q d ≤ (Q:ℝ)⁻¹*(d:ℝ)⁻¹ := by
  by_cases hd : d=0
  · subst d
    simp [scaledMoebiusTailError,scaledMoebiusTailTerm,moebiusPower,realMoebius]
  · have hd0 := Nat.pos_of_ne_zero hd
    have hdR : 0<(d:ℝ) := by exact_mod_cast hd0
    have hQ0 : 0<(Q:ℝ) := by exact_mod_cast hQ
    have hx : 0<(Q:ℝ)/(d:ℝ) := div_pos hQ0 hdR
    have h := scaled_discretePowerTail_approx hs hx (Q/d)
      (nat_div_cast_bounds Q d hd0).1 (nat_div_cast_bounds Q d hd0).2
    unfold scaledMoebiusTailError
    rw [scaledMoebiusTailTerm_factor hd0]
    have he : moebiusPower 2 d*(((Q:ℝ)/(d:ℝ))^(s-1)*discretePowerTail s (Q/d))-moebiusPower 2 d/(s-1) =
        moebiusPower 2 d*(((Q:ℝ)/(d:ℝ))^(s-1)*discretePowerTail s (Q/d)-1/(s-1)) := by ring
    rw [he,abs_mul]
    have hm : |moebiusPower 2 d|≤(d:ℝ)^(-2:ℝ) := by
      unfold moebiusPower
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hdR.le _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hdR.le _) (realMoebius_abs_le_one d)
    calc
      _ ≤ (d:ℝ)^(-2:ℝ)*((Q:ℝ)/(d:ℝ))⁻¹ :=
        mul_le_mul hm h (abs_nonneg _) (Real.rpow_nonneg hdR.le _)
      _ = _ := by
        rw [Real.rpow_neg hdR.le,Real.rpow_two,inv_div]
        field_simp [hQ0.ne',hdR.ne']

theorem scaledMoebiusTailError_large {s : ℝ} (hs : 1<s) {Q : ℕ} (hQ : 0<Q) (d : ℕ) :
    scaledMoebiusTailError s Q d ≤ (1+2/(s-1))*(d:ℝ)^(-2:ℝ) := by
  have hm : |moebiusPower 2 d|≤(d:ℝ)^(-2:ℝ) := by
    unfold moebiusPower
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (realMoebius_abs_le_one d)
  have hf := scaledMoebiusTailTerm_domination hs hQ d
  rw [Real.norm_eq_abs] at hf
  unfold scaledMoebiusTailError
  calc
    _ ≤ |scaledMoebiusTailTerm s Q d|+|moebiusPower 2 d/(s-1)| := abs_sub _ _
    _ ≤ (1+1/(s-1))*(d:ℝ)^(-2:ℝ)+(d:ℝ)^(-2:ℝ)/(s-1) := by
      apply add_le_add hf
      have hpos : (0:ℝ) ≤ s-1 := by linarith
      rw [abs_div,abs_of_nonneg hpos]
      exact div_le_div_of_nonneg_right hm (by linarith)
    _ = _ := by ring

#print axioms scaledMoebiusTailError_small
#print axioms scaledMoebiusTailError_large
end SineGeneralP
