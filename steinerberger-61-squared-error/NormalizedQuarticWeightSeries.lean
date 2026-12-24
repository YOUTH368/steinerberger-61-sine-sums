/- SPDX-License-Identifier: MIT -/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology
namespace NormalizedQuarticGap

/-- The reciprocal Fourier weight, indexed by k+1. This is the explicit
formula for b_{q(k+1)}, with no appeal to approximate zeta values. -/
def qWeight (q k : ℕ) : ℝ :=
  1/(Real.pi*((q:ℝ)^2*((k+1:ℕ):ℝ)^2-1/4))

def qWeightMass (q : ℕ) : ℝ := ∑' k : ℕ,qWeight q k

theorem zeta2_shifted : (∑' k : ℕ,1/((k+1:ℕ):ℝ)^2)=Real.pi^2/6 := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
  rw [hasSum_zeta_two.tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

theorem zeta2_shifted_summable : Summable (fun k : ℕ=>1/((k+1:ℕ):ℝ)^2) :=
  (summable_nat_add_iff 1).2 hasSum_zeta_two.summable

theorem qWeight_pointwise (q k : ℕ) (hq : 0<q) :
    (1/(Real.pi*(q:ℝ)^2))*(1/((k+1:ℕ):ℝ)^2)≤qWeight q k ∧
    qWeight q k≤(1/(Real.pi*((q:ℝ)^2-1/4)))*(1/((k+1:ℕ):ℝ)^2) := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hk1 : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
  have hq2 : 1≤(q:ℝ)^2 := by nlinarith
  have hk2 : 1≤((k+1:ℕ):ℝ)^2 := by nlinarith
  have hprod : 1≤(q:ℝ)^2*((k+1:ℕ):ℝ)^2 := one_le_mul_of_one_le_of_one_le hq2 hk2
  have hd : 0<(q:ℝ)^2*((k+1:ℕ):ℝ)^2-1/4 := by linarith
  have hdq : 0<(q:ℝ)^2-1/4 := by linarith
  unfold qWeight
  constructor
  · calc
      _ = 1/(Real.pi*((q:ℝ)^2*((k+1:ℕ):ℝ)^2)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos hd)
        (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  · calc
      _ ≤ 1/(Real.pi*(((q:ℝ)^2-1/4)*((k+1:ℕ):ℝ)^2)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        nlinarith
      _ = _ := by field_simp

theorem qWeight_summable (q : ℕ) (hq : 0<q) : Summable (qWeight q) := by
  have hu := zeta2_shifted_summable.mul_left (1/(Real.pi*((q:ℝ)^2-1/4)))
  apply hu.of_nonneg_of_le
  · intro k
    exact (mul_nonneg (by positivity) (by positivity)).trans (qWeight_pointwise q k hq).1
  · intro k
    exact (qWeight_pointwise q k hq).2

theorem qWeightMass_bounds (q : ℕ) (hq : 0<q) :
    Real.pi/(6*(q:ℝ)^2)≤qWeightMass q ∧
      qWeightMass q≤Real.pi/(6*((q:ℝ)^2-1/4)) := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hd : 0<(q:ℝ)^2-1/4 := by nlinarith
  have hl := (zeta2_shifted_summable.mul_left (1/(Real.pi*(q:ℝ)^2))).tsum_le_tsum
    (fun k=>(qWeight_pointwise q k hq).1) (qWeight_summable q hq)
  have hu := (qWeight_summable q hq).tsum_le_tsum (fun k=>(qWeight_pointwise q k hq).2)
    (zeta2_shifted_summable.mul_left (1/(Real.pi*((q:ℝ)^2-1/4))))
  rw [tsum_mul_left,zeta2_shifted] at hl hu
  unfold qWeightMass
  constructor
  · calc
      _ = (1/(Real.pi*(q:ℝ)^2))*(Real.pi^2/6) := by field_simp
      _ ≤ _ := hl
  · calc
      _ ≤ (1/(Real.pi*((q:ℝ)^2-1/4)))*(Real.pi^2/6) := hu
      _ = _ := by field_simp

theorem qWeightMass_q2_upper : qWeightMass 2≤2*Real.pi/45 := by
  have h := (qWeightMass_bounds 2 (by decide)).2
  norm_num at h
  convert h using 1; ring

theorem qWeightMass_q3_upper : qWeightMass 3≤2*Real.pi/105 := by
  have h := (qWeightMass_bounds 3 (by decide)).2
  norm_num at h
  convert h using 1; ring

#print axioms qWeightMass_bounds
#print axioms qWeightMass_q2_upper
#print axioms qWeightMass_q3_upper
end NormalizedQuarticGap
