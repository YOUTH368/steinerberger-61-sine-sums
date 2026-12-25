/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticPhaseSeven
import PhaseSevenPeriod
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap
open SineResonance

/-- The q=5 phase amplification is ≤13/8, improving the old bound 2.
For r divisible by five the quotient is zero under Lean's total division. -/
theorem phaseSeven_q5_sharp (r:ℕ) : |phaseSeven ((r:ℝ)*Real.pi/5)|≤13/8 := by
  have hmod : r%5<5 := Nat.mod_lt _ (by decide)
  have hr : r=r%5+5*(r/5) := (Nat.mod_add_div _ _).symm
  have hx : (r:ℝ)*Real.pi/5=((r%5:ℕ):ℝ)*Real.pi/5+(r/5:ℕ)*Real.pi := by
    nth_rw 1 [hr]
    push_cast
    ring
  rw [hx,phaseSeven_add_nat_mul_pi]
  let a := r%5
  have ha : a<5 := hmod
  have hcos : 2*Real.cos (Real.pi/5)≤13/8 := by
    rw [Real.cos_pi_div_five]
    have hs : Real.sqrt 5≤9/4 := by
      have hs := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
      nlinarith [Real.sqrt_nonneg (5:ℝ)]
    linarith
  have he (x:ℝ) (k:ℕ) (h:x=(k:ℝ)*Real.pi/5) (hs:Real.sin x≠0) :
      |phaseSeven x|=2*|Real.cos x| := by
    unfold phaseSeven
    have hh : 7*x=2*x+(k:ℝ)*Real.pi := by rw [h]; ring
    rw [hh,Real.sin_add_nat_mul_pi,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      Real.sin_two_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    field_simp [abs_ne_zero.mpr hs]
  change |phaseSeven ((a:ℝ)*Real.pi/5)|≤13/8
  by_cases h0:a=0
  · rw [h0]; norm_num [phaseSeven]
  · have hamin : (1:ℝ)≤a := by exact_mod_cast (show 1≤a by omega)
    have hamax : (a:ℝ)≤4 := by exact_mod_cast (show a≤4 by omega)
    let x := (a:ℝ)*Real.pi/5
    have hxlo : Real.pi/5≤x := by unfold x; nlinarith [Real.pi_pos]
    have hxhi : x≤Real.pi-Real.pi/5 := by unfold x; nlinarith [Real.pi_pos]
    have hx0 : 0≤x := by linarith [Real.pi_pos]
    have hxπ : x≤Real.pi := by linarith [Real.pi_pos]
    have hc₁ : Real.cos x≤Real.cos (Real.pi/5) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hxπ hxlo
    have hc₂ : -Real.cos (Real.pi/5)≤Real.cos x := by
      have hh := Real.cos_le_cos_of_nonneg_of_le_pi hx0
        (by linarith [Real.pi_pos] : Real.pi-Real.pi/5≤Real.pi) hxhi
      rw [Real.cos_pi_sub] at hh
      exact hh
    have hcabs : |Real.cos x|≤Real.cos (Real.pi/5) := abs_le.2 ⟨hc₂,hc₁⟩
    by_cases hs:Real.sin x=0
    · change |phaseSeven x|≤13/8
      norm_num [phaseSeven,hs]
    · change |phaseSeven x|≤13/8
      rw [he x a rfl hs]
      linarith
#print axioms phaseSeven_q5_sharp
end NormalizedQuarticGap
