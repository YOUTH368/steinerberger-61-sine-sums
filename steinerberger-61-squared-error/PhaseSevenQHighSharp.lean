/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticPhaseSeven
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

theorem abs_sin_nat_mul_le_linear (n:ℕ) (x:ℝ) :
    |Real.sin ((n:ℝ)*x)|≤(n:ℝ)*|Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    have h1 : |Real.sin ((n:ℝ)*x)*Real.cos x|≤(n:ℝ)*|Real.sin x| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans ih
    have h2 : |Real.cos ((n:ℝ)*x)*Real.sin x|≤|Real.sin x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    refine (abs_add_le _ _).trans ?_
    rw [add_mul,one_mul]
    linarith

/-- For q≥7, the sevenfold quotient at rπ/q is bounded by q-7
as well as the universal bound seven. This is useful for q=9,…,13. -/
theorem phaseSeven_q_high_sharp (q r:ℕ) (hq:7≤q) :
    |phaseSeven ((r:ℝ)*Real.pi/(q:ℝ))|≤((q-7:ℕ):ℝ) := by
  let x := (r:ℝ)*Real.pi/(q:ℝ)
  have hqpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have he : 7*x=(r:ℝ)*Real.pi-((q-7:ℕ):ℝ)*x := by
    unfold x
    rw [Nat.cast_sub hq]
    field_simp; ring
  change |phaseSeven x|≤_
  by_cases hsin:Real.sin x=0
  · simp [phaseSeven,hsin]
  · unfold phaseSeven
    rw [he,Real.sin_nat_mul_pi_sub,abs_div,abs_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply (div_le_iff₀ (abs_pos.mpr hsin)).2
    exact abs_sin_nat_mul_le_linear (q-7) x

#print axioms abs_sin_nat_mul_le_linear
#print axioms phaseSeven_q_high_sharp
end NormalizedQuarticGap
