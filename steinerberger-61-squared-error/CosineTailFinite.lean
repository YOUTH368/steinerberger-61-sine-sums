/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option warningAsError true
noncomputable section
open Real MeasureTheory

namespace SineSquareTail

def wave (m : ℤ) (x : ℝ) : ℝ := cos (x * ((m : ℝ) * (2*π)))

theorem wave_continuous (m : ℤ) : Continuous (wave m) := by
  unfold wave
  fun_prop

theorem integral_wave (m : ℤ) :
    (∫ x in (0:ℝ)..1, wave m x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [wave]
  · have hc : (m : ℝ) * (2*π) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hm) (by positivity)
    unfold wave
    rw [if_neg hm, intervalIntegral.integral_comp_mul_right Real.cos hc]
    have hs : sin ((m : ℝ)*(2*π)) = 0 := by
      convert sin_int_mul_pi (m*2) using 2
      push_cast
      ring
    simp [integral_cos, hs]

theorem integral_wave_mul_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0:ℝ)..1, wave a x * wave b x) = if a = b then 1/2 else 0 := by
  have hfun : (fun x => wave a x * wave b x) =
      fun x => (wave (a+b) x + wave (a-b) x) / 2 := by
    funext x
    unfold wave
    push_cast
    rw [show x * ((↑a + ↑b) * (2 * π)) = x * (↑a * (2 * π)) + x * (↑b * (2 * π)) by ring,
      show x * ((↑a - ↑b) * (2 * π)) = x * (↑a * (2 * π)) - x * (↑b * (2 * π)) by ring,
      cos_add, cos_sub]
    ring
  rw [hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_add ((wave_continuous _).intervalIntegrable _ _)
      ((wave_continuous _).intervalIntegrable _ _), integral_wave, integral_wave]
  have hab : a+b ≠ 0 := by omega
  by_cases he : a = b
  · simp [he, hb.ne']
  · simp [hab, he, sub_ne_zero.mpr he]

def partialCosTail (a n N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc n N, wave (↑(a*k)) x / (k : ℝ)

/-- Exact finite-tail integral, for arbitrary positive dilations and cutoffs.
The implementation keeps the zero contribution from nonresonant pairs explicit. -/
theorem integral_partialCosTail_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n N M : ℕ) :
    (∫ x in (0:ℝ)..1, partialCosTail a n N x * partialCosTail b n M x) =
      ∑ k ∈ Finset.Ioc n N, ∑ j ∈ Finset.Ioc n M,
        if a*k = b*j then 1/(2*(k:ℝ)*(j:ℝ)) else 0 := by
  unfold partialCosTail
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hk₀ : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1
      have hj₀ : 0 < j := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hj).1
      have e : (fun x => wave (↑(a*k)) x / (k : ℝ) * (wave (↑(b*j)) x / (j : ℝ))) =
          fun x => (wave (↑(a*k)) x * wave (↑(b*j)) x) / ((k:ℝ)*(j:ℝ)) := by
        funext x
        exact div_mul_div_comm _ _ _ _
      rw [e, intervalIntegral.integral_div, integral_wave_mul_of_pos]
      · simp only [Int.natCast_inj]
        split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring
      · exact_mod_cast Nat.mul_pos ha hk₀
      · exact_mod_cast Nat.mul_pos hb hj₀
    · intro j _
      exact (((wave_continuous _).div_const _).mul
        ((wave_continuous _).div_const _)).intervalIntegrable _ _
  · intro k _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => ((wave_continuous _).div_const _).mul
      ((wave_continuous _).div_const _)

#print axioms integral_partialCosTail_mul
end SineSquareTail
