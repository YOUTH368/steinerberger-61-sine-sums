/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import Oscillation
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

def correctionWeight (z : ℕ × ℕ) : ℝ :=
  coeff z.1 * coeff z.2 * ((reducedH z:ℝ)^2/(2*(reducedA z:ℝ)*(reducedB z:ℝ)))

private theorem coeff_pos (j : ℕ) : 0 < coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp := Real.pi_pos
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem reduced_pos (z : ℕ × ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
  unfold reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg,
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg⟩

private theorem reducedH_pos (z : ℕ × ℕ) : 0 < reducedH z :=
  lt_min (reduced_pos z).1 (reduced_pos z).2

private theorem correctionWeight_nonneg (z : ℕ × ℕ) : 0 ≤ correctionWeight z := by
  unfold correctionWeight
  exact mul_nonneg (mul_nonneg (coeff_pos _).le (coeff_pos _).le) (div_nonneg (sq_nonneg _) (by positivity))

theorem correctionWeight_summable : Summable correctionWeight := by
  have hc := coeff_hasSum.summable.mul_of_nonneg coeff_hasSum.summable
    (fun j => (coeff_pos j).le) (fun j => (coeff_pos j).le)
  apply (hc.mul_right (1/2)).of_nonneg_of_le correctionWeight_nonneg
  intro z
  have ha : (0:ℝ) < reducedA z := by exact_mod_cast (reduced_pos z).1
  have hb : (0:ℝ) < reducedB z := by exact_mod_cast (reduced_pos z).2
  have hha : (reducedH z:ℝ) ≤ reducedA z := by
    unfold reducedH
    exact_mod_cast min_le_left (reducedA z) (reducedB z)
  have hhb : (reducedH z:ℝ) ≤ reducedB z := by
    unfold reducedH
    exact_mod_cast min_le_right (reducedA z) (reducedB z)
  have hprod : (reducedH z:ℝ)^2 ≤ (reducedA z:ℝ)*(reducedB z:ℝ) := by
    rw [pow_two]
    exact mul_le_mul hha hhb (Nat.cast_nonneg _) ha.le
  have hdiv : (reducedH z:ℝ)^2/(2*(reducedA z:ℝ)*(reducedB z:ℝ)) ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).2
    nlinarith
  unfold correctionWeight
  exact mul_le_mul_of_nonneg_left hdiv (mul_nonneg (coeff_pos _).le (coeff_pos _).le)

theorem actual_oscillation_eq (n : ℕ) :
    centeredSquareOscillation n = SineSquareOscillation.coefficient correctionWeight reducedH n := by
  unfold centeredSquareOscillation SineSquareOscillation.coefficient
  apply tsum_congr
  intro z
  unfold correctionWeight SineSquareOscillation.centeredFraction
  ring

theorem actual_oscillation_no_limit :
    ¬ ∃ L : ℝ, Tendsto centeredSquareOscillation atTop (𝓝 L) := by
  have he : ∃ z, 1 < reducedH z ∧ 0 < correctionWeight z := by
    refine ⟨(1,2), by decide, ?_⟩
    have hz : (0:ℝ) < reducedH (1,2) := by exact_mod_cast reducedH_pos (1,2)
    have ha : (0:ℝ) < reducedA (1,2) := by exact_mod_cast (reduced_pos (1,2)).1
    have hb : (0:ℝ) < reducedB (1,2) := by exact_mod_cast (reduced_pos (1,2)).2
    unfold correctionWeight
    exact mul_pos (mul_pos (coeff_pos _) (coeff_pos _)) (by positivity)
  have hh := SineSquareOscillation.coefficient_no_limit correctionWeight reducedH
    correctionWeight_summable correctionWeight_nonneg reducedH_pos he
  have hfun : centeredSquareOscillation = SineSquareOscillation.coefficient correctionWeight reducedH :=
    funext actual_oscillation_eq
  simpa only [hfun] using hh

/-- Scaled error after subtraction of the leading actual L² term. -/
def actualSecondResidual (n : ℕ) : ℝ :=
  (n:ℝ)^2*((∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) - centeredSquareConstant/(n:ℝ))

theorem actual_second_residual_bound (n : ℕ) (hn : 0 < n) :
    |actualSecondResidual n-centeredSquareOscillation n| ≤ centeredSquareRemainderConstant/(n:ℝ) := by
  have h := centeredSquare_second_order_error n hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have he : actualSecondResidual n-centeredSquareOscillation n =
      (n:ℝ)^2*((∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) -
         (centeredSquareConstant/(n:ℝ)+centeredSquareOscillation n/(n:ℝ)^2)) := by
    unfold actualSecondResidual
    field_simp [hnR.ne']
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (n:ℝ)^2*(centeredSquareRemainderConstant/(n:ℝ)^3) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp [hnR.ne']

theorem actual_second_residual_no_limit :
    ¬ ∃ L : ℝ, Tendsto actualSecondResidual atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  have ht : Tendsto (fun n : ℕ => centeredSquareRemainderConstant/(n:ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul centeredSquareRemainderConstant
  have hdiff : Tendsto (fun n : ℕ => actualSecondResidual n-centeredSquareOscillation n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact actual_second_residual_bound n hn
  have hnew := hL.sub hdiff
  have hfun : (fun n : ℕ => actualSecondResidual n-(actualSecondResidual n-centeredSquareOscillation n))
      = centeredSquareOscillation := by funext n; ring
  rw [hfun, sub_zero] at hnew
  exact actual_oscillation_no_limit ⟨L,hnew⟩

#print axioms correctionWeight_summable
#print axioms actual_oscillation_no_limit
#print axioms actual_second_residual_bound
#print axioms actual_second_residual_no_limit
end SineSquareTail
