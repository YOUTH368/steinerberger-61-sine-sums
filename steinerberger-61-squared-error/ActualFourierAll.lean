/- SPDX-License-Identifier: MIT -/
import ActualFourierError
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

private theorem coeff_nonneg_all (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hp := Real.pi_pos
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem pairLimit_bound_all (h : ℤ) (z : ℕ × ℕ) :
    |pairFourierLimit h z| ≤ 1/2 := by
  unfold pairFourierLimit
  split
  · rw [abs_of_nonneg (by positivity)]
    have hg : (Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) : ℝ) ≤ (z.1:ℝ)+1 := by
      have he : Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) = Nat.gcd (z.1+1) (z.2+1) :=
        Int.gcd_natCast_natCast (z.1+1) (z.2+1)
      rw [he]
      exact_mod_cast Nat.gcd_le_left (z.2+1) (Nat.succ_pos z.1)
    have hm : 0 < max ((z.1:ℝ)+1) ((z.2:ℝ)+1) := lt_of_lt_of_le (by positivity) (le_max_left ..)
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hm) (by norm_num : (0:ℝ)<2)).2
    linarith [hg.trans (le_max_left _ ((z.2:ℝ)+1))]
  · norm_num

theorem centeredFourierTarget_abs_le (h : ℤ) :
    |centeredSquareFourierTarget h| ≤ 2/Real.pi^2 := by
  have hb := (weighted_error_bound coeff (pairFourierLimit h) (1/2)
    coeff_hasSum.summable coeff_nonneg_all (pairLimit_bound_all h)).2
  unfold centeredSquareFourierTarget
  have hπ := Real.pi_pos.ne'
  calc
    _ ≤ (2/Real.pi)^2*(1/2) := by simpa only [coeff_hasSum.tsum_eq] using hb
    _ = _ := by field_simp

theorem centeredSquareConstant_abs_le :
    |centeredSquareConstant| ≤ 2/Real.pi^2 := by
  have hp (z : ℕ × ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
    unfold reducedA reducedB
    have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
    exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos z.1)) hg,
      Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos z.2)) hg⟩
  have hb (z : ℕ × ℕ) :
      |(reducedH z:ℝ)/(2*(reducedA z:ℝ)*(reducedB z:ℝ))| ≤ 1/2 := by
    have ha : (0:ℝ) < reducedA z := by exact_mod_cast (hp z).1
    have hb : (1:ℝ) ≤ reducedB z := by exact_mod_cast (hp z).2
    have hb0 : (0:ℝ) < reducedB z := by linarith
    have hh : (reducedH z:ℝ) ≤ (reducedA z:ℝ) := by
      unfold reducedH
      exact_mod_cast min_le_left (reducedA z) (reducedB z)
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).2
    linarith [hh.trans (le_mul_of_one_le_right ha.le hb)]
  have h := (weighted_error_bound coeff _ (1/2)
      coeff_hasSum.summable coeff_nonneg_all hb).2
  unfold centeredSquareConstant
  calc
    _ ≤ (2/Real.pi)^2*(1/2) := by simpa only [coeff_hasSum.tsum_eq] using h
    _ = _ := by have hp := Real.pi_pos.ne'; field_simp

theorem centeredSquare_mass_bound (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) ≤ 4/Real.pi^2 := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := le_abs_self ((n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) - centeredSquareConstant)
  have hb := he.trans (centeredSquare_finite_error n hn)
  have hc := (le_abs_self centeredSquareConstant).trans centeredSquareConstant_abs_le
  have hsmall : 2/(Real.pi^2*(n:ℝ)) ≤ 2/Real.pi^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact le_mul_of_one_le_right (by positivity) hnR
  calc
    _ = ((n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) - centeredSquareConstant) + centeredSquareConstant := by ring
    _ ≤ 2/Real.pi^2 + 2/Real.pi^2 := add_le_add (hb.trans hsmall) hc
    _ = _ := by ring

private theorem waveMulCLM_norm_apply (h : ℤ) (F : UnitL2) :
    ‖waveMulCLM h F‖ ≤ ‖F‖ := by
  change ‖waveMul h F‖ ≤ ‖F‖
  calc
    _ ≤ 1 * ‖F‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      change ∀ᵐ x ∂unitMeasure, ‖waveMul h F x‖ ≤ 1 * ‖F x‖
      filter_upwards [waveMul_ae h F] with x hx
      rw [hx,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [wave, Real.norm_eq_abs] using Real.abs_cos_le_one _) (norm_nonneg _)
    _ = _ := one_mul _

theorem centeredSquare_test_abs_le_mass (n : ℕ) (hn : 0 < n) (h : ℤ) :
    |∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2 * wave h x| ≤
      ∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2 := by
  let F : UnitL2 := ∑' m, centeredTermL2 n m
  have hI : (∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2 * wave h x) =
      ⟪F,waveMulCLM h F⟫_ℝ := by
    rw [inner_waveMulCLM, intervalIntegral.integral_of_le zero_le_one]
    change (∫ x, (centeredSine n x-rateLimit x)^2 * wave h x ∂unitMeasure) = _
    apply integral_congr_ae
    filter_upwards [ae_centeredError_eq_weighted_cosineTail n hn] with x hx
    rw [hx]
    simp [pow_two,F]
  have hM : (∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) = ‖F‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one]
    change (∫ x, (centeredSine n x-rateLimit x)^2 ∂unitMeasure) = _
    apply integral_congr_ae
    filter_upwards [ae_centeredError_eq_weighted_cosineTail n hn] with x hx
    rw [hx]
    simp [pow_two,F]
  rw [hI,hM,← Real.norm_eq_abs,pow_two]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (waveMulCLM_norm_apply h F) (norm_nonneg _))

theorem centeredSquare_fourier_error_all (n : ℕ) (hn : 0 < n) (h : ℤ) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2 * wave h x) -
      centeredSquareFourierTarget h| ≤ (16+12*|(h:ℝ)|)/(Real.pi^2*(n:ℝ)) := by
  by_cases hh : 2*|h| ≤ (n:ℤ)
  · exact centeredSquare_fourier_error n hn h hh
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hhR : (n:ℝ) < 2*|(h:ℝ)| := by exact_mod_cast lt_of_not_ge hh
    have hM : |(n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2 * wave h x)| ≤ 4/Real.pi^2 := by
      rw [abs_mul,abs_of_nonneg hnR.le]
      exact (mul_le_mul_of_nonneg_left (centeredSquare_test_abs_le_mass n hn h) hnR.le).trans
        (centeredSquare_mass_bound n hn)
    have hT := centeredFourierTarget_abs_le h
    calc
      _ ≤ |(n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2 * wave h x)| + |centeredSquareFourierTarget h| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le
          ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2 * wave h x)) 0 (centeredSquareFourierTarget h)
      _ ≤ 4/Real.pi^2+2/Real.pi^2 := add_le_add hM hT
      _ = 6/Real.pi^2 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hpi : 0 < Real.pi^2 := by positivity
        have hr : 6*(n:ℝ) ≤ 16+12*|(h:ℝ)| := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hr hpi.le]

#print axioms centeredFourierTarget_abs_le
#print axioms centeredSquareConstant_abs_le
#print axioms centeredSquare_mass_bound
#print axioms centeredSquare_test_abs_le_mass
#print axioms centeredSquare_fourier_error_all
end SineSquareTail
