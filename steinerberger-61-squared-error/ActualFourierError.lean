/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import ShiftedCovarianceWrapper

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

private theorem mixed_inner_summable (F G : ℕ → UnitL2)
    (hF : Summable fun i => ‖F i‖) (hG : Summable fun i => ‖G i‖) :
    Summable (fun z : ℕ × ℕ => ⟪F z.1,G z.2⟫_ℝ) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_inner_le_norm (F z.1) (G z.2))
    (hF.mul_of_nonneg hG (fun _ => norm_nonneg _) fun _ => norm_nonneg _)

private theorem mixed_inner_tsum (F G : ℕ → UnitL2)
    (hF : Summable fun i => ‖F i‖) (hG : Summable fun i => ‖G i‖) :
    ⟪∑' m,F m,∑' m,G m⟫_ℝ = ∑' z : ℕ × ℕ,⟪F z.1,G z.2⟫_ℝ := by
  have hsf := (Summable.of_norm hF).hasSum
  have hsg := (Summable.of_norm hG).hasSum
  have hs := (mixed_inner_summable F G hF hG).hasSum
  have hr (m : ℕ) : HasSum (fun j => ⟪F m,G j⟫_ℝ) ⟪F m,∑' i,G i⟫_ℝ :=
    (innerSL ℝ (F m)).hasSum hsg
  have hl : HasSum (fun j => ⟪F j,∑' i,G i⟫_ℝ) ⟪∑' i,F i,∑' i,G i⟫_ℝ :=
    (innerSLFlip ℝ (∑' i,G i)).hasSum hsf
  exact hl.unique (hs.prod_fiberwise hr)

private theorem waveMul_summable_norm (n : ℕ) (h : ℤ) :
    Summable fun j => ‖waveMulCLM h (centeredTermL2 n j)‖ := by
  apply ((centeredTermL2_summable_norm n).mul_left ‖waveMulCLM h‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => (waveMulCLM h).le_opNorm _)

theorem centeredMoment_fourier_eq_sum (n : ℕ) (hn : 0 < n) (h : ℤ) :
    (∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2 * wave h x) =
      ∑' z : ℕ × ℕ, ⟪centeredTermL2 n z.1,waveMulCLM h (centeredTermL2 n z.2)⟫_ℝ := by
  let F : UnitL2 := ∑' m, centeredTermL2 n m
  have hg : (∑' m, waveMulCLM h (centeredTermL2 n m)) = waveMulCLM h F :=
    ((waveMulCLM h).hasSum (Summable.of_norm (centeredTermL2_summable_norm n)).hasSum).tsum_eq
  rw [← mixed_inner_tsum _ _ (centeredTermL2_summable_norm n) (waveMul_summable_norm n h), hg]
  change _ = ⟪F,waveMulCLM h F⟫_ℝ
  rw [inner_waveMulCLM, intervalIntegral.integral_of_le zero_le_one]
  change (∫ x, (centeredSine n x-rateLimit x)^2 * wave h x ∂unitMeasure) = _
  apply integral_congr_ae
  filter_upwards [ae_centeredError_eq_weighted_cosineTail n hn] with x hx
  rw [hx]
  simp [pow_two,F]

def pairFourierLimit (h : ℤ) (z : ℕ × ℕ) : ℝ :=
  if (Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) : ℤ) ∣ h then
    (Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) : ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1)) else 0

def centeredSquareFourierTarget (h : ℤ) : ℝ :=
  ∑' z : ℕ × ℕ, coeff z.1 * coeff z.2 * pairFourierLimit h z

private theorem coeff_nonneg_for_fourier (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hp := Real.pi_pos
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem centered_coeff_fourier (j : ℕ) : (4/Real.pi)*sineWeight j = coeff j := by
  unfold sineWeight coeff
  rw [div_mul_div_comm]
  norm_num

private theorem pairFourierLimit_bound (h : ℤ) (z : ℕ × ℕ) :
    |pairFourierLimit h z| ≤ 1/2 := by
  unfold pairFourierLimit
  split
  · rw [abs_of_nonneg (by positivity)]
    have hg : (Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) : ℝ) ≤ (z.1:ℝ)+1 := by
      have he : Int.gcd (z.1+1:ℕ) (z.2+1:ℕ) = Nat.gcd (z.1+1) (z.2+1) := Int.gcd_natCast_natCast (z.1+1) (z.2+1)
      rw [he]
      exact_mod_cast Nat.gcd_le_left (z.2+1) (Nat.succ_pos z.1)
    have hm : 0 < max ((z.1:ℝ)+1) ((z.2:ℝ)+1) := lt_of_lt_of_le (by positivity) (le_max_left ..)
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hm) (by norm_num : (0:ℝ)<2)).2
    linarith [hg.trans (le_max_left _ ((z.2:ℝ)+1))]
  · norm_num

theorem centeredSquare_fourier_error (n : ℕ) (hn : 0 < n) (h : ℤ) (hh : 2*|h| ≤ (n:ℤ)) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2 * wave h x) -
      centeredSquareFourierTarget h| ≤ (16+12*|(h:ℝ)|)/(Real.pi^2*(n:ℝ)) := by
  let e (z : ℕ × ℕ) :=
    (n:ℝ)*(∫ x, cosineTail (z.1+1) n x * cosineTail (z.2+1) n x * wave h x ∂unitMeasure)
      - pairFourierLimit h z
  have he (z : ℕ × ℕ) : |e z| ≤ (4+3*|(h:ℝ)|)/(n:ℝ) := by
    have hv := integral_cosineTail_mul_wave_error (z.1+1) (z.2+1) n (Nat.succ_pos _) (Nat.succ_pos _) hn h hh
    simpa only [e,pairFourierLimit,Nat.cast_add,Nat.cast_one] using hv
  have hc := (weighted_error_bound coeff _ (1/2) coeff_hasSum.summable coeff_nonneg_for_fourier (pairFourierLimit_bound h)).1
  have hm := (mixed_inner_summable _ _ (centeredTermL2_summable_norm n) (waveMul_summable_norm n h)).mul_left (n:ℝ)
  rw [centeredMoment_fourier_eq_sum n hn h, ← tsum_mul_left, centeredSquareFourierTarget, ← Summable.tsum_sub hm hc]
  have hnum (z : ℕ × ℕ) :
      (n:ℝ)*⟪centeredTermL2 n z.1,waveMulCLM h (centeredTermL2 n z.2)⟫_ℝ -
        coeff z.1*coeff z.2*pairFourierLimit h z = coeff z.1*coeff z.2*e z := by
    unfold centeredTermL2
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      centered_coeff_fourier, centered_coeff_fourier, inner_waveMulCLM]
    dsimp only [e]
    ring
  simp_rw [hnum]
  have hb := (weighted_error_bound coeff e ((4+3*|(h:ℝ)|)/(n:ℝ))
    coeff_hasSum.summable coeff_nonneg_for_fourier he).2
  calc
    _ ≤ (2/Real.pi)^2*((4+3*|(h:ℝ)|)/(n:ℝ)) := by simpa only [coeff_hasSum.tsum_eq] using hb
    _ = _ := by
      have hnR : (0:ℝ)<n := by exact_mod_cast hn
      field_simp [Real.pi_pos.ne', hnR.ne']
      ring

#print axioms centeredMoment_fourier_eq_sum
#print axioms centeredSquare_fourier_error
end SineSquareTail
