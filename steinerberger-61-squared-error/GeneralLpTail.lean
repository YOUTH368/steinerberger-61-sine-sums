/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

/-- Finite Fourier-mode prefix of the actual centered error. -/
def centeredErrorPrefix (n M : ℕ) (x : ℝ) : ℝ :=
  -(4/Real.pi)*∑ m ∈ Finset.range M, sineWeight m * cosTailError n (((m:ℝ)+1)*x)

private theorem sineWeight_prefix_sum (M : ℕ) :
    (∑ m ∈ Finset.range M, sineWeight m) = 1/2 - 1/(2*(2*(M:ℝ)+1)) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ,ih,sineWeight]
    push_cast
    have hm : (0:ℝ) ≤ M := by positivity
    have h1 : 0 < 2*(M:ℝ)+1 := by positivity
    have h2 : 0 < 2*((M:ℝ)+1)+1 := by positivity
    have h3 : 0 < 4*((M:ℝ)+1)^2-1 := by nlinarith
    field_simp
    ring

theorem sineWeight_tsum_tail (M : ℕ) :
    (∑' m : ℕ, sineWeight (m+M)) = 1/(2*(2*(M:ℝ)+1)) := by
  have h := summable_sineWeight.sum_add_tsum_nat_add M
  rw [sineWeight_prefix_sum,tsum_sineWeight_eq_half] at h
  linarith

/-- Exact a.e. expression for the centered error beyond its first M Fourier modes. -/
theorem ae_centered_error_minus_prefix (n M : ℕ) (hn : 0 < n) :
    (fun x => centeredSine n x - rateLimit x - centeredErrorPrefix n M x) =ᵐ[unitLebesgue]
      fun x => -(4/Real.pi)*∑' m : ℕ,
        sineWeight (m+M) * cosTailError n ((((m+M:ℕ):ℝ)+1)*x) := by
  filter_upwards [ae_centeredSine_error_eq_tail_series n hn,a_e_positive_gaps,a_e_summable_divisorLog]
    with x hx hg hd
  have hH := summable_weightedHarmonic n hn x
  have hL := summable_logSin_of_divisor x hg hd
  have he (m : ℕ) : sineWeight m * cosTailError n (((m:ℝ)+1)*x) =
      weightedHarmonic n x m + sineWeight m * Real.log (2*|Real.sin (Real.pi*((m:ℝ)+1)*x)|) := by
    unfold weightedHarmonic cosTailError
    rw [mul_add,show Real.pi*(((m:ℝ)+1)*x)=Real.pi*((m:ℝ)+1)*x by ring]
  have hs : Summable (fun m : ℕ => sineWeight m * cosTailError n (((m:ℝ)+1)*x)) := by
    simp_rw [he]
    exact hH.add hL
  have hsum := hs.sum_add_tsum_nat_add M
  rw [hx,centeredErrorPrefix,← hsum]
  ring

/-- Uniform Lp truncation transfer, now retaining only the tail of the a_m coefficient mass. -/
theorem centered_error_prefix_tail_eLpNorm_of_cosTail {q : ℝ≥0∞} (hq : 1 ≤ q)
    (n M : ℕ) (hn : 0 < n) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hb : ∀ m : ℕ, eLpNorm (fun x : ℝ => cosTailError n (((m:ℝ)+1)*x)) q unitLebesgue ≤ B) :
    eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x - centeredErrorPrefix n M x) q unitLebesgue ≤
      ENNReal.ofReal (2/(Real.pi*(2*(M:ℝ)+1))) * B := by
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  let a : ℕ → ℝ := fun m => sineWeight (m+M)
  let f (m : ℕ) : ℝ → ℝ := fun x => a m * cosTailError n ((((m+M:ℕ):ℝ)+1)*x)
  have hC (m : ℕ) : eLpNorm (f m) q unitLebesgue ≤ ENNReal.ofReal (a m)*B := by
    change eLpNorm (a m • (fun x : ℝ => cosTailError n ((((m+M:ℕ):ℝ)+1)*x))) q unitLebesgue ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (sineWeight_nonneg (m+M))]
    exact mul_le_mul_right (hb (m+M)) _
  have hf (m : ℕ) : MemLp (f m) q unitLebesgue := by
    refine ⟨?_, ?_⟩
    · apply Measurable.aestronglyMeasurable
      unfold f cosTailError Stein61.cosHarmonic
      fun_prop
    · exact (hC m).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top)
  let F (m : ℕ) : Lp ℝ q unitLebesgue := (hf m).toLp (f m)
  have hsum : (∑' m : ℕ, ‖F m‖ₑ) ≤ ENNReal.ofReal (1/(2*(2*(M:ℝ)+1)))*B := by
    calc
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (a m)*B := by
        apply ENNReal.tsum_le_tsum
        intro m
        simpa only [F,Lp.enorm_toLp] using hC m
      _ = _ := by
        rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun m => sineWeight_nonneg (m+M))
          ((summable_nat_add_iff M).2 summable_sineWeight),sineWeight_tsum_tail]
  have hfin : (∑' m : ℕ, ‖F m‖ₑ) ≠ ∞ :=
    (hsum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB.lt_top)).ne
  have hsum_ae : ⇑(∑' m, F m) =ᵐ[unitLebesgue] fun x => ∑' m, f m x := by
    apply (Lp.coeFn_tsum hfin).trans
    have h : ∀ᵐ x ∂unitLebesgue, ∀ m, F m x = f m x :=
      ae_all_iff.2 fun m => MemLp.coeFn_toLp (hf m)
    filter_upwards [h] with x hx
    exact tsum_congr hx
  have he : (fun x : ℝ => centeredSine n x - rateLimit x - centeredErrorPrefix n M x) =ᵐ[unitLebesgue]
      (-(4/Real.pi)) • ⇑(∑' m, F m) := by
    filter_upwards [ae_centered_error_minus_prefix n M hn,hsum_ae] with x h hx
    rw [h]
    change _ = -(4/Real.pi) * _
    rw [hx]
  rw [eLpNorm_congr_ae he,eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,
    abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 4/Real.pi by positivity),← Lp.enorm_def]
  calc
    _ ≤ ENNReal.ofReal (4/Real.pi) * (ENNReal.ofReal (1/(2*(2*(M:ℝ)+1)))*B) :=
      mul_le_mul_right (enorm_tsum_le_tsum_enorm.trans hsum) _
    _ = _ := by
      have hcoeff : (4/Real.pi)*(1/(2*(2*(M:ℝ)+1))) = 2/(Real.pi*(2*(M:ℝ)+1)) := by
        field_simp [Real.pi_ne_zero,show (2*(M:ℝ)+1)≠0 by positivity]
        norm_num
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4/Real.pi),hcoeff]

def scalarTailMassConst (p : ℝ) : ℝ :=
  4*(logSinRateConst+2*p)^p+2/(p-1)

theorem scalarTailLp_bound (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) (m : ℕ) :
    eLpNorm (fun x : ℝ => cosTailError n (((m:ℝ)+1)*x)) (ENNReal.ofReal p) unitLebesgue ≤
      (ENNReal.ofReal (scalarTailMassConst p/(n:ℝ)))^(1/p) := by
  have hp0 : 0 < p := by linarith
  rw [cosTailError_dilate_eLpNorm n hn p hp0 m]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply ENNReal.ofReal_le_ofReal
  have h := cosErrorPower_p_moment_unit_upper n hn p hp
  apply h.trans_eq
  unfold scalarTailMassConst
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  field_simp [hnR.ne',show p-1≠0 by linarith]
  ring

theorem centered_error_prefix_tail_eLpNorm (n M : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) :
    eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x - centeredErrorPrefix n M x)
      (ENNReal.ofReal p) unitLebesgue ≤
      ENNReal.ofReal (2/(Real.pi*(2*(M:ℝ)+1))) * (ENNReal.ofReal (scalarTailMassConst p/(n:ℝ)))^(1/p) := by
  have hq : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  apply centered_error_prefix_tail_eLpNorm_of_cosTail hq n M (by omega)
  · exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top).ne
  · exact scalarTailLp_bound n hn p hp

theorem centered_error_prefix_tail_scaled (n M : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p) :
    (ENNReal.ofReal (n:ℝ))^(1/p) *
      eLpNorm (fun x : ℝ => centeredSine n x - rateLimit x - centeredErrorPrefix n M x)
        (ENNReal.ofReal p) unitLebesgue ≤
      ENNReal.ofReal (2/(Real.pi*(2*(M:ℝ)+1)))*(ENNReal.ofReal (scalarTailMassConst p))^(1/p) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hscale := mul_le_mul_right (centered_error_prefix_tail_eLpNorm n M hn p hp)
    ((ENNReal.ofReal (n:ℝ))^(1/p))
  refine hscale.trans_eq ?_
  rw [← mul_assoc,mul_comm ((ENNReal.ofReal (n:ℝ))^(1/p)) _,mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_div_of_pos hnR,
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hnR).ne' ENNReal.ofReal_ne_top]

#print axioms sineWeight_tsum_tail
#print axioms ae_centered_error_minus_prefix
#print axioms centered_error_prefix_tail_scaled
end SineSquareTail
