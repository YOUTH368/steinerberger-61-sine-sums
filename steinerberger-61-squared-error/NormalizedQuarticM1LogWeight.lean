/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticWeightMassExact
import NormalizedQuarticFullWeight
import QuarticNormalizedWeightLog
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance

theorem logSqIntegral_exact :
    (∫ x in Ioi (2:ℝ), Real.log x/x^2) = (Real.log 2+1)/2 := by
  let f (x:ℝ) := -(Real.log x+1)/x
  have hD : ∀ x∈Ici (2:ℝ), HasDerivAt f (Real.log x/x^2) x := by
    intro x hx
    have hx' : 0<x := by linarith [show 2≤x from hx]
    have h := (((Real.hasDerivAt_log hx'.ne').add_const 1).neg.div (hasDerivAt_id x) hx'.ne')
    have he : (-x⁻¹*x-(-(Real.log x+1))*1)/x^2=Real.log x/x^2 := by
      field_simp
      ring
    change HasDerivAt f ((-x⁻¹*x-(-(Real.log x+1))*1)/x^2) x at h
    rw [he] at h
    exact h
  have hN : ∀ x∈Ioi (2:ℝ), 0≤Real.log x/x^2 := by
    intro x hx
    exact div_nonneg (Real.log_nonneg (by linarith [show 2<x from hx])) (sq_nonneg _)
  have hlog : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ=>1/x) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have htt := (hlog.add hinv).neg
  have ht : Tendsto f atTop (𝓝 0) := by
    convert htt using 1
    · funext x
      dsimp [f]
      ring
    · simp
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hD hN ht
  refine h.trans ?_
  unfold f
  ring

theorem logSqIntegral_integrable :
    IntegrableOn (fun x : ℝ=>Real.log x/x^2) (Ioi 2) := by
  let f (x:ℝ) := -(Real.log x+1)/x
  have hD : ∀ x∈Ici (2:ℝ), HasDerivAt f (Real.log x/x^2) x := by
    intro x hx
    have hx' : 0<x := by linarith [show 2≤x from hx]
    have h := (((Real.hasDerivAt_log hx'.ne').add_const 1).neg.div (hasDerivAt_id x) hx'.ne')
    have he : (-x⁻¹*x-(-(Real.log x+1))*1)/x^2=Real.log x/x^2 := by
      field_simp
      ring
    change HasDerivAt f ((-x⁻¹*x-(-(Real.log x+1))*1)/x^2) x at h
    rw [he] at h
    exact h
  have hN : ∀ x∈Ioi (2:ℝ), 0≤Real.log x/x^2 := by
    intro x hx
    exact div_nonneg (Real.log_nonneg (by linarith [show 2<x from hx])) (sq_nonneg _)
  have hlog : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ=>1/x) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have htt := (hlog.add hinv).neg
  have ht : Tendsto f atTop (𝓝 0) := by
    convert htt using 1
    · funext x
      dsimp [f]
      ring
    · simp
  exact integrableOn_Ioi_deriv_of_nonneg' hD hN ht

theorem logSqTerm_tsum_sharp :
    (∑' k : ℕ, logSqTerm k) ≤ Real.log 2/4+(Real.log 2+1)/2 := by
  have hA : AntitoneOn (fun x : ℝ=>Real.log x/x^2) (Ici (2:ℝ)) := by
    have hE : Real.exp ((2:ℝ)⁻¹) ≤ 2 := by
      have hSq : Real.exp (1/2:ℝ)^2=Real.exp 1 := by
        rw [←Real.exp_nat_mul]
        norm_num
      rw [show ((2:ℝ)⁻¹)=1/2 by norm_num]
      nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2:ℝ)]
    have h := (Real.log_div_self_rpow_antitoneOn (a:=2) (by norm_num)).mono
      (fun x (hx : x∈Ici (2:ℝ))=>show x∈Ici (Real.exp ((2:ℝ)⁻¹)) from hE.trans hx)
    simpa only [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast] using h
  have hn : ∀ x∈Ioi (2:ℝ), 0≤Real.log x/x^2 := by
    intro x hx
    exact div_nonneg (Real.log_nonneg (by linarith [show 2<x from hx])) (sq_nonneg _)
  have ht := AntitoneOn.tsum_comp_add_le_integral (f:=fun x : ℝ=>Real.log x/x^2) 2
    (by simpa only [Nat.cast_ofNat] using hA)
    (by simpa only [Nat.cast_ofNat] using logSqIntegral_integrable)
    (by simpa only [Nat.cast_ofNat] using hn)
  have hs : ∑' k : ℕ, logSqTerm k =
      Real.log 2/4+∑' k : ℕ,logSqTerm (k+3) := by
    rw [←logSqTerm_summable.sum_add_tsum_nat_add 3]
    norm_num [Finset.sum_range_succ,logSqTerm]
  rw [hs]
  apply add_le_add_right
  rw [←logSqIntegral_exact]
  simpa only [logSqTerm,show ∀ k : ℕ,k+2+1=k+3 from fun k=>by omega,Nat.cast_ofNat] using ht

theorem fullResWeight_one_formula (k : ℕ) (hk : 0<k) :
    fullResWeight 1 k=2/(4*(k:ℝ)^2-1) := by
  unfold fullResWeight
  rw [if_neg hk.ne',qWeight_positive_label 1 k (by decide) hk,qWeightMass_one_exact]
  norm_num only [Nat.cast_one,one_pow,mul_one]
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hd : 4*(k:ℝ)^2-1≠0 := by nlinarith
  field_simp [hd,Real.pi_ne_zero]
  norm_num

theorem fullResWeight_one_log_le (k : ℕ) :
    fullResWeight 1 (k+1)*Real.log ((k+1:ℕ):ℝ)≤(8/15:ℝ)*logSqTerm (k+1) := by
  by_cases hk:k=0
  · simp [hk,logSqTerm]
  · have hkR : (2:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (show 2≤k+1 by omega)
    let x := ((k+1:ℕ):ℝ)
    have hx2 : 4≤x^2 := by nlinarith
    have hN : 0≤Real.log x := Real.log_nonneg (by linarith)
    rw [fullResWeight_one_formula _ (by omega)]
    change 2/(4*x^2-1)*Real.log x ≤ (8/15)*(Real.log x/x^2)
    have h0 : 2/(4*x^2-1) ≤ (8/15:ℝ)/x^2 := by
      apply (div_le_div_iff₀ (by linarith : 0<4*x^2-1) (by linarith : 0<x^2)).2
      linarith
    calc
      _≤ ((8/15)/x^2)*Real.log x := mul_le_mul_of_nonneg_right h0 hN
      _=_ := by ring

theorem fullResWeight_one_log_summable :
    Summable (fun k : ℕ=>fullResWeight 1 (k+1)*Real.log ((k+1:ℕ):ℝ)) := by
  apply (((summable_nat_add_iff 1).2 logSqTerm_summable).mul_left (8/15:ℝ)).of_nonneg_of_le
  · intro k
    exact mul_nonneg (fullResWeight_nonneg 1 _ (by decide)) (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
  · exact fullResWeight_one_log_le

theorem fullResWeight_one_log_sum_lt :
    (∑' k : ℕ,fullResWeight 1 (k+1)*Real.log ((k+1:ℕ):ℝ)) < 11/20 := by
  have h := fullResWeight_one_log_summable.tsum_le_tsum fullResWeight_one_log_le
    (((summable_nat_add_iff 1).2 logSqTerm_summable).mul_left (8/15:ℝ))
  rw [tsum_mul_left] at h
  have ht : (∑' k : ℕ,logSqTerm (k+1)) = ∑' k : ℕ,logSqTerm k := by
    rw [←logSqTerm_summable.sum_add_tsum_nat_add 1]
    simp [logSqTerm]
  rw [ht] at h
  have hp := mul_le_mul_of_nonneg_left logSqTerm_tsum_sharp (by norm_num : (0:ℝ)≤8/15)
  have hlog : Real.log 2<7/10 := Real.log_two_lt_d9.trans (by norm_num)
  linarith

#print axioms logSqIntegral_exact
#print axioms logSqTerm_tsum_sharp
#print axioms fullResWeight_one_log_sum_lt
end NormalizedQuarticGap
