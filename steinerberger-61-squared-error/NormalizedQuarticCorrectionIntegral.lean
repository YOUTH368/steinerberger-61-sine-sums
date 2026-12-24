/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCorrectionPolynomial
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter intervalIntegral Finset
namespace NormalizedQuarticGap
open SineSquareTail Stein61Rate

def correctionIntegrandPolynomial (z t:ℝ) : ℝ :=
    ∑ j∈Finset.range 31,((-1:ℝ)^j*z^(2*(j+1))/(Nat.factorial (2*(j+1)):ℝ))*t^(2*j+1)

theorem correctionIntegrandPolynomial_cont (z:ℝ) :
    Continuous (correctionIntegrandPolynomial z) := by
  unfold correctionIntegrandPolynomial
  fun_prop

theorem correctionIntegrandPolynomial_integral (z:ℝ) :
    (∫ t in (0:ℝ)..1, correctionIntegrandPolynomial z t)=correctionPolynomial z 31 := by
  unfold correctionPolynomial correctionIntegrandPolynomial
  rw [intervalIntegral.integral_finsetSum (fun j _=>
    (by fun_prop : Continuous (fun t:ℝ=>((-1:ℝ)^j*z^(2*(j+1))/(Nat.factorial (2*(j+1)):ℝ))*t^(2*j+1))).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul,integral_pow]
  have h : 0<2*j+1+1 := by omega
  simp only [one_pow,zero_pow (Nat.ne_of_gt h),sub_zero]
  push_cast
  ring

theorem correctionIntegrandPolynomial_mul (z t:ℝ) :
    t*correctionIntegrandPolynomial z t=
      1-(∑ j∈Finset.range 32,(-1:ℝ)^j*(z*t)^(2*j)/(Nat.factorial (2*j):ℝ)) := by
  unfold correctionIntegrandPolynomial
  rw [Finset.mul_sum]
  have hs : (∑ j∈Finset.range 32,(-1:ℝ)^j*(z*t)^(2*j)/(Nat.factorial (2*j):ℝ)) =
    (∑ x∈Finset.range 31,(-1:ℝ)^(x+1)*(z*t)^(2*(x+1))/(Nat.factorial (2*(x+1)):ℝ))+1 := by
    rw [show 32=31+1 by decide,Finset.sum_range_succ']
    norm_num only [Nat.mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  rw [hs]
  rw [show 1 - ((∑ x∈Finset.range 31,(-1:ℝ)^(x+1)*(z*t)^(2*(x+1))/(Nat.factorial (2*(x+1)):ℝ))+1)=
      -(∑ x∈Finset.range 31,(-1:ℝ)^(x+1)*(z*t)^(2*(x+1))/(Nat.factorial (2*(x+1)):ℝ)) by ring,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,pow_succ (-1:ℝ)]
  have he : t^(2*(j+1))=t^(2*j+1)*t := by
    rw [show 2*(j+1)=2*j+1+1 by omega,pow_succ]
  rw [he]
  ring

theorem correctionIntegrandPolynomial_error (z t:ℝ) (hz:0≤z) (hz16:z≤16)
    (ht:0<t) (ht1:t≤1) :
    |-rescaledCosDiff z t-correctionIntegrandPolynomial z t|≤2*cosTerm z 32 := by
  have hzt : 0≤z*t := mul_nonneg hz ht.le
  have hzt16 : z*t≤16 := (mul_le_of_le_one_right hz ht1).trans hz16
  have h := cosPolynomial_error (z*t) hzt hzt16
  have hm := correctionIntegrandPolynomial_mul z t
  rw [rescaledCosDiff_eq_quotient z t ht.ne',←neg_div,neg_sub]
  have he : (1-Real.cos (z*t))/t-correctionIntegrandPolynomial z t =
      ((∑ j∈Finset.range 32,(-1:ℝ)^j*(z*t)^(2*j)/(Nat.factorial (2*j):ℝ))-Real.cos (z*t))/t := by
    apply (eq_div_iff ht.ne').2
    calc
      _ = 1-Real.cos (z*t)-t*correctionIntegrandPolynomial z t := by field_simp
      _ = _ := by rw [hm]; ring
  rw [he,abs_div,abs_of_pos ht,abs_sub_comm]
  refine (div_le_div_of_nonneg_right h ht.le).trans ?_
  unfold cosTerm
  rw [mul_pow]
  have hp : t^(2*32)≤t := by
    calc
      _ = t^63*t := by rw [←pow_succ]
      _ ≤ 1*t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1) ht.le
      _ = _ := one_mul _
  apply (div_le_iff₀ ht).2
  have hden : 0<(Nat.factorial (2*32):ℝ) := by positivity
  calc
    _≤2*(z^(2*32)*t/(Nat.factorial (2*32):ℝ)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hden.le) (by norm_num)
    _=_ := by ring

theorem correctionPolynomial_error (z:ℝ) (hz:0≤z) (hz16:z≤16) :
    |profileCorrection z-correctionPolynomial z 31|≤2/10^12 := by
  rw [←correctionIntegrandPolynomial_integral,profileCorrection,←intervalIntegral.integral_neg]
  have hSub := intervalIntegral.integral_sub ((rescaledCosDiff_cont z).neg.intervalIntegrable (μ:=volume) 0 1)
    ((correctionIntegrandPolynomial_cont z).intervalIntegrable (μ:=volume) 0 1)
  simp only [Pi.neg_apply] at hSub
  rw [←hSub]
  have hI := (((rescaledCosDiff_cont z).neg).sub (correctionIntegrandPolynomial_cont z)).intervalIntegrable (μ:=volume) 0 1
  have hbound : ∀ t∈Ioc (0:ℝ) 1, |-rescaledCosDiff z t-correctionIntegrandPolynomial z t|≤2*cosTerm z 32 :=
    fun t ht=>correctionIntegrandPolynomial_error z t hz hz16 ht.1 ht.2
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hi : IntegrableOn (fun t=>|-rescaledCosDiff z t-correctionIntegrandPolynomial z t|) (Set.Ioc 0 1) := hI.1.abs
  have hC : IntegrableOn (fun _ : ℝ=>2*cosTerm z 32) (Set.Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hh := setIntegral_mono_on hi hC measurableSet_Ioc hbound
  rw [setIntegral_const,Measure.real,Real.volume_Ioc] at hh
  norm_num at hh
  refine (abs_integral_le_integral_abs.trans hh).trans ?_
  have hp : cosTerm z 32≤cosTerm 16 32 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hz16 _) (by positivity)
  exact (mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by norm_num [cosTerm])

#print axioms correctionIntegrandPolynomial_integral
#print axioms correctionPolynomial_error
end NormalizedQuarticGap
