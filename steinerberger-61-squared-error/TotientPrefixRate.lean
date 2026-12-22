/- SPDX-License-Identifier: MIT -/
import TotientSummatory
import Mathlib.NumberTheory.Harmonic.Bounds
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Topology
namespace SineGeneralP

def mobiusPrefixApprox (N d : ℕ) : ℝ :=
  realMoebius d * (((N/d : ℕ) : ℝ) * (((N/d : ℕ) : ℝ)+1)/2) / (N:ℝ)^2

theorem prefix_rounding_error {x k : ℝ} (hx : 1≤x) (hk : 0≤k)
    (hlo : k≤x) (hhi : x≤k+1) :
    |k*(k+1)-x^2|≤x := by
  have h1 : (x-1)*x≤k*(k+1) :=
    mul_le_mul (by linarith) hhi (by linarith) hk
  have h2 : k*(k+1)≤x*(x+1) :=
    mul_le_mul hlo (by linarith) (by linarith) (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

theorem mobiusPrefixApprox_error_small {N : ℕ} (hN : 0<N) (d : ℕ) (hdN : d≤N) :
    |mobiusPrefixApprox N d-moebiusPower 2 d/2|≤1/(2*(N:ℝ))*(d:ℝ)⁻¹ := by
  by_cases hd : d=0
  · subst d
    simp [mobiusPrefixApprox,moebiusPower,realMoebius]
  have hd0 : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hdnR : (d:ℝ)≤N := by exact_mod_cast hdN
  have hx : 1≤(N:ℝ)/(d:ℝ) := (le_div_iff₀ hd0).2 (by simpa)
  have hh := nat_div_cast_bounds N d (Nat.pos_of_ne_zero hd)
  have he := prefix_rounding_error hx (Nat.cast_nonneg (N/d)) hh.1 hh.2
  have hEq : mobiusPrefixApprox N d-moebiusPower 2 d/2 =
    realMoebius d*((((N/d:ℕ):ℝ)*(((N/d:ℕ):ℝ)+1)-((N:ℝ)/(d:ℝ))^2)/(2*(N:ℝ)^2)) := by
    unfold mobiusPrefixApprox moebiusPower
    rw [Real.rpow_neg hd0.le,Real.rpow_two]
    field_simp [hd0.ne',hN0.ne']
  rw [hEq,abs_mul,abs_div,abs_of_nonneg (by positivity : 0≤2*(N:ℝ)^2)]
  calc
    _ ≤ 1*(((N:ℝ)/(d:ℝ))/(2*(N:ℝ)^2)) := by
      apply mul_le_mul (realMoebius_abs_le_one d)
        (div_le_div_of_nonneg_right he (by positivity)) (by positivity) (by norm_num)
    _ = _ := by field_simp [hN0.ne',hd0.ne']

theorem mobiusPrefixApprox_zero {N d : ℕ} (hd : N<d) :
    mobiusPrefixApprox N d=0 := by
  simp [mobiusPrefixApprox,Nat.div_eq_of_lt hd]

theorem mobiusPrefixApprox_summable (N : ℕ) : Summable (mobiusPrefixApprox N) := by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (Finset.range (N+1)).finite_toSet
  intro d hd
  have h := Function.mem_support.mp hd
  exact Finset.mem_range.mpr (by by_contra! hx; exact h (mobiusPrefixApprox_zero (by omega)))

theorem prefix_rate_harmonic (N : ℕ) :
    (∑ d ∈ Finset.range (N+1),(d:ℝ)⁻¹)≤1+Real.log N := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,add_zero]
  have h := harmonic_le_one_add_log N
  have he : ((harmonic N):ℝ)=∑ d ∈ Finset.range N,((d:ℝ)+1)⁻¹ := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    push_cast
    rfl
  rw [he] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

theorem totientPrefix_explicit_rate {N : ℕ} (hN : 0<N) :
    |totientPrefix N/(N:ℝ)^2-3/Real.pi^2|≤(2+Real.log N)/(2*(N:ℝ)) := by
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  let F := mobiusPrefixApprox N
  let G (d : ℕ) := moebiusPower 2 d/2
  let E (d : ℕ) := |F d-G d|
  have hF : Summable F := mobiusPrefixApprox_summable N
  have hG : Summable G := (moebiusPower_summable (s:=2) (by norm_num)).div_const _
  have hE : Summable E := by
    simpa only [E,Real.norm_eq_abs] using (hF.sub hG).norm
  have hleft : (∑' d,F d)=totientPrefix N/(N:ℝ)^2 := by
    rw [totientPrefix_convolution]
    unfold F mobiusPrefixApprox
    rw [tsum_div_const]
  have hright : (∑' d,G d)=3/Real.pi^2 := by
    unfold G
    rw [tsum_div_const,moebiusPower_two_tsum]
    ring
  have hdiff : |totientPrefix N/(N:ℝ)^2-3/Real.pi^2|≤∑' d,E d := by
    rw [← hleft,← hright,← hF.tsum_sub hG,← Real.norm_eq_abs]
    simpa only [E,Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hF.sub hG).norm
  have hsmall : (∑ d ∈ Finset.range (N+1),E d)≤(1+Real.log N)/(2*(N:ℝ)) := by
    calc
      _ ≤ ∑ d ∈ Finset.range (N+1),1/(2*(N:ℝ))*(d:ℝ)⁻¹ :=
        Finset.sum_le_sum fun d hd => mobiusPrefixApprox_error_small hN d (by have := Finset.mem_range.mp hd; omega)
      _ = (1/(2*(N:ℝ)))*(∑ d ∈ Finset.range (N+1),(d:ℝ)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (prefix_rate_harmonic N) (by positivity : 0≤1/(2*(N:ℝ)))
        exact h.trans_eq (by ring)
  have hlarge : (∑' k : ℕ,E (k+(N+1)))≤1/(2*(N:ℝ)) := by
    have ht := denominator_power_tail (s:=2) (by norm_num) hN
    have hmaj := ht.1.mul_left (1/2)
    calc
      _ ≤ ∑' k : ℕ,(1/2:ℝ)*((k+N+1:ℕ):ℝ)^(-2:ℝ) := by
        apply ((summable_nat_add_iff (N+1)).2 hE).tsum_le_tsum _ hmaj
        intro k
        unfold E F G
        rw [mobiusPrefixApprox_zero (by omega : N<k+(N+1)),zero_sub,abs_neg,moebiusPower,
          abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        have h := mul_le_mul_of_nonneg_right (realMoebius_abs_le_one (k+(N+1)))
          (Real.rpow_nonneg (Nat.cast_nonneg (k+(N+1))) (-2:ℝ))
        rw [one_mul] at h
        have hh := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)
        rw [Nat.add_assoc,show (1/2:ℝ)*((k+(N+1):ℕ):ℝ)^(-2:ℝ)=((k+(N+1):ℕ):ℝ)^(-2:ℝ)/2 by ring]
        exact hh
      _ = (1/2:ℝ)*(∑' k : ℕ,((k+N+1:ℕ):ℝ)^(-2:ℝ)) := tsum_mul_left
      _ ≤ (1/2:ℝ)*((N:ℝ)^(1-2:ℝ)/(2-1)) := mul_le_mul_of_nonneg_left ht.2 (by norm_num)
      _ = _ := by norm_num [Real.rpow_neg_one]; ring
  rw [← hE.sum_add_tsum_nat_add (N+1)] at hdiff
  calc
    _ ≤ (1+Real.log N)/(2*(N:ℝ))+1/(2*(N:ℝ)) := hdiff.trans (add_le_add hsmall hlarge)
    _ = _ := by ring

#print axioms prefix_rounding_error
#print axioms mobiusPrefixApprox_error_small
#print axioms totientPrefix_explicit_rate
end SineGeneralP
