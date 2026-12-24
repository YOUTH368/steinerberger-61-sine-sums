/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticLogApprox
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
open Finset
namespace NormalizedQuarticGap

def harmonicFloor (n : ℕ) : ℕ :=
  ∑ k∈Finset.range n,100000000/(k+1)

theorem harmonicFloor_bounds (n:ℕ) :
    (harmonicFloor n:ℝ)/100000000 ≤ (harmonic n:ℝ) ∧
    (harmonic n:ℝ) ≤ ((harmonicFloor n:ℝ)+n)/100000000 := by
  induction n with
  | zero => simp [harmonicFloor,harmonic]
  | succ n ih =>
    unfold harmonicFloor at *
    rw [Finset.sum_range_succ,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    push_cast at ih ⊢
    have hN : (0:ℝ)<n+1 := by positivity
    have hfloor : ((100000000/(n+1):ℕ):ℝ)*(n+1)≤100000000 := by
      exact_mod_cast Nat.div_mul_le_self 100000000 (n+1)
    have hceil : (100000000:ℝ)<(((100000000/(n+1):ℕ):ℝ)+1)*(n+1) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0<n+1)).1 (Nat.lt_succ_self (100000000/(n+1)))
    have hD1 : ((100000000/(n+1):ℕ):ℝ)/100000000 ≤ (n+1:ℝ)⁻¹ := by
      rw [←one_div]
      apply (le_div_iff₀ hN).2
      nlinarith only [hfloor]
    have hD2 : (n+1:ℝ)⁻¹ ≤ (((100000000/(n+1):ℕ):ℝ)+1)/100000000 := by
      rw [←one_div]
      apply (div_le_iff₀ hN).2
      nlinarith only [hceil]
    constructor <;> linarith [ih.1,ih.2]

theorem gamma_bounds_tight :
    (576/1000:ℝ)<Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant<578/1000 := by
  have hF : harmonicFloor 1024=750917082 := by
    rfl
  have hh := harmonicFloor_bounds 1024
  rw [hF] at hh
  have h2 := logUnitPolynomial_bounds 2 (by norm_num) (by norm_num)
  have hP : (69314718/100000000:ℝ) < logUnitPolynomial 2 ∧
      logUnitPolynomial 2+1/10^12 < 69314719/100000000 := by
    norm_num [logUnitPolynomial,Finset.sum_range_succ]
  have hl : (69314718/100000000:ℝ)<Real.log 2 := hP.1.trans_le h2.1
  have hu : Real.log 2<69314719/100000000 := h2.2.trans_lt hP.2
  have he : Real.log (1024:ℝ)=10*Real.log 2 := by
    rw [show (1024:ℝ)=2^(10:ℕ) by norm_num,Real.log_pow]
    norm_num
  have hnext : Real.log (1025:ℝ)≤Real.log 1024+1/1024 := by
    rw [show (1025:ℝ)=1024*(1025/1024) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1025/1024)]
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 1024
  have h2' := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  unfold Real.eulerMascheroniSeq at h1
  unfold Real.eulerMascheroniSeq' at h2'
  norm_num only [Nat.cast_ofNat,Nat.cast_add,if_false,OfNat.ofNat_ne_zero,Nat.cast_one] at h1 h2'
  norm_num only [Nat.cast_ofNat] at hh
  rw [he] at h2' hnext
  constructor <;> linarith [hh.1,hh.2]

#print axioms harmonicFloor_bounds
#print axioms gamma_bounds_tight
end NormalizedQuarticGap
