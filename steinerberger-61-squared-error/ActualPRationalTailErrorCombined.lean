/- SPDX-License-Identifier: MIT -/
import TotientPowerErrorPointwise
import ActualPRationalTailCount
import Mathlib.NumberTheory.Harmonic.Bounds
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory
open scoped Topology
namespace SineGeneralP

theorem harmonic_sum_inv_bound (Q : ℕ) :
    (∑ d ∈ Finset.range (Q+1),(d:ℝ)⁻¹)≤1+Real.log Q := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,add_zero]
  have h := harmonic_le_one_add_log Q
  have he : ((harmonic Q):ℝ)=∑ d ∈ Finset.range Q, ((d:ℝ)+1)⁻¹ := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    push_cast
    rfl
  rw [he] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

/-- Explicit O(log Q/Q) bound for the normalized totient power tail. -/
theorem totientPowerTail_scaled_error {s : ℝ} (hs : 1<s) {Q : ℕ} (hQ : 0<Q) :
    |(Q:ℝ)^(s-1)*totientPowerTail s Q-6/(Real.pi^2*(s-1))|≤
      (2+Real.log Q+2/(s-1))/(Q:ℝ) := by
  let E := scaledMoebiusTailError s Q
  let D (d : ℕ) := scaledMoebiusTailTerm s Q d-moebiusPower 2 d/(s-1)
  let B := 1+2/(s-1)
  have hs0 : 0 < s-1 := by linarith
  have hB : 0≤B := by dsimp [B]; positivity
  have hs2 := (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
  have hE : Summable E := (hs2.mul_left B).of_nonneg_of_le
    (fun _ => abs_nonneg _) (scaledMoebiusTailError_large hs hQ)
  have hnorm (d : ℕ) : ‖D d‖=E d := by simp only [Real.norm_eq_abs,D,E,scaledMoebiusTailError]
  have hDnorm : Summable (fun d => ‖D d‖) := by simpa only [hnorm] using hE
  have hD : Summable D := hDnorm.of_norm
  have hF : Summable (scaledMoebiusTailTerm s Q) := by
    apply ((hs2.mul_left (1+1/(s-1)))).of_norm_bounded
    exact scaledMoebiusTailTerm_domination hs hQ
  have hL : Summable (fun d => moebiusPower 2 d/(s-1)) := (moebiusPower_summable (s:=2) (by norm_num)).div_const _
  have hleft : (∑' d,scaledMoebiusTailTerm s Q d)=(Q:ℝ)^(s-1)*totientPowerTail s Q := by
    unfold scaledMoebiusTailTerm
    simp_rw [mul_assoc]
    rw [tsum_mul_left,totientPowerTail_convolution hs]
  have hright : (∑' d : ℕ,moebiusPower 2 d/(s-1))=6/(Real.pi^2*(s-1)) := by
    simp_rw [div_eq_mul_inv]
    rw [tsum_mul_right,moebiusPower_two_tsum]
    field_simp [Real.pi_ne_zero,show s-1≠0 by linarith]
  have hDiff : |(Q:ℝ)^(s-1)*totientPowerTail s Q-6/(Real.pi^2*(s-1))|≤ ∑' d,E d := by
    rw [← hleft,← hright,← hF.tsum_sub hL,← Real.norm_eq_abs]
    simpa only [hnorm] using norm_tsum_le_tsum_norm hDnorm
  have hsmall : (∑ d ∈ Finset.range (Q+1), E d) ≤ (Q:ℝ)⁻¹*(1+Real.log Q) := by
    calc
      _ ≤ ∑ d ∈ Finset.range (Q+1),(Q:ℝ)⁻¹*(d:ℝ)⁻¹ :=
        Finset.sum_le_sum fun d _ => scaledMoebiusTailError_small hs hQ d
      _ = (Q:ℝ)⁻¹*(∑ d ∈ Finset.range (Q+1),(d:ℝ)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_sum_inv_bound Q) (by positivity)
  have hlarge : (∑' k : ℕ,E (k+(Q+1)))≤B*(Q:ℝ)⁻¹ := by
    have hE' := (summable_nat_add_iff (Q+1)).2 hE
    have ht := denominator_power_tail (s:=2) (by norm_num) hQ
    have hmaj := ht.1.mul_left B
    calc
      _ ≤ ∑' k : ℕ,B*((k+Q+1:ℕ):ℝ)^(-2:ℝ) := by
        apply hE'.tsum_le_tsum _ hmaj
        intro k
        simpa only [Nat.add_assoc] using scaledMoebiusTailError_large hs hQ (k+(Q+1))
      _ = B*(∑' k : ℕ,((k+Q+1:ℕ):ℝ)^(-2:ℝ)) := tsum_mul_left
      _ ≤ B*((Q:ℝ)^(1-2:ℝ)/(2-1)) := mul_le_mul_of_nonneg_left ht.2 hB
      _ = _ := by norm_num [Real.rpow_neg_one]
  rw [← hE.sum_add_tsum_nat_add (Q+1)] at hDiff
  calc
    _ ≤ (Q:ℝ)⁻¹*(1+Real.log Q)+B*(Q:ℝ)⁻¹ := hDiff.trans (add_le_add hsmall hlarge)
    _ = _ := by unfold B; ring

/-- Unnormalized arithmetic tail with explicit O(Q^-s log Q) remainder. -/
theorem totientPowerTail_error {s : ℝ} (hs : 1<s) {Q : ℕ} (hQ : 0<Q) :
    |totientPowerTail s Q-(6/(Real.pi^2*(s-1)))*(Q:ℝ)^(1-s)|≤
      (Q:ℝ)^(-s)*(2+Real.log Q+2/(s-1)) := by
  have hQ0 : 0<(Q:ℝ) := by exact_mod_cast hQ
  let C := 6/(Real.pi^2*(s-1))
  have he : (Q:ℝ)^(1-s)*(Q:ℝ)^(s-1)=1 := by
    rw [← Real.rpow_add hQ0,show 1-s+(s-1)=0 by ring,Real.rpow_zero]
  have h := totientPowerTail_scaled_error hs hQ
  have hh : (Q:ℝ)^(1-s)*((2+Real.log Q+2/(s-1))/(Q:ℝ)) =
      (Q:ℝ)^(-s)*(2+Real.log Q+2/(s-1)) := by
    rw [show (Q:ℝ)^(1-s)*((2+Real.log Q+2/(s-1))/(Q:ℝ)) =
      ((Q:ℝ)^(1-s)*(Q:ℝ)⁻¹)*(2+Real.log Q+2/(s-1)) by ring,
      ← Real.rpow_neg_one,← Real.rpow_add hQ0,show 1-s+(-1)=(-s) by ring]
  -- Directly use the original bound to avoid rewriting the prefactor in RHS.
  have h'' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hQ0.le (1-s))
  have hcancel : (Q:ℝ)^(1-s)*((Q:ℝ)^(s-1)*totientPowerTail s Q-C) =
      totientPowerTail s Q-C*(Q:ℝ)^(1-s) := by
    rw [mul_sub,← mul_assoc,he,one_mul,mul_comm ((Q:ℝ)^(1-s))]
  change (Q:ℝ)^(1-s)*|(Q:ℝ)^(s-1)*totientPowerTail s Q-C|≤_ at h''
  rw [← abs_of_nonneg (Real.rpow_nonneg hQ0.le (1-s)),← abs_mul,hcancel,abs_of_nonneg (Real.rpow_nonneg hQ0.le (1-s)),hh] at h''
  exact h''

#print axioms totientPowerTail_scaled_error
#print axioms totientPowerTail_error
end SineGeneralP

namespace SineGeneralP
open SineSquareTail

/-- Explicit high-denominator error of the actual rational atom law. -/
theorem actualRationalTailMass_explicit_error {p : ℝ} (hp : 1<p) {Q : ℕ} (hQ : 0<Q) :
    |actualRationalTailMass p Q-
      actualLimitingMass p*(6/(Real.pi^2*(2*p-1)))*(Q:ℝ)^(1-2*p)| ≤
      actualLimitingMass p*(Q:ℝ)^(-2*p)*(2+Real.log Q+2/(2*p-1))+
        actualDenominatorErrorConst p hp*((Q:ℝ)^(-(2*p+1))/(2*p+1)) := by
  let κ := actualLimitingMass p
  let M := actualDenominatorErrorConst p hp
  have hκ : 0≤κ := (actual_limiting_mass_pos hp).le
  have h1 := actualRationalTail_mass_error hp hQ
  have h2 := totientPowerTail_error (s:=2*p) (by linarith) hQ
  let C := 6/(Real.pi^2*(2*p-1))
  let q := (Q:ℝ)
  change |actualRationalTailMass p Q-κ*C*q^(1-2*p)|≤_
  calc
    _ = |(actualRationalTailMass p Q-κ*totientPowerTail (2*p) Q)+
        κ*(totientPowerTail (2*p) Q-C*q^(1-2*p))| := by ring_nf
    _ ≤ |actualRationalTailMass p Q-κ*totientPowerTail (2*p) Q|+
        |κ*(totientPowerTail (2*p) Q-C*q^(1-2*p))| := abs_add_le _ _
    _ ≤ M*(q^(-(2*p+1))/(2*p+1))+κ*(q^(-(2*p))*(2+Real.log Q+2/(2*p-1))) := by
      rw [abs_mul,abs_of_nonneg hκ]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hκ)
    _ = _ := by
      dsimp only [q,κ,M]
      rw [show -(2*p)=-2*p by ring]
      ring

/-- The same explicit remainder for the exact label sum in the weak limit,
with every reduced denominator q counted exactly φ(q) times. -/
theorem rationalCycleTail_explicit_error {p : ℝ} (hp : 1<p) {Q : ℕ} (hQ : 0<Q) :
    |(∑' r : RationalCyclePoint,rationalCycleTailWeight p Q r)-
      actualLimitingMass p*(6/(Real.pi^2*(2*p-1)))*(Q:ℝ)^(1-2*p)| ≤
      actualLimitingMass p*(Q:ℝ)^(-2*p)*(2+Real.log Q+2/(2*p-1))+
        actualDenominatorErrorConst p hp*((Q:ℝ)^(-(2*p+1))/(2*p+1)) := by
  rw [← actualRationalTailMass_eq_rationalCycle_tsum hp]
  exact actualRationalTailMass_explicit_error hp hQ

#print axioms actualRationalTailMass_explicit_error
#print axioms rationalCycleTail_explicit_error
end SineGeneralP
