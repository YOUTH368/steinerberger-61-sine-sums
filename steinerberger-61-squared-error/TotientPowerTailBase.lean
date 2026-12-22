/- SPDX-License-Identifier: MIT -/
import GeneralPKernelTailPlus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set intervalIntegral
open scoped Topology Interval
namespace SineGeneralP

def discretePowerTail (s : ℝ) (N : ℕ) : ℝ :=
  ∑' k : ℕ, ((k+N+1:ℕ):ℝ)^(-s)

def tailIntegralValue (s x : ℝ) : ℝ := x^(1-s)/(s-1)

theorem discretePowerTail_summable {s : ℝ} (hs : 1<s) (N : ℕ) :
    Summable (fun k : ℕ => ((k+N+1:ℕ):ℝ)^(-s)) := by
  have hsum := (Real.summable_nat_rpow (p := -s)).mpr (by linarith)
  simpa only [Nat.add_assoc] using (summable_nat_add_iff (N+1)).2 hsum

theorem discretePowerTail_bounds {s : ℝ} (hs : 1<s) (N : ℕ) :
    tailIntegralValue s ((N:ℝ)+1) ≤ discretePowerTail s N ∧
    discretePowerTail s N ≤ tailIntegralValue s ((N:ℝ)+1)+((N:ℝ)+1)^(-s) := by
  have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
  have hsumm := discretePowerTail_summable hs N
  have ha : AntitoneOn (fun x : ℝ => x^(-s)) (Ici ((N+1:ℕ):ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -s) (by linarith)).mono
      (fun _ hx => (show (0:ℝ)<((N+1:ℕ):ℝ) by positivity).trans_le hx)
  have hl := AntitoneOn.integral_le_tsum_comp_add (N+1) ha
    ((Real.summable_nat_rpow (p := -s)).mpr (by linarith))
    (fun _ hx => Real.rpow_nonneg (lt_trans (by positivity : (0:ℝ)<((N+1:ℕ):ℝ)) hx).le _)
  have hi : (∫ x in Ioi ((N+1:ℕ):ℝ), x^(-s)) = tailIntegralValue s ((N:ℝ)+1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) (by positivity)]
    unfold tailIntegralValue
    push_cast
    rw [show -s+1=1-s by ring]
    field_simp [show 1-s≠0 by linarith,show s-1≠0 by linarith]
    ring
  constructor
  · rw [hi] at hl
    simpa only [Nat.add_assoc,discretePowerTail] using hl
  · have hu := (denominator_power_tail hs (show 0<N+1 by omega)).2
    have hshift := hsumm.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hshift
    have he : discretePowerTail s N = ((N:ℝ)+1)^(-s)+discretePowerTail s (N+1) := by
      unfold discretePowerTail
      simpa only [Nat.zero_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.cast_add,Nat.cast_one,add_assoc,add_left_comm,add_comm] using hshift.symm
    rw [he]
    have hu' : discretePowerTail s (N+1) ≤ tailIntegralValue s ((N:ℝ)+1) := by simpa only [discretePowerTail,tailIntegralValue,Nat.cast_add,Nat.cast_one] using hu
    linarith [hu']

/-- Exact real-threshold integral comparison. N≤x≤N+1; x>0. -/
theorem discretePowerTail_approx {s x : ℝ} (hs : 1<s) (hx : 0<x) (N : ℕ)
    (hlo : (N:ℝ)≤x) (hhi : x≤(N:ℝ)+1) :
    |discretePowerTail s N-tailIntegralValue s x|≤x^(-s) := by
  let y := (N:ℝ)+1
  have hy : 0<y := by positivity
  have h := discretePowerTail_bounds hs N
  have hxy : tailIntegralValue s y ≤ tailIntegralValue s x := by
    unfold tailIntegralValue
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hhi (by linarith)) (by linarith)
  have hpow : y^(-s)≤x^(-s) := Real.rpow_le_rpow_of_nonpos hx hhi (by linarith)
  have hdiff : tailIntegralValue s x-tailIntegralValue s y ≤ x^(-s) := by
    have hI : (∫ t in x..y,t^(-s)) = tailIntegralValue s x-tailIntegralValue s y := by
      rw [integral_rpow (Or.inr ⟨by linarith,by
        rw [uIcc_of_le hhi]; intro hh; exact (not_le_of_gt hx) hh.1⟩)]
      unfold tailIntegralValue
      rw [show -s+1=1-s by ring]
      field_simp [show 1-s≠0 by linarith,show s-1≠0 by linarith]
      ring
    have hm := intervalIntegral.integral_mono_on hhi
      (ContinuousOn.intervalIntegrable (u := fun t : ℝ => t^(-s)) (by
        intro t ht
        rw [uIcc_of_le hhi] at ht
        exact (Real.continuousAt_rpow_const t (-s) (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt)) 
      (intervalIntegrable_const (μ:=volume) (c:=x^(-s))) (fun t ht =>
        Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith))
    rw [hI,intervalIntegral.integral_const,smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (by linarith))
  rw [abs_le]
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Uniform bound after multiplying the tail by x^(s−1). -/
theorem discretePowerTail_scaled_upper {s x : ℝ} (hs : 1<s) (hx : 0<x) (N : ℕ)
    (hhi : x≤(N:ℝ)+1) :
    x^(s-1)*discretePowerTail s N ≤ 1+1/(s-1) := by
  let y := (N:ℝ)+1
  have hy : 0<y := by positivity
  have hy1 : 1≤y := by dsimp [y]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hyPow : y^(-s)≤y^(1-s) := Real.rpow_le_rpow_of_exponent_le hy1 (by ring_nf; norm_num)
  have hh := (discretePowerTail_bounds hs N).2
  change discretePowerTail s N ≤ tailIntegralValue s y+y^(-s) at hh
  have hI : tailIntegralValue s y+y^(-s) ≤ y^(1-s)*(1+1/(s-1)) := by
    unfold tailIntegralValue
    rw [mul_add,mul_one,div_eq_mul_inv,one_div]
    linarith [hyPow]
  have hxy : x^(s-1)≤y^(s-1) := Real.rpow_le_rpow hx.le hhi (by linarith)
  calc
    _ ≤ x^(s-1)*(y^(1-s)*(1+1/(s-1))) := mul_le_mul_of_nonneg_left (hh.trans hI) (Real.rpow_nonneg hx.le _)
    _ ≤ y^(s-1)*(y^(1-s)*(1+1/(s-1))) := mul_le_mul_of_nonneg_right hxy (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.rpow_add hy,show s-1+(1-s)=0 by ring,Real.rpow_zero,one_mul]

#print axioms discretePowerTail_bounds
#print axioms discretePowerTail_approx
#print axioms discretePowerTail_scaled_upper
end SineGeneralP
