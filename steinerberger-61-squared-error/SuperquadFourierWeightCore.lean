/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import Mathlib.Analysis.Real.Pi.Bounds
import SuperquadWeightedLogMoment
set_option warningAsError true
noncomputable section
open Finset Set
namespace SuperquadFourierCore
open Stein61 Stein61Rate Stein61Fourier

def weight (a : ℕ) : ℝ := (4/Real.pi)*sineWeight (a-1)

theorem weight_nonneg (a : ℕ) : 0≤weight a :=
  mul_nonneg (by positivity) (sineWeight_nonneg _)

theorem weight_inv_square (a : ℕ) (ha : 0<a) :
    weight a≤(4/Real.pi)*(a:ℝ)^(-2:ℝ) := by
  have haR : (1:ℝ)≤a := by exact_mod_cast ha
  have he : ((a-1:ℕ):ℝ)+1=(a:ℝ) := by exact_mod_cast Nat.sub_add_cancel ha
  unfold weight sineWeight
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two]
  rw [←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith


theorem sharpSuperWeight_sum_le_one (M : Finset ℕ) (hM : ∀ a∈M,0<a) :
    (∑ a∈M,weight a)≤1 := by
  classical
  let s := M.image (fun a=>a-1)
  have hInj : ∀ a∈M,∀ b∈M,a-1=b-1 → a=b := by
    intro a ha b hb he
    have ha' := hM a ha
    have hb' := hM b hb
    omega
  have h := summable_sineWeight.sum_le_tsum s (fun _ _=>sineWeight_nonneg _)
  rw [tsum_sineWeight_eq_half] at h
  have hsum : (∑ a∈M,weight a)=(4/Real.pi)*(∑ j∈s,sineWeight j) := by
    unfold s weight
    rw [sum_image hInj,Finset.mul_sum]
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hπ : 0<Real.pi := Real.pi_pos
  rw [show 4/Real.pi*(1/2:ℝ)=2/Real.pi by ring]
  exact (div_le_one hπ).2 (by linarith [Real.pi_gt_three])

/-- Uniform summability of actual coefficients with sublinear growth and log. -/
theorem sharpSuperWeight_summable_power_log (β : ℝ) (hβ1 : β<1) :
    Summable (fun a : ℕ=>weight a*(a:ℝ)^β*(1+Real.log (a:ℝ))) := by
  rw [←summable_nat_add_iff 1]
  have h := SuperquadraticMixing.summable_log_power_weight_of_inv_square
    (fun j=>weight (j+1)) (4/Real.pi) β (by positivity)
    (fun j=>weight_nonneg _) (fun j=>by
      have h := weight_inv_square (j+1) (by omega)
      simpa only [Nat.cast_add,Nat.cast_one] using h) hβ1
  simpa only [Nat.cast_add,Nat.cast_one] using h

def sharpSuperLogMoment (β : ℝ) : ℝ :=
  ∑' a : ℕ, weight a*(a:ℝ)^β*(1+Real.log (a:ℝ))

theorem sharpSuperLogMoment_nonneg (β : ℝ) : 0≤sharpSuperLogMoment β := by
  unfold sharpSuperLogMoment
  apply tsum_nonneg
  intro a
  have hl : 0≤Real.log (a:ℝ) := by
    by_cases ha : a=0
    · simp [ha]
    · apply Real.log_nonneg
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
  have hw := weight_nonneg a
  positivity

theorem sharpSuperLogMoment_sum_le (M : Finset ℕ) (β : ℝ)
    (hβ1 : β<1) :
    (∑ a∈M,weight a*(a:ℝ)^β*(1+Real.log (a:ℝ)))≤sharpSuperLogMoment β := by
  unfold sharpSuperLogMoment
  apply (sharpSuperWeight_summable_power_log β hβ1).sum_le_tsum
  intro a _
  have hl : 0≤Real.log (a:ℝ) := by
    by_cases ha : a=0
    · simp [ha]
    · apply Real.log_nonneg
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha)
  have hw := weight_nonneg a
  positivity

#print axioms sharpSuperWeight_sum_le_one
#print axioms sharpSuperWeight_summable_power_log
#print axioms sharpSuperLogMoment_sum_le
end SuperquadFourierCore
