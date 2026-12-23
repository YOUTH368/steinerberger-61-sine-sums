/- SPDX-License-Identifier: MIT -/
import ActualSubquadraticFiniteMixing
import Mathlib.Analysis.PSeries
set_option warningAsError true
noncomputable section
open Finset Set MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

def sharpFourierWeight (a : ℕ) : ℝ := (4/Real.pi)*sineWeight (a-1)

theorem sharpFourierWeight_summable_power (p : ℝ) (hp : 1<p) :
    Summable (fun a : ℕ => |sharpFourierWeight a|^(p/2)) := by
  rw [←summable_nat_add_iff 1]
  have hp0 : 0<p/2 := by linarith
  have hS : Summable (fun a : ℕ => (4/Real.pi)^(p/2)*(1/((a:ℝ)+1)^p)) := by
    apply Summable.mul_left
    have h := (Real.summable_one_div_nat_rpow.mpr hp)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  apply hS.of_nonneg_of_le (fun _ => by positivity)
  intro a
  have hA : 1≤(a:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hW : 0≤sharpFourierWeight (a+1) := mul_nonneg (by positivity) (sineWeight_nonneg _)
  have hle : sharpFourierWeight (a+1)≤(4/Real.pi)*(1/((a:ℝ)+1)^2) := by
    unfold sharpFourierWeight sineWeight
    simp only [Nat.add_sub_cancel]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (a:ℝ)]
  rw [abs_of_nonneg hW]
  calc
    _ ≤ ((4/Real.pi)*(1/((a:ℝ)+1)^2))^(p/2) :=
      Real.rpow_le_rpow hW hle hp0.le
    _ = _ := by
      have he : (1/((a:ℝ)+1)^2)^(p/2)=1/((a:ℝ)+1)^p := by
        rw [Real.div_rpow (by positivity) (by positivity),Real.one_rpow,
          show ((a:ℝ)+1)^2=((a:ℝ)+1)^(2:ℝ) by norm_num,←Real.rpow_mul (by positivity)]
        congr 2
        ring
      rw [Real.mul_rpow (by positivity) (by positivity),he]

theorem sharpFourierWeight_shift (a : ℕ) : sharpFourierWeight (a+1)=(4/Real.pi)*sineWeight a := by
  simp [sharpFourierWeight]

/-- For the actual Fourier weights, finite nearest-root group mixing
has O(n^(1-p)) bound independent of the number of modes. -/
theorem sharpFourier_group_mixing_uniform (n : ℕ) (hn : 2≤n) (M : Finset ℕ)
    (hM : ∀ a∈M,0<a) (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    (∫ x in (0:ℝ)..1,sharpGroupMixingError n M sharpFourierWeight p x)≤
      (p*2^(p-1)+1)*((n:ℝ)^(1-p)*(8*(1/2:ℝ)^(1-p/2)/(1-p/2)^2))*
        (∑' a : ℕ,|sharpFourierWeight a|^(p/2))^2 := by
  refine (sharpGroupMixingError_integral n hn M sharpFourierWeight p hp hp2 hM).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
    ((sharpFourierWeight_summable_power p hp).sum_le_tsum _ (fun _ _ => by positivity)) 2

#print axioms sharpFourierWeight_summable_power
#print axioms sharpFourierWeight_shift
#print axioms sharpFourier_group_mixing_uniform
end SineSquareTail
