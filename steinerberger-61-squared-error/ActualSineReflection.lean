/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import Mathlib.Tactic

open MeasureTheory intervalIntegral
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate
namespace SineSquareTail

theorem abs_sin_dilated_reflect (k : ℕ) (x : ℝ) :
    |Real.sin (Real.pi*((k:ℝ)+1)*(1-x))| =
      |Real.sin (Real.pi*((k:ℝ)+1)*x)| := by
  rw [show Real.pi*((k:ℝ)+1)*(1-x) = ((k+1:ℕ):ℝ)*Real.pi - Real.pi*((k:ℝ)+1)*x by push_cast; ring,
    Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow]
  norm_num

theorem centeredSine_reflect_exact (n : ℕ) (x : ℝ) :
    centeredSine n (1-x) = centeredSine n x := by
  unfold centeredSine
  apply Finset.sum_congr rfl
  intro k _
  rw [abs_sin_dilated_reflect]

theorem rateLimit_reflect_exact (x : ℝ) : rateLimit (1-x)=rateLimit x := by
  unfold rateLimit
  congr 1
  exact tsum_congr fun k => by rw [abs_sin_dilated_reflect]

theorem sine_test_reflect (h : ℤ) (x : ℝ) :
    Real.sin (2*Real.pi*(h:ℝ)*(1-x)) =
      -Real.sin (2*Real.pi*(h:ℝ)*x) := by
  rw [show 2*Real.pi*(h:ℝ)*(1-x) = ((2*h:ℤ):ℝ)*Real.pi - 2*Real.pi*(h:ℝ)*x by push_cast; ring,
    Real.sin_int_mul_pi_sub]
  have hh : (-1:ℝ)^(2*h)=1 := by rw [zpow_mul, show (-1:ℝ)^(2:ℤ)=1 by norm_num, one_zpow]
  rw [hh,one_mul]

theorem centeredSine_test_sin_zero (n : ℕ) (h : ℤ) :
    (∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2*Real.sin (2*Real.pi*(h:ℝ)*x)) = 0 := by
  let f : ℝ → ℝ := fun x => (centeredSine n x-rateLimit x)^2*Real.sin (2*Real.pi*(h:ℝ)*x)
  have hneg (x : ℝ) : f (1-x) = -f x := by
    dsimp [f]
    rw [centeredSine_reflect_exact,rateLimit_reflect_exact,sine_test_reflect]
    ring
  have H := integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  simp_rw [hneg] at H
  norm_num at H
  change (∫ x in (0:ℝ)..1, f x)=0
  linarith

#print axioms centeredSine_test_sin_zero
end SineSquareTail
