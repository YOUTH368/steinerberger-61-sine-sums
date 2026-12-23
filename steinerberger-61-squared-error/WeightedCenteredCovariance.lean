/- SPDX-License-Identifier: MIT -/
import GeneralLpTail
import Mathlib.Analysis.Real.Pi.Bounds
import WeightedGcdTail
import CosineCovarianceBound
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61Rate Stein61AlmostEverywhere

private theorem centered_coeff_local (j : ℕ) : (4/Real.pi)*sineWeight j = coeff j := by
  unfold sineWeight coeff
  rw [div_mul_div_comm]
  norm_num

theorem coeff_le_two_inv_sq (j : ℕ) :
    0≤coeff j ∧ coeff j≤2*((j+1:ℕ):ℝ)^(-2:ℝ) := by
  let x : ℝ := (j:ℝ)+1
  have hx1 : 1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hx : 0<x := by linarith
  have hx2 : 1≤x^2 := by nlinarith
  have hden : 0<4*x^2-1 := by linarith
  have hπ : 0<Real.pi := Real.pi_pos
  have hh : 3<Real.pi := Real.pi_gt_three
  unfold coeff
  push_cast
  change 0≤4/(Real.pi*(4*x^2-1)) ∧ _≤2*x^(-2:ℝ)
  refine ⟨by positivity,?_⟩
  rw [Real.rpow_neg hx.le,Real.rpow_two,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos hπ hden) (sq_pos_of_pos hx)).2
  have h := mul_le_mul_of_nonneg_right hh.le hden.le
  nlinarith

theorem weightedCenteredTerm_inner_le_covariance {n : ℕ} (hn : 0<n) (z : ℕ×ℕ) :
    0≤(n:ℝ)*⟪centeredTermL2 n z.1,centeredTermL2 n z.2⟫_ℝ ∧
    (n:ℝ)*⟪centeredTermL2 n z.1,centeredTermL2 n z.2⟫_ℝ≤
      4*gcdCovarianceMajorant z := by
  have h := scaled_cosineTail_inner_le_gcd (Nat.succ_pos z.1) (Nat.succ_pos z.2) hn
  obtain ⟨h1,h1'⟩ := coeff_le_two_inv_sq z.1
  obtain ⟨h2,h2'⟩ := coeff_le_two_inv_sq z.2
  have he : (n:ℝ)*⟪centeredTermL2 n z.1,centeredTermL2 n z.2⟫_ℝ =
      coeff z.1*coeff z.2*((n:ℝ)*⟪cosineTail (z.1+1) n,cosineTail (z.2+1) n⟫_ℝ) := by
    unfold centeredTermL2
    rw [inner_smul_left,inner_smul_right,RCLike.conj_to_real,centered_coeff_local,centered_coeff_local]
    ring
  rw [he]
  refine ⟨mul_nonneg (mul_nonneg h1 h2) h.1,?_⟩
  calc
    _ ≤ coeff z.1*coeff z.2*(((z.1+1).gcd (z.2+1):ℝ)/(max (z.1+1) (z.2+1):ℕ)) :=
      mul_le_mul_of_nonneg_left h.2 (mul_nonneg h1 h2)
    _ ≤ (2*((z.1+1:ℕ):ℝ)^(-2:ℝ))*(2*((z.2+1:ℕ):ℝ)^(-2:ℝ))*
           (((z.1+1).gcd (z.2+1):ℝ)/(max (z.1+1) (z.2+1):ℕ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1' h2' h2 (by positivity)) (by positivity)
    _ = _ := by unfold gcdCovarianceMajorant; rw [Real.rpow_neg_one,div_eq_mul_inv]; ring


#print axioms coeff_le_two_inv_sq
#print axioms weightedCenteredTerm_inner_le_covariance
end SineSquareTail
