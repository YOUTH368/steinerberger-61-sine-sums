/- SPDX-License-Identifier: MIT -/
import ActualThirdOrder
import TruncatedMinSum
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSquareTail

private theorem quant_posAB (z : ℕ×ℕ) : 0 < reducedA z ∧ 0 < reducedB z := by
  unfold reducedA reducedB
  have hg := Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) hg,
    Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) hg⟩

private theorem quant_posH (z : ℕ×ℕ) : 0 < reducedH z :=
  lt_min (quant_posAB z).1 (quant_posAB z).2

private theorem quant_coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp := Real.pi_pos
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

private theorem quant_prod (z : ℕ×ℕ) :
    (reducedH z:ℝ)^2 ≤ (reducedA z:ℝ)*(reducedB z:ℝ) := by
  have hha : (reducedH z:ℝ) ≤ reducedA z := by
    unfold reducedH
    exact_mod_cast min_le_left (reducedA z) (reducedB z)
  have hhb : (reducedH z:ℝ) ≤ reducedB z := by
    unfold reducedH
    exact_mod_cast min_le_right (reducedA z) (reducedB z)
  rw [pow_two]
  exact mul_le_mul hha hhb (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem quant_hmin (z : ℕ×ℕ) :
    (reducedH z:ℝ) ≤ ((min (z.1+1) (z.2+1):ℕ):ℝ) := by
  unfold reducedH reducedA reducedB
  exact_mod_cast min_le_min (Nat.div_le_self _ _) (Nat.div_le_self _ _)

private theorem quantError_bound (n : ℕ) (hn : 0<n) (z : ℕ×ℕ) :
    ‖thirdErrorTerm n z‖ ≤
      coeff z.1*coeff z.2*5*((reducedH z:ℝ)*min 1 ((reducedH z:ℝ)/(n:ℝ))) := by
  let A : ℝ := reducedA z
  let B : ℝ := reducedB z
  let H : ℝ := reducedH z
  have ha : 0 < A := by dsimp [A]; exact_mod_cast (quant_posAB z).1
  have hb : 0 < B := by dsimp [B]; exact_mod_cast (quant_posAB z).2
  have hh : 0 < H := by dsimp [H]; exact_mod_cast quant_posH z
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hprod : H^2 ≤ A*B := quant_prod z
  have hratio : H^2/(A*B) ≤ 1 := (div_le_one (mul_pos ha hb)).mpr hprod
  have hc : 0 ≤ coeff z.1*coeff z.2 := mul_nonneg (quant_coeff_nonneg _) (quant_coeff_nonneg _)
  have hp : 0 ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B)) := by positivity
  rw [Real.norm_eq_abs]
  change |coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*thirdScalarError ((n:ℝ)/H)| ≤
    coeff z.1*coeff z.2*5*(H*min 1 (H/(n:ℝ)))
  rw [abs_mul,abs_of_nonneg hp]
  by_cases h : H ≤ (n:ℝ)
  · rw [min_eq_right ((div_le_one hnR).mpr h)]
    have hf : 1 ≤ (n:ℝ)/H := (le_div_iff₀ hh).mpr (by simpa using h)
    have hs : |thirdScalarError ((n:ℝ)/H)| ≤ 7/((n:ℝ)/H)^4 := real_cutoff_third_order hf
    calc
      _ ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*(7/((n:ℝ)/H)^4) :=
        mul_le_mul_of_nonneg_left hs hp
      _ = (coeff z.1*coeff z.2*(7/2)*H*(H/(n:ℝ)))*(H^2/(A*B)) := by
        field_simp [ha.ne',hb.ne',hh.ne',hnR.ne']
      _ ≤ (coeff z.1*coeff z.2*(7/2)*H*(H/(n:ℝ)))*1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := by
        have he : coeff z.1*coeff z.2*(7/2) ≤ coeff z.1*coeff z.2*5 :=
          mul_le_mul_of_nonneg_left (by norm_num) hc
        nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ H*(H/(n:ℝ)) by positivity)]
  · rw [min_eq_left ((one_le_div hnR).mpr (le_of_not_ge h)),mul_one]
    have hs : |thirdScalarError ((n:ℝ)/H)| ≤ 10/((n:ℝ)/H)^3 :=
      real_cutoff_third_order_global (div_pos hnR hh)
    calc
      _ ≤ coeff z.1*coeff z.2*((n:ℝ)^3/(2*A*B))*(10/((n:ℝ)/H)^3) :=
        mul_le_mul_of_nonneg_left hs hp
      _ = (coeff z.1*coeff z.2*5*H)*(H^2/(A*B)) := by
        field_simp [ha.ne',hb.ne',hh.ne',hnR.ne']
        ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio
          (show 0 ≤ coeff z.1*coeff z.2*5*H by positivity)

private theorem truncScale_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x≤y) :
    x*min 1 (x/(n:ℝ)) ≤ y*min 1 (y/(n:ℝ)) := by
  exact mul_le_mul hxy (min_le_min le_rfl (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)))
    (le_min (by norm_num) (by positivity)) (hx.trans hxy)

private def quantMajor (n : ℕ) (z : ℕ×ℕ) : ℝ :=
  coeff z.1*coeff z.2 *
    SineSquareMinSum.truncScale n (min (z.1+1) (z.2+1))

private theorem quantMajor_nonneg (n : ℕ) (z : ℕ×ℕ) : 0 ≤ quantMajor n z := by
  unfold quantMajor SineSquareMinSum.truncScale
  exact mul_nonneg (mul_nonneg (quant_coeff_nonneg _) (quant_coeff_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (le_min (by norm_num) (by positivity)))

private theorem quantMajor_summable (n : ℕ) : Summable (quantMajor n) := by
  apply coeff_min_summable.of_nonneg_of_le (quantMajor_nonneg n)
  intro z
  unfold quantMajor SineSquareMinSum.truncScale
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (quant_coeff_nonneg _) (quant_coeff_nonneg _))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (min_le_left 1 (((min (z.1+1) (z.2+1):ℕ):ℝ)/(n:ℝ))) (Nat.cast_nonneg _)

private theorem quantError_major (n : ℕ) (hn : 0<n) (z : ℕ×ℕ) :
    ‖thirdErrorTerm n z‖ ≤ quantMajor n z * 5 := by
  have h := truncScale_mono n (Nat.cast_nonneg (α:=ℝ) (reducedH z)) (quant_hmin z)
  calc
    _ ≤ coeff z.1*coeff z.2*5*((reducedH z:ℝ)*min 1 ((reducedH z:ℝ)/(n:ℝ))) :=
      quantError_bound n hn z
    _ ≤ coeff z.1*coeff z.2*5*(((min (z.1+1) (z.2+1):ℕ):ℝ)*
      min 1 (((min (z.1+1) (z.2+1):ℕ):ℝ)/(n:ℝ))) :=
      mul_le_mul_of_nonneg_left h (by positivity [quant_coeff_nonneg z.1,quant_coeff_nonneg z.2])
    _ = _ := by unfold quantMajor SineSquareMinSum.truncScale; ring

/-- Explicit quantitative third-order expansion of the actual squared error:
the scaled residual is at most (40 H_n+20)/(π² n), with H_n the harmonic sum. -/
theorem actualThirdResidual_quantitative (n : ℕ) (hn : 0<n) :
    |actualThirdResidual n| ≤ (40*SineSquareMinSum.harmonicPartial n+20)/(Real.pi^2*(n:ℝ)) := by
  rw [actualThirdResidual_eq_tsum n hn,← Real.norm_eq_abs]
  have hS := (quantMajor_summable n).mul_right 5
  have ht := hS.of_nonneg_of_le (fun z => norm_nonneg (thirdErrorTerm n z)) (quantError_major n hn)
  calc
    _ ≤ ∑' z, ‖thirdErrorTerm n z‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' z, quantMajor n z*5 := ht.tsum_le_tsum (quantError_major n hn) hS
    _ = (∑' z, quantMajor n z)*5 := (quantMajor_summable n).tsum_mul_right _
    _ ≤ ((8*SineSquareMinSum.harmonicPartial n+4)/(Real.pi^2*(n:ℝ)))*5 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact SineSquareMinSum.weighted_truncated_min_bound hn
    _ = _ := by ring

#print axioms actualThirdResidual_quantitative
end SineSquareTail
