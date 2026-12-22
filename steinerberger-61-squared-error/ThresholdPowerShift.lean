/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
set_option warningAsError true
noncomputable section
open Set
namespace SineGeneralP

theorem inverse_power_shift_bound {β y : ℝ} (hβ : 0<β)
    (hy : y ∈ Icc (1/2:ℝ) 2) :
    |y^(-β)-1|≤β*2^(β+1)*|y-1| := by
  let f (z : ℝ) := z^(-β)
  let g (z : ℝ) := (-β)*z^(-β-1)
  have hd : ∀ z∈Icc (1/2:ℝ) 2, HasDerivWithinAt f (g z) (Icc (1/2:ℝ) 2) z := by
    intro z hz
    have hz0 : 0<z := by linarith [hz.1]
    exact (Real.hasDerivAt_rpow_const (p:=-β) (Or.inl hz0.ne')).hasDerivWithinAt
  have hbound : ∀ z∈Icc (1/2:ℝ) 2, ‖g z‖≤β*2^(β+1) := by
    intro z hz
    have hz0 : 0<z := by linarith [hz.1]
    have he : (1/2:ℝ)^(-β-1)=2^(β+1) := by
      rw [show -β-1=-(β+1) by ring,Real.rpow_neg (by norm_num : 0≤(1/2:ℝ)),
        Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2),Real.one_rpow]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (β+1)).ne']
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hβ.le,abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← he]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hz.1 (by linarith)
  have h := (convex_Icc (1/2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (show (1:ℝ)∈Icc (1/2:ℝ) 2 by norm_num [mem_Icc]) hy
  simpa only [f,Real.norm_eq_abs,Real.one_rpow] using h

#print axioms inverse_power_shift_bound
end SineGeneralP
