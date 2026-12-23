/- SPDX-License-Identifier: MIT -/
import SharpDiagonalWeightedBoundJoined
import BLConstantSeries
set_option warningAsError true
noncomputable section
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem sharpDiagonalCoeff_term (i : ℕ) :
    sharpDiagonalCoeff i = (16/Real.pi^2)*BLConstantSeries.term i := by
  unfold sharpDiagonalCoeff coeff BLConstantSeries.term
  have hpos : 0<(i:ℝ)+1 := by positivity
  have hden : 0<4*((i:ℝ)+1)^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  field_simp [Real.pi_ne_zero,hpos.ne',hden.ne']
  ring

/-- The closed form of the actual diagonal BL candidate constant.
This identifies the series, not on its own the full norm limit. -/
theorem sharpBLConstant_closed :
    sharpBLConstant=(6-8*Real.log 2)/Real.pi^4 := by
  unfold sharpBLConstant
  simp_rw [sharpDiagonalCoeff_term]
  rw [tsum_mul_left,BLConstantSeries.hasSum_term.tsum_eq]
  field_simp [Real.pi_ne_zero]
  ring
#print axioms sharpBLConstant_closed
end SineSharpLower
