/- SPDX-License-Identifier: MIT -/
import SharpBLConstantClosed
set_option warningAsError true
noncomputable section
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem sharpBLConstant_pos : 0<sharpBLConstant := by
  have h0 : 0<sharpDiagonalCoeff 0 := by
    unfold sharpDiagonalCoeff coeff
    norm_num
    positivity
  have hs := sharpDiagonalCoeff_summable.le_tsum 0 (fun j _=>diagonalCoeff_nonneg j)
  unfold sharpBLConstant
  exact div_pos (h0.trans_le hs) (by positivity)

theorem sharpBLConstant_closed_pos : 0<(6-8*Real.log 2)/Real.pi^4 := by
  rw [← sharpBLConstant_closed]
  exact sharpBLConstant_pos

#print axioms sharpBLConstant_pos
#print axioms sharpBLConstant_closed_pos
end SineSharpLower
