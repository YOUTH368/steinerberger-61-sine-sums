/- SPDX-License-Identifier: MIT -/
import SharpBLLimitAssembly
import SharpDiagonalTailMasked
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSharpLower

/-- All actual diagonal-tail requirements, with no further assumptions. -/
theorem actual_BL_diagonal_tail_control :
    BLDiagonalTailControl diagonalTailBoundMasked diagonalTailLimitMasked :=
  ⟨scaled_diagonal_tail_masked_bound,diagonalTailBoundMasked_tendsto,diagonalTailLimitMasked_tendsto_zero⟩

/-- Exact bounded-Lipschitz norm asymptotic for the actual centered
squared-error measure versus the limiting atomic measure, using the
sum of the supremum norm and the Lipschitz seminorm. -/
theorem actual_BL_norm_exact_limit :
    Tendsto (fun n : ℕ=>blScale n*actualBLNorm n) atTop (𝓝 sharpBLConstant) :=
  actual_BL_norm_limit_of_tail diagonalTailBoundMasked diagonalTailLimitMasked actual_BL_diagonal_tail_control

#print axioms actual_BL_diagonal_tail_control
#print axioms actual_BL_norm_exact_limit
end SineSharpLower
