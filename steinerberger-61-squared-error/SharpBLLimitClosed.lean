/- SPDX-License-Identifier: MIT -/
import SharpBLLimitMasked
import SharpBLConstantClosed
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSharpLower

/-- Exact closed-form bounded-Lipschitz norm asymptotic for the actual
centered squared-error measure relative to its limiting atomic measure. -/
theorem actual_BL_norm_exact_limit_closed :
    Tendsto (fun n : ℕ=>((n:ℝ)/Real.log (n:ℝ))*actualBLNorm n) atTop
      (𝓝 ((6-8*Real.log 2)/Real.pi^4)) := by
  rw [← sharpBLConstant_closed]
  exact actual_BL_norm_exact_limit

#print axioms actual_BL_norm_exact_limit_closed
end SineSharpLower
