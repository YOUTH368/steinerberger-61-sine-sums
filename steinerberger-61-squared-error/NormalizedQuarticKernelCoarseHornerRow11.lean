/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelCoarseHornerRowChecked11 : ∀ i : Fin 17, kernelCoarsePointHornerOK 11 i.val := by decide
#print axioms kernelCoarseHornerRowChecked11
end NormalizedQuarticGap
