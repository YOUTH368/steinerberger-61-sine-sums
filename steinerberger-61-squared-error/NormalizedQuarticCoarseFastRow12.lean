/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarsePointLogFast
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
theorem coarsePointLogFastRow12 : ∀ i : Fin 17, coarsePointLogFastOK 12 i.val := by decide
theorem coarsePointRowChecked12 : ∀ i : Fin 17, coarsePointOK 12 i.val :=
  fun i => coarsePointOK_of_logFast 12 i.val (coarsePointLogFastRow12 i)
#print axioms coarsePointRowChecked12
end NormalizedQuarticGap
