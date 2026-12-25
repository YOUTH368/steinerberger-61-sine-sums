/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarsePointLogFast
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
theorem coarsePointLogFastRow14 : ∀ i : Fin 17, coarsePointLogFastOK 14 i.val := by decide
theorem coarsePointRowChecked14 : ∀ i : Fin 17, coarsePointOK 14 i.val :=
  fun i => coarsePointOK_of_logFast 14 i.val (coarsePointLogFastRow14 i)
#print axioms coarsePointRowChecked14
end NormalizedQuarticGap
