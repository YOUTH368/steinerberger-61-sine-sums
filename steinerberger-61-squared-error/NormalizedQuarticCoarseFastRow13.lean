/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarsePointLogFast
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
theorem coarsePointLogFastRow13 : ∀ i : Fin 17, coarsePointLogFastOK 13 i.val := by decide
theorem coarsePointRowChecked13 : ∀ i : Fin 17, coarsePointOK 13 i.val :=
  fun i => coarsePointOK_of_logFast 13 i.val (coarsePointLogFastRow13 i)
#print axioms coarsePointRowChecked13
end NormalizedQuarticGap
