/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarsePointLogFast
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
theorem coarsePointLogFastRow15 : ∀ i : Fin 17, coarsePointLogFastOK 15 i.val := by decide
theorem coarsePointRowChecked15 : ∀ i : Fin 17, coarsePointOK 15 i.val :=
  fun i => coarsePointOK_of_logFast 15 i.val (coarsePointLogFastRow15 i)
#print axioms coarsePointRowChecked15
end NormalizedQuarticGap
