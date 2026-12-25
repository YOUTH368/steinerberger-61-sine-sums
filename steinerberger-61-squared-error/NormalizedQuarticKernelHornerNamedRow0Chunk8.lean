/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked0_8 : kernelCoarsePointHornerOK 0 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_9 : kernelCoarsePointHornerOK 0 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_10 : kernelCoarsePointHornerOK 0 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_11 : kernelCoarsePointHornerOK 0 11 := by decide

theorem kernelHornerNamedRow0Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 0 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked0_8
  · exact kernelHornerPointChecked0_9
  · exact kernelHornerPointChecked0_10
  · exact kernelHornerPointChecked0_11
#print axioms kernelHornerNamedRow0Chunk8
end NormalizedQuarticGap
