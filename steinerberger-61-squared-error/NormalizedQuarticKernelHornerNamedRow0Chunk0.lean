/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked0_0 : kernelCoarsePointHornerOK 0 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_1 : kernelCoarsePointHornerOK 0 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_2 : kernelCoarsePointHornerOK 0 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_3 : kernelCoarsePointHornerOK 0 3 := by decide

theorem kernelHornerNamedRow0Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 0 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked0_0
  · exact kernelHornerPointChecked0_1
  · exact kernelHornerPointChecked0_2
  · exact kernelHornerPointChecked0_3
#print axioms kernelHornerNamedRow0Chunk0
end NormalizedQuarticGap
