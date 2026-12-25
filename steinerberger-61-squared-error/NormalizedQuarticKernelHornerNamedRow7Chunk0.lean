/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked7_0 : kernelCoarsePointHornerOK 7 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_1 : kernelCoarsePointHornerOK 7 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_2 : kernelCoarsePointHornerOK 7 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_3 : kernelCoarsePointHornerOK 7 3 := by decide

theorem kernelHornerNamedRow7Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 7 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked7_0
  · exact kernelHornerPointChecked7_1
  · exact kernelHornerPointChecked7_2
  · exact kernelHornerPointChecked7_3
#print axioms kernelHornerNamedRow7Chunk0
end NormalizedQuarticGap
