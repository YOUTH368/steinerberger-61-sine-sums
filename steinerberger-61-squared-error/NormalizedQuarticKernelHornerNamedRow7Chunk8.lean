/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked7_8 : kernelCoarsePointHornerOK 7 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_9 : kernelCoarsePointHornerOK 7 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_10 : kernelCoarsePointHornerOK 7 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_11 : kernelCoarsePointHornerOK 7 11 := by decide

theorem kernelHornerNamedRow7Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 7 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked7_8
  · exact kernelHornerPointChecked7_9
  · exact kernelHornerPointChecked7_10
  · exact kernelHornerPointChecked7_11
#print axioms kernelHornerNamedRow7Chunk8
end NormalizedQuarticGap
