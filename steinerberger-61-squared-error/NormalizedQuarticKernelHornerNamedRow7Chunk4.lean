/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked7_4 : kernelCoarsePointHornerOK 7 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_5 : kernelCoarsePointHornerOK 7 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_6 : kernelCoarsePointHornerOK 7 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_7 : kernelCoarsePointHornerOK 7 7 := by decide

theorem kernelHornerNamedRow7Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 7 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked7_4
  · exact kernelHornerPointChecked7_5
  · exact kernelHornerPointChecked7_6
  · exact kernelHornerPointChecked7_7
#print axioms kernelHornerNamedRow7Chunk4
end NormalizedQuarticGap
