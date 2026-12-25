/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked7_12 : kernelCoarsePointHornerOK 7 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_13 : kernelCoarsePointHornerOK 7 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_14 : kernelCoarsePointHornerOK 7 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked7_15 : kernelCoarsePointHornerOK 7 15 := by decide

theorem kernelHornerNamedRow7Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 7 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked7_12
  · exact kernelHornerPointChecked7_13
  · exact kernelHornerPointChecked7_14
  · exact kernelHornerPointChecked7_15
#print axioms kernelHornerNamedRow7Chunk12
end NormalizedQuarticGap
