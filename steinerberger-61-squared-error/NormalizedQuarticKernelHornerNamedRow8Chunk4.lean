/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked8_4 : kernelCoarsePointHornerOK 8 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_5 : kernelCoarsePointHornerOK 8 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_6 : kernelCoarsePointHornerOK 8 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_7 : kernelCoarsePointHornerOK 8 7 := by decide

theorem kernelHornerNamedRow8Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 8 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked8_4
  · exact kernelHornerPointChecked8_5
  · exact kernelHornerPointChecked8_6
  · exact kernelHornerPointChecked8_7
#print axioms kernelHornerNamedRow8Chunk4
end NormalizedQuarticGap
