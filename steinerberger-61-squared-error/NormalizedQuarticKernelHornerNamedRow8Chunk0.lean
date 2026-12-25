/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked8_0 : kernelCoarsePointHornerOK 8 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_1 : kernelCoarsePointHornerOK 8 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_2 : kernelCoarsePointHornerOK 8 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_3 : kernelCoarsePointHornerOK 8 3 := by decide

theorem kernelHornerNamedRow8Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 8 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked8_0
  · exact kernelHornerPointChecked8_1
  · exact kernelHornerPointChecked8_2
  · exact kernelHornerPointChecked8_3
#print axioms kernelHornerNamedRow8Chunk0
end NormalizedQuarticGap
