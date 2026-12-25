/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked8_8 : kernelCoarsePointHornerOK 8 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_9 : kernelCoarsePointHornerOK 8 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_10 : kernelCoarsePointHornerOK 8 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_11 : kernelCoarsePointHornerOK 8 11 := by decide

theorem kernelHornerNamedRow8Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 8 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked8_8
  · exact kernelHornerPointChecked8_9
  · exact kernelHornerPointChecked8_10
  · exact kernelHornerPointChecked8_11
#print axioms kernelHornerNamedRow8Chunk8
end NormalizedQuarticGap
