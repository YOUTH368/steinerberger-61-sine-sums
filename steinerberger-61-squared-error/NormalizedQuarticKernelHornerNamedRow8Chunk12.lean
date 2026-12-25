/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked8_12 : kernelCoarsePointHornerOK 8 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_13 : kernelCoarsePointHornerOK 8 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_14 : kernelCoarsePointHornerOK 8 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked8_15 : kernelCoarsePointHornerOK 8 15 := by decide

theorem kernelHornerNamedRow8Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 8 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked8_12
  · exact kernelHornerPointChecked8_13
  · exact kernelHornerPointChecked8_14
  · exact kernelHornerPointChecked8_15
#print axioms kernelHornerNamedRow8Chunk12
end NormalizedQuarticGap
