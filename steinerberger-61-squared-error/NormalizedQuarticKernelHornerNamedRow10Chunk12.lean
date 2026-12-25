/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked10_12 : kernelCoarsePointHornerOK 10 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_13 : kernelCoarsePointHornerOK 10 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_14 : kernelCoarsePointHornerOK 10 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_15 : kernelCoarsePointHornerOK 10 15 := by decide

theorem kernelHornerNamedRow10Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 10 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked10_12
  · exact kernelHornerPointChecked10_13
  · exact kernelHornerPointChecked10_14
  · exact kernelHornerPointChecked10_15
#print axioms kernelHornerNamedRow10Chunk12
end NormalizedQuarticGap
