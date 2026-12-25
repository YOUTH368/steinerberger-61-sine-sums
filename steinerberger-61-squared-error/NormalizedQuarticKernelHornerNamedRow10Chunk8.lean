/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked10_8 : kernelCoarsePointHornerOK 10 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_9 : kernelCoarsePointHornerOK 10 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_10 : kernelCoarsePointHornerOK 10 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_11 : kernelCoarsePointHornerOK 10 11 := by decide

theorem kernelHornerNamedRow10Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 10 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked10_8
  · exact kernelHornerPointChecked10_9
  · exact kernelHornerPointChecked10_10
  · exact kernelHornerPointChecked10_11
#print axioms kernelHornerNamedRow10Chunk8
end NormalizedQuarticGap
