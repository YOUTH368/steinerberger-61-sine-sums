/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked10_0 : kernelCoarsePointHornerOK 10 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_1 : kernelCoarsePointHornerOK 10 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_2 : kernelCoarsePointHornerOK 10 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_3 : kernelCoarsePointHornerOK 10 3 := by decide

theorem kernelHornerNamedRow10Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 10 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked10_0
  · exact kernelHornerPointChecked10_1
  · exact kernelHornerPointChecked10_2
  · exact kernelHornerPointChecked10_3
#print axioms kernelHornerNamedRow10Chunk0
end NormalizedQuarticGap
