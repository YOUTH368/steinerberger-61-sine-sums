/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked10_4 : kernelCoarsePointHornerOK 10 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_5 : kernelCoarsePointHornerOK 10 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_6 : kernelCoarsePointHornerOK 10 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked10_7 : kernelCoarsePointHornerOK 10 7 := by decide

theorem kernelHornerNamedRow10Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 10 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked10_4
  · exact kernelHornerPointChecked10_5
  · exact kernelHornerPointChecked10_6
  · exact kernelHornerPointChecked10_7
#print axioms kernelHornerNamedRow10Chunk4
end NormalizedQuarticGap
