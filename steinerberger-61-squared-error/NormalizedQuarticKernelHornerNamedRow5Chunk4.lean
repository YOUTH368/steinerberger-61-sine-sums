/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked5_4 : kernelCoarsePointHornerOK 5 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_5 : kernelCoarsePointHornerOK 5 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_6 : kernelCoarsePointHornerOK 5 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_7 : kernelCoarsePointHornerOK 5 7 := by decide

theorem kernelHornerNamedRow5Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 5 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked5_4
  · exact kernelHornerPointChecked5_5
  · exact kernelHornerPointChecked5_6
  · exact kernelHornerPointChecked5_7
#print axioms kernelHornerNamedRow5Chunk4
end NormalizedQuarticGap
