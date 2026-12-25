/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked5_0 : kernelCoarsePointHornerOK 5 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_1 : kernelCoarsePointHornerOK 5 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_2 : kernelCoarsePointHornerOK 5 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_3 : kernelCoarsePointHornerOK 5 3 := by decide

theorem kernelHornerNamedRow5Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 5 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked5_0
  · exact kernelHornerPointChecked5_1
  · exact kernelHornerPointChecked5_2
  · exact kernelHornerPointChecked5_3
#print axioms kernelHornerNamedRow5Chunk0
end NormalizedQuarticGap
