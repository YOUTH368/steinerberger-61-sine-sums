/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked5_8 : kernelCoarsePointHornerOK 5 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_9 : kernelCoarsePointHornerOK 5 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_10 : kernelCoarsePointHornerOK 5 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_11 : kernelCoarsePointHornerOK 5 11 := by decide

theorem kernelHornerNamedRow5Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 5 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked5_8
  · exact kernelHornerPointChecked5_9
  · exact kernelHornerPointChecked5_10
  · exact kernelHornerPointChecked5_11
#print axioms kernelHornerNamedRow5Chunk8
end NormalizedQuarticGap
