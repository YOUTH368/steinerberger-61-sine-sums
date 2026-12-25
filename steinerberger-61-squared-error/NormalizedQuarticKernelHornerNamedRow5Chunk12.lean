/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked5_12 : kernelCoarsePointHornerOK 5 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_13 : kernelCoarsePointHornerOK 5 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_14 : kernelCoarsePointHornerOK 5 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked5_15 : kernelCoarsePointHornerOK 5 15 := by decide

theorem kernelHornerNamedRow5Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 5 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked5_12
  · exact kernelHornerPointChecked5_13
  · exact kernelHornerPointChecked5_14
  · exact kernelHornerPointChecked5_15
#print axioms kernelHornerNamedRow5Chunk12
end NormalizedQuarticGap
