/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked0_12 : kernelCoarsePointHornerOK 0 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_13 : kernelCoarsePointHornerOK 0 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_14 : kernelCoarsePointHornerOK 0 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_15 : kernelCoarsePointHornerOK 0 15 := by decide

theorem kernelHornerNamedRow0Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 0 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked0_12
  · exact kernelHornerPointChecked0_13
  · exact kernelHornerPointChecked0_14
  · exact kernelHornerPointChecked0_15
#print axioms kernelHornerNamedRow0Chunk12
end NormalizedQuarticGap
