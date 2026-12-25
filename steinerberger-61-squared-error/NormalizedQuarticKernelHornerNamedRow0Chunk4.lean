/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked0_4 : kernelCoarsePointHornerOK 0 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_5 : kernelCoarsePointHornerOK 0 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_6 : kernelCoarsePointHornerOK 0 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked0_7 : kernelCoarsePointHornerOK 0 7 := by decide

theorem kernelHornerNamedRow0Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 0 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked0_4
  · exact kernelHornerPointChecked0_5
  · exact kernelHornerPointChecked0_6
  · exact kernelHornerPointChecked0_7
#print axioms kernelHornerNamedRow0Chunk4
end NormalizedQuarticGap
