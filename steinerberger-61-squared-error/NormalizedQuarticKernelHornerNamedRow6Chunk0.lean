/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked6_0 : kernelCoarsePointHornerOK 6 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_1 : kernelCoarsePointHornerOK 6 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_2 : kernelCoarsePointHornerOK 6 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_3 : kernelCoarsePointHornerOK 6 3 := by decide

theorem kernelHornerNamedRow6Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 6 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked6_0
  · exact kernelHornerPointChecked6_1
  · exact kernelHornerPointChecked6_2
  · exact kernelHornerPointChecked6_3
#print axioms kernelHornerNamedRow6Chunk0
end NormalizedQuarticGap
