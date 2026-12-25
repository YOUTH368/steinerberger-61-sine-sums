/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked6_4 : kernelCoarsePointHornerOK 6 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_5 : kernelCoarsePointHornerOK 6 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_6 : kernelCoarsePointHornerOK 6 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_7 : kernelCoarsePointHornerOK 6 7 := by decide

theorem kernelHornerNamedRow6Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 6 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked6_4
  · exact kernelHornerPointChecked6_5
  · exact kernelHornerPointChecked6_6
  · exact kernelHornerPointChecked6_7
#print axioms kernelHornerNamedRow6Chunk4
end NormalizedQuarticGap
