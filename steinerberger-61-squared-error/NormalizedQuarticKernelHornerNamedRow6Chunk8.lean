/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked6_8 : kernelCoarsePointHornerOK 6 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_9 : kernelCoarsePointHornerOK 6 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_10 : kernelCoarsePointHornerOK 6 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_11 : kernelCoarsePointHornerOK 6 11 := by decide

theorem kernelHornerNamedRow6Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 6 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked6_8
  · exact kernelHornerPointChecked6_9
  · exact kernelHornerPointChecked6_10
  · exact kernelHornerPointChecked6_11
#print axioms kernelHornerNamedRow6Chunk8
end NormalizedQuarticGap
