/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked6_12 : kernelCoarsePointHornerOK 6 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_13 : kernelCoarsePointHornerOK 6 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_14 : kernelCoarsePointHornerOK 6 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked6_15 : kernelCoarsePointHornerOK 6 15 := by decide

theorem kernelHornerNamedRow6Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 6 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked6_12
  · exact kernelHornerPointChecked6_13
  · exact kernelHornerPointChecked6_14
  · exact kernelHornerPointChecked6_15
#print axioms kernelHornerNamedRow6Chunk12
end NormalizedQuarticGap
