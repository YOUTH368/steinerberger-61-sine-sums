/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked9_12 : kernelCoarsePointHornerOK 9 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_13 : kernelCoarsePointHornerOK 9 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_14 : kernelCoarsePointHornerOK 9 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_15 : kernelCoarsePointHornerOK 9 15 := by decide

theorem kernelHornerNamedRow9Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 9 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked9_12
  · exact kernelHornerPointChecked9_13
  · exact kernelHornerPointChecked9_14
  · exact kernelHornerPointChecked9_15
#print axioms kernelHornerNamedRow9Chunk12
end NormalizedQuarticGap
