/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked9_0 : kernelCoarsePointHornerOK 9 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_1 : kernelCoarsePointHornerOK 9 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_2 : kernelCoarsePointHornerOK 9 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_3 : kernelCoarsePointHornerOK 9 3 := by decide

theorem kernelHornerNamedRow9Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 9 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked9_0
  · exact kernelHornerPointChecked9_1
  · exact kernelHornerPointChecked9_2
  · exact kernelHornerPointChecked9_3
#print axioms kernelHornerNamedRow9Chunk0
end NormalizedQuarticGap
