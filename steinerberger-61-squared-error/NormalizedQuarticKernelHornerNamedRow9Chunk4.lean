/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked9_4 : kernelCoarsePointHornerOK 9 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_5 : kernelCoarsePointHornerOK 9 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_6 : kernelCoarsePointHornerOK 9 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_7 : kernelCoarsePointHornerOK 9 7 := by decide

theorem kernelHornerNamedRow9Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 9 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked9_4
  · exact kernelHornerPointChecked9_5
  · exact kernelHornerPointChecked9_6
  · exact kernelHornerPointChecked9_7
#print axioms kernelHornerNamedRow9Chunk4
end NormalizedQuarticGap
