/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked9_8 : kernelCoarsePointHornerOK 9 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_9 : kernelCoarsePointHornerOK 9 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_10 : kernelCoarsePointHornerOK 9 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked9_11 : kernelCoarsePointHornerOK 9 11 := by decide

theorem kernelHornerNamedRow9Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 9 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked9_8
  · exact kernelHornerPointChecked9_9
  · exact kernelHornerPointChecked9_10
  · exact kernelHornerPointChecked9_11
#print axioms kernelHornerNamedRow9Chunk8
end NormalizedQuarticGap
