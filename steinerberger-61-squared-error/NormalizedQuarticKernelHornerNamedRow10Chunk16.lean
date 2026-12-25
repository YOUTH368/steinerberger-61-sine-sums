/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked10_16 : kernelCoarsePointHornerOK 10 16 := by decide

theorem kernelHornerNamedRow10Chunk16 : ∀ i : Fin 1, kernelCoarsePointHornerOK 10 (16+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked10_16
#print axioms kernelHornerNamedRow10Chunk16
end NormalizedQuarticGap
