/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap
set_option profiler true in
theorem kernelHornerPointChecked8_16 : kernelCoarsePointHornerOK 8 16 := by decide

theorem kernelHornerNamedRow8Chunk16 : ∀ i : Fin 1, kernelCoarsePointHornerOK 8 (16+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked8_16
#print axioms kernelHornerNamedRow8Chunk16
end NormalizedQuarticGap
