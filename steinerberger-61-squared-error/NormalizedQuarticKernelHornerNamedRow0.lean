/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow0Chunk0
import NormalizedQuarticKernelHornerNamedRow0Chunk4
import NormalizedQuarticKernelHornerNamedRow0Chunk8
import NormalizedQuarticKernelHornerNamedRow0Chunk12
import NormalizedQuarticKernelHornerNamedRow0Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked0 : ∀ i : Fin 17, kernelCoarsePointHornerOK 0 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked0_0
  · exact kernelHornerPointChecked0_1
  · exact kernelHornerPointChecked0_2
  · exact kernelHornerPointChecked0_3
  · exact kernelHornerPointChecked0_4
  · exact kernelHornerPointChecked0_5
  · exact kernelHornerPointChecked0_6
  · exact kernelHornerPointChecked0_7
  · exact kernelHornerPointChecked0_8
  · exact kernelHornerPointChecked0_9
  · exact kernelHornerPointChecked0_10
  · exact kernelHornerPointChecked0_11
  · exact kernelHornerPointChecked0_12
  · exact kernelHornerPointChecked0_13
  · exact kernelHornerPointChecked0_14
  · exact kernelHornerPointChecked0_15
  · exact kernelHornerPointChecked0_16
#print axioms kernelHornerNamedRowChecked0
end NormalizedQuarticGap
