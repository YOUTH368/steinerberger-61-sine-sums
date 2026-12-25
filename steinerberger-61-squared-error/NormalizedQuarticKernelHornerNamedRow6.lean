/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow6Chunk0
import NormalizedQuarticKernelHornerNamedRow6Chunk4
import NormalizedQuarticKernelHornerNamedRow6Chunk8
import NormalizedQuarticKernelHornerNamedRow6Chunk12
import NormalizedQuarticKernelHornerNamedRow6Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked6 : ∀ i : Fin 17, kernelCoarsePointHornerOK 6 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked6_0
  · exact kernelHornerPointChecked6_1
  · exact kernelHornerPointChecked6_2
  · exact kernelHornerPointChecked6_3
  · exact kernelHornerPointChecked6_4
  · exact kernelHornerPointChecked6_5
  · exact kernelHornerPointChecked6_6
  · exact kernelHornerPointChecked6_7
  · exact kernelHornerPointChecked6_8
  · exact kernelHornerPointChecked6_9
  · exact kernelHornerPointChecked6_10
  · exact kernelHornerPointChecked6_11
  · exact kernelHornerPointChecked6_12
  · exact kernelHornerPointChecked6_13
  · exact kernelHornerPointChecked6_14
  · exact kernelHornerPointChecked6_15
  · exact kernelHornerPointChecked6_16
#print axioms kernelHornerNamedRowChecked6
end NormalizedQuarticGap
