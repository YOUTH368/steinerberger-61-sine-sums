/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow8Chunk0
import NormalizedQuarticKernelHornerNamedRow8Chunk4
import NormalizedQuarticKernelHornerNamedRow8Chunk8
import NormalizedQuarticKernelHornerNamedRow8Chunk12
import NormalizedQuarticKernelHornerNamedRow8Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked8 : ∀ i : Fin 17, kernelCoarsePointHornerOK 8 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked8_0
  · exact kernelHornerPointChecked8_1
  · exact kernelHornerPointChecked8_2
  · exact kernelHornerPointChecked8_3
  · exact kernelHornerPointChecked8_4
  · exact kernelHornerPointChecked8_5
  · exact kernelHornerPointChecked8_6
  · exact kernelHornerPointChecked8_7
  · exact kernelHornerPointChecked8_8
  · exact kernelHornerPointChecked8_9
  · exact kernelHornerPointChecked8_10
  · exact kernelHornerPointChecked8_11
  · exact kernelHornerPointChecked8_12
  · exact kernelHornerPointChecked8_13
  · exact kernelHornerPointChecked8_14
  · exact kernelHornerPointChecked8_15
  · exact kernelHornerPointChecked8_16
#print axioms kernelHornerNamedRowChecked8
end NormalizedQuarticGap
