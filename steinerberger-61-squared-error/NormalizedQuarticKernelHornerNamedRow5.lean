/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow5Chunk0
import NormalizedQuarticKernelHornerNamedRow5Chunk4
import NormalizedQuarticKernelHornerNamedRow5Chunk8
import NormalizedQuarticKernelHornerNamedRow5Chunk12
import NormalizedQuarticKernelHornerNamedRow5Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked5 : ∀ i : Fin 17, kernelCoarsePointHornerOK 5 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked5_0
  · exact kernelHornerPointChecked5_1
  · exact kernelHornerPointChecked5_2
  · exact kernelHornerPointChecked5_3
  · exact kernelHornerPointChecked5_4
  · exact kernelHornerPointChecked5_5
  · exact kernelHornerPointChecked5_6
  · exact kernelHornerPointChecked5_7
  · exact kernelHornerPointChecked5_8
  · exact kernelHornerPointChecked5_9
  · exact kernelHornerPointChecked5_10
  · exact kernelHornerPointChecked5_11
  · exact kernelHornerPointChecked5_12
  · exact kernelHornerPointChecked5_13
  · exact kernelHornerPointChecked5_14
  · exact kernelHornerPointChecked5_15
  · exact kernelHornerPointChecked5_16
#print axioms kernelHornerNamedRowChecked5
end NormalizedQuarticGap
