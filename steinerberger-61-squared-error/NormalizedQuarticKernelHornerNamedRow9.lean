/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow9Chunk0
import NormalizedQuarticKernelHornerNamedRow9Chunk4
import NormalizedQuarticKernelHornerNamedRow9Chunk8
import NormalizedQuarticKernelHornerNamedRow9Chunk12
import NormalizedQuarticKernelHornerNamedRow9Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked9 : ∀ i : Fin 17, kernelCoarsePointHornerOK 9 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked9_0
  · exact kernelHornerPointChecked9_1
  · exact kernelHornerPointChecked9_2
  · exact kernelHornerPointChecked9_3
  · exact kernelHornerPointChecked9_4
  · exact kernelHornerPointChecked9_5
  · exact kernelHornerPointChecked9_6
  · exact kernelHornerPointChecked9_7
  · exact kernelHornerPointChecked9_8
  · exact kernelHornerPointChecked9_9
  · exact kernelHornerPointChecked9_10
  · exact kernelHornerPointChecked9_11
  · exact kernelHornerPointChecked9_12
  · exact kernelHornerPointChecked9_13
  · exact kernelHornerPointChecked9_14
  · exact kernelHornerPointChecked9_15
  · exact kernelHornerPointChecked9_16
#print axioms kernelHornerNamedRowChecked9
end NormalizedQuarticGap
