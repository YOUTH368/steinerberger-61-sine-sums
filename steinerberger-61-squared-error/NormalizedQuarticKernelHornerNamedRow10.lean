/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow10Chunk0
import NormalizedQuarticKernelHornerNamedRow10Chunk4
import NormalizedQuarticKernelHornerNamedRow10Chunk8
import NormalizedQuarticKernelHornerNamedRow10Chunk12
import NormalizedQuarticKernelHornerNamedRow10Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked10 : ∀ i : Fin 17, kernelCoarsePointHornerOK 10 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked10_0
  · exact kernelHornerPointChecked10_1
  · exact kernelHornerPointChecked10_2
  · exact kernelHornerPointChecked10_3
  · exact kernelHornerPointChecked10_4
  · exact kernelHornerPointChecked10_5
  · exact kernelHornerPointChecked10_6
  · exact kernelHornerPointChecked10_7
  · exact kernelHornerPointChecked10_8
  · exact kernelHornerPointChecked10_9
  · exact kernelHornerPointChecked10_10
  · exact kernelHornerPointChecked10_11
  · exact kernelHornerPointChecked10_12
  · exact kernelHornerPointChecked10_13
  · exact kernelHornerPointChecked10_14
  · exact kernelHornerPointChecked10_15
  · exact kernelHornerPointChecked10_16
#print axioms kernelHornerNamedRowChecked10
end NormalizedQuarticGap
