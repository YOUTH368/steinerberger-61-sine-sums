/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticKernelHornerNamedRow7Chunk0
import NormalizedQuarticKernelHornerNamedRow7Chunk4
import NormalizedQuarticKernelHornerNamedRow7Chunk8
import NormalizedQuarticKernelHornerNamedRow7Chunk12
import NormalizedQuarticKernelHornerNamedRow7Chunk16
set_option warningAsError true
namespace NormalizedQuarticGap
theorem kernelHornerNamedRowChecked7 : ∀ i : Fin 17, kernelCoarsePointHornerOK 7 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked7_0
  · exact kernelHornerPointChecked7_1
  · exact kernelHornerPointChecked7_2
  · exact kernelHornerPointChecked7_3
  · exact kernelHornerPointChecked7_4
  · exact kernelHornerPointChecked7_5
  · exact kernelHornerPointChecked7_6
  · exact kernelHornerPointChecked7_7
  · exact kernelHornerPointChecked7_8
  · exact kernelHornerPointChecked7_9
  · exact kernelHornerPointChecked7_10
  · exact kernelHornerPointChecked7_11
  · exact kernelHornerPointChecked7_12
  · exact kernelHornerPointChecked7_13
  · exact kernelHornerPointChecked7_14
  · exact kernelHornerPointChecked7_15
  · exact kernelHornerPointChecked7_16
#print axioms kernelHornerNamedRowChecked7
end NormalizedQuarticGap
