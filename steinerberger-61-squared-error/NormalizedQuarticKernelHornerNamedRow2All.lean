/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap

set_option profiler true in
theorem kernelHornerPointChecked2_0 : kernelCoarsePointHornerOK 2 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_1 : kernelCoarsePointHornerOK 2 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_2 : kernelCoarsePointHornerOK 2 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_3 : kernelCoarsePointHornerOK 2 3 := by decide

theorem kernelHornerNamedRow2Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 2 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked2_0
  · exact kernelHornerPointChecked2_1
  · exact kernelHornerPointChecked2_2
  · exact kernelHornerPointChecked2_3
#print axioms kernelHornerNamedRow2Chunk0

set_option profiler true in
theorem kernelHornerPointChecked2_4 : kernelCoarsePointHornerOK 2 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_5 : kernelCoarsePointHornerOK 2 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_6 : kernelCoarsePointHornerOK 2 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_7 : kernelCoarsePointHornerOK 2 7 := by decide

theorem kernelHornerNamedRow2Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 2 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked2_4
  · exact kernelHornerPointChecked2_5
  · exact kernelHornerPointChecked2_6
  · exact kernelHornerPointChecked2_7
#print axioms kernelHornerNamedRow2Chunk4

set_option profiler true in
theorem kernelHornerPointChecked2_8 : kernelCoarsePointHornerOK 2 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_9 : kernelCoarsePointHornerOK 2 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_10 : kernelCoarsePointHornerOK 2 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_11 : kernelCoarsePointHornerOK 2 11 := by decide

theorem kernelHornerNamedRow2Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 2 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked2_8
  · exact kernelHornerPointChecked2_9
  · exact kernelHornerPointChecked2_10
  · exact kernelHornerPointChecked2_11
#print axioms kernelHornerNamedRow2Chunk8

set_option profiler true in
theorem kernelHornerPointChecked2_12 : kernelCoarsePointHornerOK 2 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_13 : kernelCoarsePointHornerOK 2 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_14 : kernelCoarsePointHornerOK 2 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked2_15 : kernelCoarsePointHornerOK 2 15 := by decide

theorem kernelHornerNamedRow2Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 2 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked2_12
  · exact kernelHornerPointChecked2_13
  · exact kernelHornerPointChecked2_14
  · exact kernelHornerPointChecked2_15
#print axioms kernelHornerNamedRow2Chunk12

set_option profiler true in
theorem kernelHornerPointChecked2_16 : kernelCoarsePointHornerOK 2 16 := by decide

theorem kernelHornerNamedRow2Chunk16 : ∀ i : Fin 1, kernelCoarsePointHornerOK 2 (16+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked2_16
#print axioms kernelHornerNamedRow2Chunk16

theorem kernelHornerNamedRowChecked2 : ∀ i : Fin 17, kernelCoarsePointHornerOK 2 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked2_0
  · exact kernelHornerPointChecked2_1
  · exact kernelHornerPointChecked2_2
  · exact kernelHornerPointChecked2_3
  · exact kernelHornerPointChecked2_4
  · exact kernelHornerPointChecked2_5
  · exact kernelHornerPointChecked2_6
  · exact kernelHornerPointChecked2_7
  · exact kernelHornerPointChecked2_8
  · exact kernelHornerPointChecked2_9
  · exact kernelHornerPointChecked2_10
  · exact kernelHornerPointChecked2_11
  · exact kernelHornerPointChecked2_12
  · exact kernelHornerPointChecked2_13
  · exact kernelHornerPointChecked2_14
  · exact kernelHornerPointChecked2_15
  · exact kernelHornerPointChecked2_16
#print axioms kernelHornerNamedRowChecked2
end NormalizedQuarticGap
