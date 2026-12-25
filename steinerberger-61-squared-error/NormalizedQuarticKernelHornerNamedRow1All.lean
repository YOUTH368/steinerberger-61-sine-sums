/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap

set_option profiler true in
theorem kernelHornerPointChecked1_0 : kernelCoarsePointHornerOK 1 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_1 : kernelCoarsePointHornerOK 1 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_2 : kernelCoarsePointHornerOK 1 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_3 : kernelCoarsePointHornerOK 1 3 := by decide

theorem kernelHornerNamedRow1Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 1 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked1_0
  · exact kernelHornerPointChecked1_1
  · exact kernelHornerPointChecked1_2
  · exact kernelHornerPointChecked1_3
#print axioms kernelHornerNamedRow1Chunk0

set_option profiler true in
theorem kernelHornerPointChecked1_4 : kernelCoarsePointHornerOK 1 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_5 : kernelCoarsePointHornerOK 1 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_6 : kernelCoarsePointHornerOK 1 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_7 : kernelCoarsePointHornerOK 1 7 := by decide

theorem kernelHornerNamedRow1Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 1 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked1_4
  · exact kernelHornerPointChecked1_5
  · exact kernelHornerPointChecked1_6
  · exact kernelHornerPointChecked1_7
#print axioms kernelHornerNamedRow1Chunk4

set_option profiler true in
theorem kernelHornerPointChecked1_8 : kernelCoarsePointHornerOK 1 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_9 : kernelCoarsePointHornerOK 1 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_10 : kernelCoarsePointHornerOK 1 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_11 : kernelCoarsePointHornerOK 1 11 := by decide

theorem kernelHornerNamedRow1Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 1 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked1_8
  · exact kernelHornerPointChecked1_9
  · exact kernelHornerPointChecked1_10
  · exact kernelHornerPointChecked1_11
#print axioms kernelHornerNamedRow1Chunk8

set_option profiler true in
theorem kernelHornerPointChecked1_12 : kernelCoarsePointHornerOK 1 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_13 : kernelCoarsePointHornerOK 1 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_14 : kernelCoarsePointHornerOK 1 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked1_15 : kernelCoarsePointHornerOK 1 15 := by decide

theorem kernelHornerNamedRow1Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 1 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked1_12
  · exact kernelHornerPointChecked1_13
  · exact kernelHornerPointChecked1_14
  · exact kernelHornerPointChecked1_15
#print axioms kernelHornerNamedRow1Chunk12

set_option profiler true in
theorem kernelHornerPointChecked1_16 : kernelCoarsePointHornerOK 1 16 := by decide

theorem kernelHornerNamedRow1Chunk16 : ∀ i : Fin 1, kernelCoarsePointHornerOK 1 (16+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked1_16
#print axioms kernelHornerNamedRow1Chunk16

theorem kernelHornerNamedRowChecked1 : ∀ i : Fin 17, kernelCoarsePointHornerOK 1 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked1_0
  · exact kernelHornerPointChecked1_1
  · exact kernelHornerPointChecked1_2
  · exact kernelHornerPointChecked1_3
  · exact kernelHornerPointChecked1_4
  · exact kernelHornerPointChecked1_5
  · exact kernelHornerPointChecked1_6
  · exact kernelHornerPointChecked1_7
  · exact kernelHornerPointChecked1_8
  · exact kernelHornerPointChecked1_9
  · exact kernelHornerPointChecked1_10
  · exact kernelHornerPointChecked1_11
  · exact kernelHornerPointChecked1_12
  · exact kernelHornerPointChecked1_13
  · exact kernelHornerPointChecked1_14
  · exact kernelHornerPointChecked1_15
  · exact kernelHornerPointChecked1_16
#print axioms kernelHornerNamedRowChecked1
end NormalizedQuarticGap
