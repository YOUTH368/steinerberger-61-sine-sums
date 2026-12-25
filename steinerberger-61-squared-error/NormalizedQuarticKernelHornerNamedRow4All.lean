/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap

set_option profiler true in
theorem kernelHornerPointChecked4_0 : kernelCoarsePointHornerOK 4 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_1 : kernelCoarsePointHornerOK 4 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_2 : kernelCoarsePointHornerOK 4 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_3 : kernelCoarsePointHornerOK 4 3 := by decide

theorem kernelHornerNamedRow4Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 4 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked4_0
  · exact kernelHornerPointChecked4_1
  · exact kernelHornerPointChecked4_2
  · exact kernelHornerPointChecked4_3
#print axioms kernelHornerNamedRow4Chunk0

set_option profiler true in
theorem kernelHornerPointChecked4_4 : kernelCoarsePointHornerOK 4 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_5 : kernelCoarsePointHornerOK 4 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_6 : kernelCoarsePointHornerOK 4 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_7 : kernelCoarsePointHornerOK 4 7 := by decide

theorem kernelHornerNamedRow4Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 4 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked4_4
  · exact kernelHornerPointChecked4_5
  · exact kernelHornerPointChecked4_6
  · exact kernelHornerPointChecked4_7
#print axioms kernelHornerNamedRow4Chunk4

set_option profiler true in
theorem kernelHornerPointChecked4_8 : kernelCoarsePointHornerOK 4 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_9 : kernelCoarsePointHornerOK 4 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_10 : kernelCoarsePointHornerOK 4 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_11 : kernelCoarsePointHornerOK 4 11 := by decide

theorem kernelHornerNamedRow4Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 4 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked4_8
  · exact kernelHornerPointChecked4_9
  · exact kernelHornerPointChecked4_10
  · exact kernelHornerPointChecked4_11
#print axioms kernelHornerNamedRow4Chunk8

set_option profiler true in
theorem kernelHornerPointChecked4_12 : kernelCoarsePointHornerOK 4 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_13 : kernelCoarsePointHornerOK 4 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_14 : kernelCoarsePointHornerOK 4 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked4_15 : kernelCoarsePointHornerOK 4 15 := by decide

theorem kernelHornerNamedRow4Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 4 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked4_12
  · exact kernelHornerPointChecked4_13
  · exact kernelHornerPointChecked4_14
  · exact kernelHornerPointChecked4_15
#print axioms kernelHornerNamedRow4Chunk12

set_option profiler true in
theorem kernelHornerPointChecked4_16 : kernelCoarsePointHornerOK 4 16 := by decide

theorem kernelHornerNamedRow4Chunk16 : ∀ i : Fin 1, kernelCoarsePointHornerOK 4 (16+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked4_16
#print axioms kernelHornerNamedRow4Chunk16

theorem kernelHornerNamedRowChecked4 : ∀ i : Fin 17, kernelCoarsePointHornerOK 4 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked4_0
  · exact kernelHornerPointChecked4_1
  · exact kernelHornerPointChecked4_2
  · exact kernelHornerPointChecked4_3
  · exact kernelHornerPointChecked4_4
  · exact kernelHornerPointChecked4_5
  · exact kernelHornerPointChecked4_6
  · exact kernelHornerPointChecked4_7
  · exact kernelHornerPointChecked4_8
  · exact kernelHornerPointChecked4_9
  · exact kernelHornerPointChecked4_10
  · exact kernelHornerPointChecked4_11
  · exact kernelHornerPointChecked4_12
  · exact kernelHornerPointChecked4_13
  · exact kernelHornerPointChecked4_14
  · exact kernelHornerPointChecked4_15
  · exact kernelHornerPointChecked4_16
#print axioms kernelHornerNamedRowChecked4
end NormalizedQuarticGap
