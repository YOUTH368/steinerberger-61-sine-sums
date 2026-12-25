/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerKernelPoint
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace NormalizedQuarticGap

set_option profiler true in
theorem kernelHornerPointChecked3_0 : kernelCoarsePointHornerOK 3 0 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_1 : kernelCoarsePointHornerOK 3 1 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_2 : kernelCoarsePointHornerOK 3 2 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_3 : kernelCoarsePointHornerOK 3 3 := by decide

theorem kernelHornerNamedRow3Chunk0 : ∀ i : Fin 4, kernelCoarsePointHornerOK 3 (0+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked3_0
  · exact kernelHornerPointChecked3_1
  · exact kernelHornerPointChecked3_2
  · exact kernelHornerPointChecked3_3
#print axioms kernelHornerNamedRow3Chunk0

set_option profiler true in
theorem kernelHornerPointChecked3_4 : kernelCoarsePointHornerOK 3 4 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_5 : kernelCoarsePointHornerOK 3 5 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_6 : kernelCoarsePointHornerOK 3 6 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_7 : kernelCoarsePointHornerOK 3 7 := by decide

theorem kernelHornerNamedRow3Chunk4 : ∀ i : Fin 4, kernelCoarsePointHornerOK 3 (4+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked3_4
  · exact kernelHornerPointChecked3_5
  · exact kernelHornerPointChecked3_6
  · exact kernelHornerPointChecked3_7
#print axioms kernelHornerNamedRow3Chunk4

set_option profiler true in
theorem kernelHornerPointChecked3_8 : kernelCoarsePointHornerOK 3 8 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_9 : kernelCoarsePointHornerOK 3 9 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_10 : kernelCoarsePointHornerOK 3 10 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_11 : kernelCoarsePointHornerOK 3 11 := by decide

theorem kernelHornerNamedRow3Chunk8 : ∀ i : Fin 4, kernelCoarsePointHornerOK 3 (8+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked3_8
  · exact kernelHornerPointChecked3_9
  · exact kernelHornerPointChecked3_10
  · exact kernelHornerPointChecked3_11
#print axioms kernelHornerNamedRow3Chunk8

set_option profiler true in
theorem kernelHornerPointChecked3_12 : kernelCoarsePointHornerOK 3 12 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_13 : kernelCoarsePointHornerOK 3 13 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_14 : kernelCoarsePointHornerOK 3 14 := by decide
set_option profiler true in
theorem kernelHornerPointChecked3_15 : kernelCoarsePointHornerOK 3 15 := by decide

theorem kernelHornerNamedRow3Chunk12 : ∀ i : Fin 4, kernelCoarsePointHornerOK 3 (12+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked3_12
  · exact kernelHornerPointChecked3_13
  · exact kernelHornerPointChecked3_14
  · exact kernelHornerPointChecked3_15
#print axioms kernelHornerNamedRow3Chunk12

set_option profiler true in
theorem kernelHornerPointChecked3_16 : kernelCoarsePointHornerOK 3 16 := by decide

theorem kernelHornerNamedRow3Chunk16 : ∀ i : Fin 1, kernelCoarsePointHornerOK 3 (16+i.val) := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked3_16
#print axioms kernelHornerNamedRow3Chunk16

theorem kernelHornerNamedRowChecked3 : ∀ i : Fin 17, kernelCoarsePointHornerOK 3 i.val := by
  intro i
  fin_cases i
  · exact kernelHornerPointChecked3_0
  · exact kernelHornerPointChecked3_1
  · exact kernelHornerPointChecked3_2
  · exact kernelHornerPointChecked3_3
  · exact kernelHornerPointChecked3_4
  · exact kernelHornerPointChecked3_5
  · exact kernelHornerPointChecked3_6
  · exact kernelHornerPointChecked3_7
  · exact kernelHornerPointChecked3_8
  · exact kernelHornerPointChecked3_9
  · exact kernelHornerPointChecked3_10
  · exact kernelHornerPointChecked3_11
  · exact kernelHornerPointChecked3_12
  · exact kernelHornerPointChecked3_13
  · exact kernelHornerPointChecked3_14
  · exact kernelHornerPointChecked3_15
  · exact kernelHornerPointChecked3_16
#print axioms kernelHornerNamedRowChecked3
end NormalizedQuarticGap
