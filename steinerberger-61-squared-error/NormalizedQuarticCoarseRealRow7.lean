/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow7
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow7 : ∀ i : Fin 17, coarsePointRealOK 7 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 7 i.val (kernelHornerNamedRowChecked7 i)
#print axioms coarsePointRealRow7
end NormalizedQuarticGap
