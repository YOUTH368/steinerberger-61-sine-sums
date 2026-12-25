/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow4All
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow4 : ∀ i : Fin 17, coarsePointRealOK 4 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 4 i.val (kernelHornerNamedRowChecked4 i)
#print axioms coarsePointRealRow4
end NormalizedQuarticGap
