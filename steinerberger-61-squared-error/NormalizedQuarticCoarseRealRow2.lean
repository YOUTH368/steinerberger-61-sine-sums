/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow2All
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow2 : ∀ i : Fin 17, coarsePointRealOK 2 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 2 i.val (kernelHornerNamedRowChecked2 i)
#print axioms coarsePointRealRow2
end NormalizedQuarticGap
