/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow6
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow6 : ∀ i : Fin 17, coarsePointRealOK 6 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 6 i.val (kernelHornerNamedRowChecked6 i)
#print axioms coarsePointRealRow6
end NormalizedQuarticGap
