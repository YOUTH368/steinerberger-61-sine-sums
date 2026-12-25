/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow0
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow0 : ∀ i : Fin 17, coarsePointRealOK 0 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 0 i.val (kernelHornerNamedRowChecked0 i)
#print axioms coarsePointRealRow0
end NormalizedQuarticGap
