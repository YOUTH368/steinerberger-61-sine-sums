/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelCoarseHornerRow11
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow11 : ∀ i : Fin 17, coarsePointRealOK 11 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 11 i.val (kernelCoarseHornerRowChecked11 i)
#print axioms coarsePointRealRow11
end NormalizedQuarticGap
