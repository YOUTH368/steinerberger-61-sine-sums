/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow3All
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow3 : ∀ i : Fin 17, coarsePointRealOK 3 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 3 i.val (kernelHornerNamedRowChecked3 i)
#print axioms coarsePointRealRow3
end NormalizedQuarticGap
