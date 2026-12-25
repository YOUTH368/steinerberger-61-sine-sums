/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow9
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow9 : ∀ i : Fin 17, coarsePointRealOK 9 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 9 i.val (kernelHornerNamedRowChecked9 i)
#print axioms coarsePointRealRow9
end NormalizedQuarticGap
