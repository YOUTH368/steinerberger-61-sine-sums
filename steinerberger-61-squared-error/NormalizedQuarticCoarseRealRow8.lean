/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow8
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow8 : ∀ i : Fin 17, coarsePointRealOK 8 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 8 i.val (kernelHornerNamedRowChecked8 i)
#print axioms coarsePointRealRow8
end NormalizedQuarticGap
