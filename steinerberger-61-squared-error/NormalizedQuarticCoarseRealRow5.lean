/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow5
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow5 : ∀ i : Fin 17, coarsePointRealOK 5 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 5 i.val (kernelHornerNamedRowChecked5 i)
#print axioms coarsePointRealRow5
end NormalizedQuarticGap
