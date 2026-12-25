/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow1All
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow1 : ∀ i : Fin 17, coarsePointRealOK 1 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 1 i.val (kernelHornerNamedRowChecked1 i)
#print axioms coarsePointRealRow1
end NormalizedQuarticGap
