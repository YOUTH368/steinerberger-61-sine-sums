/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticHornerKernelPointBridge
import NormalizedQuarticKernelHornerNamedRow10
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow10 : ∀ i : Fin 17, coarsePointRealOK 10 i.val :=
  fun i => kernelCoarsePointHorner_bound_real 10 i.val (kernelHornerNamedRowChecked10 i)
#print axioms coarsePointRealRow10
end NormalizedQuarticGap
