/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticCoarseFastRow12
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow12 : ∀ i : Fin 17, coarsePointRealOK 12 i.val :=
  fun i => coarsePointReal_of_integer 12 i.val (coarsePointRowChecked12 i)
#print axioms coarsePointRealRow12
end NormalizedQuarticGap
