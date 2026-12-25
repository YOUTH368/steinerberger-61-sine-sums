/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticCoarseFastRow14
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow14 : ∀ i : Fin 17, coarsePointRealOK 14 i.val :=
  fun i => coarsePointReal_of_integer 14 i.val (coarsePointRowChecked14 i)
#print axioms coarsePointRealRow14
end NormalizedQuarticGap
