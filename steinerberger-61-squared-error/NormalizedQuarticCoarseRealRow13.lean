/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticCoarseFastRow13
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow13 : ∀ i : Fin 17, coarsePointRealOK 13 i.val :=
  fun i => coarsePointReal_of_integer 13 i.val (coarsePointRowChecked13 i)
#print axioms coarsePointRealRow13
end NormalizedQuarticGap
