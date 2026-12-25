/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineReal
import NormalizedQuarticCoarseFastRow15
set_option warningAsError true
namespace NormalizedQuarticGap
theorem coarsePointRealRow15 : ∀ i : Fin 17, coarsePointRealOK 15 i.val :=
  fun i => coarsePointReal_of_integer 15 i.val (coarsePointRowChecked15 i)
#print axioms coarsePointRealRow15
end NormalizedQuarticGap
