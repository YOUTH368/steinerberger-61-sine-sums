/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedOriginLogFast
import NormalizedQuarticCoarsePointBound
set_option warningAsError true
namespace NormalizedQuarticGap

def coarsePointLogFastOK (j i : ℕ) : Prop :=
  let I := fixedActualOriginLogFast j (16*i) 48
  ((max I.lo.natAbs I.hi.natAbs:ℕ):ℤ) ≤ (coarsePointCap j i : ℤ)*1000000
instance (j i : ℕ) : Decidable (coarsePointLogFastOK j i) := by unfold coarsePointLogFastOK; infer_instance

theorem coarsePointLogFastOK_eq (j i : ℕ) : coarsePointLogFastOK j i = coarsePointOK j i := by
  simp only [coarsePointLogFastOK,coarsePointOK,fixedActualOriginLogFast_eq]

theorem coarsePointOK_of_logFast (j i : ℕ) (h : coarsePointLogFastOK j i) : coarsePointOK j i := by
  rw [←coarsePointLogFastOK_eq]
  exact h

#print axioms coarsePointOK_of_logFast
end NormalizedQuarticGap
