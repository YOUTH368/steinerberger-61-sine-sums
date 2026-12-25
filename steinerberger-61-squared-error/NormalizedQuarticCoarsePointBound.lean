/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedOriginPrefix
import NormalizedQuarticCoarseFineMeshData
set_option warningAsError true
namespace NormalizedQuarticGap

def coarsePointOK (j i : ℕ) : Prop :=
  let I := fixedActualOrigin j (16*i) 48
  ((max I.lo.natAbs I.hi.natAbs:ℕ):ℤ) ≤ (coarsePointCap j i : ℤ)*1000000
instance (j i : ℕ) : Decidable (coarsePointOK j i) := by unfold coarsePointOK; infer_instance

theorem coarsePoint_bound_real (j i : ℕ) (hc : coarsePointOK j i) :
    |originProfile (actualMeshX j (16*i))| ≤ (coarsePointCap j i : ℝ)/1000000 := by
  let I := fixedActualOrigin j (16*i) 48
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hA := fixedContains_abs fixedLogD I _ hD (fixedActualOrigin_contains j (16*i) 48)
  have hC : ((max I.lo.natAbs I.hi.natAbs:ℕ):ℝ) ≤ (coarsePointCap j i:ℝ)*1000000 := by
    unfold coarsePointOK at hc
    exact_mod_cast hc
  refine hA.trans ((div_le_div_of_nonneg_right hC (by norm_num [fixedLogD] : 0 ≤ (fixedLogD:ℝ))).trans_eq ?_)
  norm_num [fixedLogD]
  ring
#print axioms coarsePoint_bound_real
end NormalizedQuarticGap
