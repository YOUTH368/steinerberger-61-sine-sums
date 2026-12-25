/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerModeThin
import NormalizedQuarticFixedOriginPrefix
import NormalizedQuarticCoarseFineMeshData
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap
/-- Weighted prefix program and exact outward allowance for the remaining
positive Fourier modes. -/
def fixedOriginPrefixHorner (j i N : ℕ) : FixedEnclosure :=
  FixedEnclosure.sum (fun k=>
    (fixedModeScalarHorner ((256+i)*(k+1)) j).scale fixedLogD 4 (4*((k+1:ℕ):ℤ)^2-1)) N

def fixedActualOriginHorner (j i N : ℕ) : FixedEnclosure :=
  (fixedOriginPrefixHorner j i N).widen (fixedOriginTailRadius j i N)

theorem fixedOriginPrefixHorner_contains (j i N : ℕ) :
    (fixedOriginPrefixHorner j i N).contains fixedLogD
      (∑ k∈range N,originWeight k*originScalar (((k+1:ℕ):ℝ)*actualMeshX j i)) := by
  unfold fixedOriginPrefixHorner
  apply fixedSum_contains
  intro k _
  have h := fixedModeScalarHorner_contains ((256+i)*(k+1)) j (by positivity)
  have he : ((((256+i)*(k+1):ℕ):ℝ)*2^j/1048576) =
      ((k+1:ℕ):ℝ)*actualMeshX j i := by unfold actualMeshX; push_cast; ring
  rw [he] at h
  have hs := fixedScale_contains fixedLogD 4 (4*((k+1:ℕ):ℤ)^2-1) _ _ (by norm_num [fixedLogD])
    (by push_cast; nlinarith [show (0:ℤ)≤k by positivity]) h
  rw [originWeight_eq]
  push_cast at hs ⊢
  simpa only [mul_comm] using hs

theorem fixedActualOriginHorner_contains (j i N : ℕ) :
    (fixedActualOriginHorner j i N).contains fixedLogD (originProfile (actualMeshX j i)) := by
  let x:=actualMeshX j i
  have hx : 0<x := by unfold x actualMeshX; positivity
  have h:=originProfile_prefix_error x hx N
  let e:=FixedEnclosure.ofFraction fixedLogD (4*1048576)
    ((2*(N:ℤ)+1)*((N+1:ℕ):ℤ)*((256+i:ℕ):ℤ)*2^j)
  have he := fixedFraction_contains fixedLogD (4*1048576)
    ((2*(N:ℤ)+1)*((N+1:ℕ):ℤ)*((256+i:ℕ):ℤ)*2^j) (by norm_num [fixedLogD]) (by positivity)
  have hval:4/((2*(N:ℝ)+1)*((N+1:ℕ):ℝ)*x)=
    ((4*1048576:ℤ):ℝ)/((((2*(N:ℤ)+1)*((N+1:ℕ):ℤ)*((256+i:ℕ):ℤ)*2^j:ℤ):ℝ)) := by
    unfold x actualMeshX
    push_cast
    field_simp
    norm_num
  apply fixedWiden_contains fixedLogD _ _ _ _ (by norm_num [fixedLogD])
    (fixedOriginPrefixHorner_contains j i N)
  change _ ≤ (e.hi:ℝ)/(fixedLogD:ℝ)
  exact h.trans (hval.trans_le he.2)


#print axioms fixedOriginPrefixHorner_contains
#print axioms fixedActualOriginHorner_contains
def coarsePointHornerOK (j i : ℕ) : Prop :=
  let I := fixedActualOriginHorner j (16*i) 48
  ((max I.lo.natAbs I.hi.natAbs:ℕ):ℤ) ≤ (coarsePointCap j i : ℤ)*1000000
instance (j i : ℕ) : Decidable (coarsePointHornerOK j i) := by unfold coarsePointHornerOK; infer_instance

theorem coarsePointHorner_bound_real (j i : ℕ) (hc : coarsePointHornerOK j i) :
    |originProfile (actualMeshX j (16*i))| ≤ (coarsePointCap j i : ℝ)/1000000 := by
  let I := fixedActualOriginHorner j (16*i) 48
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hA := fixedContains_abs fixedLogD I _ hD (fixedActualOriginHorner_contains j (16*i) 48)
  have hC : ((max I.lo.natAbs I.hi.natAbs:ℕ):ℝ) ≤ (coarsePointCap j i:ℝ)*1000000 := by
    unfold coarsePointHornerOK at hc
    exact_mod_cast hc
  refine hA.trans ((div_le_div_of_nonneg_right hC (by norm_num [fixedLogD] : 0 ≤ (fixedLogD:ℝ))).trans_eq ?_)
  norm_num [fixedLogD]
  ring
#print axioms coarsePointHorner_bound_real
end NormalizedQuarticGap
