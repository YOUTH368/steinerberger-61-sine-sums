/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedModeScalarThin
set_option warningAsError true
open Finset
namespace NormalizedQuarticGap
/-- Weighted prefix program and exact outward allowance for the remaining
positive Fourier modes. -/
def fixedOriginPrefix (j i N : ℕ) : FixedEnclosure :=
  FixedEnclosure.sum (fun k=>
    (fixedModeScalar ((256+i)*(k+1)) j).scale fixedLogD 4 (4*((k+1:ℕ):ℤ)^2-1)) N

def fixedOriginTailRadius (j i N : ℕ) : ℤ :=
  (FixedEnclosure.ofFraction fixedLogD (4*1048576)
    ((2*(N:ℤ)+1)*((N+1:ℕ):ℤ)*((256+i:ℕ):ℤ)*2^j)).hi

def fixedActualOrigin (j i N : ℕ) : FixedEnclosure :=
  (fixedOriginPrefix j i N).widen (fixedOriginTailRadius j i N)

noncomputable def actualMeshX (j i : ℕ) : ℝ := ((256+i:ℕ):ℝ)*2^j/1048576

theorem fixedOriginPrefix_contains (j i N : ℕ) :
    (fixedOriginPrefix j i N).contains fixedLogD
      (∑ k∈range N,originWeight k*originScalar (((k+1:ℕ):ℝ)*actualMeshX j i)) := by
  unfold fixedOriginPrefix
  apply fixedSum_contains
  intro k _
  have h := fixedModeScalar_contains ((256+i)*(k+1)) j (by positivity)
  have he : ((((256+i)*(k+1):ℕ):ℝ)*2^j/1048576) =
      ((k+1:ℕ):ℝ)*actualMeshX j i := by unfold actualMeshX; push_cast; ring
  rw [he] at h
  have hs := fixedScale_contains fixedLogD 4 (4*((k+1:ℕ):ℤ)^2-1) _ _ (by norm_num [fixedLogD])
    (by push_cast; nlinarith [show (0:ℤ)≤k by positivity]) h
  rw [originWeight_eq]
  push_cast at hs ⊢
  simpa only [mul_comm] using hs

theorem fixedActualOrigin_contains (j i N : ℕ) :
    (fixedActualOrigin j i N).contains fixedLogD (originProfile (actualMeshX j i)) := by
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
    (fixedOriginPrefix_contains j i N)
  change _ ≤ (e.hi:ℝ)/(fixedLogD:ℝ)
  exact h.trans (hval.trans_le he.2)


#print axioms fixedOriginPrefix_contains
#print axioms fixedActualOrigin_contains
end NormalizedQuarticGap
