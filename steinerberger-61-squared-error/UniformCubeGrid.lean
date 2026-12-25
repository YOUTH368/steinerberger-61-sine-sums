/- SPDX-License-Identifier: MIT -/
import RadixConvolution
import StrongCubicGrid
import NormalizedQuarticIntegerGrid
set_option warningAsError true
set_option maxHeartbeats 300000
open Finset Polynomial
namespace NormalizedQuarticBox

def uniformLeft (N i:ℕ) : ℤ := (i:ℤ)-(N:ℤ)
def uniformRight (N i:ℕ) : ℤ := uniformLeft N i+1
/-- A conservative lower box height, set to zero if its left endpoint
lies outside the finite start-index window. -/
def uniformFloor (q N:ℕ) (a b:ℤ) : ℕ :=
  if -(N:ℤ)≤a ∧ a<(N:ℤ) then strongL q a b else 0

def uniformA (q N i:ℕ) : ℕ :=
  strongL q (uniformLeft N i) (uniformRight N i)
def uniformC (q N i:ℕ) : ℕ :=
  strongL q (uniformLeft N i) (uniformLeft N i+2)

theorem uniform_width (N i : ℕ) : uniformLeft N i≤uniformRight N i := by
  unfold uniformRight
  omega

theorem uniform_order (N i j : ℕ) (h:i<j) : uniformRight N i≤uniformLeft N j := by
  unfold uniformRight uniformLeft
  omega

theorem uniform_bound (N i : ℕ) (hi:i<2*N) :
    -(N:ℤ)≤uniformLeft N i ∧ uniformRight N i≤N := by
  simp only [uniformRight,uniformLeft]
  omega

theorem uniformGrid_coeff (q N m:ℕ) (_hN:0<N) :
    integerGridSum (Finset.range (2*N)) (uniformLeft N) (uniformRight N)
      (uniformFloor q N) m =
    ((radixPoly (2*N) (uniformA q N))^2*radixPoly (2*N) (uniformC q N)).coeff (m+3*N-2) := by
  rw [radix_convolution_coeff]
  unfold integerGridSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have hlo (k:ℕ) (hk:k<2*N) :
      -(N:ℤ)≤uniformLeft N k ∧ uniformLeft N k<(N:ℤ) := by
    unfold uniformLeft
    omega
  have hwidth (k:ℕ) : (uniformRight N k-uniformLeft N k).natAbs=1 := by
    unfold uniformRight
    omega
  simp only [hwidth,mul_one,uniformFloor,if_pos (hlo i hi'),if_pos (hlo j hj'),uniformA]
  let k:=m+3*N-2
  let a := (m:ℤ)-uniformRight N i-uniformRight N j
  let b := (m:ℤ)-uniformLeft N i-uniformLeft N j
  change _ * _ * (if -(N:ℤ)≤a ∧ a<(N:ℤ) then strongL q a b else 0) =
    if i+j≤k ∧ k-i-j<2*N then _ * _ *uniformC q N (k-i-j) else 0
  have hk : (k:ℤ)=(m:ℤ)+3*(N:ℤ)-2 := by unfold k; omega
  have ha : a=(m:ℤ)+2*(N:ℤ)-2-(i:ℤ)-(j:ℤ) := by
    unfold a uniformRight uniformLeft
    omega
  have hab : b=a+2 := by
    unfold a b uniformRight
    omega
  by_cases ht:i+j≤k ∧ k-i-j<2*N
  · have hinside : -(N:ℤ)≤a ∧ a<(N:ℤ) := by omega
    rw [if_pos hinside,if_pos ht]
    have he : a=uniformLeft N (k-i-j) := by unfold uniformLeft; omega
    rw [he,hab,he]
    rfl
  · have hout : ¬(-(N:ℤ)≤a ∧ a<(N:ℤ)) := by omega
    rw [if_neg hout,if_neg ht,mul_zero]

theorem uniformGrid_radix (q N m b:ℕ) (hN:0<N) (hb:0<b)
    (hcap:(∑ i∈Finset.range (2*N),uniformA q N i)^2*
      (∑ i∈Finset.range (2*N),uniformC q N i)<b) :
    integerGridSum (Finset.range (2*N)) (uniformLeft N) (uniformRight N)
      (uniformFloor q N) m =
      ((Nat.ofDigits b ((List.range (2*N)).map (uniformA q N)))^2*
        Nat.ofDigits b ((List.range (2*N)).map (uniformC q N))/b^(m+3*N-2))%b := by
  rw [uniformGrid_coeff q N m hN,radix_convolution_digit _ _ _ _ _ hb hcap]

#print axioms uniformGrid_coeff
#print axioms uniformGrid_radix
end NormalizedQuarticBox
