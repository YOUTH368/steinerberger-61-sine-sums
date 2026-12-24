/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedFraction
import NormalizedQuarticLogApprox
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap

def FixedEnclosure.one (D : ℤ) : FixedEnclosure := ⟨D,D⟩

def FixedEnclosure.pow (D : ℤ) (I : FixedEnclosure) : ℕ → FixedEnclosure
  | 0 => FixedEnclosure.one D
  | n+1 => (FixedEnclosure.pow D I n).mul D I

def FixedEnclosure.sum (f : ℕ→FixedEnclosure) : ℕ→FixedEnclosure
  | 0 => FixedEnclosure.zero
  | n+1 => (FixedEnclosure.sum f n).add (f n)

theorem fixedOne_contains (D : ℤ) (hD:0<D) : (FixedEnclosure.one D).contains D 1 := by
  have h:(D:ℝ)≠0 := by exact_mod_cast ne_of_gt hD
  simp [FixedEnclosure.one,FixedEnclosure.contains,h]

theorem fixedPow_contains (D : ℤ) (I : FixedEnclosure) (x : ℝ) (n : ℕ) (hD:0<D)
    (hI:I.contains D x) : (I.pow D n).contains D (x^n) := by
  induction n with
  | zero => simpa [FixedEnclosure.pow] using fixedOne_contains D hD
  | succ n ih =>
    rw [FixedEnclosure.pow,pow_succ]
    exact fixedMul_contains D hD _ _ _ _ ih hI

theorem fixedSum_contains (D : ℤ) (f : ℕ→FixedEnclosure) (g : ℕ→ℝ) (n : ℕ)
    (hf : ∀i<n,(f i).contains D (g i)) :
    (FixedEnclosure.sum f n).contains D (∑i∈range n,g i) := by
  induction n with
  | zero => simpa [FixedEnclosure.sum] using fixedZero_contains D
  | succ n ih =>
    rw [FixedEnclosure.sum,sum_range_succ]
    exact fixedAdd_contains D _ _ _ _ (ih (fun i hi=>hf i (by omega))) (hf n (by omega))

def fixedLogD : ℤ := 1000000000000

def fixedLogUnitPoly (n d : ℤ) : FixedEnclosure :=
  let D := fixedLogD
  let R := FixedEnclosure.ofFraction D (n-d) (n+d)
  FixedEnclosure.sum (fun i=>(R.pow D (2*i+1)).scale D 2 (2*(i:ℤ)+1)) 16

/-- Exact fixed-point evaluation encloses the finite atanh series for
a positive rational unit argument. -/
theorem fixedLogUnitPoly_contains (n d : ℤ) (hd:0<d) (hn:0<n) :
    (fixedLogUnitPoly n d).contains fixedLogD (logUnitPolynomial ((n:ℝ)/(d:ℝ))) := by
  let u : ℝ := (n:ℝ)/(d:ℝ)
  let r : ℝ := (u-1)/(u+1)
  let R := FixedEnclosure.ofFraction fixedLogD (n-d) (n+d)
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hr : (R.contains fixedLogD r) := by
    have hh:=fixedFraction_contains fixedLogD (n-d) (n+d) hD (by omega)
    have he : r = ((n-d:ℤ):ℝ)/((n+d:ℤ):ℝ) := by
      unfold r u
      push_cast
      field_simp [show (n:ℝ)+(d:ℝ)≠0 by positivity,hdR.ne']
    rw [he]
    exact hh
  have hs := fixedSum_contains fixedLogD
    (fun i=>(R.pow fixedLogD (2*i+1)).scale fixedLogD 2 (2*(i:ℤ)+1))
    (fun i=>r^(2*i+1)*(2/(2*(i:ℝ)+1))) 16 (by
      intro i _
      have hh:=fixedScale_contains fixedLogD 2 (2*(i:ℤ)+1) _ _
         hD (by positivity) (fixedPow_contains fixedLogD R r (2*i+1) hD hr)
      push_cast at hh
      exact hh)
  have he : (∑i∈range 16,r^(2*i+1)*(2/(2*(i:ℝ)+1)))=logUnitPolynomial u := by
    unfold logUnitPolynomial r
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hs
  exact hs

def fixedLogUnit (n d : ℤ) : FixedEnclosure := (fixedLogUnitPoly n d).widen 1

theorem fixedLogUnit_contains (n d : ℤ) (hd:0<d) (hn:0<n)
    (hu: 1≤(n:ℝ)/(d:ℝ)) (hu2:(n:ℝ)/(d:ℝ)≤2) :
    (fixedLogUnit n d).contains fixedLogD (Real.log ((n:ℝ)/(d:ℝ))) := by
  apply fixedWiden_contains fixedLogD 1 _ _ _ (by norm_num [fixedLogD])
    (fixedLogUnitPoly_contains n d hd hn)
  have h:=logUnitPolynomial_bounds ((n:ℝ)/(d:ℝ)) hu hu2
  norm_num [fixedLogD]
  rw [abs_le]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

def fixedLogDyadic (n d j : ℤ) : FixedEnclosure :=
  let D := fixedLogD
  ((fixedLogUnitPoly n d).add ((fixedLogUnitPoly 2 1).scale D j 1)).widen (1+(j.natAbs:ℤ))

theorem fixedLogDyadic_contains (n d j : ℤ) (hd:0<d) (hn:0<n)
    (hu:1≤(n:ℝ)/(d:ℝ)) (hu2:(n:ℝ)/(d:ℝ)≤2) :
    (fixedLogDyadic n d j).contains fixedLogD (Real.log ((2:ℝ)^j*((n:ℝ)/(d:ℝ)))) := by
  let u : ℝ := (n:ℝ)/(d:ℝ)
  let H := (fixedLogUnitPoly n d).add ((fixedLogUnitPoly 2 1).scale fixedLogD j 1)
  have h2:=fixedLogUnitPoly_contains 2 1 (by decide) (by decide)
  norm_num at h2
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hscale:=fixedScale_contains fixedLogD j 1 _ _ hD (by decide) h2
  norm_num at hscale
  have ha:=fixedAdd_contains fixedLogD _ _ (logUnitPolynomial u) _ (fixedLogUnitPoly_contains n d hd hn) hscale
  have he : H.contains fixedLogD (logUnitPolynomial u+(j:ℝ)*logUnitPolynomial 2) := by
    unfold H
    simpa [mul_comm] using ha
  apply fixedWiden_contains fixedLogD _ H _ _ hD he
  have h := logDyadicPolynomial_bounds ((2:ℝ)^j*u) u j hu hu2 rfl
  convert h using 1
  · norm_num [u,fixedLogD]
#print axioms fixedLogUnit_contains
#print axioms fixedLogDyadic_contains
end NormalizedQuarticGap
