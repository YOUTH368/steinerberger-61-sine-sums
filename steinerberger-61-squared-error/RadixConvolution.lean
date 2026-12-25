/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Digits.Lemmas
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Finset Polynomial
namespace NormalizedQuarticBox

/-- Finite nonnegative coefficient polynomial. -/
def radixPoly (n : ℕ) (a:ℕ→ℕ) : ℕ[X] :=
  ∑ i∈Finset.range n, monomial i (a i)

theorem radixPoly_eval (n : ℕ) (a:ℕ→ℕ) (b:ℕ) :
    (radixPoly n a).eval b = Nat.ofDigits b ((List.range n).map a) := by
  induction n with
  | zero => simp [radixPoly]
  | succ n ih =>
    rw [radixPoly,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.eval_monomial]
    change (radixPoly n a).eval b+a n*b^n=_
    rw [ih,List.range_succ,List.map_append,Nat.ofDigits_append,List.length_map,List.length_range]
    simp only [List.map_cons,List.map_nil,Nat.ofDigits_singleton]
    ac_rfl

theorem coeff_le_eval_one (p:ℕ[X]) (k:ℕ) : p.coeff k≤p.eval 1 := by
  have hE : p.eval 1=∑ i∈Finset.range (p.natDegree+1),p.coeff i := by
    have h := congrArg (Polynomial.eval 1) (p.as_sum_range)
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one] using h
  rw [hE]
  by_cases h:k≤p.natDegree
  · exact Finset.single_le_sum (fun i _=>Nat.zero_le _) (Finset.mem_range.2 (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k)]
    exact Nat.zero_le _

/-- No-carry extraction: a radix bigger than the total mass of a
nonnegative integer polynomial exposes its exact coefficient. -/
theorem coeff_eq_radixDigit (p:ℕ[X]) (b k:ℕ) (hb:0<b) (hp:p.eval 1<b) :
    p.coeff k=(p.eval b / b^k)%b := by
  let l := (List.range (p.natDegree+1)).map p.coeff
  have hl : ∀ x∈l,x<b := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hx
    exact (coeff_le_eval_one p i).trans_lt hp
  have he : p.eval b=Nat.ofDigits b l := by
    unfold l
    rw [←radixPoly_eval]
    exact congrArg (Polynomial.eval b) p.as_sum_range
  rw [he,Nat.ofDigits_div_pow_eq_ofDigits_drop k hb l hl,Nat.ofDigits_mod_eq_head!]
  have hd : (l.drop k).head! = p.coeff k := by
    rw [List.head!_eq_head?_getD,List.head?_drop]
    by_cases hk:k<p.natDegree+1
    · simp [l,List.getElem?_map,List.getElem?_range hk]
    · have hz : p.coeff k=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz]
      have hn : l[k]?=none := List.getElem?_eq_none (by simpa [l] using hk)
      rw [hn]
      rfl
  rw [hd,Nat.mod_eq_of_lt ((coeff_le_eval_one p k).trans_lt hp)]

theorem radixPoly_eval_one (n:ℕ) (a:ℕ→ℕ) :
    (radixPoly n a).eval 1 = ∑ i∈Finset.range n,a i := by
  simp only [radixPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one]

/-- The same proof covers all frequencies: one packed integer product
is read at any coefficient index, not recomputed rectangle by rectangle. -/
theorem radix_convolution_digit (n:ℕ) (a c:ℕ→ℕ) (b k:ℕ)
    (hb:0<b) (hcap:(∑ i∈Finset.range n,a i)^2*(∑ i∈Finset.range n,c i)<b) :
    ((radixPoly n a)^2*radixPoly n c).coeff k =
      ((Nat.ofDigits b ((List.range n).map a))^2*
        Nat.ofDigits b ((List.range n).map c)/b^k)%b := by
  apply (coeff_eq_radixDigit _ b k hb ?_).trans
  · rw [Polynomial.eval_mul,Polynomial.eval_pow,radixPoly_eval,radixPoly_eval]
  · rw [Polynomial.eval_mul,Polynomial.eval_pow,radixPoly_eval_one,radixPoly_eval_one]
    exact hcap

theorem radix_convolution_coeff (n k:ℕ) (a c:ℕ→ℕ) :
    ((radixPoly n a)^2*radixPoly n c).coeff k =
      ∑ i∈Finset.range n,∑ j∈Finset.range n,
        if i+j≤k ∧ k-i-j<n then a i*a j*c (k-i-j) else 0 := by
  have hp : ((radixPoly n a)^2*radixPoly n c) =
      ∑ i∈Finset.range n,∑ j∈Finset.range n,∑ l∈Finset.range n,
        monomial (i+j+l) (a i*a j*c l) := by
    rw [pow_two]
    calc
      _ = ∑ i∈Finset.range n,(monomial i (a i)*radixPoly n a)*radixPoly n c := by
        rw [←Finset.sum_mul,←Finset.sum_mul]
        rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show radixPoly n a = ∑ j∈Finset.range n,monomial j (a j) by rfl,
          Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [show radixPoly n c = ∑ l∈Finset.range n,monomial l (c l) by rfl,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [Polynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial]
  rw [hp]
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:i+j≤k ∧ k-i-j<n
  · rw [if_pos h,Finset.sum_eq_single (k-i-j)]
    · rw [if_pos (by omega)]
    · intro l hl hne
      rw [if_neg (by omega)]
    · intro hn
      exact False.elim (hn (Finset.mem_range.2 h.2))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l hl
    have hl' := Finset.mem_range.1 hl
    rw [if_neg (by omega)]

#print axioms coeff_eq_radixDigit
#print axioms radix_convolution_digit
#print axioms radix_convolution_coeff
end NormalizedQuarticBox
