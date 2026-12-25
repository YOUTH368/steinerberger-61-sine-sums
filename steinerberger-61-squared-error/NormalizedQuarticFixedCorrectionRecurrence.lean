/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedPolynomial
import NormalizedQuarticCorrectionIntegral
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap

def realCorrectionTerm (z : ℝ) (j : ℕ) : ℝ :=
  z^(2*(j+1))/((2*(j+1):ℕ):ℝ)/(Nat.factorial (2*(j+1)):ℝ)

theorem realCorrectionTerm_succ (z : ℝ) (j : ℕ) :
    realCorrectionTerm z (j+1)=realCorrectionTerm z j*z^2*(2*((j+1:ℕ):ℝ)/
      ((2*((j+1:ℕ):ℝ)+2)^2*(2*((j+1:ℕ):ℝ)+1))) := by
  have hfac : (Nat.factorial (2*(j+1+1)):ℝ) =
      (2*((j+1:ℕ):ℝ)+2)*(2*((j+1:ℕ):ℝ)+1)*(Nat.factorial (2*(j+1)):ℝ) := by
    rw [show 2*(j+1+1)=2*(j+1)+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  unfold realCorrectionTerm
  rw [hfac,show 2*(j+1+1)=2*(j+1)+2 by omega,pow_add]
  push_cast
  field_simp

def fixedCorrectionRecState (Z2 : FixedEnclosure) : ℕ→FixedEnclosure×FixedEnclosure
  | 0 => ⟨FixedEnclosure.zero,Z2.scale fixedLogD 1 4⟩
  | j+1 =>
    let st:=fixedCorrectionRecState Z2 j
    let a:ℤ:=2*((j+1:ℕ):ℤ)
    (st.1.add (if j%2=0 then st.2 else st.2.neg),
     (st.2.mul fixedLogD Z2).scale fixedLogD a ((a+2)^2*(a+1)))

theorem fixedCorrectionRecState_contains (Z2 : FixedEnclosure) (z : ℝ) (n : ℕ)
    (hz: Z2.contains fixedLogD (z^2)) :
    ((fixedCorrectionRecState Z2 n).1.contains fixedLogD (correctionPolynomial z n)) ∧
    ((fixedCorrectionRecState Z2 n).2.contains fixedLogD (realCorrectionTerm z n)) := by
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  induction n with
  | zero =>
    constructor
    · simpa [fixedCorrectionRecState,correctionPolynomial] using fixedZero_contains fixedLogD
    · have hh:=fixedScale_contains fixedLogD 1 4 Z2 (z^2) hD (by decide) hz
      change (Z2.scale fixedLogD 1 4).contains fixedLogD (realCorrectionTerm z 0)
      norm_num [realCorrectionTerm] at hh ⊢
      convert hh using 1
      ring
  | succ j ih =>
    rw [fixedCorrectionRecState]
    dsimp
    have hterm := ih.2
    have hsign : (if j%2=0 then (fixedCorrectionRecState Z2 j).2 else (fixedCorrectionRecState Z2 j).2.neg).contains fixedLogD
        ((-1:ℝ)^j*realCorrectionTerm z j) := by
      rcases Nat.mod_two_eq_zero_or_one j with h|h
      · rw [if_pos h]
        have hp : (-1:ℝ)^j=1 := by
          have he : j%2=0 := h
          rw [←Nat.mod_add_div j 2,he,zero_add,pow_mul]
          norm_num
        rw [hp,one_mul]
        exact hterm
      · rw [if_neg (by omega : ¬j%2=0)]
        have hp : (-1:ℝ)^j= -1 := by
          rw [←Nat.mod_add_div j 2,h,pow_add,pow_mul]
          norm_num
        rw [hp,neg_one_mul]
        exact fixedNeg_contains fixedLogD _ _ hterm
    constructor
    · have hs:=fixedAdd_contains fixedLogD _ _ _ _ ih.1 hsign
      unfold correctionPolynomial at *
      rw [sum_range_succ]
      convert hs using 1
      unfold realCorrectionTerm
      ring
    · have hm:=fixedMul_contains fixedLogD hD _ _ _ _ hterm hz
      let a:ℤ:=2*((j+1:ℕ):ℤ)
      have ha : 0<a := by unfold a; positivity
      have hd : 0<(a+2)^2*(a+1) := by positivity
      have hs:=fixedScale_contains fixedLogD a ((a+2)^2*(a+1)) _ _ hD hd hm
      rw [realCorrectionTerm_succ]
      unfold a at hs
      have he : ((2*((j+1:ℕ):ℤ):ℤ):ℝ)/((((2*((j+1:ℕ):ℤ)+2)^2*(2*((j+1:ℕ):ℤ)+1)):ℤ):ℝ) =
          2*((j+1:ℕ):ℝ)/((2*((j+1:ℕ):ℝ)+2)^2*(2*((j+1:ℕ):ℝ)+1)) := by push_cast; rfl
      rw [he] at hs
      exact hs

def fixedCorrectionRecPoly (n d : ℤ) : FixedEnclosure :=
  let Z:=FixedEnclosure.ofFraction fixedLogD n d
  (fixedCorrectionRecState (Z.mul fixedLogD Z) 31).1

theorem fixedCorrectionRecPoly_contains (n d : ℤ) (hd:0<d) :
    (fixedCorrectionRecPoly n d).contains fixedLogD (correctionPolynomial ((n:ℝ)/(d:ℝ)) 31) := by
  have hz:=fixedFraction_contains fixedLogD n d (by norm_num [fixedLogD]) hd
  have hh:=fixedMul_contains fixedLogD (by norm_num [fixedLogD]) _ _ _ _ hz hz
  rw [←pow_two] at hh
  exact (fixedCorrectionRecState_contains _ _ 31 hh).1

#print axioms fixedCorrectionRecState_contains
#print axioms fixedCorrectionRecPoly_contains
end NormalizedQuarticGap
