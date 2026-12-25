/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedFraction
import NormalizedQuarticCorrectionIntegral
import NormalizedQuarticFixedPolynomial
set_option warningAsError true
noncomputable section
open Finset SineSquareTail
namespace NormalizedQuarticGap

def fixedCorrectionPoly (n d : ℤ) : FixedEnclosure :=
  let D := fixedLogD
  let Z := FixedEnclosure.ofFraction D n d
  FixedEnclosure.sum (fun j=>
    (Z.pow D (2*(j+1))).scale D ((-1:ℤ)^j)
      (((2*(j+1):ℕ):ℤ)*(Nat.factorial (2*(j+1)):ℤ))) 31

theorem fixedCorrectionPoly_contains (n d : ℤ) (hd:0<d) :
    (fixedCorrectionPoly n d).contains fixedLogD (correctionPolynomial ((n:ℝ)/(d:ℝ)) 31) := by
  let z : ℝ := (n:ℝ)/(d:ℝ)
  let Z := FixedEnclosure.ofFraction fixedLogD n d
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hZ : Z.contains fixedLogD z := fixedFraction_contains fixedLogD n d hD hd
  have hs := fixedSum_contains fixedLogD
    (fun j=>(Z.pow fixedLogD (2*(j+1))).scale fixedLogD ((-1:ℤ)^j)
      (((2*(j+1):ℕ):ℤ)*(Nat.factorial (2*(j+1)):ℤ)))
    (fun j=>(-1:ℝ)^j*z^(2*(j+1))/((2*(j+1):ℕ):ℝ)/(Nat.factorial (2*(j+1)):ℝ))
    31 (by
      intro j _
      have hh := fixedScale_contains fixedLogD ((-1:ℤ)^j)
        (((2*(j+1):ℕ):ℤ)*(Nat.factorial (2*(j+1)):ℤ)) _ _
        hD (by positivity) (fixedPow_contains fixedLogD Z z (2*(j+1)) hD hZ)
      have he : z^(2*(j+1))*((((-1:ℤ)^j:ℤ):ℝ)/((((2*(j+1):ℕ):ℤ)*(Nat.factorial (2*(j+1)):ℤ):ℤ):ℝ)) =
        (-1:ℝ)^j*z^(2*(j+1))/((2*(j+1):ℕ):ℝ)/(Nat.factorial (2*(j+1)):ℝ) := by
        push_cast
        rw [div_div]
        ring
      rw [he] at hh
      exact hh)
  exact hs

def fixedCorrection (n d : ℤ) : FixedEnclosure := (fixedCorrectionPoly n d).widen 2

theorem fixedCorrection_contains (n d : ℤ) (hd:0<d) (h0:0≤(n:ℝ)/(d:ℝ))
    (h16:(n:ℝ)/(d:ℝ)≤16) :
    (fixedCorrection n d).contains fixedLogD (profileCorrection ((n:ℝ)/(d:ℝ))) := by
  apply fixedWiden_contains fixedLogD 2 _ _ _ (by norm_num [fixedLogD])
    (fixedCorrectionPoly_contains n d hd)
  have h:=correctionPolynomial_error ((n:ℝ)/(d:ℝ)) h0 h16
  norm_num [fixedLogD] at h ⊢
  exact h

#print axioms fixedCorrectionPoly_contains
#print axioms fixedCorrection_contains
end NormalizedQuarticGap
