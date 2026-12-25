/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerPolynomials
import NormalizedQuarticFixedScalarPoint
import NormalizedQuarticOriginScalarPolynomialError
set_option warningAsError true
noncomputable section
open Finset
namespace NormalizedQuarticGap

open SineResonance SineSquareTail Stein61Rate

def fixedScalarNearHorner (n d un ud j : ℤ) : FixedEnclosure :=
  ((fixedCorrectionHorner n d).add (fixedLogDyadicHorner un ud j).neg).add fixedGamma.neg |>.widen 2

theorem fixedScalarNearHorner_contains (n d un ud j : ℤ)
    (hn:0<n) (hd:0<d) (hun:0<un) (hud:0<ud)
    (hz16:(n:ℝ)/(d:ℝ)≤16)
    (hU:1≤(un:ℝ)/(ud:ℝ)) (hU2:(un:ℝ)/(ud:ℝ)≤2)
    (he:(n:ℝ)/(d:ℝ)=(2:ℝ)^j*((un:ℝ)/(ud:ℝ))) :
    (fixedScalarNearHorner n d un ud j).contains fixedLogD (originScalar ((n:ℝ)/(d:ℝ))) := by
  let z : ℝ := (n:ℝ)/(d:ℝ)
  let P := fixedCorrectionHorner n d
  let L := fixedLogDyadicHorner un ud j
  have hz : 0<z := by unfold z; positivity
  have hc := fixedCorrectionHorner_contains n d hd
  have hl := fixedLogDyadicHorner_contains un ud j hud hun hU hU2
  have he' : (2:ℝ)^j*((un:ℝ)/(ud:ℝ))=z := he.symm
  rw [he'] at hl
  have hD : 0<fixedLogD := by norm_num [fixedLogD]
  have hg : fixedGamma.contains fixedLogD Real.eulerMascheroniConstant := by
    unfold fixedGamma FixedEnclosure.contains fixedLogD
    norm_num
    constructor <;> linarith [gamma_bounds_tight.1,gamma_bounds_tight.2]
  have hh := fixedAdd_contains fixedLogD P L.neg _ _ hc (fixedNeg_contains fixedLogD L _ hl)
  have h2 := fixedAdd_contains fixedLogD (P.add L.neg) fixedGamma.neg _ _ hh (fixedNeg_contains fixedLogD fixedGamma _ hg)
  apply fixedWiden_contains fixedLogD 2 _ _ _ hD h2
  change |originScalar z-(correctionPolynomial z 31 + -Real.log z + -Real.eulerMascheroniConstant)| ≤
    (2:ℝ)/(fixedLogD:ℝ)
  have herr := originScalar_polynomial_error z hz hz16
  norm_num [fixedLogD] at herr ⊢
  exact herr

#print axioms fixedScalarNearHorner_contains
end NormalizedQuarticGap
