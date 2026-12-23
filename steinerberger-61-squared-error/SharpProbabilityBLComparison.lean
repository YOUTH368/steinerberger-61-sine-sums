/- SPDX-License-Identifier: MIT -/
import SharpProbabilityMass
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- Difference of expectations under the two actual positive-mass
normalized laws. -/
def actualProbabilityBLTestError (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x))/actualSquareMass n-
    (∫ x,ψ x ∂squareGridMeasure coeff)/centeredSquareConstant

def actualProbabilityBLValues (n : ℕ) : Set ℝ :=
  {r | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧ r=|actualProbabilityBLTestError n ψ|}

def actualProbabilityBLNorm (n : ℕ) : ℝ := sSup (actualProbabilityBLValues n)

def massNormalizationRemainder (n : ℕ) : ℝ :=
  |actualSquareMass n-centeredSquareConstant|/actualSquareMass n

theorem actualProbabilityBLValues_nonempty (n : ℕ) : (actualProbabilityBLValues n).Nonempty :=
  ⟨_,fun _=>0,blAdmissible_zero,rfl⟩

/-- Normalizing both masses changes a test error by at most the
quantitative mass discrepancy divided by the finite mass. -/
theorem probability_test_error_comparison (n : ℕ) (hm : 0<actualSquareMass n)
    (ψ : ℝ→ℝ) (hb : ∀ x, |ψ x|≤1) :
    |actualProbabilityBLTestError n ψ-actualBLTestError n ψ/actualSquareMass n|≤
      massNormalizationRemainder n := by
  let M := actualSquareMass n
  let C := centeredSquareConstant
  let I := (∫ x,ψ x ∂squareGridMeasure coeff)
  have hC : 0<C := centeredSquareConstant_pos_actual
  have hC0 : centeredSquareConstant≠0 := centeredSquareConstant_pos_actual.ne'
  have hm0 : actualSquareMass n≠0 := hm.ne'
  have hI : |I|≤C := actualSquareTarget_integral_abs_le_mass ψ hb
  have he : actualProbabilityBLTestError n ψ-actualBLTestError n ψ/M=
      (C-M)*I/(M*C) := by unfold actualProbabilityBLTestError actualBLTestError M C I; field_simp [hm0,hC0]; ring
  unfold massNormalizationRemainder
  rw [he,abs_div,abs_mul,abs_of_pos (mul_pos hm hC),abs_sub_comm C M]
  change |M-C| * |I|/(M*C)≤|M-C|/M
  calc
    _ ≤ |M-C| *C/(M*C) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp

/-- Supremum comparison is rigorous without assuming any test attains the
BL supremum. -/
theorem probability_BLNorm_comparison (n : ℕ) (hm : 0<actualSquareMass n)
    (hBdd : BddAbove (actualBLValues n)) :
    BddAbove (actualProbabilityBLValues n) ∧
      |actualProbabilityBLNorm n-actualBLNorm n/actualSquareMass n|≤massNormalizationRemainder n := by
  let M := actualSquareMass n
  let E := massNormalizationRemainder n
  let D := actualBLNorm n
  let P := actualProbabilityBLNorm n
  have hE : 0≤E := by unfold E massNormalizationRemainder; positivity
  have htest (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) :=
    probability_test_error_comparison n hm ψ (blAdmissible_unit ψ hψ).2.2
  have hval (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) : |actualBLTestError n ψ|≤D :=
    le_csSup hBdd ⟨ψ,hψ,rfl⟩
  have hup : ∀ r∈actualProbabilityBLValues n, r≤D/M+E := by
    intro r hr
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have h := htest ψ hψ
    calc
      _ ≤ |actualProbabilityBLTestError n ψ-actualBLTestError n ψ/M|+
        |actualBLTestError n ψ/M| := by
          have hh := abs_add_le (actualProbabilityBLTestError n ψ-actualBLTestError n ψ/M) (actualBLTestError n ψ/M)
          simpa only [sub_add_cancel] using hh
      _ ≤ E+D/M := by
        rw [abs_div,abs_of_pos hm]
        exact add_le_add h (div_le_div_of_nonneg_right (hval ψ hψ) hm.le)
      _ = _ := add_comm _ _
  have hPBdd : BddAbove (actualProbabilityBLValues n) := ⟨_,hup⟩
  have hupper : P≤D/M+E := csSup_le (actualProbabilityBLValues_nonempty n) hup
  have hlow (r : ℝ) (hr : r∈actualBLValues n) : r≤(P+E)*M := by
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have h := htest ψ hψ
    have hv : |actualProbabilityBLTestError n ψ|≤P := le_csSup hPBdd ⟨ψ,hψ,rfl⟩
    apply (div_le_iff₀ hm).1
    calc
      _ = |actualBLTestError n ψ/M| := by rw [abs_div,abs_of_pos hm]
      _ ≤ |actualProbabilityBLTestError n ψ|+
        |actualProbabilityBLTestError n ψ-actualBLTestError n ψ/M| := by
          have hh := abs_add_le (actualProbabilityBLTestError n ψ) (actualBLTestError n ψ/M-actualProbabilityBLTestError n ψ)
          rw [abs_sub_comm (actualBLTestError n ψ/M),show actualProbabilityBLTestError n ψ+
            (actualBLTestError n ψ/M-actualProbabilityBLTestError n ψ)=actualBLTestError n ψ/M by ring] at hh
          exact hh
      _ ≤ _ := add_le_add hv h
  have hsup : D≤(P+E)*M := csSup_le (actualBLValues_nonempty n) hlow
  have hlower : D/M≤P+E := (div_le_iff₀ hm).2 hsup
  refine ⟨hPBdd,abs_le.2 ?_⟩
  constructor <;> linarith only [hupper,hlower]

#print axioms probability_test_error_comparison
#print axioms probability_BLNorm_comparison
end SineSharpLower
