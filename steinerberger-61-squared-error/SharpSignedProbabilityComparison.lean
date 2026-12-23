/- SPDX-License-Identifier: MIT -/
import SharpSignedMassRate
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- Difference of expectations under the two actual positive-mass
normalized laws. -/
def signedProbabilityBLTestError (b : ℕ→ℝ) (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ((n:ℝ)*(∫ x in (0:ℝ)..1,(signedTailError b n x)^2*ψ x))/signedSquareFiniteMass b n-
    (∫ x,ψ x ∂signedGroupedGridMeasure b)/(signedGroupedTotalMass b)

def signedProbabilityBLValues (b : ℕ→ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧ r=|signedProbabilityBLTestError b n ψ|}

def signedProbabilityBLNorm (b : ℕ→ℝ) (n : ℕ) : ℝ := sSup (signedProbabilityBLValues b n)

def signedMassNormalizationRemainder (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  |signedSquareFiniteMass b n-signedGroupedTotalMass b| / signedSquareFiniteMass b n

theorem signedProbabilityBLValues_nonempty (b : ℕ→ℝ) (n : ℕ) : (signedProbabilityBLValues b n).Nonempty :=
  ⟨_,fun _=>0,blAdmissible_zero,rfl⟩

/-- Normalizing both masses changes a test error by at most the
quantitative mass discrepancy divided by the finite mass. -/
theorem signed_probability_test_error_comparison (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|)) (hNZ : ∃ i,b i≠0) (n : ℕ) (hm : 0<signedSquareFiniteMass b n)
    (ψ : ℝ→ℝ) (hb : ∀ x, |ψ x|≤1) :
    |signedProbabilityBLTestError b n ψ-signedBLTestError b n ψ/signedSquareFiniteMass b n|≤
      signedMassNormalizationRemainder b n := by
  let M := signedSquareFiniteMass b n
  let C := signedGroupedTotalMass b
  let I := (∫ x,ψ x ∂signedGroupedGridMeasure b)
  have hC : 0<C := signedGroupedTotalMass_pos b hSb hNZ
  have hC0 : signedGroupedTotalMass b≠0 := (signedGroupedTotalMass_pos b hSb hNZ).ne'
  have hm0 : signedSquareFiniteMass b n≠0 := hm.ne'
  have hI : |I|≤C := signedGroupedTarget_integral_abs_le_mass b hSb ψ hb
  have he : signedProbabilityBLTestError b n ψ-signedBLTestError b n ψ/M=
      (C-M)*I/(M*C) := by
    unfold signedProbabilityBLTestError signedBLTestError M C I
    rw [← signedGroupedGridMeasure_integral b hSb ψ 1 zero_le_one hb]
    field_simp [hm0,hC0]
    ring
  unfold signedMassNormalizationRemainder
  rw [he,abs_div,abs_mul,abs_of_pos (mul_pos hm hC),abs_sub_comm C M]
  change |M-C| * |I| / (M*C)≤|M-C| / M
  calc
    _ ≤ |M-C| *C/(M*C) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp

/-- Supremum comparison is rigorous without assuming any test attains the
BL supremum. -/
theorem signed_probability_BLNorm_comparison (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|)) (hNZ : ∃ i,b i≠0) (n : ℕ) (hm : 0<signedSquareFiniteMass b n)
    (hBdd : BddAbove (signedBLValues b n)) :
    BddAbove (signedProbabilityBLValues b n) ∧
      |signedProbabilityBLNorm b n-signedBLNorm b n/signedSquareFiniteMass b n|≤signedMassNormalizationRemainder b n := by
  let M := signedSquareFiniteMass b n
  let E := signedMassNormalizationRemainder b n
  let D := signedBLNorm b n
  let P := signedProbabilityBLNorm b n
  have hE : 0≤E := by unfold E signedMassNormalizationRemainder; positivity
  have htest (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) :=
    signed_probability_test_error_comparison b hSb hNZ n hm ψ (blAdmissible_unit ψ hψ).2.2
  have hval (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) : |signedBLTestError b n ψ|≤D :=
    le_csSup hBdd ⟨ψ,hψ,rfl⟩
  have hup : ∀ r∈signedProbabilityBLValues b n, r≤D/M+E := by
    intro r hr
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have h := htest ψ hψ
    calc
      _ ≤ |signedProbabilityBLTestError b n ψ-signedBLTestError b n ψ/M|+
        |signedBLTestError b n ψ/M| := by
          have hh := abs_add_le (signedProbabilityBLTestError b n ψ-signedBLTestError b n ψ/M) (signedBLTestError b n ψ/M)
          simpa only [sub_add_cancel] using hh
      _ ≤ E+D/M := by
        rw [abs_div,abs_of_pos hm]
        exact add_le_add h (div_le_div_of_nonneg_right (hval ψ hψ) hm.le)
      _ = _ := add_comm _ _
  have hPBdd : BddAbove (signedProbabilityBLValues b n) := ⟨_,hup⟩
  have hupper : P≤D/M+E := csSup_le (signedProbabilityBLValues_nonempty b n) hup
  have hlow (r : ℝ) (hr : r∈signedBLValues b n) : r≤(P+E)*M := by
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have h := htest ψ hψ
    have hv : |signedProbabilityBLTestError b n ψ|≤P := le_csSup hPBdd ⟨ψ,hψ,rfl⟩
    apply (div_le_iff₀ hm).1
    calc
      _ = |signedBLTestError b n ψ/M| := by rw [abs_div,abs_of_pos hm]
      _ ≤ |signedProbabilityBLTestError b n ψ|+
        |signedProbabilityBLTestError b n ψ-signedBLTestError b n ψ/M| := by
          have hh := abs_add_le (signedProbabilityBLTestError b n ψ) (signedBLTestError b n ψ/M-signedProbabilityBLTestError b n ψ)
          rw [abs_sub_comm (signedBLTestError b n ψ/M),show signedProbabilityBLTestError b n ψ+
            (signedBLTestError b n ψ/M-signedProbabilityBLTestError b n ψ)=signedBLTestError b n ψ/M by ring] at hh
          exact hh
      _ ≤ _ := add_le_add hv h
  have hsup : D≤(P+E)*M := csSup_le (signedBLValues_nonempty b n) hlow
  have hlower : D/M≤P+E := (div_le_iff₀ hm).2 hsup
  refine ⟨hPBdd,abs_le.2 ?_⟩
  constructor <;> linarith only [hupper,hlower]

#print axioms signed_probability_test_error_comparison
#print axioms signed_probability_BLNorm_comparison
end SineSharpLower
