/- SPDX-License-Identifier: MIT -/
import SharpSignedMassRate
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
open scoped ENNReal
namespace SineSharpLower
open SineSquareTail

def normalizedSignedErrorMeasure (b : ℕ→ℝ) (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1/signedSquareFiniteMass b n) • signedTailSquareMeasure b n

def normalizedSignedTargetMeasure (b : ℕ→ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/signedGroupedTotalMass b) • signedGroupedGridMeasure b

theorem normalizedSignedErrorMeasure_probability (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (n : ℕ) (hm : 0<signedSquareFiniteMass b n) :
    IsProbabilityMeasure (normalizedSignedErrorMeasure b n) := by
  let μ := signedTailSquareMeasure b n
  let : IsFiniteMeasure μ := signedTailSquareMeasure_finite b hb n
  have hμ : μ.real univ=signedSquareFiniteMass b n := (signedSquareFiniteMass_eq_real_univ b hb n).symm
  have hmass : μ univ=ENNReal.ofReal (signedSquareFiniteMass b n) := by
    rw [← hμ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ⟨?_⟩
  change (ENNReal.ofReal (1/signedSquareFiniteMass b n) • μ) univ=1
  rw [Measure.smul_apply,smul_eq_mul,hmass,← ENNReal.ofReal_mul (by positivity : 0≤1/signedSquareFiniteMass b n),
    one_div_mul_cancel hm.ne',ENNReal.ofReal_one]

theorem normalizedSignedTargetMeasure_probability (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) :
    IsProbabilityMeasure (normalizedSignedTargetMeasure b) := by
  let μ := signedGroupedGridMeasure b
  let : IsFiniteMeasure μ := signedGroupedGridMeasure_finite b hb
  have hC := signedGroupedTotalMass_pos b hb hNZ
  have hμ : μ.real univ=signedGroupedTotalMass b := (signedGroupedTotalMass_eq_real_univ b).symm
  have hmass : μ univ=ENNReal.ofReal (signedGroupedTotalMass b) := by
    rw [← hμ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ⟨?_⟩
  change (ENNReal.ofReal (1/signedGroupedTotalMass b) • μ) univ=1
  rw [Measure.smul_apply,smul_eq_mul,hmass,← ENNReal.ofReal_mul (by positivity : 0≤1/signedGroupedTotalMass b),
    one_div_mul_cancel hC.ne',ENNReal.ofReal_one]

theorem normalizedSignedErrorMeasure_integral (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (n : ℕ) (hm : 0<signedSquareFiniteMass b n) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂normalizedSignedErrorMeasure b n)=
      ((n:ℝ)*(∫ x in (0:ℝ)..1,(signedTailError b n x)^2*ψ x))/signedSquareFiniteMass b n := by
  unfold normalizedSignedErrorMeasure
  rw [MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,signedTailSquareMeasure_integral b hb n ψ]
  ring

theorem normalizedSignedTargetMeasure_integral (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂normalizedSignedTargetMeasure b)=
      (∫ x,ψ x ∂signedGroupedGridMeasure b)/signedGroupedTotalMass b := by
  have hC := signedGroupedTotalMass_pos b hb hNZ
  unfold normalizedSignedTargetMeasure
  rw [MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

theorem normalizedSignedErrorMeasure_eventually_probability (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) :
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (normalizedSignedErrorMeasure b n) := by
  filter_upwards [signedSquareFiniteMass_eventually_pos b hb hNZ] with n hm
  exact normalizedSignedErrorMeasure_probability b hb n hm

#print axioms normalizedSignedErrorMeasure_probability
#print axioms normalizedSignedTargetMeasure_probability
#print axioms normalizedSignedErrorMeasure_eventually_probability
end SineSharpLower
