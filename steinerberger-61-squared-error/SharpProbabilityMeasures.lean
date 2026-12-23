/- SPDX-License-Identifier: MIT -/
import SharpProbabilityBLComparison
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
open scoped ENNReal
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineGeneralP

/-- Actual probability measure of the squared-error densities, once the
finite mass is positive. The base measure is the unit interval (0,1]. -/
def normalizedSquareErrorMeasure (n : ℕ) : Measure ℝ :=
  unitMeasure.withDensity (fun x=>ENNReal.ofReal (((n:ℝ)/actualSquareMass n)*
    (centeredSine n x-rateLimit x)^2))

/-- Actual normalized rational atomic limiting probability measure. -/
def normalizedSquareTargetMeasure : Measure ℝ :=
  ENNReal.ofReal (1/centeredSquareConstant) • squareGridMeasure coeff

theorem actualSquareError_integrable (n : ℕ) (hn : 0<n) :
    Integrable (fun x=> (centeredSine n x-rateLimit x)^2) unitMeasure := by
  have h : MemLp (fun x=>centeredSine n x-rateLimit x) 2 unitMeasure :=
    (memLp_congr_ae (ae_centeredError_eq_weighted_cosineTail n hn)).2 (Lp.memLp _)
  exact h.integrable_sq

theorem normalizedSquareErrorMeasure_probability (n : ℕ) (hn : 0<n) (hm : 0<actualSquareMass n) :
    IsProbabilityMeasure (normalizedSquareErrorMeasure n) := by
  let f := fun x : ℝ=> ((n:ℝ)/actualSquareMass n)*(centeredSine n x-rateLimit x)^2
  have hf : Integrable f unitMeasure := (actualSquareError_integrable n hn).const_mul _
  have hnn : 0 ≤ᵐ[unitMeasure] f := Eventually.of_forall fun x=>by dsimp [f]; positivity
  refine ⟨?_⟩
  change (unitMeasure.withDensity (fun x=>ENNReal.ofReal (f x))) univ=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hf hnn]
  have h : (∫ x,f x ∂unitMeasure)=1 := by
    unfold f
    rw [MeasureTheory.integral_const_mul]
    change ((n:ℝ)/actualSquareMass n)*(∫ x in Ioc (0:ℝ) 1,(centeredSine n x-rateLimit x)^2)=1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have he : ((n:ℝ)/actualSquareMass n)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2)=
        actualSquareMass n/actualSquareMass n := by
      calc
        _ = ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2))/actualSquareMass n := by ring
        _ = _ := rfl
    rw [he,div_self hm.ne']
  rw [h,ENNReal.ofReal_one]

theorem normalizedSquareTargetMeasure_probability : IsProbabilityMeasure normalizedSquareTargetMeasure := by
  let μ := squareGridMeasure coeff
  let : IsFiniteMeasure μ := squareGridMeasure_finite coeff sharp_coeff_nonneg coeff_hasSum.summable
  have hμ : μ.real univ=centeredSquareConstant := by
    rw [← actualSquareTargetMass_eq_constant]
    unfold actualSquareTargetMass μ
    rw [MeasureTheory.integral_const,smul_eq_mul,mul_one]
  have hmass : μ univ=ENNReal.ofReal centeredSquareConstant := by
    rw [← hμ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ⟨?_⟩
  change (ENNReal.ofReal (1/centeredSquareConstant) • μ) univ=1
  rw [Measure.smul_apply,smul_eq_mul,hmass,← ENNReal.ofReal_mul
    (by positivity [centeredSquareConstant_pos_actual] : 0≤1/centeredSquareConstant)]
  rw [one_div_mul_cancel centeredSquareConstant_pos_actual.ne',ENNReal.ofReal_one]

theorem normalizedSquareErrorMeasure_integral (n : ℕ) (hn : 0<n) (hm : 0<actualSquareMass n)
    (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂normalizedSquareErrorMeasure n)=
      ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x))/actualSquareMass n := by
  let f := fun x : ℝ=> ((n:ℝ)/actualSquareMass n)*(centeredSine n x-rateLimit x)^2
  have hf : Integrable f unitMeasure := (actualSquareError_integrable n hn).const_mul _
  have hnonneg (x : ℝ) : 0≤f x := by dsimp [f]; positivity
  change (∫ x,ψ x ∂unitMeasure.withDensity (fun x=>ENNReal.ofReal (f x)))=_
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  have hReal (x : ℝ) : (ENNReal.ofReal (f x)).toReal=f x := ENNReal.toReal_ofReal (hnonneg x)
  simp_rw [hReal,smul_eq_mul]
  have he (x : ℝ) :
      f x*ψ x=((n:ℝ)/actualSquareMass n)*((centeredSine n x-rateLimit x)^2*ψ x) := by unfold f; ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul]
  change ((n:ℝ)/actualSquareMass n)*(∫ x in Ioc (0:ℝ) 1,(centeredSine n x-rateLimit x)^2*ψ x)=_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  ring

theorem normalizedSquareTargetMeasure_integral (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂normalizedSquareTargetMeasure)=
      (∫ x,ψ x ∂squareGridMeasure coeff)/centeredSquareConstant := by
  unfold normalizedSquareTargetMeasure
  rw [MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal (by positivity [centeredSquareConstant_pos_actual]),smul_eq_mul]
  ring

theorem actualProbabilityBLTestError_measure (n : ℕ) (hn : 0<n) (hm : 0<actualSquareMass n) (ψ : ℝ→ℝ) :
    actualProbabilityBLTestError n ψ=(∫ x,ψ x ∂normalizedSquareErrorMeasure n)-
      (∫ x,ψ x ∂normalizedSquareTargetMeasure) := by
  unfold actualProbabilityBLTestError
  rw [normalizedSquareErrorMeasure_integral n hn hm ψ,normalizedSquareTargetMeasure_integral]

theorem normalizedSquareErrorMeasure_eventually_probability :
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (normalizedSquareErrorMeasure n) := by
  filter_upwards [actualSquareMass_eventually_pos,eventually_ge_atTop (1:ℕ)] with n hm hn
  exact normalizedSquareErrorMeasure_probability n (by omega) hm

#print axioms actualSquareError_integrable
#print axioms normalizedSquareErrorMeasure_probability
#print axioms normalizedSquareTargetMeasure_probability
#print axioms actualProbabilityBLTestError_measure
#print axioms normalizedSquareErrorMeasure_eventually_probability
end SineSharpLower
