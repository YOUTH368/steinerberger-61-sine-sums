/- SPDX-License-Identifier: MIT -/
import SquareCircleTest
import ActualSquareMeasure
import ActualFourierAll
import ActualSineReflection
import SquareGridMeasure
import SquareGridSine

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

private theorem coeff_nonneg_weak (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

def centeredSquareLimitMeasure : Measure ℝ := squareGridMeasure coeff

instance centeredSquareLimitMeasure_finite : IsFiniteMeasure centeredSquareLimitMeasure :=
  squareGridMeasure_finite coeff coeff_nonneg_weak coeff_hasSum.summable

theorem centeredSquareLimitMeasure_cos (h : ℤ) :
    (∫ x, Real.cos (2*Real.pi*(h:ℝ)*x) ∂centeredSquareLimitMeasure) =
      centeredSquareFourierTarget h := by
  unfold centeredSquareLimitMeasure
  rw [squareGridMeasure_integral coeff coeff_nonneg_weak coeff_hasSum.summable _ 1 (by norm_num)
    (fun x => Real.abs_cos_le_one _), squareGridEval_cos]
  rfl

theorem centeredSquareLimitMeasure_sin (h : ℤ) :
    (∫ x, Real.sin (2*Real.pi*(h:ℝ)*x) ∂centeredSquareLimitMeasure) = 0 := by
  unfold centeredSquareLimitMeasure
  rw [squareGridMeasure_integral coeff coeff_nonneg_weak coeff_hasSum.summable _ 1 (by norm_num)
    (fun x => Real.abs_sin_le_one _), squareGridEval_sin]

theorem actualSquareMeasure_cos (n : ℕ) (h : ℤ) :
    (∫ x, Real.cos (2*Real.pi*(h:ℝ)*x) ∂actualSquareMeasure n) =
      (n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2*wave h x) := by
  rw [actualSquareMeasure_integral]
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold actualSquareDensity wave
  rw [show x * ((h:ℝ)*(2*Real.pi)) = 2*Real.pi*(h:ℝ)*x by ring]
  ring

theorem actualSquareMeasure_sin (n : ℕ) (h : ℤ) :
    (∫ x, Real.sin (2*Real.pi*(h:ℝ)*x) ∂actualSquareMeasure n) = 0 := by
  rw [actualSquareMeasure_integral]
  simp only [smul_eq_mul]
  have he : (∫ x, actualSquareDensity n x * Real.sin (2*Real.pi*(h:ℝ)*x) ∂unitMeasure) =
      (n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2*Real.sin (2*Real.pi*(h:ℝ)*x)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold actualSquareDensity
    ring
  rw [he,centeredSine_test_sin_zero,mul_zero]

theorem actualSquareMeasure_fourier_error (n : ℕ) (hn : 0 < n) (h : ℤ) :
    ‖circleTestCLM (actualSquareMeasure n) (fourier h) -
      circleTestCLM centeredSquareLimitMeasure (fourier h)‖ ≤
      (16+12*|(h:ℝ)|)/(Real.pi^2*(n:ℝ)) := by
  have he : circleTestCLM (actualSquareMeasure n) (fourier h) -
      circleTestCLM centeredSquareLimitMeasure (fourier h) =
      (((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*wave h x)
        - centeredSquareFourierTarget h : ℝ):ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re,Complex.ofReal_re, circleTestCLM_fourier_re,
        circleTestCLM_fourier_re,actualSquareMeasure_cos,centeredSquareLimitMeasure_cos]
    · rw [Complex.sub_im,Complex.ofReal_im,circleTestCLM_fourier_im,circleTestCLM_fourier_im,
        actualSquareMeasure_sin,centeredSquareLimitMeasure_sin,sub_zero]
  rw [he, Complex.norm_real,Real.norm_eq_abs]
  exact centeredSquare_fourier_error_all n hn h

theorem actualSquareMeasure_fourier_tendsto (h : ℤ) :
    Tendsto (fun n : ℕ => circleTestCLM (actualSquareMeasure n) (fourier h)) atTop
      (𝓝 (circleTestCLM centeredSquareLimitMeasure (fourier h))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (g := fun n : ℕ => (16+12*|(h:ℝ)|)/(Real.pi^2*(n:ℝ)))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact actualSquareMeasure_fourier_error n hn h
  · have hp : 0 < Real.pi^2 := by positivity
    exact (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hp))

/-- Actual normalized squared error measures converge weakly on the circle to the
countable weighted Dirac-grid measure, against every continuous complex-valued test. -/
theorem actualSquareMeasure_weak_tendsto (ψ : C(SquareUnitCircle,ℂ)) :
    Tendsto (fun n : ℕ => ∫ x, ψ (x:SquareUnitCircle) ∂actualSquareMeasure n) atTop
      (𝓝 (∫ x, ψ (x:SquareUnitCircle) ∂centeredSquareLimitMeasure)) := by
  change Tendsto (fun n : ℕ => circleTestCLM (actualSquareMeasure n) ψ) atTop
      (𝓝 (circleTestCLM centeredSquareLimitMeasure ψ))
  apply square_tendsto_apply_of_tendsto_fourier
    (fun n => circleTestCLM (actualSquareMeasure n))
    (circleTestCLM centeredSquareLimitMeasure)
    (|centeredSquareConstant|+2/Real.pi^2)
  · exact Eventually.of_forall fun n => (norm_circleTestCLM_le _).trans (actualSquareMeasure_uniform_mass n)
  · exact actualSquareMeasure_fourier_tendsto

#print axioms actualSquareMeasure_fourier_error
#print axioms actualSquareMeasure_fourier_tendsto
#print axioms actualSquareMeasure_weak_tendsto
end SineSquareTail
