/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

def actualSquareDensity (n : ℕ) (x : ℝ) : ℝ :=
  (n:ℝ)*(centeredSine n x-rateLimit x)^2

def actualSquareMeasure (n : ℕ) : Measure ℝ :=
  unitMeasure.withDensity (fun x => ENNReal.ofReal (actualSquareDensity n x))

theorem actualSquareDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ actualSquareDensity n x := by
  unfold actualSquareDensity
  positivity

theorem actualSquareDensity_integrable (n : ℕ) : Integrable (actualSquareDensity n) unitMeasure := by
  by_cases hn : n=0
  · subst n
    have hzero : actualSquareDensity 0 = 0 := by ext x; simp [actualSquareDensity]
    rw [hzero]
    exact integrable_zero _ _ _
  let F : UnitL2 := ∑' m, centeredTermL2 n m
  have hF : MemLp (fun x => centeredSine n x-rateLimit x) 2 unitMeasure :=
    (Lp.memLp F).ae_eq (ae_centeredError_eq_weighted_cosineTail n (Nat.pos_of_ne_zero hn)).symm
  have hi := hF.integrable_mul hF
  change Integrable (fun x => (n:ℝ)*(centeredSine n x-rateLimit x)^2) unitMeasure
  simpa only [pow_two,Pi.mul_apply] using hi.const_mul (n:ℝ)

theorem actualSquareMeasure_apply_univ (n : ℕ) :
    actualSquareMeasure n Set.univ =
      ENNReal.ofReal ((n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2)) := by
  rw [actualSquareMeasure, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (actualSquareDensity_integrable n)
      (Eventually.of_forall (actualSquareDensity_nonneg n))]
  change ENNReal.ofReal (∫ x, (n:ℝ)*(centeredSine n x-rateLimit x)^2 ∂unitMeasure) = _
  rw [integral_const_mul,intervalIntegral.integral_of_le zero_le_one]
  rfl

instance actualSquareMeasure_finite (n : ℕ) : IsFiniteMeasure (actualSquareMeasure n) :=
  ⟨by rw [actualSquareMeasure_apply_univ]; exact ENNReal.ofReal_lt_top⟩

theorem actualSquareMeasure_real_univ (n : ℕ) :
    (actualSquareMeasure n).real Set.univ =
      (n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) := by
  rw [measureReal_def,actualSquareMeasure_apply_univ,ENNReal.toReal_ofReal]
  apply mul_nonneg (by positivity)
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg fun x => sq_nonneg _

theorem actualSquareMeasure_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (ψ : ℝ → E) :
    ∫ x, ψ x ∂actualSquareMeasure n =
      ∫ x, actualSquareDensity n x • ψ x ∂unitMeasure := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (actualSquareDensity n x)) unitMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable (actualSquareDensity_integrable n).aemeasurable
  rw [actualSquareMeasure,integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (actualSquareDensity_nonneg n _)]

theorem actualSquareMeasure_uniform_mass (n : ℕ) :
    (actualSquareMeasure n).real Set.univ ≤ |centeredSquareConstant|+2/Real.pi^2 := by
  by_cases hn : n=0
  · subst n
    rw [actualSquareMeasure_real_univ,Nat.cast_zero,zero_mul]
    positivity
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hb := (le_abs_self _).trans (centeredSquare_finite_error n hn')
  have hc : 2/(Real.pi^2*(n:ℝ)) ≤ 2/Real.pi^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact le_mul_of_one_le_right (by positivity) hnR
  rw [actualSquareMeasure_real_univ]
  linarith [le_abs_self centeredSquareConstant]

#print axioms actualSquareDensity_integrable
#print axioms actualSquareMeasure_apply_univ
#print axioms actualSquareMeasure_integral
#print axioms actualSquareMeasure_uniform_mass
end SineSquareTail
