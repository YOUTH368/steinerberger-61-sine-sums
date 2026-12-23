/- SPDX-License-Identifier: MIT -/
import SharpSignedL2Identity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
open scoped ENNReal
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

/-- Genuine finite nonnegative measure of a signed coefficient cosine-tail
series squared, normalized by n. -/
def signedTailSquareMeasure (b : ℕ→ℝ) (n : ℕ) : Measure ℝ :=
  unitMeasure.withDensity (fun x=>ENNReal.ofReal ((n:ℝ)*(signedTailError b n x)^2))

theorem signedTailSquare_integrable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    Integrable (fun x=> (signedTailError b n x)^2) unitMeasure := by
  have h : MemLp (signedTailError b n) 2 unitMeasure :=
    (memLp_congr_ae (ae_signedTailError_eq_L2 b hb n)).2 (Lp.memLp _)
  exact h.integrable_sq

theorem signedTailSquareMeasure_finite (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    IsFiniteMeasure (signedTailSquareMeasure b n) := by
  let f := fun x : ℝ=> (n:ℝ)*(signedTailError b n x)^2
  have hf : Integrable f unitMeasure := (signedTailSquare_integrable b hb n).const_mul _
  have hnn : 0 ≤ᵐ[unitMeasure] f := Eventually.of_forall fun x=>by dsimp [f]; positivity
  refine ⟨?_⟩
  change (unitMeasure.withDensity (fun x=>ENNReal.ofReal (f x))) univ<∞
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hf hnn]
  exact ENNReal.ofReal_lt_top

theorem signedTailSquareMeasure_integral (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ)
    (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂signedTailSquareMeasure b n)=
      (n:ℝ)*(∫ x in (0:ℝ)..1,(signedTailError b n x)^2*ψ x) := by
  let f := fun x : ℝ=> (n:ℝ)*(signedTailError b n x)^2
  have hf : Integrable f unitMeasure := (signedTailSquare_integrable b hb n).const_mul _
  have hnonneg (x : ℝ) : 0≤f x := by dsimp [f]; positivity
  change (∫ x,ψ x ∂unitMeasure.withDensity (fun x=>ENNReal.ofReal (f x)))=_
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  have hReal (x : ℝ) : (ENNReal.ofReal (f x)).toReal=f x := ENNReal.toReal_ofReal (hnonneg x)
  simp_rw [hReal,smul_eq_mul]
  have he (x : ℝ) : f x*ψ x=(n:ℝ)*((signedTailError b n x)^2*ψ x) := by unfold f; ring
  simp_rw [he]
  rw [MeasureTheory.integral_const_mul]
  change (n:ℝ)*(∫ x in Ioc (0:ℝ) 1,(signedTailError b n x)^2*ψ x)=_
  rw [← intervalIntegral.integral_of_le zero_le_one]

#print axioms signedTailSquareMeasure_finite
#print axioms signedTailSquareMeasure_integral
end SineSharpLower
