/- SPDX-License-Identifier: MIT -/
import SharpSignedBLLimit
import SharpSignedActualMeasure
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower
open SineSquareTail

/-- The genuine BL norm between the finite weighted density measure and
the rational atomic measure from nonnegative weights. -/
def nonnegWeightedBLNormMeasure (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : ℝ→ℝ, BLAdmissible ψ ∧
    r=|(∫ x,ψ x ∂signedTailSquareMeasure b n)-
      (∫ x,ψ x ∂squareGridMeasure b)|}

theorem nonnegWeightedBLNormMeasure_eq (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hpos : ∀ i,0≤b i) (n : ℕ) :
    nonnegWeightedBLNormMeasure b n=signedBLNorm b n := by
  have hsum : Summable b := hb.of_abs
  unfold nonnegWeightedBLNormMeasure signedBLNorm signedBLValues
  congr 1
  ext r
  constructor
  · rintro ⟨ψ,hψ,hr⟩
    refine ⟨ψ,hψ,?_⟩
    rw [hr,signedTailSquareMeasure_integral b hb n ψ,
      squareGridMeasure_integral b hpos hsum ψ 1 zero_le_one (blAdmissible_unit ψ hψ).2.2]
    rfl
  · rintro ⟨ψ,hψ,hr⟩
    refine ⟨ψ,hψ,?_⟩
    rw [signedTailSquareMeasure_integral b hb n ψ,
      squareGridMeasure_integral b hpos hsum ψ 1 zero_le_one (blAdmissible_unit ψ hψ).2.2]
    exact hr

/-- Exact BL asymptotic for arbitrary nonnegative coefficients with
summable logarithmic moment, directly for genuine measures. -/
theorem nonneg_weighted_measure_BL_exact_limit (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) (hpos : ∀ i,0≤b i) :
    Tendsto (fun n : ℕ=>blScale n*nonnegWeightedBLNormMeasure b n) atTop
      (𝓝 (signedBLConstant b)) := by
  simp_rw [nonnegWeightedBLNormMeasure_eq b hb hpos]
  exact signed_BL_norm_exact_limit b hb hLb

#print axioms nonnegWeightedBLNormMeasure_eq
#print axioms nonneg_weighted_measure_BL_exact_limit
end SineSharpLower
