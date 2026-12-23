/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedMeasure
import SharpSignedBLMaxNorm
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower

/-- Alternative max-budget BL norm directly for actual signed-weight
error measures and their genuine positive rational atom target. -/
def signedWeightedBLMaxNormMeasure (b : ℕ→ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : ℝ→ℝ, BLMaxAdmissible ψ ∧
    r=|(∫ x,ψ x ∂signedTailSquareMeasure b n)-
      (∫ x,ψ x ∂signedGroupedGridMeasure b)|}

theorem signedWeightedBLMaxNormMeasure_eq (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (n : ℕ) :
    signedWeightedBLMaxNormMeasure b n=signedBLMaxNorm b n := by
  unfold signedWeightedBLMaxNormMeasure signedBLMaxNorm signedBLMaxValues
  congr 1
  ext r
  constructor
  · rintro ⟨ψ,hψ,hr⟩
    refine ⟨ψ,hψ,?_⟩
    rw [hr,signedTailSquareMeasure_integral b hb n ψ,
      signedGroupedGridMeasure_integral b hb ψ 1 zero_le_one hψ.2.2]
    rfl
  · rintro ⟨ψ,hψ,hr⟩
    refine ⟨ψ,hψ,?_⟩
    rw [signedTailSquareMeasure_integral b hb n ψ,
      signedGroupedGridMeasure_integral b hb ψ 1 zero_le_one hψ.2.2]
    exact hr

theorem signed_weighted_measure_BL_maxNorm_exact_limit (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) :
    Tendsto (fun n : ℕ=>blScale n*signedWeightedBLMaxNormMeasure b n) atTop
      (𝓝 (signedBLConstant b)) := by
  simp_rw [signedWeightedBLMaxNormMeasure_eq b hb]
  exact signed_BL_maxNorm_exact_limit b hb hLb

#print axioms signedWeightedBLMaxNormMeasure_eq
#print axioms signed_weighted_measure_BL_maxNorm_exact_limit
end SineSharpLower
