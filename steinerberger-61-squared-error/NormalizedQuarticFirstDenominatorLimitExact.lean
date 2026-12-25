/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFirstOffCombined
import WeightedTotientTannery
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

/-- Denominator aggregation commutes with termwise limits under a summable
totient-weighted positive majorant. This is independent of BL budgets. -/
theorem denominatorAggregate_tendsto_of_dom
    (b:ℕ→ℕ→ℝ) (a W:ℕ→ℝ)
    (hW : Summable (fun k:ℕ=>(Nat.totient (k+1):ℝ)*W (k+1)))
    (hlim : ∀q:ℕ,0<q→Tendsto (fun M=>b M q) atTop (𝓝 (a q)))
    (hB : ∀ᶠ M in atTop,∀q:ℕ,0<q→0≤b M q ∧ b M q≤W q) :
    Tendsto (fun M=>denominatorAggregate (b M) 1) atTop
      (𝓝 (denominatorAggregate a 1)) :=
  weighted_totient_tsum_tendsto b a W hW hlim hB

/-- Actual canonical raw first moment converges to the full denominator sum.
The exact scalar 1/5 cap gives a summable bound, including non-origin
denominators; no sum-BL comparison is used. -/
theorem canonicalFirst_tendsto_denominatorSum_exact :
    Tendsto canonicalQuarticRawFirstMoment atTop (𝓝 (denominatorAggregate actualFirst 1)) := by
  let W : ℕ→ℝ := fun q=>(1/5)*(qWeightMass q)^4/(q:ℝ)^2
  have hWtail : Summable (fun k:ℕ=>(Nat.totient (k+2):ℝ)*W (k+2)) :=
    (denominatorFirst_off_bound W (fun _ _=>by unfold W; positivity)
      (fun _ _=>le_rfl)).1
  have hW : Summable (fun k:ℕ=>(Nat.totient (k+1):ℝ)*W (k+1)) := by
    apply (summable_nat_add_iff 1).1
    simpa only [show ∀ k:ℕ,k+1+1=k+2 from fun k=>by omega] using hWtail
  have h := denominatorAggregate_tendsto_of_dom truncatedFirst actualFirst W hW
      truncatedFirst_tendsto (Eventually.of_forall fun M q hq=>
        ⟨by unfold truncatedFirst; exact integral_nonneg (fun _=>by positivity),
          truncatedFirst_weighted_cap M q hq (1/5) scalarWeightedQuartic_le_fifth⟩)
  apply h.congr'
  exact Eventually.of_forall (fun M=>by
    rw [canonicalQuarticRawFirstMoment_denominator,
      finiteDenominatorAggregate_eq M 1 _ (truncatedFirst_zero M)])

#print axioms denominatorAggregate_tendsto_of_dom
#print axioms canonicalFirst_tendsto_denominatorSum_exact
end NormalizedQuarticGap
