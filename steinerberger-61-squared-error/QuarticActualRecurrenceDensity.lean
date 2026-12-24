/- SPDX-License-Identifier: MIT -/
import PeriodicRecurrenceDensity
import QuarticActualProfiniteShadowing
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators

namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

/-- Every neighborhood of every actual normalized cluster value has
strictly positive lower empirical frequency, for either BL budget. -/
theorem actualQuartic_normalized_cluster_positive_frequency (sum : Bool) (L η : ℝ)
    (hL : L ∈ actualQuarticNormalizedClusterSet sum) (hη : 0 < η) :
    ∃ M : ℕ, 0 < modulus M ∧ ∀ᶠ n in atTop,
      (2*(modulus M:ℝ))⁻¹ ≤ meanSequence
      (fun i=>if |actualQuarticNormalizedScaledMeasure sum i-L|<η then (1:ℝ) else 0) n := by
  obtain ⟨M,j,hQ,hj,h⟩ := actualQuartic_normalized_cluster_recurrent_residue sum L η hL hη
  exact ⟨M,hQ,recurrence_positive_frequency _ _ _ _ _ hQ hj h⟩

#print axioms actualQuartic_normalized_cluster_positive_frequency
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- Every neighborhood of every genuine raw cluster value has
strictly positive lower empirical frequency, for both BL budgets. -/
theorem actualQuartic_raw_cluster_positive_frequency (sum : Bool) (L η : ℝ)
    (hL : L ∈ actualQuarticRawClusterSet sum) (hη : 0 < η) :
    ∃ M : ℕ, 0 < modulus M ∧ ∀ᶠ n in atTop,
      (2*(modulus M:ℝ))⁻¹ ≤ meanSequence
      (fun i=>if |actualQuarticRawScaledMeasure sum i-L|<η then (1:ℝ) else 0) n := by
  obtain ⟨M,j,hQ,hj,h⟩ := actualQuartic_raw_cluster_recurrent_residue sum L η hL hη
  exact ⟨M,hQ,recurrence_positive_frequency _ _ _ _ _ hQ hj h⟩

#print axioms actualQuartic_raw_cluster_positive_frequency
end SineResonance
