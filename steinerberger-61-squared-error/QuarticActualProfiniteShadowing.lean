/- SPDX-License-Identifier: MIT -/
import QuarticEmpiricalActual
import GenericProfiniteShadowing
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

theorem actualQuartic_normalized_profinite_shadowing (sum : Bool) :
    Tendsto (fun n=>actualQuarticNormalizedScaledMeasure sum n-
      quarticNormalizedProfiniteLimit sum (coherentGridOfNat n)) atTop (𝓝 0) := by
  apply shadowing_of_periodic_approx _ _ modulus (quarticNormalizedResidueLP sum)
    normalizedQuarticTail (max normalizedQuarticCutoff.M₀ 1)
    normalizedQuarticTail_tendsto (actualQuartic_normalized_periodic_approx sum)
  intro M hm n
  have h := (quarticNormalizedProfiniteLimit_spec sum (coherentGridOfNat n)).2 M hm
  exact h

theorem actualQuartic_normalized_cluster_recurrent_residue (sum : Bool) (L η : ℝ)
    (hL : L∈actualQuarticNormalizedClusterSet sum) (hη:0<η) :
    ∃ M j:ℕ,0 < modulus M ∧ j < modulus M ∧
      ∀ᶠ n in atTop,n % modulus M = j → |actualQuarticNormalizedScaledMeasure sum n-L|<η := by
  rw [actualQuartic_normalized_cluster_set] at hL
  obtain ⟨a,ha⟩ := hL
  apply recurrent_residue_of_periodic_approx _ modulus (quarticNormalizedResidueLP sum)
    normalizedQuarticTail (max normalizedQuarticCutoff.M₀ 1) L a.residues
    (fun M _=>modulus_pos M) (fun M _=>a.compatible.1 M)
    normalizedQuarticTail_tendsto (actualQuartic_normalized_periodic_approx sum) _ η hη
  intro M hm
  rw [← ha]
  exact (quarticNormalizedProfiniteLimit_spec sum a).2 M hm

#print axioms actualQuartic_normalized_profinite_shadowing
#print axioms actualQuartic_normalized_cluster_recurrent_residue
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

theorem actualQuartic_raw_profinite_shadowing (sum : Bool) :
    Tendsto (fun n=>actualQuarticRawScaledMeasure sum n-
      quarticRawProfiniteLimit sum (coherentGridOfNat n)) atTop (𝓝 0) := by
  apply shadowing_of_periodic_approx _ _ modulus (quarticRawResidueValue sum)
    (quarticMajorantTail quarticActualMajorant) 0
    actualQuartic_full_scaled_cutoff_tail_tendsto
    (fun M _=>actualQuartic_raw_periodic_approx sum M)
  intro M _ n
  exact quarticRawProfiniteLimit_approx sum (coherentGridOfNat n) M

theorem actualQuartic_raw_cluster_recurrent_residue (sum : Bool) (L η : ℝ)
    (hL : L∈actualQuarticRawClusterSet sum) (hη:0<η) :
    ∃ M j:ℕ,0 < modulus M ∧ j < modulus M ∧
      ∀ᶠ n in atTop,n % modulus M = j → |actualQuarticRawScaledMeasure sum n-L|<η := by
  rw [actualQuartic_raw_cluster_set] at hL
  obtain ⟨a,ha⟩ := hL
  apply recurrent_residue_of_periodic_approx _ modulus (quarticRawResidueValue sum)
    (quarticMajorantTail quarticActualMajorant) 0 L a.residues
    (fun M _=>modulus_pos M) (fun M _=>a.compatible.1 M)
    actualQuartic_full_scaled_cutoff_tail_tendsto
    (fun M _=>actualQuartic_raw_periodic_approx sum M) _ η hη
  intro M _
  rw [← ha]
  exact quarticRawProfiniteLimit_approx sum a M

#print axioms actualQuartic_raw_profinite_shadowing
#print axioms actualQuartic_raw_cluster_recurrent_residue
end SineResonance
