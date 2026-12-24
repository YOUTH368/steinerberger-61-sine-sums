/- SPDX-License-Identifier: MIT -/
import QuarticProfiniteResidueLimits
import QuarticResidueCompactness
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- Every actual raw max-BL subsequential limit arises from some compatible
residue assignment, and conversely each assignment is realized by explicit
divergent integers. This is an exact characterization of the cluster set
using finite LP residue values. -/
theorem actualOriginalQuartic_cluster_limits_iff (L:ℝ) :
    (∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>originalQuarticScaledBL (p k)) atTop (𝓝 L)) ↔
    ∃ r:ℕ→ℕ,CompatibleResidues r ∧ Tendsto (fun M=>quarticResidueValue M (r M)) atTop (𝓝 L) := by
  constructor
  · rintro ⟨p,hp,hlim⟩
    obtain ⟨r,hr,φ,hφ,hres⟩ := extract_stabilized_residues p
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    obtain ⟨A,hA,herr⟩ := actualOriginalQuartic_stabilized_residues (p∘φ) r (hp.comp hφt) hres
    have hEq : A=L := tendsto_nhds_unique hA (hlim.comp hφt)
    subst A
    refine ⟨r,hr,?_⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [Eventually.of_forall herr,actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hm hη'
    rw [Real.dist_eq,abs_sub_comm]
    exact hm.trans_lt hη'
  · rintro ⟨r,hr,hlim⟩
    let p := representative r
    have hp := representative_tendsto r
    obtain ⟨A,hA,herr⟩ := actualOriginalQuartic_stabilized_residues p r hp (representative_residue r hr)
    have hlimA : Tendsto (fun M=>quarticResidueValue M (r M)) atTop (𝓝 A) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [Eventually.of_forall herr,actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hm hη'
      rw [Real.dist_eq,abs_sub_comm]
      exact hm.trans_lt hη'
    have hEq : A=L := tendsto_nhds_unique hlimA hlim
    exact ⟨p,hp,hEq ▸ hA⟩

/-- The same cluster set theorem for genuine original finite and atomic
measures, not the surrogate supremum definition. -/
theorem actualOriginalQuartic_measure_cluster_limits_iff (L:ℝ) :
    (∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (p k) 4) (actualAtomPowerMeasure 4) 2) atTop (𝓝 L)) ↔
    ∃ r:ℕ→ℕ,CompatibleResidues r ∧ Tendsto (fun M=>quarticResidueValue M (r M)) atTop (𝓝 L) := by
  rw [←actualOriginalQuartic_cluster_limits_iff L]
  constructor
  · rintro ⟨p,hp,hlim⟩
    refine ⟨p,hp,hlim.congr' ?_⟩
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact (originalQuarticScaledBL_eq_measure _ hk).symm
  · rintro ⟨p,hp,hlim⟩
    refine ⟨p,hp,hlim.congr' ?_⟩
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact originalQuarticScaledBL_eq_measure _ hk

#print axioms actualOriginalQuartic_cluster_limits_iff
#print axioms actualOriginalQuartic_measure_cluster_limits_iff
end SineResonance
