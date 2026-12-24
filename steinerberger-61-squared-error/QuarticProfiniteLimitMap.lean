/- SPDX-License-Identifier: MIT -/
import QuarticProfiniteClusterSet
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- The actual raw max-BL cluster-value function on the compact inverse limit
of all factorial residue grids. -/
def quarticProfiniteLimit (a:CoherentGrid) : ℝ :=
  Classical.choose (actualOriginalQuartic_compatible_residue_limit a.residues a.compatible)

theorem quarticProfiniteLimit_spec (a:CoherentGrid) :
    Tendsto (fun k=>((representative a.residues k:ℕ):ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure (representative a.residues k) 4) (actualAtomPowerMeasure 4) 2)
      atTop (𝓝 (quarticProfiniteLimit a)) ∧
    ∀ M, |quarticProfiniteLimit a-quarticResidueValue M (a.residues M)|≤
      quarticMajorantTail quarticActualMajorant M :=
  Classical.choose_spec (actualOriginalQuartic_compatible_residue_limit a.residues a.compatible)

/-- Uniformly small approximation by finite-coordinate LPs makes the actual
profinite limit map continuous, despite the original integer sequence not
being convergent. -/
theorem quarticProfiniteLimit_continuous : Continuous quarticProfiniteLimit := by
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨M,hM⟩ := (actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const
    (show 0<η/2 by positivity)).exists
  have hcoord : Continuous (fun b:CoherentGrid=>b.val M) :=
    (continuous_apply M).comp continuous_subtype_val
  have heq : ∀ᶠ b in 𝓝 a,b.val M=a.val M := by
    have hm : {a.val M} ∈ 𝓝 (a.val M) := mem_nhds_discrete.mpr (by simp)
    exact hcoord.continuousAt.eventually hm
  filter_upwards [heq] with b hb
  have ha := (quarticProfiniteLimit_spec a).2 M
  have hb' := (quarticProfiniteLimit_spec b).2 M
  have he : b.residues M=a.residues M := congrArg Fin.val hb
  rw [he] at hb'
  have htri := abs_sub_le (quarticProfiniteLimit b) (quarticResidueValue M (a.residues M)) (quarticProfiniteLimit a)
  rw [abs_sub_comm (quarticResidueValue M (a.residues M)) (quarticProfiniteLimit a)] at htri
  rw [Real.dist_eq]
  linarith

/-- The exact set of actual quartic raw max-BL finite subsequential limits
is the compact image of the coherent residue grid. -/
theorem actualOriginalQuartic_measure_cluster_set :
    {L:ℝ | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (p k) 4) (actualAtomPowerMeasure 4) 2) atTop (𝓝 L)}
      = range quarticProfiniteLimit := by
  ext L
  rw [Set.mem_ofPred_eq,actualOriginalQuartic_measure_cluster_limits_iff]
  constructor
  · rintro ⟨r,hr,hL⟩
    let a := coherentOfResidues r hr
    have hlimA : Tendsto (fun M=>quarticResidueValue M (r M)) atTop (𝓝 (quarticProfiniteLimit a)) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hε
      rw [Real.dist_eq,abs_sub_comm]
      exact ((quarticProfiniteLimit_spec a).2 M).trans_lt hε
    exact ⟨a,tendsto_nhds_unique hlimA hL⟩
  · rintro ⟨a,rfl⟩
    refine ⟨a.residues,a.compatible,?_⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hε
    rw [Real.dist_eq,abs_sub_comm]
    exact ((quarticProfiniteLimit_spec a).2 M).trans_lt hε

theorem actualOriginalQuartic_measure_cluster_set_compact :
    IsCompact {L:ℝ | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (p k) 4) (actualAtomPowerMeasure 4) 2) atTop (𝓝 L)} := by
  rw [actualOriginalQuartic_measure_cluster_set]
  exact isCompact_range quarticProfiniteLimit_continuous

#print axioms quarticProfiniteLimit_continuous
#print axioms actualOriginalQuartic_measure_cluster_set
#print axioms actualOriginalQuartic_measure_cluster_set_compact
end SineResonance
