/- SPDX-License-Identifier: MIT -/
import QuarticOriginalSumConditionalComplete
import QuarticResidueCompactness
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def quarticSumResidueValue (M j:ℕ) : ℝ :=
  LPOptimal true (rationalGrid (modulus M))
    (gridMassCorrection (sharpPositivePrefix M) sharpFourierWeight (modulus M) j 4)
    (∑ r∈rationalGrid (modulus M), gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (modulus M) 4 r)

/-- All actual stabilized-residue sequences have finite limits. These limits
are approximated uniformly in the choice of residues by the finite LP values. -/
theorem actualOriginalQuartic_sum_stabilized_residues (p r:ℕ→ℕ)
    (hp:Tendsto p atTop atTop)
    (hres:∀ M,∀ᶠ k in atTop,p k % modulus M=r M) :
    ∃ L:ℝ, Tendsto (fun k=>originalQuarticScaledSumBL (p k)) atTop (𝓝 L) ∧
      ∀ M, |L-quarticSumResidueValue M (r M)|≤quarticMajorantTail quarticActualMajorant M := by
  let G (M n:ℕ) := finiteQuarticRawSumBL (sharpPositivePrefix M) sharpFourierWeight (modulus M) n
  let ε := quarticMajorantTail quarticActualMajorant
  have hcut : ∀ M,∀ᶠ n in atTop,|originalQuarticScaledSumBL n-G M n|≤ε M := by
    intro M
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact actualOriginalQuartic_sumBL_cutoff M n hn
  have hc : ∀ M,Tendsto (fun k=>G M (p k)) atTop (𝓝 (quarticSumResidueValue M (r M))) := by
    intro M
    apply stabilized_residue_limit (G M) p (modulus M) (r M) _ (modulus_pos M) hp (hres M)
    have hS (m:ℕ) (hm : m ∈ sharpPositivePrefix M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
    have hdiv (m:ℕ) (hm : m ∈ sharpPositivePrefix M) : m ∣ modulus M := by
      obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
      exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
    exact actual_finite_quartic_sumBL_progression_limit (sharpPositivePrefix M) sharpFourierWeight
      (modulus M) (r M) (modulus_pos M) hS hdiv
  obtain ⟨L,hL,_⟩ := common_subsequence_limit_of_cutoffs originalQuarticScaledSumBL G ε
    (fun M=>quarticSumResidueValue M (r M)) p hp actualQuartic_full_scaled_cutoff_tail_tendsto
    (Eventually.of_forall hcut) (Eventually.of_forall hc)
  refine ⟨L,hL,?_⟩
  intro M
  exact le_of_tendsto ((hL.sub (hc M)).abs) (hp.eventually (hcut M))

/-- Every compatible residue assignment is realized by an explicit divergent
integer sequence; its original quartic raw sum-BL limit is finite. -/
theorem actualOriginalQuartic_sum_compatible_residue_limit (r:ℕ→ℕ) (hr:CompatibleResidues r) :
    ∃ L:ℝ,Tendsto (fun k=>((representative r k:ℕ):ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure (representative r k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 L) ∧
      ∀ M, |L-quarticSumResidueValue M (r M)|≤quarticMajorantTail quarticActualMajorant M := by
  obtain ⟨L,hL,herr⟩ := actualOriginalQuartic_sum_stabilized_residues (representative r) r
    (representative_tendsto r) (representative_residue r hr)
  refine ⟨L,?_,herr⟩
  apply hL.congr'
  filter_upwards [(representative_tendsto r).eventually (eventually_ge_atTop (2:ℕ))] with k hk
  exact originalQuarticScaledSumBL_eq_measure _ hk



/-- Every actual raw sum-BL subsequential limit arises from some compatible
residue assignment, and conversely each assignment is realized by explicit
divergent integers. This is an exact characterization of the cluster set
using finite LP residue values. -/
theorem actualOriginalQuartic_sum_cluster_limits_iff (L:ℝ) :
    (∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>originalQuarticScaledSumBL (p k)) atTop (𝓝 L)) ↔
    ∃ r:ℕ→ℕ,CompatibleResidues r ∧ Tendsto (fun M=>quarticSumResidueValue M (r M)) atTop (𝓝 L) := by
  constructor
  · rintro ⟨p,hp,hlim⟩
    obtain ⟨r,hr,φ,hφ,hres⟩ := extract_stabilized_residues p
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    obtain ⟨A,hA,herr⟩ := actualOriginalQuartic_sum_stabilized_residues (p∘φ) r (hp.comp hφt) hres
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
    obtain ⟨A,hA,herr⟩ := actualOriginalQuartic_sum_stabilized_residues p r hp (representative_residue r hr)
    have hlimA : Tendsto (fun M=>quarticSumResidueValue M (r M)) atTop (𝓝 A) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [Eventually.of_forall herr,actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hm hη'
      rw [Real.dist_eq,abs_sub_comm]
      exact hm.trans_lt hη'
    have hEq : A=L := tendsto_nhds_unique hlimA hlim
    exact ⟨p,hp,hEq ▸ hA⟩

/-- The same cluster set theorem for genuine original finite and atomic
measures, not the surrogate supremum definition. -/
theorem actualOriginalQuartic_sum_measure_cluster_limits_iff (L:ℝ) :
    (∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (p k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 L)) ↔
    ∃ r:ℕ→ℕ,CompatibleResidues r ∧ Tendsto (fun M=>quarticSumResidueValue M (r M)) atTop (𝓝 L) := by
  rw [←actualOriginalQuartic_sum_cluster_limits_iff L]
  constructor
  · rintro ⟨p,hp,hlim⟩
    refine ⟨p,hp,hlim.congr' ?_⟩
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact (originalQuarticScaledSumBL_eq_measure _ hk).symm
  · rintro ⟨p,hp,hlim⟩
    refine ⟨p,hp,hlim.congr' ?_⟩
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact originalQuarticScaledSumBL_eq_measure _ hk



/-- The actual raw sum-BL cluster-value function on the compact inverse limit
of all factorial residue grids. -/
def quarticSumProfiniteLimit (a:CoherentGrid) : ℝ :=
  Classical.choose (actualOriginalQuartic_sum_compatible_residue_limit a.residues a.compatible)

theorem quarticSumProfiniteLimit_spec (a:CoherentGrid) :
    Tendsto (fun k=>((representative a.residues k:ℕ):ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure (representative a.residues k) 4) (actualAtomPowerMeasure 4) 1)
      atTop (𝓝 (quarticSumProfiniteLimit a)) ∧
    ∀ M, |quarticSumProfiniteLimit a-quarticSumResidueValue M (a.residues M)|≤
      quarticMajorantTail quarticActualMajorant M :=
  Classical.choose_spec (actualOriginalQuartic_sum_compatible_residue_limit a.residues a.compatible)

/-- Uniformly small approximation by finite-coordinate LPs makes the actual
profinite limit map continuous, despite the original integer sequence not
being convergent. -/
theorem quarticSumProfiniteLimit_continuous : Continuous quarticSumProfiniteLimit := by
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
  have ha := (quarticSumProfiniteLimit_spec a).2 M
  have hb' := (quarticSumProfiniteLimit_spec b).2 M
  have he : b.residues M=a.residues M := congrArg Fin.val hb
  rw [he] at hb'
  have htri := abs_sub_le (quarticSumProfiniteLimit b) (quarticSumResidueValue M (a.residues M)) (quarticSumProfiniteLimit a)
  rw [abs_sub_comm (quarticSumResidueValue M (a.residues M)) (quarticSumProfiniteLimit a)] at htri
  rw [Real.dist_eq]
  linarith

/-- The exact set of actual quartic raw sum-BL finite subsequential limits
is the compact image of the coherent residue grid. -/
theorem actualOriginalQuartic_sum_measure_cluster_set :
    {L:ℝ | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (p k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 L)}
      = range quarticSumProfiniteLimit := by
  ext L
  rw [Set.mem_ofPred_eq,actualOriginalQuartic_sum_measure_cluster_limits_iff]
  constructor
  · rintro ⟨r,hr,hL⟩
    let a := coherentOfResidues r hr
    have hlimA : Tendsto (fun M=>quarticSumResidueValue M (r M)) atTop (𝓝 (quarticSumProfiniteLimit a)) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hε
      rw [Real.dist_eq,abs_sub_comm]
      exact ((quarticSumProfiniteLimit_spec a).2 M).trans_lt hε
    exact ⟨a,tendsto_nhds_unique hlimA hL⟩
  · rintro ⟨a,rfl⟩
    refine ⟨a.residues,a.compatible,?_⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [actualQuartic_full_scaled_cutoff_tail_tendsto.eventually_lt_const hη] with M hε
    rw [Real.dist_eq,abs_sub_comm]
    exact ((quarticSumProfiniteLimit_spec a).2 M).trans_lt hε

theorem actualOriginalQuartic_sum_measure_cluster_set_compact :
    IsCompact {L:ℝ | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*powerMeasureBLNorm
        (actualFinitePowerMeasure (p k) 4) (actualAtomPowerMeasure 4) 1) atTop (𝓝 L)} := by
  rw [actualOriginalQuartic_sum_measure_cluster_set]
  exact isCompact_range quarticSumProfiniteLimit_continuous


#print axioms actualOriginalQuartic_sum_stabilized_residues
#print axioms actualOriginalQuartic_sum_compatible_residue_limit
#print axioms actualOriginalQuartic_sum_cluster_limits_iff
#print axioms actualOriginalQuartic_sum_measure_cluster_limits_iff
#print axioms quarticSumProfiniteLimit_continuous
#print axioms actualOriginalQuartic_sum_measure_cluster_set
#print axioms actualOriginalQuartic_sum_measure_cluster_set_compact
end SineResonance
