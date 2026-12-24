/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedFactorialComplete
import QuarticResidueCompactness
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

/-- One actual uniform cutoff, shared by both normalized budget conventions. -/
structure NormalizedQuarticCutoff where
  K : ℝ
  N : ℕ
  M₀ : ℕ
  bound : ∀ (n : ℕ), N ≤ n → ∀ (M : ℕ), M₀ ≤ M → ∀ (sum : Bool),
    |BLSequenceNorm sum quarticNormalizedScaled n-
      BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n|≤K*quarticH M

def normalizedQuarticCutoff : NormalizedQuarticCutoff := Classical.choice (by
  obtain ⟨K,N,M₀,h⟩ := quarticNormalized_norm_uniform_cutoff_pure
  exact ⟨⟨K,N,M₀,h⟩⟩)

def normalizedQuarticTail (M:ℕ) : ℝ := normalizedQuarticCutoff.K*quarticH M

theorem normalizedQuarticTail_tendsto : Tendsto normalizedQuarticTail atTop (𝓝 0) := by
  change Tendsto (fun M => normalizedQuarticCutoff.K*quarticH M) atTop (𝓝 0)
  simpa only [mul_zero] using quarticH_tendsto.const_mul normalizedQuarticCutoff.K

/-- Arbitrary divergent integer sequences with eventually stabilized factorial
residues have finite normalized p4 BL limits for either choice of budget. -/
theorem actualOriginalQuartic_normalized_stabilized_residues (sum:Bool) (p r:ℕ→ℕ)
    (hp:Tendsto p atTop atTop)
    (hres:∀ M,∀ᶠ k in atTop,p k % modulus M=r M) :
    ∃ L:ℝ, Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (p k)) atTop (𝓝 L) ∧
      ∀ M≥max normalizedQuarticCutoff.M₀ 1,
        |L-quarticNormalizedResidueLP sum M (r M)|≤normalizedQuarticTail M := by
  let F := BLSequenceNorm sum quarticNormalizedScaled
  let G (M n:ℕ) := BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n
  let c (M:ℕ) := quarticNormalizedResidueLP sum M (r M)
  have hcut (M:ℕ) (hM:normalizedQuarticCutoff.M₀≤M) : ∀ᶠ n in atTop,
      |F n-G M n|≤normalizedQuarticTail M := by
    filter_upwards [eventually_ge_atTop normalizedQuarticCutoff.N] with n hn
    exact normalizedQuarticCutoff.bound n hn M hM sum
  have hc (M:ℕ) (hM:1≤M) : Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M)) := by
    apply stabilized_residue_limit (G M) p (modulus M) (r M) _ (modulus_pos M) hp (hres M)
    exact quarticNormalizedPrefix_residue_limit sum M (r M) hM
  have hcut' : ∀ᶠ M in atTop,∀ᶠ n in atTop, |F n-G M n|≤normalizedQuarticTail M :=
    (eventually_ge_atTop normalizedQuarticCutoff.M₀).mono fun M hM=>hcut M hM
  have hc' : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M)) :=
    (eventually_ge_atTop (1:ℕ)).mono fun M hM=>hc M hM
  obtain ⟨L,hL,_⟩ := common_subsequence_limit_of_cutoffs F G normalizedQuarticTail c p hp
    normalizedQuarticTail_tendsto hcut' hc'
  refine ⟨L,hL,?_⟩
  intro M hM
  exact le_of_tendsto ((hL.sub (hc M ((le_max_right _ _).trans hM))).abs)
    (hp.eventually (hcut M ((le_max_left _ _).trans hM)))

theorem actualOriginalQuartic_normalized_compatible_residue_limit (sum:Bool) (r:ℕ→ℕ)
    (hr:CompatibleResidues r) :
    ∃ L:ℝ,Tendsto (fun k=>((representative r k:ℕ):ℝ)*
      periodicMeasureBL sum (finitePowerProbability (representative r k) 4)
        (atomPowerProbability 4)) atTop (𝓝 L) ∧
      ∀ M≥max normalizedQuarticCutoff.M₀ 1,
        |L-quarticNormalizedResidueLP sum M (r M)|≤normalizedQuarticTail M := by
  obtain ⟨L,hL,herr⟩ := actualOriginalQuartic_normalized_stabilized_residues sum
    (representative r) r (representative_tendsto r) (representative_residue r hr)
  refine ⟨L,?_,herr⟩
  apply hL.congr'
  filter_upwards [(representative_tendsto r).eventually (eventually_ge_atTop (2:ℕ))] with k hk
  exact quarticNormalized_genuine_periodic_norm_eq sum _ hk

theorem actualOriginalQuartic_normalized_cluster_limits_iff (sum:Bool) (L:ℝ) :
    (∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*periodicMeasureBL sum (finitePowerProbability (p k) 4)
        (atomPowerProbability 4)) atTop (𝓝 L)) ↔
    ∃ r:ℕ→ℕ,CompatibleResidues r ∧ Tendsto (fun M=>quarticNormalizedResidueLP sum M (r M)) atTop (𝓝 L) := by
  constructor
  · rintro ⟨p,hp,hlim⟩
    have hlim' : Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (p k)) atTop (𝓝 L) := by
      apply hlim.congr'
      filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
      exact (quarticNormalized_genuine_periodic_norm_eq sum _ hk).symm
    obtain ⟨r,hr,φ,hφ,hres⟩ := extract_stabilized_residues p
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    obtain ⟨A,hA,herr⟩ := actualOriginalQuartic_normalized_stabilized_residues sum (p∘φ)
      r (hp.comp hφt) hres
    have hEq : A=L := tendsto_nhds_unique hA (hlim'.comp hφt)
    subst A
    refine ⟨r,hr,?_⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [eventually_ge_atTop (max normalizedQuarticCutoff.M₀ 1),
      normalizedQuarticTail_tendsto.eventually_lt_const hη] with M hm he
    rw [Real.dist_eq,abs_sub_comm]
    exact (herr M hm).trans_lt he
  · rintro ⟨r,hr,hlim⟩
    obtain ⟨A,hA,herr⟩ := actualOriginalQuartic_normalized_compatible_residue_limit sum r hr
    have hlimA : Tendsto (fun M=>quarticNormalizedResidueLP sum M (r M)) atTop (𝓝 A) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [eventually_ge_atTop (max normalizedQuarticCutoff.M₀ 1),
        normalizedQuarticTail_tendsto.eventually_lt_const hη] with M hm he
      rw [Real.dist_eq,abs_sub_comm]
      exact (herr M hm).trans_lt he
    have hEq : A=L := tendsto_nhds_unique hlimA hlim
    exact ⟨representative r,representative_tendsto r,hEq ▸ hA⟩

def quarticNormalizedProfiniteLimit (sum:Bool) (a:CoherentGrid) : ℝ :=
  Classical.choose (actualOriginalQuartic_normalized_compatible_residue_limit sum a.residues a.compatible)

theorem quarticNormalizedProfiniteLimit_spec (sum:Bool) (a:CoherentGrid) :
    Tendsto (fun k=>((representative a.residues k:ℕ):ℝ)*
      periodicMeasureBL sum (finitePowerProbability (representative a.residues k) 4)
        (atomPowerProbability 4)) atTop (𝓝 (quarticNormalizedProfiniteLimit sum a)) ∧
      ∀ M≥max normalizedQuarticCutoff.M₀ 1,
        |quarticNormalizedProfiniteLimit sum a-quarticNormalizedResidueLP sum M (a.residues M)|≤normalizedQuarticTail M :=
  Classical.choose_spec (actualOriginalQuartic_normalized_compatible_residue_limit sum a.residues a.compatible)

theorem quarticNormalizedProfiniteLimit_continuous (sum:Bool) :
    Continuous (quarticNormalizedProfiniteLimit sum) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨M,hM,hsmall⟩ := ((eventually_ge_atTop (max normalizedQuarticCutoff.M₀ 1)).and
    (normalizedQuarticTail_tendsto.eventually_lt_const (show 0 < η/2 by positivity))).exists
  have hcoord : Continuous (fun b:CoherentGrid=>b.val M) := (continuous_apply M).comp continuous_subtype_val
  have heq : ∀ᶠ b in 𝓝 a,b.val M=a.val M := by
    have hm : {a.val M} ∈ 𝓝 (a.val M) := mem_nhds_discrete.mpr (by simp)
    exact hcoord.continuousAt.eventually hm
  filter_upwards [heq] with b hb
  have ha := (quarticNormalizedProfiniteLimit_spec sum a).2 M hM
  have hb' := (quarticNormalizedProfiniteLimit_spec sum b).2 M hM
  have he : b.residues M=a.residues M := congrArg Fin.val hb
  rw [he] at hb'
  have htri := abs_sub_le (quarticNormalizedProfiniteLimit sum b)
    (quarticNormalizedResidueLP sum M (a.residues M)) (quarticNormalizedProfiniteLimit sum a)
  rw [abs_sub_comm (quarticNormalizedResidueLP sum M (a.residues M)) (quarticNormalizedProfiniteLimit sum a)] at htri
  rw [Real.dist_eq]
  linarith

/-- Complete compact profinite image of actual normalized p4 probability BL
subsequential limits for either budget. No global constancy asserted. -/
theorem actualOriginalQuartic_normalized_measure_cluster_set (sum:Bool) :
    {L:ℝ | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*periodicMeasureBL sum (finitePowerProbability (p k) 4)
        (atomPowerProbability 4)) atTop (𝓝 L)}
      = range (quarticNormalizedProfiniteLimit sum) := by
  ext L
  rw [Set.mem_ofPred_eq,actualOriginalQuartic_normalized_cluster_limits_iff]
  constructor
  · rintro ⟨r,hr,hL⟩
    let a := coherentOfResidues r hr
    have hlimA : Tendsto (fun M=>quarticNormalizedResidueLP sum M (r M)) atTop
        (𝓝 (quarticNormalizedProfiniteLimit sum a)) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [eventually_ge_atTop (max normalizedQuarticCutoff.M₀ 1),
        normalizedQuarticTail_tendsto.eventually_lt_const hη] with M hm hε
      rw [Real.dist_eq,abs_sub_comm]
      exact ((quarticNormalizedProfiniteLimit_spec sum a).2 M hm).trans_lt hε
    exact ⟨a,tendsto_nhds_unique hlimA hL⟩
  · rintro ⟨a,rfl⟩
    refine ⟨a.residues,a.compatible,?_⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [eventually_ge_atTop (max normalizedQuarticCutoff.M₀ 1),
      normalizedQuarticTail_tendsto.eventually_lt_const hη] with M hm hε
    rw [Real.dist_eq,abs_sub_comm]
    exact ((quarticNormalizedProfiniteLimit_spec sum a).2 M hm).trans_lt hε

theorem actualOriginalQuartic_normalized_measure_cluster_set_compact (sum:Bool) :
    IsCompact {L:ℝ | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
      Tendsto (fun k=>((p k:ℕ):ℝ)*periodicMeasureBL sum (finitePowerProbability (p k) 4)
        (atomPowerProbability 4)) atTop (𝓝 L)} := by
  rw [actualOriginalQuartic_normalized_measure_cluster_set]
  exact isCompact_range (quarticNormalizedProfiniteLimit_continuous sum)

#print axioms actualOriginalQuartic_normalized_stabilized_residues
#print axioms actualOriginalQuartic_normalized_compatible_residue_limit
#print axioms actualOriginalQuartic_normalized_cluster_limits_iff
#print axioms quarticNormalizedProfiniteLimit_continuous
#print axioms actualOriginalQuartic_normalized_measure_cluster_set
#print axioms actualOriginalQuartic_normalized_measure_cluster_set_compact
end SineSquareTail
