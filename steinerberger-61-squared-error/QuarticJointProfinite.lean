/- SPDX-License-Identifier: MIT -/
import QuarticJointWeak
import QuarticActualProfiniteShadowing
import JointPeriodicRecurrence
import PeriodicRecurrenceDensity
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def quarticJointLimit (a : CoherentGrid) : QuarticJointSpace :=
  fun i=>if i.1 then quarticNormalizedProfiniteLimit i.2 a else quarticRawProfiniteLimit i.2 a

theorem quarticJointLimit_continuous : Continuous quarticJointLimit := by
  apply continuous_pi
  rintro ⟨b,s⟩
  cases b
  · cases s
    · exact quarticProfiniteLimit_continuous
    · exact quarticSumProfiniteLimit_continuous
  · exact quarticNormalizedProfiniteLimit_continuous s

theorem actualQuartic_joint_shadowing :
    Tendsto (fun n=>dist (quarticJointSequence n) (quarticJointLimit (coherentGridOfNat n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcoord : ∀ i : Bool × Bool, ∀ᶠ n in atTop,
      dist (quarticJointSequence n i) (quarticJointLimit (coherentGridOfNat n) i) < ε := by
    rintro ⟨b,s⟩
    cases b
    · filter_upwards [Metric.tendsto_nhds.mp (actualQuartic_raw_profinite_shadowing s) ε hε] with n hn
      simpa only [Real.dist_eq,sub_zero,quarticJointSequence,quarticJointActual,quarticJointLimit,Bool.false_eq_true,if_false] using hn
    · filter_upwards [Metric.tendsto_nhds.mp (actualQuartic_normalized_profinite_shadowing s) ε hε] with n hn
      simpa only [Real.dist_eq,sub_zero,quarticJointSequence,quarticJointActual,quarticJointLimit,if_true] using hn
  have hAll : ∀ᶠ n in atTop, ∀ i∈(Finset.univ:Finset (Bool × Bool)),
        dist (quarticJointSequence n i) (quarticJointLimit (coherentGridOfNat n) i) < ε :=
    (eventually_all_finset Finset.univ).2 fun i _=>hcoord i
  filter_upwards [hAll] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (dist_pi_lt_iff hε).mpr fun i=>hn i (mem_univ i)

theorem actualQuartic_joint_recurrent_residue (a : CoherentGrid) (η : ℝ) (hη : 0 < η) :
    ∃ M j : ℕ, 0 < modulus M ∧ j < modulus M ∧
      ∀ᶠ n in atTop,n%modulus M=j → dist (quarticJointSequence n) (quarticJointLimit a) < η := by
  obtain ⟨M,j,hQ,hj,hev⟩ := joint_recurrent_residue quarticJointActual modulus quarticJointResidue
    quarticJointTail (max normalizedQuarticCutoff.M₀ 1) (quarticJointLimit a) a.residues
    (fun M _=>modulus_pos M) (fun M _=>a.compatible.1 M)
    (by rintro ⟨b,s⟩; cases b
        · exact actualQuartic_full_scaled_cutoff_tail_tendsto
        · exact normalizedQuarticTail_tendsto)
    (by rintro ⟨b,s⟩ M hM δ hδ; cases b
        · exact actualQuartic_raw_periodic_approx s M δ hδ
        · exact actualQuartic_normalized_periodic_approx s M hM δ hδ)
    (by rintro ⟨b,s⟩ M hM; cases b
        · exact quarticRawProfiniteLimit_approx s a M
        · exact (quarticNormalizedProfiniteLimit_spec s a).2 M hM)
    η hη
  refine ⟨M,j,hQ,hj,?_⟩
  filter_upwards [hev] with n hn hres
  exact (jointSpace_dist_le_sum _ _).trans_lt (hn hres)

theorem actualQuartic_joint_positive_frequency (a : CoherentGrid) (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, 0 < modulus M ∧
      ∀ᶠ N in atTop,(2*(modulus M:ℝ))⁻¹ ≤ meanSequence
        (fun n=>if dist (quarticJointSequence n) (quarticJointLimit a) < η then (1:ℝ) else 0) N := by
  obtain ⟨M,j,hQ,hj,hev⟩ := actualQuartic_joint_recurrent_residue a η hη
  refine ⟨M,hQ,?_⟩
  convert recurrence_positive_frequency
    (fun n=>dist (quarticJointSequence n) (quarticJointLimit a)) 0 η (modulus M) j hQ hj
    (by
      filter_upwards [hev] with n hn hres
      rw [sub_zero,abs_of_nonneg dist_nonneg]
      exact hn hres) using 1; simp only [sub_zero,abs_of_nonneg dist_nonneg]

#print axioms quarticJointLimit_continuous
#print axioms actualQuartic_joint_shadowing
#print axioms actualQuartic_joint_recurrent_residue
#print axioms actualQuartic_joint_positive_frequency
end SineResonance
