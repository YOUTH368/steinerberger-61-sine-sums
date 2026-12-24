/- SPDX-License-Identifier: MIT -/
import QuarticJointProfinite
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- Subsequential limits of the actual four-dimensional vector of
quartic coefficients, not the Cartesian product of the four marginal
cluster sets. -/
def actualQuarticJointClusterSet : Set QuarticJointSpace :=
  {L | ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    Tendsto (fun k=>quarticJointSequence (p k)) atTop (𝓝 L)}

theorem actualQuartic_joint_cluster_range :
    actualQuarticJointClusterSet = Set.range quarticJointLimit := by
  ext L
  constructor
  · rintro ⟨p,hp,hlim⟩
    have hC : IsCompact (Set.range quarticJointLimit) :=
      isCompact_range quarticJointLimit_continuous
    have hshadow := actualQuartic_joint_shadowing.comp hp
    have hh : Tendsto (fun k=>quarticJointLimit (coherentGridOfNat (p k))) atTop (𝓝 L) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [Metric.tendsto_nhds.mp hlim (η/2) (by positivity),
        Metric.tendsto_nhds.mp hshadow (η/2) (by positivity)] with k hk hs
      rw [Real.dist_eq,sub_zero] at hs
      change |dist (quarticJointSequence (p k)) (quarticJointLimit (coherentGridOfNat (p k)))| < η / 2 at hs
      rw [abs_of_nonneg dist_nonneg] at hs
      have ht := dist_triangle (quarticJointLimit (coherentGridOfNat (p k)))
        (quarticJointSequence (p k)) L
      rw [dist_comm (quarticJointLimit (coherentGridOfNat (p k))) (quarticJointSequence (p k))] at ht
      linarith
    exact hC.isClosed.mem_of_tendsto hh (Eventually.of_forall fun k=> ⟨coherentGridOfNat (p k),rfl⟩)
  · rintro ⟨a,rfl⟩
    have hfind (k : ℕ) : ∃ n : ℕ, k ≤ n ∧
        dist (quarticJointSequence n) (quarticJointLimit a) < ((k:ℝ)+1)⁻¹ := by
      obtain ⟨M,j,hQ,hj,h⟩ := actualQuartic_joint_recurrent_residue a (((k:ℝ)+1)⁻¹) (by positivity)
      obtain ⟨N,hN⟩ := eventually_atTop.mp h
      let n := modulus M*(N+k+1)+j
      have hn : N+k+1 ≤ modulus M*(N+k+1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (N+k+1) (show 1 ≤ modulus M by omega)
      have hres : n % modulus M = j := by
        unfold n
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
      exact ⟨n,by unfold n; omega,hN n (by unfold n; omega) hres⟩
    choose p hp using hfind
    refine ⟨p,?_,?_⟩
    · apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop k] with n hn
      exact hn.trans (hp n).1
    · apply Metric.tendsto_nhds.mpr
      intro η hη
      have hi : Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      filter_upwards [hi.eventually_lt_const hη] with n hn
      exact (hp n).2.trans hn

/-- Joint cluster compactness uses the single coherent residue vector. -/
theorem actualQuartic_joint_cluster_compact : IsCompact actualQuarticJointClusterSet := by
  rw [actualQuartic_joint_cluster_range]
  exact isCompact_range quarticJointLimit_continuous

#print axioms actualQuartic_joint_cluster_range
#print axioms actualQuartic_joint_cluster_compact
end SineResonance
