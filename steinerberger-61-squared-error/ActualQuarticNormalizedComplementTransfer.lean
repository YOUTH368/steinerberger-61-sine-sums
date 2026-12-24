/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedGeneralSymmetry
import ActualQuarticNormalizedShiftTransfer
set_option warningAsError true
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology
namespace QuarticProfiniteTransfer

theorem factorial_fixed_complement_residue_limit (G : ℕ→ℝ) (M j : ℕ) (c : ℝ)
    (hj : j<2*Nat.factorial M)
    (h : Tendsto (fun k=>G ((2*Nat.factorial M)*k+(2*Nat.factorial M-1-j))) atTop (𝓝 c)) :
    Tendsto (fun k=>G (2*Nat.factorial k-1-j)) atTop (𝓝 c) := by
  have hq := (tendsto_sub_atTop_nat 1).comp (factorial_quotient_tendsto M)
  apply (h.comp hq).congr'
  filter_upwards [eventually_ge_atTop M, (factorial_quotient_tendsto M).eventually (eventually_ge_atTop 1)] with k hk hqk
  change G ((2*Nat.factorial M)*(Nat.factorial k/Nat.factorial M-1)+(2*Nat.factorial M-1-j))=
    G (2*Nat.factorial k-1-j)
  congr 1
  have hmul : (2*Nat.factorial M)*(Nat.factorial k/Nat.factorial M)=2*Nat.factorial k := by
    rw [mul_assoc,mul_comm (Nat.factorial M),Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]
  have hh : 2*Nat.factorial M * (Nat.factorial k/Nat.factorial M-1) + 2*Nat.factorial M = 2*Nat.factorial k := by
    rw [←Nat.mul_succ,show (Nat.factorial k/Nat.factorial M-1).succ=Nat.factorial k/Nat.factorial M by omega,hmul]
  omega

theorem factorial_fixed_complement_tendsto (j : ℕ) :
    Tendsto (fun k : ℕ=>2*Nat.factorial k-1-j) atTop atTop := by
  have hp := factorial_fixed_shift_tendsto 0
  simp only [add_zero] at hp
  exact (tendsto_sub_atTop_nat j).comp ((tendsto_sub_atTop_nat 1).comp hp)
end QuarticProfiniteTransfer
namespace SineSquareTail
open SingleModeSuperquadratic SineMovingRing SineResonance

theorem quarticNormalizedResidueLP_any_complement (sum : Bool) (M j : ℕ) (hM : 1≤M)
    (hj : j<2*Nat.factorial M) :
    quarticNormalizedResidueLP sum M j=quarticNormalizedResidueLP sum M (2*Nat.factorial M-1-j) := by
  let S := sharpPositivePrefix M
  let b := sharpFourierWeight
  let Q := 2*Nat.factorial M
  have hQ : 0<Q := by unfold Q; positivity
  have hS (m : ℕ) (hm : m∈S) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
  have hdiv (m : ℕ) (hm : m∈S) : m∣Q := by
    obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
    exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
  have hne : ∃ m∈S,b m≠0 := ⟨1,(sharpPositivePrefix_mem M 1).2 ⟨by norm_num,hM⟩,
    (positive_sharpFourierWeight 1).ne'⟩
  have hC := gridTotalAtomMass_pos_of_nontrivial S b Q hQ hS hdiv 4 (by norm_num) hne
  exact finiteNormalizedQuarticLP_any_residue_complement sum S b Q j hQ hj hS hC

/-- Exact generalized reflection identity for the TRUE normalized quartic
probability BL sequence: any fixed j gives a shared finite limit along
2k!+j and 2k!−1−j, in both sum and max budgets. This is a symmetry, not a
global convergence assertion. -/
theorem quarticNormalized_genuine_factorial_complement_same_limit (sum : Bool) (j : ℕ) :
    ∃ A : ℝ,
      Tendsto (fun k=>((2*Nat.factorial k+j:ℕ):ℝ)*
        periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k+j) 4) (atomPowerProbability 4))
        atTop (𝓝 A) ∧
      Tendsto (fun k=>((2*Nat.factorial k-1-j:ℕ):ℝ)*
        periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k-1-j) 4) (atomPowerProbability 4))
        atTop (𝓝 A) := by
  obtain ⟨A,hA,hLP⟩ := quarticNormalized_factorial_fixed_shift_limit sum j
  let F := BLSequenceNorm sum quarticNormalizedScaled
  let G (M n : ℕ) := BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n
  let c M := quarticNormalizedResidueLP sum M j
  let p (k : ℕ) := 2*Nat.factorial k-1-j
  have hp : Tendsto p atTop atTop := QuarticProfiniteTransfer.factorial_fixed_complement_tendsto j
  obtain ⟨K,N,M₀,hcut⟩ := quarticNormalized_norm_uniform_cutoff_pure
  let ε (M : ℕ) := K*quarticH M
  have hε : Tendsto ε atTop (𝓝 0) := by simpa only [ε,mul_zero] using quarticH_tendsto.const_mul K
  have hh : ∀ᶠ M in atTop,∀ᶠ n in atTop,|F n-G M n|≤ε M := by
    filter_upwards [eventually_ge_atTop M₀] with M hm
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hcut n hn M hm sum
  have hMf : ∀ᶠ M : ℕ in atTop,j<2*Nat.factorial M := by
    filter_upwards [factorial_tendsto_atTop.eventually (eventually_ge_atTop (j+1))] with M hM
    omega
  have hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hMf] with M hM hj
    apply QuarticProfiniteTransfer.factorial_fixed_complement_residue_limit (G M) M j _ hj
    rw [show c M=quarticNormalizedResidueLP sum M (2*Nat.factorial M-1-j) from
      quarticNormalizedResidueLP_any_complement sum M j hM hj]
    exact quarticNormalizedPrefix_residue_limit sum M (2*Nat.factorial M-1-j) hM
  obtain ⟨B,hB,hBc⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε c p hp hε hh hc
  have hLP' : Tendsto c atTop (𝓝 B) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hBc,hε.eventually_lt_const hη] with M hMc hMe
    simpa only [Real.dist_eq,abs_sub_comm] using hMc.trans_lt hMe
  have hAB := tendsto_nhds_unique hLP hLP'
  refine ⟨A,hA,?_⟩
  rw [hAB]
  apply hB.congr'
  filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
  exact quarticNormalized_genuine_periodic_norm_eq sum _ hk

#print axioms quarticNormalizedResidueLP_any_complement
#print axioms quarticNormalized_genuine_factorial_complement_same_limit
end SineSquareTail
