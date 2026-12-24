/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedFactorialComplete
set_option warningAsError true
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology
namespace QuarticProfiniteTransfer

/-- A fixed natural residue j is eventually compatible with both the
canonical finite denominator 2M! and the factorial sequence 2k!+j. -/
theorem factorial_fixed_shift_residue_limit (G : ℕ→ℝ) (M j : ℕ) (c : ℝ)
    (h : Tendsto (fun k=>G ((2*Nat.factorial M)*k+j)) atTop (𝓝 c)) :
    Tendsto (fun k=>G (2*Nat.factorial k+j)) atTop (𝓝 c) := by
  apply (h.comp (factorial_quotient_tendsto M)).congr'
  filter_upwards [eventually_ge_atTop M] with k hk
  change G ((2*Nat.factorial M)*(Nat.factorial k/Nat.factorial M)+j)=G (2*Nat.factorial k+j)
  congr 1
  rw [mul_assoc,mul_comm (Nat.factorial M),Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]

theorem factorial_fixed_shift_tendsto (j : ℕ) :
    Tendsto (fun k : ℕ=>2*Nat.factorial k+j) atTop atTop := by
  apply tendsto_atTop_mono _ factorial_tendsto_atTop
  intro k
  omega

end QuarticProfiniteTransfer
namespace SineSquareTail
open SingleModeSuperquadratic SineMovingRing SineResonance

/-- For every fixed natural integer residue j, both normalized actual
sharp-scaled BL norms have an honest finite subsequential limit along
2k!+j; it equals the limit of the canonical finite-prefix LP constants.
No comparison of different residue constants is assumed or asserted. -/
theorem quarticNormalized_factorial_fixed_shift_limit (sum : Bool) (j : ℕ) :
    ∃ A : ℝ,
      Tendsto (fun k=>((2*Nat.factorial k+j:ℕ):ℝ)*
        periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k+j) 4) (atomPowerProbability 4))
        atTop (𝓝 A) ∧
      Tendsto (fun M=>quarticNormalizedResidueLP sum M j) atTop (𝓝 A) := by
  let F := BLSequenceNorm sum quarticNormalizedScaled
  let G (M n : ℕ) := BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n
  let c M := quarticNormalizedResidueLP sum M j
  let p (k : ℕ) := 2*Nat.factorial k+j
  have hp : Tendsto p atTop atTop := QuarticProfiniteTransfer.factorial_fixed_shift_tendsto j
  obtain ⟨K,N,M₀,hcut⟩ := quarticNormalized_norm_uniform_cutoff_pure
  let ε (M : ℕ) := K*quarticH M
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using quarticH_tendsto.const_mul K
  have hh : ∀ᶠ M in atTop,∀ᶠ n in atTop,|F n-G M n|≤ε M := by
    filter_upwards [eventually_ge_atTop M₀] with M hm
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hcut n hn M hm sum
  have hc : ∀ᶠ M in atTop,Tendsto (fun k=>G M (p k)) atTop (𝓝 (c M)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
    apply QuarticProfiniteTransfer.factorial_fixed_shift_residue_limit (G M) M j
    exact quarticNormalizedPrefix_residue_limit sum M j hM
  obtain ⟨A,hA,hAc⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε c p hp hε hh hc
  refine ⟨A,?_,?_⟩
  · apply hA.congr'
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact quarticNormalized_genuine_periodic_norm_eq sum _ hk
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hAc,hε.eventually_lt_const hη] with M hMc hMe
    simpa only [Real.dist_eq,abs_sub_comm] using hMc.trans_lt hMe

/-- Any separately certified eventual positive gap of finite normalized
LPs transfers to distinct limits of the genuine full normalized
probability BL norms, for any two fixed natural residues. -/
theorem quarticNormalized_factorial_fixed_shift_gap (sum : Bool) (j₀ j₁ : ℕ) (δ : ℝ)
    (hgap : ∀ᶠ M in atTop,δ≤quarticNormalizedResidueLP sum M j₀-quarticNormalizedResidueLP sum M j₁) :
    ∃ A B : ℝ,δ≤A-B ∧
      Tendsto (fun k=>((2*Nat.factorial k+j₀:ℕ):ℝ)*
        periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k+j₀) 4) (atomPowerProbability 4))
        atTop (𝓝 A) ∧
      Tendsto (fun k=>((2*Nat.factorial k+j₁:ℕ):ℝ)*
        periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k+j₁) 4) (atomPowerProbability 4))
        atTop (𝓝 B) := by
  obtain ⟨A,hA,hLP₀⟩ := quarticNormalized_factorial_fixed_shift_limit sum j₀
  obtain ⟨B,hB,hLP₁⟩ := quarticNormalized_factorial_fixed_shift_limit sum j₁
  exact ⟨A,B,ge_of_tendsto (hLP₀.sub hLP₁) hgap,hA,hB⟩

theorem quarticNormalized_no_limit_of_fixed_shift_gap (sum : Bool) (j₀ j₁ : ℕ) (δ : ℝ) (hδ : 0<δ)
    (hgap : ∀ᶠ M in atTop,δ≤quarticNormalizedResidueLP sum M j₀-quarticNormalizedResidueLP sum M j₁) :
    ¬∃ L : ℝ,Tendsto (fun n : ℕ=>(n:ℝ)*
      periodicMeasureBL sum (finitePowerProbability n 4) (atomPowerProbability 4)) atTop (𝓝 L) := by
  obtain ⟨A,B,hAB,hA,hB⟩ := quarticNormalized_factorial_fixed_shift_gap sum j₀ j₁ δ hgap
  rintro ⟨L,hL⟩
  have hAL := tendsto_nhds_unique hA (hL.comp (QuarticProfiniteTransfer.factorial_fixed_shift_tendsto j₀))
  have hBL := tendsto_nhds_unique hB (hL.comp (QuarticProfiniteTransfer.factorial_fixed_shift_tendsto j₁))
  linarith

#print axioms QuarticProfiniteTransfer.factorial_fixed_shift_residue_limit
#print axioms quarticNormalized_factorial_fixed_shift_limit
#print axioms quarticNormalized_factorial_fixed_shift_gap
#print axioms quarticNormalized_no_limit_of_fixed_shift_gap
end SineSquareTail
