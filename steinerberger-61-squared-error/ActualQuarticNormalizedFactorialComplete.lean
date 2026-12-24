/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedProbability
import ActualFiniteModeAtomPositivity
import ActualFiniteModeGlobalMeasures
import QuarticFactorialLimitTransfer
import ActualQuarticNormalizedFiniteSymmetry
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SingleModeSuperquadratic

theorem quarticPrefixNormalized_BddAbove (sum : Bool) (n M : ℕ) (hn : 2≤n) :
    BddAbove (BLSequenceValues sum (fun k=>quarticNormalizedPrefixScaled k M) n) := by
  let a := actualQuarticPrefixDensityTest n M quarticOne
  let b := actualQuarticPrefixAtomTest M quarticOne
  refine ⟨(n:ℝ)*((quarticAtomB+quarticRawC/(n:ℝ))/|a|+quarticAtomB/|b|),?_⟩
  rintro z ⟨G,L,ψ,⟨⟨_,_,hG,hL,_⟩,hc,hper,hb,hLip⟩,rfl⟩
  have hb' : ∀x,|ψ x|≤1 := fun x=>(hb x).trans hG
  have hl : ∀x y,|ψ x-ψ y|≤|x-y| := fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) hL)
  have hD := quartic_prefix_scaled_uniform_bound n M hn ψ hc hper hb' hl
  have hA := quartic_prefix_atom_uniform_bound M ψ hc hper hb' hl
  change |actualQuarticPrefixAtomTest M ψ|≤quarticAtomB at hA
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnD : |actualQuarticPrefixDensityTest n M ψ-actualQuarticPrefixAtomTest M ψ|≤quarticRawC/(n:ℝ) := by
    unfold quarticPrefixScaledDiff at hD
    rw [abs_mul,abs_of_pos hn0,mul_comm] at hD
    exact (le_div_iff₀ hn0).2 hD
  have hDy : |actualQuarticPrefixDensityTest n M ψ|≤quarticAtomB+quarticRawC/(n:ℝ) := by
    have he : actualQuarticPrefixDensityTest n M ψ=
        (actualQuarticPrefixDensityTest n M ψ-actualQuarticPrefixAtomTest M ψ)+actualQuarticPrefixAtomTest M ψ := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  change |quarticNormalizedPrefixScaled n M ψ|≤_
  unfold quarticNormalizedPrefixScaled
  rw [abs_mul,abs_of_pos hn0]
  apply mul_le_mul_of_nonneg_left _ hn0.le
  apply (abs_sub _ _).trans
  rw [abs_div,abs_div]
  exact add_le_add (div_le_div_of_nonneg_right hDy (abs_nonneg _))
    (div_le_div_of_nonneg_right hA (abs_nonneg _))

/-- Sharp-scale normalized actual BL norm approximation, both standard
budget choices, without relying on any extra probability-mass theorem. -/
theorem quarticNormalized_norm_uniform_cutoff_pure :
    ∃ K : ℝ,∃ N M₀ : ℕ,∀ n≥N,∀ M≥M₀,∀ sum : Bool,
      |BLSequenceNorm sum quarticNormalizedScaled n-
        BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n|≤K*quarticH M := by
  obtain ⟨K,N,M₀,hcut⟩ := quarticNormalized_uniform_cutoff
  refine ⟨K,max N 2,M₀,?_⟩
  intro n hn M hm sum
  apply BLSequenceNorm_perturbation
  · exact quarticPrefixNormalized_BddAbove sum n M ((le_max_right _ _).trans hn)
  · intro G L ψ hA
    obtain ⟨⟨_,_,hG,hL,_⟩,hc,hper,hb,hLip⟩ := hA
    exact hcut n ((le_max_left _ _).trans hn) M hm ψ hc hper
      (fun x=>(hb x).trans hG)
      (fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) hL))
#print axioms quarticNormalized_norm_uniform_cutoff_pure
end SineSquareTail

namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance Stein61 Stein61Rate Stein61Fourier

def quarticNormalizedResidueLP (sum : Bool) (M j : ℕ) : ℝ :=
  LPOptimal sum (rationalGrid (2*Nat.factorial M))
    (gridNormalizedMassCorrection (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) j 4)
    (∑ r∈rationalGrid (2*Nat.factorial M),
      gridNormalizedFirstMoment (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 4 r)

theorem quarticCanonicalNormalizedPrefix_grid_eq (M j k : ℕ) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    quarticNormalizedPrefixScaled ((2*Nat.factorial M)*k+j) M ψ =
      gridNormalizedDiscrepancy (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) j 4 k ψ := by
  exact quarticCanonicalNormalizedPrefix_eq _ M ψ hc hper hb hl

theorem quarticCanonicalNormalizedPrefix_norm_grid_eq (sum : Bool) (M j k : ℕ) :
    BLSequenceNorm sum (fun n=>quarticNormalizedPrefixScaled n M) ((2*Nat.factorial M)*k+j) =
      BLSequenceNorm sum (gridNormalizedDiscrepancy (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) j 4) k := by
  unfold BLSequenceNorm
  congr 1
  ext z
  constructor
  · rintro ⟨G,L,ψ,hA,rfl⟩
    refine ⟨G,L,ψ,hA,?_⟩
    obtain ⟨⟨_,_,hG,hL,_⟩,hc,hper,hb,hLip⟩ := hA
    change |quarticNormalizedPrefixScaled ((2*Nat.factorial M)*k+j) M ψ|=|gridNormalizedDiscrepancy (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) j 4 k ψ|
    rw [quarticCanonicalNormalizedPrefix_grid_eq M j k ψ hc hper
      (fun x=>(hb x).trans hG) (fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) hL))]
  · rintro ⟨G,L,ψ,hA,rfl⟩
    refine ⟨G,L,ψ,hA,?_⟩
    obtain ⟨⟨_,_,hG,hL,_⟩,hc,hper,hb,hLip⟩ := hA
    change |gridNormalizedDiscrepancy (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) j 4 k ψ|=|quarticNormalizedPrefixScaled ((2*Nat.factorial M)*k+j) M ψ|
    rw [quarticCanonicalNormalizedPrefix_grid_eq M j k ψ hc hper
      (fun x=>(hb x).trans hG) (fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) hL))]

theorem quarticNormalizedPrefix_residue_limit (sum : Bool) (M j : ℕ) (hM : 1≤M) :
    Tendsto (fun k=>BLSequenceNorm sum (fun n=>quarticNormalizedPrefixScaled n M)
      ((2*Nat.factorial M)*k+j)) atTop (𝓝 (quarticNormalizedResidueLP sum M j)) := by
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
  apply (actual_finite_grid_normalized_BL_limit sum S b Q j hQ hS hdiv 4 (by norm_num) hC).congr'
  exact Eventually.of_forall fun k=>(quarticCanonicalNormalizedPrefix_norm_grid_eq sum M j k).symm

/-- Both actual normalized BL conventions have genuine finite subsequential
limits at the two coherent residue phases. This says nothing yet about
whether these limits are distinct. It also identifies each as the limit of
the corresponding finite-mode normalized LP constants. -/
theorem quarticNormalized_factorial_limits (sum : Bool) :
    ∃ A B : ℝ,
      Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (2*Nat.factorial k-1)) atTop (𝓝 B) ∧
      Tendsto (fun M=>quarticNormalizedResidueLP sum M 0) atTop (𝓝 A) ∧
      Tendsto (fun M=>quarticNormalizedResidueLP sum M (2*Nat.factorial M-1)) atTop (𝓝 B) := by
  let F := BLSequenceNorm sum quarticNormalizedScaled
  let G (M n : ℕ) := BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M) n
  let c (M : ℕ) := quarticNormalizedResidueLP sum M 0
  let d (M : ℕ) := quarticNormalizedResidueLP sum M (2*Nat.factorial M-1)
  let p (k : ℕ) := 2*Nat.factorial k
  let q (k : ℕ) := 2*Nat.factorial k-1
  have hp : Tendsto p atTop atTop := by
    apply tendsto_atTop_mono _ factorial_tendsto_atTop
    intro k; dsimp [p]; omega
  have hq : Tendsto q atTop atTop := (tendsto_sub_atTop_nat 1).comp hp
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
    apply QuarticProfiniteTransfer.factorial_zero_residue_limit (G M) M
    simpa only [add_zero] using quarticNormalizedPrefix_residue_limit sum M 0 hM
  have hd : ∀ᶠ M in atTop,Tendsto (fun k=>G M (q k)) atTop (𝓝 (d M)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
    apply QuarticProfiniteTransfer.factorial_last_residue_limit (G M) M
    exact quarticNormalizedPrefix_residue_limit sum M (2*Nat.factorial M-1) hM
  obtain ⟨A,hA,hAc⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε c p hp hε hh hc
  obtain ⟨B,hB,hBd⟩ := QuarticProfiniteTransfer.common_subsequence_limit_of_cutoffs F G ε d q hq hε hh hd
  refine ⟨A,B,hA,hB,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hAc,hε.eventually_lt_const hη] with M hMc hMe
    simpa only [Real.dist_eq,abs_sub_comm] using hMc.trans_lt hMe
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hBd,hε.eventually_lt_const hη] with M hMd hMe
    simpa only [Real.dist_eq,abs_sub_comm] using hMd.trans_lt hMe

#print axioms quarticNormalizedPrefix_residue_limit
#print axioms quarticNormalized_factorial_limits
end SineSquareTail

namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance
theorem quarticNormalizedResidueLP_complement (sum : Bool) (M : ℕ) (hM : 1≤M) :
    quarticNormalizedResidueLP sum M 0=quarticNormalizedResidueLP sum M (2*Nat.factorial M-1) := by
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
  exact finiteNormalizedQuarticLP_complement sum S b Q hQ hS hC

/-- Although raw max-BL limits along the two factorial phases differ,
normalization makes BOTH benchmark phases have the same limiting scaled
BL distance, for either BL convention. This is not global convergence. -/
theorem quarticNormalized_factorials_same_limit (sum : Bool) :
    ∃ A : ℝ,
      Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (2*Nat.factorial k)) atTop (𝓝 A) ∧
      Tendsto (fun k=>BLSequenceNorm sum quarticNormalizedScaled (2*Nat.factorial k-1)) atTop (𝓝 A) := by
  obtain ⟨A,B,hA,hB,hc,hd⟩ := quarticNormalized_factorial_limits sum
  have he : Tendsto (fun M=>quarticNormalizedResidueLP sum M (2*Nat.factorial M-1)) atTop (𝓝 A) := by
    apply hc.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
    exact quarticNormalizedResidueLP_complement sum M hM
  have hAB := tendsto_nhds_unique he hd
  exact ⟨A,hA,by simpa only [←hAB] using hB⟩
#print axioms quarticNormalizedResidueLP_complement
#print axioms quarticNormalized_factorials_same_limit
end SineSquareTail

namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance
theorem quarticNormalized_genuine_periodic_norm_eq (sum : Bool) (n : ℕ) (hn : 2≤n) :
    BLSequenceNorm sum quarticNormalizedScaled n =
      (n:ℝ)*periodicMeasureBL sum (finitePowerProbability n 4) (atomPowerProbability 4) := by
  have := finitePowerProbability_isProbability n hn 4 (by norm_num)
  have := atomPowerProbability_isProbability 4 (by norm_num)
  exact scaled_periodicMeasureBL_eq sum quarticNormalizedScaled n _ _ (n:ℝ)
    (by exact_mod_cast (show 0<n by omega)) (quarticNormalized_eq_actualProbability n hn)

theorem quarticNormalized_genuine_factorials_same_limit (sum : Bool) :
    ∃ A : ℝ,
      Tendsto (fun k=>((2*Nat.factorial k:ℕ):ℝ)*periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k) 4) (atomPowerProbability 4)) atTop (𝓝 A) ∧
      Tendsto (fun k=>((2*Nat.factorial k-1:ℕ):ℝ)*periodicMeasureBL sum (finitePowerProbability (2*Nat.factorial k-1) 4) (atomPowerProbability 4)) atTop (𝓝 A) := by
  obtain ⟨A,hA,hB⟩ := quarticNormalized_factorials_same_limit sum
  have hp : Tendsto (fun k:ℕ=>2*Nat.factorial k) atTop atTop := by
    apply tendsto_atTop_mono _ factorial_tendsto_atTop
    intro k; omega
  have hq : Tendsto (fun k:ℕ=>2*Nat.factorial k-1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hp
  refine ⟨A,?_,?_⟩
  · apply hA.congr'
    filter_upwards [hp.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact quarticNormalized_genuine_periodic_norm_eq sum _ hk
  · apply hB.congr'
    filter_upwards [hq.eventually (eventually_ge_atTop (2:ℕ))] with k hk
    exact quarticNormalized_genuine_periodic_norm_eq sum _ hk
#print axioms quarticNormalized_genuine_factorials_same_limit
end SineSquareTail
