/- SPDX-License-Identifier: MIT -/
import QuarticFactorialLimitTransfer
import QuarticCompatibleResidues
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

def quarticResidueValue (M j:ℕ) : ℝ :=
  LPOptimal false (rationalGrid (modulus M))
    (gridMassCorrection (sharpPositivePrefix M) sharpFourierWeight (modulus M) j 4)
    (∑ r∈rationalGrid (modulus M), gridFirstMoment (sharpPositivePrefix M) sharpFourierWeight (modulus M) 4 r)

/-- All actual stabilized-residue sequences have finite limits. These limits
are approximated uniformly in the choice of residues by the finite LP values. -/
theorem actualOriginalQuartic_stabilized_residues (p r:ℕ→ℕ)
    (hp:Tendsto p atTop atTop)
    (hres:∀ M,∀ᶠ k in atTop,p k % modulus M=r M) :
    ∃ L:ℝ, Tendsto (fun k=>originalQuarticScaledBL (p k)) atTop (𝓝 L) ∧
      ∀ M, |L-quarticResidueValue M (r M)|≤quarticMajorantTail quarticActualMajorant M := by
  let G (M n:ℕ) := finiteQuarticRawMaxBL (sharpPositivePrefix M) sharpFourierWeight (modulus M) n
  let ε := quarticMajorantTail quarticActualMajorant
  have hcut : ∀ M,∀ᶠ n in atTop,|originalQuarticScaledBL n-G M n|≤ε M := by
    intro M
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact actualOriginalQuartic_BL_cutoff M n hn
  have hc : ∀ M,Tendsto (fun k=>G M (p k)) atTop (𝓝 (quarticResidueValue M (r M))) := by
    intro M
    apply stabilized_residue_limit (G M) p (modulus M) (r M) _ (modulus_pos M) hp (hres M)
    have hS (m:ℕ) (hm : m ∈ sharpPositivePrefix M) : 0 < m := (sharpPositivePrefix_mem M m).1 hm |>.1
    have hdiv (m:ℕ) (hm : m ∈ sharpPositivePrefix M) : m ∣ modulus M := by
      obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
      exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
    exact actual_finite_quartic_maxBL_progression_limit (sharpPositivePrefix M) sharpFourierWeight
      (modulus M) (r M) (modulus_pos M) hS hdiv
  obtain ⟨L,hL,_⟩ := common_subsequence_limit_of_cutoffs originalQuarticScaledBL G ε
    (fun M=>quarticResidueValue M (r M)) p hp actualQuartic_full_scaled_cutoff_tail_tendsto
    (Eventually.of_forall hcut) (Eventually.of_forall hc)
  refine ⟨L,hL,?_⟩
  intro M
  exact le_of_tendsto ((hL.sub (hc M)).abs) (hp.eventually (hcut M))

/-- Every compatible residue assignment is realized by an explicit divergent
integer sequence; its original quartic raw max-BL limit is finite. -/
theorem actualOriginalQuartic_compatible_residue_limit (r:ℕ→ℕ) (hr:CompatibleResidues r) :
    ∃ L:ℝ,Tendsto (fun k=>((representative r k:ℕ):ℝ)*powerMeasureBLNorm
      (actualFinitePowerMeasure (representative r k) 4) (actualAtomPowerMeasure 4) 2) atTop (𝓝 L) ∧
      ∀ M, |L-quarticResidueValue M (r M)|≤quarticMajorantTail quarticActualMajorant M := by
  obtain ⟨L,hL,herr⟩ := actualOriginalQuartic_stabilized_residues (representative r) r
    (representative_tendsto r) (representative_residue r hr)
  refine ⟨L,?_,herr⟩
  apply hL.congr'
  filter_upwards [(representative_tendsto r).eventually (eventually_ge_atTop (2:ℕ))] with k hk
  exact originalQuarticScaledBL_eq_measure _ hk

#print axioms actualOriginalQuartic_stabilized_residues
#print axioms actualOriginalQuartic_compatible_residue_limit
end SineResonance
