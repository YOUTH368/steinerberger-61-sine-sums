/- SPDX-License-Identifier: MIT -/
import JointPeriodicCesaro
import QuarticEmpiricalActual
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- Coordinates (false,false), (false,true), (true,false), (true,true)
are raw max, raw sum, normalized max, normalized sum respectively. -/
def quarticJointActual (i : Bool × Bool) (n : ℕ) : ℝ :=
  if i.1 then actualQuarticNormalizedScaledMeasure i.2 n else actualQuarticRawScaledMeasure i.2 n

def quarticJointResidue (i : Bool × Bool) (M j : ℕ) : ℝ :=
  if i.1 then quarticNormalizedResidueLP i.2 M j else quarticRawResidueValue i.2 M j

def quarticJointTail (i : Bool × Bool) (M : ℕ) : ℝ :=
  if i.1 then normalizedQuarticTail M else quarticMajorantTail quarticActualMajorant M

/-- The four genuine quartic BL distance sequences jointly have convergent
empirical averages against every real Lipschitz test of the four coordinates.
This need not be a product law: the four share the same residue j. -/
theorem actualQuartic_joint_cesaro_tests (test : (Bool × Bool → ℝ) → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ x y, |test x-test y|≤K*∑ i, |x i-y i|) :
    ∃ L : ℝ, Tendsto (meanSequence (fun n=>test (fun i=>quarticJointActual i n))) atTop (𝓝 L) ∧
      ∀ M ≥ max normalizedQuarticCutoff.M₀ 1,
        |L-meanSequence (fun j=>test (fun i=>quarticJointResidue i M j)) (modulus M)|≤
          K*∑ i,quarticJointTail i M := by
  apply joint_cesaro_tests_of_periodic_approx quarticJointActual modulus quarticJointResidue quarticJointTail
    (max normalizedQuarticCutoff.M₀ 1) (fun M _=>modulus_pos M) _ _ test K hK hLip
  · intro i
    rcases i with ⟨b,s⟩
    cases b
    · exact actualQuartic_full_scaled_cutoff_tail_tendsto
    · exact normalizedQuarticTail_tendsto
  · intro i M hM η hη
    rcases i with ⟨b,s⟩
    cases b
    · exact actualQuartic_raw_periodic_approx s M η hη
    · exact actualQuartic_normalized_periodic_approx s M hM η hη

#print axioms actualQuartic_joint_cesaro_tests
end SineResonance
