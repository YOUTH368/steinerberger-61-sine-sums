/- SPDX-License-Identifier: MIT -/
import GenericCesaroCutoffs
import QuarticNormalizedActualExtrema
import QuarticRawClusterApproximation
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

theorem actualQuartic_normalized_periodic_approx (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      |actualQuarticNormalizedScaledMeasure sum n-quarticNormalizedResidueLP sum M (n%modulus M)|≤
        normalizedQuarticTail M+η := by
  apply eventual_periodic_approx (actualQuarticNormalizedScaledMeasure sum)
    (BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M)) (modulus M)
    (quarticNormalizedResidueLP sum M) _ _ (modulus_pos M) hη
  · filter_upwards [eventually_ge_atTop normalizedQuarticCutoff.N,
      eventually_ge_atTop (2:ℕ)] with n hn hn2
    have h := normalizedQuarticCutoff.bound n hn M ((le_max_left _ _).trans hM) sum
    rw [quarticNormalized_genuine_periodic_norm_eq sum n hn2] at h
    exact h
  · intro j _
    exact quarticNormalizedPrefix_residue_limit sum M j ((le_max_right _ _).trans hM)

/-- The actual normalized quartic probability BL sequence has a limiting
empirical average against each real Lipschitz test, both BL budgets.
The average is approximated by the finite residue LP average. -/
theorem actualQuartic_normalized_cesaro_tests (sum : Bool) (test : ℝ→ℝ)
    (K : ℝ) (hK : 0≤K) (hLip : ∀ x y, |test x-test y|≤K*|x-y|) :
    ∃ L : ℝ,
      Tendsto (meanSequence (fun n=>test (actualQuarticNormalizedScaledMeasure sum n))) atTop (𝓝 L) ∧
      ∀ M≥max normalizedQuarticCutoff.M₀ 1,
        |L-meanSequence (fun j=>test (quarticNormalizedResidueLP sum M j)) (modulus M)|≤
          K*normalizedQuarticTail M := by
  apply cesaro_tests_of_periodic_approx (actualQuarticNormalizedScaledMeasure sum)
    modulus (quarticNormalizedResidueLP sum) normalizedQuarticTail
    (max normalizedQuarticCutoff.M₀ 1)
    (fun M _=>modulus_pos M) normalizedQuarticTail_tendsto
    (actualQuartic_normalized_periodic_approx sum) test K hK hLip

#print axioms actualQuartic_normalized_periodic_approx
#print axioms actualQuartic_normalized_cesaro_tests
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

theorem actualQuartic_raw_periodic_approx (sum : Bool) (M : ℕ) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop, |actualQuarticRawScaledMeasure sum n-quarticRawResidueValue sum M (n%modulus M)|≤
      quarticMajorantTail quarticActualMajorant M+η := by
  cases sum
  · change ∀ᶠ n in atTop, |actualQuarticRawScaledMeasure false n-quarticResidueValue M (n%modulus M)|≤_
    apply eventual_periodic_approx (actualQuarticRawScaledMeasure false)
      (finiteQuarticRawMaxBL (sharpPositivePrefix M) sharpFourierWeight (modulus M))
      (modulus M) (quarticResidueValue M) _ _ (modulus_pos M) hη
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have h := actualOriginalQuartic_BL_cutoff M n hn
      rw [originalQuarticScaledBL_eq_measure n hn] at h
      exact h
    · intro j _
      have hS (m:ℕ) (hm:m∈sharpPositivePrefix M) : 0 < m :=
        (sharpPositivePrefix_mem M m).1 hm |>.1
      have hdiv (m:ℕ) (hm:m∈sharpPositivePrefix M) : m ∣ modulus M := by
        obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
        exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
      exact actual_finite_quartic_maxBL_progression_limit (sharpPositivePrefix M)
        sharpFourierWeight (modulus M) j (modulus_pos M) hS hdiv
  · change ∀ᶠ n in atTop, |actualQuarticRawScaledMeasure true n-quarticSumResidueValue M (n%modulus M)|≤_
    apply eventual_periodic_approx (actualQuarticRawScaledMeasure true)
      (finiteQuarticRawSumBL (sharpPositivePrefix M) sharpFourierWeight (modulus M))
      (modulus M) (quarticSumResidueValue M) _ _ (modulus_pos M) hη
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have h := actualOriginalQuartic_sumBL_cutoff M n hn
      rw [originalQuarticScaledSumBL_eq_measure n hn] at h
      exact h
    · intro j _
      have hS (m:ℕ) (hm:m∈sharpPositivePrefix M) : 0 < m :=
        (sharpPositivePrefix_mem M m).1 hm |>.1
      have hdiv (m:ℕ) (hm:m∈sharpPositivePrefix M) : m ∣ modulus M := by
        obtain ⟨hm0,hmM⟩ := (sharpPositivePrefix_mem M m).1 hm
        exact (Nat.dvd_factorial hm0 hmM).trans (Nat.dvd_mul_left _ _)
      exact actual_finite_quartic_sumBL_progression_limit (sharpPositivePrefix M)
        sharpFourierWeight (modulus M) j (modulus_pos M) hS hdiv

/-- Full original raw max and sum BL quartic scaled distance have limiting
Cesàro averages of every real Lipschitz test despite their nonconvergence.
This is a limit of empirical averages, not a limit of individual values. -/
theorem actualQuartic_raw_cesaro_tests (sum : Bool) (test : ℝ→ℝ)
    (K : ℝ) (hK : 0≤K) (hLip : ∀ x y, |test x-test y|≤K*|x-y|) :
    ∃ L : ℝ,
      Tendsto (meanSequence (fun n=>test (actualQuarticRawScaledMeasure sum n))) atTop (𝓝 L) ∧
      ∀ M, |L-meanSequence (fun j=>test (quarticRawResidueValue sum M j)) (modulus M)|≤
        K*quarticMajorantTail quarticActualMajorant M := by
  obtain ⟨L,hL,hbound⟩ := cesaro_tests_of_periodic_approx (actualQuarticRawScaledMeasure sum)
    modulus (quarticRawResidueValue sum) (quarticMajorantTail quarticActualMajorant) 0
    (fun M _=>modulus_pos M) actualQuartic_full_scaled_cutoff_tail_tendsto
    (fun M _=>actualQuartic_raw_periodic_approx sum M) test K hK hLip
  exact ⟨L,hL,fun M=>hbound M (Nat.zero_le M)⟩

#print axioms actualQuartic_raw_periodic_approx
#print axioms actualQuartic_raw_cesaro_tests
end SineResonance
