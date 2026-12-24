/- SPDX-License-Identifier: MIT -/
import QuarticNormalizedExplicitSharpCutoff
import QuarticActualJointCesaro
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

theorem actualQuartic_normalized_periodic_explicit_sharp_approx
    (sum : Bool) (M : ℕ) (hM : 1≤M)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      |actualQuarticNormalizedScaledMeasure sum n-quarticNormalizedResidueLP sum M (n%modulus M)|≤
        normalizedQuarticExplicitError M+η := by
  apply eventual_periodic_approx (actualQuarticNormalizedScaledMeasure sum)
    (BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M)) (modulus M)
    (quarticNormalizedResidueLP sum M) _ _ (modulus_pos M) hη
  · have hmass : Tendsto (fun n : ℕ=>quarticRawC/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (2:ℕ),
      hmass.eventually_lt_const normalizedQuarticExplicitDelta_pos] with n hn2 hn
    have h := actualQuartic_normalized_norm_cutoff_explicit_sharp sum n M hn2 hn hMm
    rw [quarticNormalized_genuine_periodic_norm_eq sum n hn2] at h
    exact h
  · intro j _
    exact quarticNormalizedPrefix_residue_limit sum M j hM

/-- Same explicit rate for genuine normalized BL finite LP range bounds. -/
theorem actualQuartic_normalized_eventual_explicit_sharp_bounds
    (sum : Bool) (M : ℕ) (hM : 1≤M)
    (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      normalizedQuarticFiniteMin sum M-normalizedQuarticExplicitError M-η≤
        actualQuarticNormalizedScaledMeasure sum n ∧
      actualQuarticNormalizedScaledMeasure sum n≤
        normalizedQuarticFiniteMax sum M+normalizedQuarticExplicitError M+η := by
  filter_upwards [actualQuartic_normalized_periodic_explicit_sharp_approx sum M hM hMm η hη]
    with n hn
  have hmem : quarticNormalizedResidueLP sum M (n%modulus M)∈normalizedQuarticFiniteValues sum M :=
    mem_image.mpr ⟨n%modulus M,mem_range.mpr (Nat.mod_lt _ (modulus_pos M)),rfl⟩
  have hlo := min'_le (normalizedQuarticFiniteValues sum M) _ hmem
  have hhi := le_max' (normalizedQuarticFiniteValues sum M) _ hmem
  change normalizedQuarticFiniteMin sum M ≤ _ at hlo
  change _ ≤ normalizedQuarticFiniteMax sum M at hhi
  obtain ⟨ha,hb⟩ := abs_le.mp hn
  constructor <;> linarith

#print axioms actualQuartic_normalized_periodic_explicit_sharp_approx
#print axioms actualQuartic_normalized_eventual_explicit_sharp_bounds
end SineSquareTail

namespace QuarticProfiniteTransfer

/-- Quantitative Lipschitz mean enclosure for a single period whose
eventual approximation is known independently of the cutoff used to
establish existence of the limit. -/
theorem cesaro_test_fixed_period_bound (F : ℕ→ℝ) (Q : ℕ) (c : ℕ→ℝ) (e : ℝ)
    (hQ : 0<Q)
    (hcut : ∀ η>0,∀ᶠ n in atTop,|F n-c (n%Q)|≤e+η)
    (test : ℝ→ℝ) (K : ℝ) (hK : 0≤K)
    (hLip : ∀ x y, |test x-test y|≤K*|x-y|) (L : ℝ)
    (hL : Tendsto (meanSequence (fun n=>test (F n))) atTop (𝓝 L)) :
    |L-meanSequence (fun j=>test (c j)) Q|≤K*e := by
  let A := meanSequence (fun n=>test (F n))
  let B := meanSequence (fun n=>test (c (n%Q)))
  let C := meanSequence (fun j=>test (c j)) Q
  have hc : Tendsto B atTop (𝓝 C) :=
    periodic_mean_tendsto Q hQ (fun j=>test (c j))
  have hdiff (η : ℝ) (hη : 0<η) : ∀ᶠ n in atTop,|A n-B n|≤K*e+η := by
    apply mean_eventual_approx _ _ _ _ _ hη
    intro z hz
    have hδ : 0<z/(K+1) := div_pos hz (by linarith)
    filter_upwards [hcut _ hδ] with n hn
    apply (hLip _ _).trans
    have hmul := mul_le_mul_of_nonneg_left hn hK
    have hsmall : K*(z/(K+1))≤z := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0<K+1 by linarith)).2
      nlinarith
    linarith
  change |L-C|≤K*e
  by_contra hn
  have hpos : 0<(|L-C|-K*e)/2 := by linarith
  have hbound := le_of_tendsto ((hL.sub hc).abs) (hdiff _ hpos)
  linarith

#print axioms cesaro_test_fixed_period_bound
end QuarticProfiniteTransfer

namespace SineSquareTail
open SineMovingRing SineResonance QuarticProfiniteTransfer
/-- Actual normalized limiting empirical Lipschitz means now carry the
explicit analytic rate without the opaque chosen threshold M₀. -/
theorem actualQuartic_normalized_cesaro_tests_explicit_sharp
    (sum : Bool) (test : ℝ→ℝ) (K : ℝ) (hK : 0≤K)
    (hLip : ∀ x y, |test x-test y|≤K*|x-y|) :
    ∃ L : ℝ,
      Tendsto (meanSequence (fun n=>test (actualQuarticNormalizedScaledMeasure sum n))) atTop (𝓝 L) ∧
      ∀ M≥1, normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta →
        |L-meanSequence (fun j=>test (quarticNormalizedResidueLP sum M j)) (modulus M)|≤
          K*normalizedQuarticExplicitError M := by
  obtain ⟨L,hL,_⟩ := actualQuartic_normalized_cesaro_tests sum test K hK hLip
  refine ⟨L,hL,?_⟩
  intro M hM hMm
  apply cesaro_test_fixed_period_bound (actualQuarticNormalizedScaledMeasure sum)
    (modulus M) (quarticNormalizedResidueLP sum M) _ (modulus_pos M) _ test K hK hLip L hL
  exact actualQuartic_normalized_periodic_explicit_sharp_approx sum M hM hMm

#print axioms actualQuartic_normalized_cesaro_tests_explicit_sharp
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

theorem actualQuartic_raw_cesaro_tests_sharp (sum : Bool) (test : ℝ→ℝ)
    (K : ℝ) (hK : 0≤K) (hLip : ∀ x y, |test x-test y|≤K*|x-y|) :
    ∃ L : ℝ,
      Tendsto (meanSequence (fun n=>test (actualQuarticRawScaledMeasure sum n))) atTop (𝓝 L) ∧
      ∀ M, |L-meanSequence (fun j=>test (quarticRawResidueValue sum M j)) (modulus M)|≤
        K*rawQuarticSharpError M := by
  obtain ⟨L,hL,hb⟩ := actualQuartic_raw_cesaro_tests sum test K hK hLip
  exact ⟨L,hL,fun M=>(hb M).trans
    (mul_le_mul_of_nonneg_left (actualQuartic_cutoff_sharp_rate M) hK)⟩

/-- Joint error coordinates: two raw and two normalized. -/
def quarticJointExplicitError (i : Bool × Bool) (M : ℕ) : ℝ :=
  if i.1 then normalizedQuarticExplicitError M else rawQuarticSharpError M

theorem quarticJointExplicitError_eventual_approx (i : Bool × Bool) (M : ℕ)
    (hM : 1≤M) (hMm : normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop, |quarticJointActual i n-quarticJointResidue i M (n%modulus M)|≤
      quarticJointExplicitError i M+η := by
  rcases i with ⟨b,s⟩
  cases b
  · filter_upwards [actualQuartic_raw_periodic_approx s M η hη] with n hn
    simpa [quarticJointActual,quarticJointResidue,quarticJointExplicitError,rawQuarticSharpError] using
      hn.trans (add_le_add_left (actualQuartic_cutoff_sharp_rate M) η)
  · simpa [quarticJointActual,quarticJointResidue,quarticJointExplicitError,rawQuarticSharpError] using
      actualQuartic_normalized_periodic_explicit_sharp_approx s M hM hMm η hη

/-- Explicit analytic cutoff for all joint real Lipschitz empirical mean
tests. It uses a single shared residue, not four independent averages. -/
theorem actualQuartic_joint_cesaro_tests_explicit_sharp (test : (Bool × Bool → ℝ) → ℝ)
    (K : ℝ) (hK : 0≤K) (hLip : ∀ x y, |test x-test y|≤K*∑ i,|x i-y i|) :
    ∃ L : ℝ, Tendsto (meanSequence (fun n=>test (fun i=>quarticJointActual i n))) atTop (𝓝 L) ∧
      ∀ M≥1, normalizedQuarticExplicitH M<normalizedQuarticExplicitDelta →
        |L-meanSequence (fun j=>test (fun i=>quarticJointResidue i M j)) (modulus M)|≤
          K*∑ i,quarticJointExplicitError i M := by
  obtain ⟨L,hL,_⟩ := actualQuartic_joint_cesaro_tests test K hK hLip
  refine ⟨L,hL,?_⟩
  intro M hM hMm
  let A (n : ℕ) := test (fun i=>quarticJointActual i n)
  let B (j : ℕ) := test (fun i=>quarticJointResidue i M j)
  let e : ℝ := K*∑ i,quarticJointExplicitError i M
  have hcut (η : ℝ) (hη : 0<η) :
      ∀ᶠ n in atTop, |A n-B (n%modulus M)|≤e+η := by
    let D := K*(Fintype.card (Bool×Bool):ℝ)+1
    have hD : 0<D := by unfold D; positivity
    have hδ : 0<η/D := div_pos hη hD
    have hAll : ∀ᶠ n in atTop,∀ i ∈ (Finset.univ : Finset (Bool×Bool)),
        |quarticJointActual i n-quarticJointResidue i M (n%modulus M)|≤
          quarticJointExplicitError i M+η/D :=
      (eventually_all_finset Finset.univ).2 (fun i _=>
        quarticJointExplicitError_eventual_approx i M hM hMm (η/D) hδ)
    filter_upwards [hAll] with n hn
    have hsum := Finset.sum_le_sum hn
    have hh := mul_le_mul_of_nonneg_left hsum hK
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hsmall : K*((Fintype.card (Bool×Bool):ℝ)*(η/D))≤η := by
      rw [←mul_assoc,←mul_div_assoc]
      apply (div_le_iff₀ hD).2
      unfold D
      nlinarith
    have hl := hLip (fun i=>quarticJointActual i n) (fun i=>quarticJointResidue i M (n%modulus M))
    change |A n-B (n%modulus M)|≤e+η
    unfold A B e
    linarith
  have h := cesaro_test_fixed_period_bound A (modulus M) B e (modulus_pos M) hcut
    id 1 zero_le_one (fun x y=>by simp) L hL
  simpa only [id_eq,one_mul,A,B,e] using h

#print axioms actualQuartic_raw_cesaro_tests_sharp
#print axioms actualQuartic_joint_cesaro_tests_explicit_sharp
end SineResonance
