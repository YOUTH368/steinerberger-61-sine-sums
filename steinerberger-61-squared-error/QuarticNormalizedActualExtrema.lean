/- SPDX-License-Identifier: MIT -/
import QuarticNormalizedProfiniteExtrema
import QuarticGenericExtremaLimit
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

/-- The scaled BL distances of the original, normalized probability measures,
not the unnormalized finite measures. -/
def actualQuarticNormalizedScaledMeasure (sum : Bool) (n : ℕ) : ℝ :=
  (n:ℝ)*periodicMeasureBL sum (finitePowerProbability n 4) (atomPowerProbability 4)

def actualQuarticNormalizedClusterSet (sum : Bool) : Set ℝ :=
  {L | ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧
    Tendsto (fun k=>actualQuarticNormalizedScaledMeasure sum (p k)) atTop (𝓝 L)}

theorem actualQuartic_normalized_cluster_set (sum : Bool) :
    actualQuarticNormalizedClusterSet sum=Set.range (quarticNormalizedProfiniteLimit sum) :=
  actualOriginalQuartic_normalized_measure_cluster_set sum

theorem actualQuartic_normalized_eventual_finite_bounds (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      normalizedQuarticFiniteMin sum M-normalizedQuarticTail M-η≤
        actualQuarticNormalizedScaledMeasure sum n ∧
      actualQuarticNormalizedScaledMeasure sum n≤
        normalizedQuarticFiniteMax sum M+normalizedQuarticTail M+η := by
  apply eventually_between_residue_bounds (actualQuarticNormalizedScaledMeasure sum)
    (BLSequenceNorm sum (fun k=>quarticNormalizedPrefixScaled k M))
    (modulus M) (quarticNormalizedResidueLP sum M) _ _ _ η (modulus_pos M) hη
  · filter_upwards [eventually_ge_atTop normalizedQuarticCutoff.N,
      eventually_ge_atTop (2:ℕ)] with n hn hn2
    have h := normalizedQuarticCutoff.bound n hn M ((le_max_left _ _).trans hM) sum
    rw [quarticNormalized_genuine_periodic_norm_eq sum n hn2] at h
    exact h
  · intro j _
    exact quarticNormalizedPrefix_residue_limit sum M j ((le_max_right _ _).trans hM)
  · intro j hj
    have hj' : quarticNormalizedResidueLP sum M j∈normalizedQuarticFiniteValues sum M :=
      mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    exact ⟨Finset.min'_le _ _ hj',Finset.le_max' _ _ hj'⟩

/-- Exact liminf and limsup of the full normalized probability BL distance
are achieved by divergent natural subsequences; the finite-grid extrema
approximate those endpoints within a certified uniform tail. -/
theorem actualQuartic_normalized_exact_liminf_limsup (sum : Bool) :
    (∀ M≥max normalizedQuarticCutoff.M₀ 1,
      |normalizedQuarticFiniteMin sum M-liminf (actualQuarticNormalizedScaledMeasure sum) atTop|≤
        normalizedQuarticTail M ∧
      |normalizedQuarticFiniteMax sum M-limsup (actualQuarticNormalizedScaledMeasure sum) atTop|≤
        normalizedQuarticTail M) ∧
    liminf (actualQuarticNormalizedScaledMeasure sum) atTop∈actualQuarticNormalizedClusterSet sum ∧
    limsup (actualQuarticNormalizedScaledMeasure sum) atTop∈actualQuarticNormalizedClusterSet sum := by
  obtain ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,_,happrox⟩ :=
    actualOriginalQuartic_normalized_profinite_extrema sum
  have hA := (quarticNormalizedProfiniteLimit_spec sum a).1
  have hB := (quarticNormalizedProfiniteLimit_spec sum b).1
  rw [ha] at hA
  rw [hb] at hB
  have ha' : A∈actualQuarticNormalizedClusterSet sum :=
    ⟨representative a.residues,representative_tendsto _,hA⟩
  have hb' : B∈actualQuarticNormalizedClusterSet sum :=
    ⟨representative b.residues,representative_tendsto _,hB⟩
  have hbound : ∀ η>0,∀ᶠ n in atTop,
      A-η≤actualQuarticNormalizedScaledMeasure sum n ∧
      actualQuarticNormalizedScaledMeasure sum n≤B+η := by
    intro η hη
    obtain ⟨M,hM,hε⟩ := ((eventually_ge_atTop (max normalizedQuarticCutoff.M₀ 1)).and
      (normalizedQuarticTail_tendsto.eventually_lt_const (show 0<η/4 by positivity))).exists
    obtain ⟨h1,h2⟩ := happrox M hM
    have h3 := (abs_le.mp h1).1
    have h4 := (abs_le.mp h2).2
    filter_upwards [actualQuartic_normalized_eventual_finite_bounds sum M hM (η/2)
      (by positivity)] with n hn
    constructor <;> linarith [hn.1,hn.2]
  have h := liminf_limsup_of_attained_bounds (actualQuarticNormalizedScaledMeasure sum)
    A B hbound ha' hb'
  rw [h.1,h.2]
  exact ⟨happrox,ha',hb'⟩

/-- Mutual all-cluster finite-grid approximation for the actual normalized
probability measures, with no assumption that the cluster set is an interval. -/
theorem actualQuartic_normalized_cluster_finite_approx (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) :
    (∀ L∈actualQuarticNormalizedClusterSet sum,∃ z∈normalizedQuarticFiniteValues sum M,
      |L-z|≤normalizedQuarticTail M) ∧
    (∀ z∈normalizedQuarticFiniteValues sum M,∃ L∈actualQuarticNormalizedClusterSet sum,
      |z-L|≤normalizedQuarticTail M) := by
  rw [actualQuartic_normalized_cluster_set]
  constructor
  · rintro L ⟨a,rfl⟩
    refine ⟨quarticNormalizedResidueLP sum M (a.residues M),?_,
      (quarticNormalizedProfiniteLimit_spec sum a).2 M hM⟩
    exact mem_image.mpr ⟨a.residues M,mem_range.mpr (a.compatible.1 M),rfl⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    let a := coherentGridOfNat j
    refine ⟨quarticNormalizedProfiniteLimit sum a,⟨a,rfl⟩,?_⟩
    have h := (quarticNormalizedProfiniteLimit_spec sum a).2 M hM
    have he : a.residues M=j := coherentGridOfNat_residue M j (mem_range.mp hj)
    rw [he] at h
    rw [abs_sub_comm]
    exact h

theorem actualQuartic_normalized_cluster_between (sum : Bool) (L : ℝ)
    (hL : L∈actualQuarticNormalizedClusterSet sum) :
    liminf (actualQuarticNormalizedScaledMeasure sum) atTop≤L ∧
    L≤limsup (actualQuarticNormalizedScaledMeasure sum) atTop := by
  obtain ⟨p,hp,hlim⟩ := hL
  have h := actualQuartic_normalized_eventual_finite_bounds sum
    (max normalizedQuarticCutoff.M₀ 1) le_rfl 1 (by norm_num)
  have hLo : IsBoundedUnder (· ≥ ·) atTop (actualQuarticNormalizedScaledMeasure sum) :=
    ⟨_,h.mono fun _ hn=>hn.1⟩
  have hHi : IsBoundedUnder (· ≤ ·) atTop (actualQuarticNormalizedScaledMeasure sum) :=
    ⟨_,h.mono fun _ hn=>hn.2⟩
  constructor
  · apply liminf_le_of_le hLo
    intro b hb
    exact ge_of_tendsto hlim (hp.eventually hb)
  · apply le_limsup_of_le hHi
    intro b hb
    exact le_of_tendsto hlim (hp.eventually hb)

#print axioms actualQuartic_normalized_cluster_set
#print axioms actualQuartic_normalized_eventual_finite_bounds
#print axioms actualQuartic_normalized_exact_liminf_limsup
#print axioms actualQuartic_normalized_cluster_finite_approx
#print axioms actualQuartic_normalized_cluster_between
end SineSquareTail
