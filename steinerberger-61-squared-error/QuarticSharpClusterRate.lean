/- SPDX-License-Identifier: MIT -/
import QuarticSharpProductTail
import QuarticRawClusterApproximation
import QuarticNormalizedActualExtrema
set_option warningAsError true
noncomputable section
open Set Filter Finset
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

def rawQuarticSharpError (M : ℕ) : ℝ :=
  (8*quartetTailRateBase*(26:ℝ)^3)*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1))

def normalizedQuarticSharpError (M : ℕ) : ℝ :=
  normalizedQuarticSharpRateConst*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1))

/-- Certified numerical-rate enclosure of the full raw BL cluster values
by the finite residue LP values, for either budget. -/
theorem actualQuartic_raw_cluster_finite_sharp_approx (sum : Bool) (M : ℕ) :
    (∀ L∈actualQuarticRawClusterSet sum,∃ z∈quarticRawFiniteResidueValues sum M,
      |L-z|≤rawQuarticSharpError M) ∧
    (∀ z∈quarticRawFiniteResidueValues sum M,∃ L∈actualQuarticRawClusterSet sum,
      |z-L|≤rawQuarticSharpError M) := by
  obtain ⟨h1,h2⟩ := actualQuartic_raw_cluster_finite_approx sum M
  constructor
  · intro L hL
    obtain ⟨z,hz,hle⟩ := h1 L hL
    exact ⟨z,hz,hle.trans (actualQuartic_cutoff_sharp_rate M)⟩
  · intro z hz
    obtain ⟨L,hL,hle⟩ := h2 z hz
    exact ⟨L,hL,hle.trans (actualQuartic_cutoff_sharp_rate M)⟩

theorem actualQuartic_raw_extrema_sharp_approx (sum : Bool) (M : ℕ) :
    |quarticRawFiniteMin sum M-liminf (actualQuarticRawScaledMeasure sum) atTop|≤rawQuarticSharpError M ∧
    |quarticRawFiniteMax sum M-limsup (actualQuarticRawScaledMeasure sum) atTop|≤rawQuarticSharpError M := by
  obtain ⟨hmin,hmax⟩ := (actualQuartic_raw_exact_liminf_limsup sum).1 M
  exact ⟨hmin.trans (actualQuartic_cutoff_sharp_rate M),hmax.trans (actualQuartic_cutoff_sharp_rate M)⟩

theorem actualQuartic_raw_cluster_sharp_modulus (sum : Bool) (a b : CoherentGrid)
    (M : ℕ) (he : a.residues M=b.residues M) :
    |quarticRawProfiniteLimit sum a-quarticRawProfiniteLimit sum b|≤2*rawQuarticSharpError M := by
  have ha := quarticRawProfiniteLimit_approx sum a M
  have hb := quarticRawProfiniteLimit_approx sum b M
  rw [he] at ha
  have htri := abs_sub_le (quarticRawProfiniteLimit sum a)
    (quarticRawResidueValue sum M (b.residues M)) (quarticRawProfiniteLimit sum b)
  rw [abs_sub_comm (quarticRawResidueValue sum M (b.residues M)) (quarticRawProfiniteLimit sum b)] at htri
  have h : quarticMajorantTail quarticActualMajorant M≤rawQuarticSharpError M :=
    actualQuartic_cutoff_sharp_rate M
  linarith

theorem actualQuartic_raw_eventual_sharp_bounds (sum : Bool) (M : ℕ) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,quarticRawFiniteMin sum M-rawQuarticSharpError M-η≤actualQuarticRawScaledMeasure sum n ∧
      actualQuarticRawScaledMeasure sum n≤quarticRawFiniteMax sum M+rawQuarticSharpError M+η := by
  have h : quarticMajorantTail quarticActualMajorant M≤rawQuarticSharpError M :=
    actualQuartic_cutoff_sharp_rate M
  filter_upwards [actualQuartic_raw_eventual_finite_bounds sum M η hη] with n hn
  constructor <;> linarith [hn.1,hn.2]

/-- Corresponding stronger error rate for the normalized probability BL
cluster set and extrema, with no distinct-limit claim. -/
theorem actualQuartic_normalized_cluster_finite_sharp_approx (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) :
    (∀ L∈actualQuarticNormalizedClusterSet sum,∃ z∈normalizedQuarticFiniteValues sum M,
      |L-z|≤normalizedQuarticSharpError M) ∧
    (∀ z∈normalizedQuarticFiniteValues sum M,∃ L∈actualQuarticNormalizedClusterSet sum,
      |z-L|≤normalizedQuarticSharpError M) := by
  obtain ⟨h1,h2⟩ := actualQuartic_normalized_cluster_finite_approx sum M hM
  constructor
  · intro L hL
    obtain ⟨z,hz,hle⟩ := h1 L hL
    exact ⟨z,hz,hle.trans (actualQuartic_normalized_tail_sharp_rate M)⟩
  · intro z hz
    obtain ⟨L,hL,hle⟩ := h2 z hz
    exact ⟨L,hL,hle.trans (actualQuartic_normalized_tail_sharp_rate M)⟩

theorem actualQuartic_normalized_extrema_sharp_approx (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) :
    |normalizedQuarticFiniteMin sum M-liminf (actualQuarticNormalizedScaledMeasure sum) atTop|≤
      normalizedQuarticSharpError M ∧
    |normalizedQuarticFiniteMax sum M-limsup (actualQuarticNormalizedScaledMeasure sum) atTop|≤
      normalizedQuarticSharpError M := by
  obtain ⟨hmin,hmax⟩ := (actualQuartic_normalized_exact_liminf_limsup sum).1 M hM
  exact ⟨hmin.trans (actualQuartic_normalized_tail_sharp_rate M),
    hmax.trans (actualQuartic_normalized_tail_sharp_rate M)⟩

theorem actualQuartic_normalized_cluster_sharp_modulus (sum : Bool) (a b : CoherentGrid)
    (M : ℕ) (hM : max normalizedQuarticCutoff.M₀ 1≤M) (he : a.residues M=b.residues M) :
    |quarticNormalizedProfiniteLimit sum a-quarticNormalizedProfiniteLimit sum b|≤
      2*normalizedQuarticSharpError M := by
  have ha := (quarticNormalizedProfiniteLimit_spec sum a).2 M hM
  have hb := (quarticNormalizedProfiniteLimit_spec sum b).2 M hM
  rw [he] at ha
  have htri := abs_sub_le (quarticNormalizedProfiniteLimit sum a)
    (quarticNormalizedResidueLP sum M (b.residues M)) (quarticNormalizedProfiniteLimit sum b)
  rw [abs_sub_comm (quarticNormalizedResidueLP sum M (b.residues M)) (quarticNormalizedProfiniteLimit sum b)] at htri
  have h : normalizedQuarticTail M≤normalizedQuarticSharpError M :=
    actualQuartic_normalized_tail_sharp_rate M
  linarith

theorem actualQuartic_normalized_eventual_sharp_bounds (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      normalizedQuarticFiniteMin sum M-normalizedQuarticSharpError M-η≤actualQuarticNormalizedScaledMeasure sum n ∧
      actualQuarticNormalizedScaledMeasure sum n≤normalizedQuarticFiniteMax sum M+normalizedQuarticSharpError M+η := by
  have h : normalizedQuarticTail M≤normalizedQuarticSharpError M :=
    actualQuartic_normalized_tail_sharp_rate M
  filter_upwards [actualQuartic_normalized_eventual_finite_bounds sum M hM η hη] with n hn
  constructor <;> linarith [hn.1,hn.2]

#print axioms actualQuartic_raw_cluster_finite_sharp_approx
#print axioms actualQuartic_raw_extrema_sharp_approx
#print axioms actualQuartic_raw_cluster_sharp_modulus
#print axioms actualQuartic_raw_eventual_sharp_bounds
#print axioms actualQuartic_normalized_cluster_finite_sharp_approx
#print axioms actualQuartic_normalized_extrema_sharp_approx
#print axioms actualQuartic_normalized_cluster_sharp_modulus
#print axioms actualQuartic_normalized_eventual_sharp_bounds
end SineSquareTail
