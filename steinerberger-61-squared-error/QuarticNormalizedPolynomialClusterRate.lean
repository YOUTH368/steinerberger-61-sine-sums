/- SPDX-License-Identifier: MIT -/
import QuarticNormalizedPolynomialTail
import QuarticNormalizedActualExtrema
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer

def normalizedQuarticPolynomialConst : ℝ :=
  |normalizedQuarticCutoff.K| *quarticNormalizedBasePolynomialConst

theorem normalizedQuarticPolynomialConst_nonneg : 0≤normalizedQuarticPolynomialConst :=
  mul_nonneg (abs_nonneg _) quarticNormalizedBasePolynomialConst_nonneg

/-- Explicit finite normalization cutoff constant and inverse-quarter
rate, including both raw and atom-mass contributions. -/
theorem actualQuartic_normalized_tail_polynomial (M : ℕ) :
    normalizedQuarticTail M≤normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  have hH : 0≤quarticH M := by
    unfold quarticH
    exact add_nonneg (quarticH_bounds M).1 (quarticH_bounds M).2
  unfold normalizedQuarticTail normalizedQuarticPolynomialConst
  calc
    _≤|normalizedQuarticCutoff.K| *quarticH M :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hH
    _≤|normalizedQuarticCutoff.K| *(quarticNormalizedBasePolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (actualQuartic_H_polynomial_rate M) (abs_nonneg _)
    _=_ := by ring

/-- Explicit polynomial modulus on factorial cylinders for both normalized
probability BL budgets. No assertion of a nonconstant limit map. -/
theorem actualQuartic_normalized_cluster_polynomial_modulus (sum : Bool) (a b : CoherentGrid)
    (M : ℕ) (hM : max normalizedQuarticCutoff.M₀ 1≤M) (he : a.residues M=b.residues M) :
    |quarticNormalizedProfiniteLimit sum a-quarticNormalizedProfiniteLimit sum b|≤
      2*normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  have ha := (quarticNormalizedProfiniteLimit_spec sum a).2 M hM
  have hb := (quarticNormalizedProfiniteLimit_spec sum b).2 M hM
  rw [he] at ha
  have htri := abs_sub_le (quarticNormalizedProfiniteLimit sum a)
    (quarticNormalizedResidueLP sum M (b.residues M)) (quarticNormalizedProfiniteLimit sum b)
  rw [abs_sub_comm (quarticNormalizedResidueLP sum M (b.residues M)) (quarticNormalizedProfiniteLimit sum b)] at htri
  have h := actualQuartic_normalized_tail_polynomial M
  calc
    _≤2*(normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) := by linarith
    _=_ := by ring

/-- Complete normalized actual cluster set and its finite LP residue
values approximate one another pointwise at the inverse-quarter rate. -/
theorem actualQuartic_normalized_cluster_finite_polynomial_approx (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) :
    (∀ L∈actualQuarticNormalizedClusterSet sum,∃ z∈normalizedQuarticFiniteValues sum M,
      |L-z|≤normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) ∧
    (∀ z∈normalizedQuarticFiniteValues sum M,∃ L∈actualQuarticNormalizedClusterSet sum,
      |z-L|≤normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) := by
  obtain ⟨h1,h2⟩ := actualQuartic_normalized_cluster_finite_approx sum M hM
  constructor
  · intro L hL
    obtain ⟨z,hz,hle⟩ := h1 L hL
    exact ⟨z,hz,hle.trans (actualQuartic_normalized_tail_polynomial M)⟩
  · intro z hz
    obtain ⟨L,hL,hle⟩ := h2 z hz
    exact ⟨L,hL,hle.trans (actualQuartic_normalized_tail_polynomial M)⟩

theorem actualQuartic_normalized_extrema_polynomial_approx (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) :
    |normalizedQuarticFiniteMin sum M-liminf (actualQuarticNormalizedScaledMeasure sum) atTop|≤
      normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) ∧
    |normalizedQuarticFiniteMax sum M-limsup (actualQuarticNormalizedScaledMeasure sum) atTop|≤
      normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  obtain ⟨hmin,hmax⟩ := (actualQuartic_normalized_exact_liminf_limsup sum).1 M hM
  exact ⟨hmin.trans (actualQuartic_normalized_tail_polynomial M),
    hmax.trans (actualQuartic_normalized_tail_polynomial M)⟩

theorem actualQuartic_normalized_eventual_polynomial_bounds (sum : Bool) (M : ℕ)
    (hM : max normalizedQuarticCutoff.M₀ 1≤M) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop,
      normalizedQuarticFiniteMin sum M-normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)-η≤
        actualQuarticNormalizedScaledMeasure sum n ∧
      actualQuarticNormalizedScaledMeasure sum n≤
        normalizedQuarticFiniteMax sum M+normalizedQuarticPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)+η := by
  have h := actualQuartic_normalized_tail_polynomial M
  filter_upwards [actualQuartic_normalized_eventual_finite_bounds sum M hM η hη] with n hn
  constructor <;> linarith [hn.1,hn.2]

#print axioms actualQuartic_normalized_tail_polynomial
#print axioms actualQuartic_normalized_cluster_polynomial_modulus
#print axioms actualQuartic_normalized_cluster_finite_polynomial_approx
#print axioms actualQuartic_normalized_extrema_polynomial_approx
#print axioms actualQuartic_normalized_eventual_polynomial_bounds
end SineSquareTail
