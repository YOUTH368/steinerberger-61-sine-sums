/- SPDX-License-Identifier: MIT -/
import QuarticCutoffPolynomialRate
import QuarticRawClusterApproximation
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

/-- An explicit modulus on the factorial residue cylinders, valid for
either actual raw BL budget. -/
theorem actualQuartic_raw_cluster_polynomial_modulus (sum : Bool) (a b : CoherentGrid)
    (M : ℕ) (he : a.residues M=b.residues M) :
    |quarticRawProfiniteLimit sum a-quarticRawProfiniteLimit sum b|≤
      2*quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  have ha := quarticRawProfiniteLimit_approx sum a M
  have hb := quarticRawProfiniteLimit_approx sum b M
  rw [he] at ha
  have htri := abs_sub_le (quarticRawProfiniteLimit sum a)
    (quarticRawResidueValue sum M (b.residues M)) (quarticRawProfiniteLimit sum b)
  rw [abs_sub_comm (quarticRawResidueValue sum M (b.residues M)) (quarticRawProfiniteLimit sum b)] at htri
  have h := actualQuartic_cutoff_polynomial_rate M
  calc
    _≤2*(quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) := by linarith
    _=_ := by ring

/-- Polynomial-rate two-sided pointwise approximation to the full genuine
actual raw cluster sets by finite LP residue value sets. -/
theorem actualQuartic_raw_cluster_finite_polynomial_approx (sum : Bool) (M : ℕ) :
    (∀ L∈actualQuarticRawClusterSet sum, ∃ z∈quarticRawFiniteResidueValues sum M,
      |L-z|≤quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) ∧
    (∀ z∈quarticRawFiniteResidueValues sum M, ∃ L∈actualQuarticRawClusterSet sum,
      |z-L|≤quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ)) := by
  obtain ⟨h1,h2⟩ := actualQuartic_raw_cluster_finite_approx sum M
  constructor
  · intro L hL
    obtain ⟨z,hz,hle⟩ := h1 L hL
    exact ⟨z,hz,hle.trans (actualQuartic_cutoff_polynomial_rate M)⟩
  · intro z hz
    obtain ⟨L,hL,hle⟩ := h2 z hz
    exact ⟨L,hL,hle.trans (actualQuartic_cutoff_polynomial_rate M)⟩

theorem actualQuartic_raw_extrema_polynomial_approx (sum : Bool) (M : ℕ) :
    |quarticRawFiniteMin sum M-liminf (actualQuarticRawScaledMeasure sum) atTop|≤
      quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) ∧
    |quarticRawFiniteMax sum M-limsup (actualQuarticRawScaledMeasure sum) atTop|≤
      quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  obtain ⟨hmin,hmax⟩ := (actualQuartic_raw_exact_liminf_limsup sum).1 M
  exact ⟨hmin.trans (actualQuartic_cutoff_polynomial_rate M),hmax.trans (actualQuartic_cutoff_polynomial_rate M)⟩

#print axioms actualQuartic_raw_cluster_polynomial_modulus
#print axioms actualQuartic_raw_cluster_finite_polynomial_approx
#print axioms actualQuartic_raw_extrema_polynomial_approx
end SineResonance
