/- SPDX-License-Identifier: MIT -/
import QuarticCutoffPolynomialRate
import ActualQuarticNormalizedCutoff
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Uniform cutoff tail has an explicit finite polynomial-rate bound:
epsilon_M <= C/(M+1)^(1/4), for all M>=0. No analytic assumptions. -/
theorem quartic_cutoff_polynomial_of_majorant (D : QuartetIndex→ℝ) (C : ℝ)
    (hC : 0≤C) (hD0 : ∀z,0≤D z)
    (hD : ∀z,D z≤C*quartetGrowthProduct z) (M : ℕ) :
    quarticMajorantTail D M≤
      (C*(∑' z,quartetPowerEnvelope z))/((M:ℝ)+1)^(1/4:ℝ) := by
  let W := ((M:ℝ)+1)^(1/4:ℝ)
  have hW : 0<W := by unfold W; positivity
  let f (z:QuartetIndex) := if z∈quartetBox M then 0 else quarticActualCoeff z*D z
  let g (z:QuartetIndex) := (C/W)*quartetPowerEnvelope z
  have hg : Summable g := quartetPowerEnvelope_summable.mul_left _
  have hf0 (z:QuartetIndex) : 0≤f z := by
    unfold f
    by_cases hz : z∈quartetBox M
    · simp [hz]
    · rw [if_neg hz]
      exact mul_nonneg (quarticActualCoeff_nonneg z) (hD0 z)
  have hfg (z:QuartetIndex) : f z≤g z := by
    unfold f g
    by_cases hz : z∈quartetBox M
    · rw [if_pos hz]
      exact mul_nonneg (div_nonneg hC hW.le) (quartetPowerEnvelope_nonneg z)
    · rw [if_neg hz]
      have hc : 0≤quarticActualCoeff z := by rw [quarticActualCoeff_eq_quartetCoeff]; exact quartetCoeff_nonneg z
      have hA := hD z
      have hP : 0≤quartetGrowthProduct z := prod_nonneg (fun i _=>by linarith [quartetGrowth_one_le z i])
      have hQ : W≤quartetQuarterProduct z := quartetOutside_weight_le_quarter z M hz
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hW).2
      calc
        quarticActualCoeff z*D z*W
          ≤ (quarticActualCoeff z*(C*quartetGrowthProduct z))*W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hc) hW.le
        _≤(quarticActualCoeff z*(C*quartetGrowthProduct z))*quartetQuarterProduct z :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hc (mul_nonneg hC hP))
        _=C*quartetPowerEnvelope z := by
          rw [←quartetGrowth_quarter_coeff_eq z]
          ring
  have hf := hg.of_nonneg_of_le hf0 hfg
  change (∑' z,f z)≤_
  calc
    _≤∑' z,g z := hf.tsum_le_tsum hfg hg
    _=(C*(∑' z,quartetPowerEnvelope z))/W := by
      unfold g
      rw [tsum_mul_left]
      ring


theorem quarticAtomMajorant_nonneg (z : QuartetIndex) : 0≤quarticAtomMajorant z := by
  unfold quarticAtomMajorant
  exact mul_nonneg quartetLimitConst_nonneg (le_min (by positivity) (by positivity))

theorem quarticAtomMajorant_le_growthProduct (z : QuartetIndex) :
    quarticAtomMajorant z≤quartetLimitConst*quartetGrowthProduct z := by
  unfold quarticAtomMajorant
  exact mul_le_mul_of_nonneg_left (quartetMin_le_growthProduct z) quartetLimitConst_nonneg

def quarticAtomCutoffPolynomialConst : ℝ :=
  quartetLimitConst*(∑' z,quartetPowerEnvelope z)

theorem quarticAtomCutoffPolynomialConst_nonneg : 0≤quarticAtomCutoffPolynomialConst :=
  mul_nonneg quartetLimitConst_nonneg (tsum_nonneg quartetPowerEnvelope_nonneg)

theorem actualQuartic_atom_cutoff_polynomial_rate (M : ℕ) :
    quarticMajorantTail quarticAtomMajorant M≤
      quarticAtomCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) :=
  quartic_cutoff_polynomial_of_majorant quarticAtomMajorant quartetLimitConst
    quartetLimitConst_nonneg quarticAtomMajorant_nonneg quarticAtomMajorant_le_growthProduct M

def quarticNormalizedBasePolynomialConst : ℝ :=
  quarticCutoffPolynomialConst+quarticAtomCutoffPolynomialConst

theorem quarticNormalizedBasePolynomialConst_nonneg : 0≤quarticNormalizedBasePolynomialConst :=
  add_nonneg quarticCutoffPolynomialConst_nonneg quarticAtomCutoffPolynomialConst_nonneg

/-- The actual normalization cutoff tail (including raw discrepancy and
atomic normalization mass terms) has the same inverse-quarter rate. -/
theorem actualQuartic_H_polynomial_rate (M : ℕ) :
    quarticH M≤quarticNormalizedBasePolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  unfold quarticH quarticNormalizedBasePolynomialConst
  rw [add_div]
  exact add_le_add (actualQuartic_cutoff_polynomial_rate M)
    (actualQuartic_atom_cutoff_polynomial_rate M)

#print axioms quartic_cutoff_polynomial_of_majorant
#print axioms actualQuartic_atom_cutoff_polynomial_rate
#print axioms actualQuartic_H_polynomial_rate
end SineSquareTail
