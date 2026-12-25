/- SPDX-License-Identifier: MIT -/
import UniformCubeBLower
import NormalizedQuarticTruncatedCorrection
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox
theorem truncatedBTerm_uniform_lower (M q k:ℕ) (hq:0<q) (W J:ℝ) (hW:0≤W) (hJ:0≤J)
    (hWq:W≤qWeightMass q) (hdiv:¬q∣k+1)
    (hC:J≤∫y,finiteResProfile (prefixModes (M/q)) (fullResWeight q) y^3*Real.cos
      (2*Real.pi*((((k+1):ℕ):ℝ)/(q:ℝ))*y)) :
    (W^3/(q:ℝ)*J)*((14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))≤truncatedBTerm M q k := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hpow : W^3≤(qWeightMass q)^3 := pow_le_pow_left₀ hW hWq 3
  have hWq0 := hW.trans hWq
  have hWq3 : 0≤(qWeightMass q)^3/(q:ℝ) := div_nonneg (pow_nonneg hWq0 _) hqR.le
  have hWJ : 0≤W^3/(q:ℝ)*J := mul_nonneg (div_nonneg (pow_nonneg hW _) hqR.le) hJ
  unfold truncatedBTerm
  rw [if_neg hdiv,truncatedCubicCoefficient_eq_scaled M q (k+1) hq]
  have hp : W^3/(q:ℝ)*J≤(qWeightMass q)^3/(q:ℝ)*
      (∫ y,finiteResProfile (prefixModes (M/q)) (fullResWeight q) y^3*Real.cos (2*Real.pi*((((k+1):ℕ):ℝ)/(q:ℝ))*y)) :=
    mul_le_mul (div_le_div_of_nonneg_right hpow hqR.le) hC hJ hWq3
  rw [mul_comm _ ((14/11:ℝ)/(4*((k+1:ℕ):ℝ)^2-1))]
  exact mul_le_mul (qWeight_one_mode_lower k) hp hWJ (qWeight_nonneg 1 k (by decide))

#print axioms truncatedBTerm_uniform_lower
end NormalizedQuarticGap
