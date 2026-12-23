/- SPDX-License-Identifier: MIT -/
import SharpProbabilityBLComparison
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail

/-- On the n/log n scale, correcting total mass incurs vanishing BL
error because the actual centered L² mass has O(1/n) discrepancy. -/
theorem probability_BL_scaled_difference_tendsto_zero :
    Tendsto (fun n : ℕ=>blScale n*actualProbabilityBLNorm n-
      (blScale n*actualBLNorm n)/actualSquareMass n) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := blOffdiagEnvelope_exists
  have hC := centeredSquareConstant_pos_actual
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogπ := hlog.const_mul_atTop (show 0<Real.pi^2 by positivity)
  have hz0 : Tendsto (fun n : ℕ=>2/(Real.pi^2*Real.log (n:ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(2:ℝ))).div_atTop hlogπ
  have hz : Tendsto (fun n : ℕ=>(2/(Real.pi^2*Real.log (n:ℝ)))/actualSquareMass n) atTop (𝓝 0) := by
    simpa only [zero_div,Pi.div_def] using hz0.div actualSquareMass_tendsto hC.ne'
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖blScale n*actualProbabilityBLNorm n-(blScale n*actualBLNorm n)/actualSquareMass n‖≤
        (2/(Real.pi^2*Real.log (n:ℝ)))/actualSquareMass n := by
    filter_upwards [actualSquareMass_eventually_pos,eventually_ge_atTop (2:ℕ)] with n hm hn
    have hs := blScale_pos n hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hlogn : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hBdd := (actualBLNorm_scaled_upper B hB n hn).1
    have hcomp := (probability_BLNorm_comparison n hm hBdd).2
    rw [Real.norm_eq_abs,show blScale n*actualProbabilityBLNorm n-(blScale n*actualBLNorm n)/actualSquareMass n=
      blScale n*(actualProbabilityBLNorm n-actualBLNorm n/actualSquareMass n) by ring,
      abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left hcomp hs.le).trans ?_
    unfold massNormalizationRemainder
    have hh := actualSquareMass_finite_error n (by omega)
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hm.le) hs.le).trans_eq ?_
    unfold blScale
    field_simp
  exact squeeze_zero_norm' hbound hz

/-- Exact BL asymptotic for the actual probability-normalized squared
error law versus its normalized rational atomic limit. The constant
is the original BL constant divided by the exact total mass C₂. -/
theorem actual_probability_BL_norm_exact_limit_closed :
    Tendsto (fun n : ℕ=>((n:ℝ)/Real.log (n:ℝ))*actualProbabilityBLNorm n) atTop
      (𝓝 (((6-8*Real.log 2)/Real.pi^4)/centeredSquareConstant)) := by
  have h1 := actual_BL_norm_exact_limit_closed.div actualSquareMass_tendsto centeredSquareConstant_pos_actual.ne'
  have h2 := probability_BL_scaled_difference_tendsto_zero
  have h := h2.add h1
  convert h using 1
  · funext n
    unfold blScale
    simp only [Pi.div_apply]
    ring
  · simp

#print axioms probability_BL_scaled_difference_tendsto_zero
#print axioms actual_probability_BL_norm_exact_limit_closed
end SineSharpLower
