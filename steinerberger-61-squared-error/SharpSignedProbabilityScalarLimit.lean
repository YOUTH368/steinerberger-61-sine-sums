/- SPDX-License-Identifier: MIT -/
import SharpSignedProbabilityComparison
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 2000
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower
open SineSquareTail

/-- Error from correcting total mass is negligible on the sharp
n/log n scale. -/
theorem signed_probability_BL_scaled_difference_tendsto_zero (b : ℕ→ℝ)
    (hSb : Summable (fun i=>|b i|)) (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) (hNZ : ∃ i,b i≠0) :
    Tendsto (fun n : ℕ=>blScale n*signedProbabilityBLNorm b n-
      (blScale n*signedBLNorm b n)/signedSquareFiniteMass b n) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := signedOffdiagEnvelope_exists b hSb hLb
  have hC := signedGroupedTotalMass_pos b hSb hNZ
  let K := 4*(∑' i,|b i|)^2
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz0 : Tendsto (fun n : ℕ=>K/Real.log (n:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=K)).div_atTop hlog
  have hz : Tendsto (fun n : ℕ=>(K/Real.log (n:ℝ))/signedSquareFiniteMass b n) atTop (𝓝 0) := by
    simpa only [zero_div,Pi.div_def] using hz0.div (signedSquareFiniteMass_tendsto b hSb) hC.ne'
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖blScale n*signedProbabilityBLNorm b n-(blScale n*signedBLNorm b n)/signedSquareFiniteMass b n‖≤
        (K/Real.log (n:ℝ))/signedSquareFiniteMass b n := by
    filter_upwards [signedSquareFiniteMass_eventually_pos b hSb hNZ,eventually_ge_atTop (2:ℕ)] with n hm hn
    have hs := blScale_pos n hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hlogn : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hBdd := (signedBL_norm_scaled_upper b hSb B hB n hn).1
    have hcomp := (signed_probability_BLNorm_comparison b hSb hNZ n hm hBdd).2
    rw [Real.norm_eq_abs,show blScale n*signedProbabilityBLNorm b n-(blScale n*signedBLNorm b n)/signedSquareFiniteMass b n=
      blScale n*(signedProbabilityBLNorm b n-signedBLNorm b n/signedSquareFiniteMass b n) by ring,
      abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left hcomp hs.le).trans ?_
    unfold signedMassNormalizationRemainder
    have hh := signedSquareFiniteMass_error b hSb n hn
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hm.le) hs.le).trans_eq ?_
    unfold blScale K
    field_simp [hn0.ne',hlogn.ne',hm.ne']
  exact squeeze_zero_norm' hbound hz

theorem signed_probability_BL_norm_exact_limit (b : ℕ→ℝ)
    (hSb : Summable (fun i=>|b i|)) (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) (hNZ : ∃ i,b i≠0) :
    Tendsto (fun n : ℕ=>blScale n*signedProbabilityBLNorm b n) atTop
      (𝓝 (signedBLConstant b/signedGroupedTotalMass b)) := by
  have h1 := (signed_BL_norm_exact_limit b hSb hLb).div (signedSquareFiniteMass_tendsto b hSb)
    (signedGroupedTotalMass_pos b hSb hNZ).ne'
  have h2 := signed_probability_BL_scaled_difference_tendsto_zero b hSb hLb hNZ
  have h := h2.add h1
  convert h using 1
  · funext n
    simp only [Pi.div_apply]
    ring
  · simp

#print axioms signed_probability_BL_scaled_difference_tendsto_zero
#print axioms signed_probability_BL_norm_exact_limit
end SineSharpLower
