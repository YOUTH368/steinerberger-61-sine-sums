/- SPDX-License-Identifier: MIT -/
import SharpActualSuperquadraticRateDensityBound
import SharpSuperMidpointNarrow
import ActualPDensityTransfer
import GeneralLpAtomLimit
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere SineGeneralP

/-- Closed actual sharp upper rate for p>2. All three interface
premises are discharged using previously verified source theorems. -/
theorem sharpActualSuperquadraticRate (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x,|ψ x|≤G)
    (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
      ∑' r : RationalCyclePoint,actualRationalTestMass p ψ r)≤
      sharpSuperquadraticRateConst p*(G+L)*(n:ℝ)⁻¹ := by
  have hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ) := by
    intro t ht hc
    have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    exact (SuperquadraticMidpointActual.cosineTailError_uniform_midpoint n (by omega) t ht
      ((div_le_iff₀ hnR).2 (by linarith))).trans
      (div_le_div_of_nonneg_right (by unfold sharpGroupMidpointConst;linarith) hnR.le)
  let P := G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)
  have hDensity (M : ℕ) :
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
        (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)|≤ P/(2*(M:ℝ)+1) := by
    have h := actual_density_prefix_uniform_n n M hn p (by linarith) ψ hψ G hG hb
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    simpa only [unitLebesgue,mul_assoc,P] using h
  have hV := actual_prefix_weak_limits_tendsto p (by linarith) ψ G hG hb
  simp_rw [prefix_cycle_sum_eq_rational_tsum _ p (by linarith : 0<p) ψ] at hV
  exact sharpActualSuperquadraticRate_densityBound n hn p hp hmid ψ hψ hper G L hG hL hb hLip
    _ P hDensity hV

#print axioms sharpActualSuperquadraticRate
end SineSquareTail
