/- SPDX-License-Identifier: MIT -/
import SharpActualTentFixedScale
import AdaptiveActualLocalTest
import ActualPDensityTransfer
import GeneralLpAtomLimit
import SharpPrefixLimitTransferScalar
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere SineGeneralP SineSharpLower

/-- A fixed periodic Lipschitz test gives the matching actual lower
order n^(1-p) for every real 1<p<2. -/
theorem sharpActualSubquadraticLower (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ α c : ℝ, 0<α ∧ α≤1 ∧ 0<c ∧
      ∀ n : ℕ, 2≤n → 40/α≤(n:ℝ) →
      c*(n:ℝ)^(1-p)≤
        (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p)-
          ∑' r : RationalCyclePoint,actualRationalTestMass p (tentRing α) r := by
  obtain ⟨α,c,hα,hα1,hc,h⟩ := sharpActualTentFixedScale p hp hp2
  refine ⟨α,c,hα,hα1,hc,?_⟩
  intro n hn hnlarge
  let ψ := tentRing α
  have hψ : Measurable ψ := by
    apply Continuous.measurable
    apply (LipschitzWith.continuous (K:=1) ?_)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tentRing_lip_one α x y
  have hG : 0≤α/2 := by positivity
  have hb (x : ℝ) : |ψ x|≤α/2 := by
    rw [abs_of_nonneg (tentRing_nonneg _ _)]
    exact tentRing_le α x hα.le
  have hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ) := by
    intro t ht hc'
    have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    exact (cosineTailError_uniform_midpoint n (by omega) t ht
      ((div_le_iff₀ hnR).2 (by linarith))).trans
      (div_le_div_of_nonneg_right (by unfold sharpGroupMidpointConst;linarith) hnR.le)
  let P := (α/2)*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)
  have hDensity (M : ℕ) :
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
        (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)|≤ P/(2*(M:ℝ)+1) := by
    have hh := actual_density_prefix_uniform_n n M hn p hp ψ hψ (α/2) hG hb
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    simpa only [unitLebesgue,mul_assoc,P] using hh
  have hQ := SharpGrouping.sharpUniformPrefixDensityLimit hDensity
  have hV := actual_prefix_weak_limits_tendsto p hp ψ (α/2) hG hb
  simp_rw [prefix_cycle_sum_eq_rational_tsum _ p (by linarith : 0<p) ψ] at hV
  exact h n hn hnlarge hmid _ hQ hV

#print axioms sharpActualSubquadraticLower
end SineSquareTail
