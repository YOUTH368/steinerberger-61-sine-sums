/- SPDX-License-Identifier: MIT -/
import GeneralLpAtomLimit
import ActualPUniformLimit
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

/-- Actual normalized p-error weak law for every real p>1 and bounded,
continuous, one-periodic real test function: the limit is the countable
sum of rational-point masses depending only on reduced denominators. -/
theorem actual_general_p_weak_circle (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ)
    (hψ : Continuous ψ) (hper : Function.Periodic ψ 1)
    (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    Tendsto (fun n : ℕ =>
      (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|centeredSine n x-rateLimit x|^p)) atTop
      (𝓝 (∑' r : RationalCyclePoint, actualRationalTestMass p ψ r)) := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),show volume.restrict (Set.Ioc (0:ℝ) 1)=unitLebesgue from rfl]
  apply actual_density_limit_of_prefix_limits p hp ψ hψ.measurable G hG hb
    (L:=fun M => ∑ r∈prefixResonantCenters M (prefixCycleShift M) (prefixCycleShift M+1),
      ψ r*(∫ y, |centeredPrefixProfile M r y|^p))
  · intro M
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),show volume.restrict (Set.Ioc (0:ℝ) 1)=unitLebesgue from rfl]
      using centeredErrorPrefix_cycle_tendsto M p hp ψ hψ hper G hG hb
  · exact actual_prefix_weak_limits_tendsto p hp ψ G hG hb

#print axioms actual_general_p_weak_circle
end SineSquareTail
