/- SPDX-License-Identifier: MIT -/
import SharpActualTentFixedScaleDensityBound
import SharpTentNormalizedBounds
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

/-- Fixed bounded-Lipschitz unit-ball test, with the three previously established
analytic interface premises. The limiting mass is scaled by homogeneity. -/
theorem sharpActualTentNormalizedConditional (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ α c : ℝ, 0<α ∧ α≤1 ∧ 0<c ∧
      Measurable (normalizedTentRing α) ∧ Function.Periodic (normalizedTentRing α) 1 ∧
      (∀ x, |normalizedTentRing α x|≤(1/4:ℝ)) ∧
      (∀ x y, |normalizedTentRing α x-normalizedTentRing α y|≤(1/2:ℝ)*|x-y|) ∧
      (∀ (n : ℕ),2≤n → 40/α≤(n:ℝ) →
      (∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
        |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ)) →
      ∀ W P : ℝ,
      (∀ M : ℕ,
        |(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p)-
          (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredErrorPrefix n M x|^p)|≤P/(2*(M:ℝ)+1)) →
      Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p (tentRing α) r) atTop (𝓝 W) →
      c*(n:ℝ)^(1-p)≤(n:ℝ)*(∫ x in (0:ℝ)..1,normalizedTentRing α x*|centeredSine n x-rateLimit x|^p)-W/2) := by
  obtain ⟨α,c,hα,hα1,hc,h⟩ := sharpActualTentFixedScale_densityBound p hp hp2
  obtain ⟨hb,hLip,hper⟩ := normalizedTentRing_bounds α hα.le hα1
  have hψ : Measurable (normalizedTentRing α) := by
    apply Continuous.measurable
    apply LipschitzWith.continuous (K:=1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    exact (hLip x y).trans (by linarith [abs_nonneg (x-y)])
  refine ⟨α,c/2,hα,hα1,by positivity,hψ,hper,hb,hLip,?_⟩
  intro n hn hnlarge hmid W P hD hV
  have h' := h n hn hnlarge hmid W P hD hV
  have hI : (n:ℝ)*(∫ x in (0:ℝ)..1,normalizedTentRing α x*|centeredSine n x-rateLimit x|^p)=
      (1/2)*(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p) := by
    unfold normalizedTentRing
    simp_rw [show ∀ x, tentRing α x/2*|centeredSine n x-rateLimit x|^p=
      (1/2)*(tentRing α x*|centeredSine n x-rateLimit x|^p) by intro x;ring]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [hI]
  linarith
#print axioms sharpActualTentNormalizedConditional
end SineSquareTail
