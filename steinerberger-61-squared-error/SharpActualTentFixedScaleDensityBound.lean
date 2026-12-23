/- SPDX-License-Identifier: MIT -/
import SharpActualTentFixedScale
import SharpPrefixLimitTransferScalar
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

/-- Matching sharp lower interface with the known exact finite-prefix
density-transfer bound as premise; its cutoff term vanishes in the
final all-frequency inequality. -/
theorem sharpActualTentFixedScale_densityBound (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ α c : ℝ, 0<α ∧ α≤1 ∧ 0<c ∧
      (∀ (n : ℕ),2≤n → 40/α≤(n:ℝ) →
      (∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
        |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ)) →
      ∀ W P : ℝ,
      (∀ M : ℕ,
        |(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p)-
          (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredErrorPrefix n M x|^p)|≤P/(2*(M:ℝ)+1)) →
      Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p (tentRing α) r) atTop (𝓝 W) →
      c*(n:ℝ)^(1-p)≤(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p)-W) := by
  obtain ⟨α,c,hα,hα1,hc,h⟩ := sharpActualTentFixedScale p hp hp2
  refine ⟨α,c,hα,hα1,hc,?_⟩
  intro n hn hnlarge hmid W P hDensity hV
  exact h n hn hnlarge hmid W (SharpGrouping.sharpUniformPrefixDensityLimit hDensity) hV

#print axioms sharpActualTentFixedScale_densityBound
end SineSquareTail
