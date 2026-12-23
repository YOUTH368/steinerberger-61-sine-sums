/- SPDX-License-Identifier: MIT -/
import SharpActualSubquadraticRateWithMajorant
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Density-transfer premise in its exact existing 1/(2M+1) bound form.
It disappears completely from the final all-frequency rate. -/
theorem sharpActualSubquadraticRate_densityBound (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x,|ψ x|≤G)
    (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) (W P : ℝ)
    (hDensity : ∀ M : ℕ,
      |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-
        (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)|≤P/(2*(M:ℝ)+1))
    (hV : Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r) atTop (𝓝 W)) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-W)≤
      sharpSubquadraticRateConst p*(G+L)*(n:ℝ)^(1-p) := by
  exact sharpActualSubquadraticRate_withMajorant n hn p hp hp2 hmidpoint ψ hψ hper
    G L hG hL hb hLip W (SharpGrouping.sharpUniformPrefixDensityLimit hDensity) hV

#print axioms sharpActualSubquadraticRate_densityBound
end SineSquareTail
