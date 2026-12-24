/- SPDX-License-Identifier: MIT -/
import SharpSuperActualPrefixRate
import SharpPrefixLimitTransferScalar
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Actual all-frequency centered sine sharp superquadratic weak-test bound
when the known finite-prefix limits and scalar interfaces are supplied.
No artificial Fourier cutoff or 1/M error remains. -/
theorem sharpActualSuperquadraticRate_viaLimits (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 2<p)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (hKI : Integrable K) (hK0 : 0≤∫ t,K t)
    (hKB : (∫ t,K t)≤ sharpProfileConst p*(n:ℝ)⁻¹)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x,|ψ x|≤G)
    (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) (W : ℝ)
    (hQ : Tendsto (fun M : ℕ=>(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p))
      atTop (𝓝 ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p))))
    (hV : Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r) atTop (𝓝 W)) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-W)≤
      sharpSuperquadraticRateConst p*(G+L)*(n:ℝ)⁻¹ := by
  exact SharpGrouping.sharpUniformPrefixLimit hQ hV
    (fun M=>sharpSuperActualPrefixRate n M hn p hp hmidpoint K hK hKI hK0 hKB ψ hψ hper G L hG hL hb hLip)

#print axioms sharpActualSuperquadraticRate_viaLimits
end SineSquareTail
