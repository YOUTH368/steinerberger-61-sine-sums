/- SPDX-License-Identifier: MIT -/
import SharpActualSubquadraticRateViaLimits
import SharpProfileMajorantIntegral
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Explicit scalar majorant substitution, leaving only the separately
known midpoint estimate and two prefix limits. -/
theorem sharpActualSubquadraticRate_withMajorant (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x,|ψ x|≤G)
    (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) (W : ℝ)
    (hQ : Tendsto (fun M : ℕ=>(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p))
      atTop (𝓝 ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p))))
    (hV : Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r) atTop (𝓝 W)) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p)-W)≤
      sharpSubquadraticRateConst p*(G+L)*(n:ℝ)^(1-p) := by
  let D := logSinRateConst+2*p
  let K := SharpGrouping.sharpProfileMajorant p D n
  have hD : 0≤D := by unfold D;linarith [logSinRateConst_nonneg]
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hK (t : ℝ) (ht : t≠0) :
      min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t :=
    SharpGrouping.sharpProfile_models_le_majorant hp hD hnR
      (sharpGroupEnvelope_nonneg p t hp) (fun h1=>sharpGroupEnvelope_near p t hp ht h1)
      (fun h1=>sharpGroupEnvelope_far p t hp h1)
  have hKI : Integrable K := SharpGrouping.sharpProfileMajorant_integrable p D n hp hnR
  have hK0 : 0≤∫ t,K t := integral_nonneg fun t=>SharpGrouping.sharpProfileMajorant_nonneg _ _ _ _ hD (by linarith)
  have hKB : (∫ t,K t)≤ sharpProfileConst p*(n:ℝ)^(1-p) := by
    have h := SharpGrouping.sharpProfileMajorant_integral_le p D n hp (by linarith : p≠2) hD hnR
    rw [if_pos hp2] at h
    exact h
  exact sharpActualSubquadraticRate_viaLimits n hn p hp hp2 hmidpoint K hK hKI hK0 hKB ψ hψ hper
    G L hG hL hb hLip W hQ hV

#print axioms sharpActualSubquadraticRate_withMajorant
end SineSquareTail
