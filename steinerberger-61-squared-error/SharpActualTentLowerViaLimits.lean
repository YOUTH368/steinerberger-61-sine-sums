/- SPDX-License-Identifier: MIT -/
import SharpActualTentPrefixLower
import SharpProfileMajorantIntegral
import SharpPrefixLimitTransferScalar
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

/-- Signed all-frequency tent lower estimate. Independent scalar majorant
is completely discharged; only the previously known midpoint and two
prefix convergence interfaces remain. -/
theorem sharpActualTentLower_viaLimits (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 1<p) (hp2 : p<2) (α : ℝ) (hα : 0<α) (hα1 : α≤1)
    (hnlarge : 40/α≤(n:ℝ))
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (W : ℝ)
    (hQ : Tendsto (fun M : ℕ=>(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredErrorPrefix n M x|^p))
      atTop (𝓝 ((n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p))))
    (hV : Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p (tentRing α) r) atTop (𝓝 W)) :
    (tentRingLowerConstant p*α^(2-p)-sharpTentErrorConst p*α)*(n:ℝ)^(1-p)≤
      (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p)-W := by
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
  apply ge_of_tendsto (hQ.sub hV)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  exact sharpActualTentPrefixLower n M hn (by omega) p hp hp2 α hα hα1 hnlarge hmidpoint K hK hKI hK0 hKB

#print axioms sharpActualTentLower_viaLimits
end SineSquareTail
