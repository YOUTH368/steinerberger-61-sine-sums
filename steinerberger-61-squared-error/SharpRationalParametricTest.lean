/- SPDX-License-Identifier: MIT -/
import SharpRationalWeightedIntegrable
import SharpRationalParametricIntegral
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem sharpRationalWeightedProfile_test_discrepancy (n : ℕ) (hn : 2≤n)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (M : Finset ℕ) (w : ℕ→ℝ) (q : ℕ) (hq : 0<q) (hM : ∀ a∈M,0<a)
    (hw : ∀ a∈M,0≤w a) (p : ℝ) (hp : 1<p) (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (hKI : Integrable K)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G L : ℝ) (hG : 0≤G) (hL : 0≤L)
    (hb : ∀ x,|ψ x|≤G) (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) (r : ℝ) :
    abs ((∫ y,ψ (r+y/(n:ℝ))*|sharpRationalLift n M w q y|^p)-
        ψ r*(∫ y,|sharpRationalLimit M w q y|^p))≤
      (G*p*sharpGroupMidpointConst+2*G+L)*(sharpRationalMass M w q)^p/(q:ℝ)*
        (∫ t,K t) := by
  rw [←integral_const_mul]
  obtain ⟨hF,hG'⟩ := sharpRationalProfiles_weighted_integrable n hn hmidpoint M w q hq hM hw p hp ψ hψ G hG hb r
  rw [←integral_sub hF hG']
  exact abs_integral_le_integral_abs.trans
    (sharpRationalWeightedProfile_integral n hn hmidpoint M w q hq hM hw p hp K hK hKI ψ hψ G L hG hL hb hLip r)

#print axioms sharpRationalWeightedProfile_test_discrepancy
end SineSquareTail
