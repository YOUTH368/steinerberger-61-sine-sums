/- SPDX-License-Identifier: MIT -/
import SharpActualSuperquadraticWeightedMixing
import SharpRationalTargetAggregate
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def sharpSuperquadraticRateConst (p : ℝ) : ℝ :=
  sharpSuperPrefixMixingConst p+
    (p*sharpGroupMidpointConst+3)*sharpProfileConst p*sharpRationalPrefixTargetConst p

theorem sharpSuperquadraticRateConst_nonneg (p : ℝ) (hp : 2<p) : 0≤ sharpSuperquadraticRateConst p := by
  unfold sharpSuperquadraticRateConst
  have hm := sharpSuperPrefixMixingConst_nonneg p hp
  have ht := sharpRationalPrefixTargetConst_nonneg p
  have hc := sharpGroupMidpointConst_ge_two
  have hD : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
  have hp1 : 0<p-1 := by linarith
  unfold sharpProfileConst
  positivity

/-- Actual finite-prefix sharp superquadratic rate, given the separately
verified scalar midpoint and integrable-envelope estimates. -/
theorem sharpSuperActualPrefixRate (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hmidpoint : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ))
    (K : ℝ→ℝ)
    (hK : ∀ t≠0, min ((sharpGroupEnvelope p t)^(p-1)/(n:ℝ)) ((sharpGroupEnvelope p t)^p)≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope p t)^p≤K t)
    (hKI : Integrable K) (hK0 : 0≤∫ t,K t)
    (hKB : (∫ t,K t)≤ sharpProfileConst p*(n:ℝ)⁻¹)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x,|ψ x|≤G)
    (hLip : ∀ x z,|ψ x-ψ z|≤L*|x-z|) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)-
      ∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r)≤
      sharpSuperquadraticRateConst p*(G+L)*(n:ℝ)⁻¹ := by
  let F := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)
  let W := ∑' r : RationalCyclePoint,prefixRationalAtomWeight M p ψ r
  let U := ∑ r∈adaptiveCenters M,sharpPrefixActualGroupTest n M p ψ r
  let C := G*p*sharpGroupMidpointConst+2*G+L
  let T := sharpRationalPrefixTargetConst p
  let E := (n:ℝ)⁻¹
  let J := sharpProfileConst p
  have h1 : |F-U|≤G*sharpSuperPrefixMixingConst p*E := by simpa [div_eq_mul_inv,E] using sharpSuperWeightedPrefixMixing n M hn p hp ψ hψ G hG hb
  have h2 : |U-W|≤(C*(∫ t,K t))*T :=
    sharpRationalPrefixTargetAggregate n M hn hmidpoint p (by linarith) K hK hKI hK0 ψ hψ hper G L hG hL hb hLip
  have hC : 0≤C := by unfold C;have h := sharpGroupMidpointConst_ge_two;positivity
  have hC' : C≤(G+L)*(p*sharpGroupMidpointConst+3) := by
    unfold C
    nlinarith [mul_nonneg hL (mul_nonneg (by linarith : 0≤p) (by linarith [sharpGroupMidpointConst_ge_two] : 0≤ sharpGroupMidpointConst))]
  have hT := sharpRationalPrefixTargetConst_nonneg p
  have hE : 0≤E := by unfold E;positivity
  have hJ : 0≤J := by
    unfold J sharpProfileConst
    have hp1 : 0<p-1 := by linarith
    have hD : 0≤logSinRateConst+2*p := by linarith [logSinRateConst_nonneg]
    positivity
  have hM := sharpSuperPrefixMixingConst_nonneg p hp
  change |F-W|≤_
  rw [show F-W=(F-U)+(U-W) by ring]
  calc
    _ ≤ |F-U|+|U-W| := abs_add_le _ _
    _ ≤ G*sharpSuperPrefixMixingConst p*E+(C*(∫ t,K t))*T := add_le_add h1 h2
    _ ≤ (G+L)*sharpSuperPrefixMixingConst p*E+((G+L)*(p*sharpGroupMidpointConst+3)*(J*E))*T := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) hE)
        (mul_le_mul_of_nonneg_right (mul_le_mul hC' hKB hK0 (by have hc := sharpGroupMidpointConst_ge_two;positivity)) hT)
    _ = _ := by unfold sharpSuperquadraticRateConst T E J;ring

#print axioms sharpSuperActualPrefixRate
end SineSquareTail
