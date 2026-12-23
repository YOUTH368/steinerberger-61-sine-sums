/- SPDX-License-Identifier: MIT -/
import SharpActualTentLowerViaLimits
import SharpTentScaleChoice
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

/-- A fixed positive test scale depending only on p gives a positive
all-frequency lower-rate constant. Conditional only on the known
midpoint and prefix limits, as for the upper-rate interface. -/
theorem sharpActualTentFixedScale (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    ∃ α c : ℝ, 0<α ∧ α≤1 ∧ 0<c ∧
      (∀ (n : ℕ),2≤n → 40/α≤(n:ℝ) →
      (∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
        |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤ sharpGroupMidpointConst/(n:ℝ)) →
      ∀ W : ℝ,
      Tendsto (fun M : ℕ=>(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredErrorPrefix n M x|^p))
        atTop (𝓝 ((n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p))) →
      Tendsto (fun M : ℕ=>∑' r : RationalCyclePoint,prefixRationalAtomWeight M p (tentRing α) r) atTop (𝓝 W) →
      c*(n:ℝ)^(1-p)≤(n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*|centeredSine n x-rateLimit x|^p)-W) := by
  obtain ⟨α,hα,hα1,hc⟩ := SharpGrouping.tentScale_exists p (tentRingLowerConstant p) (sharpTentErrorConst p)
    hp hp2 (tentRingLowerConstant_pos p) (sharpTentErrorConst_nonneg p hp)
  refine ⟨α,tentRingLowerConstant p*α^(2-p)-sharpTentErrorConst p*α,hα,hα1,hc,?_⟩
  intro n hn hnlarge hmid W hQ hV
  exact sharpActualTentLower_viaLimits n hn p hp hp2 α hα hα1 hnlarge hmid W hQ hV

#print axioms sharpActualTentFixedScale
end SineSquareTail
