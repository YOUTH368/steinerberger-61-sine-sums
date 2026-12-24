/- SPDX-License-Identifier: MIT -/
import MovingRingActualProbabilityMeasures
import SharpActualTentLowerViaLimits
import SharpActualSubquadraticRateWithMajorant
import SharpSuperMidpointNarrow
import ActualPDensityTransfer
import GeneralLpAtomLimit
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SineMovingRing
open SineSquareTail Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere SineGeneralP SineSharpLower

theorem sharpSubquadratic_midpoint (n : ℕ) (hn : 2≤n) :
    ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 →
      |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t| ≤ sharpGroupMidpointConst/(n:ℝ) := by
  intro t ht hc
  have hnR : 0<(n:ℝ) := by positivity
  exact (SuperquadraticMidpointActual.cosineTailError_uniform_midpoint n (by omega) t ht
    ((div_le_iff₀ hnR).2 (by linarith))).trans
    (div_le_div_of_nonneg_right (by unfold sharpGroupMidpointConst;linarith) hnR.le)

theorem sharpSubquadratic_density_prefix_limit (n : ℕ) (hn : 2≤n)
    (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    Tendsto (fun M : ℕ=>(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p))
      atTop (𝓝 ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredSine n x-rateLimit x|^p))) := by
  apply SharpGrouping.sharpUniformPrefixDensityLimit (P:=G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1))
  intro M
  have h := actual_density_prefix_uniform_n n M hn p hp ψ hψ G hG hb
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  simpa only [unitLebesgue,mul_assoc] using h

theorem sharpSubquadratic_atom_prefix_limit (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    Tendsto (fun M : ℕ=>∑' r : SineSquareTail.RationalCyclePoint,prefixRationalAtomWeight M p ψ r)
      atTop (𝓝 (actualAtomTest p ψ)) := by
  have hV := actual_prefix_weak_limits_tendsto p hp ψ G hG hb
  simp_rw [prefix_cycle_sum_eq_rational_tsum _ p (by linarith : 0<p) ψ] at hV
  exact hV

/-- The published sharp subquadratic raw estimate on the actual functionals,
reusing only the independently established narrow scalar midpoint. -/
theorem actualSubquadratic_raw_upper (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀x,|ψ x|≤G)
    (hLip : ∀x y,|ψ x-ψ y|≤L*|x-y|) :
    |actualFiniteTest n p ψ-actualAtomTest p ψ| ≤ sharpSubquadraticRateConst p*(G+L)*(n:ℝ)^(1-p) := by
  rw [actualFiniteTest_interval]
  exact sharpActualSubquadraticRate_withMajorant n hn p hp hp2 (sharpSubquadratic_midpoint n hn)
    ψ hψ hper G L hG hL hb hLip _ (sharpSubquadratic_density_prefix_limit n hn p hp ψ hψ G hG hb)
    (sharpSubquadratic_atom_prefix_limit p hp ψ G hG hb)

/-- Strengthen the existing fixed-scale subquadratic lower endpoint to
expose every admissible ring scale and its quantitative constant. This
allows choosing the ring after accounting for normalization error. -/
theorem actualSubquadratic_fixed_scale_raw_lower (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (α : ℝ) (hα : 0<α) (hα1 : α≤1) (n : ℕ) (hn : 2≤n)
    (hnlarge : 40/α≤(n:ℝ)) :
    (tentRingLowerConstant p*α^(2-p)-sharpTentErrorConst p*α)*(n:ℝ)^(1-p)≤
      actualFiniteTest n p (movingRing α)-actualAtomTest p (movingRing α) := by
  let ψ := movingRing α
  have hψ : Measurable ψ := movingRing_measurable α
  have hG : 0≤α/2 := by positivity
  have hb (x : ℝ) : |ψ x|≤α/2 := by
    rw [abs_of_nonneg (movingRing_nonneg _ _)]
    exact movingRing_le α x hα.le
  rw [actualFiniteTest_interval]
  exact sharpActualTentLower_viaLimits n hn p hp hp2 α hα hα1 hnlarge
    (sharpSubquadratic_midpoint n hn) _
    (sharpSubquadratic_density_prefix_limit n hn p hp ψ hψ (α/2) hG hb)
    (sharpSubquadratic_atom_prefix_limit p hp ψ (α/2) hG hb)

#print axioms actualSubquadratic_raw_upper
#print axioms actualSubquadratic_fixed_scale_raw_lower
end SineMovingRing
