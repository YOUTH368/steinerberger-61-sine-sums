/- SPDX-License-Identifier: MIT -/
import MovingRingNormalizedLower
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere
open scoped ENNReal
namespace SineMovingRing
open SineSquareTail SineGeneralP

def finitePowerDensity (n : ℕ) (p x : ℝ) : ℝ :=
  (n:ℝ)*|centeredSine n x-rateLimit x|^p

/-- Genuine actual finite density and rational atomic target measures. -/
def actualFinitePowerMeasure (n : ℕ) (p : ℝ) : Measure ℝ :=
  unitLebesgue.withDensity (fun x=>ENNReal.ofReal (finitePowerDensity n p x))

def actualAtomPowerMeasure (p : ℝ) : Measure ℝ :=
  Measure.sum (fun r : SineSquareTail.RationalCyclePoint =>
    ENNReal.ofReal (actualDenominatorMass p (r.1.den:ℝ)) • Measure.dirac (rationalCycleReal r))

def finitePowerProbability (n : ℕ) (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/actualFiniteMass n p) • actualFinitePowerMeasure n p

def atomPowerProbability (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/actualAtomMass p) • actualAtomPowerMeasure p

theorem finitePowerDensity_nonneg (n : ℕ) (p x : ℝ) : 0≤finitePowerDensity n p x := by
  unfold finitePowerDensity
  positivity

theorem finitePowerDensity_integrable (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    Integrable (finitePowerDensity n p) unitLebesgue :=
  (actualErrorPower_integrable n hn p hp).const_mul _

theorem actualFinitePowerMeasure_univ (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    actualFinitePowerMeasure n p univ=ENNReal.ofReal (actualFiniteMass n p) := by
  rw [actualFinitePowerMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (finitePowerDensity_integrable n hn p hp)
      (Eventually.of_forall (finitePowerDensity_nonneg n p))]
  unfold finitePowerDensity actualFiniteMass actualFiniteTest
  simp only [one_mul,integral_const_mul]

theorem actualAtomPowerMeasure_univ (p : ℝ) (hp : 1<p) :
    actualAtomPowerMeasure p univ=ENNReal.ofReal (actualAtomMass p) := by
  unfold actualAtomPowerMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun r=>by
    unfold actualDenominatorMass
    exact powerMass_nonneg _ _) (actualAtomMass_pos_finite p hp).1]
  unfold actualAtomMass actualAtomTest actualRationalTestMass
  simp only [one_mul]

theorem finitePowerProbability_isProbability (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    IsProbabilityMeasure (finitePowerProbability n p) := by
  have hm := actualFiniteMass_pos p hp n hn
  refine ⟨?_⟩
  unfold finitePowerProbability
  rw [Measure.smul_apply,smul_eq_mul,actualFinitePowerMeasure_univ n hn p hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/actualFiniteMass n p),
    one_div_mul_cancel hm.ne',ENNReal.ofReal_one]

theorem atomPowerProbability_isProbability (p : ℝ) (hp : 1<p) :
    IsProbabilityMeasure (atomPowerProbability p) := by
  have hm := (actualAtomMass_pos_finite p hp).2
  refine ⟨?_⟩
  unfold atomPowerProbability
  rw [Measure.smul_apply,smul_eq_mul,actualAtomPowerMeasure_univ p hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/actualAtomMass p),
    one_div_mul_cancel hm.ne',ENNReal.ofReal_one]

theorem actualFinitePowerMeasure_integral (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂actualFinitePowerMeasure n p)=actualFiniteTest n p ψ := by
  have hf := finitePowerDensity_integrable n hn p hp
  unfold actualFinitePowerMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  simp_rw [ENNReal.toReal_ofReal (finitePowerDensity_nonneg n p _),smul_eq_mul]
  have he (x : ℝ) : finitePowerDensity n p x*ψ x=
      (n:ℝ)*(ψ x*|centeredSine n x-rateLimit x|^p) := by unfold finitePowerDensity; ring
  simp_rw [he]
  rw [integral_const_mul]
  rfl

theorem actualAtomPowerMeasure_integral (p : ℝ) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂actualAtomPowerMeasure p)=actualAtomTest p ψ := by
  unfold actualAtomPowerMeasure
  rw [integral_sum_dirac (fun _=>ENNReal.ofReal_ne_top)]
  have hnonneg (r : SineSquareTail.RationalCyclePoint) : 0≤actualDenominatorMass p (r.1.den:ℝ) := by
    unfold actualDenominatorMass
    exact powerMass_nonneg _ _
  simp_rw [ENNReal.toReal_ofReal (hnonneg _),smul_eq_mul]
  unfold actualAtomTest actualRationalTestMass
  apply tsum_congr
  intro r
  ring

theorem finitePowerProbability_integral (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂finitePowerProbability n p)=normalizedFiniteTest n p ψ := by
  have hm := actualFiniteMass_pos p hp n hn
  unfold finitePowerProbability normalizedFiniteTest
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    actualFinitePowerMeasure_integral n hn p hp ψ]
  ring

theorem atomPowerProbability_integral (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂atomPowerProbability p)=normalizedAtomTest p ψ := by
  have hm := (actualAtomMass_pos_finite p hp).2
  unfold atomPowerProbability normalizedAtomTest
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    actualAtomPowerMeasure_integral p ψ]
  ring

/-- Genuine normalized probability laws satisfy a matching order 1/n lower
bound for admissible periodic bounded-Lipschitz expectation tests. -/
theorem normalizedPowerMeasure_BL_lower (p : ℝ) (hp : 1<p) :
    IsProbabilityMeasure (atomPowerProbability p) ∧
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N, IsProbabilityMeasure (finitePowerProbability n p) ∧
      ∃ ψ : ℝ→ℝ, (∀ x,|ψ x|≤(1/4:ℝ)) ∧
      (∀ x y,|ψ x-ψ y|≤(1/2:ℝ)*|x-y|) ∧ Function.Periodic ψ 1 ∧
      c/(n:ℝ)≤ (∫ x,ψ x ∂finitePowerProbability n p)-
        (∫ x,ψ x ∂atomPowerProbability p) := by
  refine ⟨atomPowerProbability_isProbability p hp,?_⟩
  obtain ⟨c,hc,N,h⟩ := normalizedMovingRing_lower p hp
  refine ⟨c,hc,N+2,?_⟩
  intro n hn
  have hn2 : 2≤n := by omega
  obtain ⟨ψ,hB,hL,hP,hlower⟩ := h n (by omega)
  refine ⟨finitePowerProbability_isProbability n hn2 p hp,ψ,hB,hL,hP,?_⟩
  rw [finitePowerProbability_integral n hn2 p hp ψ,atomPowerProbability_integral p hp ψ]
  exact hlower

#print axioms actualFinitePowerMeasure_univ
#print axioms actualAtomPowerMeasure_univ
#print axioms finitePowerProbability_isProbability
#print axioms atomPowerProbability_isProbability
#print axioms actualFinitePowerMeasure_integral
#print axioms actualAtomPowerMeasure_integral
#print axioms finitePowerProbability_integral
#print axioms atomPowerProbability_integral
#print axioms normalizedPowerMeasure_BL_lower
end SineMovingRing
