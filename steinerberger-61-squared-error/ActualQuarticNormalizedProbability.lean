/- SPDX-License-Identifier: MIT -/
import ActualQuarticNormalizedCutoff
import QuarticCanonicalAtomBridge
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology Interval BigOperators
namespace SineSquareTail
open SineMovingRing SineGeneralP SineResonance Stein61 Stein61Rate Stein61Fourier
theorem quarticActualDensity_eq_actualFiniteTest (n : ℕ) (ψ : ℝ→ℝ) :
    actualQuarticDensityTest n ψ=actualFiniteTest n 4 ψ := by
  rw [actualFiniteTest_interval]
  unfold actualQuarticDensityTest
  simp only [Real.rpow_ofNat]
theorem quarticNormalized_eq_actualProbability (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) :
    quarticNormalizedScaled n ψ =
      (n:ℝ)*((∫ x,ψ x ∂finitePowerProbability n 4)-(∫ x,ψ x ∂atomPowerProbability 4)) := by
  rw [finitePowerProbability_integral n hn 4 (by norm_num),atomPowerProbability_integral 4 (by norm_num)]
  unfold quarticNormalizedScaled normalizedFiniteTest normalizedAtomTest actualFiniteMass actualAtomMass
  simp only [quarticActualDensity_eq_actualFiniteTest]
  rfl

theorem quarticCanonicalNormalizedPrefix_eq (n M : ℕ) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1) (hl : ∀x y,|ψ x-ψ y|≤|x-y|) :
    quarticNormalizedPrefixScaled n M ψ =
      (n:ℝ)*(
        ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|finiteModeTail (sharpPositivePrefix M) sharpFourierWeight n x|^(4:ℝ)))/
        ((n:ℝ)*(∫ x in (0:ℝ)..1,|finiteModeTail (sharpPositivePrefix M) sharpFourierWeight n x|^(4:ℝ))) -
        (∑ r∈rationalGrid (2*Nat.factorial M),gridAtomMass (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 4 r*ψ r)/
        (∑ r∈rationalGrid (2*Nat.factorial M),gridAtomMass (sharpPositivePrefix M) sharpFourierWeight (2*Nat.factorial M) 4 r)) := by
  unfold quarticNormalizedPrefixScaled
  rw [canonicalQuarticPrefix_atom_eq M ψ hc hper hb hl,
    canonicalQuarticPrefix_atom_eq M quarticOne quarticOne_cont quarticOne_per quarticOne_bound quarticOne_lip]
  simp only [quarticOne,mul_one,actualQuarticPrefixDensityTest,one_mul, canonicalQuarticPrefix_tail,abs_neg,Real.rpow_ofNat]
#print axioms quarticNormalized_eq_actualProbability
#print axioms quarticCanonicalNormalizedPrefix_eq
end SineSquareTail
