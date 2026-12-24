/- SPDX-License-Identifier: MIT -/
import PositiveBandTriple
set_option warningAsError true
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SineResonance

theorem bandKernel_mono (a b c x : ℝ) (hbc : b≤c) :
    bandKernel a b x≤bandKernel a c x := by
  unfold bandKernel
  split
  · rw [if_pos ⟨‹a≤|x| ∧ |x|≤b›.1,‹a≤|x| ∧ |x|≤b›.2.trans hbc⟩]
  · split <;> positivity

theorem bandTriple_mono (a b c ξ : ℝ) (ha : 0<a) (hbc : b≤c) :
    bandTriple a b ξ≤bandTriple a c ξ := by
  apply integral_mono (bandTriple_integrable a b ξ ha) (bandTriple_integrable a c ξ ha)
  intro z
  unfold bandTripleIntegrand
  exact mul_le_mul
    (mul_le_mul (bandKernel_mono a b c z.1 hbc) (bandKernel_mono a b c z.2 hbc)
      (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))
    (bandKernel_mono a b c (ξ-z.1-z.2) hbc) (bandKernel_nonneg _ _ _)
    (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))

/-- Positive uniform lower bound on all sufficiently wide bands. -/
theorem bandTriple_eventually_positive (a ξ : ℝ) (ha : 0<a) :
    ∃ c>0, ∀ᶠ b in atTop, c≤bandTriple a b ξ := by
  let B := 2*(|ξ|+a+2)+|ξ|
  have hB : 0<B := by unfold B; positivity
  refine ⟨((2*B)⁻¹)^3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop B] with b hb
  exact (bandTriple_strict_lower a B ξ ha le_rfl).trans (bandTriple_mono a B b ξ ha hb)

#print axioms bandTriple_mono
#print axioms bandTriple_eventually_positive
end SineResonance
