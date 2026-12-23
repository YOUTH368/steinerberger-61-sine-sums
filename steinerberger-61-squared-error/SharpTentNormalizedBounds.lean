/- SPDX-License-Identifier: MIT -/
import SharpTentRingTest
set_option warningAsError true
noncomputable section
namespace SineSharpLower

def normalizedTentRing (α x : ℝ) : ℝ := tentRing α x/2

theorem normalizedTentRing_bounds (α : ℝ) (hα : 0≤α) (hα1 : α≤1) :
    (∀ x,|normalizedTentRing α x|≤(1/4:ℝ)) ∧
    (∀ x y,|normalizedTentRing α x-normalizedTentRing α y|≤(1/2:ℝ)*|x-y|) ∧
    Function.Periodic (normalizedTentRing α) 1 := by
  refine ⟨?_,?_,?_⟩
  · intro x
    unfold normalizedTentRing
    rw [abs_div,abs_of_nonneg (tentRing_nonneg _ _),abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    linarith [tentRing_le α x hα]
  · intro x y
    unfold normalizedTentRing
    rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    linarith [tentRing_lip_one α x y]
  · intro x
    unfold normalizedTentRing
    rw [tentRing_periodic α x]

#print axioms normalizedTentRing_bounds
end SineSharpLower
