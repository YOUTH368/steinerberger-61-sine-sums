/- SPDX-License-Identifier: MIT -/
import SharpBLNormBase
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

/-- For one-periodic tests, the usual Lipschitz condition on ℝ is
equivalent to the Lipschitz condition for the circle distance. -/
theorem periodic_lipschitz_circleGap_iff (ψ : ℝ→ℝ) (L : NNReal)
    (hp : Function.Periodic ψ 1) :
    LipschitzWith L ψ ↔ ∀ x y, |ψ x-ψ y|≤(L:ℝ)*circleGap (x-y) := by
  constructor
  · intro h x y
    obtain ⟨k,hk⟩ := circleGap_nearest_int (x-y)
    have hper : ψ (y+(k:ℝ))=ψ y := by
      simpa only [mul_one] using (hp.int_mul k) y
    have hh := h.dist_le_mul x (y+(k:ℝ))
    rw [Real.dist_eq,Real.dist_eq,hper,show x-(y+(k:ℝ))=x-y-(k:ℝ) by ring,← hk] at hh
    exact hh
  · intro h
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    refine (h x y).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using circleGap_le_dist_int (x-y) 0

#print axioms periodic_lipschitz_circleGap_iff
end SineSharpLower
