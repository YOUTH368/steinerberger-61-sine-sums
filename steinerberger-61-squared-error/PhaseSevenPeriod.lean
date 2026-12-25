/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticPhaseSeven
set_option warningAsError true
noncomputable section
namespace SineResonance
open NormalizedQuarticGap

/-- The sevenfold quotient is invariant under an integer multiple of pi,
including the Lean zero-denominator convention. -/
theorem phaseSeven_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    phaseSeven (x+(n:ℝ)*Real.pi)=phaseSeven x := by
  unfold phaseSeven
  rw [show 7*(x+(n:ℝ)*Real.pi)=7*x+((7*n:ℕ):ℝ)*Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi,Real.sin_add_nat_mul_pi,pow_mul,
    show (-1:ℝ)^7= -1 by norm_num]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

#print axioms phaseSeven_add_nat_mul_pi
end SineResonance
