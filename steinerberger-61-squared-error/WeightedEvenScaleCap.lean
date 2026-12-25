/- SPDX-License-Identifier: MIT -/
import WeightedEvenScale
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace NormalizedQuarticGap

/-- Uniform numerical consequence of the scaling identity for any even
real function, with rational bounds only. -/
theorem weightedEvenScale_cap (g : ℝ → ℝ) (hg : ∀ y,g (-y)=g y)
    (p : ℝ) (hp : (157/50:ℝ) ≤ p)
    (hJ : (∫ x in Ioi (0:ℝ),x*g (x/(2*p))) ≤
      3/4+(3/5:ℝ)^4/2+(3/2)*(4/5)^4+2) :
    (∫ y, |y| * g y) ≤ 1/5 := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2*p := by linarith
  have hp2 : (157/50:ℝ)^2 ≤ p^2 :=
    pow_le_pow_left₀ (by norm_num) hp 2
  rw [weightedEvenScale g hg (2*p) ha, ←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (2*p)^2)).2
  rw [mul_pow]
  linarith
#print axioms weightedEvenScale_cap
end NormalizedQuarticGap
