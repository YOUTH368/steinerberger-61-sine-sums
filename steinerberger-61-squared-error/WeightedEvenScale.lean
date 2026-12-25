/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace NormalizedQuarticGap

/-- Scalar absolute first-moment scaling for any even function on the real line.
The equality is valid for the Bochner integral, including the nonintegrable case. -/
theorem weightedEvenScale (g : ℝ → ℝ) (hg : ∀ y,g (-y)=g y)
    (a : ℝ) (ha : 0<a) :
    (∫ y, |y| * g y) = (∫ x in Ioi (0:ℝ), x * g (x/a)) * (2/a^2) := by
  let f := fun x:ℝ=>x*g (x/a)
  have hE : (fun y : ℝ=>|y| * g y)=fun y=>a⁻¹*f (a*|y|) := by
    funext y
    have hgy : g |y| = g y := by
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]
      · rw [abs_of_neg (lt_of_not_ge hy),hg]
    unfold f
    rw [show a*|y|/a=|y| by field_simp [ha.ne'], hgy]
    field_simp [ha.ne']
  rw [hE,integral_const_mul]
  change a⁻¹ * (∫ y,(fun x=>f (a*x)) |y|) = _
  rw [@integral_comp_abs (fun x=>f (a*x)), integral_comp_mul_left_Ioi _ _ ha]
  simp only [mul_zero,smul_eq_mul]
  change a⁻¹*(2*(a⁻¹*(∫ x in Ioi (0:ℝ), f x)))=(∫ x in Ioi (0:ℝ),f x)*(2/a^2)
  field_simp [ha.ne']
#print axioms weightedEvenScale
end NormalizedQuarticGap
