/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open MeasureTheory Set
namespace NormalizedQuarticGap

/-- Exact weighted positive-half integral rescaling for an arbitrary even
function. No regularity assumptions are needed for the Bochner integral
change of variables (both sides vanish in the nonintegrable case). -/
theorem weightedFourth_even_scale (F : ℝ→ℝ) (hEven : ∀ y,F (-y)=F y)
    (a b : ℝ) (ha:0<a) (hb:0<b) :
    (∫ y:ℝ,|y| *F y^4) =
      (2/(a^2*b^4))*(∫ x in Ioi (0:ℝ),x*|b*F (x/a)|^4) := by
  let G := fun x:ℝ=>x*|b*F (x/a)|^4
  have he : (fun y:ℝ=>|y| *F y^4) = fun y=>(1/(a*b^4))*G (a*|y|) := by
    funext y
    have hF : F |y| = F y := by
      rcases le_or_gt 0 y with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h,hEven]
    unfold G
    rw [show a*|y|/a=|y| by field_simp [ha.ne'],hF,
      abs_mul,abs_of_pos hb,mul_pow,←abs_pow,abs_of_nonneg (by positivity : 0≤F y^4)]
    field_simp [ha.ne',hb.ne']
  rw [he,integral_const_mul]
  change (1/(a*b^4))*(∫ y,(fun x=>G (a*x)) |y|)=_
  rw [@integral_comp_abs (fun x=>G (a*x)),integral_comp_mul_left_Ioi _ _ ha]
  simp only [mul_zero,smul_eq_mul]
  change (1/(a*b^4))*(2*(a⁻¹*(∫ x in Ioi (0:ℝ),G x)))=_
  field_simp [ha.ne',hb.ne']
  ring

#print axioms weightedFourth_even_scale
end NormalizedQuarticGap
