/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open MeasureTheory Set intervalIntegral
namespace NormalizedQuarticBox

/-- Exact analytic lower bound for one rectangular convolution box. All
three pointwise lower bounds and integrability are explicit hypotheses;
no specific Fourier kernel is claimed here. -/
theorem tripleBoxIntegral_lower (f : ℝ→ℝ) (ξ a b c d A B C : ℝ)
    (hab : a≤b) (hcd : c≤d)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hf : ∀u∈Icc a b,A≤f u)
    (hg : ∀v∈Icc c d,B≤f v)
    (hw : ∀w∈Icc (ξ-b-d) (ξ-a-c),C≤f w)
    (hinner : ∀u∈Icc a b,IntervalIntegrable (fun v=>f u*f v*f (ξ-u-v)) volume c d)
    (houter : IntervalIntegrable (fun u=>∫v in c..d,f u*f v*f (ξ-u-v)) volume a b) :
    A*B*C*(b-a)*(d-c) ≤ ∫u in a..b,∫v in c..d,f u*f v*f (ξ-u-v) := by
  have hI (u : ℝ) (hu : u∈Icc a b) :
      A*B*C*(d-c)≤∫v in c..d,f u*f v*f (ξ-u-v) := by
    have hh := intervalIntegral.integral_mono_on hcd
      ((continuous_const : Continuous (fun _ : ℝ=>A*B*C)).intervalIntegrable c d)
      (hinner u hu) (fun v hv=>by
        have hw' := hw (ξ-u-v) ⟨by linarith [hu.2,hv.2],by linarith [hu.1,hv.1]⟩
        have hh := mul_le_mul (hf u hu) (hg v hv) hB (hA.trans (hf u hu))
        exact mul_le_mul hh hw' hC
          (mul_nonneg (hA.trans (hf u hu)) (hB.trans (hg v hv))))
    rw [intervalIntegral.integral_const,smul_eq_mul] at hh
    convert hh using 1; ring
  have hh := intervalIntegral.integral_mono_on hab
    ((continuous_const : Continuous (fun _ : ℝ=>A*B*C*(d-c))).intervalIntegrable a b)
    houter hI
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  convert hh using 1; ring

#print axioms tripleBoxIntegral_lower
end NormalizedQuarticBox
