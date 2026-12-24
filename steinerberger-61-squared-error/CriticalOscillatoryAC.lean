/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Interval
namespace CriticalOriginalConstant

/-- Uniform cancellation for arbitrary absolutely continuous amplitude.
The frequency may be either sign but must be nonzero. -/
theorem ac_oscillatory_bound (f : ℝ→ℝ) (a b ω θ : ℝ) (hab : a≤b) (hω : ω≠0)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    |∫ x in a..b,f x*Real.cos (ω*x+θ)| ≤
      (|f a|+|f b|+(∫ x in a..b,|deriv f x|))/|ω| := by
  let g (x : ℝ) := Real.sin (ω*x+θ)/ω
  have hgD (x : ℝ) : HasDerivAt g (Real.cos (ω*x+θ)) x := by
    unfold g
    simpa [hω, mul_comm] using (((hasDerivAt_id x).const_mul ω).add_const θ).sin.div_const ω
  have hg : AbsolutelyContinuousOnInterval g a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (show ContDiff ℝ 1 g by unfold g; fun_prop).contDiffOn
  have hIBP := hf.integral_mul_deriv_eq_deriv_mul hg
  simp_rw [fun x => (hgD x).deriv] at hIBP
  rw [hIBP]
  have hgb (x : ℝ) : |g x|≤1/|ω| := by
    unfold g
    rw [abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
  have hI : IntervalIntegrable (fun x=> deriv f x*g x) volume a b :=
    hf.intervalIntegrable_deriv.mul_continuousOn hg.continuousOn
  have hInt : |∫ x in a..b,deriv f x*g x|≤(∫ x in a..b,|deriv f x|)/|ω| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have he : (∫ x in a..b,|deriv f x|)/|ω|=∫ x in a..b,|deriv f x|/|ω| :=
      (intervalIntegral.integral_div |ω| (fun x=>|deriv f x|)).symm
    rw [he]
    apply intervalIntegral.integral_mono_on hab hI.abs (hf.intervalIntegrable_deriv.abs.div_const _) 
    intro x hx
    rw [abs_mul,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [one_div] using hgb x
  calc
    _ ≤ |f b*g b-f a*g a|+|∫ x in a..b,deriv f x*g x| := abs_sub _ _
    _ ≤ |f b*g b|+|f a*g a|+(∫ x in a..b,|deriv f x|)/|ω| :=
      add_le_add (abs_sub _ _) hInt
    _ ≤ |f b| * (1/|ω|)+|f a| * (1/|ω|)+(∫ x in a..b,|deriv f x|)/|ω| := by
      rw [abs_mul,abs_mul]
      exact add_le_add_left (add_le_add
        (mul_le_mul_of_nonneg_left (hgb b) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hgb a) (abs_nonneg _))) _
    _ = _ := by ring

theorem inv_square_interval (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b,1/x^2) = 1/a-1/b := by
  have hz : 0 ∉ uIcc a b := by rw [uIcc_of_le hab]; intro h; linarith [h.1]
  have h := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ)) (Or.inr ⟨by decide,hz⟩)
  norm_num [zpow_neg,zpow_ofNat,one_div] at h ⊢
  linarith

/-- Critical annulus estimate: derivative O(C/x²), endpoint size O(C/x),
and nonzero frequency bounded below yield O(C) at |ω|≥1/a. -/
theorem critical_annulus_oscillatory_bound (f : ℝ→ℝ) (a b ω θ C : ℝ)
    (ha : 0<a) (hab : a≤b) (hω : 1/a≤|ω|) (hC : 0≤C)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : |f a|≤C/a) (hfb : |f b|≤C/b)
    (hd : ∀ x ∈ Icc a b, |deriv f x|≤C/x^2) :
    |∫ x in a..b,f x*Real.cos (ω*x+θ)| ≤ 2*C := by
  have hω0 : 0 < |ω| := (by positivity : 0<1/a).trans_le hω
  have hb : 0<b := ha.trans_le hab
  have hI : IntervalIntegrable (fun x : ℝ => C/x^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply continuousOn_const.div (continuous_id.pow 2).continuousOn
    intro x hx; exact pow_ne_zero _ (ha.trans_le hx.1).ne'
  have hi : (∫ x in a..b,|deriv f x|)≤C*(1/a-1/b) := by
    have h := intervalIntegral.integral_mono_on hab hf.intervalIntegrable_deriv.abs hI hd
    have he : (∫ x in a..b,C/x^2)=C*(1/a-1/b) := by
      simp_rw [show ∀ x : ℝ, C/x^2=C*(1/x^2) from fun x=>by ring]
      rw [intervalIntegral.integral_const_mul,inv_square_interval a b ha hab]
    exact h.trans_eq he
  refine (ac_oscillatory_bound f a b ω θ hab (abs_pos.mp hω0) hf).trans ?_
  apply (div_le_iff₀ hω0).2
  calc
    _ ≤ C/a+C/b+C*(1/a-1/b) := add_le_add (add_le_add hfa hfb) hi
    _ = 2*C*(1/a) := by ring
    _ ≤ 2*C*|ω| := mul_le_mul_of_nonneg_left hω (by positivity)

#print axioms ac_oscillatory_bound
#print axioms inv_square_interval
#print axioms critical_annulus_oscillatory_bound
end CriticalOriginalConstant
