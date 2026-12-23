/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower

theorem oscillatory_cos_inv (a b ω φ : ℝ) (ha : 0<a) (hab : a≤b) (hω : ω≠0) :
    |∫ x in a..b, Real.cos (ω*x+φ)/x| ≤ 2/(|ω| *a) := by
  have hb : 0<b := ha.trans_le hab
  let F := fun x : ℝ => Real.sin (ω*x+φ)/x
  let G := fun x : ℝ => ω*(Real.cos (ω*x+φ)/x)
  let H := fun x : ℝ => Real.sin (ω*x+φ)/x^2
  have hD (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt F (G x-H x) x := by
    rw [uIcc_of_le hab] at hx
    have hx0 : 0<x := ha.trans_le hx.1
    have hsin : HasDerivAt (fun t : ℝ=>Real.sin (ω*t+φ)) (Real.cos (ω*x+φ)*ω) x := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul ω).add_const φ).sin
    have hh : HasDerivAt F ((Real.cos (ω*x+φ)*ω*x-Real.sin (ω*x+φ)*1)/x^2) x :=
      hsin.div (hasDerivAt_id x) hx0.ne'
    convert hh using 1
    dsimp [G,H]
    field_simp [hx0.ne']
  have hG : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    dsimp [G]
    exact continuousOn_const.mul ((by fun_prop : ContinuousOn (fun x : ℝ=>Real.cos (ω*x+φ)) (Icc a b)).div continuousOn_id
      (fun x hx=>(ha.trans_le hx.1).ne'))
  have hH : IntervalIntegrable H volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    dsimp [H]
    exact (by fun_prop : ContinuousOn (fun x : ℝ=>Real.sin (ω*x+φ)) (Icc a b)).div
      (continuousOn_id.pow 2) (fun x hx=>pow_ne_zero _ (ha.trans_le hx.1).ne')
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hG.sub hH)
  rw [intervalIntegral.integral_sub hG hH] at hh
  have he : ω*(∫ x in a..b, Real.cos (ω*x+φ)/x)=F b-F a+(∫ x in a..b,H x) := by
    dsimp [G] at hh
    rw [intervalIntegral.integral_const_mul] at hh
    linarith
  have hF (x : ℝ) (hx : 0<x) : |F x|≤1/x := by
    unfold F
    rw [abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hx.le
  have hHbound : |∫ x in a..b, H x|≤1/a-1/b := by
    have hI : IntervalIntegrable (fun x : ℝ=>1/x^2) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact continuousOn_const.div (continuousOn_id.pow 2) (fun x hx=>pow_ne_zero _ (ha.trans_le hx.1).ne')
    have hH' := intervalIntegral.norm_integral_le_of_norm_le
      (f:=H) (g:=fun x : ℝ=>1/x^2) hab
      (Eventually.of_forall fun x hx=>by
        have hx0 := ha.trans hx.1
        unfold H
        rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0≤x^2 by positivity)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)) hI
    rw [Real.norm_eq_abs] at hH'
    have hzero : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le hab]; simp [not_le.mpr ha]
    have hz := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,hzero⟩)
    norm_num [zpow_neg,zpow_natCast] at hz
    refine hH'.trans_eq ?_
    calc
      _ = (b⁻¹ - a⁻¹)/(-1:ℝ) := by simpa [one_div] using hz
      _ = _ := by ring
  have hmain : |ω| *|∫ x in a..b, Real.cos (ω*x+φ)/x|≤2/a := by
    rw [← abs_mul,he]
    have h := (abs_add_le (F b-F a) (∫ x in a..b,H x)).trans
      (add_le_add (abs_sub (F b) (F a)) hHbound)
    have h1 := hF a ha
    have h2 := hF b hb
    exact h.trans ((add_le_add (add_le_add h2 h1) le_rfl).trans_eq (by ring))
  apply (le_div_iff₀ (mul_pos (abs_pos.mpr hω) ha)).2
  have h := mul_le_mul_of_nonneg_right hmain ha.le
  rw [div_mul_cancel₀ _ ha.ne'] at h
  nlinarith
/-- Half of the logarithmic integral, with a uniform explicit error after
subtracting the oscillatory part of the squared sine. -/
theorem sineSq_log_integral (a b Ω : ℝ) (ha : 0<a) (hab : a≤b) (hΩ : Ω≠0) :
    |(∫ x in a..b, (Real.sin (Ω*x))^2/x)-(1/2)*Real.log (b/a)| ≤ 1/(2*|Ω| *a) := by
  have hb : 0<b := ha.trans_le hab
  have h := oscillatory_cos_inv a b (2*Ω) 0 ha hab (mul_ne_zero (by norm_num) hΩ)
  simp only [add_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  have hi1 : IntervalIntegrable (fun x : ℝ=>1/x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id (fun x hx=>ne_of_gt (ha.trans_le hx.1))
  have hi2 : IntervalIntegrable (fun x : ℝ=>Real.cos (2*Ω*x)/x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (by fun_prop : ContinuousOn (fun x : ℝ=>Real.cos (2*Ω*x)) (Icc a b)).div continuousOn_id
      (fun x hx=>ne_of_gt (ha.trans_le hx.1))
  have he (x : ℝ) : (Real.sin (Ω*x))^2/x= (1/2)*(1/x-Real.cos (2*Ω*x)/x) := by
    rw [show 2*Ω*x=2*(Ω*x) by ring,show Real.cos (2*(Ω*x))=1-2*(Real.sin (Ω*x))^2 by
      nlinarith [Real.cos_two_mul (Ω*x),Real.sin_sq_add_cos_sq (Ω*x)]]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi1 hi2,integral_one_div_of_pos ha hb]
  have hh : (1/2:ℝ)*(Real.log (b/a)-∫ x in a..b, Real.cos (2*Ω*x)/x) -
      (1/2)*Real.log (b/a) = -(1/2)*(∫ x in a..b, Real.cos (2*Ω*x)/x) := by ring
  rw [hh,abs_mul,show |-(1/2:ℝ)|=1/2 by norm_num]
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
  field_simp [ha.ne',abs_ne_zero.mpr hΩ]

#print axioms oscillatory_cos_inv
#print axioms sineSq_log_integral
end SineSharpLower
