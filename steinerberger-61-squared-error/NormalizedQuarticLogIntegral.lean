/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap

/-- The integral of the shifted logarithmic positive part on its support,
proved via the exponential substitution and the factorial Gamma integral. -/
theorem shiftedLogIntegral (a : ℝ) (n : ℕ) :
    (∫ x in Ioo (0:ℝ) (Real.exp (-a)), (-Real.log x-a)^n) =
      Real.exp (-a)*(n.factorial:ℝ) := by
  let f := fun t : ℝ => Real.exp (-a-t)
  have hi : f '' Ioi (0:ℝ) = Ioo 0 (Real.exp (-a)) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.exp_pos _,Real.exp_lt_exp.mpr (by have ht' := mem_Ioi.mp ht; linarith : -a-t < -a)⟩
    · intro hx
      refine ⟨-a-Real.log x,?_,?_⟩
      · have h := Real.log_lt_log hx.1 hx.2
        rw [Real.log_exp] at h
        apply mem_Ioi.mpr
        linarith
      · unfold f
        rw [show -a-(-a-Real.log x)=Real.log x by ring, Real.exp_log hx.1]
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f (-Real.exp (-a-t)) (Ioi 0) t := by
    intro t _
    unfold f
    simpa only [Function.comp_def,id_eq,zero_sub, mul_neg,mul_one] using ((Real.hasDerivAt_exp (-a-t)).comp t ((hasDerivAt_const t (-a)).sub (hasDerivAt_id t))).hasDerivWithinAt
  have hinj : InjOn f (Ioi (0:ℝ)) := by
    intro x _ y _ h
    unfold f at h
    have he := Real.exp_injective h
    linarith
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj (fun x=> (-Real.log x-a)^n)
  rw [hi] at h
  simp only [f,abs_neg, abs_of_pos (Real.exp_pos _),Real.log_exp,smul_eq_mul] at h
  rw [h]
  have hh : (fun t : ℝ=>Real.exp (-a-t)*(-(-a-t)-a)^n)=fun t=>Real.exp (-a)*(Real.exp (-t)*t^n) := by
    funext t
    rw [show -a-t=(-a)+(-t) by ring,Real.exp_add,show -(-a+-t)-a=t by ring]
    ring
  rw [hh,integral_const_mul]
  have hg := Real.Gamma_eq_integral (s:=(n:ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at hg
  simp_rw [Real.rpow_natCast] at hg
  rw [←hg]

theorem shiftedLogIntegrable (a : ℝ) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (-Real.log x-a)^n) (Ioo 0 (Real.exp (-a))) := by
  let f := fun t : ℝ => Real.exp (-a-t)
  have hi : f '' Ioi (0:ℝ) = Ioo 0 (Real.exp (-a)) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.exp_pos _,Real.exp_lt_exp.mpr (by have ht' := mem_Ioi.mp ht; linarith : -a-t < -a)⟩
    · intro hx
      refine ⟨-a-Real.log x,?_,?_⟩
      · have h := Real.log_lt_log hx.1 hx.2
        rw [Real.log_exp] at h
        apply mem_Ioi.mpr
        linarith
      · unfold f
        rw [show -a-(-a-Real.log x)=Real.log x by ring, Real.exp_log hx.1]
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt f (-Real.exp (-a-t)) (Ioi 0) t := by
    intro t _
    unfold f
    simpa only [Function.comp_def,id_eq,zero_sub, mul_neg,mul_one] using ((Real.hasDerivAt_exp (-a-t)).comp t ((hasDerivAt_const t (-a)).sub (hasDerivAt_id t))).hasDerivWithinAt
  have hinj : InjOn f (Ioi (0:ℝ)) := by
    intro x _ y _ h
    unfold f at h
    have he := Real.exp_injective h
    linarith
  rw [←hi,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
  simp only [f, abs_neg,abs_of_pos (Real.exp_pos _), Real.log_exp,smul_eq_mul]
  have hh : (fun t : ℝ=>Real.exp (-a-t)*(-(-a-t)-a)^n)=fun t=>Real.exp (-a)*(Real.exp (-t)*t^n) := by
    funext t
    rw [show -a-t=(-a)+(-t) by ring,Real.exp_add,show -(-a+-t)-a=t by ring]
    ring
  rw [hh]
  have hg := Real.GammaIntegral_convergent (s:=(n:ℝ)+1) (by positivity)
  rw [add_sub_cancel_right] at hg
  simp_rw [Real.rpow_natCast] at hg
  exact hg.const_mul _

#print axioms shiftedLogIntegral
#print axioms shiftedLogIntegrable
end NormalizedQuarticGap
