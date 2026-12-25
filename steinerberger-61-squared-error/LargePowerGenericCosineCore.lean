/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticLogIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
set_option warningAsError true
set_option maxHeartbeats 300000
noncomputable section
open Filter Set Finset MeasureTheory
open scoped BigOperators
namespace SineLargePower
open NormalizedQuarticGap

def genPowerCosine (H:ℝ→ℝ) (q n:ℕ) (y:ℝ) : ℝ :=
  H y^n*Real.cos (2*Real.pi*((1:ℝ)/(q:ℝ))*y)

theorem genPowerCosine_integrable (H:ℝ→ℝ) (q n:ℕ)
    (hm : Measurable H) (hI : Integrable (fun y=>|H y|^n)) :
    Integrable (genPowerCosine H q n) := by
  apply hI.mono'
  · unfold genPowerCosine
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y
    unfold genPowerCosine
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)

theorem genPowerCosine_half (H:ℝ→ℝ) (q n:ℕ) (he:∀ y,H (-y)=H y) :
    (∫ y,genPowerCosine H q n y) = 2*(∫ y in Ioi (0:ℝ),genPowerCosine H q n y) := by
  have h : (fun y=>genPowerCosine H q n |y|)=genPowerCosine H q n := by
    funext y
    by_cases hy:0≤y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy)]
      unfold genPowerCosine
      rw [he,show 2*Real.pi*((1:ℝ)/(q:ℝ))*(-y)=-(2*Real.pi*((1:ℝ)/(q:ℝ))*y) by ring,Real.cos_neg]
  calc
    _ = (∫ y,genPowerCosine H q n |y|) := by rw [h]
    _ = _ := integral_comp_abs

theorem reciprocal_power_integrable_Ioi_one (n:ℕ) (hn:1<n) :
    IntegrableOn (fun y:ℝ=>(1/y)^n) (Ioi (1:ℝ)) := by
  have he : (fun y:ℝ=>(1/y)^n)=ᵐ[volume.restrict (Ioi (1:ℝ))] fun y=>y^(-(n:ℝ)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y hy
    have hy0 : 0<y := by have := mem_Ioi.mp hy; linarith
    rw [div_pow,one_pow,Real.rpow_neg hy0.le,Real.rpow_natCast,one_div]
  exact Integrable.congr (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast show -(n:ℤ)< -1 by omega) (by norm_num)) he.symm

theorem reciprocal_power_integral_Ioi_one (n:ℕ) (hn:1<n) :
    (∫ y in Ioi (1:ℝ),(1/y)^n)=1/((n:ℝ)-1) := by
  have he : ∀ y∈Ioi (1:ℝ),(1/y)^n=y^(-(n:ℝ)) := by
    intro y hy
    have hy0 : 0<y := by have := mem_Ioi.mp hy; linarith
    rw [div_pow,one_pow,Real.rpow_neg hy0.le,Real.rpow_natCast,one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_Ioi_rpow_of_lt (by exact_mod_cast show -(n:ℤ)< -1 by omega) (by norm_num)]
  simp only [Real.one_rpow]
  rw [show -(n:ℝ)+1 = -((n:ℝ)-1) by ring,div_neg,neg_div,neg_neg]

/-- Integrate an actual denominator-mixture signed power cosine lower
on the logarithmic core, before subtracting the two exact tail terms. -/
theorem genPowerCosine_core_lower (H:ℝ→ℝ) (q n:ℕ) (hq:2≤q) (hI:Integrable (genPowerCosine H q n)) (a:ℝ)
    (_ha:3≤a) (hcut:Real.exp (-a)≤1/6)
    (hlower:∀ y:ℝ,y≠0→ -Real.log |y|-a≤H y) :
    (1/2:ℝ)*Real.exp (-a)*(n.factorial:ℝ)≤
      ∫ y in Ioo (0:ℝ) (Real.exp (-a)),genPowerCosine H q n y := by
  have hF := hI
  have h := setIntegral_mono_on ((shiftedLogIntegrable a n).const_mul (1/2:ℝ))
    hF.integrableOn measurableSet_Ioo (fun y hy=>by
      have hy0 : 0<y := hy.1
      have hyl := Real.log_lt_log hy0 hy.2
      rw [Real.log_exp] at hyl
      have hL : 0≤-Real.log y-a := by linarith
      have hH := hlower y hy0.ne'
      rw [abs_of_pos hy0] at hH
      have hqR : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
      have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
      have hy1 : y≤1/6 := hy.2.le.trans hcut
      have htheta : 2*Real.pi*((1:ℝ)/(q:ℝ))*y≤Real.pi/3 := by
        have hh : y/(q:ℝ)≤1/6 := (div_le_self hy0.le hq1).trans hy1
        calc
          _ = (2*Real.pi)*(y/(q:ℝ)) := by ring
          _ ≤ (2*Real.pi)*(1/6) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by ring
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity :
        0≤2*Real.pi*((1:ℝ)/(q:ℝ))*y) (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) htheta
      rw [Real.cos_pi_div_three] at hcos
      change (1/2:ℝ)*(-Real.log y-a)^n≤_
      unfold genPowerCosine
      rw [mul_comm (1/2:ℝ)]
      exact mul_le_mul (pow_le_pow_left₀ hL hH n) hcos (by norm_num)
        (pow_nonneg (hL.trans hH) _))
  rw [integral_const_mul,shiftedLogIntegral] at h
  simpa only [mul_assoc] using h

end SineLargePower
#print axioms SineLargePower.genPowerCosine_integrable
#print axioms SineLargePower.genPowerCosine_half
#print axioms SineLargePower.reciprocal_power_integral_Ioi_one
#print axioms SineLargePower.genPowerCosine_core_lower
