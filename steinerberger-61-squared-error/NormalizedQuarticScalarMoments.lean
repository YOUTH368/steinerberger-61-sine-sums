/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticLogIntegral
import NormalizedQuarticProfileLocal
import QuarticProfileSharpBounds
import OneModePowerMassDCT
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem scalarProfile_even (y : ℝ) :
    cosTailErrorProfile (-y)=cosTailErrorProfile y := by
  unfold cosTailErrorProfile
  simp only [mul_neg,abs_neg]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht:t=0
  · simp [ht,rescaledCosDiff]
  · rw [rescaledCosDiff_eq_quotient _ _ ht,rescaledCosDiff_eq_quotient _ _ ht,neg_mul,Real.cos_neg]

def scalarPow (n : ℕ) (x : ℝ) := |cosTailErrorProfile (x/(2*Real.pi))|^n

def scalarLogNear (n : ℕ) : ℝ → ℝ :=
  (Ioo (0:ℝ) (Real.exp (-(1/4:ℝ)))).indicator (fun x=>(-Real.log x-(1/4:ℝ))^n)

def scalarNegNear (n : ℕ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun _=>(3/5:ℝ)^n)
def scalarMid (n : ℕ) : ℝ → ℝ := (Ioc (1:ℝ) 2).indicator (fun _=>(4/5:ℝ)^n)
def scalarFar (n : ℕ) : ℝ → ℝ := (Ioi (2:ℝ)).indicator (fun x=>(2/x)^n)

theorem scalarLogNear_nonneg (n : ℕ) (x : ℝ) : 0≤scalarLogNear n x := by
  unfold scalarLogNear
  by_cases hx : x ∈ Ioo (0:ℝ) (Real.exp (-(1/4:ℝ)))
  · rw [indicator_of_mem hx]
    have hh := Real.log_lt_log hx.1 hx.2
    rw [Real.log_exp] at hh
    exact pow_nonneg (by linarith) _
  · rw [indicator_of_notMem hx]
theorem scalarNegNear_nonneg (n : ℕ) (x : ℝ) : 0≤scalarNegNear n x := by
  unfold scalarNegNear
  exact indicator_nonneg (fun _ _=>by positivity) _
theorem scalarMid_nonneg (n : ℕ) (x : ℝ) : 0≤scalarMid n x := by
  unfold scalarMid
  exact indicator_nonneg (fun _ _=>by positivity) _
theorem scalarFar_nonneg (n : ℕ) (x : ℝ) : 0≤scalarFar n x := by
  unfold scalarFar
  exact indicator_nonneg (fun x hx=>pow_nonneg (div_nonneg (by norm_num) (by have := mem_Ioi.mp hx; linarith)) _) _

theorem scalarPow_dom (n : ℕ) (hn : 0<n) (x : ℝ) :
    (Ioi (0:ℝ)).indicator (scalarPow n) x ≤
      scalarLogNear n x + scalarNegNear n x + scalarMid n x + scalarFar n x := by
  have hsL := scalarLogNear_nonneg n x
  have hsN := scalarNegNear_nonneg n x
  have hsM := scalarMid_nonneg n x
  have hsF := scalarFar_nonneg n x
  by_cases hx : 0<x
  · rw [indicator_of_mem (mem_Ioi.mpr hx)]
    let y:=x/(2*Real.pi)
    have hy : 0<y := by unfold y; positivity
    have he : 2*Real.pi*y=x := by unfold y; field_simp
    unfold scalarPow
    change |cosTailErrorProfile y|^n≤_
    by_cases h1 : x≤1
    · have h := profile_near_bounds y hy.le (by rwa [he]) (by rwa [he])
      rw [he] at h
      have hN : scalarNegNear n x=(3/5:ℝ)^n := indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx,h1⟩) _
      by_cases hp : 0≤-cosTailErrorProfile y
      · have hlog : |cosTailErrorProfile y|≤-Real.log x-(1/4:ℝ) := by
          rw [←abs_neg,abs_of_nonneg hp]
          exact h.2
        by_cases hsmall:x<Real.exp (-(1/4:ℝ))
        · have hL : scalarLogNear n x=(-Real.log x-(1/4:ℝ))^n:=indicator_of_mem (show x ∈ Ioo (0:ℝ) (Real.exp (-(1/4:ℝ))) from ⟨hx,hsmall⟩) _
          have hh := pow_le_pow_left₀ (abs_nonneg _) hlog n
          linarith
        · have ha := Real.log_le_log (Real.exp_pos (-(1/4:ℝ))) (le_of_not_gt hsmall)
          rw [Real.log_exp] at ha
          have hz : |cosTailErrorProfile y|=0 := le_antisymm (by linarith) (abs_nonneg _)
          rw [hz,zero_pow (Nat.ne_of_gt hn)]
          linarith
      · have hh : |cosTailErrorProfile y|≤3/5 := by
          rw [←abs_neg,abs_of_neg (lt_of_not_ge hp)]
          linarith [h.1]
        have hpow := pow_le_pow_left₀ (abs_nonneg _) hh n
        linarith
    · by_cases h2:x≤2
      · have h := profile_middle_bound y hy.le (by rw [he]; linarith) (by rwa [he])
        have hp := pow_le_pow_left₀ (abs_nonneg _) h n
        have hM : scalarMid n x=(4/5:ℝ)^n:=indicator_of_mem (show x ∈ Ioc (1:ℝ) 2 from ⟨lt_of_not_ge h1,h2⟩) _
        linarith
      · have h := actual_positive_profile_abs_far y hy.ne'
        rw [abs_of_pos hy,show Real.pi*y=x/2 by linarith [he]] at h
        have h' : |cosTailErrorProfile y|≤2/x := h.trans_eq (by field_simp)
        have hp := pow_le_pow_left₀ (abs_nonneg _) h' n
        have hF : scalarFar n x=(2/x)^n:=indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge h2)) _
        linarith
  · rw [indicator_of_notMem (fun h=>hx (mem_Ioi.mp h))]
    linarith

theorem scalarLogNear_integrable (n : ℕ) : Integrable (scalarLogNear n) := by
  unfold scalarLogNear
  exact (shiftedLogIntegrable (1/4) n).integrable_indicator measurableSet_Ioo

theorem scalarNegNear_integrable (n : ℕ) : Integrable (scalarNegNear n) := by
  unfold scalarNegNear
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem scalarMid_integrable (n : ℕ) : Integrable (scalarMid n) := by
  unfold scalarMid
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem scalarFar_integrable (n : ℕ) (hn : 1<n) : Integrable (scalarFar n) := by
  unfold scalarFar
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  have hh : (fun x:ℝ=>(2/x)^n) =ᵐ[volume.restrict (Ioi (2:ℝ))] fun x=>(2:ℝ)^n*x^(-(n:ℝ)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx' : 0<x := by have := mem_Ioi.mp hx; linarith
    rw [div_pow,Real.rpow_neg hx'.le,Real.rpow_natCast,div_eq_mul_inv]
  apply Integrable.congr _ hh.symm
  exact (integrableOn_Ioi_rpow_of_lt (by exact_mod_cast show -(n:ℤ) < -1 by omega) (by norm_num)).const_mul _

theorem scalarPow_integral_bound (n : ℕ) (hn : 1<n) :
    (∫ x in Ioi (0:ℝ), scalarPow n x) ≤
      Real.exp (-(1/4:ℝ))*(n.factorial:ℝ)+(3/5:ℝ)^n+(4/5:ℝ)^n+2/((n:ℝ)-1) := by
  let A := scalarLogNear n
  let B := scalarNegNear n
  let C := scalarMid n
  let D := scalarFar n
  have hA : Integrable A := scalarLogNear_integrable n
  have hB : Integrable B := scalarNegNear_integrable n
  have hC : Integrable C := scalarMid_integrable n
  have hD : Integrable D := scalarFar_integrable n hn
  let U := A+B+C+D
  have hU : Integrable U := ((hA.add hB).add hC).add hD
  let F := (Ioi (0:ℝ)).indicator (scalarPow n)
  have hF : Integrable F := by
    apply hU.mono'
    · apply (Measurable.indicator _ measurableSet_Ioi).aestronglyMeasurable
      unfold scalarPow
      have hh := cosTailErrorProfile_measurable
      fun_prop
    · apply Eventually.of_forall
      intro x
      have hh : 0≤F x := indicator_nonneg (fun _ _=>pow_nonneg (abs_nonneg _) _) _
      rw [Real.norm_eq_abs,abs_of_nonneg hh]
      exact scalarPow_dom n (by omega) x
  have hmono := integral_mono hF hU (scalarPow_dom n (by omega))
  change (∫ x,F x)≤∫ x, (A x+B x+C x)+D x at hmono
  have hS1 : (∫ x,A x+B x)=(∫ x,A x)+(∫ x,B x) := integral_add hA hB
  have hS2 : (∫ x,A x+B x+C x)=(∫ x,A x+B x)+(∫ x,C x) :=
    integral_add (hA.add hB) hC
  have hS3 : (∫ x,A x+B x+C x+D x)=(∫ x,A x+B x+C x)+(∫ x,D x) :=
    integral_add ((hA.add hB).add hC) hD
  rw [hS3,hS2,hS1] at hmono
  have hAI : (∫ x,A x)=Real.exp (-(1/4:ℝ))*(n.factorial:ℝ) := by
    unfold A scalarLogNear
    rw [integral_indicator measurableSet_Ioo]
    exact shiftedLogIntegral (1/4) n
  have hBI : (∫ x,B x)=(3/5:ℝ)^n := by
    unfold B scalarNegNear
    rw [integral_indicator measurableSet_Ioc,setIntegral_const]
    norm_num [Measure.real,Real.volume_Ioc]
  have hCI : (∫ x,C x)=(4/5:ℝ)^n := by
    unfold C scalarMid
    rw [integral_indicator measurableSet_Ioc,setIntegral_const]
    norm_num [Measure.real,Real.volume_Ioc]
  have hDI : (∫ x,D x)=2/((n:ℝ)-1) := by
    unfold D scalarFar
    rw [integral_indicator measurableSet_Ioi]
    have hE : ∀ x ∈ Ioi (2:ℝ),(2/x)^n=(2:ℝ)^n*x^(-(n:ℝ)) := by
      intro x hx
      have hp : 0<x := by have := mem_Ioi.mp hx; linarith
      rw [div_pow,Real.rpow_neg hp.le,Real.rpow_natCast,div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi hE,integral_const_mul,integral_Ioi_rpow_of_lt (by exact_mod_cast show -(n:ℤ) < -1 by omega) (by norm_num)]
    have hn' : (1:ℝ)<n := by exact_mod_cast hn
    rw [show -(n:ℝ)+1=-((n:ℝ)-1) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one]
    field_simp [show (n:ℝ)-1≠0 by linarith]
  rw [hAI,hBI,hCI,hDI] at hmono
  unfold F at hmono
  rw [integral_indicator measurableSet_Ioi] at hmono
  linarith

theorem scalarProfile_integral_upper (n : ℕ) (hn : 1<n) :
    (∫ y,|cosTailErrorProfile y|^n)≤
    (Real.exp (-(1/4:ℝ))*(n.factorial:ℝ)+(3/5:ℝ)^n+(4/5:ℝ)^n+2/((n:ℝ)-1))/Real.pi := by
  have hE : (fun y : ℝ=>|cosTailErrorProfile y|^n)=fun y=>scalarPow n ((2*Real.pi)*|y|) := by
    funext y
    unfold scalarPow
    rw [show 2*Real.pi*|y|/(2*Real.pi)=|y| by field_simp]
    by_cases hy : 0≤y
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (lt_of_not_ge hy),scalarProfile_even]
  rw [hE]
  change (∫ y, (fun x=>scalarPow n ((2*Real.pi)*x)) |y|)≤_
  rw [@integral_comp_abs (fun x=>scalarPow n ((2*Real.pi)*x))]
  rw [integral_comp_mul_left_Ioi _ _ (by positivity : 0<2*Real.pi)]
  simp only [mul_zero,smul_eq_mul]
  have h := scalarPow_integral_bound n hn
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num))
  field_simp [Real.pi_ne_zero]
  ring_nf
  exact le_rfl

theorem scalarProfile_L3 : (∫ y,|cosTailErrorProfile y|^3)≤21/10 := by
  refine (scalarProfile_integral_upper 3 (by decide)).trans ?_
  have hex : Real.exp (-(1/4:ℝ))<4/5 := by
    rw [Real.exp_neg,←one_div]
    have hh := Real.add_one_lt_exp (by norm_num : (1/4:ℝ)≠0)
    have hh' : (5/4:ℝ)<Real.exp (1/4) := by linarith
    simpa only [one_div_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<5/4) hh'
  apply (div_le_iff₀ Real.pi_pos).2
  norm_num
  linarith [Real.pi_gt_d4]

theorem scalarProfile_L4 : (∫ y,|cosTailErrorProfile y|^4)≤13/2 := by
  refine (scalarProfile_integral_upper 4 (by decide)).trans ?_
  have hex : Real.exp (-(1/4:ℝ))<4/5 := by
    rw [Real.exp_neg,←one_div]
    have hh := Real.add_one_lt_exp (by norm_num : (1/4:ℝ)≠0)
    have hh' : (5/4:ℝ)<Real.exp (1/4) := by linarith
    simpa only [one_div_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<5/4) hh'
  apply (div_le_iff₀ Real.pi_pos).2
  norm_num
  linarith [Real.pi_gt_d4]

#print axioms scalarProfile_L3
#print axioms scalarProfile_L4
end NormalizedQuarticGap
