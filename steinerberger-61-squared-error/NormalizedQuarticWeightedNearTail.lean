/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticLogIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap

theorem quartic_two_weight (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (a+b)^4≤4*(a^4+8*b^4) := by
  have h : 0≤(a-2*b)^2*(19*a^2+44*a*b+52*b^2) := by positivity
  have he : (a-2*b)^2*(19*a^2+44*a*b+52*b^2)=27*(a^4+8*b^4)-8*(a+b)^4 := by ring
  rw [he] at h
  nlinarith [show 0≤a^4+8*b^4 by positivity]

/-- Near-zero bound using the exact shifted logarithmic moment.
The deliberately loose factor is sufficient; it avoids numerical
integration near the logarithmic singularity. -/
theorem weightedQuartic_near_cap (H : ℝ→ℝ) (z : ℝ)
    (hz : 0<z) (hlog : -Real.log z+1≤10)
    (hi : IntegrableOn (fun x=>x*|H x|^4) (Ioo (0:ℝ) z))
    (hH : ∀x∈Ioo (0:ℝ) z,|H x|≤2*(-Real.log x+1)) :
    (∫ x in Ioo (0:ℝ) z,x*|H x|^4) ≤ 64*z^2*(10000+8*24) := by
  let a := -Real.log z
  have he : Real.exp (-a)=z := by simp [a,Real.exp_log hz]
  have hl : IntegrableOn (fun x:ℝ=>(-Real.log x-a)^4) (Ioo 0 z) := by
    rw [←he]
    exact shiftedLogIntegrable a 4
  have hc : IntegrableOn (fun _ : ℝ=>(10000:ℝ)) (Ioo 0 z) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hcap : IntegrableOn (fun x:ℝ=>64*z*(10000+8*(-Real.log x-a)^4)) (Ioo 0 z) :=
    (hc.add (hl.const_mul 8)).const_mul _
  have hpt : ∀x∈Ioo (0:ℝ) z,x*|H x|^4 ≤ 64*z*(10000+8*(-Real.log x-a)^4) := by
    intro x hx
    have hu : 0≤-Real.log x-a := by
      have hh:=Real.log_le_log hx.1 hx.2.le
      unfold a
      linarith
    have hp : |H x|≤2*(10+(-Real.log x-a)) := (hH x hx).trans (by unfold a; linarith)
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hp 4
    have hq:=quartic_two_weight 10 (-Real.log x-a) (by norm_num) hu
    have hh : |H x|^4 ≤ 64*(10000+8*(-Real.log x-a)^4) := by
      rw [mul_pow] at hpow
      norm_num at hpow hq
      linarith
    calc
      _ ≤ x*(64*(10000+8*(-Real.log x-a)^4)) := mul_le_mul_of_nonneg_left hh hx.1.le
      _ ≤ z*(64*(10000+8*(-Real.log x-a)^4)) := mul_le_mul_of_nonneg_right hx.2.le (by positivity)
      _ = _ := by ring
  have hmono := setIntegral_mono_on hi hcap measurableSet_Ioo hpt
  have hlI : (∫ x in Ioo (0:ℝ) z,(-Real.log x-a)^4)=24*z := by
    rw [←he,shiftedLogIntegral]
    norm_num
    ring
  have hcI : (∫ _x in Ioo (0:ℝ) z,(10000:ℝ))=10000*z := by
    rw [setIntegral_const]
    simp [Measure.real,Real.volume_Ioo,hz.le]
    ring
  rw [integral_const_mul,integral_add hc (hl.const_mul 8),integral_const_mul,hcI,hlI] at hmono
  exact hmono.trans_eq (by ring)

/-- Infinite tail bound by the elementary reciprocal envelope. -/
theorem weightedQuartic_far_cap (H : ℝ→ℝ) (z : ℝ) (hz : 0<z)
    (hi: IntegrableOn (fun x=>x*|H x|^4) (Ioi z))
    (hH: ∀x∈Ioi z,|H x|≤4/x) :
    (∫ x in Ioi z,x*|H x|^4) ≤ 128/z^2 := by
  have hg : IntegrableOn (fun x:ℝ=>256*x^(-3:ℝ)) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hz).const_mul _
  have hh : ∀x∈Ioi z,x*|H x|^4≤256*x^(-3:ℝ) := by
    intro x hx
    have hx' : 0<x:=hz.trans hx
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hH x hx) 4) hx'.le
    refine hpow.trans_eq ?_
    rw [Real.rpow_neg hx'.le,Real.rpow_ofNat]
    field_simp [hx'.ne']
    ring
  have hm:=setIntegral_mono_on hi hg measurableSet_Ioi hh
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hz] at hm
  have he : 256*(-z^((-3:ℝ)+1)/((-3:ℝ)+1))=128/z^2 := by
    norm_num [show (-3:ℝ)+1= -2 by norm_num,Real.rpow_neg hz.le]
    ring
  exact hm.trans_eq he

#print axioms quartic_two_weight
#print axioms weightedQuartic_near_cap
#print axioms weightedQuartic_far_cap
end NormalizedQuarticGap
