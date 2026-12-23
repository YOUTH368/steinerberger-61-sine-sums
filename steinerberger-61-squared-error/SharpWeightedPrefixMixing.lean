/- SPDX-License-Identifier: MIT -/
import SharpWeightedFiniteGroupMixing
import SharpRationalPrefixIndex
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def sharpPrefixActualGroupTest (n M : ℕ) (p : ℝ) (ψ : ℝ→ℝ) (r : RationalCyclePoint) : ℝ :=
  (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|sharpGroupValue n (sharpPositivePrefix M) sharpFourierWeight
    (Int.fract (rationalCycleReal r)) x|^p)

def sharpPrefixMixingConst (p : ℝ) : ℝ :=
  (p*2^(p-1)+1)*(8*(1/2:ℝ)^(1-p/2)/(1-p/2)^2)*(∑' a : ℕ,|sharpFourierWeight a|^(p/2))^2

theorem sharpPrefixMixingConst_nonneg (p : ℝ) (hp : 1<p) : 0≤ sharpPrefixMixingConst p := by
  unfold sharpPrefixMixingConst
  positivity

/-- Actual finite centered Fourier prefix weak test is within the sharp
subquadratic mixing bound of the sum of its exact rational-group tests. -/
theorem sharpWeightedPrefixMixing (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)-
      ∑ r∈adaptiveCenters M,sharpPrefixActualGroupTest n M p ψ r)≤
      G*sharpPrefixMixingConst p*(n:ℝ)^(1-p) := by
  classical
  let P := sharpPositivePrefix M
  let w := sharpFourierWeight
  have hP : ∀ a∈P,0<a := fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1
  have hfull : IntegrableOn (fun x=>ψ x*|∑ a∈P,w a*cosTailError n ((a:ℝ)*x)|^p) (Icc (0:ℝ) 1) volume := by
    simp_rw [show ∀ x,(∑ a∈P,w a*cosTailError n ((a:ℝ)*x))=-centeredErrorPrefix n M x from sharpPrefix_signed_fourier n M,abs_neg]
    exact centeredErrorPrefix_power_mul_integrableOn n M hn p hp 0 1 zero_le_one ψ hψ G hG hb
  have h := sharpWeightedGroupMixing_integral n hn P hP p hp hp2 ψ hψ G hG hb hfull
  simp_rw [show ∀ x,(∑ a∈P,sharpFourierWeight a*cosTailError n ((a:ℝ)*x))=-centeredErrorPrefix n M x from sharpPrefix_signed_fourier n M,abs_neg] at h
  have hroot : sharpGroupRoots P=(adaptiveCenters M).image (fun r=>Int.fract (rationalCycleReal r)) :=
    sharpGroupRoots_prefix_eq M
  rw [hroot,Finset.sum_image (fun r _ s _ h=>sharpRationalCycle_fract_injective h)] at h
  refine h.trans_eq ?_
  unfold sharpPrefixMixingConst
  ring

#print axioms sharpWeightedPrefixMixing
end SineSquareTail
