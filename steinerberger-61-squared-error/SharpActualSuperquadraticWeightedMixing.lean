/- SPDX-License-Identifier: MIT -/
import SharpActualSuperquadraticModeMixing
import SharpSuperquadFourierSummability
import SuperquadPairMomentAlgebra
import SharpWeightedPrefixMixing
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP

def sharpSuperPrefixMixingConst (p : ℝ) : ℝ :=
  (4+(p+1)*2^(p-1))*scalarTailMassConst (p-1)*
    (2*sharpSuperLogMoment 0+4*sharpSuperLogMoment (1-1/(p-1)))

theorem sharpSuperPrefixMixingConst_nonneg (p : ℝ) (hp : 2<p) :
    0≤sharpSuperPrefixMixingConst p := by
  unfold sharpSuperPrefixMixingConst
  have h1 := sharpSuperLogMoment_nonneg 0
  have h2 := sharpSuperLogMoment_nonneg (1-1/(p-1))
  have h3 : 0≤scalarTailMassConst (p-1) := by
    unfold scalarTailMassConst
    have hpp : 0<(p-1)-1 := by linarith
    have hD : 0≤logSinRateConst+2*(p-1) := by linarith [logSinRateConst_nonneg]
    positivity
  have hp0 : 0≤p+1 := by linarith
  positivity

theorem sharpSuperFourier_pairBudget (M : Finset ℕ) (hM : ∀ a∈M,0<a)
    (p : ℝ) (hp : 2<p) :
    (∑ a∈M,∑ b∈M,sharpFourierWeight a*sharpFourierWeight b*
      (2*(1+Real.log (a:ℝ))+4*(b:ℝ)^(1-1/(p-1))*(1+Real.log (b:ℝ))))≤
      2*sharpSuperLogMoment 0+4*sharpSuperLogMoment (1-1/(p-1)) := by
  let w := sharpFourierWeight
  let β : ℝ := 1-1/(p-1)
  let A := ∑ a∈M,w a
  let L := ∑ a∈M,w a*(1+Real.log (a:ℝ))
  let Lβ := ∑ b∈M,w b*(b:ℝ)^β*(1+Real.log (b:ℝ))
  have hβ1 : β<1 := by
    unfold β
    have hh : 0<1/(p-1) := div_pos one_pos (by linarith)
    linarith
  have hA : A≤1 := sharpSuperWeight_sum_le_one M hM
  have hL : L≤sharpSuperLogMoment 0 := by
    have h := sharpSuperLogMoment_sum_le M 0 (by norm_num)
    simpa [L,w,Real.rpow_zero] using h
  have hLβ : Lβ≤sharpSuperLogMoment β := sharpSuperLogMoment_sum_le M β hβ1
  have hl : ∀ a∈M,0≤1+Real.log (a:ℝ) := by
    intro a ha
    linarith [Real.log_nonneg (show (1:ℝ)≤a by exact_mod_cast hM a ha)]
  have hr : ∀ a∈M,0≤(a:ℝ)^β*(1+Real.log (a:ℝ)) := by
    intro a ha
    exact mul_nonneg (by positivity) (hl a ha)
  have h := SuperquadraticMixing.pairMomentAlgebra M w (fun a=>1+Real.log (a:ℝ))
    (fun a=>(a:ℝ)^β*(1+Real.log (a:ℝ)))
    (fun a _=>sharpPrefix_weight_nonneg a) hl hr hA (sharpSuperLogMoment 0)
    (sharpSuperLogMoment β) hL (by simpa only [Lβ,mul_assoc] using hLβ)
  simpa only [β,mul_assoc] using h

theorem sharpSuperFourier_group_mixing_uniform (n : ℕ) (hn : 2≤n) (M : Finset ℕ)
    (hM : ∀ a∈M,0<a) (p : ℝ) (hp : 2<p) :
    (∫ x in (0:ℝ)..1,sharpGroupMixingError n M sharpFourierWeight p x)≤
      sharpSuperPrefixMixingConst p/(n:ℝ) := by
  refine (sharpSuperGroupMixingError_integral n hn M sharpFourierWeight p hp hM
    (fun a _=>sharpPrefix_weight_nonneg a) (sharpSuperWeight_sum_le_one M hM)).trans ?_
  have hmoment := pairTailMoment_le n hn (p-1) (by linarith)
  have hC : 0≤4+(p+1)*(2:ℝ)^(p-1) := by
    have hp0 : 0≤p+1 := by linarith
    positivity
  have hB : 0≤2*sharpSuperLogMoment 0+4*sharpSuperLogMoment (1-1/(p-1)) := by
    have h1 := sharpSuperLogMoment_nonneg 0
    have h2 := sharpSuperLogMoment_nonneg (1-1/(p-1))
    positivity
  calc
    _ ≤ (4+(p+1)*2^(p-1))*pairTailMoment n (p-1)*
      (2*sharpSuperLogMoment 0+4*sharpSuperLogMoment (1-1/(p-1))) :=
      mul_le_mul_of_nonneg_left (sharpSuperFourier_pairBudget M hM p hp)
        (mul_nonneg hC (pairTailMoment_nonneg n (p-1)))
    _ ≤ (4+(p+1)*2^(p-1))*(scalarTailMassConst (p-1)/(n:ℝ))*
      (2*sharpSuperLogMoment 0+4*sharpSuperLogMoment (1-1/(p-1))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmoment hC) hB
    _ = _ := by unfold sharpSuperPrefixMixingConst;ring

theorem sharpSuperWeightedGroupMixing_integral (n : ℕ) (hn : 2≤n) (M : Finset ℕ)
    (hM : ∀ a∈M,0<a) (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G)
    (hfull : IntegrableOn (fun x=>ψ x*|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p)
      (Icc (0:ℝ) 1) volume) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p)-
      ∑ r∈sharpGroupRoots M,(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|sharpGroupValue n M sharpFourierWeight r x|^p))≤
      G*(sharpSuperPrefixMixingConst p/(n:ℝ)) := by
  classical
  let F (x : ℝ) := ψ x*|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p
  let U (r x : ℝ) := ψ x*|sharpGroupValue n M sharpFourierWeight r x|^p
  let D (x : ℝ) := (n:ℝ)*(F x-∑ r∈sharpGroupRoots M,U r x)
  let E (x : ℝ) := sharpGroupMixingError n M sharpFourierWeight p x
  have hUI (r : ℝ) : IntegrableOn (U r) (Icc (0:ℝ) 1) volume :=
    sharpGroupValue_power_mul_integrableOn n hn M sharpFourierWeight r hM p (by linarith) ψ hψ G hG hb
  have hDI : IntegrableOn D (Icc (0:ℝ) 1) volume := by
    unfold D
    exact (hfull.sub (integrable_finsetSum _ (fun r _=>hUI r))).const_mul _
  have hEI' : IntegrableOn E (Icc (0:ℝ) 1) volume := by
    let W (a b : ℕ) (x : ℝ) := sharpFourierWeight a*sharpFourierWeight b*
      superSelectedDensity n a b (p-1) x
    let H (x : ℝ) := (4+(p+1)*2^(p-1))*∑ a∈M,∑ b∈M,W a b x
    have hW (a b : ℕ) (ha : a∈M) (hb' : b∈M) : IntegrableOn (W a b) (Icc (0:ℝ) 1) volume := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      exact (superSelectedDensity_intervalIntegrable_unit n a b hn (hM a ha) (hM b hb') (p-1) (by linarith)).const_mul _
    have hHI : IntegrableOn H (Icc (0:ℝ) 1) volume :=
      (integrable_finsetSum M (fun a ha=>integrable_finsetSum M (fun b hb'=>hW a b ha hb'))).const_mul _
    apply hHI.mono' (sharpGroupMixingError_measurable n M sharpFourierWeight p).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold sharpGroupMixingError;positivity)]
    exact sharpSuperGroupMixingError_bound n M sharpFourierWeight p hp hM
      (fun a _=>sharpPrefix_weight_nonneg a) (sharpSuperWeight_sum_le_one M hM) x hx
  have hpoint (x : ℝ) : |D x|≤G*E x := by
    unfold D E F U sharpGroupMixingError
    rw [←Finset.mul_sum,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (n:ℝ)*(G*abs (|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p-
          ∑ r∈sharpGroupRoots M,|sharpGroupValue n M sharpFourierWeight r x|^p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hI : (∫ x in (0:ℝ)..1,|D x|)≤G*(∫ x in (0:ℝ)..1,E x) := by
    rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have hdi : IntegrableOn (fun x=>|D x|) (Icc (0:ℝ) 1) volume := hDI.abs
    have hei : IntegrableOn (fun x=>G*E x) (Icc (0:ℝ) 1) volume := hEI'.const_mul G
    exact integral_mono_ae (hdi.mono_set Ioc_subset_Icc_self) (hei.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall hpoint)
  have he : (∫ x in (0:ℝ)..1,D x)=
      (n:ℝ)*(∫ x in (0:ℝ)..1,F x)-∑ r∈sharpGroupRoots M,(n:ℝ)*(∫ x in (0:ℝ)..1,U r x) := by
    have hsum : IntegrableOn (fun x=>∑ r∈sharpGroupRoots M,U r x) (Icc (0:ℝ) 1) volume :=
      integrable_finsetSum _ (fun r _=>hUI r)
    unfold D
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
      integral_sub (hfull.mono_set Ioc_subset_Icc_self) (hsum.mono_set Ioc_subset_Icc_self),
      integral_finsetSum _ (fun r _=>(hUI r).mono_set Ioc_subset_Icc_self),mul_sub,Finset.mul_sum]
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rfl
  change abs ((n:ℝ)*(∫ x in (0:ℝ)..1,F x)-∑ r∈sharpGroupRoots M,(n:ℝ)*(∫ x in (0:ℝ)..1,U r x))≤_
  rw [←he]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans (hI.trans ?_)
  exact mul_le_mul_of_nonneg_left (sharpSuperFourier_group_mixing_uniform n hn M hM p hp) hG

/-- Actual finite centered-Fourier prefix mixing: O(1/n) uniform in cutoff. -/
theorem sharpSuperWeightedPrefixMixing (n M : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|centeredErrorPrefix n M x|^p)-
      ∑ r∈adaptiveCenters M,sharpPrefixActualGroupTest n M p ψ r)≤
      G*sharpSuperPrefixMixingConst p/(n:ℝ) := by
  classical
  let P := sharpPositivePrefix M
  let w := sharpFourierWeight
  have hP : ∀ a∈P,0<a := fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1
  have hfull : IntegrableOn (fun x=>ψ x*|∑ a∈P,w a*cosTailError n ((a:ℝ)*x)|^p) (Icc (0:ℝ) 1) volume := by
    simp_rw [show ∀ x,(∑ a∈P,w a*cosTailError n ((a:ℝ)*x))=-centeredErrorPrefix n M x from sharpPrefix_signed_fourier n M,abs_neg]
    exact centeredErrorPrefix_power_mul_integrableOn n M hn p (by linarith) 0 1 zero_le_one ψ hψ G hG hb
  have h := sharpSuperWeightedGroupMixing_integral n hn P hP p hp ψ hψ G hG hb hfull
  simp_rw [show ∀ x,(∑ a∈P,sharpFourierWeight a*cosTailError n ((a:ℝ)*x))=-centeredErrorPrefix n M x from sharpPrefix_signed_fourier n M,abs_neg] at h
  have hroot : sharpGroupRoots P=(adaptiveCenters M).image (fun r=>Int.fract (rationalCycleReal r)) :=
    sharpGroupRoots_prefix_eq M
  rw [hroot,Finset.sum_image (fun r _ s _ h=>sharpRationalCycle_fract_injective h)] at h
  refine h.trans_eq ?_
  ring

#print axioms sharpSuperFourier_pairBudget
#print axioms sharpSuperFourier_group_mixing_uniform
#print axioms sharpSuperWeightedGroupMixing_integral
#print axioms sharpSuperWeightedPrefixMixing
end SineSquareTail
