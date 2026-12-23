/- SPDX-License-Identifier: MIT -/
import SharpGroupPowerIntegrable
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Test-weighted actual finite mixing bound. This version assumes
integrability of the full finite sum, which follows from the existing
centered-error prefix power theorem for the actual Fourier prefix. -/
theorem sharpWeightedGroupMixing_integral (n : ℕ) (hn : 2≤n) (M : Finset ℕ)
    (hM : ∀ a∈M,0<a) (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G)
    (hfull : IntegrableOn (fun x=>ψ x*|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p)
      (Icc (0:ℝ) 1) volume) :
    abs ((n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p)-
      ∑ r∈sharpGroupRoots M,(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*|sharpGroupValue n M sharpFourierWeight r x|^p))≤
      G*((p*2^(p-1)+1)*((n:ℝ)^(1-p)*(8*(1/2:ℝ)^(1-p/2)/(1-p/2)^2))*
        (∑' a : ℕ,|sharpFourierWeight a|^(p/2))^2) := by
  classical
  let F (x : ℝ) := ψ x*|∑ a∈M,sharpFourierWeight a*cosTailError n ((a:ℝ)*x)|^p
  let U (r x : ℝ) := ψ x*|sharpGroupValue n M sharpFourierWeight r x|^p
  let D (x : ℝ) := (n:ℝ)*(F x-∑ r∈sharpGroupRoots M,U r x)
  let E (x : ℝ) := sharpGroupMixingError n M sharpFourierWeight p x
  have hUI (r : ℝ) : IntegrableOn (U r) (Icc (0:ℝ) 1) volume :=
    sharpGroupValue_power_mul_integrableOn n hn M sharpFourierWeight r hM p hp ψ hψ G hG hb
  have hDI : IntegrableOn D (Icc (0:ℝ) 1) volume := by
    unfold D
    exact (hfull.sub (integrable_finsetSum _ (fun r _=>hUI r))).const_mul _
  have hEI' : IntegrableOn E (Icc (0:ℝ) 1) volume := by
    let W (a b : ℕ) (x : ℝ) := (|sharpFourierWeight a| * |sharpFourierWeight b|)^(p/2)*
      actualSelectedPairDensity n a b (p/2) x
    let H (x : ℝ) := (p*2^(p-1)+1)*∑ a∈M,∑ b∈M,W a b x
    have hW (a b : ℕ) (ha : a∈M) (hb' : b∈M) : IntegrableOn (W a b) (Icc (0:ℝ) 1) volume := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      exact (actualSelectedPairDensity_intervalIntegrable n a b hn (hM a ha) (hM b hb') (p/2) (by linarith) 0 1).const_mul _
    have hHI : IntegrableOn H (Icc (0:ℝ) 1) volume :=
      (integrable_finsetSum M (fun a ha=>integrable_finsetSum M (fun b hb'=>hW a b ha hb'))).const_mul _
    apply hHI.mono' (sharpGroupMixingError_measurable n M sharpFourierWeight p).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold sharpGroupMixingError;positivity)]
    exact sharpGroupMixingError_bound n M sharpFourierWeight p hp hp2 hM x hx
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
  exact mul_le_mul_of_nonneg_left (sharpFourier_group_mixing_uniform n hn M hM p hp hp2) hG

#print axioms sharpWeightedGroupMixing_integral
end SineSquareTail
