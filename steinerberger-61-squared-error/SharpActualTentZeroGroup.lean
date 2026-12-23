/- SPDX-License-Identifier: MIT -/
import SharpTentRingScale
import SharpWeightedPrefixMixing
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier SineSharpLower

/-- The zero-selected rational group agrees with the older positive-half
zero-group prefix wherever the latter is supported, outside null ties. -/
theorem sharpActualZeroGroup_ae_eq (n M : ℕ) :
    ∀ᵐ x : ℝ ∂volume,x∈Icc (0:ℝ) (1/2) →
      sharpGroupValue n (sharpPositivePrefix M) sharpFourierWeight 0 x=zeroGroupPrefix n M x := by
  classical
  let P := sharpPositivePrefix M
  have hP : ∀ a∈P,0<a := fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1
  have hreg (a : ℕ) (ha : a∈P) : ∀ᵐ x : ℝ ∂volume,circleGap ((a:ℝ)*x)<1/2 := by
    filter_upwards [sharpGrid_gap_regular_ae a (hP a ha)] with x hx
    exact hx.2
  have hAll : ∀ᵐ x : ℝ ∂volume,∀ a∈P,circleGap ((a:ℝ)*x)<1/2 :=
    P.eventually_all.2 hreg
  filter_upwards [hAll] with x hx hwin
  have hh : |x|≤1/2 := by rw [abs_of_nonneg hwin.1];exact hwin.2
  have h := sharpGroupValue_local n P sharpFourierWeight 0 x hh hP (by simpa only [zero_add] using hx)
  simp only [Int.fract_zero,zero_add,mul_zero] at h
  change sharpGroupValue n P sharpFourierWeight 0 x=_
  rw [h]
  unfold P sharpPositivePrefix zeroGroupPrefix
  rw [Finset.sum_image (fun _ _ _ _ he=>Nat.succ.inj he),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show Nat.succ a=a+1 by omega,sharpFourierWeight_shift]
  simp only [Nat.cast_add,Nat.cast_one]
  have hz : (0:ℝ)∈Set.range (Int.cast : ℤ→ℝ) := ⟨0,by norm_num⟩
  have hax : 0≤((a:ℝ)+1)*x := mul_nonneg (by positivity) hwin.1
  rw [abs_of_nonneg hax]
  have hc : (4/Real.pi)*sineWeight a=coeff a := by unfold sineWeight coeff;rw [div_mul_div_comm];norm_num
  rw [hc]
  simp [hz]

theorem zeroGroupPrefix_zero_exterior (n M : ℕ) (x : ℝ) (hx : 1/2<x) :
    zeroGroupPrefix n M x=0 := by
  classical
  unfold zeroGroupPrefix
  apply Finset.sum_eq_zero
  intro a ha
  have hh := (Finset.mem_filter.mp ha).2
  have hA : 1≤(a:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hprod : x≤((a:ℝ)+1)*x := le_mul_of_one_le_left (by linarith) hA
  linarith

/-- The actual full zero-root rational group, not a separate approximate
wave model, has the positive tent-test lower contribution. -/
theorem sharpActualTentZeroGroup_lower (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p : ℝ) (hp : 1<p) (α : ℝ) (hα : 0<α) (hα1 : α≤1)
    (hnlarge : 40/α≤(n:ℝ)) :
    tentRingLowerConstant p*α^(2-p)*(n:ℝ)^(1-p)≤
      (n:ℝ)*(∫ x in (0:ℝ)..1,tentRing α x*
          |sharpGroupValue n (sharpPositivePrefix M) sharpFourierWeight 0 x|^p) := by
  let P := sharpPositivePrefix M
  have hP : ∀ a∈P,0<a := fun a ha=>(sharpPositivePrefix_mem M a).mp ha |>.1
  have hTent : Continuous (tentRing α) := by
    apply (LipschitzWith.continuous (K:=1) ?_)
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using tentRing_lip_one α x y
  have hG : 0≤α/2 := by positivity
  have hb (x : ℝ) : |tentRing α x|≤α/2 := by
    rw [abs_of_nonneg (tentRing_nonneg _ _)]
    exact tentRing_le α x hα.le
  have hI0 := zeroGroupPrefix_power_mul_integrable n M hn p hp α hα.le
  have hIG := sharpGroupValue_power_mul_integrableOn n hn P sharpFourierWeight 0 hP p hp
    (tentRing α) hTent.measurable (α/2) hG hb
  have hle : (fun x=>tentRing α x*|zeroGroupPrefix n M x|^p)≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun x=>tentRing α x*|sharpGroupValue n P sharpFourierWeight 0 x|^p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono Measure.restrict_le_self (sharpActualZeroGroup_ae_eq n M)] with x hx he
    by_cases hx2 : x≤1/2
    · have hh := he ⟨hx.1.le,hx2⟩
      rw [show sharpGroupValue n P sharpFourierWeight 0 x=zeroGroupPrefix n M x from hh]
    · rw [zeroGroupPrefix_zero_exterior n M x (lt_of_not_ge hx2),abs_zero,Real.zero_rpow (by linarith : p≠0),mul_zero]
      exact mul_nonneg (tentRing_nonneg _ _) (by positivity)
  have h := integral_mono_ae hI0.1 (hIG.mono_set Ioc_subset_Icc_self) hle
  refine (tentRing_zeroGroup_scaled_lower n M hn hM p hp α hα hα1 hnlarge).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  exact h

#print axioms sharpActualZeroGroup_ae_eq
#print axioms sharpActualTentZeroGroup_lower
end SineSquareTail
