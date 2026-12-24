/- SPDX-License-Identifier: MIT -/
import SuperquadraticModeMixing
import ActualSubquadraticFiniteMixing
import SharpSuperquadraticPairBound
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Actual selected-root group mixing for normalized nonnegative weights. -/
theorem sharpSuperGroupMixingError_bound (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ)
    (p : ℝ) (hp : 2<p) (hM : ∀ a∈M,0<a) (hw : ∀ a∈M,0≤w a)
    (htotal : ∑ a∈M,w a≤1) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    sharpGroupMixingError n M w p x≤ (4+(p+1)*2^(p-1))*
      ∑ a∈M,∑ b∈M,w a*w b*superSelectedDensity n a b (p-1) x := by
  classical
  let root (a : ℕ) := sharpNearestCycle a x
  let v (a : ℕ) := cosTailError n ((a:ℝ)*x)
  have hsub : M.image root⊆sharpGroupRoots M := by
    intro z hz
    obtain ⟨a,ha,haeq⟩ := Finset.mem_image.mp hz
    rw [←haeq]
    exact sharpNearestCycle_mem_groupRoots M a (hM a ha) ha x hx
  have hsum : (∑ z∈M.image root,|∑ a∈M.filter (fun a => root a=z),w a*v a|^p)=
      ∑ z∈sharpGroupRoots M,|sharpGroupValue n M w z x|^p := by
    calc
      _ = ∑ z∈M.image root,|sharpGroupValue n M w z x|^p := by
        apply Finset.sum_congr rfl
        intro z _
        unfold sharpGroupValue
        rw [Finset.sum_filter]
      _ = _ := Finset.sum_subset hsub (by
        intro z _ hz'
        have hnone : ∀ a∈M,root a≠z := fun a ha he => hz' (Finset.mem_image.mpr ⟨a,ha,he⟩)
        have hzero : sharpGroupValue n M w z x=0 := by
          unfold sharpGroupValue
          apply Finset.sum_eq_zero
          intro a ha
          exact if_neg (hnone a ha)
        rw [hzero,abs_zero,Real.zero_rpow (by linarith)])
  have hm := SuperquadraticMixing.superquadratic_mode_mixing M root w v p hp hw htotal
  dsimp only at hm
  rw [hsum] at hm
  unfold sharpGroupMixingError
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold superSelectedDensity sharpNoncommonSet
  by_cases he : root a=root b
  · rw [if_pos he,Set.indicator_of_notMem (by exact not_not_intro he),mul_zero,mul_zero]
  · rw [if_neg he,Set.indicator_of_mem he]
    unfold v highPairDensity pairTailPower
    ring

theorem sharpSuperSelectedDensity_nonneg (n a b : ℕ) (r x : ℝ) :
    0≤superSelectedDensity n a b r x := by
  unfold superSelectedDensity
  by_cases h : x∈sharpNoncommonSet a b
  · rw [Set.indicator_of_mem h]; exact highPairDensity_nonneg n a b r x
  · rw [Set.indicator_of_notMem h]

/-- Integrated mixing budget before the final frequency summation. -/
theorem sharpSuperGroupMixingError_integral (n : ℕ) (hn : 2≤n)
    (M : Finset ℕ) (w : ℕ→ℝ) (p : ℝ) (hp : 2<p)
    (hM : ∀ a∈M,0<a) (hw : ∀ a∈M,0≤w a) (htotal : ∑ a∈M,w a≤1) :
    (∫ x in (0:ℝ)..1,sharpGroupMixingError n M w p x)≤
      (4+(p+1)*2^(p-1))*pairTailMoment n (p-1)*
      (∑ a∈M,∑ b∈M,w a*w b*(2*(1+Real.log (a:ℝ))+
        4*(b:ℝ)^(1-1/(p-1))*(1+Real.log (b:ℝ)))) := by
  classical
  let C : ℝ := 4+(p+1)*2^(p-1)
  let F (a b : ℕ) (x : ℝ) := w a*w b*superSelectedDensity n a b (p-1) x
  let H (x : ℝ) := C*∑ a∈M,∑ b∈M,F a b x
  have hC : 0≤C := by
    unfold C
    have hp0 : 0≤p+1 := by linarith
    positivity
  have hr : 0<p-1 := by linarith
  have hF (a b : ℕ) (ha : a∈M) (hb : b∈M) : IntervalIntegrable (F a b) volume 0 1 :=
    (superSelectedDensity_intervalIntegrable_unit n a b hn (hM a ha) (hM b hb) (p-1) hr).const_mul _
  have hFsum (a : ℕ) (ha : a∈M) : IntervalIntegrable (fun x => ∑ b∈M,F a b x) volume 0 1 := by
    have h := IntervalIntegrable.sum M (fun b hb => hF a b ha hb)
    have he : (∑ b∈M,F a b) = (fun x => ∑ b∈M,F a b x) := by
      funext x
      rw [Finset.sum_apply]
    rw [he] at h
    exact h
  have hHI : IntervalIntegrable H volume 0 1 := by
    unfold H
    apply IntervalIntegrable.const_mul
    have h := IntervalIntegrable.sum M (fun a ha => hFsum a ha)
    have he : (∑ a∈M,fun x => ∑ b∈M,F a b x) = (fun x => ∑ a∈M,∑ b∈M,F a b x) := by
      funext x
      rw [Finset.sum_apply]
    rw [he] at h
    exact h
  have hbound : sharpGroupMixingError n M w p≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sharpSuperGroupMixingError_bound n M w p hp hM hw htotal x ⟨hx.1.le,hx.2⟩
  have hEI : IntegrableOn (sharpGroupMixingError n M w p) (Ioc (0:ℝ) 1) volume := by
    apply hHI.1.mono' (sharpGroupMixingError_measurable n M w p).aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold sharpGroupMixingError;positivity)]
    exact hx
  refine (show (∫ x in (0:ℝ)..1,sharpGroupMixingError n M w p x)≤∫ x in (0:ℝ)..1,H x by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono_ae hEI hHI.1 hbound).trans ?_
  have hI : (∫ x in (0:ℝ)..1,H x)=C*∑ a∈M,∑ b∈M,∫ x in (0:ℝ)..1,F a b x := by
    unfold H
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro a ha
      exact intervalIntegral.integral_finsetSum (fun b hb => hF a b ha hb)
    · intro a ha
      exact hFsum a ha
  rw [hI, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  unfold F
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (superSelectedDensity_integral n a b hn (hM a ha) (hM b hb)
    (p-1) (by linarith)) (mul_nonneg (hw a ha) (hw b hb))).trans_eq ?_
  ring

#print axioms sharpSuperGroupMixingError_bound
#print axioms sharpSuperSelectedDensity_nonneg
#print axioms sharpSuperGroupMixingError_integral
end SineSquareTail
