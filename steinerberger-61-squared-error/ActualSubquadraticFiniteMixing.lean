/- SPDX-License-Identifier: MIT -/
import ActualSubquadraticSelectedPair
import SubquadraticModeMixing
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

def sharpGroupRoots (M : Finset ℕ) : Finset ℝ :=
  M.biUnion (fun a => (Finset.range a).image (fun j : ℕ => (j:ℝ)/(a:ℝ)))

theorem sharpNearestCycle_mem_groupRoots (M : Finset ℕ) (a : ℕ) (ha : 0<a) (haM : a∈M)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    sharpNearestCycle a x∈sharpGroupRoots M := by
  classical
  obtain ⟨j,hja,hjl,_⟩ := sharpNearestLift_unit_numerator a ha x hx
  unfold sharpGroupRoots
  apply Finset.mem_biUnion.mpr
  refine ⟨a,haM,?_⟩
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  by_cases h : j=a
  · apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr ha,?_⟩
    rw [sharpNearestCycle_eq_zero_of_endpoint a j ha x hjl (Or.inr h)]
    simp
  · have hjlt : j<a := lt_of_le_of_ne hja h
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_range.mpr hjlt,?_⟩
    unfold sharpNearestCycle
    rw [hjl,Int.fract_eq_self.mpr]
    exact ⟨by positivity,(div_lt_one haR).mpr (Nat.cast_lt.mpr hjlt)⟩

def sharpGroupValue (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (z x : ℝ) : ℝ :=
  ∑ a∈M,if sharpNearestCycle a x=z then w a*cosTailError n ((a:ℝ)*x) else 0

def sharpGroupMixingError (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (p x : ℝ) : ℝ :=
  (n:ℝ)*abs (|∑ a∈M,w a*cosTailError n ((a:ℝ)*x)|^p-
    ∑ z∈sharpGroupRoots M,|sharpGroupValue n M w z x|^p)

theorem sharpGroupMixingError_measurable (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (p : ℝ) :
    Measurable (sharpGroupMixingError n M w p) := by
  classical
  have hV (z : ℝ) : Measurable (sharpGroupValue n M w z) := by
    unfold sharpGroupValue
    apply Finset.measurable_sum
    intro a ha
    apply Measurable.ite (measurableSet_eq_fun (sharpNearestCycle_measurable a) measurable_const)
    · unfold cosTailError Stein61.cosHarmonic
      fun_prop
    · exact measurable_const
  unfold sharpGroupMixingError
  have hsum : Measurable (fun x : ℝ => ∑ z∈sharpGroupRoots M,|sharpGroupValue n M w z x|^p) :=
    Finset.measurable_sum _ (fun z _ => by fun_prop)
  have htail : Measurable (fun x : ℝ => ∑ a∈M,w a*cosTailError n ((a:ℝ)*x)) := by
    unfold cosTailError Stein61.cosHarmonic
    fun_prop
  fun_prop

theorem sharpGroupMixingError_bound (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (p : ℝ)
    (hp : 1<p) (hp2 : p<2) (hM : ∀ a∈M,0<a) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    sharpGroupMixingError n M w p x≤ (p*2^(p-1)+1)*
      ∑ a∈M,∑ b∈M,(|w a| * |w b|)^(p/2)*actualSelectedPairDensity n a b (p/2) x := by
  classical
  let root (a : ℕ) := sharpNearestCycle a x
  let v (a : ℕ) := w a*cosTailError n ((a:ℝ)*x)
  have hsub : M.image root⊆sharpGroupRoots M := by
    intro z hz
    obtain ⟨a,ha,haeq⟩ := Finset.mem_image.mp hz
    rw [←haeq]
    exact sharpNearestCycle_mem_groupRoots M a (hM a ha) ha x hx
  have hsum : (∑ z∈M.image root,|∑ a∈M.filter (fun a => root a=z),v a|^p)=
      ∑ z∈sharpGroupRoots M,|sharpGroupValue n M w z x|^p := by
    calc
      _ = ∑ z∈M.image root,|sharpGroupValue n M w z x|^p := by
        apply Finset.sum_congr rfl
        intro z hz
        unfold sharpGroupValue
        rw [Finset.sum_filter]
      _ = _ := Finset.sum_subset hsub (by
        intro z hz hz'
        have hnone : ∀ a∈M,root a≠z := fun a ha he => hz' (Finset.mem_image.mpr ⟨a,ha,he⟩)
        have hzero : sharpGroupValue n M w z x=0 := by
          unfold sharpGroupValue
          apply Finset.sum_eq_zero
          intro a ha
          exact if_neg (hnone a ha)
        rw [hzero,abs_zero,Real.zero_rpow (by linarith)])
  have hm := subquadratic_mode_mixing M root v p hp hp2
  dsimp only at hm
  rw [hsum] at hm
  unfold sharpGroupMixingError
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  unfold actualSelectedPairDensity sharpNoncommonSet
  by_cases he : root a=root b
  · rw [if_pos he,Set.indicator_of_notMem (by exact not_not_intro he),mul_zero,mul_zero]
  · rw [if_neg he,Set.indicator_of_mem he]
    unfold v
    rw [abs_mul,abs_mul]
    rw [show |w a| * |cosTailError n ((a:ℝ)*x)| * (|w b| * |cosTailError n ((b:ℝ)*x)|)=
        (|w a| * |w b|)*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

/-- The actual weighted finite Fourier mixing error is bounded uniformly
in the number of modes by the squared sum of weight powers. -/
theorem sharpGroupMixingError_integral (n : ℕ) (hn : 2≤n)
    (M : Finset ℕ) (w : ℕ→ℝ) (p : ℝ) (hp : 1<p) (hp2 : p<2)
    (hM : ∀ a∈M,0<a) :
    (∫ x in (0:ℝ)..1,sharpGroupMixingError n M w p x)≤
      (p*2^(p-1)+1)*((n:ℝ)^(1-p)*(8*(1/2:ℝ)^(1-p/2)/(1-p/2)^2))*
        (∑ a∈M,|w a|^(p/2))^2 := by
  classical
  let C : ℝ := p*2^(p-1)+1
  let K : ℝ := (n:ℝ)^(1-p)*(8*(1/2:ℝ)^(1-p/2)/(1-p/2)^2)
  let F (a b : ℕ) (x : ℝ) := (|w a| * |w b|)^(p/2)*actualSelectedPairDensity n a b (p/2) x
  let H (x : ℝ) := C*∑ a∈M,∑ b∈M,F a b x
  have hC : 0≤C := by unfold C;positivity
  have hr : 0<p/2 := by linarith
  have hr1 : p/2<1 := by linarith
  have hF (a b : ℕ) (ha : a∈M) (hb : b∈M) : IntervalIntegrable (F a b) volume 0 1 :=
    (actualSelectedPairDensity_intervalIntegrable n a b hn (hM a ha) (hM b hb) (p/2) hr 0 1).const_mul _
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
    exact sharpGroupMixingError_bound n M w p hp hp2 hM x ⟨hx.1.le,hx.2⟩
  have hEI : IntegrableOn (sharpGroupMixingError n M w p) (Ioc (0:ℝ) 1) volume := by
    apply hHI.1.mono' (sharpGroupMixingError_measurable n M w p).aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold sharpGroupMixingError;positivity)]
    exact hx
  have h1 : (∫ x in (0:ℝ)..1,sharpGroupMixingError n M w p x)≤∫ x in (0:ℝ)..1,H x := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono_ae hEI hHI.1 hbound
  refine h1.trans ?_
  have hI : (∫ x in (0:ℝ)..1,H x)=C*∑ a∈M,∑ b∈M,∫ x in (0:ℝ)..1,F a b x := by
    unfold H
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro a ha
      exact intervalIntegral.integral_finsetSum (fun b hb => hF a b ha hb)
    · intro a ha
      exact hFsum a ha
  rw [hI]
  have hpair (a b : ℕ) (ha : a∈M) (hb : b∈M) :
      (∫ x in (0:ℝ)..1,F a b x)≤(|w a| * |w b|)^(p/2)*K := by
    unfold F
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := actualSelectedPairDensity_integral n a b hn (hM a ha) (hM b hb) (p/2) hr hr1
    rw [show 1-2*(p/2)=1-p by ring] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
    Finset.sum_le_sum fun b hb => hpair a b ha hb) hC
  refine h2.trans_eq ?_
  have hsum : (∑ a∈M,∑ b∈M,(|w a| * |w b|)^(p/2)*K)=K*(∑ a∈M,|w a|^(p/2))^2 := by
    simp_rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [hsum]
  change C*(K*(∑ a∈M,|w a|^(p/2))^2)=C*K*(∑ a∈M,|w a|^(p/2))^2
  ring

#print axioms sharpNearestCycle_mem_groupRoots
#print axioms sharpGroupMixingError_measurable
#print axioms sharpGroupMixingError_bound
#print axioms sharpGroupMixingError_integral
end SineSquareTail
