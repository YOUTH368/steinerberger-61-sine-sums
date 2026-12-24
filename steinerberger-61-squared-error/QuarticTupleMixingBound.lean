/- SPDX-License-Identifier: MIT -/
import SharpSuperquadraticPairBound
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- A fourfold product whose selected rational roots are not all equal
is bounded by the sum of distinct-root cubic-linear pairs. -/
theorem four_product_noncommon_le (v root : Fin 4→ℝ)
    (h : ∃ i j,root i≠root j) :
    (∏ i,|v i|)≤∑ i,∑ j,if root i≠root j then |v i|^3*|v j| else 0 := by
  classical
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image univ (fun i : Fin 4=>|v i|) univ_nonempty
  obtain ⟨j,hj⟩ : ∃ j,root i≠root j := by
    by_contra! hh
    obtain ⟨a,b,hab⟩ := h
    exact hab ((hh a).symm.trans (hh b))
  have hprod : (∏ k,|v k|)≤|v i|^3*|v j| := by
    rw [←Finset.prod_erase_mul _ (fun k=>|v k|) (mem_univ j)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _≤∏ _k∈univ.erase j,|v i| := prod_le_prod (fun _ _=>abs_nonneg _) (fun k hk=>hmax k (mem_univ _))
      _=_ := by simp [Finset.card_erase_of_mem (mem_univ j)]
  apply hprod.trans
  calc
    _≤∑ k,if root i≠root k then |v i|^3*|v k| else 0 := by
      have hJ := single_le_sum (f:=fun k : Fin 4=>if root i≠root k then |v i|^3*|v k| else 0) (fun k _=>by split <;> positivity) (mem_univ j)
      simpa only [if_pos hj] using hJ
    _≤_ := single_le_sum (f:=fun k : Fin 4=>∑ l,if root k≠root l then |v k|^3*|v l| else 0) (fun k _=>sum_nonneg (fun l _=>by split <;> positivity)) hi

def actualQuarticTupleMix (n : ℕ) (a : Fin 4→ℕ) (x : ℝ) : ℝ :=
    if ∃ i j,sharpNearestCycle (a i) x≠sharpNearestCycle (a j) x
    then (n:ℝ)*∏ i,cosTailError n ((a i:ℝ)*x) else 0

theorem actualQuarticTupleMix_bound (n : ℕ) (a : Fin 4→ℕ) (x : ℝ) :
    |actualQuarticTupleMix n a x|≤∑ i,∑ j,superSelectedDensity n (a i) (a j) 3 x := by
  classical
  unfold actualQuarticTupleMix
  split
  · rename_i h
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Finset.abs_prod]
    have hh := mul_le_mul_of_nonneg_left (four_product_noncommon_le
      (fun i=>cosTailError n ((a i:ℝ)*x)) (fun i=>sharpNearestCycle (a i) x) h) (Nat.cast_nonneg (α:=ℝ) n)
    refine hh.trans_eq ?_
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    unfold superSelectedDensity sharpNoncommonSet
    by_cases hr : sharpNearestCycle (a i) x≠sharpNearestCycle (a j) x
    · rw [if_pos hr,indicator_of_mem hr]
      unfold highPairDensity pairTailPower
      rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      ring
    · rw [if_neg hr,indicator_of_notMem hr,mul_zero]
  · rw [abs_zero]
    exact sum_nonneg fun i _=>sum_nonneg fun j _=>by
      unfold superSelectedDensity
      by_cases h : x∈sharpNoncommonSet (a i) (a j)
      · rw [indicator_of_mem h]; exact highPairDensity_nonneg _ _ _ _ _
      · rw [indicator_of_notMem h]

theorem actualQuarticTupleMix_measurable (n : ℕ) (a : Fin 4→ℕ) :
    Measurable (actualQuarticTupleMix n a) := by
  classical
  unfold actualQuarticTupleMix
  apply Measurable.ite
  · have hs : {x : ℝ|∃ i j,sharpNearestCycle (a i) x≠sharpNearestCycle (a j) x} =
        ⋃ i,⋃ j,{x : ℝ|sharpNearestCycle (a i) x≠sharpNearestCycle (a j) x} := by ext x; simp
    rw [hs]
    exact MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun j=>
      (measurableSet_eq_fun (sharpNearestCycle_measurable _) (sharpNearestCycle_measurable _)).compl
  · unfold cosTailError Stein61.cosHarmonic
    fun_prop
  · exact measurable_const

/-- Actual p4 noncommon tuple part has a 1/n scaled integral majorant
uniform in n, with only the previously verified pair moment weights. -/
theorem actualQuarticTupleMix_integral_bound (n : ℕ) (hn : 2≤n) (a : Fin 4→ℕ) (ha : ∀i,0<a i) :
    (n:ℝ)*(∫ x in (0:ℝ)..1,|actualQuarticTupleMix n a x|)≤
       scalarTailMassConst 3*∑ i,∑ j,(2*(1+Real.log (a i:ℝ))+
        4*(a j:ℝ)^(1-1/3:ℝ)*(1+Real.log (a j:ℝ))) := by
  let F (i j : Fin 4) := superSelectedDensity n (a i) (a j) 3
  let H (x : ℝ) := ∑ i,∑ j,F i j x
  have hF (i j : Fin 4) : IntervalIntegrable (F i j) volume 0 1 :=
    superSelectedDensity_intervalIntegrable_unit n (a i) (a j) hn (ha i) (ha j) 3 (by norm_num)
  have hFsum (i : Fin 4) : IntervalIntegrable (fun x=>∑ j,F i j x) volume 0 1 := by
    have hh := IntervalIntegrable.sum univ (fun j _=>hF i j)
    rw [show (∑ j,F i j)=(fun x=>∑ j,F i j x) by funext x; rw [Finset.sum_apply]] at hh
    exact hh
  have hHI : IntervalIntegrable H volume 0 1 := by
    have hh := IntervalIntegrable.sum univ (fun i _=>hFsum i)
    rw [show (∑ i,fun x=>∑ j,F i j x)=(fun x=>∑ i,∑ j,F i j x) by funext x; rw [Finset.sum_apply]] at hh
    exact hh
  have hEI : IntegrableOn (fun x=>|actualQuarticTupleMix n a x|) (Ioc (0:ℝ) 1) volume := by
    apply hHI.1.mono' (continuous_abs.measurable.comp (actualQuarticTupleMix_measurable n a)).aestronglyMeasurable
    filter_upwards with x
    change ‖|actualQuarticTupleMix n a x|‖≤H x
    rw [Real.norm_eq_abs,abs_abs]
    exact actualQuarticTupleMix_bound n a x
  have hI : (∫ x in (0:ℝ)..1,|actualQuarticTupleMix n a x|)≤∫ x in (0:ℝ)..1,H x := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact integral_mono hEI hHI.1 (actualQuarticTupleMix_bound n a)
  have hH : (∫ x in (0:ℝ)..1,H x)=∑ i,∑ j,∫ x in (0:ℝ)..1,F i j x := by
    unfold H
    rw [intervalIntegral.integral_finsetSum (fun i _=>hFsum i)]
    apply sum_congr rfl
    intro i hi
    exact intervalIntegral.integral_finsetSum (fun j _=>hF i j)
  rw [hH] at hI
  apply (mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg _)).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have hW : 0≤2*(1+Real.log (a i:ℝ))+4*(a j:ℝ)^(1-1/3:ℝ)*(1+Real.log (a j:ℝ)) := by
    have h1 := Real.log_nonneg (show 1≤(a i:ℝ) by exact_mod_cast ha i)
    have h2 := Real.log_nonneg (show 1≤(a j:ℝ) by exact_mod_cast ha j)
    positivity
  have hh := superSelectedDensity_integral n (a i) (a j) hn (ha i) (ha j) 3 (by norm_num)
  have hM := pairTailMoment_le n hn 3 (by norm_num)
  have hn0 : (n:ℝ)≠0 := by positivity
  calc
    _≤(n:ℝ)*(pairTailMoment n 3*(2*(1+Real.log (a i:ℝ))+4*(a j:ℝ)^(1-1/3:ℝ)*(1+Real.log (a j:ℝ)))) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _≤(n:ℝ)*((scalarTailMassConst 3/(n:ℝ))*(2*(1+Real.log (a i:ℝ))+4*(a j:ℝ)^(1-1/3:ℝ)*(1+Real.log (a j:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hW) (Nat.cast_nonneg _)
    _=_ := by field_simp [hn0]

#print axioms four_product_noncommon_le
#print axioms actualQuarticTupleMix_bound
#print axioms actualQuarticTupleMix_integral_bound
end SineSquareTail
