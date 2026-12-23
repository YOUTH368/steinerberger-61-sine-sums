/- SPDX-License-Identifier: MIT -/
import SharpSuperquadraticCellIntegral
import ActualSubquadraticSelectedPair
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- Points in the actual unit interval with the given nearer internal a-grid cell. -/
def superNearCell (a b j : ℕ) : Set ℝ :=
  {x | x∈Icc (0:ℝ) 1 ∧
    |x-(j:ℝ)/(a:ℝ)|=circleGap ((a:ℝ)*x)/(a:ℝ) ∧
    circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)}

theorem superNearCell_measurable (a b j : ℕ) : MeasurableSet (superNearCell a b j) := by
  have hg : Measurable circleGap := by
    unfold circleGap
    fun_prop
  have h1 : Measurable (fun x : ℝ=>|x-(j:ℝ)/(a:ℝ)|) := by fun_prop
  have h2 : Measurable (fun x : ℝ=>circleGap ((a:ℝ)*x)/(a:ℝ)) := by fun_prop
  have h3 : Measurable (fun x : ℝ=>circleGap ((b:ℝ)*x)/(b:ℝ)) := by fun_prop
  exact measurableSet_Icc.inter ((measurableSet_eq_fun h1 h2).inter (measurableSet_le h2 h3))

theorem highPairDensity_integrable_unit (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b)
    (r : ℝ) (hr : 0<r) :
    IntegrableOn (highPairDensity n a b r) (Icc (0:ℝ) 1) volume := by
  let H (x : ℝ) := (n:ℝ)*(pairTailPower n a (r+1) x+pairTailPower n b (r+1) x)
  have hH : IntegrableOn H (Icc (0:ℝ) 1) volume :=
    ((pairTailPower_integrableOn_unit n a hn ha (r+1) (by linarith)).add
      (pairTailPower_integrableOn_unit n b hn hb (r+1) (by linarith))).const_mul _
  apply hH.mono' (highPairDensity_measurable n a b r).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (highPairDensity_nonneg n a b r x)]
  let A := |cosTailError n ((a:ℝ)*x)|
  let B := |cosTailError n ((b:ℝ)*x)|
  have hA : 0≤A := abs_nonneg _
  have hB : 0≤B := abs_nonneg _
  have hp (z : ℝ) (hz : 0≤z) : z^r*z=z^(r+1) := by
    rcases eq_or_lt_of_le hz with h|h
    · rw [←h,mul_zero,Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add h,Real.rpow_one]
  have hprod : A^r*B≤A^(r+1)+B^(r+1) := by
    rcases le_total A B with hab|hba
    · have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA hab hr.le) hB
      rw [hp B hB] at h
      exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg hA _))
    · have h := mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg hA r)
      rw [hp A hA] at h
      exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hB _))
  unfold H highPairDensity pairTailPower
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

/-- The actual asymmetric noncommon product is covered by a finite
sum of nearer-cell restrictions; no disjointness of ties is needed. -/
theorem highPairDensity_integral_cover (n a b : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (r : ℝ) (hr : 1<r) :
    (∫ x in (Icc (0:ℝ) 1 ∩ sharpNoncommonSet a b),highPairDensity n a b r x)≤
      (∑ j∈Finset.Ico 1 a, pairTailMoment n r/(a:ℝ)/
        (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))))+
      (∑ j∈Finset.Ico 1 b, 2*(b:ℝ)^(-1/r)*pairTailMoment n r/
        (circleGap ((a:ℝ)*(j:ℝ)/(b:ℝ)))) := by
  let s := Icc (0:ℝ) 1 ∩ sharpNoncommonSet a b
  let F := highPairDensity n a b r
  let U := Finset.Ico 1 a
  let V := Finset.Ico 1 b
  let H (x : ℝ) := (∑ j∈U,(superNearCell a b j).indicator F x)+
                    (∑ j∈V,(superNearCell b a j).indicator F x)
  have hunit (u v j : ℕ) : superNearCell u v j⊆Icc (0:ℝ) 1 := fun x hx=>hx.1
  have hF := highPairDensity_integrable_unit n a b hn ha hb r (by linarith)
  have hFs : IntegrableOn F s volume := hF.mono_set Set.inter_subset_left
  have hi (u v j : ℕ) : Integrable ((superNearCell u v j).indicator F) volume :=
    (integrable_indicator_iff (superNearCell_measurable u v j)).2 (hF.mono_set (hunit u v j))
  have hH : Integrable H volume := (integrable_finsetSum U fun j _=>hi a b j).add
    (integrable_finsetSum V fun j _=>hi b a j)
  have hN (x : ℝ) (u v j : ℕ) : 0≤(superNearCell u v j).indicator F x := by
    by_cases h : x∈superNearCell u v j
    · rw [indicator_of_mem h]; exact highPairDensity_nonneg n a b r x
    · rw [indicator_of_notMem h]
  have hcover := sharpNoncommonSet_covered a b ha hb
  have hbound : F≤ᵐ[volume.restrict s] H := by
    unfold subquadraticPairCovered at hcover
    have hs : MeasurableSet s := measurableSet_Icc.inter (sharpNoncommonSet_measurable a b)
    filter_upwards [ae_restrict_mem hs,hcover] with x hx hcov
    rcases hcov with ⟨j,hj,hja,_,hjnear,hjclose⟩|⟨j,hj,hjb,_,hjnear,hjclose⟩
    · have hm : x∈superNearCell a b j := ⟨hx.1,hjnear,hjclose⟩
      have hJ : j∈U := Finset.mem_Ico.mpr ⟨hj,hja⟩
      have hle := Finset.single_le_sum (f:=fun k=>(superNearCell a b k).indicator F x)
        (fun k _=>hN x a b k) hJ
      rw [indicator_of_mem hm] at hle
      exact hle.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _=>hN x b a k))
    · have hm : x∈superNearCell b a j := ⟨hx.1,hjnear,hjclose⟩
      have hJ : j∈V := Finset.mem_Ico.mpr ⟨hj,hjb⟩
      have hle := Finset.single_le_sum (f:=fun k=>(superNearCell b a k).indicator F x)
        (fun k _=>hN x b a k) hJ
      rw [indicator_of_mem hm] at hle
      exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun k _=>hN x a b k))
  refine (integral_mono_ae hFs hH.integrableOn hbound).trans ?_
  have hH0 (x : ℝ) : 0≤H x := add_nonneg (Finset.sum_nonneg fun k _=>hN x a b k)
    (Finset.sum_nonneg fun k _=>hN x b a k)
  have hle : (∫ x in s,H x)≤∫ x,H x := by
    calc
      _ ≤ ∫ x in (Set.univ : Set ℝ),H x := setIntegral_mono_set hH.integrableOn (Eventually.of_forall hH0) (Eventually.of_forall fun (x:ℝ) (_ : x∈s)=>Set.mem_univ x)
      _ = _ := setIntegral_univ
  refine hle.trans ?_
  unfold H
  rw [integral_add (integrable_finsetSum U fun j _=>hi a b j) (integrable_finsetSum V fun j _=>hi b a j),
    integral_finsetSum U (fun j _=>hi a b j),integral_finsetSum V (fun j _=>hi b a j)]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    rw [MeasureTheory.integral_indicator (superNearCell_measurable a b j)]
    exact superquadratic_near_high_integral n a b j hn ha hb hc (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2 r (by linarith) _ (superNearCell_measurable a b j)
      (fun x hx=>hx.2.1) (fun x hx=>hx.2.2)
  · apply Finset.sum_le_sum
    intro j hj
    rw [MeasureTheory.integral_indicator (superNearCell_measurable b a j)]
    exact superquadratic_near_low_integral n a b j hn ha hb hc.symm (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2 r hr _ (superNearCell_measurable b a j) (hunit b a j)
      (fun x hx=>hx.2.1) (fun x hx=>hx.2.2)

#print axioms highPairDensity_integral_cover
end SineSquareTail
