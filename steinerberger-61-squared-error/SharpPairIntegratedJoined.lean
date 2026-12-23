/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
import Mathlib.MeasureTheory.Function.Floor
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP

def pairTailAbs (n a : ℕ) (x : ℝ) : ℝ := |cosTailError n ((a:ℝ)*x)|

def pairTailL1 (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, |cosTailError n x|

theorem cosErrorPower_one_eq_abs (n : ℕ) (x : ℝ) :
    cosErrorPower n 1 x=|cosTailError n x| := by simp [cosErrorPower,cosTailError]

theorem pairTailL1_bound (n : ℕ) (hn : 2≤n) :
    pairTailL1 n≤2*((logSinRateConst+2)*(2/(n:ℝ))+Real.log n/(n:ℝ)) := by
  unfold pairTailL1
  simp_rw [← cosErrorPower_one_eq_abs]
  exact cosErrorPower_one_moment_unit_upper n hn

theorem pairTailL1_nonneg (n : ℕ) : 0≤pairTailL1 n := by
  unfold pairTailL1
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun _ _ => abs_nonneg _

theorem pairTailAbs_integrableOn_Icc (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (l r : ℝ) (hlr : l≤r) :
    IntegrableOn (pairTailAbs n a) (Icc l r) volume := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hh := ((cosErrorPower_periodic n 1).intervalIntegrable₀ one_ne_zero
    (cosErrorPower_integral_unit n hn 1 zero_lt_one).1 ((a:ℝ)*l) ((a:ℝ)*r)).comp_mul_left (c := (a:ℝ))
  have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n 1 ((a:ℝ)*x)) volume l r := by
    convert hh using 1 <;> field_simp [haR.ne']
  simp_rw [cosErrorPower_one_eq_abs] at hI
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).1 hI

theorem pairTailAbs_integral_unit (n a : ℕ) (hn : 2≤n) (ha : 0<a) :
    (∫ x in (0:ℝ)..1, pairTailAbs n a x)=pairTailL1 n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h := cosErrorPower_integral_dilate n hn 1 zero_lt_one m
  simp_rw [cosErrorPower_one_eq_abs] at h
  simpa only [pairTailAbs,pairTailL1,Nat.cast_succ] using h

theorem nearestPairCell_eq_Icc (a j : ℕ) :
    nearestPairCell a j =
      Icc ((j:ℝ)/(a:ℝ)-1/(2*(a:ℝ))) ((j:ℝ)/(a:ℝ)+1/(2*(a:ℝ))) := by
  ext x
  simp only [nearestPairCell,Set.mem_ofPred_eq,abs_le,Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem nearestPairCell_measurable (a j : ℕ) : MeasurableSet (nearestPairCell a j) := by
  rw [nearestPairCell_eq_Icc]
  exact measurableSet_Icc

theorem pairTailAbs_integrableOn_cell (n a j : ℕ) (hn : 2≤n) (ha : 0<a) :
    IntegrableOn (pairTailAbs n a) (nearestPairCell a j) volume := by
  rw [nearestPairCell_eq_Icc]
  apply pairTailAbs_integrableOn_Icc n a hn ha
  have haR : 0<(a:ℝ) := by positivity
  linarith [show 0≤1/(2*(a:ℝ)) by positivity]

/-- Each full nearest-grid cell has exactly one period's local absolute mass,
scaled by 1/a. Boundary cells may be intersected with the unit interval. -/
theorem pairTailAbs_integral_cell (n a j : ℕ) (ha : 0<a) :
    (∫ x in nearestPairCell a j, pairTailAbs n a x)=pairTailL1 n/(a:ℝ) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  let l : ℝ := (j:ℝ)/(a:ℝ)-1/(2*(a:ℝ))
  let r : ℝ := (j:ℝ)/(a:ℝ)+1/(2*(a:ℝ))
  have hlr : l≤r := by dsimp [l,r]; linarith [show 0≤1/(2*(a:ℝ)) by positivity]
  rw [nearestPairCell_eq_Icc]
  change (∫ x in Icc l r, pairTailAbs n a x)=_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr]
  unfold pairTailAbs pairTailL1
  rw [intervalIntegral.integral_comp_mul_left (fun y=> |cosTailError n y|) haR.ne']
  have hperiod : Function.Periodic (fun y => |cosTailError n y|) 1 := by
    intro y
    exact congrArg abs ((cosTailError_periodic_exact n) y)
  have hr : (a:ℝ)*r=(a:ℝ)*l+1 := by dsimp [l,r]; field_simp; ring
  rw [hr,hperiod.intervalIntegral_add_eq ((a:ℝ)*l) 0,zero_add,smul_eq_mul]
  ring

#print axioms pairTailAbs_integral_cell
#print axioms pairTailL1_bound
end SineSquareTail

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP

def pairBranchMajorant (n a b : ℕ) (x : ℝ) : ℝ :=
    pairTailAbs n b x/(2*(a:ℝ)) +
      ∑ j∈(range a).erase 0,
        (nearestPairCell a j).indicator
          (fun y => pairTailAbs n a y/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))) x

def pairFirstMomentDensity (n a b : ℕ) (x : ℝ) : ℝ :=
  (n:ℝ)*circleGap x*pairTailAbs n a x*pairTailAbs n b x

theorem pairBranchMajorant_nonneg (n a b : ℕ) (x : ℝ) :
    0≤pairBranchMajorant n a b x := by
  unfold pairBranchMajorant pairTailAbs
  apply add_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro j hj
  by_cases h : x∈nearestPairCell a j
  · rw [indicator_of_mem h]
    exact div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (circleGap_bounds _).1)
  · rw [indicator_of_notMem h]

theorem pairFirstMomentDensity_nonneg (n a b : ℕ) (x : ℝ) :
    0≤pairFirstMomentDensity n a b x := by
  unfold pairFirstMomentDensity pairTailAbs
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (circleGap_bounds _).1) (abs_nonneg _)) (abs_nonneg _)

theorem pairFirstMomentDensity_swap (n a b : ℕ) (x : ℝ) :
    pairFirstMomentDensity n a b x=pairFirstMomentDensity n b a x := by
  unfold pairFirstMomentDensity
  ring

theorem pairBranch_bound_pointwise (n a b : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (x : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (hclosest : circleGap ((a:ℝ)*x)/(a:ℝ)≤circleGap ((b:ℝ)*x)/(b:ℝ)) :
    pairFirstMomentDensity n a b x≤pairBranchMajorant n a b x := by
  obtain ⟨j,hja,hnear⟩ := nearest_grid_actual a ha x hx
  have hsum : 0≤∑ j∈(range a).erase 0,
    (nearestPairCell a j).indicator
      (fun y => pairTailAbs n a y/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))) x := by
    apply Finset.sum_nonneg
    intro k hk
    by_cases h : x∈nearestPairCell a k
    · rw [indicator_of_mem h]
      exact div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (circleGap_bounds _).1)
    · rw [indicator_of_notMem h]
  by_cases h : j=0 ∨ j=a
  · calc
      _ ≤ pairTailAbs n b x/(2*(a:ℝ)) := pair_common_pointwise n a b j hn ha x h hnear
      _ ≤ _ := by unfold pairBranchMajorant; linarith
  · have hj : 0<j := by omega
    have hjlt : j<a := by omega
    have hmem : j∈(range a).erase 0 := mem_erase.mpr ⟨hj.ne',mem_range.mpr hjlt⟩
    have hcell := nearestGrid_in_cell a j ha x hnear
    have hbound := pair_noncommon_pointwise n a b j hn ha hb hc hj hjlt x hnear hclosest
    have hterm : pairTailAbs n a x/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))≤
       ∑ k∈(range a).erase 0,
        (nearestPairCell a k).indicator
          (fun y=>pairTailAbs n a y/(2*circleGap ((b:ℝ)*(k:ℝ)/(a:ℝ)))) x := by
      rw [← indicator_of_mem hcell (fun y=>pairTailAbs n a y/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))))]
      apply Finset.single_le_sum _ hmem
      intro k hk
      by_cases h : x∈nearestPairCell a k
      · rw [indicator_of_mem h]
        exact div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (circleGap_bounds _).1)
      · rw [indicator_of_notMem h]
    calc
      _ ≤ pairTailAbs n a x/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))) := hbound
      _ ≤ _ := by
        unfold pairBranchMajorant
        exact hterm.trans (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (by positivity : 0≤2*(a:ℝ))))

theorem pair_density_majorized (n a b : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    pairFirstMomentDensity n a b x≤pairBranchMajorant n a b x+pairBranchMajorant n b a x := by
  rcases le_total (circleGap ((a:ℝ)*x)/(a:ℝ)) (circleGap ((b:ℝ)*x)/(b:ℝ)) with hh|hh
  · exact (pairBranch_bound_pointwise n a b hn ha hb hc x hx hh).trans (le_add_of_nonneg_right (pairBranchMajorant_nonneg n b a x))
  · rw [pairFirstMomentDensity_swap]
    exact (pairBranch_bound_pointwise n b a hn hb ha hc.symm x hx hh).trans (le_add_of_nonneg_left (pairBranchMajorant_nonneg n a b x))

theorem pairBranch_integrable (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (pairBranchMajorant n a b) (Icc (0:ℝ) 1) volume := by
  unfold pairBranchMajorant
  apply Integrable.add ((pairTailAbs_integrableOn_Icc n b hn hb 0 1 zero_le_one).div_const _)
  apply integrable_finsetSum
  intro j hj
  have hi : Integrable ((nearestPairCell a j).indicator
      (fun y=>pairTailAbs n a y/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))))) volume :=
    (integrable_indicator_iff (nearestPairCell_measurable a j)).2
      ((pairTailAbs_integrableOn_cell n a j hn ha).div_const _)
  exact hi.restrict

theorem pairBranch_cell_integral_le (n a b j : ℕ) (hn : 2≤n) (ha : 0<a) :
    (∫ x in Icc (0:ℝ) 1, (nearestPairCell a j).indicator
      (fun y=>pairTailAbs n a y/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))) x) ≤
      pairTailL1 n/(a:ℝ)/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))) := by
  rw [MeasureTheory.integral_indicator (nearestPairCell_measurable a j)]
  rw [Measure.restrict_restrict (nearestPairCell_measurable a j)]
  refine (setIntegral_mono_set ((pairTailAbs_integrableOn_cell n a j hn ha).div_const _)
      (Eventually.of_forall fun x=>div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (circleGap_bounds _).1))
      (Eventually.of_forall fun x hx=>hx.1)).trans ?_
  rw [MeasureTheory.integral_div,pairTailAbs_integral_cell n a j ha]

theorem pairBranch_integral_le (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    (∫ x in Icc (0:ℝ) 1, pairBranchMajorant n a b x) ≤
      pairTailL1 n*(1/(2*(a:ℝ)) + 1+Real.log a) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hi (j : ℕ) : Integrable ((nearestPairCell a j).indicator
      (fun x=>pairTailAbs n a x/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ))))) volume :=
    (integrable_indicator_iff (nearestPairCell_measurable a j)).2
      ((pairTailAbs_integrableOn_cell n a j hn ha).div_const _)
  unfold pairBranchMajorant
  rw [integral_add ((pairTailAbs_integrableOn_Icc n b hn hb 0 1 zero_le_one).div_const _)
    (integrable_finsetSum _ (fun j hj=> (hi j).restrict)),integral_finsetSum _ (fun j hj=> (hi j).restrict),
    MeasureTheory.integral_div,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,pairTailAbs_integral_unit n b hn hb]
  refine (add_le_add_right (Finset.sum_le_sum fun j hj=>pairBranch_cell_integral_le n a b j hn ha) _).trans ?_
  have he : (∑ j∈(range a).erase 0, pairTailL1 n/(a:ℝ)/(2*circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))) =
      (pairTailL1 n/(2*(a:ℝ)))*∑ j∈(range a).erase 0, (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  have ht := mul_le_mul_of_nonneg_left (actualCoprimeResidue_one_le a b ha hc)
    (div_nonneg (pairTailL1_nonneg n) (by positivity : 0≤2*(a:ℝ)))
  calc
    _ ≤ pairTailL1 n/(2*(a:ℝ))+(pairTailL1 n/(2*(a:ℝ)))*(2*(a:ℝ)*(1+Real.log a)) := add_le_add_right ht _
    _ = _ := by field_simp; ring

/-- Sharp logarithmic growth in the frequencies for the normalized first
moment of the actual scalar cosine-tail pair. -/
theorem actual_coprime_pair_firstMoment (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) :
    (∫ x in (0:ℝ)..1, pairFirstMomentDensity n a b x) ≤
      pairTailL1 n*(3+Real.log a+Real.log b) := by
  have hMa := pairBranch_integrable n a b hn ha hb
  have hMb := pairBranch_integrable n b a hn hb ha
  have hsum : IntegrableOn (fun x=>pairBranchMajorant n a b x+pairBranchMajorant n b a x) (Icc (0:ℝ) 1) volume := hMa.add hMb
  have hmes : Measurable (pairFirstMomentDensity n a b) := by
    have hf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
    unfold pairFirstMomentDensity pairTailAbs circleGap cosTailError cosHarmonic
    fun_prop
  have hi : IntegrableOn (pairFirstMomentDensity n a b) (Icc (0:ℝ) 1) volume := by
    apply hsum.mono' hmes.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (pairFirstMomentDensity_nonneg n a b x)]
    exact pair_density_majorized n a b (by omega) ha hb hc x hx
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  have h := setIntegral_mono_on hi hsum measurableSet_Icc
      (fun x hx=>pair_density_majorized n a b (by omega) ha hb hc x hx)
  refine h.trans ?_
  rw [integral_add hMa hMb]
  refine (add_le_add (pairBranch_integral_le n a b hn ha hb hc)
    (pairBranch_integral_le n b a hn hb ha hc.symm)).trans ?_
  have h1 : (1:ℝ)≤a := by exact_mod_cast ha
  have h2 : (1:ℝ)≤b := by exact_mod_cast hb
  have hA : 1/(2*(a:ℝ))≤1/2 := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have hB : 1/(2*(b:ℝ))≤1/2 := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have hG := mul_le_mul_of_nonneg_left
    (show 1/(2*(a:ℝ))+1+Real.log a+(1/(2*(b:ℝ))+1+Real.log b)≤3+Real.log a+Real.log b by linarith)
    (pairTailL1_nonneg n)
  linarith

#print axioms pairBranch_integral_le
#print axioms actual_coprime_pair_firstMoment
end SineSquareTail
