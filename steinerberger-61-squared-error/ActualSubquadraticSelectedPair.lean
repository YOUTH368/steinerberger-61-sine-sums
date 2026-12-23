/- SPDX-License-Identifier: MIT -/
import ActualSubquadraticPairGlobal
import SubquadraticPairCoverGeometry
import SharpNearestRootSelector
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

/-- The deterministic noncommon mode-pair set on the circle. -/
def sharpNoncommonSet (a b : ℕ) : Set ℝ :=
  {x | sharpNearestCycle a x ≠ sharpNearestCycle b x}

theorem sharpNoncommonSet_measurable (a b : ℕ) : MeasurableSet (sharpNoncommonSet a b) :=
  (measurableSet_eq_fun (sharpNearestCycle_measurable a) (sharpNearestCycle_measurable b)).compl

theorem sharpNoncommonSet_covered (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    subquadraticPairCovered a b (Icc (0:ℝ) 1 ∩ sharpNoncommonSet a b) := by
  unfold subquadraticPairCovered
  have hs : MeasurableSet (Icc (0:ℝ) 1 ∩ sharpNoncommonSet a b) :=
    measurableSet_Icc.inter (sharpNoncommonSet_measurable a b)
  filter_upwards [ae_restrict_mem hs,ae_mono Measure.restrict_le_self (sharpGrid_gap_regular_ae a ha),
    ae_mono Measure.restrict_le_self (sharpGrid_gap_regular_ae b hb)] with x hx hga hgb
  obtain ⟨j,hja,hjLift,hnearA⟩ := sharpNearestLift_unit_numerator a ha x hx.1
  obtain ⟨k,hkb,hkLift,hnearB⟩ := sharpNearestLift_unit_numerator b hb x hx.1
  have hnc : ¬((j=0∨j=a)∧(k=0∨k=b)) := by
    rintro ⟨hj,hk⟩
    exact hx.2 ((sharpNearestCycle_eq_zero_of_endpoint a j ha x hjLift hj).trans
      (sharpNearestCycle_eq_zero_of_endpoint b k hb x hkLift hk).symm)
  rcases selected_noncommon_has_internal_nearer a b j k ha hb hja hkb x hx.1
      hnearA hnearB hnc hga.1 hgb.1 hga.2 hgb.2 with h|h
  · exact Or.inl ⟨j,h.1,h.2.1,h.2.2.1,hnearA,h.2.2.2⟩
  · exact Or.inr ⟨k,h.1,h.2.1,h.2.2.1,hnearB,h.2.2.2⟩

def actualSelectedPairDensity (n a b : ℕ) (r x : ℝ) : ℝ :=
  (sharpNoncommonSet a b).indicator
    (fun y => (n:ℝ)*(|cosTailError n ((a:ℝ)*y)| * |cosTailError n ((b:ℝ)*y)|)^r) x

theorem actualSelectedPairDensity_measurable (n a b : ℕ) (r : ℝ) :
    Measurable (actualSelectedPairDensity n a b r) := by
  unfold actualSelectedPairDensity
  apply Measurable.indicator _ (sharpNoncommonSet_measurable a b)
  unfold cosTailError Stein61.cosHarmonic
  fun_prop

theorem actualSelectedPairDensity_periodic (n a b : ℕ) (ha : 0<a) (hb : 0<b) (r : ℝ) :
    Function.Periodic (actualSelectedPairDensity n a b r) 1 := by
  intro x
  have hA : cosTailError n ((a:ℝ)*(x+1))=cosTailError n ((a:ℝ)*x) := by
    rw [show (a:ℝ)*(x+1)=(a:ℝ)*x+(a:ℝ) by ring]
    simpa using (cosTailError_periodic_exact n).nat_mul a ((a:ℝ)*x)
  have hB : cosTailError n ((b:ℝ)*(x+1))=cosTailError n ((b:ℝ)*x) := by
    rw [show (b:ℝ)*(x+1)=(b:ℝ)*x+(b:ℝ) by ring]
    simpa using (cosTailError_periodic_exact n).nat_mul b ((b:ℝ)*x)
  unfold actualSelectedPairDensity sharpNoncommonSet
  simp only [indicator,mem_ofPred_eq,sharpNearestCycle_periodic a ha x,
    sharpNearestCycle_periodic b hb x,hA,hB]

theorem actualSelectedPairDensity_integral_coprime (n a b : ℕ) (hn : 0<n)
    (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b) (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    (∫ x in (0:ℝ)..1,actualSelectedPairDensity n a b r x)≤
      (n:ℝ)^(1-2*r)*(8*(1/2:ℝ)^(1-r)/(1-r)^2) := by
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
  unfold actualSelectedPairDensity
  rw [MeasureTheory.integral_indicator (sharpNoncommonSet_measurable a b),
    Measure.restrict_restrict (sharpNoncommonSet_measurable a b),Set.inter_comm]
  exact subquadratic_pair_integral_covered n a b hn ha hb hc r hr hr1 _
    (sharpNoncommonSet_covered a b ha hb)

private theorem scalarPower_intervalIntegrable_dilate (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (p : ℝ) (hp : 0<p) (u v : ℝ) :
    IntervalIntegrable (fun x : ℝ => |cosTailError n ((a:ℝ)*x)|^p) volume u v := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hh := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
    (cosErrorPower_integral_unit n hn p hp).1 ((a:ℝ)*u) ((a:ℝ)*v)).comp_mul_left (c:=(a:ℝ))
  have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n p ((a:ℝ)*x)) volume u v := by
    convert hh using 1 <;> field_simp [haR.ne']
  simpa only [cosErrorPower,cosTailError] using hI

theorem actualSelectedPairDensity_intervalIntegrable (n a b : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (r : ℝ) (hr : 0<r) (u v : ℝ) :
    IntervalIntegrable (actualSelectedPairDensity n a b r) volume u v := by
  let H (x : ℝ) := (n:ℝ)*(|cosTailError n ((a:ℝ)*x)|^(2*r)+
      |cosTailError n ((b:ℝ)*x)|^(2*r))/2
  have hA := scalarPower_intervalIntegrable_dilate n a hn ha (2*r) (by linarith) u v
  have hB := scalarPower_intervalIntegrable_dilate n b hn hb (2*r) (by linarith) u v
  have hHI : IntervalIntegrable H volume u v := ((hA.add hB).const_mul (n:ℝ)).div_const 2
  apply hHI.mono_fun' (actualSelectedPairDensity_measurable n a b r).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  let A := |cosTailError n ((a:ℝ)*x)|
  let B := |cosTailError n ((b:ℝ)*x)|
  have hA0 : 0≤A := abs_nonneg _
  have hB0 : 0≤B := abs_nonneg _
  have hprod : (A*B)^r≤(A^(2*r)+B^(2*r))/2 := by
    rw [Real.mul_rpow hA0 hB0,
      show 2*r=r*2 by ring,Real.rpow_mul hA0,Real.rpow_mul hB0,
      Real.rpow_two,Real.rpow_two]
    nlinarith [sq_nonneg (A^r-B^r)]
  change ‖actualSelectedPairDensity n a b r x‖≤H x
  unfold actualSelectedPairDensity
  by_cases hx : x∈sharpNoncommonSet a b
  · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    change (n:ℝ)*(A*B)^r≤(n:ℝ)*(A^(2*r)+B^(2*r))/2
    exact (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)).trans_eq (by ring)
  · rw [indicator_of_notMem hx,norm_zero]
    unfold H
    positivity

theorem actualSelectedPairDensity_fold (n g a b : ℕ) (hg : 0<g) (ha : 0<a) (hb : 0<b)
    (r x : ℝ) :
    actualSelectedPairDensity n (g*a) (g*b) r x=
      actualSelectedPairDensity n a b r ((g:ℝ)*x) := by
  have hfold : x∈sharpNoncommonSet (g*a) (g*b) ↔
      (g:ℝ)*x∈sharpNoncommonSet a b :=
    not_congr (sharpNearestCycle_eq_fold g a b hg ha hb x)
  unfold actualSelectedPairDensity
  by_cases h : x∈sharpNoncommonSet (g*a) (g*b)
  · rw [indicator_of_mem h,indicator_of_mem (hfold.mp h)]
    push_cast
    rw [show (g:ℝ)*(a:ℝ)*x=(a:ℝ)*((g:ℝ)*x) by ring,
        show (g:ℝ)*(b:ℝ)*x=(b:ℝ)*((g:ℝ)*x) by ring]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun h' => h (hfold.mpr h'))]

/-- Uniform actual noncommon pair integral for all positive frequencies:
exact selector gcd-fold discharges the previous conditional coprime bound. -/
theorem actualSelectedPairDensity_integral (n m l : ℕ) (hn : 2≤n)
    (hm : 0<m) (hl : 0<l) (r : ℝ) (hr : 0<r) (hr1 : r<1) :
    (∫ x in (0:ℝ)..1,actualSelectedPairDensity n m l r x)≤
      (n:ℝ)^(1-2*r)*(8*(1/2:ℝ)^(1-r)/(1-r)^2) := by
  let g := m.gcd l
  let a := m/g
  let b := l/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have ha : 0<a := Nat.div_pos (Nat.gcd_le_left l hm) hg
  have hb : 0<b := Nat.div_pos (Nat.gcd_le_right m hl) hg
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hga : g*a=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)
  have hgb : g*b=l := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)
  let K := actualSelectedPairDensity n a b r
  have he (x : ℝ) : actualSelectedPairDensity n m l r x=K ((g:ℝ)*x) := by
    rw [←hga,←hgb,actualSelectedPairDensity_fold n g a b hg ha hb]
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have hper : Function.Periodic K 1 := actualSelectedPairDensity_periodic n a b ha hb r
  have hI (u v : ℝ) : IntervalIntegrable K volume u v :=
    actualSelectedPairDensity_intervalIntegrable n a b hn ha hb r hr u v
  have hperiod : (∫ x in (0:ℝ)..(g:ℝ),K x)=(g:ℝ)*(∫ x in (0:ℝ)..1,K x) := by
    have h := hper.intervalIntegral_add_zsmul_eq (g:ℤ) 0 hI
    simpa only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add] using h
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left K hgR.ne',mul_zero,mul_one,hperiod,smul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ hgR.ne',one_mul]
  exact actualSelectedPairDensity_integral_coprime n a b (by omega) ha hb hab r hr hr1

#print axioms sharpNoncommonSet_covered
#print axioms actualSelectedPairDensity_integral_coprime
#print axioms actualSelectedPairDensity_fold
#print axioms actualSelectedPairDensity_integral
end SineSquareTail
