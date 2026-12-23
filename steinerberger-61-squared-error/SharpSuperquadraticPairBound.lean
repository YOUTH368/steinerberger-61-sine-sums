/- SPDX-License-Identifier: MIT -/
import SharpSuperquadraticPairGlobal
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global

theorem pairTailMoment_nonneg (n : ℕ) (r : ℝ) : 0≤pairTailMoment n r := by
  unfold pairTailMoment
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x _
  positivity

theorem superReciprocalSum_bound (a b : ℕ) (ha : 0<a) (hc : a.Coprime b) :
    (∑ j∈Finset.Ico 1 a, (circleGap ((b:ℝ)*(j:ℝ)/(a:ℝ)))⁻¹)≤
      2*(a:ℝ)*(1+Real.log (a:ℝ)) := by
  have he : Finset.Ico 1 a=(Finset.range a).erase 0 := by
    ext j
    simp only [Finset.mem_Ico,Finset.mem_erase,Finset.mem_range]
    omega
  rw [he]
  exact actualCoprimeResidue_one_le a b ha hc

theorem highPairDensity_integral_coprime_bound (n a b : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (r : ℝ) (hr : 1<r) :
    (∫ x in (Icc (0:ℝ) 1 ∩ sharpNoncommonSet a b),highPairDensity n a b r x)≤
      pairTailMoment n r*(2*(1+Real.log (a:ℝ))+
        4*(b:ℝ)^(1-1/r)*(1+Real.log (b:ℝ))) := by
  have hA : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hB : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have hM := pairTailMoment_nonneg n r
  have hsumA := superReciprocalSum_bound a b ha hc
  have hsumB := superReciprocalSum_bound b a hb hc.symm
  refine (highPairDensity_integral_cover n a b hn ha hb hc r hr).trans ?_
  simp_rw [div_eq_mul_inv,←Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hsumA (by positivity : 0≤pairTailMoment n r*(a:ℝ)⁻¹)
  have h2 := mul_le_mul_of_nonneg_left hsumB (by positivity : 0≤2*(b:ℝ)^(-1/r)*pairTailMoment n r)
  refine (add_le_add h1 h2).trans_eq ?_
  have he : (b:ℝ)^(-1/r)*(b:ℝ)=(b:ℝ)^(1-1/r) := by
    calc
      _ = (b:ℝ)^(-1/r)*(b:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hB,show -1/r+1=1-1/r by ring]
  calc
    _ = pairTailMoment n r*(2*(1+Real.log (a:ℝ))+
       4*((b:ℝ)^(-1/r)*(b:ℝ))*(1+Real.log (b:ℝ))) := by
      field_simp [hA.ne']; ring
    _ = _ := by rw [he]; simp only [div_eq_mul_inv]

def superSelectedDensity (n a b : ℕ) (r x : ℝ) : ℝ :=
  (sharpNoncommonSet a b).indicator (highPairDensity n a b r) x

theorem superSelectedDensity_measurable (n a b : ℕ) (r : ℝ) :
    Measurable (superSelectedDensity n a b r) :=
  (highPairDensity_measurable n a b r).indicator (sharpNoncommonSet_measurable a b)

theorem superSelectedDensity_intervalIntegrable_unit (n a b : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (r : ℝ) (hr : 0<r) :
    IntervalIntegrable (superSelectedDensity n a b r) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
  have hF := highPairDensity_integrable_unit n a b hn ha hb r hr
  unfold superSelectedDensity
  exact hF.indicator (sharpNoncommonSet_measurable a b)

theorem superSelectedDensity_periodic (n a b : ℕ) (ha : 0<a) (hb : 0<b) (r : ℝ) :
    Function.Periodic (superSelectedDensity n a b r) 1 := by
  intro x
  have hA : cosTailError n ((a:ℝ)*(x+1))=cosTailError n ((a:ℝ)*x) := by
    rw [show (a:ℝ)*(x+1)=(a:ℝ)*x+(a:ℝ) by ring]
    simpa using (cosTailError_periodic_exact n).nat_mul a ((a:ℝ)*x)
  have hB : cosTailError n ((b:ℝ)*(x+1))=cosTailError n ((b:ℝ)*x) := by
    rw [show (b:ℝ)*(x+1)=(b:ℝ)*x+(b:ℝ) by ring]
    simpa using (cosTailError_periodic_exact n).nat_mul b ((b:ℝ)*x)
  unfold superSelectedDensity sharpNoncommonSet highPairDensity pairTailPower
  simp only [indicator,mem_ofPred_eq,sharpNearestCycle_periodic a ha x,
    sharpNearestCycle_periodic b hb x,hA,hB]

theorem superSelectedDensity_fold (n g a b : ℕ) (hg : 0<g) (ha : 0<a) (hb : 0<b)
    (r x : ℝ) :
    superSelectedDensity n (g*a) (g*b) r x=
      superSelectedDensity n a b r ((g:ℝ)*x) := by
  have hfold : x∈sharpNoncommonSet (g*a) (g*b) ↔
      (g:ℝ)*x∈sharpNoncommonSet a b :=
    not_congr (sharpNearestCycle_eq_fold g a b hg ha hb x)
  unfold superSelectedDensity
  by_cases h : x∈sharpNoncommonSet (g*a) (g*b)
  · rw [indicator_of_mem h,indicator_of_mem (hfold.mp h)]
    unfold highPairDensity pairTailPower
    push_cast
    rw [show (g:ℝ)*(a:ℝ)*x=(a:ℝ)*((g:ℝ)*x) by ring,
        show (g:ℝ)*(b:ℝ)*x=(b:ℝ)*((g:ℝ)*x) by ring]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun h' => h (hfold.mpr h'))]

theorem superSelectedDensity_integral_coprime (n a b : ℕ) (hn : 2≤n)
    (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (r : ℝ) (hr : 1<r) :
    (∫ x in (0:ℝ)..1,superSelectedDensity n a b r x)≤
      pairTailMoment n r*(2*(1+Real.log (a:ℝ))+
        4*(b:ℝ)^(1-1/r)*(1+Real.log (b:ℝ))) := by
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
  unfold superSelectedDensity
  rw [MeasureTheory.integral_indicator (sharpNoncommonSet_measurable a b),
    Measure.restrict_restrict (sharpNoncommonSet_measurable a b),Set.inter_comm]
  exact highPairDensity_integral_coprime_bound n a b hn ha hb hc r hr

/-- Uniform mixed estimate for actual positive frequencies, reduced exactly by gcd. -/
theorem superSelectedDensity_integral (n m l : ℕ) (hn : 2≤n)
    (hm : 0<m) (hl : 0<l) (r : ℝ) (hr : 1<r) :
    (∫ x in (0:ℝ)..1,superSelectedDensity n m l r x)≤
      pairTailMoment n r*(2*(1+Real.log (m:ℝ))+
        4*(l:ℝ)^(1-1/r)*(1+Real.log (l:ℝ))) := by
  let g := m.gcd l
  let a := m/g
  let b := l/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have ha : 0<a := Nat.div_pos (Nat.gcd_le_left l hm) hg
  have hb : 0<b := Nat.div_pos (Nat.gcd_le_right m hl) hg
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hga : g*a=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)
  have hgb : g*b=l := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)
  let K := superSelectedDensity n a b r
  have he (x : ℝ) : superSelectedDensity n m l r x=K ((g:ℝ)*x) := by
    rw [←hga,←hgb,superSelectedDensity_fold n g a b hg ha hb]
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have hper : Function.Periodic K 1 := superSelectedDensity_periodic n a b ha hb r
  have hI (u v : ℝ) : IntervalIntegrable K volume u v :=
    hper.intervalIntegrable₀ one_ne_zero (superSelectedDensity_intervalIntegrable_unit n a b hn ha hb r (by linarith)) u v
  have hperiod : (∫ x in (0:ℝ)..(g:ℝ),K x)=(g:ℝ)*(∫ x in (0:ℝ)..1,K x) := by
    have h := hper.intervalIntegral_add_zsmul_eq (g:ℤ) 0 hI
    simpa only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add] using h
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left K hgR.ne',mul_zero,mul_one,hperiod,smul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ hgR.ne',one_mul]
  refine (superSelectedDensity_integral_coprime n a b hn ha hb hab r hr).trans ?_
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hbR : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have hmR : (a:ℝ)≤(m:ℝ) := by exact_mod_cast Nat.div_le_self m g
  have hlR : (b:ℝ)≤(l:ℝ) := by exact_mod_cast Nat.div_le_self l g
  have hβ : 0≤1-1/r := by
    have h : 1/r≤1 := (div_le_iff₀ (by linarith : 0<r)).2 (by linarith)
    linarith
  have hlogA := Real.log_le_log haR hmR
  have hlogB := Real.log_le_log hbR hlR
  have hb1 : 1≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have hlogB0 := Real.log_nonneg hb1
  have hpow := Real.rpow_le_rpow hbR.le hlR hβ
  apply mul_le_mul_of_nonneg_left _ (pairTailMoment_nonneg n r)
  exact add_le_add (by linarith) (by gcongr)

#print axioms superSelectedDensity_integral
#print axioms superSelectedDensity_intervalIntegrable_unit
end SineSquareTail
