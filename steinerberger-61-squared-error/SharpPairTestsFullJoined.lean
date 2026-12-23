/- SPDX-License-Identifier: MIT -/
import SharpPairPointwise
import SharpPairGridAverage
import CenteredSecondJoined
import SharpPairIntegratedJoined
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral Filter
open scoped InnerProductSpace
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP SineSharpPair

def actualTailPair (n a b : ℕ) (x : ℝ) : ℝ :=
  cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)

theorem actualTailPair_periodic (n a b : ℕ) : Function.Periodic (actualTailPair n a b) 1 := by
  intro x
  unfold actualTailPair
  simp_rw [mul_add,mul_one]
  rw [← Int.cast_natCast a,cosTailError_add_int,← Int.cast_natCast b,cosTailError_add_int]

theorem actualTailPair_test_integrable (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hbψ : ∀ x, |ψ x|≤G) (l r : ℝ) :
    IntervalIntegrable (fun x=>ψ x*actualTailPair n a b x) volume l r := by
  wlog hlr : l≤r generalizing l r
  · exact (this r l (le_of_not_ge hlr)).symm
  have hi (a : ℕ) (ha : 0<a) : IntegrableOn (fun x=>|cosTailError n ((a:ℝ)*x)|^2) (Icc l r) volume := by
    have haR : 0<(a:ℝ) := by positivity
    have hh := ((cosErrorPower_periodic n 2).intervalIntegrable₀ one_ne_zero
      (cosErrorPower_integral_unit n hn 2 (by norm_num)).1 ((a:ℝ)*l) ((a:ℝ)*r)).comp_mul_left (c := (a:ℝ))
    have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n 2 ((a:ℝ)*x)) volume l r := by
      convert hh using 1 <;> field_simp [haR.ne']
    have hI' := (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).1 hI
    simpa only [cosErrorPower,cosTailError,Real.rpow_two] using hI'
  have hmaj := ((hi a ha).add (hi b hb)).const_mul (G/2)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).2
  apply hmaj.mono'
  · have hm : Measurable (fun x=>ψ x*actualTailPair n a b x) := by
      unfold actualTailPair cosTailError cosHarmonic
      fun_prop
    exact hm.aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    have hG := (abs_nonneg (ψ x)).trans (hbψ x)
    simp only [Real.norm_eq_abs,actualTailPair,abs_mul,Pi.add_apply]
    calc
      _ ≤ G*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|) :=
        mul_le_mul_of_nonneg_right (hbψ x) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hG (sq_nonneg (|cosTailError n ((a:ℝ)*x)|-|cosTailError n ((b:ℝ)*x)|))]


/-- Exact mixed scalar mass error for coprime dilations, without shifted
frequency imports. -/
theorem actualTailPair_mass (n a b : ℕ) (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, actualTailPair n a b x) -
      ((Int.gcd a b):ℝ)/(2*max (a:ℝ) b)|≤4/(n:ℝ) := by
  have hgc : Int.gcd a b=1 := by
    rw [Int.gcd_natCast_natCast]
    exact hc
  rw [hgc]
  have haR : 0<(a:ℝ) := by positivity
  have hbR : 0<(b:ℝ) := by positivity
  have hnR : 0<(n:ℝ) := by positivity
  have hmin : 0<min (a:ℝ) b := lt_min haR hbR
  have hprod : (min (a:ℝ) b)^2≤(a:ℝ)*b := by
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin.le haR.le
  have h := scaled_kernel_error hnR haR hbR hmin hprod
  have hf : ⌊(n:ℝ)/min (a:ℝ) b⌋₊=n/min a b := by
    rw [← Nat.cast_min]
    exact Nat.floor_div_eq_div _ _
  rw [hf] at h
  have he : (∫ x in (0:ℝ)..1, actualTailPair n a b x)=⟪cosineTail a n,cosineTail b n⟫_ℝ := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [intervalIntegral.integral_of_le zero_le_one,L2.inner_def]
    change (∫ x,actualTailPair n (i+1) (j+1) x ∂unitMeasure) = _
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_cosineTail_eq_neg_cosTailError i n,ae_cosineTail_eq_neg_cosTailError j n] with x hx hz
    change actualTailPair n (i+1) (j+1) x = cosineTail (j+1) n x * cosineTail (i+1) n x
    rw [hx,hz]
    simp only [actualTailPair,Nat.cast_succ]
    ring
  have hm := inner_cosineTail_mul_coprime (g:=1) (by norm_num) ha hb hc n
  simp only [one_mul] at hm
  rw [he,hm]
  have hg : min (a:ℝ) b/(2*(a:ℝ)*b)=1/(2*max (a:ℝ) b) := by
    rcases le_total (a:ℝ) b with hle|hle
    · rw [min_eq_left hle,max_eq_right hle]
      field_simp
    · rw [min_eq_right hle,max_eq_left hle]
      field_simp
  push_cast
  rw [← hg]
  have he' : (n:ℝ)*(1/(2*(a:ℝ)*b)*tail (n/min a b+1))=(n:ℝ)/(2*(a:ℝ)*b)*tail (n/min a b+1) := by ring
  rw [he']
  exact h.trans (by apply (div_le_div_iff₀ (by positivity) hnR).2; nlinarith)

theorem reducedTest_gap_bound (g : ℕ) (hg : 0<g) (ψ : ℝ→ℝ) (hp : Function.Periodic ψ 1)
    (L : ℝ) (hL : 0≤L) (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) (x : ℝ) :
    |reducedGridTest g ψ x-reducedGridTest g ψ 0|≤(L/(g:ℝ))*circleGap x := by
  obtain ⟨k,hk⟩ := circleGap_nearest_int x
  have hper := reducedGridTest_periodic g hg ψ hp
  have he : reducedGridTest g ψ (k:ℝ)=reducedGridTest g ψ 0 := by
    simpa using hper.int_mul k 0
  rw [← he,hk]
  exact reducedGridTest_lip g hg ψ L hL hLip x (k:ℝ)


#print axioms actualTailPair_mass
#print axioms actualTailPair_test_integrable
#print axioms reducedTest_gap_bound
end SineSquareTail

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP SineSharpPair

theorem actual_coprime_pair_test (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) (ψ : ℝ→ℝ) (hψ : Measurable ψ)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hbψ : ∀ x, |ψ x|≤G)
    (hgap : ∀ x, |ψ x-ψ 0|≤L*circleGap x) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n a b x)
      - ((Int.gcd a b):ℝ)/(2*max (a:ℝ) b)*ψ 0|
      ≤4*G/(n:ℝ) + L*pairTailL1 n*(3+Real.log a+Real.log b) := by
  let γ := ((Int.gcd a b):ℝ)/(2*max (a:ℝ) b)
  have hI := actualTailPair_test_integrable n a b hn ha hb ψ hψ G hbψ 0 1
  have hJ := actualTailPair_test_integrable n a b hn ha hb (fun _=>ψ 0) measurable_const G (fun _=>hbψ _) 0 1
  have hd : (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n a b x)-γ*ψ 0 =
    (n:ℝ)*(∫ x in (0:ℝ)..1,(ψ x-ψ 0)*actualTailPair n a b x) +
      ψ 0*((n:ℝ)*(∫ x in (0:ℝ)..1,actualTailPair n a b x)-γ) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hI hJ,intervalIntegral.integral_const_mul]
    ring
  rw [hd]
  have hMass := (actualTailPair_mass n a b (by omega) ha hb hc)
  have hmass : |ψ 0*((n:ℝ)*(∫ x in (0:ℝ)..1,actualTailPair n a b x)-γ)|≤4*G/(n:ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ G*(4/(n:ℝ)) := mul_le_mul (hbψ 0) hMass (abs_nonneg _) hG
      _ = _ := by ring
  have hF (x : ℝ) : |(n:ℝ)*((ψ x-ψ 0)*actualTailPair n a b x)| ≤ L*pairFirstMomentDensity n a b x := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_mul,actualTailPair,abs_mul]
    unfold pairFirstMomentDensity pairTailAbs
    have h := mul_le_mul_of_nonneg_right (hgap x)
      (show 0≤(n:ℝ)*|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)| by positivity)
    nlinarith
  have hBd := actual_coprime_pair_firstMoment n a b hn ha hb hc
  -- The majorant proof of pairFirstMomentDensity also proves its integrability.
  have hMa := pairBranch_integrable n a b hn ha hb
  have hMb := pairBranch_integrable n b a hn hb ha
  have hsum : IntegrableOn (fun x=>pairBranchMajorant n a b x+pairBranchMajorant n b a x) (Icc (0:ℝ) 1) volume := hMa.add hMb
  have hmes : Measurable (pairFirstMomentDensity n a b) := by unfold pairFirstMomentDensity pairTailAbs circleGap cosTailError cosHarmonic; fun_prop
  have hi : IntegrableOn (pairFirstMomentDensity n a b) (Icc (0:ℝ) 1) volume := by
    apply hsum.mono' hmes.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (pairFirstMomentDensity_nonneg n a b x)]
    exact pair_density_majorized n a b (by omega) ha hb hc x hx
  have hBi := ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hi).const_mul L
  have hdiff : |(n:ℝ)*(∫ x in (0:ℝ)..1,(ψ x-ψ 0)*actualTailPair n a b x)|≤
      L*pairTailL1 n*(3+Real.log a+Real.log b) := by
    rw [← intervalIntegral.integral_const_mul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (f:=fun x : ℝ => (n:ℝ)*((ψ x-ψ 0)*actualTailPair n a b x)) zero_le_one (Eventually.of_forall fun x _=>by simpa only [Real.norm_eq_abs] using hF x) hBi
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    rw [intervalIntegral.integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hBd hL]
  exact (abs_add_le _ _).trans (by linarith)

#print axioms actualTailPair_mass
#print axioms actual_coprime_pair_test
end SineSquareTail

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP SineSharpPair

theorem reducedGridTest_measurable (g : ℕ) (ψ : ℝ→ℝ) (hψ : Measurable ψ) :
    Measurable (reducedGridTest g ψ) := by
  unfold reducedGridTest
  fun_prop

/-- Each pair of arbitrary positive frequencies has a sharp first-order
logarithmic test bound. The gcd changes the test by exact averaging. -/
theorem actual_all_pair_test (n m l : ℕ) (hn : 2≤n) (hm : 0<m) (hl : 0<l)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hbψ : ∀ x, |ψ x|≤G)
    (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n m l x) -
      ((m.gcd l):ℝ)/(2*max (m:ℝ) l)*reducedGridTest (m.gcd l) ψ 0|
      ≤4*G/(n:ℝ)+L*pairTailL1 n*(3+Real.log m+Real.log l) := by
  let g := m.gcd l
  let a := m/g
  let b := l/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hgR : 0<(g:ℝ) := Nat.cast_pos.mpr hg
  have hga : g*a=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)
  have hgb : g*b=l := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)
  have ha : 0<a := Nat.div_pos (Nat.gcd_le_left l hm) hg
  have hb : 0<b := Nat.div_pos (Nat.gcd_le_right m hl) hg
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hK := actualTailPair_periodic n a b
  have hEq (x : ℝ) : actualTailPair n a b ((g:ℝ)*x)=actualTailPair n m l x := by
    unfold actualTailPair
    have h1 : (a:ℝ)*(g:ℝ)=(m:ℝ) := by exact_mod_cast (mul_comm a g).trans hga
    have h2 : (b:ℝ)*(g:ℝ)=(l:ℝ) := by exact_mod_cast (mul_comm b g).trans hgb
    rw [← mul_assoc,← mul_assoc,h1,h2]
  have hI (u v : ℝ) : IntervalIntegrable (fun x=>ψ x*actualTailPair n a b ((g:ℝ)*x)) volume u v := by
    simp_rw [hEq]
    exact actualTailPair_test_integrable n m l hn hm hl ψ hψ G hbψ u v
  have hI' (j : ℕ) (hj : j<g) : IntervalIntegrable (fun x=>ψ ((x+(j:ℝ))/(g:ℝ))*actualTailPair n a b x) volume 0 1 :=
    actualTailPair_test_integrable n a b hn ha hb _ (by fun_prop) G (fun _=>hbψ _) 0 1
  have hfold := reducedGridTest_fold g hg ψ (actualTailPair n a b) hK hI hI'
  simp_rw [hEq] at hfold
  have hTest := actual_coprime_pair_test n a b hn ha hb hab (reducedGridTest g ψ)
    (reducedGridTest_measurable g ψ hψ) G (L/(g:ℝ)) hG (by positivity)
    (reducedGridTest_abs_le g hg ψ G hG hbψ)
    (reducedTest_gap_bound g hg ψ hper L hL hLip)
  have hgc : Int.gcd a b=1 := by
    rw [Int.gcd_natCast_natCast]
    exact hab
  rw [hgc] at hTest
  simp only [Nat.cast_one] at hTest
  have hmax : max (m:ℝ) l=(g:ℝ)*max (a:ℝ) b := by
    rw [← hga,← hgb,Nat.cast_mul,Nat.cast_mul,← mul_max_of_nonneg _ _ hgR.le]
  have hcoef : (g:ℝ)/(2*max (m:ℝ) l)=(1:ℝ)/(2*max (a:ℝ) b) := by
    rw [hmax]
    have hM : 0<max (a:ℝ) b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    field_simp [hgR.ne',hM.ne']
  change |(n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n m l x) -
    (g:ℝ)/(2*max (m:ℝ) l)*reducedGridTest g ψ 0|≤_
  rw [hcoef,hfold]
  refine hTest.trans ?_
  have haM : a≤m := Nat.div_le_self _ _
  have hbL : b≤l := Nat.div_le_self _ _
  have hloga : Real.log a≤Real.log m := Real.log_le_log (by positivity) (by exact_mod_cast haM)
  have hlogb : Real.log b≤Real.log l := Real.log_le_log (by positivity) (by exact_mod_cast hbL)
  have hg1 : (1:ℝ)≤g := by exact_mod_cast hg
  have hLg : L/(g:ℝ)≤L := (div_le_iff₀ hgR).2 (by nlinarith)
  apply add_le_add_right
  have hnonneg : 0≤3+Real.log a+Real.log b := by
    have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
    have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
    linarith [Real.log_nonneg ha1,Real.log_nonneg hb1]
  have hBn := pairTailL1_nonneg n
  exact mul_le_mul (mul_le_mul_of_nonneg_right hLg hBn)
      (by linarith [hloga,hlogb]) hnonneg (mul_nonneg hL hBn)

#print axioms actual_all_pair_test
end SineSquareTail
