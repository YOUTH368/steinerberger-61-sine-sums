/- SPDX-License-Identifier: MIT -/
import CriticalSumBLLimit
import OneModeFrequencySumBL
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

theorem modeAverage_integral_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    (∫ x in (0:ℝ)..1, ψ x* |cosTailError n ((m:ℝ)*x)|^p) =
    ∫ y in (-(1/2):ℝ)..(1/2),modeAverage m ψ y* |cosTailError n y|^p := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  let f : ℝ→ℝ := fun y=>|cosTailError n y|^p
  let g : ℝ→ℝ := fun x=>ψ x*f ((m:ℝ)*x)
  let a (j : ℕ) : ℝ := ((j:ℝ)-1/2)/(m:ℝ)
  have hF : Function.Periodic f 1 := cosErrorPower_periodic n p
  have hg : Function.Periodic g 1 := by
    intro x
    unfold g
    rw [show (m:ℝ)*(x+1)=(m:ℝ)*x+(m:ℝ) by ring,hper x]
    have h := (hF.nat_mul m) ((m:ℝ)*x)
    simpa using congrArg (fun z=>ψ x*z) h
  have hI (u v : ℝ) : IntervalIntegrable g volume u v := by
    have h := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
      (cosErrorPower_integral_unit n hn p (by linarith)).1 ((m:ℝ)*u) ((m:ℝ)*v)).comp_mul_left (c:=(m:ℝ))
    have h' : IntervalIntegrable (fun x=>f ((m:ℝ)*x)) volume u v := by
      rw [mul_div_cancel_left₀ u hmR.ne',mul_div_cancel_left₀ v hmR.ne'] at h
      exact h
    exact h'.continuousOn_mul hc.continuousOn
  have hA : (∫ x in a 0..a m,g x) = ∫ x in (0:ℝ)..1,g x := by
    have hEnd : a m=a 0+1 := by unfold a; push_cast; field_simp; ring
    rw [hEnd,hg.intervalIntegral_add_eq _ 0,zero_add]
  have hCell (j : ℕ) :
      (∫ x in a j..a (j+1),g x) =
        (m:ℝ)⁻¹*(∫ y in (-(1/2):ℝ)..(1/2),ψ ((y+(j:ℝ))/(m:ℝ))*f y) := by
    have h := intervalIntegral.integral_comp_add_mul g (inv_ne_zero hmR.ne') ((j:ℝ)/(m:ℝ))
      (a:=(-(1/2):ℝ)) (b:=(1/2:ℝ))
    simp only [inv_inv,smul_eq_mul] at h
    have h1 : (j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*(-(1/2)) = a j := by unfold a; field_simp; ring
    have h2 : (j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*(1/2) = a (j+1) := by unfold a; push_cast; field_simp; ring
    rw [h1,h2] at h
    have he (y : ℝ) : g ((j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*y)=ψ ((y+(j:ℝ))/(m:ℝ))*f y := by
      unfold g
      rw [show (j:ℝ)/(m:ℝ)+(m:ℝ)⁻¹*y=(y+(j:ℝ))/(m:ℝ) by field_simp; ring,
        show (m:ℝ)*((y+(j:ℝ))/(m:ℝ))=y+(j:ℝ) by field_simp]
      have hh := (hF.nat_mul j) y
      simpa using congrArg (fun z=>ψ ((y+(j:ℝ))/(m:ℝ))*z) hh
    simp_rw [he] at h
    rw [h]
    field_simp
  change (∫ x in (0:ℝ)..1,g x)=_
  rw [←hA,←intervalIntegral.sum_integral_adjacent_intervals (fun k _=>hI (a k) (a (k+1)))]
  simp_rw [hCell,←Finset.mul_sum]
  have hI' : ∀ j∈Finset.range m, IntervalIntegrable (fun y=>ψ ((y+(j:ℝ))/(m:ℝ))*f y) volume (-(1/2)) (1/2) := by
    intro j _
    exact ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _).continuousOn_mul (hc.comp (by fun_prop)).continuousOn
  rw [←intervalIntegral.integral_finsetSum hI',←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  unfold modeAverage
  dsimp only
  rw [←Finset.sum_mul]
  field_simp
  ring


theorem freqTest_eq_average_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    freqTest n m p ψ=oneModeTest n p (modeAverage m ψ) := by
  unfold freqTest oneModeTest
  rw [modeAverage_integral_eq_gt_one n m hn hm p hp ψ hc hper]


theorem freqNormalTest_eq_average_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1) :
    freqNormalTest n m p ψ=normalOneModeTest n p (modeAverage m ψ) := by
  unfold freqNormalTest normalOneModeTest
  rw [modeAverage_integral_eq_gt_one n m hn hm p hp ψ hc hper]


theorem oneModeTest_weighted_upper_gt_one (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (G L : ℝ) (hb : ∀ x, |ψ x|≤G) (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |oneModeTest n p ψ|≤|halfMass n p-oneModeProfileMass p| *G+L*halfMoment n p := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hψ : IntervalIntegrable (fun x=>ψ x*f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul hc.continuousOn
  have hψ0 : IntervalIntegrable (fun x=>ψ 0*f x) volume (-(1/2)) (1/2) := hI.const_mul _
  have hD := hψ.sub hψ0
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul continuous_abs.continuousOn
  have he : oneModeTest n p ψ = (halfMass n p-oneModeProfileMass p)*ψ 0+
      (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),(ψ x-ψ 0)*f x) := by
    unfold oneModeTest halfMass
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hψ hψ0,intervalIntegral.integral_const_mul]
    unfold f
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hb 0) (abs_nonneg _)
  · unfold halfMoment
    rw [mul_left_comm L]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h0 : (-(1/2):ℝ)≤1/2 := by norm_num
    rw [←intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
    apply intervalIntegral.integral_mono_on h0
    · exact (show IntervalIntegrable (fun x=>(ψ x-ψ 0)*f x) volume (-(1/2)) (1/2) by simp_rw [sub_mul]; exact hD).abs
    · exact hM.const_mul L
    · intro x _
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [sub_zero] using hL x 0) (Real.rpow_nonneg (abs_nonneg _) _)


theorem normalOneModeTest_weighted_upper_gt_one (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (hm : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (L : ℝ) (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |normalOneModeTest n p ψ|≤L*halfMoment n p/halfMass n p := by
  rw [SineSquareTail.critical_normalTest_centered_eq n hn p hp hm ψ hc,abs_div,abs_of_pos hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  apply div_le_div_of_nonneg_right _ hm.le
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) := hI.continuousOn_mul continuous_abs.continuousOn
  have h0 : (-(1/2):ℝ)≤1/2 := by norm_num
  unfold halfMoment
  rw [mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
  apply intervalIntegral.integral_mono_on h0
  · exact (hI.continuousOn_mul (hc.sub continuous_const).continuousOn).abs
  · exact hM.const_mul L
  · intro x _
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [sub_zero] using hL x 0) (Real.rpow_nonneg (abs_nonneg _) _)


theorem freqTest_weighted_upper_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (G L : ℝ) (hb : ∀ x, |ψ x|≤G)
    (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |freqTest n m p ψ|≤|halfMass n p-oneModeProfileMass p| *G+L*(halfMoment n p/(m:ℝ)) := by
  rw [freqTest_eq_average_gt_one n m hn hm p hp ψ hc hper]
  exact (oneModeTest_weighted_upper_gt_one n hn p hp _ (modeAverage_continuous m ψ hc) G (L/(m:ℝ))
    (modeAverage_bound m hm ψ G hb) (modeAverage_lip m hm ψ L hL)).trans_eq (by ring)


theorem freqNormalTest_weighted_upper_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (hMass : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (L : ℝ) (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |freqNormalTest n m p ψ|≤L*(halfMoment n p/(m:ℝ))/halfMass n p := by
  rw [freqNormalTest_eq_average_gt_one n m hn hm p hp ψ hc hper]
  exact (normalOneModeTest_weighted_upper_gt_one n hn p hp hMass _ (modeAverage_continuous m ψ hc)
    (L/(m:ℝ)) (modeAverage_lip m hm ψ L hL)).trans_eq (by ring)


theorem oneModeTest_peak_eq_gt_one (n m : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    oneModeTest n p (modePeak m)=oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ) := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul continuous_abs.continuousOn
  unfold oneModeTest modePeak halfMass halfMoment
  rw [circleGap_eq_on_half (by norm_num) (by norm_num),zero_div]
  have he : (∫ x in (-(1/2):ℝ)..(1/2),(circleGap x/(m:ℝ)-1)*f x) =
      ∫ x in (-(1/2):ℝ)..(1/2),(|x|/(m:ℝ)-1)*f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    change (circleGap x/(m:ℝ)-1)*f x=(|x|/(m:ℝ)-1)*f x
    rw [gap_abs_half x (abs_le.mpr hx)]
  change (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),(circleGap x/(m:ℝ)-1)*f x)-oneModeProfileMass p*(0-1)=_
  rw [he]
  simp_rw [sub_mul,one_mul,div_mul_eq_mul_div]
  rw [intervalIntegral.integral_sub (hM.div_const _) hI,intervalIntegral.integral_div]
  unfold f
  ring


theorem normalOneModeTest_peak_eq_gt_one (n m : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) (hMass : 0<halfMass n p) :
    normalOneModeTest n p (modePeak m)=(halfMoment n p/(m:ℝ))/halfMass n p := by
  rw [SineSquareTail.critical_normalTest_centered_eq n hn p hp hMass _ (modePeak_continuous m)]
  have he : (∫ x in (-(1/2):ℝ)..(1/2),(modePeak m x-modePeak m 0)* |cosTailError n x|^p) =
      (∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^p)/(m:ℝ) := by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    change ((circleGap x/(m:ℝ)-1)-(circleGap 0/(m:ℝ)-1))* |cosTailError n x|^p=_
    rw [gap_abs_half x (abs_le.mpr hx),circleGap_eq_on_half (by norm_num) (by norm_num)]
    ring
  rw [he]
  unfold halfMoment
  ring


theorem freqMaxBL_exact_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (hMass : halfMass n p≤oneModeProfileMass p) :
    freqMaxBL n m p=oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ) := by
  have hM := div_nonneg (halfMoment_nonneg n p) (show 0≤(m:ℝ) from Nat.cast_nonneg m)
  have hu : ∀ z∈freqMaxBLValues n m p,z≤oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ) := by
    intro z hz
    obtain ⟨ψ,hc,hper,hb,hL,rfl⟩ := hz
    have h := freqTest_weighted_upper_gt_one n m hn hm p hp ψ hc hper 1 1 hb (by simpa using hL)
    simpa [abs_of_nonpos (sub_nonpos.mpr hMass),neg_sub] using h
  obtain ⟨hc,hper,hb,hL⟩ := freqPeak_admissible m hm
  have hv : oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ)∈freqMaxBLValues n m p := by
    refine ⟨freqPeak m,hc,hper,hb,hL,?_⟩
    rw [freqTest_eq_average_gt_one n m hn hm p hp _ hc hper]
    change _=|oneModeTest n p (modeAverage m (fun x=>modePeak m ((m:ℝ)*x)))|
    rw [modeAverage_comp m hm _ (modePeak_periodic m),oneModeTest_peak_eq_gt_one n m hn p hp,
      abs_of_nonneg (by linarith)]
  unfold freqMaxBL
  exact le_antisymm (csSup_le ⟨_,hv⟩ hu) (le_csSup ⟨_,hu⟩ hv)


theorem freqNormalMaxBL_exact_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (hMass : 0<halfMass n p) :
    freqNormalMaxBL n m p=(halfMoment n p/(m:ℝ))/halfMass n p := by
  have hM := div_nonneg (div_nonneg (halfMoment_nonneg n p) (show 0≤(m:ℝ) from Nat.cast_nonneg m)) hMass.le
  have hu : ∀ z∈freqNormalMaxBLValues n m p,z≤(halfMoment n p/(m:ℝ))/halfMass n p := by
    intro z hz
    obtain ⟨ψ,hc,hper,_,hL,rfl⟩ := hz
    have h := freqNormalTest_weighted_upper_gt_one n m hn hm p hp hMass ψ hc hper 1 (by simpa using hL)
    simpa using h
  obtain ⟨hc,hper,hb,hL⟩ := freqPeak_admissible m hm
  have hv : (halfMoment n p/(m:ℝ))/halfMass n p∈freqNormalMaxBLValues n m p := by
    refine ⟨freqPeak m,hc,hper,hb,hL,?_⟩
    rw [freqNormalTest_eq_average_gt_one n m hn hm p hp _ hc hper]
    change _=|normalOneModeTest n p (modeAverage m (fun x=>modePeak m ((m:ℝ)*x)))|
    rw [modeAverage_comp m hm _ (modePeak_periodic m),normalOneModeTest_peak_eq_gt_one n m hn p hp hMass,
      abs_of_nonneg hM]
  unfold freqNormalMaxBL
  exact le_antisymm (csSup_le ⟨_,hv⟩ hu) (le_csSup ⟨_,hu⟩ hv)


theorem freqClip_test_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p ε : ℝ) (hp : 1<p) (hε : 0<ε) :
    freqTest n m p (freqClip m ε)= (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^p)/((m:ℝ)+ε) := by
  obtain ⟨hc,hper,_,_⟩ := freqClip_admissible m hm ε hε
  rw [freqTest_eq_average_gt_one n m hn hm p hp _ hc hper]
  change oneModeTest n p (modeAverage m (fun x=>modeClip m ε ((m:ℝ)*x)))=_
  rw [modeAverage_comp m hm _ (modeClip_periodic m ε),modeClip_test_eq n m p ε hε]


theorem freqClip_normal_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p ε : ℝ) (hp : 1<p) (hε : 0<ε) :
    freqNormalTest n m p (freqClip m ε)=freqTest n m p (freqClip m ε)/halfMass n p := by
  obtain ⟨hc,hper,_,_⟩ := freqClip_admissible m hm ε hε
  rw [freqNormalTest_eq_average_gt_one n m hn hm p hp _ hc hper,
    freqTest_eq_average_gt_one n m hn hm p hp _ hc hper]
  change normalOneModeTest n p (modeAverage m (fun x=>modeClip m ε ((m:ℝ)*x)))=oneModeTest n p (modeAverage m (fun x=>modeClip m ε ((m:ℝ)*x)))/halfMass n p
  rw [modeAverage_comp m hm _ (modeClip_periodic m ε),modeClip_normal_eq n m p ε hε]


theorem freqSumBLValues_bounded_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    ∀ z∈freqSumBLValues n m p,z≤max |halfMass n p-oneModeProfileMass p| (halfMoment n p/(m:ℝ)) := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
  have h := freqTest_weighted_upper_gt_one n m hn hm p hp ψ hc hper G L hb hLip
  let D := max |halfMass n p-oneModeProfileMass p| (halfMoment n p/(m:ℝ))
  have hD : 0≤D := (abs_nonneg _).trans (le_max_left _ _)
  refine h.trans ?_
  calc
    _ ≤ D*G+L*D := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hG) (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
    _ = D*(G+L) := by ring
    _ ≤ D := mul_le_of_le_one_right hD hGL


theorem freqNormalSumBLValues_bounded_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (hMass : 0<halfMass n p) :
    ∀ z∈freqNormalSumBLValues n m p,z≤(halfMoment n p/(m:ℝ))/halfMass n p := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,_,hLip,rfl⟩ := hz
  have h := freqNormalTest_weighted_upper_gt_one n m hn hm p hp hMass ψ hc hper L hLip
  exact h.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (div_nonneg (halfMoment_nonneg n p) (Nat.cast_nonneg _)) (by linarith)) hMass.le)


theorem freqMass_mem_sumValues_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    |halfMass n p-oneModeProfileMass p|∈freqSumBLValues n m p := by
  let ψ : ℝ→ℝ := fun _=>1
  have hper : Function.Periodic ψ 1 := fun _=>rfl
  refine ⟨ψ,1,0,continuous_const,hper,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro x
    norm_num [ψ]
  · intro x y
    norm_num [ψ]
  · rw [freqTest_eq_average_gt_one n m hn hm p hp ψ continuous_const hper]
    change _=|oneModeTest n p (modeAverage m (fun x=>ψ ((m:ℝ)*x)))|
    rw [modeAverage_comp m hm ψ hper]
    unfold oneModeTest halfMass ψ
    simp


#print axioms freqMaxBL_exact_gt_one
#print axioms freqNormalMaxBL_exact_gt_one
#print axioms freqSumBLValues_bounded_gt_one
#print axioms freqNormalSumBLValues_bounded_gt_one
end SingleModeSuperquadratic
