/- SPDX-License-Identifier: MIT -/
import OneModeFrequencyAverage
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def freqMaxBLValues (n m : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤1) ∧
    (∀ x y, |ψ x-ψ y|≤|x-y|) ∧ v=|freqTest n m p ψ|}
def freqMaxBL (n m : ℕ) (p : ℝ) : ℝ := sSup (freqMaxBLValues n m p)

def freqNormalMaxBLValues (n m : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤1) ∧
    (∀ x y, |ψ x-ψ y|≤|x-y|) ∧ v=|freqNormalTest n m p ψ|}
def freqNormalMaxBL (n m : ℕ) (p : ℝ) : ℝ := sSup (freqNormalMaxBLValues n m p)

theorem normalOneModeTest_weighted_upper (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hm : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (L : ℝ) (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |normalOneModeTest n p ψ|≤L*halfMoment n p/halfMass n p := by
  rw [normalOneModeTest_centered_eq n hn p hp hm ψ hc,abs_div,abs_of_pos hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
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

theorem freqTest_weighted_upper (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hper : Function.Periodic ψ 1) (G L : ℝ) (hb : ∀ x, |ψ x|≤G)
    (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |freqTest n m p ψ|≤|halfMass n p-oneModeProfileMass p| *G+L*(halfMoment n p/(m:ℝ)) := by
  rw [freqTest_eq_average n m hn hm p hp ψ hc hper]
  exact (oneModeTest_weighted_upper n hn p hp _ (modeAverage_continuous m ψ hc) G (L/(m:ℝ))
    (modeAverage_bound m hm ψ G hb) (modeAverage_lip m hm ψ L hL)).trans_eq (by ring)

theorem freqNormalTest_weighted_upper (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (hMass : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ) (hper : Function.Periodic ψ 1)
    (L : ℝ) (hL : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |freqNormalTest n m p ψ|≤L*(halfMoment n p/(m:ℝ))/halfMass n p := by
  rw [freqNormalTest_eq_average n m hn hm p hp ψ hc hper]
  exact (normalOneModeTest_weighted_upper n hn p hp hMass _ (modeAverage_continuous m ψ hc)
    (L/(m:ℝ)) (modeAverage_lip m hm ψ L hL)).trans_eq (by ring)

theorem circleGap_periodic : Function.Periodic circleGap 1 := by
  intro x
  have h := gap_test_periodic x
  dsimp only at h
  linarith

theorem circleGap_lipschitz (x y : ℝ) : |circleGap x-circleGap y|≤|x-y| := by simpa using gap_test_lipschitz x y

def modePeak (m : ℕ) (x : ℝ) : ℝ := circleGap x/(m:ℝ)-1
def freqPeak (m : ℕ) (x : ℝ) : ℝ := modePeak m ((m:ℝ)*x)

theorem modePeak_continuous (m : ℕ) : Continuous (modePeak m) := by
  have hLip : LipschitzWith 1 circleGap := LipschitzWith.of_dist_le_mul fun x y=>by simpa [Real.dist_eq] using circleGap_lipschitz x y
  exact (hLip.continuous.div_const _).sub continuous_const

theorem modePeak_periodic (m : ℕ) : Function.Periodic (modePeak m) 1 := by
  intro x
  unfold modePeak
  rw [circleGap_periodic x]

theorem freqPeak_admissible (m : ℕ) (hm : 0<m) :
    Continuous (freqPeak m) ∧ Function.Periodic (freqPeak m) 1 ∧
    (∀ x, |freqPeak m x|≤1) ∧ (∀ x y, |freqPeak m x-freqPeak m y|≤|x-y|) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  refine ⟨(modePeak_continuous m).comp (by fun_prop),?_,?_,?_⟩
  · intro x
    unfold freqPeak
    rw [show (m:ℝ)*(x+1)=(m:ℝ)*x+(m:ℝ) by ring]
    simpa using ((modePeak_periodic m).nat_mul m) ((m:ℝ)*x)
  · intro x
    unfold freqPeak modePeak
    have h := circleGap_bounds ((m:ℝ)*x)
    rw [abs_le]
    constructor
    · linarith [div_nonneg h.1 hmR.le]
    · have hh : circleGap ((m:ℝ)*x)/(m:ℝ)≤1 := (div_le_iff₀ hmR).2 (by linarith)
      linarith
  · intro x y
    unfold freqPeak modePeak
    rw [show circleGap ((m:ℝ)*x)/(m:ℝ)-1-(circleGap ((m:ℝ)*y)/(m:ℝ)-1)=
      (circleGap ((m:ℝ)*x)-circleGap ((m:ℝ)*y))/(m:ℝ) by ring,
      abs_div,abs_of_pos hmR]
    apply (div_le_iff₀ hmR).2
    have h := circleGap_lipschitz ((m:ℝ)*x) ((m:ℝ)*y)
    rw [←mul_sub,abs_mul,abs_of_pos hmR] at h
    simpa [mul_comm] using h

theorem oneModeTest_peak_eq (n m : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p) :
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

theorem normalOneModeTest_peak_eq (n m : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p) (hMass : 0<halfMass n p) :
    normalOneModeTest n p (modePeak m)=(halfMoment n p/(m:ℝ))/halfMass n p := by
  rw [normalOneModeTest_centered_eq n hn p hp hMass _ (modePeak_continuous m)]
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

theorem freqMaxBL_exact (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (hMass : halfMass n p≤oneModeProfileMass p) :
    freqMaxBL n m p=oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ) := by
  have hM := div_nonneg (halfMoment_nonneg n p) (show 0≤(m:ℝ) from Nat.cast_nonneg m)
  have hu : ∀ z∈freqMaxBLValues n m p,z≤oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ) := by
    intro z hz
    obtain ⟨ψ,hc,hper,hb,hL,rfl⟩ := hz
    have h := freqTest_weighted_upper n m hn hm p hp ψ hc hper 1 1 hb (by simpa using hL)
    simpa [abs_of_nonpos (sub_nonpos.mpr hMass),neg_sub] using h
  obtain ⟨hc,hper,hb,hL⟩ := freqPeak_admissible m hm
  have hv : oneModeProfileMass p-halfMass n p+halfMoment n p/(m:ℝ)∈freqMaxBLValues n m p := by
    refine ⟨freqPeak m,hc,hper,hb,hL,?_⟩
    rw [freqTest_eq_average n m hn hm p hp _ hc hper]
    change _=|oneModeTest n p (modeAverage m (fun x=>modePeak m ((m:ℝ)*x)))|
    rw [modeAverage_comp m hm _ (modePeak_periodic m),oneModeTest_peak_eq n m hn p hp,
      abs_of_nonneg (by linarith)]
  unfold freqMaxBL
  exact le_antisymm (csSup_le ⟨_,hv⟩ hu) (le_csSup ⟨_,hu⟩ hv)

theorem freqNormalMaxBL_exact (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (hMass : 0<halfMass n p) :
    freqNormalMaxBL n m p=(halfMoment n p/(m:ℝ))/halfMass n p := by
  have hM := div_nonneg (div_nonneg (halfMoment_nonneg n p) (show 0≤(m:ℝ) from Nat.cast_nonneg m)) hMass.le
  have hu : ∀ z∈freqNormalMaxBLValues n m p,z≤(halfMoment n p/(m:ℝ))/halfMass n p := by
    intro z hz
    obtain ⟨ψ,hc,hper,_,hL,rfl⟩ := hz
    have h := freqNormalTest_weighted_upper n m hn hm p hp hMass ψ hc hper 1 (by simpa using hL)
    simpa using h
  obtain ⟨hc,hper,hb,hL⟩ := freqPeak_admissible m hm
  have hv : (halfMoment n p/(m:ℝ))/halfMass n p∈freqNormalMaxBLValues n m p := by
    refine ⟨freqPeak m,hc,hper,hb,hL,?_⟩
    rw [freqNormalTest_eq_average n m hn hm p hp _ hc hper]
    change _=|normalOneModeTest n p (modeAverage m (fun x=>modePeak m ((m:ℝ)*x)))|
    rw [modeAverage_comp m hm _ (modePeak_periodic m),normalOneModeTest_peak_eq n m hn p hp hMass,
      abs_of_nonneg hM]
  unfold freqNormalMaxBL
  exact le_antisymm (csSup_le ⟨_,hv⟩ hu) (le_csSup ⟨_,hu⟩ hv)

theorem freqMaxBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*freqMaxBL n m p) atTop
      (𝓝 (oneModeProfileMass p/2+(∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))) := by
  have hMass := oneModeActualCircleMass_first_correction p hp
  simp_rw [←halfMass_eq_circle] at hMass
  have hM := oneModeProfileMass_pos p hp
  have hle : ∀ᶠ n : ℕ in atTop, halfMass n p≤oneModeProfileMass p := by
    filter_upwards [(tendsto_order.1 hMass).2 0 (by linarith),eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    by_contra! hbad
    have hh := mul_pos hn0 (sub_pos.mpr hbad)
    linarith
  have h := hMass.neg.add ((oneModeActualCircleMoment_tendsto p hp).div_const (m:ℝ))
  rw [neg_div,neg_neg] at h
  apply h.congr'
  filter_upwards [hle,eventually_ge_atTop (2:ℕ)] with n hn hn2
  rw [freqMaxBL_exact n m hn2 hm p hp hn]
  unfold halfMoment
  ring

theorem freqNormalMaxBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*freqNormalMaxBL n m p) atTop
      (𝓝 (((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))/oneModeProfileMass p)) := by
  have hC := oneModeProfileMass_pos p hp
  have hm' := oneModeHalfMass_tendsto p hp
  have h := ((oneModeActualCircleMoment_tendsto p hp).div_const (m:ℝ)).div hm' hC.ne'
  apply h.congr'
  filter_upwards [(tendsto_order.1 hm').1 0 hC,eventually_ge_atTop (2:ℕ)] with n hn hn2
  rw [freqNormalMaxBL_exact n m hn2 hm p hp hn]
  unfold halfMoment
  simp only [Pi.div_apply]
  ring

#print axioms freqMaxBL_tendsto
#print axioms freqNormalMaxBL_tendsto
end SingleModeSuperquadratic
