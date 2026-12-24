/- SPDX-License-Identifier: MIT -/
import OneModeFrequencyMaxBL
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def freqSumBLValues (n m : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ (ψ : ℝ→ℝ) (G L : ℝ), Continuous ψ ∧ Function.Periodic ψ 1 ∧ 0≤G ∧ 0≤L ∧ G+L≤1 ∧
    (∀ x, |ψ x|≤G) ∧ (∀ x y, |ψ x-ψ y|≤L*|x-y|) ∧ v=|freqTest n m p ψ|}
def freqSumBL (n m : ℕ) (p : ℝ) : ℝ := sSup (freqSumBLValues n m p)

def freqNormalSumBLValues (n m : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ (ψ : ℝ→ℝ) (G L : ℝ), Continuous ψ ∧ Function.Periodic ψ 1 ∧ 0≤G ∧ 0≤L ∧ G+L≤1 ∧
    (∀ x, |ψ x|≤G) ∧ (∀ x y, |ψ x-ψ y|≤L*|x-y|) ∧ v=|freqNormalTest n m p ψ|}
def freqNormalSumBL (n m : ℕ) (p : ℝ) : ℝ := sSup (freqNormalSumBLValues n m p)

def modeClip (m : ℕ) (ε x : ℝ) : ℝ := min (circleGap x) ε/((m:ℝ)+ε)
def freqClip (m : ℕ) (ε x : ℝ) : ℝ := modeClip m ε ((m:ℝ)*x)

theorem modeClip_continuous (m : ℕ) (ε : ℝ) : Continuous (modeClip m ε) := by
  have hLip : LipschitzWith 1 circleGap := LipschitzWith.of_dist_le_mul fun x y=>by simpa [Real.dist_eq] using circleGap_lipschitz x y
  exact (hLip.continuous.min continuous_const).div_const _

theorem modeClip_periodic (m : ℕ) (ε : ℝ) : Function.Periodic (modeClip m ε) 1 := by
  intro x
  unfold modeClip
  rw [circleGap_periodic x]

theorem freqClip_admissible (m : ℕ) (hm : 0<m) (ε : ℝ) (hε : 0<ε) :
    Continuous (freqClip m ε) ∧ Function.Periodic (freqClip m ε) 1 ∧
    (∀ x, |freqClip m ε x|≤ε/((m:ℝ)+ε)) ∧
    (∀ x y, |freqClip m ε x-freqClip m ε y|≤((m:ℝ)/((m:ℝ)+ε))*|x-y|) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hd : 0<(m:ℝ)+ε := by positivity
  refine ⟨(modeClip_continuous m ε).comp (by fun_prop),?_,?_,?_⟩
  · intro x
    unfold freqClip
    rw [show (m:ℝ)*(x+1)=(m:ℝ)*x+(m:ℝ) by ring]
    simpa using ((modeClip_periodic m ε).nat_mul m) ((m:ℝ)*x)
  · intro x
    unfold freqClip modeClip
    rw [abs_of_nonneg (div_nonneg (le_min (circleGap_bounds _).1 hε.le) hd.le)]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hd.le
  · intro x y
    unfold freqClip modeClip
    rw [←sub_div,abs_div,abs_of_pos hd,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd.le
    have h := clippedGap_lipschitz ε ((m:ℝ)*x) ((m:ℝ)*y)
    rw [←mul_sub,abs_mul,abs_of_pos hmR] at h
    exact h

theorem modeClip_zero (m : ℕ) (ε : ℝ) (hε : 0<ε) : modeClip m ε 0=0 := by
  unfold modeClip
  rw [circleGap_eq_on_half (by norm_num) (by norm_num),min_eq_left hε.le,zero_div]

theorem modeClip_test_eq (n m : ℕ) (p ε : ℝ) (hε : 0<ε) :
    oneModeTest n p (modeClip m ε)= (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^p)/((m:ℝ)+ε) := by
  unfold oneModeTest
  rw [modeClip_zero m ε hε,mul_zero,sub_zero]
  have he : (∫ x in (-(1/2):ℝ)..(1/2),modeClip m ε x* |cosTailError n x|^p) =
      (∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^p)/((m:ℝ)+ε) := by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    change min (circleGap x) ε/((m:ℝ)+ε)* |cosTailError n x|^p = min |x| ε * |cosTailError n x|^p/((m:ℝ)+ε)
    rw [gap_abs_half x (abs_le.mpr hx)]
    ring
  rw [he]
  ring

theorem modeClip_normal_eq (n m : ℕ) (p ε : ℝ) (hε : 0<ε) :
    normalOneModeTest n p (modeClip m ε)=oneModeTest n p (modeClip m ε)/halfMass n p := by
  unfold normalOneModeTest oneModeTest
  rw [modeClip_zero m ε hε,mul_zero,sub_zero,sub_zero]

theorem freqClip_test_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p ε : ℝ) (hp : 2<p) (hε : 0<ε) :
    freqTest n m p (freqClip m ε)= (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^p)/((m:ℝ)+ε) := by
  obtain ⟨hc,hper,_,_⟩ := freqClip_admissible m hm ε hε
  rw [freqTest_eq_average n m hn hm p hp _ hc hper]
  change oneModeTest n p (modeAverage m (fun x=>modeClip m ε ((m:ℝ)*x)))=_
  rw [modeAverage_comp m hm _ (modeClip_periodic m ε),modeClip_test_eq n m p ε hε]

theorem freqClip_normal_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p ε : ℝ) (hp : 2<p) (hε : 0<ε) :
    freqNormalTest n m p (freqClip m ε)=freqTest n m p (freqClip m ε)/halfMass n p := by
  obtain ⟨hc,hper,_,_⟩ := freqClip_admissible m hm ε hε
  rw [freqNormalTest_eq_average n m hn hm p hp _ hc hper,
    freqTest_eq_average n m hn hm p hp _ hc hper]
  change normalOneModeTest n p (modeAverage m (fun x=>modeClip m ε ((m:ℝ)*x)))=oneModeTest n p (modeAverage m (fun x=>modeClip m ε ((m:ℝ)*x)))/halfMass n p
  rw [modeAverage_comp m hm _ (modeClip_periodic m ε),modeClip_normal_eq n m p ε hε]

theorem freqSumBLValues_bounded (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    ∀ z∈freqSumBLValues n m p,z≤max |halfMass n p-oneModeProfileMass p| (halfMoment n p/(m:ℝ)) := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
  have h := freqTest_weighted_upper n m hn hm p hp ψ hc hper G L hb hLip
  let D := max |halfMass n p-oneModeProfileMass p| (halfMoment n p/(m:ℝ))
  have hD : 0≤D := (abs_nonneg _).trans (le_max_left _ _)
  refine h.trans ?_
  calc
    _ ≤ D*G+L*D := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hG) (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
    _ = D*(G+L) := by ring
    _ ≤ D := mul_le_of_le_one_right hD hGL

theorem freqNormalSumBLValues_bounded (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (hMass : 0<halfMass n p) :
    ∀ z∈freqNormalSumBLValues n m p,z≤(halfMoment n p/(m:ℝ))/halfMass n p := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,_,hLip,rfl⟩ := hz
  have h := freqNormalTest_weighted_upper n m hn hm p hp hMass ψ hc hper L hLip
  exact h.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (div_nonneg (halfMoment_nonneg n p) (Nat.cast_nonneg _)) (by linarith)) hMass.le)

theorem freqMass_mem_sumValues (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    |halfMass n p-oneModeProfileMass p|∈freqSumBLValues n m p := by
  let ψ : ℝ→ℝ := fun _=>1
  have hper : Function.Periodic ψ 1 := fun _=>rfl
  refine ⟨ψ,1,0,continuous_const,hper,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro x
    norm_num [ψ]
  · intro x y
    norm_num [ψ]
  · rw [freqTest_eq_average n m hn hm p hp ψ continuous_const hper]
    change _=|oneModeTest n p (modeAverage m (fun x=>ψ ((m:ℝ)*x)))|
    rw [modeAverage_comp m hm ψ hper]
    unfold oneModeTest halfMass ψ
    simp

theorem freqZero_mem_normalSumValues (n m : ℕ) (p : ℝ) :
    0∈freqNormalSumBLValues n m p := by
  refine ⟨fun _=>0,0,0,continuous_const,?_,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro x
    rfl
  · intro x
    norm_num
  · intro x y
    norm_num
  · unfold freqNormalTest modeAverage
    simp

theorem freqClip_mem_sumValues (n m : ℕ) (hm : 0<m) (p ε : ℝ) (hε : 0<ε) :
    |freqTest n m p (freqClip m ε)|∈freqSumBLValues n m p := by
  obtain ⟨hc,hper,hb,hL⟩ := freqClip_admissible m hm ε hε
  refine ⟨freqClip m ε,ε/((m:ℝ)+ε),(m:ℝ)/((m:ℝ)+ε),hc,hper,by positivity,by positivity,?_,hb,hL,rfl⟩
  rw [←add_div,add_comm ε _,div_self (by positivity)]

theorem freqClip_mem_normalSumValues (n m : ℕ) (hm : 0<m) (p ε : ℝ) (hε : 0<ε) :
    |freqNormalTest n m p (freqClip m ε)|∈freqNormalSumBLValues n m p := by
  obtain ⟨hc,hper,hb,hL⟩ := freqClip_admissible m hm ε hε
  refine ⟨freqClip m ε,ε/((m:ℝ)+ε),(m:ℝ)/((m:ℝ)+ε),hc,hper,by positivity,by positivity,?_,hb,hL,rfl⟩
  rw [←add_div,add_comm ε _,div_self (by positivity)]

theorem freqSumBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*freqSumBL n m p) atTop
      (𝓝 (max (oneModeProfileMass p/2) ((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ)))) := by
  let a (n : ℕ) := (n:ℝ)*|halfMass n p-oneModeProfileMass p|
  let b (n : ℕ) := (n:ℝ)*(halfMoment n p/(m:ℝ))
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hMass := (oneModeActualCircleMass_first_correction p hp).abs
  simp_rw [←halfMass_eq_circle] at hMass
  rw [abs_of_nonpos (by linarith [oneModeProfileMass_pos p hp] : -oneModeProfileMass p/2≤0),neg_div,neg_neg] at hMass
  have ha : Tendsto a atTop (𝓝 (oneModeProfileMass p/2)) := by
    apply hMass.congr'
    exact Eventually.of_forall fun n=>by dsimp only [a]; rw [abs_mul,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n)]
  have hb : Tendsto b atTop (𝓝 ((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))) := by
    apply ((oneModeActualCircleMoment_tendsto p hp).div_const (m:ℝ)).congr'
    exact Eventually.of_forall fun n=>by unfold b halfMoment; ring
  apply tendsto_sum_budget_of_clipped_tests _ a b _ _ (div_pos (oneModeProfileMoment_pos p hp) hmR) ha hb
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have h := freqSumBLValues_bounded n m hn hm p hp
    unfold freqSumBL
    have hv := csSup_le ⟨_,freqMass_mem_sumValues n m hn hm p hp⟩ h
    have hN : 0≤(n:ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hv hN).trans_eq (by unfold a b; rw [mul_max_of_nonneg _ _ hN])
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hu := freqSumBLValues_bounded n m hn hm p hp
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ (freqMass_mem_sumValues n m hn hm p hp)) (Nat.cast_nonneg _)
  · intro δ hδ
    let ε := (m:ℝ)*δ
    have hε : 0<ε := by unfold ε; positivity
    let t (n : ℕ) := (n:ℝ)*|freqTest n m p (freqClip m ε)|
    refine ⟨t,?_,?_⟩
    · have ht := (oneModeClippedCircleMoment_tendsto p ε hp hε).div_const ((m:ℝ)+ε)
      have hE : (∫ y,|y| * |cosTailErrorProfile y|^p)/((m:ℝ)+ε)=
        ((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))/(1+δ) := by unfold ε; field_simp
      rw [hE] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hpos : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^p) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [freqClip_test_eq n m hn hm p ε hp hε,abs_of_nonneg (by positivity)]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hu := freqSumBLValues_bounded n m hn hm p hp
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ (freqClip_mem_sumValues n m hm p ε hε)) (Nat.cast_nonneg _)

theorem freqNormalSumBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*freqNormalSumBL n m p) atTop
      (𝓝 (((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))/oneModeProfileMass p)) := by
  let B := ((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))/oneModeProfileMass p
  let b (n : ℕ) := (n:ℝ)*((halfMoment n p/(m:ℝ))/halfMass n p)
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hC := oneModeProfileMass_pos p hp
  have hB : 0<B := div_pos (div_pos (oneModeProfileMoment_pos p hp) hmR) hC
  have hMass := oneModeHalfMass_tendsto p hp
  have hpos := (tendsto_order.1 hMass).1 0 hC
  have hb : Tendsto b atTop (𝓝 B) := by
    apply (((oneModeActualCircleMoment_tendsto p hp).div_const (m:ℝ)).div hMass hC.ne').congr'
    exact Eventually.of_forall fun n=>by unfold b halfMoment; simp only [Pi.div_apply]; ring
  have hZero : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  change Tendsto (fun n : ℕ=>(n:ℝ)*freqNormalSumBL n m p) atTop (𝓝 B)
  rw [←max_eq_right hB.le]
  apply tendsto_sum_budget_of_clipped_tests _ _ b _ _ hB hZero hb
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
    have h := freqNormalSumBLValues_bounded n m hn hm p hp hm'
    have hU : freqNormalSumBL n m p≤(halfMoment n p/(m:ℝ))/halfMass n p :=
      csSup_le ⟨_,freqZero_mem_normalSumValues n m p⟩ h
    exact (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)).trans (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
    have h := freqNormalSumBLValues_bounded n m hn hm p hp hm'
    have hL : 0≤freqNormalSumBL n m p := le_csSup ⟨_,h⟩ (freqZero_mem_normalSumValues n m p)
    exact mul_nonneg (Nat.cast_nonneg _) hL
  · intro δ hδ
    let ε := (m:ℝ)*δ
    have hε : 0<ε := by unfold ε; positivity
    let t (n : ℕ) := (n:ℝ)*|freqNormalTest n m p (freqClip m ε)|
    refine ⟨t,?_,?_⟩
    · have ht := ((oneModeClippedCircleMoment_tendsto p ε hp hε).div_const ((m:ℝ)+ε)).div hMass hC.ne'
      have he : ((∫ y,|y| * |cosTailErrorProfile y|^p)/((m:ℝ)+ε))/oneModeProfileMass p=B/(1+δ) := by unfold B ε; field_simp
      rw [he] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
      have hposI : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^p) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [freqClip_normal_eq n m hn hm p ε hp hε,freqClip_test_eq n m hn hm p ε hp hε,abs_of_nonneg (by positivity)]
      simp only [Pi.div_apply]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
      have hu := freqNormalSumBLValues_bounded n m hn hm p hp hm'
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ (freqClip_mem_normalSumValues n m hm p ε hε)) (Nat.cast_nonneg _)

#print axioms freqSumBL_tendsto
#print axioms freqNormalSumBL_tendsto
end SingleModeSuperquadratic
