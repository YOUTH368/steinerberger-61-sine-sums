/- SPDX-License-Identifier: MIT -/
import OneModeActualMaxBLLimit
import OneModeActualNormalizedMaxBL
import OneModeClippedMoment
import OneModeBLNormAssembly
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def oneModeSumBLValues (n : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ (ψ : ℝ→ℝ) (G L : ℝ), Continuous ψ ∧ Function.Periodic ψ 1 ∧ 0≤G ∧ 0≤L ∧ G+L≤1 ∧
    (∀ x, |ψ x|≤G) ∧ (∀ x y, |ψ x-ψ y|≤L*|x-y|) ∧ v=|oneModeTest n p ψ|}
def oneModeSumBL (n : ℕ) (p : ℝ) : ℝ := sSup (oneModeSumBLValues n p)

theorem oneModeTest_weighted_upper (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p) (ψ : ℝ→ℝ)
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

theorem clippedGap_lipschitz (ε x y : ℝ) :
    |min (circleGap x) ε-min (circleGap y) ε|≤|x-y| := by
  have h := abs_min_sub_min_le_max (circleGap x) ε (circleGap y) ε
  simp only [sub_self,abs_zero,max_eq_left (show (0:ℝ)≤|circleGap x-circleGap y| from abs_nonneg _)] at h
  exact h.trans (by simpa using gap_test_lipschitz x y)

def clippedTest (ε x : ℝ) : ℝ := min (circleGap x) ε/(1+ε)
theorem clippedTest_admissible (ε : ℝ) (hε : 0<ε) :
    Continuous (clippedTest ε) ∧ Function.Periodic (clippedTest ε) 1 ∧
    (∀ x, |clippedTest ε x|≤ε/(1+ε)) ∧
    (∀ x y, |clippedTest ε x-clippedTest ε y|≤(1/(1+ε))*|x-y|) := by
  have hd : 0<1+ε := by linarith
  have hg : Function.Periodic circleGap 1 := by
    intro x
    have h := gap_test_periodic x
    dsimp only at h
    linarith
  have hLip : LipschitzWith 1 circleGap := LipschitzWith.of_dist_le_mul fun x y=>by
    simpa [Real.dist_eq] using gap_test_lipschitz x y
  refine ⟨((hLip.continuous.min continuous_const).div_const _),?_,?_,?_⟩
  · intro x
    unfold clippedTest
    rw [hg x]
  · intro x
    unfold clippedTest
    rw [abs_of_nonneg (div_nonneg (le_min (circleGap_bounds x).1 hε.le) hd.le)]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hd.le
  · intro x y
    unfold clippedTest
    rw [←sub_div,abs_div,abs_of_pos hd,one_div,mul_comm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (clippedGap_lipschitz ε x y) hd.le

theorem clippedTest_zero (ε : ℝ) (hε : 0<ε) : clippedTest ε 0=0 := by
  unfold clippedTest
  rw [circleGap_eq_on_half (by norm_num) (by norm_num),min_eq_left hε.le,zero_div]

theorem clippedTest_actual_eq (n : ℕ) (p ε : ℝ) (hε : 0<ε) :
    oneModeTest n p (clippedTest ε)= (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2), min |x| ε * |cosTailError n x|^p)/(1+ε) := by
  unfold oneModeTest
  rw [clippedTest_zero ε hε,mul_zero,sub_zero]
  have he : (∫ x in (-(1/2):ℝ)..(1/2),clippedTest ε x* |cosTailError n x|^p) =
      (∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^p)/(1+ε) := by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    unfold clippedTest
    change min (circleGap x) ε/(1+ε)* |cosTailError n x|^p = min |x| ε * |cosTailError n x|^p/(1+ε)
    rw [gap_abs_half x (abs_le.mpr hx)]
    ring
  rw [he]
  ring

theorem halfMoment_nonneg (n : ℕ) (p : ℝ) : 0≤halfMoment n p := by
  unfold halfMoment
  exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>by positivity))

theorem oneModeSumBLValues_bounded (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p) :
    ∀ z∈oneModeSumBLValues n p,z≤max |halfMass n p-oneModeProfileMass p| (halfMoment n p) := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
  have h := oneModeTest_weighted_upper n hn p hp ψ hc G L hb hLip
  let D := max |halfMass n p-oneModeProfileMass p| (halfMoment n p)
  have hD : 0≤D := (abs_nonneg _).trans (le_max_left _ _)
  refine h.trans ?_
  calc
    _ ≤ D*G+L*D := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hG) (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
    _ = D*(G+L) := by ring
    _ ≤ D := mul_le_of_le_one_right hD hGL

theorem oneModeMass_mem_sumValues (n : ℕ) (p : ℝ) :
    |halfMass n p-oneModeProfileMass p|∈oneModeSumBLValues n p := by
  refine ⟨fun _=>1,1,0,continuous_const,?_,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro x
    rfl
  · intro x
    norm_num
  · intro x y
    norm_num
  · unfold oneModeTest halfMass
    simp

theorem clippedTest_mem_sumValues (n : ℕ) (p ε : ℝ) (hε : 0<ε) :
    |oneModeTest n p (clippedTest ε)|∈oneModeSumBLValues n p := by
  obtain ⟨hc,hper,hb,hL⟩ := clippedTest_admissible ε hε
  refine ⟨clippedTest ε,ε/(1+ε),1/(1+ε),hc,hper,by positivity,by positivity,?_,hb,hL,rfl⟩
  rw [←add_div]
  have he : ε+1=1+ε := by ring
  rw [he,div_self (by positivity)]

theorem oneModeProfileMoment_pos (p : ℝ) (hp : 2<p) :
    0<(∫ y,|y| * |cosTailErrorProfile y|^p) := by
  obtain ⟨y,hy,hyP⟩ : ∃ y : ℝ,y≠0 ∧ cosTailErrorProfile y≠0 := by
    by_contra! h
    have hd := actualProfile_hasDerivAt 1 one_ne_zero
    have he : cosTailErrorProfile =ᶠ[𝓝 (1:ℝ)] fun _=>0 := by
      filter_upwards [isOpen_ne.eventually_mem (show (1:ℝ)≠0 by norm_num)] with z hz
      exact h z hz
    have hz := hd.congr_of_eventuallyEq he.symm
    have hzero := hz.unique (hasDerivAt_const (1:ℝ) (0:ℝ))
    norm_num [Real.cos_two_pi] at hzero
  rw [integral_pos_iff_support_of_nonneg (fun _=>by positivity) (singleMode_actualProfile_firstMoment_integrable p hp)]
  apply Measure.measure_pos_of_mem_nhds volume (x:=y)
  have hc : ContinuousAt (fun z=>|cosTailErrorProfile z|^p) y := by
    unfold ContinuousAt
    exact (Real.continuousAt_rpow_const (|cosTailErrorProfile y|) p (Or.inr (by linarith))).tendsto.comp
      ((actualProfile_hasDerivAt y hy).continuousAt.abs).tendsto
  have hC := (continuous_abs.continuousAt (x:=y)).mul hc
  have hpos : 0< |y| * |cosTailErrorProfile y|^p := mul_pos (abs_pos.mpr hy) (Real.rpow_pos_of_pos (abs_pos.mpr hyP) _)
  filter_upwards [hC.eventually (Ioi_mem_nhds hpos)] with z hz
  exact ne_of_gt hz

theorem oneModeActualSumBL_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*oneModeSumBL n p) atTop
      (𝓝 (max (oneModeProfileMass p/2) (∫ y,|y| * |cosTailErrorProfile y|^p))) := by
  let a (n : ℕ) := (n:ℝ)*|halfMass n p-oneModeProfileMass p|
  let b (n : ℕ) := (n:ℝ)*halfMoment n p
  have hm := (oneModeActualCircleMass_first_correction p hp).abs
  simp_rw [←halfMass_eq_circle] at hm
  rw [abs_of_nonpos (by linarith [oneModeProfileMass_pos p hp] : -oneModeProfileMass p/2≤0),neg_div,neg_neg] at hm
  have ha : Tendsto a atTop (𝓝 (oneModeProfileMass p/2)) := by
    apply hm.congr'
    exact Eventually.of_forall fun n=>by dsimp only [a]; rw [abs_mul,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n)]
  have hb : Tendsto b atTop (𝓝 (∫ y,|y| * |cosTailErrorProfile y|^p)) := by
    apply (oneModeActualCircleMoment_tendsto p hp).congr'
    exact Eventually.of_forall fun n=>by unfold b halfMoment; ring
  apply tendsto_sum_budget_of_clipped_tests _ a b _ _ (oneModeProfileMoment_pos p hp) ha hb
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have h := oneModeSumBLValues_bounded n hn p hp
    unfold oneModeSumBL
    have hv := csSup_le ⟨_,oneModeMass_mem_sumValues n p⟩ h
    have hN : 0≤(n:ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left hv hN).trans_eq (by unfold a b; rw [mul_max_of_nonneg _ _ hN])
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hu := oneModeSumBLValues_bounded n hn p hp
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ (oneModeMass_mem_sumValues n p)) (Nat.cast_nonneg _)
  · intro ε hε
    let t (n : ℕ) := (n:ℝ)*|oneModeTest n p (clippedTest ε)|
    refine ⟨t,?_,?_⟩
    · apply ((oneModeClippedCircleMoment_tendsto p ε hp hε).div_const (1+ε)).congr'
      filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hpos : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^p) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [clippedTest_actual_eq n p ε hε,abs_of_nonneg (by positivity)]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hu := oneModeSumBLValues_bounded n hn p hp
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ (clippedTest_mem_sumValues n p ε hε)) (Nat.cast_nonneg _)

#print axioms oneModeActualSumBL_tendsto
end SingleModeSuperquadratic
