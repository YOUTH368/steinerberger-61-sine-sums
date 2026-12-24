/- SPDX-License-Identifier: MIT -/
import OneModeActualSumBL
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def normalOneModeSumBLValues (n : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ (ψ : ℝ→ℝ) (G L : ℝ), Continuous ψ ∧ Function.Periodic ψ 1 ∧ 0≤G ∧ 0≤L ∧ G+L≤1 ∧
    (∀ x, |ψ x|≤G) ∧ (∀ x y, |ψ x-ψ y|≤L*|x-y|) ∧ v=|normalOneModeTest n p ψ|}
def normalOneModeSumBL (n : ℕ) (p : ℝ) : ℝ := sSup (normalOneModeSumBLValues n p)

theorem normalOneModeTest_centered_eq (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hm : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ) :
    normalOneModeTest n p ψ = (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),(ψ x-ψ 0)* |cosTailError n x|^p)/halfMass n p := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hψ := hI.continuousOn_mul hc.continuousOn
  have hψ0 := hI.const_mul (ψ 0)
  unfold normalOneModeTest
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hψ hψ0,intervalIntegral.integral_const_mul]
  have hMass : halfMass n p=(n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),f x) := rfl
  change (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),ψ x*f x)/halfMass n p-ψ 0=_
  field_simp
  rw [hMass]
  ring

theorem normalOneModeTest_upper (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hm : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hL : ∀ x y, |ψ x-ψ y|≤|x-y|) :
    |normalOneModeTest n p ψ|≤halfMoment n p/halfMass n p := by
  rw [normalOneModeTest_centered_eq n hn p hp hm ψ hc,abs_div,abs_of_pos hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  apply div_le_div_of_nonneg_right _ hm.le
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) := hI.continuousOn_mul continuous_abs.continuousOn
  have h0 : (-(1/2):ℝ)≤1/2 := by norm_num
  unfold halfMoment
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
  apply intervalIntegral.integral_mono_on h0
  · exact (hI.continuousOn_mul (hc.sub continuous_const).continuousOn).abs
  · exact hM
  · intro x _
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (by simpa only [sub_zero] using hL x 0) (Real.rpow_nonneg (abs_nonneg _) _)

theorem normalizedSumBLValues_bounded (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hm : 0<halfMass n p) :
    ∀ z∈normalOneModeSumBLValues n p,z≤halfMoment n p/halfMass n p := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
  apply normalOneModeTest_upper n hn p hp hm ψ hc
  intro x y
  exact (hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith))

theorem zero_mem_normalSumBLValues (n : ℕ) (p : ℝ) :
    0∈normalOneModeSumBLValues n p := by
  refine ⟨fun _=>0,0,0,continuous_const,?_,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro x
    rfl
  · intro x
    norm_num
  · intro x y
    norm_num
  · unfold normalOneModeTest
    simp

theorem clippedTest_mem_normalSumValues (n : ℕ) (p ε : ℝ) (hε : 0<ε) :
    |normalOneModeTest n p (clippedTest ε)|∈normalOneModeSumBLValues n p := by
  obtain ⟨hc,hper,hb,hL⟩ := clippedTest_admissible ε hε
  refine ⟨clippedTest ε,ε/(1+ε),1/(1+ε),hc,hper,by positivity,by positivity,?_,hb,hL,rfl⟩
  rw [←add_div,add_comm ε 1,div_self (by positivity)]

theorem clippedTest_normal_eq (n : ℕ) (p ε : ℝ) (hε : 0<ε) :
    normalOneModeTest n p (clippedTest ε)=oneModeTest n p (clippedTest ε)/halfMass n p := by
  unfold normalOneModeTest oneModeTest
  rw [clippedTest_zero ε hε,mul_zero,sub_zero,sub_zero]

theorem oneModeHalfMass_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n=>halfMass n p) atTop (𝓝 (oneModeProfileMass p)) := by
  have hm := oneModeActualCircleMass_first_correction p hp
  simp_rw [←halfMass_eq_circle] at hm
  have hd := hm.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz : Tendsto (fun n=>halfMass n p-oneModeProfileMass p) atTop (𝓝 0) := by
    apply hd.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hN : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    exact mul_div_cancel_left₀ _ hN
  have hm' := hz.add_const (oneModeProfileMass p)
  simp only [sub_add_cancel,zero_add] at hm'
  exact hm'

theorem oneModeNormalizedSumBL_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*normalOneModeSumBL n p) atTop
      (𝓝 ((∫ y,|y| * |cosTailErrorProfile y|^p)/oneModeProfileMass p)) := by
  let B := (∫ y,|y| * |cosTailErrorProfile y|^p)/oneModeProfileMass p
  let b (n : ℕ) := (n:ℝ)*(halfMoment n p/halfMass n p)
  have hC := oneModeProfileMass_pos p hp
  have hB : 0<B := div_pos (oneModeProfileMoment_pos p hp) hC
  have hm := oneModeHalfMass_tendsto p hp
  have hpos := (tendsto_order.1 hm).1 0 hC
  have hb : Tendsto b atTop (𝓝 B) := by
    apply ((oneModeActualCircleMoment_tendsto p hp).div hm hC.ne').congr'
    exact Eventually.of_forall fun n=>by unfold b halfMoment; simp only [Pi.div_apply]; ring
  have hZero : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  change Tendsto (fun n : ℕ=>(n:ℝ)*normalOneModeSumBL n p) atTop (𝓝 B)
  rw [←max_eq_right hB.le]
  apply tendsto_sum_budget_of_clipped_tests _ _ b _ _ hB hZero hb
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
    have h := normalizedSumBLValues_bounded n hn p hp hm'
    have hU : normalOneModeSumBL n p≤halfMoment n p/halfMass n p :=
      csSup_le ⟨_,zero_mem_normalSumBLValues n p⟩ h
    exact (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)).trans (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
    have h := normalizedSumBLValues_bounded n hn p hp hm'
    have hL : 0≤normalOneModeSumBL n p := le_csSup ⟨_,h⟩ (zero_mem_normalSumBLValues n p)
    exact mul_nonneg (Nat.cast_nonneg _) hL
  · intro ε hε
    let t (n : ℕ) := (n:ℝ)*|normalOneModeTest n p (clippedTest ε)|
    refine ⟨t,?_,?_⟩
    · have ht := ((oneModeClippedCircleMoment_tendsto p ε hp hε).div_const (1+ε)).div hm hC.ne'
      have he : ((∫ y,|y| * |cosTailErrorProfile y|^p)/(1+ε))/oneModeProfileMass p=B/(1+ε) := by unfold B; ring
      rw [he] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
      have hposI : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^p) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [clippedTest_normal_eq n p ε hε,clippedTest_actual_eq n p ε hε,abs_of_nonneg (by positivity)]
      simp only [Pi.div_apply]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
      have hu := normalizedSumBLValues_bounded n hn p hp hm'
      exact mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ (clippedTest_mem_normalSumValues n p ε hε)) (Nat.cast_nonneg _)

#print axioms oneModeNormalizedSumBL_tendsto
end SingleModeSuperquadratic
