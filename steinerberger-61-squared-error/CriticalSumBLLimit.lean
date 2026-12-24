/- SPDX-License-Identifier: MIT -/
import CriticalClippedMoment
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open SingleModeSuperquadratic Stein61 Stein61Rate

theorem criticalSumValues_subset_max (n : ℕ) :
    oneModeSumBLValues n 2 ⊆ oneModeMaxBLValues n 2 := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
  exact ⟨ψ,hc,hper,fun x=>(hb x).trans (by linarith),
    fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith)),rfl⟩

theorem criticalNormalSumValues_subset_max (n : ℕ) :
    normalOneModeSumBLValues n 2 ⊆ normalOneModeMaxBLValues n 2 := by
  intro z hz
  obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
  exact ⟨ψ,hc,hper,fun x=>(hb x).trans (by linarith),
    fun x y=>(hLip x y).trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith)),rfl⟩

theorem criticalSum_BL_tendsto :
    Tendsto (fun n : ℕ=>(n:ℝ)*oneModeSumBL n 2/Real.log (n:ℝ)) atTop
      (𝓝 (1/(2*Real.pi)^2)) := by
  let B : ℝ := 1/(2*Real.pi)^2
  have hB : 0<B := by unfold B;positivity
  have hZero : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hMax := criticalMaxBL_tendsto
  change Tendsto (fun n : ℕ=>(n:ℝ)*oneModeSumBL n 2/Real.log (n:ℝ)) atTop (𝓝 B)
  rw [←max_eq_right hB.le]
  apply tendsto_sum_budget_of_clipped_tests _ _ _ _ _ hB hZero hMax
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hu : ∀ z∈oneModeMaxBLValues n 2,z≤halfMoment n 2+1/(2*(n:ℝ)) := by
      intro z hz
      obtain ⟨ψ,hc,_,hb,hL,rfl⟩ := hz
      exact (criticalOneModeTest_upper n hn ψ hc hb hL).trans
        (by rw [criticalProfileMass_eq];linarith [criticalHalfMass_error n (by omega)])
    have hM : BddAbove (oneModeMaxBLValues n 2) := ⟨_,hu⟩
    have hS : (oneModeSumBLValues n 2).Nonempty := ⟨_,oneModeMass_mem_sumValues n 2⟩
    have h := csSup_le_csSup hM hS (criticalSumValues_subset_max n)
    change (n:ℝ)*oneModeSumBL n 2/Real.log (n:ℝ)≤max 0 ((n:ℝ)*oneModeMaxBL n 2/Real.log (n:ℝ))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))).trans (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hu : ∀ z∈oneModeSumBLValues n 2,z≤halfMoment n 2+1/(2*(n:ℝ)) := by
      intro z hz
      obtain ⟨ψ,hc,_,hb,hL,rfl⟩ := criticalSumValues_subset_max n hz
      exact (criticalOneModeTest_upper n hn ψ hc hb hL).trans
        (by rw [criticalProfileMass_eq];linarith [criticalHalfMass_error n (by omega)])
    have h0 : 0≤oneModeSumBL n 2 := (abs_nonneg _).trans (le_csSup ⟨_,hu⟩ (oneModeMass_mem_sumValues n 2))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h0) (Real.log_nonneg (by linarith))
  · intro ε hε
    let t (n : ℕ) := (n:ℝ)*|oneModeTest n 2 (clippedTest ε)|/Real.log (n:ℝ)
    refine ⟨t,?_,?_⟩
    · apply ((criticalClippedMoment_tendsto ε hε).div_const (1+ε)).congr'
      filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hpos : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^(2:ℝ)) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [clippedTest_actual_eq n 2 ε hε,abs_of_nonneg (by positivity)]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
      have hu : ∀ z∈oneModeSumBLValues n 2,z≤halfMoment n 2+1/(2*(n:ℝ)) := by
        intro z hz
        obtain ⟨ψ,hc,_,hb,hL,rfl⟩ := criticalSumValues_subset_max n hz
        exact (criticalOneModeTest_upper n hn ψ hc hb hL).trans
          (by rw [criticalProfileMass_eq];linarith [criticalHalfMass_error n (by omega)])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_csSup ⟨_,hu⟩ (clippedTest_mem_sumValues n 2 ε hε)) (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))

theorem critical_normalTest_centered_eq (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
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

theorem critical_normalTest_upper (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p)
    (hm : 0<halfMass n p) (ψ : ℝ→ℝ) (hc : Continuous ψ)
    (hL : ∀ x y, |ψ x-ψ y|≤|x-y|) :
    |normalOneModeTest n p ψ|≤halfMoment n p/halfMass n p := by
  rw [critical_normalTest_centered_eq n hn p hp hm ψ hc,abs_div,abs_of_pos hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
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

theorem criticalNormalizedSumBL_tendsto :
    Tendsto (fun n : ℕ=>(n:ℝ)*normalOneModeSumBL n 2/Real.log (n:ℝ)) atTop
      (𝓝 (2/(2*Real.pi)^2)) := by
  let B : ℝ := 2/(2*Real.pi)^2
  have hB : 0<B := by unfold B;positivity
  have hZero : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hMax := criticalNormalizedMaxBL_tendsto
  have hpos := (tendsto_order.1 criticalHalfMass_tendsto).1 0 (by norm_num : (0:ℝ)<1/2)
  change Tendsto (fun n : ℕ=>(n:ℝ)*normalOneModeSumBL n 2/Real.log (n:ℝ)) atTop (𝓝 B)
  rw [←max_eq_right hB.le]
  apply tendsto_sum_budget_of_clipped_tests _ _ _ _ _ hB hZero hMax
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hM : BddAbove (normalOneModeMaxBLValues n 2) := by
      refine ⟨halfMoment n 2/halfMass n 2,?_⟩
      intro z hz
      obtain ⟨ψ,hc,_,_,hL,rfl⟩ := hz
      exact critical_normalTest_upper n hn 2 (by norm_num) hm ψ hc hL
    have h := csSup_le_csSup hM ⟨_,zero_mem_normalSumBLValues n 2⟩ (criticalNormalSumValues_subset_max n)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))).trans (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sSup_nonneg (fun z hz=> by
      obtain ⟨ψ,G,L,hc,hper,hG,hL,hGL,hb,hLip,rfl⟩ := hz
      exact abs_nonneg _))) (Real.log_nonneg (by linarith))
  · intro ε hε
    let t (n : ℕ) := (n:ℝ)*|normalOneModeTest n 2 (clippedTest ε)|/Real.log (n:ℝ)
    refine ⟨t,?_,?_⟩
    · have ht := ((criticalClippedMoment_tendsto ε hε).div_const (1+ε)).div criticalHalfMass_tendsto (by norm_num : (1/2:ℝ)≠0)
      have he : ((1/(2*Real.pi)^2)/(1+ε))/(1/2)=B/(1+ε) := by unfold B;ring
      rw [he] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm
      have hposI : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^(2:ℝ)) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [clippedTest_normal_eq n 2 ε hε,clippedTest_actual_eq n 2 ε hε,abs_of_nonneg (by positivity)]
      simp only [Pi.div_apply]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm
      have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
      have hM : BddAbove (normalOneModeSumBLValues n 2) := by
        refine ⟨halfMoment n 2/halfMass n 2,?_⟩
        intro z hz
        obtain ⟨ψ,hc,_,_,hL,rfl⟩ := criticalNormalSumValues_subset_max n hz
        exact critical_normalTest_upper n hn 2 (by norm_num) hm ψ hc hL
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_csSup hM (clippedTest_mem_normalSumValues n 2 ε hε)) (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))

#print axioms criticalSum_BL_tendsto
#print axioms criticalNormalizedSumBL_tendsto
end SineSquareTail
