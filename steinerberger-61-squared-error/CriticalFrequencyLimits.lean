/- SPDX-License-Identifier: MIT -/
import FrequencyBLBoundsPositivePower
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SineSquareTail
open SingleModeSuperquadratic Stein61 Stein61Rate

theorem criticalHalfMass_le_profile (n : ℕ) (hn : 0<n) :
    halfMass n 2≤oneModeProfileMass 2 := by
  rw [criticalHalfMass_eq,criticalProfileMass_eq]
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have h := (tail_bounds (Nat.succ_pos n)).2
  push_cast at h
  have ht : 1/((n:ℝ)+1)+1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) := by
    field_simp
    nlinarith
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.trans ht) hN.le) (by norm_num)).trans_eq ?_
  field_simp

theorem criticalScaledMassError_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)*|halfMass n 2-oneModeProfileMass 2|/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hl0 : 0<Real.log (n:ℝ) := Real.log_pos (by linarith)
  have h := criticalHalfMass_error n (by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hl0, abs_mul, abs_of_pos hn0,abs_abs,criticalProfileMass_eq]
  apply div_le_div_of_nonneg_right _ hl0.le
  exact (mul_le_mul_of_nonneg_left h hn0.le).trans_eq (by field_simp)

theorem criticalScaledMoment_tendsto :
    Tendsto (fun n : ℕ => (n:ℝ)*halfMoment n 2/Real.log (n:ℝ)) atTop (𝓝 (1/(2*Real.pi)^2)) := by
  apply criticalCircleMoment_tendsto.congr
  intro n
  unfold halfMoment
  ring

theorem criticalFreqMaxBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ => (n:ℝ)*freqMaxBL n m 2/Real.log (n:ℝ)) atTop
      (𝓝 ((1/(2*Real.pi)^2)/(m:ℝ))) := by
  have h := criticalScaledMassError_tendsto.add (criticalScaledMoment_tendsto.div_const (m:ℝ))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hl := criticalHalfMass_le_profile n (by omega)
  rw [freqMaxBL_exact_gt_one n m hn hm 2 (by norm_num) hl,
    abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
  ring

theorem criticalFreqNormalMaxBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ => (n:ℝ)*freqNormalMaxBL n m 2/Real.log (n:ℝ)) atTop
      (𝓝 ((2/(2*Real.pi)^2)/(m:ℝ))) := by
  have h := (criticalScaledMoment_tendsto.div_const (m:ℝ)).div criticalHalfMass_tendsto (by norm_num : (1/2:ℝ)≠0)
  have he : ((1/(2*Real.pi)^2)/(m:ℝ))/(1/2)=(2/(2*Real.pi)^2)/(m:ℝ) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),(tendsto_order.1 criticalHalfMass_tendsto).1 0 (by norm_num : (0:ℝ)<1/2)] with n hn hpos
  rw [freqNormalMaxBL_exact_gt_one n m hn hm 2 (by norm_num) hpos]
  simp only [Pi.div_apply]
  ring

theorem criticalFreqSumBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ => (n:ℝ)*freqSumBL n m 2/Real.log (n:ℝ)) atTop
      (𝓝 ((1/(2*Real.pi)^2)/(m:ℝ))) := by
  let B : ℝ := (1/(2*Real.pi)^2)/(m:ℝ)
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hB : 0<B := by unfold B;positivity
  let a (n : ℕ) := (n:ℝ)*|halfMass n 2-oneModeProfileMass 2|/Real.log (n:ℝ)
  let b (n : ℕ) := (n:ℝ)*(halfMoment n 2/(m:ℝ))/Real.log (n:ℝ)
  have hb : Tendsto b atTop (𝓝 B) := by
    apply (criticalScaledMoment_tendsto.div_const (m:ℝ)).congr
    intro n
    unfold b
    ring
  change Tendsto (fun n : ℕ => (n:ℝ)*freqSumBL n m 2/Real.log (n:ℝ)) atTop (𝓝 B)
  rw [←max_eq_right hB.le]
  apply tendsto_sum_budget_of_clipped_tests _ a b 0 B hB criticalScaledMassError_tendsto hb
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hn0 := Nat.cast_nonneg (α:=ℝ) n
    have hl : 0≤Real.log (n:ℝ) := Real.log_nonneg (by linarith)
    have h := freqSumBLValues_bounded_gt_one n m hn hm 2 (by norm_num)
    have hU : freqSumBL n m 2≤max |halfMass n 2-oneModeProfileMass 2| (halfMoment n 2/(m:ℝ)) :=
      csSup_le ⟨_,freqMass_mem_sumValues_gt_one n m hn hm 2 (by norm_num)⟩ h
    have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU hn0) hl
    unfold a b
    rw [mul_max_of_nonneg _ _ hn0] at hv
    simp_rw [div_eq_mul_inv] at hv ⊢
    rwa [max_mul_of_nonneg _ _ (inv_nonneg.mpr hl)] at hv
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have h := freqSumBLValues_bounded_gt_one n m hn hm 2 (by norm_num)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_csSup ⟨_,h⟩ (freqMass_mem_sumValues_gt_one n m hn hm 2 (by norm_num))) (Nat.cast_nonneg _))
      (Real.log_nonneg (by linarith))
  · intro δ hδ
    let ε := (m:ℝ)*δ
    have hε : 0<ε := by unfold ε;positivity
    let t (n : ℕ) := (n:ℝ)*|freqTest n m 2 (freqClip m ε)|/Real.log (n:ℝ)
    refine ⟨t,?_,?_⟩
    · have ht := (criticalClippedMoment_tendsto ε hε).div_const ((m:ℝ)+ε)
      have he : (1/(2*Real.pi)^2)/((m:ℝ)+ε)=B/(1+δ) := by unfold B ε;field_simp
      rw [he] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hpos : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^(2:ℝ)) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [freqClip_test_eq_gt_one n m hn hm 2 ε (by norm_num) hε,abs_of_nonneg (by positivity)]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
      have hu := freqSumBLValues_bounded_gt_one n m hn hm 2 (by norm_num)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_csSup ⟨_,hu⟩ (freqClip_mem_sumValues n m hm 2 ε hε)) (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))

theorem criticalFreqNormalSumBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ => (n:ℝ)*freqNormalSumBL n m 2/Real.log (n:ℝ)) atTop
      (𝓝 ((2/(2*Real.pi)^2)/(m:ℝ))) := by
  let B : ℝ := (2/(2*Real.pi)^2)/(m:ℝ)
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hB : 0<B := by unfold B;positivity
  let b (n : ℕ) := (n:ℝ)*((halfMoment n 2/(m:ℝ))/halfMass n 2)/Real.log (n:ℝ)
  have hb : Tendsto b atTop (𝓝 B) := by
    have h := (criticalScaledMoment_tendsto.div_const (m:ℝ)).div criticalHalfMass_tendsto (by norm_num : (1/2:ℝ)≠0)
    have he : ((1/(2*Real.pi)^2)/(m:ℝ))/(1/2)=B := by unfold B;ring
    rw [he] at h
    apply h.congr
    intro n
    unfold b
    simp only [Pi.div_apply]
    ring
  have hpos := (tendsto_order.1 criticalHalfMass_tendsto).1 0 (by norm_num : (0:ℝ)<1/2)
  have hZero : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  change Tendsto (fun n : ℕ => (n:ℝ)*freqNormalSumBL n m 2/Real.log (n:ℝ)) atTop (𝓝 B)
  rw [←max_eq_right hB.le]
  apply tendsto_sum_budget_of_clipped_tests _ _ b _ _ hB hZero hb
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have h := freqNormalSumBLValues_bounded_gt_one n m hn hm 2 (by norm_num) hm'
    have hU : freqNormalSumBL n m 2≤(halfMoment n 2/(m:ℝ))/halfMass n 2 :=
      csSup_le ⟨_,freqZero_mem_normalSumValues n m 2⟩ h
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))).trans (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have h := freqNormalSumBLValues_bounded_gt_one n m hn hm 2 (by norm_num) hm'
    have hL : 0≤freqNormalSumBL n m 2 := le_csSup ⟨_,h⟩ (freqZero_mem_normalSumValues n m 2)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) (Real.log_nonneg (by linarith))
  · intro δ hδ
    let ε := (m:ℝ)*δ
    have hε : 0<ε := by unfold ε;positivity
    let t (n : ℕ) := (n:ℝ)*|freqNormalTest n m 2 (freqClip m ε)|/Real.log (n:ℝ)
    refine ⟨t,?_,?_⟩
    · have ht := ((criticalClippedMoment_tendsto ε hε).div_const ((m:ℝ)+ε)).div criticalHalfMass_tendsto (by norm_num : (1/2:ℝ)≠0)
      have he : ((1/(2*Real.pi)^2)/((m:ℝ)+ε))/(1/2)=B/(1+δ) := by unfold B ε;field_simp
      rw [he] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
      have hposI : 0≤(∫ x in (-(1/2):ℝ)..(1/2),min |x| ε * |cosTailError n x|^(2:ℝ)) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _=>by positivity
      unfold t
      rw [freqClip_normal_eq_gt_one n m hn hm 2 ε (by norm_num) hε,
        freqClip_test_eq_gt_one n m hn hm 2 ε (by norm_num) hε,abs_of_nonneg (by positivity)]
      simp only [Pi.div_apply]
      ring
    · filter_upwards [eventually_ge_atTop (2:ℕ),hpos] with n hn hm'
      have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
      have hu := freqNormalSumBLValues_bounded_gt_one n m hn hm 2 (by norm_num) hm'
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_csSup ⟨_,hu⟩ (freqClip_mem_normalSumValues n m hm 2 ε hε)) (Nat.cast_nonneg _)) (Real.log_nonneg (by linarith))

#print axioms criticalFreqMaxBL_tendsto
#print axioms criticalFreqNormalMaxBL_tendsto
#print axioms criticalFreqSumBL_tendsto
#print axioms criticalFreqNormalSumBL_tendsto
end SineSquareTail
