/- SPDX-License-Identifier: MIT -/
import OneModeActualMaxBLLimit
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def normalOneModeTest (n : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),ψ x* |cosTailError n x|^p)/halfMass n p-ψ 0
def normalOneModeMaxBLValues (n : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤1) ∧
    (∀ x y, |ψ x-ψ y|≤|x-y|) ∧ v=|normalOneModeTest n p ψ|}
def normalOneModeMaxBL (n : ℕ) (p : ℝ) : ℝ := sSup (normalOneModeMaxBLValues n p)

theorem normalizedOneModeMaxBL_exact (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hm : 0<halfMass n p) : normalOneModeMaxBL n p=halfMoment n p/halfMass n p := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) := hI.continuousOn_mul continuous_abs.continuousOn
  have h0 : (-(1/2):ℝ)≤1/2 := by norm_num
  have hMp : 0≤halfMoment n p := by unfold halfMoment; exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg h0 (fun _ _=>by positivity))
  have htest (ψ : ℝ→ℝ) (hc : Continuous ψ) :
      normalOneModeTest n p ψ = (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),(ψ x-ψ 0)*f x)/halfMass n p := by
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
  have hu : ∀ v∈normalOneModeMaxBLValues n p,v≤halfMoment n p/halfMass n p := by
    intro v hv
    obtain ⟨ψ,hc,_,_,hL,rfl⟩ := hv
    rw [htest ψ hc,abs_div,abs_of_pos hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ hm.le
    unfold halfMoment
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
    apply intervalIntegral.integral_mono_on h0
    · exact (hI.continuousOn_mul (hc.sub continuous_const).continuousOn).abs
    · exact hM
    · intro x _
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right (by simpa only [sub_zero] using hL x 0) (Real.rpow_nonneg (abs_nonneg _) _)
  let ψ : ℝ→ℝ := fun x=>circleGap x-1
  have hLip : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun x y=>by simpa [Real.dist_eq,ψ] using gap_test_lipschitz x y
  have hv : halfMoment n p/halfMass n p ∈ normalOneModeMaxBLValues n p := by
    refine ⟨ψ,hLip.continuous,gap_test_periodic,?_,gap_test_lipschitz,?_⟩
    · intro x
      unfold ψ
      rw [abs_le]
      have h := circleGap_bounds x
      constructor <;> linarith
    · rw [htest ψ hLip.continuous]
      have he : (∫ x in (-(1/2):ℝ)..(1/2),(ψ x-ψ 0)*f x)=
        ∫ x in (-(1/2):ℝ)..(1/2),|x| * f x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le h0] at hx
        change (circleGap x-1-(circleGap 0-1))*f x=|x| * f x
        rw [gap_abs_half x (abs_le.mpr hx),circleGap_eq_on_half (by norm_num) (by norm_num)]
        ring
      rw [he]
      change halfMoment n p/halfMass n p=|halfMoment n p/halfMass n p|
      exact (abs_of_nonneg (div_nonneg hMp hm.le)).symm
  unfold normalOneModeMaxBL
  exact le_antisymm (csSup_le ⟨_,hv⟩ hu) (le_csSup ⟨_,hu⟩ hv)

theorem normalOneModeMaxBL_tendsto (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*normalOneModeMaxBL n p) atTop
      (𝓝 ((∫ y,|y| * |cosTailErrorProfile y|^p)/oneModeProfileMass p)) := by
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
  have hpos := oneModeProfileMass_pos p hp
  have h := (oneModeActualCircleMoment_tendsto p hp).div hm' hpos.ne'
  apply h.congr'
  filter_upwards [(tendsto_order.1 hm').1 0 hpos,eventually_ge_atTop (2:ℕ)] with n hn hn2
  rw [normalizedOneModeMaxBL_exact n hn2 p hp hn]
  unfold halfMoment
  simp only [Pi.div_apply]
  ring

#print axioms normalOneModeMaxBL_tendsto
end SingleModeSuperquadratic
