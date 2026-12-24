/- SPDX-License-Identifier: MIT -/
import OneModeActualCircleMoment
import SharpPairPointwise
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def halfMass (n : ℕ) (p : ℝ) : ℝ := (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2), |cosTailError n x|^p)
def halfMoment (n : ℕ) (p : ℝ) : ℝ := (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2), |x| * |cosTailError n x|^p)
def oneModeTest (n : ℕ) (p : ℝ) (ψ : ℝ→ℝ) : ℝ :=
  (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),ψ x* |cosTailError n x|^p)-oneModeProfileMass p*ψ 0

def oneModeMaxBLValues (n : ℕ) (p : ℝ) : Set ℝ :=
  {v|∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤1) ∧
    (∀ x y, |ψ x-ψ y|≤|x-y|) ∧ v=|oneModeTest n p ψ|}
def oneModeMaxBL (n : ℕ) (p : ℝ) : ℝ := sSup (oneModeMaxBLValues n p)

theorem gap_abs_half (x : ℝ) (hx : |x|≤1/2) : circleGap x=|x| := by
  obtain ⟨k,hk⟩ := circleGap_nearest_int x
  have hle := circleGap_le_dist_int x 0
  simp only [Int.cast_zero,sub_zero] at hle
  rw [hk]
  apply le_antisymm (by rwa [←hk]) 
  by_cases hk0 : k=0
  · simp [hk0]
  · have hk1 : 1≤|(k:ℝ)| := by exact_mod_cast (show 1≤|k| by rw [le_abs]; omega)
    have ht := abs_sub_abs_le_abs_sub (k:ℝ) x
    rw [abs_sub_comm] at ht
    linarith

theorem gap_test_periodic : Function.Periodic (fun x=>circleGap x-1) 1 := by
  intro x
  change min (Int.fract (x+1)) (1-Int.fract (x+1))-1 = min (Int.fract x) (1-Int.fract x)-1
  rw [show x+1=x+((1:ℤ):ℝ) by norm_num,Int.fract_add_intCast]

theorem gap_test_lipschitz (x y : ℝ) :
    |(circleGap x-1)-(circleGap y-1)|≤|x-y| := by
  have hx := circleGap_le_abs_sub_add x y
  have hy := circleGap_le_abs_sub_add y x
  rw [abs_sub_comm y x] at hy
  rw [abs_le]
  constructor <;> linarith

theorem halfMass_eq_circle (n : ℕ) (p : ℝ) : halfMass n p =
    (n:ℝ)*(∫ x in (0:ℝ)..1, |cosTailError n x|^p) := by
  have hperiod : Function.Periodic (fun y=>|cosTailError n y|^p) 1 := by
    intro y
    change |cosTailError n (y+1)|^p=|cosTailError n y|^p
    rw [cosTailError_periodic_exact]
  unfold halfMass
  have h := hperiod.intervalIntegral_add_eq (-(1/2):ℝ) 0
  norm_num at h
  exact congrArg (fun x=>(n:ℝ)*x) h

theorem oneModeTest_upper (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p) (ψ : ℝ→ℝ)
    (hc : Continuous ψ) (hb : ∀ x, |ψ x|≤1) (hL : ∀ x y, |ψ x-ψ y|≤|x-y|) :
    |oneModeTest n p ψ|≤|halfMass n p-oneModeProfileMass p|+halfMoment n p := by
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
  · exact mul_le_of_le_one_right (abs_nonneg _) (hb 0)
  · unfold halfMoment
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h0 : (-(1/2):ℝ)≤1/2 := by norm_num
    refine (intervalIntegral.abs_integral_le_integral_abs h0).trans ?_
    apply intervalIntegral.integral_mono_on h0
    · exact (show IntervalIntegrable (fun x=>(ψ x-ψ 0)*f x) volume (-(1/2)) (1/2) by simp_rw [sub_mul]; exact hD).abs
    · exact hM
    · intro x _
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right (by simpa only [sub_zero] using hL x 0) (Real.rpow_nonneg (abs_nonneg _) _)

theorem gap_test_exact (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p) :
    oneModeTest n p (fun x=>circleGap x-1)=oneModeProfileMass p-halfMass n p+halfMoment n p := by
  let f : ℝ→ℝ := fun x=>|cosTailError n x|^p
  have hI : IntervalIntegrable f volume (-(1/2)) (1/2) :=
    (cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero (cosErrorPower_integral_unit n hn p (by linarith)).1 _ _
  have hM : IntervalIntegrable (fun x=>|x| * f x) volume (-(1/2)) (1/2) :=
    hI.continuousOn_mul continuous_abs.continuousOn
  unfold oneModeTest halfMass halfMoment
  have hg : circleGap 0=0 := by rw [circleGap_eq_on_half (by norm_num) (by norm_num)]
  dsimp only
  rw [hg]
  have hE : (∫ x in (-(1/2):ℝ)..(1/2),(circleGap x-1)*f x) =
      ∫ x in (-(1/2):ℝ)..(1/2),(|x|-1)*f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    change (circleGap x-1)*f x=(|x|-1)*f x
    rw [gap_abs_half x (abs_le.mpr hx)]
  change (n:ℝ)*(∫ x in (-(1/2):ℝ)..(1/2),(circleGap x-1)*f x)-oneModeProfileMass p*(0-1)=_
  rw [hE]
  simp_rw [sub_mul,one_mul]
  rw [intervalIntegral.integral_sub hM hI]
  unfold f
  ring

theorem oneModeMaxBL_exact_of_mass_le (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 2<p)
    (hm : halfMass n p≤oneModeProfileMass p) :
    oneModeMaxBL n p=oneModeProfileMass p-halfMass n p+halfMoment n p := by
  have hM : 0≤halfMoment n p := by
    unfold halfMoment
    exact mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg (by norm_num)
      (fun x _=>mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hu : ∀ z∈oneModeMaxBLValues n p,z≤oneModeProfileMass p-halfMass n p+halfMoment n p := by
    intro z hz
    obtain ⟨ψ,hc,_,hb,hL,rfl⟩ := hz
    have h := oneModeTest_upper n hn p hp ψ hc hb hL
    rwa [abs_of_nonpos (sub_nonpos.mpr hm),neg_sub] at h
  let ψ : ℝ→ℝ := fun x=>circleGap x-1
  have hv : oneModeProfileMass p-halfMass n p+halfMoment n p ∈ oneModeMaxBLValues n p := by
    refine ⟨ψ,?_,gap_test_periodic,?_,gap_test_lipschitz,?_⟩
    · have hLip : LipschitzWith 1 ψ := LipschitzWith.of_dist_le_mul fun x y=>by simpa [Real.dist_eq,ψ] using gap_test_lipschitz x y
      exact hLip.continuous
    · intro x
      unfold ψ
      rw [abs_le]
      have h := circleGap_bounds x
      constructor <;> linarith
    · unfold ψ
      rw [gap_test_exact n hn p hp,abs_of_nonneg (by linarith)]
  unfold oneModeMaxBL
  exact le_antisymm (csSup_le ⟨_,hv⟩ hu) (le_csSup ⟨_,hu⟩ hv)

#print axioms oneModeMaxBL_exact_of_mass_le
end SingleModeSuperquadratic
