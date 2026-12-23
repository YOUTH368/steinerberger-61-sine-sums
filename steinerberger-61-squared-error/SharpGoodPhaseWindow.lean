/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory intervalIntegral
open scoped BigOperators
namespace SineSharpLower

def goodPhase (ω x : ℝ) : ℝ := max 0 (|Real.sin (ω*x)|-9/10)

theorem goodPhase_nonneg (ω x : ℝ) : 0≤goodPhase ω x := le_max_left _ _
theorem goodPhase_le_one (ω x : ℝ) : goodPhase ω x≤1 := by
  unfold goodPhase
  exact max_le (by norm_num) (by linarith [Real.abs_sin_le_one (ω*x)])

theorem goodPhase_continuous (ω : ℝ) : Continuous (goodPhase ω) := by
  unfold goodPhase
  fun_prop

theorem goodPhase_periodic {ω : ℝ} (hω : 0<ω) :
    Function.Periodic (goodPhase ω) (2*Real.pi/ω) := by
  intro x
  unfold goodPhase
  rw [mul_add,show ω*(2*Real.pi/ω)=2*Real.pi by field_simp [hω.ne'],
    Real.sin_add_two_pi]

/-- Every complete sinusoidal period contributes a definite integral
of a continuous cutoff supported on the good-phase region. -/
theorem goodPhase_one_period {ω : ℝ} (hω : 0<ω) :
    1/(100*ω) ≤ ∫ x in (0:ℝ)..(2*Real.pi/ω), goodPhase ω x := by
  let a := (Real.pi/2-1/10)/ω
  let b := (Real.pi/2+1/10)/ω
  have ha : 0≤a := by dsimp [a]; exact div_nonneg (by linarith [Real.pi_gt_three]) hω.le
  have hab : a≤b := by dsimp [a,b]; exact div_le_div_of_nonneg_right (by linarith) hω.le
  have hb : b≤2*Real.pi/ω := by dsimp [b]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hω.le
  have hI (x : ℝ) (hx : x∈Icc a b) : (1/20:ℝ)≤goodPhase ω x := by
    have hlo : Real.pi/2-1/10≤ω*x := by
      have h := (div_le_iff₀ hω).mp hx.1
      linarith only [h]
    have hhi : ω*x≤Real.pi/2+1/10 := by
      have h := (le_div_iff₀ hω).mp hx.2
      linarith only [h]
    have ht : |ω*x-Real.pi/2|≤1/10 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hs : (ω*x-Real.pi/2)^2≤(1/10:ℝ)^2 := sq_le_sq.mpr (by simpa using ht)
    have hc : 19/20≤Real.cos (ω*x-Real.pi/2) := by
      have h := Real.one_sub_sq_div_two_le_cos (x:=ω*x-Real.pi/2)
      linarith only [h,hs]
    have hsin : Real.sin (ω*x)=Real.cos (ω*x-Real.pi/2) := by rw [Real.cos_sub_pi_div_two]
    unfold goodPhase
    apply le_trans _ (le_max_right _ _)
    rw [hsin,abs_of_nonneg (by linarith [hc])]
    linarith
  have h₁ : (∫ _ : ℝ in a..b, (1/20:ℝ))≤∫ x in a..b,goodPhase ω x :=
    intervalIntegral.integral_mono_on hab (intervalIntegrable_const) ((goodPhase_continuous ω).intervalIntegrable a b) hI
  have h₂ : (∫ x in a..b, goodPhase ω x)≤∫ x in (0:ℝ)..(2*Real.pi/ω),goodPhase ω x :=
    intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall (goodPhase_nonneg ω)) ((goodPhase_continuous ω).intervalIntegrable _ _)
  calc
    _ = (∫ _ : ℝ in a..b,(1/20:ℝ)) := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      dsimp [a,b]
      field_simp [hω.ne']
      ring
    _ ≤ _ := h₁.trans h₂

/-- Every interval at least two periods long captures a uniform linear
amount of good phase, with no arithmetic alignment hypothesis. -/
theorem goodPhase_window {ω a b : ℝ} (hω : 0<ω)
    (hsize : 4*Real.pi/ω≤b-a) :
    (b-a)/(400*Real.pi)≤∫ x in a..b,goodPhase ω x := by
  let T := 2*Real.pi/ω
  let k : ℤ := ⌊(b-a)/T⌋
  have hT : 0<T := by dsimp [T]; positivity
  have h2 : 2≤(b-a)/T := by
    apply (le_div_iff₀ hT).2
    change 2*(2*Real.pi/ω)≤b-a
    calc
      _ = 4*Real.pi/ω := by ring
      _ ≤ _ := hsize
  have hkle : (k:ℝ)≤(b-a)/T := Int.floor_le _
  have hklo : (b-a)/T-1<(k:ℝ) := Int.sub_one_lt_floor _
  have hkhalf : (b-a)/(2*T)≤(k:ℝ) := by
    rw [show (b-a)/(2*T)=((b-a)/T)/2 by ring]
    linarith only [h2,hklo]
  have hk0 : 0≤(k:ℝ) := by
    have hb : 0≤b-a := by linarith only [(le_div_iff₀ hT).mp h2,hT]
    exact (div_nonneg hb (by positivity)).trans hkhalf
  have hend : a+k•T≤b := by
    rw [zsmul_eq_mul]
    have h := (le_div_iff₀ hT).mp hkle
    linarith
  have ha : a≤a+k•T := by rw [zsmul_eq_mul]; linarith [mul_nonneg hk0 hT.le]
  have hi : ∀ a b : ℝ, IntervalIntegrable (goodPhase ω) volume a b :=
    fun a b=>(goodPhase_continuous ω).intervalIntegrable a b
  have hperiod := goodPhase_periodic hω
  change Function.Periodic (goodPhase ω) T at hperiod
  have hrep := hperiod.intervalIntegral_add_zsmul_eq k a hi
  rw [hperiod.intervalIntegral_add_eq a 0,zero_add,zsmul_eq_mul] at hrep
  have hsub : (∫ x in a..a+k•T,goodPhase ω x)≤∫ x in a..b,goodPhase ω x :=
    intervalIntegral.integral_mono_interval le_rfl ha hend
      (Filter.Eventually.of_forall (goodPhase_nonneg ω)) (hi a b)
  have hm := goodPhase_one_period hω
  change 1/(100*ω)≤∫ x in 0..T,goodPhase ω x at hm
  calc
    _ = ((b-a)/(2*T))*(1/(100*ω)) := by
      dsimp [T]
      field_simp [hω.ne',Real.pi_ne_zero]
      ring
    _ ≤ (k:ℝ)*(1/(100*ω)) := mul_le_mul_of_nonneg_right hkhalf (by positivity)
    _ ≤ (k:ℝ)*(∫ x in 0..T,goodPhase ω x) := mul_le_mul_of_nonneg_left hm hk0
    _ = (∫ x in a..a+k•T,goodPhase ω x) := by simpa only [zsmul_eq_mul] using hrep.symm
    _ ≤ _ := hsub

#print axioms goodPhase_one_period
#print axioms goodPhase_window
end SineSharpLower
