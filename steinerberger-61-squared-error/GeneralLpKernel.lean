/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option warningAsError true
noncomputable section
open MeasureTheory Filter intervalIntegral
open scoped Topology Interval
namespace SineSquareTail

/-- Quantitative right-endpoint Riemann approximation for every Lipschitz real function. -/
theorem uniform_riemann_sum_error (f : ℝ → ℝ) (hf : Continuous f)
    (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y : ℝ, |f x - f y| ≤ L*|x-y|)
    (n : ℕ) (hn : 0 < n) :
    |(∑ k ∈ Finset.range n, f (((k:ℝ)+1)/(n:ℝ)))/(n:ℝ) -
      ∫ x in (0:ℝ)..1, f x| ≤ L/(n:ℝ) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let a : ℕ → ℝ := fun k => (k:ℝ)/(n:ℝ)
  have hstep (k : ℕ) : a (k+1)-a k=1/(n:ℝ) := by
    dsimp [a]; push_cast; ring
  have ha (k : ℕ) : a k ≤ a (k+1) := by have h := hstep k; linarith [one_div_pos.mpr hnR]
  have h0 : a 0=0 := by simp [a]
  have h1 : a n=1 := by simp [a,hnR.ne']
  have hsum := sum_integral_adjacent_intervals (μ:=volume) (f:=f) (a:=a) (n:=n) (fun k _ => hf.intervalIntegrable (a k) (a (k+1)))
  rw [h0,h1] at hsum
  have hterm (k : ℕ) :
      f (a (k+1))/(n:ℝ) - (∫ x in a k..a (k+1), f x) =
        ∫ x in a k..a (k+1), f (a (k+1))-f x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,hstep]
    ring
  have hbound (k : ℕ) : |f (a (k+1))/(n:ℝ) - (∫ x in a k..a (k+1), f x)| ≤
      L/(n:ℝ)^2 := by
    rw [hterm]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x => f (a (k+1))-f x)
      (a:=a k) (b:=a (k+1)) (C:=L/(n:ℝ)) (fun x hx => by
        rw [Real.norm_eq_abs]
        have hmem : x ∈ Set.Ioc (a k) (a (k+1)) := by simpa [Set.uIoc_of_le (ha k)] using hx
        have habs : |a (k+1)-x| ≤ 1/(n:ℝ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hmem.2)]
          linarith [hstep k,hmem.1.le]
        exact (hlip _ _).trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left habs hL))
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (ha k)),hstep] at h
    exact h.trans_eq (by ring)
  have hrewrite : (∑ k ∈ Finset.range n, f (((k:ℝ)+1)/(n:ℝ))) =
      ∑ k ∈ Finset.range n, f (a (k+1)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp [a,Nat.cast_add]
  rw [hrewrite,Finset.sum_div,← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range n, |f (a (k+1))/(n:ℝ) - (∫ x in a k..a (k+1), f x)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range n) (fun k => f (a (k+1))/(n:ℝ) -
        (∫ x in a k..a (k+1), f x))
    _ ≤ ∑ _k ∈ Finset.range n, L/(n:ℝ)^2 := Finset.sum_le_sum fun k _ => hbound k
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp

/-- Continuous extension of (cos(a*t)-1)/t, written as an integral to avoid the removable singularity. -/
def rescaledCosDiff (a t : ℝ) : ℝ :=
  -a * ∫ s in (0:ℝ)..1, Real.sin (a*t*s)

theorem rescaledCosDiff_cont (a : ℝ) : Continuous (rescaledCosDiff a) := by
  unfold rescaledCosDiff
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t s : ℝ => Real.sin (a*t*s))
  fun_prop

theorem rescaledCosDiff_eq_quotient (a t : ℝ) (ht : t ≠ 0) :
    rescaledCosDiff a t = (Real.cos (a*t)-1)/t := by
  by_cases ha : a=0
  · subst a; simp [rescaledCosDiff]
  unfold rescaledCosDiff
  rw [intervalIntegral.integral_comp_mul_left Real.sin (mul_ne_zero ha ht), integral_sin]
  simp only [mul_zero,mul_one,Real.cos_zero,smul_eq_mul]
  field_simp
  ring

theorem rescaledCosDiff_lipschitz (a t u : ℝ) :
    |rescaledCosDiff a t-rescaledCosDiff a u| ≤ |a|^2*|t-u| := by
  unfold rescaledCosDiff
  rw [← mul_sub,abs_mul,abs_neg,
    ← intervalIntegral.integral_sub ((show Continuous (fun s : ℝ => Real.sin (a*t*s)) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun s : ℝ => Real.sin (a*u*s)) by fun_prop).intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun s => Real.sin (a*t*s)-Real.sin (a*u*s))
    (a:=(0:ℝ)) (b:=1) (C:=|a| * |t-u|) (fun s hs => by
      rw [Real.norm_eq_abs]
      have hs' : s ∈ Set.Ioc (0:ℝ) 1 := by simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs
      calc
        _ ≤ |a*t*s-a*u*s| := Real.abs_sin_sub_sin_le _ _
        _ = |a| * |t-u| * |s| := by rw [show a*t*s-a*u*s=a*(t-u)*s by ring,abs_mul,abs_mul]
        _ ≤ |a| * |t-u| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs'.1.le]; exact hs'.2) (by positivity)
        _ = _ := mul_one _)
  simp only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] at h
  calc
    _ ≤ |a| * (|a| * |t-u|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

theorem cosHarmonic_scaled_diff_approx (n : ℕ) (hn : 0 < n) (y : ℝ) :
    |Stein61.cosHarmonic n (y/(n:ℝ))-(harmonic n:ℚ) -
      ∫ t in (0:ℝ)..1, rescaledCosDiff (2*Real.pi*y) t| ≤ |2*Real.pi*y|^2/(n:ℝ) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hH : ((harmonic n:ℚ):ℝ)=∑ i ∈ Finset.range n, (1:ℝ)/((i+1:ℕ):ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  have he : Stein61.cosHarmonic n (y/(n:ℝ))-(harmonic n:ℚ) =
      (∑ k ∈ Finset.range n, rescaledCosDiff (2*Real.pi*y) (((k:ℝ)+1)/(n:ℝ)))/(n:ℝ) := by
    rw [Stein61.cosHarmonic,hH,← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have hk : 0 < (k:ℝ)+1 := by positivity
    rw [rescaledCosDiff_eq_quotient _ _ (by positivity)]
    push_cast
    rw [show 2*Real.pi*(y/(n:ℝ))*((k:ℝ)+1)=(2*Real.pi*y)*(((k:ℝ)+1)/(n:ℝ)) by ring]
    field_simp
  rw [he]
  exact uniform_riemann_sum_error _ (rescaledCosDiff_cont _) _ (by positivity)
    (rescaledCosDiff_lipschitz _) n hn

theorem cosHarmonic_scaled_diff_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ => Stein61.cosHarmonic n (y/(n:ℝ))-(harmonic n:ℚ)) atTop
      (𝓝 (∫ t in (0:ℝ)..1, rescaledCosDiff (2*Real.pi*y) t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (g:=fun n : ℕ => |2*Real.pi*y|^2/(n:ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simpa only [Real.norm_eq_abs] using cosHarmonic_scaled_diff_approx n hn y
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem scaledSin_tendsto (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ)*Real.sin (Real.pi*(y/(n:ℝ)))) atTop
      (𝓝 (Real.pi*y)) := by
  have ht : Tendsto (fun n : ℕ => Real.pi*y/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := (Real.continuous_sinc.continuousAt.tendsto.comp ht)
  change Tendsto (fun n : ℕ => Real.sinc (Real.pi*y/(n:ℝ))) atTop (𝓝 (Real.sinc 0)) at hs
  rw [Real.sinc_zero] at hs
  have h := (tendsto_const_nhds (x:=Real.pi*y)).mul hs
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) hnR.ne')]
  rw [show Real.pi*(y/(n:ℝ)) = Real.pi*y/(n:ℝ) by ring]
  field_simp [Real.pi_ne_zero,hy]

theorem scaledLogSin_tendsto (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (2*|Real.sin (Real.pi*(y/(n:ℝ)))|)+Real.log n) atTop
      (𝓝 (Real.log (2*|Real.pi*y|))) := by
  have hsin := scaledSin_tendsto y hy
  have hpos : 0 < 2*|Real.pi*y| := by
    exact mul_pos (by norm_num) (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hy))
  have hmul := hsin.abs.const_mul 2
  have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hmul
  apply hlog.congr'
  have hev : ∀ᶠ n : ℕ in atTop, 0 < |(n:ℝ)*Real.sin (Real.pi*(y/(n:ℝ)))| :=
    hsin.abs.eventually (Ioi_mem_nhds (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hy)))
  filter_upwards [eventually_ge_atTop (1:ℕ),hev] with n hn hnn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hsin0 : Real.sin (Real.pi*(y/(n:ℝ))) ≠ 0 := by
    intro h
    rw [h,mul_zero,abs_zero] at hnn
    exact (lt_irrefl _ hnn)
  change Real.log (2*|(n:ℝ)*Real.sin (Real.pi*(y/(n:ℝ)))|) = _
  rw [abs_mul,abs_of_pos hnR,
    show 2*((n:ℝ)*|Real.sin (Real.pi*(y/(n:ℝ)))|) = (2*|Real.sin (Real.pi*(y/(n:ℝ)))|)*n by ring,
    Real.log_mul (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hsin0)) hnR.ne']

/-- Fixed microscopic profile of the scalar tail error as a finite-interval expression.
No identification with an improper oscillatory integral is asserted in this module. -/
def cosTailErrorProfile (y : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, rescaledCosDiff (2*Real.pi*y) t) +
    Real.eulerMascheroniConstant + Real.log (2*|Real.pi*y|)

theorem cosTailError_scaled_tendsto (y : ℝ) (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => Stein61Rate.cosTailError n (y/(n:ℝ))) atTop
      (𝓝 (cosTailErrorProfile y)) := by
  have h1 := cosHarmonic_scaled_diff_tendsto y
  have h2 := Real.tendsto_harmonic_sub_log
  have h3 := scaledLogSin_tendsto y hy
  apply ((h1.add h2).add h3).congr
  intro n
  unfold Stein61Rate.cosTailError
  ring

#print axioms cosTailError_scaled_tendsto
#print axioms cosHarmonic_scaled_diff_approx
#print axioms uniform_riemann_sum_error
end SineSquareTail
