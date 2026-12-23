/- SPDX-License-Identifier: MIT -/
import SharpZeroGroupActual
import SharpGoodPhaseWindow
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

def zeroGroupPrefix (n M : ℕ) (x : ℝ) : ℝ :=
    ∑ i∈(Finset.range M).filter (fun i : ℕ =>((i:ℝ)+1)*x≤1/2),
        coeff i*cosTailError n (((i:ℝ)+1)*x)

/-- Lower bound for the actual zero-assigned finite group at positive
half-cell points of its dominant oscillatory phase. -/
theorem zeroGroupPrefix_pointwise (n M : ℕ) (hM : 0<M) (x : ℝ)
    (hx : 0<x) (hx2 : x≤1/2) (hsmall : abelW (n+1)≤x/10)
    (hgood : (9/10:ℝ)≤|abelU n x|) :
    (1/200)*coeff 0*abelW n/x ≤ |zeroGroupPrefix n M x| := by
  unfold zeroGroupPrefix
  exact zero_group_actual_lower n x ((Finset.range M).filter (fun i : ℕ => ((i:ℝ)+1)*x≤1/2))
    (by simp [hM]; simpa only [one_div] using hx2) hx hx2 hsmall hgood (fun i hi => (mem_filter.mp hi).2)

/-- Actual finite nearest-zero group integrated lower bound. The only
integrability hypothesis is on the displayed weighted finite group
integral; full global discrepancy needs control of the other groups. -/
theorem zeroGroupPrefix_window_lower (n M : ℕ) (hM : 0<M)
    (p : ℝ) (hp : 0<p) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) (hb : b≤1/2)
    (hsmall : abelW (n+1)≤a/10)
    (hlen : 4*Real.pi/((2*(n:ℝ)+1)*Real.pi)≤b-a)
    (hfi : IntervalIntegrable (fun x=>x*|zeroGroupPrefix n M x|^p) volume a b) :
    (a*((1/200)*coeff 0*abelW n/b)^p)*(b-a)/(400*Real.pi) ≤
      ∫ x in a..b,x*|zeroGroupPrefix n M x|^p := by
  let ω := (2*(n:ℝ)+1)*Real.pi
  let C := a*((1/200)*coeff 0*abelW n/b)^p
  have hω : 0<ω := by dsimp [ω]; positivity
  have hb0 : 0<b := ha.trans_le hab
  have hC : 0≤C := by
    dsimp [C]
    exact mul_nonneg ha.le (Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coeff_nonneg_zeroGroup 0)) (abelW_pos _).le) hb0.le) _)
  have hpoint (x : ℝ) (hx : x∈Icc a b) :
      C*goodPhase ω x≤x*|zeroGroupPrefix n M x|^p := by
    have hx0 := ha.trans_le hx.1
    unfold goodPhase
    by_cases hphase : |Real.sin (ω*x)|≤9/10
    · rw [max_eq_left (sub_nonpos.mpr hphase),mul_zero]
      positivity
    · have hgood : (9/10:ℝ)≤|abelU n x| := by
        change (9/10:ℝ)≤|Real.sin (ω*x)|
        exact le_of_lt (lt_of_not_ge hphase)
      have hlower := zeroGroupPrefix_pointwise n M hM x hx0 (hx.2.trans hb)
        (hsmall.trans (by linarith only [hx.1])) hgood
      have hcoef : 0≤(1/200)*coeff 0*abelW n := by
        exact mul_nonneg (mul_nonneg (by norm_num) (coeff_nonneg_zeroGroup 0)) (abelW_pos _).le
      have hB : (1/200)*coeff 0*abelW n/b≤|zeroGroupPrefix n M x| :=
        (div_le_div_of_nonneg_left hcoef hx0 hx.2).trans hlower
      have hpB := Real.rpow_le_rpow (div_nonneg hcoef hb0.le) hB hp.le
      have hbase : C≤x*|zeroGroupPrefix n M x|^p := by
        exact mul_le_mul hx.1 hpB (by positivity) (by positivity)
      have hph : max 0 (|Real.sin (ω*x)|-9/10)≤1 := goodPhase_le_one ω x
      exact (mul_le_mul_of_nonneg_left hph hC).trans (by simpa only [mul_one] using hbase)
  have hI := intervalIntegral.integral_mono_on hab
    ((goodPhase_continuous ω).intervalIntegrable a b |>.const_mul C) hfi hpoint
  rw [intervalIntegral.integral_const_mul] at hI
  have hwindow := goodPhase_window hω (show 4*Real.pi/ω≤b-a from hlen)
  calc
    _ = C*((b-a)/(400*Real.pi)) := by dsimp [C]; ring
    _ ≤ C*(∫ x in a..b,goodPhase ω x) := mul_le_mul_of_nonneg_left hwindow hC
    _ ≤ _ := hI

#print axioms zeroGroupPrefix_window_lower
end SineSharpLower
