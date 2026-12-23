/- SPDX-License-Identifier: MIT -/
import SharpPairIntegratedJoined
import GeneralLpTail
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61Global SineGeneralP

def pairTailPower (n a : ℕ) (p x : ℝ) : ℝ := |cosTailError n ((a:ℝ)*x)|^p

def pairTailMoment (n : ℕ) (p : ℝ) : ℝ := ∫ x in (0:ℝ)..1, |cosTailError n x|^p

theorem pairTailMoment_le (n : ℕ) (hn : 2≤n) (p : ℝ) (hp : 1<p) :
    pairTailMoment n p≤ scalarTailMassConst p/(n:ℝ) := by
  unfold pairTailMoment
  have h := cosErrorPower_p_moment_unit_upper n hn p hp
  change (∫ x in (0:ℝ)..1,|cosTailError n x|^p)≤_ at h
  apply h.trans_eq
  unfold scalarTailMassConst
  have hnR : 0<(n:ℝ) := by positivity
  field_simp [hnR.ne',show p-1≠0 by linarith]
  ring

theorem pairTailPower_nonneg (n a : ℕ) (p x : ℝ) : 0≤pairTailPower n a p x :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem pairTailPower_intervalIntegrable (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (p : ℝ) (hp : 0<p) (u v : ℝ) :
    IntervalIntegrable (pairTailPower n a p) volume u v := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have hh := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
    (cosErrorPower_integral_unit n hn p hp).1 ((a:ℝ)*u) ((a:ℝ)*v)).comp_mul_left (c:=(a:ℝ))
  have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n p ((a:ℝ)*x)) volume u v := by
    convert hh using 1 <;> field_simp [haR.ne']
  change IntervalIntegrable (fun x : ℝ => cosErrorPower n p ((a:ℝ)*x)) volume u v
  exact hI

theorem pairTailPower_integrableOn_cell (n a j : ℕ) (hn : 2≤n) (ha : 0<a)
    (p : ℝ) (hp : 0<p) :
    IntegrableOn (pairTailPower n a p) (nearestPairCell a j) volume := by
  rw [nearestPairCell_eq_Icc]
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ?_).1
    (pairTailPower_intervalIntegrable n a hn ha p hp _ _)
  linarith [show 0≤1/(2*(a:ℝ)) by positivity]

theorem pairTailPower_integral_unit (n a : ℕ) (hn : 2≤n) (ha : 0<a)
    (p : ℝ) (hp : 0<p) :
    (∫ x in (0:ℝ)..1,pairTailPower n a p x)=pairTailMoment n p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h := cosErrorPower_integral_dilate n hn p hp m
  simpa only [pairTailPower,pairTailMoment,cosErrorPower,cosTailError,Nat.cast_succ] using h

/-- Exact local r-power tail integral over any full nearest-grid cell. -/
theorem pairTailPower_integral_cell (n a j : ℕ) (ha : 0<a)
    (p : ℝ) :
    (∫ x in nearestPairCell a j,pairTailPower n a p x)=pairTailMoment n p/(a:ℝ) := by
  have haR : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  let l : ℝ := (j:ℝ)/(a:ℝ)-1/(2*(a:ℝ))
  let r : ℝ := (j:ℝ)/(a:ℝ)+1/(2*(a:ℝ))
  have hlr : l≤r := by dsimp [l,r]; linarith [show 0≤1/(2*(a:ℝ)) by positivity]
  rw [nearestPairCell_eq_Icc]
  change (∫ x in Icc l r,pairTailPower n a p x)=_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlr]
  unfold pairTailPower pairTailMoment
  rw [intervalIntegral.integral_comp_mul_left (fun y=>|cosTailError n y|^p) haR.ne']
  have hperiod : Function.Periodic (fun y => |cosTailError n y|^p) 1 := by
    intro y
    change |cosTailError n (y+1)|^p=|cosTailError n y|^p
    rw [(cosTailError_periodic_exact n) y]
  have hr : (a:ℝ)*r=(a:ℝ)*l+1 := by dsimp [l,r]; field_simp; ring
  rw [hr,hperiod.intervalIntegral_add_eq ((a:ℝ)*l) 0,zero_add,smul_eq_mul]
  ring

#print axioms pairTailMoment_le
#print axioms pairTailPower_integrableOn_cell
#print axioms pairTailPower_integral_cell
end SineSquareTail
