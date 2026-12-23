/- SPDX-License-Identifier: MIT -/
import SharpCommonCellOffdiagJoined
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineGeneralP

theorem scalarSquare_dilate_integrable (n m : ℕ) (hn : 2≤n) (hm : 0<m)
    (l r : ℝ) : IntervalIntegrable (fun x=>cosTailError n ((m:ℝ)*x)^2) volume l r := by
  have hmR : 0<(m:ℝ) := by positivity
  have hh := ((cosErrorPower_periodic n 2).intervalIntegrable₀ one_ne_zero
    (cosErrorPower_integral_unit n hn 2 (by norm_num)).1 ((m:ℝ)*l) ((m:ℝ)*r)).comp_mul_left (c := (m:ℝ))
  have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n 2 ((m:ℝ)*x)) volume l r := by
    convert hh using 1 <;> field_simp [hmR.ne']
  simp_rw [cosErrorPower_two_eq_sq] at hI
  exact hI

theorem scalarSquare_dilate_integral_unit_le (n m : ℕ) (hn : 2≤n) (hm : 0<m) :
    (∫ x in (0:ℝ)..1,cosTailError n ((m:ℝ)*x)^2)≤diagonalNearConst/(n:ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := cosErrorPower_integral_dilate n hn 2 (by norm_num) j
  simp_rw [cosErrorPower_two_eq_sq] at h
  rw [Nat.cast_succ,h]
  exact scalarSquare_integral_unit_le n hn

theorem scalarSquare_dilate_integral_sub_le (n m : ℕ) (hn : 2≤n) (hm : 0<m)
    (u v : ℝ) (hu : 0≤u) (huv : u≤v) (hv : v≤1) :
    (∫ x in u..v,cosTailError n ((m:ℝ)*x)^2)≤diagonalNearConst/(n:ℝ) := by
  have hi := scalarSquare_dilate_integrable n m hn hm 0 1
  have hh := intervalIntegral.integral_mono_interval hu huv hv
    (Eventually.of_forall fun x=>sq_nonneg (cosTailError n ((m:ℝ)*x))) hi
  exact hh.trans (scalarSquare_dilate_integral_unit_le n m hn hm)

/-- For common-root residual tests vanishing at zero, the tiny initial
interval contributes O(1/n) uniformly, with no singular point exclusion. -/
theorem common_actual_small_window_rate (ψ : ℝ→ℝ) (L : NNReal)
    (n a b : ℕ) (hn : 2≤n) (ha : 0<a) (hb : 0<b)
    (hψ : LipschitzWith L ψ) (hroot : ψ 0=0) :
    |(n:ℝ)*(∫ x in (0:ℝ)..(1/(n:ℝ)),ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x))|
      ≤ (L:ℝ)*diagonalNearConst/(n:ℝ) := by
  let q := 1/(n:ℝ)
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hq : 0≤q := by positivity
  have hq1 : q≤1 := by dsimp [q]; apply (div_le_iff₀ hn0).2; linarith
  let F := fun x : ℝ=>ψ x*cosTailError n ((a:ℝ)*x)*cosTailError n ((b:ℝ)*x)
  let Maj := fun x : ℝ=>(L:ℝ)*q/2*(cosTailError n ((a:ℝ)*x)^2+cosTailError n ((b:ℝ)*x)^2)
  have hi := (scalarSquare_dilate_integrable n a hn ha 0 q).add (scalarSquare_dilate_integrable n b hn hb 0 q)
  have hM : IntervalIntegrable Maj volume 0 q := hi.const_mul _
  have h := intervalIntegral.norm_integral_le_of_norm_le (f:=F) (g:=Maj) hq
    (Eventually.of_forall fun x hx=>by
      have hx0 : 0<x := hx.1
      have hl := hψ.dist_le_mul x 0
      have hl' : |ψ x|≤(L:ℝ)*x := by simpa [Real.dist_eq,hroot,abs_of_pos hx0] using hl
      have hψq := hl'.trans (mul_le_mul_of_nonneg_left hx.2 (show 0≤(L:ℝ) by positivity))
      rw [Real.norm_eq_abs]
      unfold F Maj
      rw [abs_mul,abs_mul]
      have hh := mul_le_mul_of_nonneg_right hψq (show 0≤|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)| by positivity)
      rw [mul_assoc]
      refine hh.trans ?_
      have hs := sq_nonneg (|cosTailError n ((a:ℝ)*x)|-|cosTailError n ((b:ℝ)*x)|)
      have he : 2*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)≤
          cosTailError n ((a:ℝ)*x)^2+cosTailError n ((b:ℝ)*x)^2 := by
        nlinarith only [hs,sq_abs (cosTailError n ((a:ℝ)*x)),sq_abs (cosTailError n ((b:ℝ)*x))]
      calc
        _ = ((L:ℝ)*q/2)*(2*(|cosTailError n ((a:ℝ)*x)| * |cosTailError n ((b:ℝ)*x)|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)) hM
  rw [Real.norm_eq_abs] at h
  change |(n:ℝ)*(∫ x in (0:ℝ)..q,F x)|≤_
  rw [abs_mul,abs_of_nonneg hn0.le]
  refine (mul_le_mul_of_nonneg_left h hn0.le).trans ?_
  unfold Maj
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (scalarSquare_dilate_integrable n a hn ha 0 q) (scalarSquare_dilate_integrable n b hn hb 0 q)]
  have hA := scalarSquare_dilate_integral_sub_le n a hn ha 0 q le_rfl hq hq1
  have hB := scalarSquare_dilate_integral_sub_le n b hn hb 0 q le_rfl hq hq1
  have he : (n:ℝ)*((L:ℝ)*q/2)=(L:ℝ)/2 := by dsimp [q]; field_simp
  rw [← mul_assoc,he]
  exact (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)).trans_eq (by ring)

#print axioms scalarSquare_dilate_integrable
#print axioms scalarSquare_dilate_integral_unit_le
#print axioms scalarSquare_dilate_integral_sub_le
#print axioms common_actual_small_window_rate
end SineSharpLower
