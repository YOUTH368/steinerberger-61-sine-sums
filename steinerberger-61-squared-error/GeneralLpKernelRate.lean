/- SPDX-License-Identifier: MIT -/
import GeneralLpKernel
set_option warningAsError true
noncomputable section
open Filter MeasureTheory intervalIntegral
open scoped Topology
namespace SineSquareTail

theorem harmonic_euler_error_bound (n : ℕ) (hn : 0 < n) :
    |((harmonic n:ℚ):ℝ)-Real.log n-Real.eulerMascheroniConstant| ≤ 1/(n:ℝ) := by
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  unfold Real.eulerMascheroniSeq at hlo
  simp only [Real.eulerMascheroniSeq',hn.ne',if_false] at hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hhi.le)]
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n:ℝ)+1) hnR)
  rw [Real.log_div (by positivity) hnR.ne'] at hlog
  have he : ((n:ℝ)+1)/(n:ℝ)-1=1/(n:ℝ) := by field_simp; ring
  rw [he] at hlog
  linarith

theorem log_sin_abs_error_halfcell (x : ℝ) (hx : x≠0) (hhalf : |x| ≤Real.pi/2) :
    |Real.log (|Real.sin x|) -Real.log (|x|)| ≤ Real.pi*|x|^2/12 := by
  have ha : 0 <  |x| := abs_pos.mpr hx
  have hs := Real.mul_abs_le_abs_sin hhalf
  have hb : 0 <  |Real.sin x| := lt_of_lt_of_le (by positivity) hs
  have hba : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have hlog : Real.log (|Real.sin x|) ≤ Real.log (|x|) := Real.log_le_log hb hba
  rw [abs_of_nonpos (sub_nonpos.mpr hlog),neg_sub]
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  refine h.trans ?_
  have hd : |x| -|Real.sin x| ≤ |x|^3/6 :=
    (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub x (Real.sin x)).trans (Real.abs_sub_sin_le x))
  rw [div_sub_one hb.ne']
  apply (div_le_iff₀ hb).mpr
  calc
    _ ≤ |x|^3/6 := hd
    _ = (Real.pi*|x|^2/12)*((2/Real.pi)*|x|) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem scaledLogSin_error_bound (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : y≠0)
    (hhalf : |y| ≤(n:ℝ)/2) :
    |Real.log (2*|Real.sin (Real.pi*(y/(n:ℝ)))|)+Real.log n -
      Real.log (2*|Real.pi*y|)| ≤ Real.pi*|Real.pi*(y/(n:ℝ))|^2/12 := by
  let x := Real.pi*(y/(n:ℝ))
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx : x≠0 := by dsimp [x]; exact mul_ne_zero Real.pi_ne_zero (div_ne_zero hy hnR.ne')
  have hh : |x| ≤Real.pi/2 := by
    dsimp [x]
    rw [abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos hnR]
    calc
      _ ≤ Real.pi*((n:ℝ)/2/(n:ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhalf hnR.le) Real.pi_pos.le
      _ = _ := by field_simp
  have hs := Real.mul_abs_le_abs_sin hh
  have hspos : 0 <  |Real.sin x| := lt_of_lt_of_le (by positivity) hs
  have hxp : 0 <  |x| := abs_pos.mpr hx
  have he : |Real.pi*y| = (n:ℝ)*|x| := by
    dsimp [x]
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hnR]
    field_simp
  have hlog : Real.log (2*|Real.sin x|)+Real.log (n:ℝ)-Real.log (2*|Real.pi*y|)
      = Real.log (|Real.sin x|) -Real.log (|x|) := by
    rw [he,Real.log_mul (by norm_num : (2:ℝ)≠0) hspos.ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) (mul_ne_zero hnR.ne' hxp.ne'),
      Real.log_mul hnR.ne' hxp.ne']
    ring
  change |Real.log (2*|Real.sin x|)+Real.log (n:ℝ)-Real.log (2*|Real.pi*y|)| ≤ _
  rw [hlog]
  exact log_sin_abs_error_halfcell x hx hh

theorem cosTailError_scaled_error_bound (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : y≠0)
    (hhalf : |y| ≤(n:ℝ)/2) :
    |Stein61Rate.cosTailError n (y/(n:ℝ))-cosTailErrorProfile y| ≤
      |2*Real.pi*y|^2/(n:ℝ)+1/(n:ℝ)+Real.pi*|Real.pi*(y/(n:ℝ))|^2/12 := by
  have h1 := cosHarmonic_scaled_diff_approx n hn y
  have h2 := harmonic_euler_error_bound n hn
  have h3 := scaledLogSin_error_bound n hn y hy hhalf
  let a := Stein61.cosHarmonic n (y/(n:ℝ))-(harmonic n:ℚ)-
    ∫ t in (0:ℝ)..1,rescaledCosDiff (2*Real.pi*y) t
  let b := ((harmonic n:ℚ):ℝ)-Real.log n-Real.eulerMascheroniConstant
  let c := Real.log (2*|Real.sin (Real.pi*(y/(n:ℝ)))|)+Real.log n-Real.log (2*|Real.pi*y|)
  have he : Stein61Rate.cosTailError n (y/(n:ℝ))-cosTailErrorProfile y=a+b+c := by
    unfold Stein61Rate.cosTailError cosTailErrorProfile a b c
    ring
  rw [he]
  calc
    _ ≤ |a+b|+|c| := abs_add_le _ _
    _ ≤ (|a|+|b|)+|c| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

#print axioms harmonic_euler_error_bound
#print axioms log_sin_abs_error_halfcell
#print axioms cosTailError_scaled_error_bound
end SineSquareTail
