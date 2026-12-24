/- SPDX-License-Identifier: MIT -/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option warningAsError true
namespace NormalizedQuarticGap

theorem pi_lt22over7 : Real.pi < 22/7 :=
  Real.pi_lt_d4.trans (by norm_num)

theorem log30_gt : (17:ℝ)/5 < Real.log 30 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hp : Real.exp (17/5:ℝ)^5 < (30:ℝ)^5 := by
    rw [←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    have he : Real.exp 17 = Real.exp 1^17 := by
      rw [←Real.exp_nat_mul]
      norm_num
    rw [he]
    calc
      _ < (2.7182818286:ℝ)^17 := by
        gcongr
        exact Real.exp_one_lt_d9
      _ < _ := by norm_num
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (5:ℕ)≠0)).1 hp

theorem gamma_lt_three_fifths : Real.eulerMascheroniConstant < 3/5 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 30
  have hh : ((harmonic 30:ℚ):ℝ)<4 := by norm_num
  rw [Real.eulerMascheroniSeq'] at h
  simp only [OfNat.ofNat_ne_zero,if_false,Nat.cast_ofNat] at h
  linarith [log30_gt]

theorem log_two_pi_lt : Real.log (2*Real.pi)<37/20 := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).2
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤37/20) 12
  refine lt_of_lt_of_le ?_ h
  calc
    2*Real.pi < 44/7 := by linarith [pi_lt22over7]
    _ < _ := by
      simp_rw [Finset.sum_range_succ,Nat.factorial_succ]
      norm_num

theorem one_sub_cos_quadratic (x : ℝ) : 1-Real.cos x≤x^2/2 := by
  have he : Real.cos x=1-2*Real.sin (x/2)^2 := by
    rw [←Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  have hs := Real.sin_sq_le_sq (x := x/2)
  rw [he]
  nlinarith

theorem one_sub_cos_quartic (x : ℝ) (h0 : 0≤x) (h2 : x≤2) :
    x^2/2-x^4/24 ≤ 1-Real.cos x := by
  set z := x/2 with hz
  have hz0 : 0≤z := by linarith
  have hz1 : z≤1 := by linarith
  have hzz : z^2≤1 := by nlinarith
  have hlow : 0≤z-z^3/6 := by
    calc
      _ = z*(1-z^2/6) := by ring
      _ ≥ 0 := mul_nonneg hz0 (by linarith)
  have hs := Real.sin_ge_sub_cube hz0
  have hsq := pow_le_pow_left₀ hlow hs 2
  have he : Real.cos x=1-2*Real.sin z^2 := by
    rw [←Real.cos_two_mul_eq_one_sub]
    congr 1
    linarith
  have hx : x=2*z := by linarith
  rw [he,hx]
  nlinarith [sq_nonneg (z^3)]

#print axioms gamma_lt_three_fifths
#print axioms log_two_pi_lt
#print axioms one_sub_cos_quadratic
#print axioms one_sub_cos_quartic
end NormalizedQuarticGap
