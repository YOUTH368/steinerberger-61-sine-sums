/- SPDX-License-Identifier: MIT -/
import SharpScalarAbelBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
set_option warningAsError true
noncomputable section
namespace SineSharpLower


def scalarLead (n : ℕ) (x : ℝ) : ℝ :=
  abelW n*abelU n x/(2*Real.sin (Real.pi*x))

theorem halfcell_sin_bounds (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    2*x≤Real.sin (Real.pi*x) ∧ Real.sin (Real.pi*x)≤Real.pi*x := by
  have h1 := Real.mul_le_sin (show 0≤Real.pi*x by positivity)
      (show Real.pi*x≤Real.pi/2 by nlinarith [Real.pi_pos])
  constructor
  · convert h1 using 1
    field_simp [Real.pi_ne_zero]
  · exact Real.sin_le (by positivity)

theorem scalarLead_error_abstract (n : ℕ) (x T : ℝ) (hx : 0<x) (hx2 : x≤1/2)
    (h : |2*Real.sin (Real.pi*x)*T-abelW n*abelU n x|≤abelW n*abelW (n+1)/Real.sin (Real.pi*x)) :
    |T-scalarLead n x| ≤ abelW n*abelW (n+1)/(8*x^2) := by
  have hs := halfcell_sin_bounds x hx hx2
  have hs0 : 0<Real.sin (Real.pi*x) := by linarith
  have he : 2*Real.sin (Real.pi*x)*(T-scalarLead n x) =
      2*Real.sin (Real.pi*x)*T-abelW n*abelU n x := by
    unfold scalarLead
    field_simp
  rw [← he,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.sin (Real.pi*x))] at h
  have hh : |T-scalarLead n x|≤(abelW n*abelW (n+1)/Real.sin (Real.pi*x))/(2*Real.sin (Real.pi*x)) :=
    (le_div_iff₀ (show 0<2*Real.sin (Real.pi*x) by positivity)).2 (by rw [mul_comm]; exact h)
  refine hh.trans ?_
  rw [div_div]
  apply div_le_div_of_nonneg_left (mul_nonneg (abelW_pos _).le (abelW_pos _).le) (by positivity)
  nlinarith [mul_le_mul hs.1 hs.1 (show 0≤2*x by positivity) hs0.le]

theorem scalarLead_abs (n : ℕ) (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |scalarLead n x|≤abelW n/(4*x) := by
  have hs := halfcell_sin_bounds x hx hx2
  have hs0 : 0<Real.sin (Real.pi*x) := by linarith
  unfold scalarLead
  rw [abs_div,abs_mul,abs_of_pos (abelW_pos _),abs_of_pos (by positivity : 0<2*Real.sin (Real.pi*x))]
  calc
    _ ≤ (abelW n*1)/(2*Real.sin (Real.pi*x)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abelU_abs _ _) (abelW_pos _).le) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      apply div_le_div_of_nonneg_left (abelW_pos _).le (by positivity)
      linarith

theorem scalar_square_error_abstract (n : ℕ) (x T : ℝ) (hx : 0<x) (hx2 : x≤1/2)
    (hAbel : |2*Real.sin (Real.pi*x)*T-abelW n*abelU n x|≤abelW n*abelW (n+1)/Real.sin (Real.pi*x))
    (hE : |T|≤abelW n/(2*x)) :
    |x*T^2-x*scalarLead n x^2| ≤ abelW n^2*abelW (n+1)/(x^2) := by
  have hl := scalarLead_error_abstract n x T hx hx2 hAbel
  have hL := scalarLead_abs n x hx hx2
  have hp := abelW_pos n
  have hp' := abelW_pos (n+1)
  rw [show x*T^2-x*scalarLead n x^2 =
      x*((T-scalarLead n x)*(T+scalarLead n x)) by ring,
    abs_mul,abs_mul,abs_of_pos hx]
  have hsum : |T+scalarLead n x|≤abelW n/(2*x)+abelW n/(4*x) :=
    (abs_add_le _ _).trans (add_le_add hE hL)
  calc
    _ ≤ x*(abelW n*abelW (n+1)/(8*x^2)*(abelW n/(2*x)+abelW n/(4*x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hl hsum (abs_nonneg _) (by positivity)) hx.le
    _ = (3/32:ℝ)*(abelW n^2*abelW (n+1)/(x^2)) := by field_simp; ring
    _ ≤ _ := by
      have h : 0≤abelW n^2*abelW (n+1)/(x^2) := by positivity
      nlinarith

theorem reciprocal_sin_sq_error (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |1/Real.sin (Real.pi*x)^2-1/(Real.pi*x)^2|≤Real.pi^2/12 := by
  let u := Real.pi*x
  let s := Real.sin u
  have hu : 0<u := by dsimp [u]; positivity
  have h := halfcell_sin_bounds x hx hx2
  have hs : 0<s := by dsimp [s,u]; linarith [h.1]
  have hsu : s≤u := h.2
  have hlu : 2*x≤s := h.1
  have hdiff : u-s≤u^3/6 := by
    have hh := Real.abs_sub_sin_le u
    rw [abs_of_nonneg (sub_nonneg.mpr hsu),abs_of_pos hu] at hh
    exact hh
  change |1/s^2-1/u^2|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hs.le hsu _)))]
  rw [div_sub_div _ _ (pow_ne_zero _ hs.ne') (pow_ne_zero _ hu.ne')]
  apply (div_le_iff₀ (by positivity : 0<s^2*u^2)).2
  norm_num
  have hmul := mul_le_mul hdiff (add_le_add_right hsu u) (by positivity : 0≤u+s) (by positivity : 0≤u^3/6)
  have hs2 : 4*x^2≤s^2 := by nlinarith [mul_le_mul hlu hlu (show 0≤2*x by positivity) hs.le]
  have hprod := mul_le_mul_of_nonneg_right hs2 (show 0≤u^2*(Real.pi^2/12) by positivity)
  dsimp [u] at *
  nlinarith

def diagonalModel (n : ℕ) (x : ℝ) : ℝ :=
  abelW n^2*abelU n x^2/(4*Real.pi^2*x)

theorem scalarLead_model_error (n : ℕ) (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |x*scalarLead n x^2-diagonalModel n x|≤abelW n^2 := by
  have hs := halfcell_sin_bounds x hx hx2
  have hs0 : 0<Real.sin (Real.pi*x) := by linarith
  have hu : |abelU n x|≤1 := abelU_abs n x
  have hp := abelW_pos n
  have he : x*scalarLead n x^2-diagonalModel n x =
      (x*abelW n^2*abelU n x^2/4)*(1/Real.sin (Real.pi*x)^2-1/(Real.pi*x)^2) := by
    unfold scalarLead diagonalModel
    field_simp [Real.pi_ne_zero,hs0.ne',hx.ne']
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity)]
  have hu2 : abelU n x^2≤1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  calc
    _ ≤ (x*abelW n^2*abelU n x^2/4)*(Real.pi^2/12) :=
      mul_le_mul_of_nonneg_left (reciprocal_sin_sq_error x hx hx2) (by positivity)
    _ ≤ (1/2*abelW n^2*1/4)*(Real.pi^2/12) := by
      gcongr
    _ ≤ _ := by
      have hh : Real.pi^2≤16 := by nlinarith [Real.pi_pos,Real.pi_le_four, mul_nonneg (sub_nonneg.mpr Real.pi_le_four) (show 0≤Real.pi+4 by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (abelW n))]

theorem diagonal_model_error_abstract (n : ℕ) (x T : ℝ) (hx : 0<x) (hx2 : x≤1/2)
    (hAbel : |2*Real.sin (Real.pi*x)*T-abelW n*abelU n x|≤abelW n*abelW (n+1)/Real.sin (Real.pi*x))
    (hE : |T|≤abelW n/(2*x)) :
    |x*T^2-diagonalModel n x|≤abelW n^2*abelW (n+1)/(x^2)+abelW n^2 := by
  rw [show x*T^2-diagonalModel n x =
      (x*T^2-x*scalarLead n x^2)+(x*scalarLead n x^2-diagonalModel n x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (scalar_square_error_abstract n x T hx hx2 hAbel hE) (scalarLead_model_error n x hx hx2))

#print axioms scalarLead_error_abstract
#print axioms diagonal_model_error_abstract
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
namespace SineSharpLower
open Stein61 Stein61Rate

theorem scalarTail_abs (n : ℕ) (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |cosTailError n x|≤abelW n/(2*x) := by
  have hs := halfcell_sin_bounds x hx hx2
  have hs0 : 0<Real.sin (Real.pi*x) := by linarith
  unfold cosTailError
  rw [abs_of_pos hs0]
  have h := cosHarmonic_logSin_far n x hx hx2
  convert h using 1
  unfold abelW
  push_cast
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  field_simp [hx.ne']

theorem scalarLead_error (n : ℕ) (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |cosTailError n x-scalarLead n x| ≤ abelW n*abelW (n+1)/(8*x^2) :=
  scalarLead_error_abstract n x (cosTailError n x) hx hx2 (scalar_abel_actual n x hx hx2)

theorem diagonal_model_error (n : ℕ) (x : ℝ) (hx : 0<x) (hx2 : x≤1/2) :
    |x*cosTailError n x^2-diagonalModel n x|≤abelW n^2*abelW (n+1)/(x^2)+abelW n^2 :=
  diagonal_model_error_abstract n x (cosTailError n x) hx hx2 (scalar_abel_actual n x hx hx2)
    (scalarTail_abs n x hx hx2)

#print axioms scalarLead_error
#print axioms diagonal_model_error
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate

theorem scalarTail_continuousOn_positive (n : ℕ) (a b : ℝ) (ha : 0<a) (hb : b≤1/2) :
    ContinuousOn (cosTailError n) (Icc a b) := by
  have hh : Continuous (cosHarmonic n) := by
    unfold cosHarmonic
    fun_prop
  have hlog : ContinuousOn (fun x : ℝ=>Real.log (2*|Real.sin (Real.pi*x)|)) (Icc a b) := by
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have h := halfcell_sin_bounds x (ha.trans_le hx.1) (hx.2.trans hb)
    have hs : 0<Real.sin (Real.pi*x) := by linarith [ha.trans_le hx.1]
    exact mul_ne_zero (by norm_num) (abs_pos.mpr hs.ne').ne'
  exact hh.continuousOn.add hlog

theorem scalarDiagonal_integrable_positive (n : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb : b≤1/2) :
    IntervalIntegrable (fun x=>x*cosTailError n x^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact continuousOn_id.mul ((scalarTail_continuousOn_positive n a b ha hb).pow 2)

theorem diagonalModel_integrable (n : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (diagonalModel n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold diagonalModel abelU
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact mul_ne_zero (by positivity : 4*Real.pi^2≠0) (ha.trans_le hx.1).ne'

theorem invSq_integral (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 1/x^2)=1/a-1/b := by
  have hzero : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le hab]; simp [not_le.mpr ha]
  have hz := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,hzero⟩)
  norm_num [zpow_neg,zpow_natCast] at hz
  calc
    _ = (b⁻¹ - a⁻¹)/(-1:ℝ) := by simpa [one_div] using hz
    _ = _ := by ring

/-- Integral comparison on an arbitrary positive cut interval. -/
theorem diagonal_integral_model_error (n : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb : b≤1/2) :
    |(∫ x in a..b, x*cosTailError n x^2)-(∫ x in a..b, diagonalModel n x)|≤
       abelW n^2*abelW (n+1)*(1/a-1/b)+abelW n^2*(b-a) := by
  have hI := scalarDiagonal_integrable_positive n a b ha hab hb
  have hJ := diagonalModel_integrable n a b ha hab
  rw [← intervalIntegral.integral_sub hI hJ]
  have hi : IntervalIntegrable (fun x : ℝ=>1/x^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun x hx=>pow_ne_zero _ (ha.trans_le hx.1).ne')
  have hiM := (hi.const_mul (abelW n^2*abelW (n+1))).add
      (intervalIntegrable_const (c:=abelW n^2) : IntervalIntegrable (fun _ : ℝ=>abelW n^2) volume a b)
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f:=fun x : ℝ=>x*cosTailError n x^2-diagonalModel n x)
    (g:=fun x : ℝ=>(abelW n^2*abelW (n+1))*(1/x^2)+abelW n^2) hab
    (Eventually.of_forall fun x hx=>by
      rw [Real.norm_eq_abs]
      have hh := diagonal_model_error n x (ha.trans hx.1) (hx.2.trans hb)
      convert hh using 1; ring) hiM
  rw [Real.norm_eq_abs,intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,invSq_integral a b ha hab,intervalIntegral.integral_const,smul_eq_mul] at h
  linarith


#print axioms diagonal_integral_model_error
end SineSharpLower
