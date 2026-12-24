/- SPDX-License-Identifier: MIT -/
import SharpSuperMidpointNarrow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval BigOperators
namespace SingleModeSuperquadratic
open SuperquadraticMidpointCell

/-- Symmetric cancellation improves the reciprocal cell error by a factor
of the frequency plus a further power of the reciprocal distance. -/
theorem improved_reciprocal_cosine_cell_error (A k : ℝ) (hk : 1≤k) :
    |(∫ x in (-(1/2:ℝ))..(1/2),Real.cos (A*(k+x))/(k+x)) -
      (Real.cos (A*k)/k)*cellAverage A|≤ |A|/(4*k^2)+1/(2*k^3) := by
  have hk0 : 0<k := by linarith
  let u (x : ℝ) := Real.cos (A*(k+x))/(k+x)
  let v (x : ℝ) := Real.cos (A*(k+x))/k
  let w (x : ℝ) := Real.cos (A*k)*x/k^2
  have hab : (-(1/2:ℝ))≤1/2 := by norm_num
  have hu : IntervalIntegrable u volume (-(1/2:ℝ)) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply (show Continuous (fun x : ℝ=>Real.cos (A*(k+x))) by fun_prop).continuousOn.div
      (show Continuous (fun x:ℝ=>k+x) by fun_prop).continuousOn
    intro x hx
    linarith [hx.1]
  have hv : IntervalIntegrable v volume (-(1/2:ℝ)) (1/2) := by
    apply Continuous.intervalIntegrable
    unfold v;fun_prop
  have hw : IntervalIntegrable w volume (-(1/2:ℝ)) (1/2) := by
    apply Continuous.intervalIntegrable
    unfold w;fun_prop
  have he : (∫ x in (-(1/2:ℝ))..(1/2),v x)=(Real.cos (A*k)/k)*cellAverage A := by
    unfold v
    rw [intervalIntegral.integral_div,cosine_cell_integral]
    ring
  have hw0 : (∫ x in (-(1/2:ℝ))..(1/2),w x)=0 := by
    unfold w
    simp_rw [show ∀ x:ℝ,Real.cos (A*k)*x/k^2=(Real.cos (A*k)/k^2)*x by intro x;ring]
    rw [intervalIntegral.integral_const_mul]
    have hh : (∫ x in (-(1/2:ℝ))..(1/2),x) = 0 := by
      have hh := (integral_pow (n:=1) (a:=(-(1/2:ℝ))) (b:=(1/2:ℝ)))
      norm_num at hh ⊢
    rw [hh,mul_zero]
  change |(∫ x in (-(1/2:ℝ))..(1/2),u x)-(Real.cos (A*k)/k)*cellAverage A|≤_
  rw [←he,←intervalIntegral.integral_sub hu hv]
  have hic : (∫ x in (-(1/2:ℝ))..(1/2),u x-v x+w x)=
      ∫ x in (-(1/2:ℝ))..(1/2),u x-v x := by
    rw [intervalIntegral.integral_add (hu.sub hv) hw,hw0,add_zero]
  rw [←hic,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=|A|/(4*k^2)+1/(2*k^3)) ?_).trans_eq ?_
  · intro x hx
    rw [uIoc_of_le hab] at hx
    have hx2 : x^2≤1/4 := by
      nlinarith [mul_nonneg (by linarith [hx.1] : 0≤x+1/2) (by linarith [hx.2] : 0≤1/2-x)]
    have hden : 0<k+x := by linarith [hx.1]
    have hden2 : k/2≤k+x := by linarith [hx.1]
    have halg : u x-v x+w x =
        (Real.cos (A*k)-Real.cos (A*(k+x)))*x/k^2+
          Real.cos (A*(k+x))*x^2/(k^2*(k+x)) := by
      unfold u v w
      field_simp [hk0.ne',hden.ne']
      ring
    rw [Real.norm_eq_abs,halg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg k)]
      have hc := Real.abs_cos_sub_cos_le (A*k) (A*(k+x))
      rw [show A*k-A*(k+x)=-(A*x) by ring,abs_neg,abs_mul] at hc
      calc
        _ ≤ (|A| * |x|)* |x|/k^2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (sq_nonneg _)
        _ = |A| *x^2/k^2 := by rw [mul_assoc,←pow_two,sq_abs]
        _ ≤ (|A| *(1/4))/k^2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx2 (abs_nonneg A)) (sq_nonneg k)
        _ = |A|/(4*k^2) := by ring
    · rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos (by positivity : 0<k^2*(k+x))]
      have hmul : |Real.cos (A*(k+x))| * x^2≤1/4 :=
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg x)).trans (by simpa using hx2)
      calc
        _ ≤ (1/4)/(k^2*(k+x)) := div_le_div_of_nonneg_right hmul (by positivity)
        _ ≤ (1/4)/(k^2*(k/2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hden2 (sq_nonneg k))
        _ = _ := by field_simp [hk0.ne'];ring
  · norm_num

#print axioms improved_reciprocal_cosine_cell_error
end SingleModeSuperquadratic
