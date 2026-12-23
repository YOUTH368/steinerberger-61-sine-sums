/- SPDX-License-Identifier: MIT -/
import SharpZeroGroupWindowLower
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem cosTailError_measurable_lower (n : ℕ) : Measurable (cosTailError n) := by
  unfold cosTailError cosHarmonic
  fun_prop

theorem zeroGroupPrefix_measurable (n M : ℕ) : Measurable (zeroGroupPrefix n M) := by
  unfold zeroGroupPrefix
  simp_rw [Finset.sum_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    ((measurable_const.mul ((cosTailError_measurable_lower n).comp (by fun_prop)))) measurable_const

theorem zeroGroupPrefix_bound (n M : ℕ) (a x : ℝ) (ha : 0<a) (hx : a≤x) :
    |zeroGroupPrefix n M x|≤(2/Real.pi)*(abelW n/(2*a)) := by
  let I := (range M).filter (fun i : ℕ =>((i:ℝ)+1)*x≤1/2)
  have hx0 := ha.trans_le hx
  have hw := (abelW_pos n).le
  change |∑ i∈I,coeff i*cosTailError n (((i:ℝ)+1)*x)|≤_
  calc
    _ ≤ ∑ i∈I,|coeff i*cosTailError n (((i:ℝ)+1)*x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈I,coeff i*(abelW n/(2*a)) := by
      apply sum_le_sum
      intro i hi
      have hsmall : ((i:ℝ)+1)*x≤1/2 := (mem_filter.mp hi).2
      have hit : 0<((i:ℝ)+1)*x := by positivity
      have h := actual_tail_far_half n _ hit hsmall
      rw [abs_mul,abs_of_nonneg (coeff_nonneg_zeroGroup i)]
      apply mul_le_mul_of_nonneg_left _ (coeff_nonneg_zeroGroup i)
      refine h.trans (div_le_div_of_nonneg_left hw (by positivity) ?_)
      have hi0 : 0≤(i:ℝ) := by positivity
      nlinarith only [hx,mul_nonneg hi0 hx0.le]
    _ = (∑ i∈I,coeff i)*(abelW n/(2*a)) := by rw [sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [←coeff_hasSum.tsum_eq]
      exact coeff_hasSum.summable.sum_le_tsum I (fun i _ => coeff_nonneg_zeroGroup i)

theorem zeroGroupPrefix_weighted_intervalIntegrable (n M : ℕ) (p a b : ℝ)
    (hp : 0<p) (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun x=>x*|zeroGroupPrefix n M x|^p) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : Measurable (fun x=>x*|zeroGroupPrefix n M x|^p) := by
    exact measurable_id.mul ((Real.continuous_rpow_const hp.le).measurable.comp (continuous_abs.measurable.comp (zeroGroupPrefix_measurable n M)))
  apply IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable
    (b*((2/Real.pi)*(abelW n/(2*a)))^p)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 := ha.trans hx.1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul hx.2 _ (by positivity) (ha.le.trans hab)
  exact Real.rpow_le_rpow (abs_nonneg _) (zeroGroupPrefix_bound n M a x ha hx.1.le) hp.le

theorem zeroGroupPrefix_actual_window_lower (n M : ℕ) (hM : 0<M)
    (p : ℝ) (hp : 0<p) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) (hb : b≤1/2)
    (hsmall : abelW (n+1)≤a/10)
    (hlen : 4*Real.pi/((2*(n:ℝ)+1)*Real.pi)≤b-a) :
    (a*((1/200)*coeff 0*abelW n/b)^p)*(b-a)/(400*Real.pi) ≤
      ∫ x in a..b,x*|zeroGroupPrefix n M x|^p :=
  zeroGroupPrefix_window_lower n M hM p hp a b ha hab hb hsmall hlen
    (zeroGroupPrefix_weighted_intervalIntegrable n M p a b hp ha hab)

#print axioms zeroGroupPrefix_actual_window_lower
end SineSharpLower
