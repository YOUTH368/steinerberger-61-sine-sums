/- SPDX-License-Identifier: MIT -/
import SharpSubquadraticFourierWeights
set_option warningAsError true
noncomputable section
open Set Finset MeasureTheory Filter
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem sharpGroupValue_measurable (n : ℕ) (M : Finset ℕ) (w : ℕ→ℝ) (r : ℝ) :
    Measurable (sharpGroupValue n M w r) := by
  classical
  unfold sharpGroupValue
  apply Finset.measurable_sum
  intro a ha
  apply Measurable.ite (measurableSet_eq_fun (sharpNearestCycle_measurable a) measurable_const)
  · unfold cosTailError Stein61.cosHarmonic
    fun_prop
  · exact measurable_const

theorem sharpGroupValue_power_mul_integrableOn (n : ℕ) (hn : 2≤n) (M : Finset ℕ)
    (w : ℕ→ℝ) (r : ℝ) (hM : ∀ a∈M,0<a) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    IntegrableOn (fun x=>ψ x*|sharpGroupValue n M w r x|^p) (Icc (0:ℝ) 1) volume := by
  classical
  let f (a : ℕ) (x : ℝ) := w a*cosTailError n ((a:ℝ)*x)
  let P (x : ℝ) := ∑ a∈M,|f a x|^p
  let C := G*((M.card:ℝ)^(p-1))
  have hF (a : ℕ) (ha : a∈M) : IntegrableOn (fun x=>|f a x|^p) (Icc (0:ℝ) 1) volume := by
    have haR : 0<(a:ℝ) := Nat.cast_pos.mpr (hM a ha)
    have hh0 := ((cosErrorPower_periodic n p).intervalIntegrable₀ one_ne_zero
      (cosErrorPower_integral_unit n hn p (by linarith)).1 ((a:ℝ)*0) ((a:ℝ)*1)).comp_mul_left (c:=(a:ℝ))
    have hI : IntervalIntegrable (fun x : ℝ => cosErrorPower n p ((a:ℝ)*x)) volume 0 1 := by
      convert hh0 using 1 <;> field_simp [haR.ne']
    have h : IntegrableOn (fun x : ℝ => |cosTailError n ((a:ℝ)*x)|^p) (Icc (0:ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hI
    have hh := h.const_mul (|w a|^p)
    simp_rw [f,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact hh
  have hP : IntegrableOn P (Icc (0:ℝ) 1) volume := integrable_finsetSum M hF
  apply (hP.const_mul C).mono'
  · have h := sharpGroupValue_measurable n M w r
    exact (show Measurable (fun x=>ψ x*|sharpGroupValue n M w r x|^p) by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hnorm : |sharpGroupValue n M w r x|≤∑ a∈M,|f a x| := by
      unfold sharpGroupValue
      calc
        _ ≤ ∑ a∈M,abs (if sharpNearestCycle a x=r then f a x else 0) := Finset.abs_sum_le_sum_abs ..
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a ha
          by_cases h : sharpNearestCycle a x=r
          · rw [if_pos h]
          · rw [if_neg h,abs_zero];positivity
    have hj := Real.rpow_sum_le_const_mul_sum_rpow M (fun a=>f a x) hp.le
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) hnorm (by linarith : 0≤p)).trans hj
    calc
      _ ≤ G*|sharpGroupValue n M w r x|^p := mul_le_mul_of_nonneg_right (hb x) (by positivity)
      _ ≤ G*((M.card:ℝ)^(p-1)*P x) := mul_le_mul_of_nonneg_left hpow hG
      _ = _ := by unfold C;ring

#print axioms sharpGroupValue_power_mul_integrableOn
end SineSquareTail
