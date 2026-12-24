/- SPDX-License-Identifier: MIT -/
import SharpSuperMidpointNarrow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace SineSquareTail
open SuperquadraticMidpointActual

/-- Second integration by parts of the actual signed improper kernel. -/
theorem cosineTailRemainder_second_parts (A b : ℝ) (hA : A ≠ 0) (hb : 1 ≤ b) :
    (∫ x in (1:ℝ)..b, cosineTailRemainder A x) =
      Real.cos A/A^2-Real.cos (A*b)/(A^2*b^2) -
      (∫ x in (1:ℝ)..b, 2*Real.cos (A*x)/(A^2*x^3)) := by
  have hpos : ∀ x∈uIcc (1:ℝ) b, 0 < x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact zero_lt_one.trans_le hx.1
  let u : ℝ → ℝ := fun x => (x^2)⁻¹
  let v : ℝ → ℝ := fun x => -Real.cos (A*x)/A^2
  let u' : ℝ → ℝ := fun x => -2/x^3
  let v' : ℝ → ℝ := fun x => Real.sin (A*x)/A
  have hu : ContinuousOn u (uIcc (1:ℝ) b) :=
    (continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have hv : Continuous v := by unfold v; fun_prop
  have huu (x : ℝ) (hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt u (u' x) x := by
    have hx0 := (hpos x (Ioo_subset_Icc_self hx)).ne'
    have h := ((hasDerivAt_id x).fun_pow 2).fun_inv (pow_ne_zero 2 hx0)
    have h' : HasDerivAt u (-(2*x)/(x^2)^2) x := by simpa [u] using h
    apply h'.congr_deriv
    unfold u'
    field_simp
  have hvv (x : ℝ) (_hx : x∈Ioo (min (1:ℝ) b) (max (1:ℝ) b)) :
      HasDerivAt v (v' x) x := by
    have h := (((Real.hasDerivAt_cos (A*x)).comp x ((hasDerivAt_id x).const_mul A)).neg).div_const (A^2)
    have h' : HasDerivAt v (-(-Real.sin (A*x)*A)/A^2) x := by simpa [v,Function.comp_def] using h
    apply h'.congr_deriv
    unfold v'
    field_simp
  have hiu : IntervalIntegrable u' volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    unfold u'
    exact continuousOn_const.div (continuousOn_id.pow 3) (fun x hx => pow_ne_zero _ (hpos x hx).ne')
  have hiv : IntervalIntegrable v' volume 1 b := by
    apply Continuous.intervalIntegrable
    unfold v'
    fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn huu hvv hiu hiv
  have hL : (fun x : ℝ => u x * v' x) = cosineTailRemainder A := rfl
  have hR : (fun x : ℝ => u' x * v x) = fun x => 2*Real.cos (A*x)/(A^2*x^3) := by
    funext x
    unfold u' v
    ring
  rw [hL,hR] at h
  unfold u v at h
  simp only [one_pow,inv_one,one_mul,mul_one] at h
  calc
    _ = (b^2)⁻¹ * (-Real.cos (A*b)/A^2) - -Real.cos A/A^2 -
        ∫ x in (1:ℝ)..b, 2*Real.cos (A*x)/(A^2*x^3) := h
    _ = _ := by ring

theorem cosineTailRemainder_integral_abs_le (A : ℝ) (hA : A ≠ 0) :
    |∫ x in Ioi (1:ℝ), cosineTailRemainder A x| ≤ 2/A^2 := by
  have hA2 : 0 < A^2 := sq_pos_of_ne_zero hA
  have hi : IntegrableOn (fun x : ℝ => 2*Real.cos (A*x)/(A^2*x^3)) (Ioi 1) := by
    have h0 : IntegrableOn (fun x : ℝ => x^(-3:ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    apply (h0.const_mul (2/A^2)).mono'
    · exact (by fun_prop : Measurable (fun x : ℝ => 2*Real.cos (A*x)/(A^2*x^3))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (by positivity : 0 ≤ A^2*x^3),Real.rpow_neg hx0.le]
      rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
      calc
        _ ≤ (2*1)/(A^2*x^3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)) (by positivity)
        _ = _ := by ring
  have hiR := intervalIntegral_tendsto_integral_Ioi (1:ℝ) (cosineTailRemainder_integrableOn A) tendsto_id
  have hi' := intervalIntegral_tendsto_integral_Ioi (1:ℝ) hi tendsto_id
  have hzero : Tendsto (fun b : ℝ => Real.cos (A*b)/(A^2*b^2)) atTop (𝓝 0) := by
    have hib : Tendsto (fun b : ℝ => (b⁻¹)^2 / A^2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0)).pow 2).div_const (A^2)
    apply squeeze_zero_norm' _ hib
    filter_upwards with b
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤A^2*b^2)]
    calc
      _ ≤ 1/(A^2*b^2) := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ = _ := by ring
  have hlim : Tendsto (fun b : ℝ => ∫ x in (1:ℝ)..b, cosineTailRemainder A x) atTop
      (𝓝 (Real.cos A/A^2 - ∫ x in Ioi (1:ℝ), 2*Real.cos (A*x)/(A^2*x^3))) := by
    have h := (hzero.const_sub (Real.cos A/A^2)).sub hi'
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    exact (cosineTailRemainder_second_parts A b hA hb).symm
  rw [tendsto_nhds_unique hiR hlim]
  have hcos : |Real.cos A/A^2|≤1/A^2 := by
    rw [abs_div,abs_of_nonneg hA2.le]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hA2.le
  have hInt : |∫ x in Ioi (1:ℝ), 2*Real.cos (A*x)/(A^2*x^3)| ≤ 1/A^2 := by
    have h0 : IntegrableOn (fun x : ℝ => (2/A^2)*x^(-3:ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) zero_lt_one).const_mul _
    have hbound : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖2*Real.cos (A*x)/(A^2*x^3)‖ ≤ (2/A^2)*x^(-3:ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        abs_of_nonneg (by positivity : 0≤A^2*x^3),Real.rpow_neg hx0.le]
      rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
      calc
        _ ≤ (2*1)/(A^2*x^3) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num)) (by positivity)
        _ = _ := by ring
    have hb := norm_integral_le_of_norm_le h0 hbound
    rw [Real.norm_eq_abs,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) zero_lt_one] at hb
    norm_num at hb
    simpa [one_div] using hb
  calc
    _ ≤ |Real.cos A/A^2| + |∫ x in Ioi (1:ℝ), 2*Real.cos (A*x)/(A^2*x^3)| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Real.cos A/A^2) (-(∫ x in Ioi (1:ℝ), 2*Real.cos (A*x)/(A^2*x^3)))
    _ ≤ _ := by calc
      _ ≤ 1/A^2+1/A^2 := add_le_add hcos hInt
      _ = _ := by ring

/-- Exact leading far-field expansion of the actual microscopic cosine-error profile. -/
theorem actualProfile_far_second_order (y : ℝ) (hy : y ≠ 0) :
    |cosTailErrorProfile y - Real.sin (2*Real.pi*y)/(2*Real.pi*y)| ≤ 2/(2*Real.pi*y)^2 := by
  have h := cosineTailRemainder_integral_abs_le (2*Real.pi*y) (mul_ne_zero (by positivity) hy)
  have he := cosineImproperFromOne_eq_neg_profile y hy
  unfold cosineImproperFromOne at he
  rw [show cosTailErrorProfile y - Real.sin (2*Real.pi*y)/(2*Real.pi*y) =
    -(∫ x in Ioi (1:ℝ),cosineTailRemainder (2*Real.pi*y) x) by linarith,abs_neg]
  exact h

#print axioms cosineTailRemainder_second_parts
#print axioms cosineTailRemainder_integral_abs_le
#print axioms actualProfile_far_second_order
end SineSquareTail
