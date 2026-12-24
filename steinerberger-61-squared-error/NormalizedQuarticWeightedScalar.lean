/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTruncatedBounds
import SingleModeActualFirstMoment
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

theorem logWeightedIntegral_four :
    (∫ x in Ioo (0:ℝ) 1,x*(-Real.log x)^4)=3/4 := by
  let f := fun x:ℝ=>x^2
  have hi : f '' Ioo (0:ℝ) 1=Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨pow_pos hu.1 2,by nlinarith [hu.1,hu.2]⟩
    · intro hx
      exact ⟨Real.sqrt x,⟨Real.sqrt_pos.mpr hx.1,by
        have h:=Real.sq_sqrt hx.1.le
        nlinarith [Real.sqrt_nonneg x,hx.2]⟩,Real.sq_sqrt hx.1.le⟩
  have hd : ∀ t∈Ioo (0:ℝ) 1,HasDerivWithinAt f (2*t) (Ioo 0 1) t := by
    intro t _
    simpa [f] using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hinj : InjOn f (Ioo (0:ℝ) 1) := by
    intro a ha b hb h
    change a^2=b^2 at h
    nlinarith [ha.1,hb.1]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
    (fun x:ℝ=>(-Real.log x)^4)
  rw [hi] at h
  have h0 := shiftedLogIntegral 0 4
  norm_num at h0
  have he : ∀ x∈Ioo (0:ℝ) 1,
      |2*x| • (-Real.log (f x))^4=32*(x*(-Real.log x)^4) := by
    intro x hx
    dsimp [f]
    rw [Real.log_pow,abs_of_nonneg (by linarith [hx.1])]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he,integral_const_mul] at h
  simp only [Even.neg_pow (by decide : Even (4:ℕ))] at h ⊢
  linarith

theorem scalarWeighted_integrable :
    Integrable (fun x:ℝ=>|x| * scalarPow 4 x) := by
  have h := singleMode_actualProfile_firstMoment_integrable 4 (by norm_num)
  simp only [Real.rpow_ofNat] at h
  have h' := (integrable_comp_mul_left_iff _ (R:=(2*Real.pi)⁻¹) (by positivity : (2*Real.pi)⁻¹≠0)).2 h
  have h'' := h'.const_mul (2*Real.pi)
  apply h''.congr
  filter_upwards with x
  unfold scalarPow
  simp only [abs_mul,abs_inv,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  rw [show (2*Real.pi)⁻¹*x=x/(2*Real.pi) by ring]
  field_simp [Real.pi_ne_zero]

theorem scalarWeighted_near_bound :
    (∫ x in Ioo (0:ℝ) 1, x*scalarPow 4 x) ≤ 3/4+(3/5:ℝ)^4/2 := by
  let g := fun x:ℝ=>x*(-Real.log x)^4+x*(3/5:ℝ)^4
  have hI : IntegrableOn (fun x:ℝ=>x*scalarPow 4 x) (Ioo 0 1) := by
    apply scalarWeighted_integrable.integrableOn.congr_fun _ measurableSet_Ioo
    intro x hx
    change |x| * scalarPow 4 x=x*scalarPow 4 x
    rw [abs_of_pos hx.1]
  have hL : IntegrableOn (fun x:ℝ=>x*(-Real.log x)^4) (Ioo 0 1) := by
    have h := shiftedLogIntegrable 0 4
    norm_num at h
    apply h.mono'
    · exact (show Measurable (fun x:ℝ=>x*(-Real.log x)^4) by fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
      have hx0 : 0 ≤ x := hx.1.le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx0 (by positivity))]
      rw [Even.neg_pow (by decide : Even (4:ℕ))]
      exact mul_le_of_le_one_left (by positivity : 0 ≤ Real.log x^4) hx.2.le
  have hC : IntegrableOn (fun x:ℝ=>x*(3/5:ℝ)^4) (Ioo 0 1) :=
    ((by fun_prop : Continuous (fun x:ℝ=>x*(3/5:ℝ)^4)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hG : IntegrableOn g (Ioo 0 1) := hL.add hC
  have h := setIntegral_mono_on hI hG measurableSet_Ioo (fun x hx=>by
    have hx0 : 0 < x := hx.1
    have hy : 0 < x/(2*Real.pi) := by positivity
    have he : 2*Real.pi*(x/(2*Real.pi))=x := by field_simp
    have hh := profile_near_bounds (x/(2*Real.pi)) hy.le (by rw [he]; exact hx.2.le) (by rw [he]; exact hx.1)
    rw [he] at hh
    unfold scalarPow g
    by_cases hpos : 0 ≤ -cosTailErrorProfile (x/(2*Real.pi))
    · have hlog : |cosTailErrorProfile (x/(2*Real.pi))| ≤ -Real.log x := by
        rw [←abs_neg,abs_of_nonneg hpos]
        linarith
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlog 4) hx.1.le
      linarith [mul_nonneg hx.1.le (show 0 ≤ (3/5:ℝ)^4 by positivity)]
    · have hneg : |cosTailErrorProfile (x/(2*Real.pi))| ≤ 3/5 := by
        rw [←abs_neg,abs_of_neg (lt_of_not_ge hpos)]
        linarith
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hneg 4) hx.1.le
      linarith [mul_nonneg hx.1.le (show 0 ≤ (-Real.log x)^4 by positivity)])
  unfold g at h
  rw [integral_add hL hC,logWeightedIntegral_four] at h
  have hc : (∫ x in Ioo (0:ℝ) 1,x*(3/5:ℝ)^4)=(3/5:ℝ)^4/2 := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_mul_const,integral_id]
    norm_num
  linarith

theorem scalarWeighted_mid_bound :
    (∫ x in Ioc (1:ℝ) 2,x*scalarPow 4 x) ≤ (3/2:ℝ)*(4/5)^4 := by
  have hI : IntegrableOn (fun x:ℝ=>x*scalarPow 4 x) (Ioc 1 2) := by
    apply scalarWeighted_integrable.integrableOn.congr_fun _ measurableSet_Ioc
    intro x hx
    change |x| * scalarPow 4 x=x*scalarPow 4 x
    rw [abs_of_pos (by linarith [hx.1])]
  have hC : IntegrableOn (fun x:ℝ=>x*(4/5:ℝ)^4) (Ioc 1 2) :=
    ((by fun_prop : Continuous (fun x:ℝ=>x*(4/5:ℝ)^4)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (setIntegral_mono_on hI hC measurableSet_Ioc (fun x hx=>by
    have hy : 0 < x/(2*Real.pi) := by have := hx.1; positivity
    have he : 2*Real.pi*(x/(2*Real.pi))=x := by field_simp
    have h := profile_middle_bound (x/(2*Real.pi)) hy.le (by rw [he]; exact hx.1.le) (by rw [he]; exact hx.2)
    unfold scalarPow
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 4) (by linarith [hx.1]))).trans_eq ?_
  rw [←intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),intervalIntegral.integral_mul_const,integral_id]
  norm_num

theorem scalarWeighted_far_bound :
    (∫ x in Ioi (2:ℝ),x*scalarPow 4 x) ≤ 2 := by
  have hI : IntegrableOn (fun x:ℝ=>x*scalarPow 4 x) (Ioi 2) := by
    apply scalarWeighted_integrable.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    change |x| * scalarPow 4 x=x*scalarPow 4 x
    rw [abs_of_pos (by linarith [show 2 < x from hx])]
  have hC : IntegrableOn (fun x:ℝ=>16*x^(-3:ℝ)) (Ioi 2) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) <  -1) (by norm_num : (0:ℝ) < 2)).const_mul _
  refine (setIntegral_mono_on hI hC measurableSet_Ioi (fun x hx=>by
    have hx0 : 0 < x := by linarith [show 2 < x from hx]
    have hy : 0 < x/(2*Real.pi) := by positivity
    have h := actual_positive_profile_abs_far (x/(2*Real.pi)) hy.ne'
    rw [abs_of_pos hy,show Real.pi*(x/(2*Real.pi))=x/2 by field_simp] at h
    have h' : |cosTailErrorProfile (x/(2*Real.pi))| ≤ 2/x := h.trans_eq (by field_simp)
    unfold scalarPow
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h' 4) hx0.le
    refine hpow.trans_eq ?_
    rw [Real.rpow_neg hx0.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    field_simp
    ring)).trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) <  -1) (by norm_num : (0:ℝ) < 2)]
  norm_num [Real.rpow_neg,Real.rpow_ofNat]

#print axioms logWeightedIntegral_four
#print axioms scalarWeighted_near_bound
#print axioms scalarWeighted_mid_bound
#print axioms scalarWeighted_far_bound
end NormalizedQuarticGap
