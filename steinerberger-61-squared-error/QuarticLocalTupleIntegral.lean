/- SPDX-License-Identifier: MIT -/
import QuarticLocalTupleBounds
import SharpActualSuperquadraticRateWithMajorant
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def quartetLocalConst : ℝ := (4*sharpGroupMidpointConst+4)*sharpProfileConst 4

theorem quartetLocalTestError_measurable (n : ℕ) (a : Fin 4→ℕ) (r : ℝ) (ψ : ℝ→ℝ) (hψ : Measurable ψ) :
    Measurable (quartetLocalTestError n a r ψ) := by
  unfold quartetLocalTestError
  have hL (i : Fin 4) : Measurable (quartetLift n (a i)) := by
    unfold quartetLift
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    · unfold cosTailError Stein61.cosHarmonic; fun_prop
    · exact measurable_const
  have hP (i : Fin 4) : Measurable (quartetProfile (a i)) := cosTailErrorProfile_measurable.comp (by fun_prop)
  fun_prop

theorem quartetLocalTestError_integral_bound (n : ℕ) (a : Fin 4→ℕ) (hn : 2≤n) (ha : ∀i,0<a i)
    (hmid : ∀ t : ℝ,t≠0 → |t|≤(n:ℝ)/2 → |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ))
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) (hl : ∀x z,|ψ x-ψ z|≤|x-z|) (r : ℝ) :
    (∫ y,|quartetLocalTestError n a r ψ y|)≤quartetLocalConst/(n:ℝ) := by
  let D := logSinRateConst+2*4
  let K := SharpGrouping.sharpProfileMajorant 4 D n
  let C := 4*sharpGroupMidpointConst+4
  have hC : 0≤C := by unfold C; linarith [sharpGroupMidpointConst_ge_two]
  have hD : 0≤D := by unfold D; linarith [logSinRateConst_nonneg]
  have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hK (t : ℝ) (ht : t≠0) :
      min ((sharpGroupEnvelope 4 t)^(4-1:ℝ)/(n:ℝ)) ((sharpGroupEnvelope 4 t)^(4:ℝ))≤K t ∧
      min 1 (|t|/(n:ℝ))*(sharpGroupEnvelope 4 t)^(4:ℝ)≤K t :=
    SharpGrouping.sharpProfile_models_le_majorant (by norm_num) hD hnR
      (sharpGroupEnvelope_nonneg 4 t (by norm_num)) (fun h1=>sharpGroupEnvelope_near 4 t (by norm_num) ht h1)
      (fun h1=>sharpGroupEnvelope_far 4 t (by norm_num) h1)
  have hKI : Integrable K := SharpGrouping.sharpProfileMajorant_integrable 4 D n (by norm_num) hnR
  have hKB : (∫ t,K t)≤sharpProfileConst 4*(n:ℝ)⁻¹ := by
    have h := SharpGrouping.sharpProfileMajorant_integral_le 4 D n (by norm_num) (by norm_num) hD hnR
    rw [if_neg (by norm_num : ¬ (4:ℝ)<2)] at h
    exact h
  have hpoint : ∀ᵐ y : ℝ ∂volume, |quartetLocalTestError n a r ψ y|≤C*K y := by
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    obtain ⟨hK₁,hK₂⟩ := hK y hy
    rw [show (4-1:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at hK₁
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at hK₂
    have h := quartetLocalTestError_bound n a hn ha hmid ψ hb hl r y hy
    have hC' : 0≤4*sharpGroupMidpointConst+2 := by linarith [sharpGroupMidpointConst_ge_two]
    refine h.trans ?_
    calc
      _≤(4*sharpGroupMidpointConst+2)*K y+2*K y :=
        add_le_add (mul_le_mul_of_nonneg_left hK₁ hC') (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hK₂ (by norm_num))
      _=_ := by unfold C; ring
  have hi : Integrable (fun y=>|quartetLocalTestError n a r ψ y|) := by
    apply (hKI.const_mul C).mono'
      (continuous_abs.measurable.comp (quartetLocalTestError_measurable n a r ψ hψ)).aestronglyMeasurable
    filter_upwards [hpoint] with y hy
    change ‖|quartetLocalTestError n a r ψ y|‖≤C*K y
    simpa only [Real.norm_eq_abs,abs_abs] using hy
  refine (integral_mono_ae hi (hKI.const_mul C) hpoint).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hKB hC).trans_eq (by unfold quartetLocalConst C; ring)

#print axioms quartetLocalTestError_integral_bound
end SineSquareTail
