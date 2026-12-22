/- SPDX-License-Identifier: MIT -/
import GeneralLpEnvelopeIntegrals
import GeneralPDenominator
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61Rate SineGeneralP

theorem power_difference_envelope_bound (p B U D x z : ℝ) (hp : 1<p) (hB : 0≤B)
    (hU : 0≤U) (hD : 0≤D) (hx : |x|^p≤B^p*U) (hz : |z|^p≤B^p*U)
    (hd : |x-z|≤D) :
    |(|x|^p)-(|z|^p)| ≤ p*B^(p-1)*D*(1+U) := by
  have hp0 : 0<p := by linarith
  let V := B*U^(1/p)
  have hVr : V^p=B^p*U := by
    unfold V
    rw [Real.mul_rpow hB (Real.rpow_nonneg hU _),← Real.rpow_mul hU,one_div_mul_cancel hp0.ne',Real.rpow_one]
  have hV : 0≤V := by unfold V; positivity
  have hxV : |x|≤V := (Real.rpow_le_rpow_iff (abs_nonneg _) hV hp0).mp (by rw [hVr]; exact hx)
  have hzV : |z|≤V := (Real.rpow_le_rpow_iff (abs_nonneg _) hV hp0).mp (by rw [hVr]; exact hz)
  have hmv := real_rpow_difference_le hp.le (show |x|∈Icc 0 V from ⟨abs_nonneg _,hxV⟩)
    (show |z|∈Icc 0 V from ⟨abs_nonneg _,hzV⟩)
  have hab : |(|x|)-(|z|)|≤D := (abs_abs_sub_abs_le_abs_sub _ _).trans hd
  have hUq : U^((p-1)/p)≤1+U := by
    have hq0 : 0<(p-1)/p := div_pos (by linarith) hp0
    have hq1 : (p-1)/p≤1 := (div_le_one hp0).2 (by linarith)
    by_cases h0 : U=0
    · subst U
      rw [Real.zero_rpow hq0.ne',add_zero]
      norm_num
    · by_cases h1 : U≤1
      · have H := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hU (Ne.symm h0)) h1 hq0.le
        rw [Real.rpow_zero] at H
        linarith
      · have H := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hq1
        rw [Real.rpow_one] at H
        linarith
  have hVp : V^(p-1)=B^(p-1)*U^((p-1)/p) := by
    unfold V
    rw [Real.mul_rpow hB (Real.rpow_nonneg hU _),← Real.rpow_mul hU]
    congr 2
    ring
  rw [hVp] at hmv
  calc
    _ ≤ p*(B^(p-1)*U^((p-1)/p))*D := hmv.trans (mul_le_mul_of_nonneg_left hab (by positivity))
    _ = p*B^(p-1)*D*U^((p-1)/p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hUq (by positivity)

/-- Integrating inner and tail discrepancy with the explicit scalar envelope.
The hypotheses are a.e. pointwise inequalities on the real line. -/
theorem integral_error_from_envelope (p R C D T : ℝ) (hp : 1<p) (hR : 1≤R)
    (hC : 0≤C) (hD : 0≤D) (_hT : 0≤T) (f g : ℝ→ℝ) (hf : Integrable f) (hg : Integrable g)
    (hinner : ∀ᵐ y : ℝ ∂volume, |y|≤R →
      |f y-g y|≤C*(1+localLpEnvelope p y)+D*localLpEnvelope p y)
    (htail : ∀ᵐ y : ℝ ∂volume, R< |y| →
      |f y-g y|≤T*localLpEnvelope p y) :
    |(∫ y,f y)-(∫ y,g y)| ≤
      C*(2*R)+(C+D)*(4*(logSinRateConst+2*p)^p+2/(p-1))+
        T*(2*R^(1-p)/(p-1)) := by
  let U := localLpEnvelope p
  let S := Icc (-R) R
  let H : ℝ→ℝ := fun y => |f y-g y|
  have hp0 : 0<p := by linarith
  have hH : Integrable H := by simpa [H,Real.norm_eq_abs,Pi.sub_apply] using (hf.sub hg).norm
  have hU : Integrable U := localLpEnvelope_integrable p hp
  have hU0 : ∀ y, 0≤U y := fun y => localLpEnvelope_nonneg p y hp0
  have hSI : MeasurableSet S := measurableSet_Icc
  have hconst : IntegrableOn (fun _ : ℝ => C) S volume :=
    integrableOn_const (by simp [S,Real.volume_Icc])
  have hinner' : ∫ y in S,H y ≤ ∫ y in S,C+(C+D)*U y := by
    apply integral_mono_ae hH.integrableOn (hconst.add (hU.const_mul (C+D)).integrableOn)
    filter_upwards [ae_restrict_mem hSI,ae_mono (Measure.restrict_le_self (s:=S)) hinner] with y hy h
    have hy' : |y|≤R := abs_le.mpr hy
    change H y≤C+(C+D)*U y
    exact (h hy').trans_eq (by dsimp [U]; ring)
  have hconstEval : (∫ _y in S,C)=C*(2*R) := by
    rw [integral_const,Measure.real,Measure.restrict_apply_univ]
    simp only [S,Real.volume_Icc,smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith : 0≤R- -R)]
    ring
  rw [integral_add hconst (hU.const_mul (C+D)).integrableOn,integral_const_mul,hconstEval] at hinner'
  have hUpart : ∫ y in S,U y≤∫ y,U y := integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall hU0) hU
  have hinner'' := hinner'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hUpart (by linarith : 0≤C+D)))
  have htail' : ∫ y in Sᶜ,H y≤ ∫ y in Sᶜ,T*U y := by
    apply integral_mono_ae hH.integrableOn (hU.const_mul T).integrableOn
    filter_upwards [ae_restrict_mem hSI.compl,ae_mono (Measure.restrict_le_self (s:=Sᶜ)) htail] with y hy h
    have hy' : R< |y| := by by_contra! hh; exact hy (abs_le.mp hh)
    exact h hy'
  rw [integral_const_mul] at htail'
  change _ ≤ T*(∫ y in (Icc (-R) R)ᶜ, localLpEnvelope p y) at htail'
  rw [localLpEnvelope_tail_integral p R hp hR] at htail'
  have hs := integral_add_compl hSI hH
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  change (∫ y,H y)≤_
  rw [← hs]
  have hsum := add_le_add hinner'' htail'
  change _ ≤ C*(2*R)+(C+D)*(∫ y,localLpEnvelope p y)+T*(2*R^(1-p)/(p-1)) at hsum
  rw [localLpEnvelope_integral_eq p hp] at hsum
  exact hsum

#print axioms power_difference_envelope_bound
#print axioms integral_error_from_envelope
end SineSquareTail
