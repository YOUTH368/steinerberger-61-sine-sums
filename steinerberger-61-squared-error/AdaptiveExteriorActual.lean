/- SPDX-License-Identifier: MIT -/
import AdaptiveExteriorIntegral
import GeneralPAdaptiveGapTail
import GeneralPAdaptivePartition
set_option warningAsError true
noncomputable section
open MeasureTheory Set intervalIntegral Filter
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- Actual exterior test discrepancy at the adaptive rate scale: scalar
periodic gap tail, Jensen and all geometric hypotheses discharged. -/
theorem adaptiveExterior_actual_integral_bound (n M : ℕ) (hn : 2≤n) (hM : 0<M)
    (p G : ℝ) (hp : 1<p) (hG : 0≤G)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀ x, |ψ x|≤G) :
    |(n:ℝ)*(∫ x in adaptiveExterior M, ψ x*|centeredErrorPrefix n M x|^p)|≤
      G*(2/Real.pi)^p*(2*(16:ℝ)^(p-1)/(p-1))*
        ((n:ℝ)^(1-p)*(M:ℝ)^(p-1)) := by
  let κ : ℝ := 1/(8*(M:ℝ))
  let H := adaptiveGapTail κ p
  let A : ℝ := 2*(16:ℝ)^(p-1)/(p-1)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hκ : 0<κ := by unfold κ; positivity
  have hp0 : 0<p := by linarith
  have hA : 0≤A := by unfold A; positivity
  have hsub : adaptiveExterior M⊆Ioc (prefixCycleShift M) (prefixCycleShift M+1) :=
    fun _ hx => hx.1
  have hH0 : ∀ x,0≤H x := adaptiveGapTail_nonneg κ p
  have hH : ∀ y,1/(8*(M:ℝ))≤circleGap y → (circleGap y)^(-p)≤H y := by
    intro y hy
    unfold H adaptiveGapTail
    rw [if_pos hy]
  have hInt (m : ℕ) (_hm : m<M) :
      IntegrableOn (fun x => H (((m:ℝ)+1)*x)) (Ioc (prefixCycleShift M) (prefixCycleShift M+1)) volume := by
    have hC : IntegrableOn (fun _ : ℝ => κ^(-p)) (Ioc (prefixCycleShift M) (prefixCycleShift M+1)) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hmeas : Measurable (fun x => H (((m:ℝ)+1)*x)) :=
      (adaptiveGapTail_measurable κ p).comp (measurable_const.mul measurable_id)
    apply hC.mono' hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hH0 _)]
      exact adaptiveGapTail_le κ p _ hκ hp0
  have hMean (m : ℕ) (_hm : m<M) :
      (∫ x in Ioc (prefixCycleShift M) (prefixCycleShift M+1), H (((m:ℝ)+1)*x))≤A*(M:ℝ)^(p-1) := by
    rw [← intervalIntegral.integral_of_le (by linarith : prefixCycleShift M≤prefixCycleShift M+1)]
    have h := adaptiveGapTail_dilation_period κ p (prefixCycleShift M) (m+1) (Nat.succ_pos m) hκ hp0
    rw [Nat.cast_succ] at h
    change (∫ x in prefixCycleShift M..(prefixCycleShift M+1), adaptiveGapTail κ p (((m:ℝ)+1)*x))≤_
    rw [h]
    refine (adaptiveGapTail_unit_integral_le κ p hκ hp).trans_eq ?_
    have he : κ/2=1/(16*(M:ℝ)) := by unfold κ; field_simp; ring
    rw [he,one_div,← Real.rpow_neg_one,← Real.rpow_mul (by positivity),
      show (-1:ℝ)*(1-p)=p-1 by ring,Real.mul_rpow (by norm_num : 0≤(16:ℝ)) hM0.le]
    unfold A
    ring
  exact adaptiveExterior_integrated_Jensen n M hn hM p G A hp hG hA ψ hψ hb
    (adaptiveExterior M) (adaptiveExterior_measurableSet M) hsub
    (adaptiveExterior_gap M hM) H hH0 hH hInt hMean

#print axioms adaptiveExterior_actual_integral_bound
end SineSquareTail
