/- SPDX-License-Identifier: MIT -/
import MixedBandProduct
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution
namespace SineResonance

def mixedDouble (a₁ a₂ b x : ℝ) : ℝ := ∫ t, bandKernel a₁ b t * bandKernel a₂ b (x-t)

theorem mixedDouble_integrand_integrable (a₁ a₂ b x : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) :
    Integrable (fun t=>bandKernel a₁ b t*bandKernel a₂ b (x-t)) := by
  apply ((bandKernel_integrable a₁ b ha₁).const_mul ((2*a₂)⁻¹)).mono'
  · have h := bandKernel_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))]
    rw [mul_comm ((2*a₂)⁻¹)]
    exact mul_le_mul_of_nonneg_left (bandKernel_le a₂ b (x-t) ha₂) (bandKernel_nonneg _ _ _)

theorem mixedDouble_nonneg (a₁ a₂ b x : ℝ) : 0≤mixedDouble a₁ a₂ b x :=
  integral_nonneg fun _=>mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _)

theorem mixedDouble_bound (a₁ a₂ b x : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) :
    mixedDouble a₁ a₂ b x≤(2*a₂)⁻¹ * (∫ t,bandKernel a₁ b t) := by
  unfold mixedDouble
  rw [←integral_const_mul]
  exact integral_mono (mixedDouble_integrand_integrable a₁ a₂ b x ha₁ ha₂)
    ((bandKernel_integrable a₁ b ha₁).const_mul _) (fun t=>by
      rw [mul_comm ((2*a₂)⁻¹)]
      exact mul_le_mul_of_nonneg_left (bandKernel_le a₂ b (x-t) ha₂) (bandKernel_nonneg _ _ _))

theorem mixedDouble_continuous (a₁ a₂ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) : Continuous (mixedDouble a₁ a₂ b) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold mixedDouble
  apply continuousAt_of_dominated (bound:=fun t=>(2*a₂)⁻¹*bandKernel a₁ b t)
  · exact Eventually.of_forall (fun x=>(mixedDouble_integrand_integrable a₁ a₂ b x ha₁ ha₂).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro x
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))]
    rw [mul_comm ((2*a₂)⁻¹)]
    exact mul_le_mul_of_nonneg_left (bandKernel_le a₂ b (x-t) ha₂) (bandKernel_nonneg _ _ _)
  · exact (bandKernel_integrable a₁ b ha₁).const_mul _
  · filter_upwards [volume.ae_ne (x-a₂),volume.ae_ne (x+a₂),volume.ae_ne (x-b),volume.ae_ne (x+b)] with t hta₁ hta₂ hb₁ hb₂
    have hna : |x-t|≠a₂ := by
      intro hh
      rcases (abs_eq (le_of_lt ha₂)).mp hh with h|h
      · apply hta₁; linarith
      · apply hta₂; linarith
    have hnb : |x-t|≠b := by
      intro hh
      have hb : 0≤b := hh ▸ abs_nonneg _
      rcases (abs_eq hb).mp hh with h|h
      · apply hb₁; linarith
      · apply hb₂; linarith
    exact continuousAt_const.mul ((bandKernel_continuousAt a₂ b (x-t) ha₂ hna hnb).comp (f:=fun u : ℝ=>u-t) (x:=x)
      (show ContinuousAt (fun u : ℝ=>u-t) x by fun_prop))

#print axioms mixedDouble_continuous
#print axioms mixedDouble_bound
end SineResonance
