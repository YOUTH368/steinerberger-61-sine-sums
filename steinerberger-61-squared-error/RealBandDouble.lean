/- SPDX-License-Identifier: MIT -/
import ComplexBandTransform
import Mathlib.Analysis.Fourier.Convolution
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution
namespace SineResonance

theorem bandKernel_continuousAt (a b x : ℝ) (ha : 0<a) (hxa : |x|≠a) (hxb : |x|≠b) :
    ContinuousAt (bandKernel a b) x := by
  by_cases h : a≤|x| ∧ |x|≤b
  · have h₁ : a < |x| := lt_of_le_of_ne h.1 hxa.symm
    have h₂ : |x| < b := lt_of_le_of_ne h.2 hxb
    have he : bandKernel a b =ᶠ[𝓝 x] fun t=> (2*|t|)⁻¹ := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds h₁),
        continuous_abs.continuousAt.eventually (Iio_mem_nhds h₂)] with t ht₁ ht₂
      exact if_pos ⟨ht₁.le,ht₂.le⟩
    exact ((continuous_const.mul continuous_abs).continuousAt.inv₀
      (mul_ne_zero (by norm_num) (ne_of_gt (ha.trans h₁)))).congr he.symm
  · have hh : |x| < a ∨ b < |x| := by
      by_cases h' : a≤|x|
      · exact Or.inr (lt_of_not_ge (fun hb=>h ⟨h',hb⟩))
      · exact Or.inl (lt_of_not_ge h')
    have he : bandKernel a b =ᶠ[𝓝 x] fun _=>0 := by
      rcases hh with h'|h'
      · filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds h')] with t ht
        exact if_neg (fun h=>not_le_of_gt ht h.1)
      · filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds h')] with t ht
        exact if_neg (fun h=>not_le_of_gt ht h.2)
    exact continuousAt_const.congr he.symm

def bandDouble (a b x : ℝ) : ℝ := ∫ t, bandKernel a b t * bandKernel a b (x-t)

theorem bandDouble_integrand_integrable (a b x : ℝ) (ha : 0<a) :
    Integrable (fun t=>bandKernel a b t*bandKernel a b (x-t)) := by
  apply ((bandKernel_integrable a b ha).const_mul ((2*a)⁻¹)).mono'
  · have h := bandKernel_measurable a b
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))]
    rw [mul_comm ((2*a)⁻¹)]
    exact mul_le_mul_of_nonneg_left (bandKernel_le a b (x-t) ha) (bandKernel_nonneg _ _ _)

theorem bandDouble_nonneg (a b x : ℝ) : 0≤bandDouble a b x :=
  integral_nonneg fun _=>mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _)

theorem bandDouble_bound (a b x : ℝ) (ha : 0<a) :
    bandDouble a b x≤(2*a)⁻¹ * (∫ t,bandKernel a b t) := by
  unfold bandDouble
  rw [←integral_const_mul]
  exact integral_mono (bandDouble_integrand_integrable a b x ha)
    ((bandKernel_integrable a b ha).const_mul _) (fun t=>by
      rw [mul_comm ((2*a)⁻¹)]
      exact mul_le_mul_of_nonneg_left (bandKernel_le a b (x-t) ha) (bandKernel_nonneg _ _ _))

theorem bandDouble_continuous (a b : ℝ) (ha : 0<a) : Continuous (bandDouble a b) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold bandDouble
  apply continuousAt_of_dominated (bound:=fun t=>(2*a)⁻¹*bandKernel a b t)
  · exact Eventually.of_forall (fun x=>(bandDouble_integrand_integrable a b x ha).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro x
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))]
    rw [mul_comm ((2*a)⁻¹)]
    exact mul_le_mul_of_nonneg_left (bandKernel_le a b (x-t) ha) (bandKernel_nonneg _ _ _)
  · exact (bandKernel_integrable a b ha).const_mul _
  · filter_upwards [volume.ae_ne (x-a),volume.ae_ne (x+a),volume.ae_ne (x-b),volume.ae_ne (x+b)] with t ha₁ ha₂ hb₁ hb₂
    have hna : |x-t|≠a := by
      intro hh
      rcases (abs_eq (le_of_lt ha)).mp hh with h|h
      · apply ha₁; linarith
      · apply ha₂; linarith
    have hnb : |x-t|≠b := by
      intro hh
      have hb : 0≤b := hh ▸ abs_nonneg _
      rcases (abs_eq hb).mp hh with h|h
      · apply hb₁; linarith
      · apply hb₂; linarith
    exact continuousAt_const.mul ((bandKernel_continuousAt a b (x-t) ha hna hnb).comp (f:=fun u : ℝ=>u-t) (x:=x)
      (show ContinuousAt (fun u : ℝ=>u-t) x by fun_prop))

#print axioms bandKernel_continuousAt
#print axioms bandDouble_continuous
#print axioms bandDouble_bound
end SineResonance
