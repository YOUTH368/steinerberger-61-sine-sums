/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace SineResonance

def bandKernel (a b x : ℝ) : ℝ :=
  if a≤|x| ∧ |x|≤b then (2*|x|)⁻¹ else 0

def bandTripleIntegrand (a b ξ : ℝ) (z : ℝ×ℝ) : ℝ :=
  bandKernel a b z.1 * bandKernel a b z.2 * bandKernel a b (ξ-z.1-z.2)

def bandTriple (a b ξ : ℝ) : ℝ := ∫ z, bandTripleIntegrand a b ξ z

theorem bandKernel_measurable (a b : ℝ) : Measurable (bandKernel a b) := by
  unfold bandKernel
  exact Measurable.ite ((measurableSet_le measurable_const (continuous_abs.measurable)).inter (measurableSet_le (continuous_abs.measurable) measurable_const)) (by fun_prop) measurable_const

theorem bandKernel_nonneg (a b x : ℝ) : 0≤bandKernel a b x := by
  unfold bandKernel
  split <;> positivity

theorem bandKernel_le (a b x : ℝ) (ha : 0<a) : bandKernel a b x≤(2*a)⁻¹ := by
  unfold bandKernel
  split
  · exact inv_anti₀ (by positivity) (by linarith [‹a≤|x| ∧ |x|≤b›.1])
  · positivity

theorem bandTriple_integrable (a b ξ : ℝ) (ha : 0<a) :
    Integrable (bandTripleIntegrand a b ξ) := by
  let R := Icc (-b) b ×ˢ Icc (-b) b
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume R ≠ ∞ := by
    unfold R
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hi : Integrable (R.indicator (fun _ : ℝ×ℝ => ((2*a)⁻¹)^3)) :=
    (integrable_indicator_iff hR).2 (integrableOn_const hv)
  apply hi.mono'
  · unfold bandTripleIntegrand
    have hb := bandKernel_measurable a b
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    unfold bandTripleIntegrand
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _)) (bandKernel_nonneg _ _ _))]
    by_cases hz : z∈R
    · rw [indicator_of_mem hz]
      simpa only [pow_succ,pow_zero,one_mul] using
        mul_le_mul (mul_le_mul (bandKernel_le a b z.1 ha) (bandKernel_le a b z.2 ha)
          (bandKernel_nonneg _ _ _) (by positivity))
          (bandKernel_le a b (ξ-z.1-z.2) ha) (bandKernel_nonneg _ _ _) (by positivity)
    · rw [indicator_of_notMem hz]
      have hh : ¬(|z.1|≤b ∧ |z.2|≤b) := by
        intro h; apply hz; exact ⟨abs_le.mp h.1,abs_le.mp h.2⟩
      rcases not_and_or.mp hh with h|h
      · have he : bandKernel a b z.1=0 := by simp [bandKernel,h]
        simp [he]
      · have he : bandKernel a b z.2=0 := by simp [bandKernel,h]
        simp [he]

/-- Strict Fourier-side positivity of the actual reciprocal-frequency band
triple convolution (before Fourier inversion and infinite-band limit). -/
theorem bandTriple_strict_lower (a b ξ : ℝ) (ha : 0<a)
    (hb : 2*(|ξ|+a+2)+|ξ|≤b) :
    (2*b)⁻¹^3≤bandTriple a b ξ := by
  let t := |ξ|+a+1
  let R := Icc t (t+1) ×ˢ Icc t (t+1)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume R=1 := by
    unfold R
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    simp
  have hb0 : 0<b := by linarith [abs_nonneg ξ]
  have hi : Integrable (R.indicator (fun _ : ℝ×ℝ=>((2*b)⁻¹)^3)) :=
    (integrable_indicator_iff hR).2 (integrableOn_const (by rw [hv]; simp))
  have hm : ∀z, R.indicator (fun _ : ℝ×ℝ=>((2*b)⁻¹)^3) z≤bandTripleIntegrand a b ξ z := by
    intro z
    by_cases hz : z∈R
    · rw [indicator_of_mem hz]
      obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz
      have h1p : 0<z.1 := by dsimp [t] at h1; linarith [abs_nonneg ξ]
      have h2p : 0<z.2 := by dsimp [t] at h3; linarith [abs_nonneg ξ]
      have h3n : ξ-z.1-z.2<0 := by dsimp [t] at h1 h3; linarith [le_abs_self ξ,abs_nonneg ξ]
      have hlow (x : ℝ) (hxa : a≤|x|) (hxb : |x|≤b) : (2*b)⁻¹≤bandKernel a b x := by
        rw [bandKernel,if_pos ⟨hxa,hxb⟩]
        exact inv_anti₀ (by linarith) (by linarith)
      have hL1 := hlow z.1 (by rw [abs_of_pos h1p]; dsimp [t] at h1; linarith [abs_nonneg ξ])
        (by rw [abs_of_pos h1p]; dsimp [t] at h2; linarith [abs_nonneg ξ])
      have hL2 := hlow z.2 (by rw [abs_of_pos h2p]; dsimp [t] at h3; linarith [abs_nonneg ξ])
        (by rw [abs_of_pos h2p]; dsimp [t] at h4; linarith [abs_nonneg ξ])
      have hL3 := hlow (ξ-z.1-z.2)
        (by rw [abs_of_neg h3n]; dsimp [t] at h1 h3; linarith [le_abs_self ξ,abs_nonneg ξ])
        (by rw [abs_of_neg h3n]; dsimp [t] at h2 h4; linarith [neg_le_abs ξ,abs_nonneg ξ])
      unfold bandTripleIntegrand
      rw [pow_succ,pow_succ,pow_one]
      exact mul_le_mul (mul_le_mul hL1 hL2 (by positivity) (bandKernel_nonneg _ _ _)) hL3
        (by positivity) (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))
    · rw [indicator_of_notMem hz]
      unfold bandTripleIntegrand
      exact mul_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _)) (bandKernel_nonneg _ _ _)
  have hh := integral_mono hi (bandTriple_integrable a b ξ ha) hm
  rw [integral_indicator hR,integral_const,Measure.real_def,Measure.restrict_apply_univ,hv,ENNReal.toReal_one,one_smul] at hh
  exact hh

#print axioms bandTriple_integrable
#print axioms bandTriple_strict_lower
end SineResonance
