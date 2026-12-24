/- SPDX-License-Identifier: MIT -/
import ActualBandFourierInverse
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution FourierTransform
namespace SineResonance
open SineSquareTail Stein61Rate

theorem bandKernel_antitone_lower (a a' b x : ℝ) (h : a≤a') :
    bandKernel a' b x≤bandKernel a b x := by
  unfold bandKernel
  split
  · rw [if_pos ⟨h.trans ‹a'≤|x| ∧ |x|≤b›.1,‹a'≤|x| ∧ |x|≤b›.2⟩]
  · split <;> positivity

def mixedBandIntegrand (a₁ a₂ a₃ b ξ : ℝ) (z : ℝ×ℝ) : ℝ :=
  bandKernel a₁ b z.1 * bandKernel a₂ b z.2 * bandKernel a₃ b (ξ-z.1-z.2)

def mixedBandTriple (a₁ a₂ a₃ b ξ : ℝ) := ∫ z, mixedBandIntegrand a₁ a₂ a₃ b ξ z

theorem mixedBandIntegrand_nonneg (a₁ a₂ a₃ b ξ : ℝ) (z : ℝ×ℝ) :
    0≤mixedBandIntegrand a₁ a₂ a₃ b ξ z := by
  unfold mixedBandIntegrand
  exact mul_nonneg (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _)) (bandKernel_nonneg _ _ _)

theorem mixedBandIntegrand_le (a₁ a₂ a₃ a b ξ : ℝ) (h₁ : a≤a₁) (h₂ : a≤a₂) (h₃ : a≤a₃)
    (z : ℝ×ℝ) : mixedBandIntegrand a₁ a₂ a₃ b ξ z≤bandTripleIntegrand a b ξ z := by
  unfold mixedBandIntegrand bandTripleIntegrand
  exact mul_le_mul (mul_le_mul (bandKernel_antitone_lower _ _ b _ h₁)
    (bandKernel_antitone_lower _ _ b _ h₂) (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))
    (bandKernel_antitone_lower _ _ b _ h₃) (bandKernel_nonneg _ _ _)
    (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))

theorem mixedBandIntegrand_ge (a₁ a₂ a₃ a b ξ : ℝ) (h₁ : a₁≤a) (h₂ : a₂≤a) (h₃ : a₃≤a)
    (z : ℝ×ℝ) : bandTripleIntegrand a b ξ z≤mixedBandIntegrand a₁ a₂ a₃ b ξ z := by
  unfold mixedBandIntegrand bandTripleIntegrand
  exact mul_le_mul (mul_le_mul (bandKernel_antitone_lower _ _ b _ h₁)
    (bandKernel_antitone_lower _ _ b _ h₂) (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))
    (bandKernel_antitone_lower _ _ b _ h₃) (bandKernel_nonneg _ _ _)
    (mul_nonneg (bandKernel_nonneg _ _ _) (bandKernel_nonneg _ _ _))

theorem mixedBand_integrable (a₁ a₂ a₃ b ξ : ℝ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃) :
    Integrable (mixedBandIntegrand a₁ a₂ a₃ b ξ) := by
  let a := min a₁ (min a₂ a₃)
  have ha : 0<a := lt_min h₁ (lt_min h₂ h₃)
  apply (bandTriple_integrable a b ξ ha).mono'
  · unfold mixedBandIntegrand
    have hh := bandKernel_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (mixedBandIntegrand_nonneg _ _ _ _ _ _)]
    exact mixedBandIntegrand_le _ _ _ _ _ _ (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) z

theorem mixedBand_eventually_positive (a₁ a₂ a₃ ξ : ℝ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃) :
    ∃ c>0, ∀ᶠ b in atTop, c≤mixedBandTriple a₁ a₂ a₃ b ξ := by
  let a := max a₁ (max a₂ a₃)
  have ha : 0<a := h₁.trans_le (le_max_left _ _)
  obtain ⟨c,hc,he⟩ := bandTriple_eventually_positive a ξ ha
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with b hb
  refine hb.trans (integral_mono (bandTriple_integrable a b ξ ha) (mixedBand_integrable a₁ a₂ a₃ b ξ h₁ h₂ h₃) ?_)
  exact mixedBandIntegrand_ge _ _ _ _ _ _ (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

/-- Uniform integrability of the product of three possibly different bands. -/
theorem mixed_band_profile_dom (a₁ a₂ a₃ b : ℕ) (h₁ : 0<a₁) (h₂ : 0<a₂) (h₃ : 0<a₃) (hb : 0<b)
    (y ξ : ℝ) (hy : y≠0) :
    ‖bandProfile a₁ b y * bandProfile a₂ b y * bandProfile a₃ b y * Real.cos (2*Real.pi*ξ*y)‖≤8*localLpEnvelope 3 y := by
  let M := max |bandProfile a₁ b y| (max |bandProfile a₂ b y| |bandProfile a₃ b y|)
  have hM₁ : |bandProfile a₁ b y|≤M := le_max_left _ _
  have hM₂ : |bandProfile a₂ b y|≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃ : |bandProfile a₃ b y|≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0≤M := (abs_nonneg _).trans hM₁
  have h₁' : |bandProfile a₁ b y|^3≤8*localLpEnvelope 3 y := by
    simpa only [mul_zero,zero_mul,Real.cos_zero,mul_one,Real.norm_eq_abs,abs_pow]
      using bandProfile_cube_cos_dom a₁ b h₁ hb y 0 hy
  have h₂' : |bandProfile a₂ b y|^3≤8*localLpEnvelope 3 y := by
    simpa only [mul_zero,zero_mul,Real.cos_zero,mul_one,Real.norm_eq_abs,abs_pow]
      using bandProfile_cube_cos_dom a₂ b h₂ hb y 0 hy
  have h₃' : |bandProfile a₃ b y|^3≤8*localLpEnvelope 3 y := by
    simpa only [mul_zero,zero_mul,Real.cos_zero,mul_one,Real.norm_eq_abs,abs_pow]
      using bandProfile_cube_cos_dom a₃ b h₃ hb y 0 hy
  have hM' : M^3≤8*localLpEnvelope 3 y := by
    unfold M
    rcases le_total |bandProfile a₂ b y| |bandProfile a₃ b y| with h|h
    · rw [max_eq_right h]
      rcases le_total |bandProfile a₁ b y| |bandProfile a₃ b y| with h'|h'
      · rw [max_eq_right h']; exact h₃'
      · rw [max_eq_left h']; exact h₁'
    · rw [max_eq_left h]
      rcases le_total |bandProfile a₁ b y| |bandProfile a₂ b y| with h'|h'
      · rw [max_eq_right h']; exact h₂'
      · rw [max_eq_left h']; exact h₁'
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul]
  calc
    _≤M*M*M*1 := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hM₁ hM₂ (abs_nonneg _) hM) hM₃ (abs_nonneg _) (mul_nonneg hM hM))
        (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (mul_nonneg hM hM) hM)
    _=M^3 := by ring
    _≤_ := hM'

#print axioms mixedBand_integrable
#print axioms mixedBand_eventually_positive
#print axioms mixed_band_profile_dom
end SineResonance
