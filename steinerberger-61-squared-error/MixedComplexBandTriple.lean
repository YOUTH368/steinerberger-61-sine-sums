/- SPDX-License-Identifier: MIT -/
import MixedBandDouble
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution FourierTransform
namespace SineResonance

def mixedComplexDouble (a₁ a₂ b : ℝ) : ℝ→ℂ :=
  complexBand a₁ b ⋆[ContinuousLinearMap.mul ℂ ℂ] complexBand a₂ b

def mixedComplexTriple (a₁ a₂ a₃ b : ℝ) : ℝ→ℂ :=
  complexBand a₁ b ⋆[ContinuousLinearMap.mul ℂ ℂ] mixedComplexDouble a₂ a₃ b

theorem mixedComplexDouble_eq (a₁ a₂ b x : ℝ) :
    mixedComplexDouble a₁ a₂ b x=(mixedDouble a₁ a₂ b x:ℂ) := by
  unfold mixedComplexDouble mixedDouble
  change (∫ t,complexBand a₁ b t*complexBand a₂ b (x-t)) = _
  simp only [complexBand,←Complex.ofReal_mul]
  exact integral_ofReal (𝕜:=ℂ)

theorem mixedComplexDouble_integrable (a₁ a₂ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) :
    Integrable (mixedComplexDouble a₁ a₂ b) :=
  (complexBand_integrable a₁ b ha₁).integrable_convolution _
    (complexBand_integrable a₂ b ha₂)

theorem mixedComplexDouble_continuous (a₁ a₂ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) : Continuous (mixedComplexDouble a₁ a₂ b) := by
  have he : mixedComplexDouble a₁ a₂ b = fun x => (mixedDouble a₁ a₂ b x:ℂ) := funext (mixedComplexDouble_eq a₁ a₂ b)
  rw [he]
  exact Complex.continuous_ofReal.comp (mixedDouble_continuous a₁ a₂ b ha₁ ha₂)

theorem mixedComplexDouble_norm_bound (a₁ a₂ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) :
    BddAbove (range fun x=>‖mixedComplexDouble a₁ a₂ b x‖) := by
  refine ⟨(2*a₂)⁻¹*(∫ t,bandKernel a₁ b t),?_⟩
  rintro _ ⟨x,rfl⟩
  change ‖mixedComplexDouble a₁ a₂ b x‖≤_
  rw [mixedComplexDouble_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mixedDouble_nonneg _ _ _ _)]
  exact mixedDouble_bound a₁ a₂ b x ha₁ ha₂

theorem mixedComplexTriple_integrable (a₁ a₂ a₃ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) (ha₃ : 0<a₃) :
    Integrable (mixedComplexTriple a₁ a₂ a₃ b) :=
  (complexBand_integrable a₁ b ha₁).integrable_convolution _ (mixedComplexDouble_integrable a₂ a₃ b ha₂ ha₃)

theorem mixedComplexTriple_continuous (a₁ a₂ a₃ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) (ha₃ : 0<a₃) :
    Continuous (mixedComplexTriple a₁ a₂ a₃ b) :=
  (mixedComplexDouble_norm_bound a₂ a₃ b ha₂ ha₃).continuous_convolution_right_of_integrable _
    (complexBand_integrable a₁ b ha₁) (mixedComplexDouble_continuous a₂ a₃ b ha₂ ha₃)

theorem mixedComplexTriple_eq (a₁ a₂ a₃ b ξ : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) (ha₃ : 0<a₃) :
    mixedComplexTriple a₁ a₂ a₃ b ξ = (mixedBandTriple a₁ a₂ a₃ b ξ:ℂ) := by
  unfold mixedComplexTriple mixedBandTriple
  change (∫ t,complexBand a₁ b t*mixedComplexDouble a₂ a₃ b (ξ-t)) = _
  have hcast : (↑(∫ z,mixedBandIntegrand a₁ a₂ a₃ b ξ z):ℂ) = ∫ z,(mixedBandIntegrand a₁ a₂ a₃ b ξ z:ℂ) := (integral_ofReal (𝕜:=ℂ)).symm
  rw [hcast,Measure.volume_eq_prod,integral_prod _ ((mixedBand_integrable a₁ a₂ a₃ b ξ ha₁ ha₂ ha₃).ofReal)]
  apply integral_congr_ae
  filter_upwards with t
  change complexBand a₁ b t * mixedComplexDouble a₂ a₃ b (ξ-t) =
    ∫ u, (mixedBandIntegrand a₁ a₂ a₃ b ξ (t,u):ℂ)
  rw [mixedComplexDouble_eq]
  unfold mixedDouble complexBand
  have hcast : (↑(∫ u,bandKernel a₂ b u*bandKernel a₃ b (ξ-t-u)):ℂ) = ∫ u,(↑(bandKernel a₂ b u*bandKernel a₃ b (ξ-t-u)):ℂ) := (integral_ofReal (𝕜:=ℂ)).symm
  rw [hcast,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp [mixedBandIntegrand,Complex.ofReal_mul,mul_assoc]

theorem mixedComplexTriple_fourier (a₁ a₂ a₃ b : ℝ) (ha₁ : 0<a₁) (ha₂ : 0<a₂) (ha₃ : 0<a₃) (y : ℝ) :
    𝓕 (mixedComplexTriple a₁ a₂ a₃ b) y = 𝓕 (complexBand a₁ b) y * 𝓕 (complexBand a₂ b) y * 𝓕 (complexBand a₃ b) y := by
  unfold mixedComplexTriple
  rw [Real.fourier_mul_convolution_eq (complexBand_integrable a₁ b ha₁) (mixedComplexDouble_integrable a₂ a₃ b ha₂ ha₃)]
  unfold mixedComplexDouble
  rw [Real.fourier_mul_convolution_eq (complexBand_integrable a₂ b ha₂) (complexBand_integrable a₃ b ha₃)]
  ring

#print axioms mixedComplexTriple_integrable
#print axioms mixedComplexTriple_continuous
#print axioms mixedComplexTriple_eq
#print axioms mixedComplexTriple_fourier
end SineResonance
