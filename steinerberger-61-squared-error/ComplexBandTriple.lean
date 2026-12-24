/- SPDX-License-Identifier: MIT -/
import RealBandDouble
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution FourierTransform
namespace SineResonance

def complexDouble (a b : ℝ) : ℝ→ℂ :=
  complexBand a b ⋆[ContinuousLinearMap.mul ℂ ℂ] complexBand a b

def complexTriple (a b : ℝ) : ℝ→ℂ :=
  complexBand a b ⋆[ContinuousLinearMap.mul ℂ ℂ] complexDouble a b

theorem complexDouble_eq (a b x : ℝ) :
    complexDouble a b x=(bandDouble a b x:ℂ) := by
  unfold complexDouble bandDouble
  change (∫ t,complexBand a b t*complexBand a b (x-t)) = _
  simp only [complexBand,←Complex.ofReal_mul]
  exact integral_ofReal (𝕜:=ℂ)

theorem complexDouble_integrable (a b : ℝ) (ha : 0<a) :
    Integrable (complexDouble a b) :=
  (complexBand_integrable a b ha).integrable_convolution _
    (complexBand_integrable a b ha)

theorem complexDouble_continuous (a b : ℝ) (ha : 0<a) : Continuous (complexDouble a b) := by
  have he : complexDouble a b = fun x => (bandDouble a b x:ℂ) := funext (complexDouble_eq a b)
  rw [he]
  exact Complex.continuous_ofReal.comp (bandDouble_continuous a b ha)

theorem complexDouble_norm_bound (a b : ℝ) (ha : 0<a) :
    BddAbove (range fun x=>‖complexDouble a b x‖) := by
  refine ⟨(2*a)⁻¹*(∫ t,bandKernel a b t),?_⟩
  rintro _ ⟨x,rfl⟩
  change ‖complexDouble a b x‖≤_
  rw [complexDouble_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bandDouble_nonneg _ _ _)]
  exact bandDouble_bound a b x ha

theorem complexTriple_integrable (a b : ℝ) (ha : 0<a) :
    Integrable (complexTriple a b) :=
  (complexBand_integrable a b ha).integrable_convolution _ (complexDouble_integrable a b ha)

theorem complexTriple_continuous (a b : ℝ) (ha : 0<a) :
    Continuous (complexTriple a b) :=
  (complexDouble_norm_bound a b ha).continuous_convolution_right_of_integrable _
    (complexBand_integrable a b ha) (complexDouble_continuous a b ha)

/-- Exact equality to the positive triple-band integral, not merely almost
everywhere. This allows inversion at every real frequency. -/
theorem complexTriple_eq (a b ξ : ℝ) (ha : 0<a) :
    complexTriple a b ξ = (bandTriple a b ξ:ℂ) := by
  unfold complexTriple bandTriple
  change (∫ t,complexBand a b t*complexDouble a b (ξ-t)) = _
  have hcast : (↑(∫ z,bandTripleIntegrand a b ξ z):ℂ) = ∫ z,(bandTripleIntegrand a b ξ z:ℂ) := (integral_ofReal (𝕜:=ℂ)).symm
  rw [hcast,Measure.volume_eq_prod,integral_prod _ ((bandTriple_integrable a b ξ ha).ofReal)]
  apply integral_congr_ae
  filter_upwards with t
  change complexBand a b t * complexDouble a b (ξ-t) =
    ∫ u, (bandTripleIntegrand a b ξ (t,u):ℂ)
  rw [complexDouble_eq]
  unfold bandDouble complexBand
  have hcast : (↑(∫ u,bandKernel a b u*bandKernel a b (ξ-t-u)):ℂ) = ∫ u,(↑(bandKernel a b u*bandKernel a b (ξ-t-u)):ℂ) := (integral_ofReal (𝕜:=ℂ)).symm
  rw [hcast,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp [bandTripleIntegrand,Complex.ofReal_mul,mul_assoc]

theorem complexTriple_fourier (a b : ℝ) (ha : 0<a) (y : ℝ) :
    𝓕 (complexTriple a b) y = (𝓕 (complexBand a b) y)^3 := by
  unfold complexTriple
  rw [Real.fourier_mul_convolution_eq (complexBand_integrable a b ha) (complexDouble_integrable a b ha)]
  unfold complexDouble
  rw [Real.fourier_mul_convolution_eq (complexBand_integrable a b ha) (complexBand_integrable a b ha)]
  ring

#print axioms complexTriple_integrable
#print axioms complexTriple_continuous
#print axioms complexTriple_eq
#print axioms complexTriple_fourier
end SineResonance
