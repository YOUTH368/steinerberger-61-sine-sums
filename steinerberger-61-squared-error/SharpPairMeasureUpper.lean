/- SPDX-License-Identifier: MIT -/
import SharpPairGlobal
import SquareGridMeasure
set_option warningAsError true
noncomputable section
open MeasureTheory
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate SineGeneralP

/-- Fully explicit finite-n bound to the actual atomic measure. -/
theorem actual_sharp_measure_upper (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2*ψ x)-
      (∫ x, ψ x ∂squareGridMeasure coeff)|
    ≤ (4*G/(n:ℝ))*(2/Real.pi)^2+
        L*(2*((logSinRateConst+2)*(2/(n:ℝ))+Real.log n/(n:ℝ)))*
          (3*(2/Real.pi)^2+2*(2/Real.pi)*(∑' j,coeff j*Real.log ((j:ℝ)+1))) := by
  rw [squareGridMeasure_integral coeff sharp_coeff_nonneg coeff_hasSum.summable ψ G hG hb]
  refine (actual_sharp_test_upper n hn ψ hψ hper G L hG hL hb hLip).trans ?_
  have hw : 0≤∑' j,coeff j*Real.log ((j:ℝ)+1) :=
    tsum_nonneg fun j => mul_nonneg (sharp_coeff_nonneg j) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pairTailL1_bound n hn) hL) (by positivity)) _

#print axioms actual_sharp_measure_upper
end SineSquareTail
