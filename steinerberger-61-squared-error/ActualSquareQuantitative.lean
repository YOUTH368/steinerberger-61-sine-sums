/- SPDX-License-Identifier: MIT -/
import ActualSquareWeak

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace SineSquareTail

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def squareFourierWeight (h : ℤ) : ℝ := 16+12*|(h:ℝ)|

theorem actualSquareMeasure_trig_poly_error
    (n : ℕ) (hn : 0 < n) (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖(∫ x, (∑ h ∈ s, c h • fourier h : C(SquareUnitCircle,ℂ)) (x:SquareUnitCircle)
        ∂actualSquareMeasure n) -
      (∫ x, (∑ h ∈ s, c h • fourier h : C(SquareUnitCircle,ℂ)) (x:SquareUnitCircle)
        ∂centeredSquareLimitMeasure)‖ ≤
      (∑ h ∈ s, ‖c h‖ * squareFourierWeight h)/(Real.pi^2*(n:ℝ)) := by
  let L := circleTestCLM (actualSquareMeasure n) - circleTestCLM centeredSquareLimitMeasure
  change ‖L (∑ h ∈ s, c h • fourier h)‖ ≤ _
  rw [map_sum]
  simp_rw [map_smul]
  calc
    _ ≤ ∑ h ∈ s, ‖c h • L (fourier h)‖ := norm_sum_le _ _
    _ = ∑ h ∈ s, ‖c h‖ * ‖L (fourier h)‖ := by simp only [norm_smul]
    _ ≤ ∑ h ∈ s, ‖c h‖*(squareFourierWeight h/(Real.pi^2*(n:ℝ))) := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left (actualSquareMeasure_fourier_error n hn h) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro h _
      ring

theorem actualSquareMeasure_fourier_series_error (n : ℕ) (hn : 0 < n)
    (c : ℤ → ℂ) (ψ : C(SquareUnitCircle,ℂ))
    (hψ : HasSum (fun h : ℤ => c h • fourier h) ψ)
    (hc : Summable (fun h : ℤ => ‖c h‖ * squareFourierWeight h)) :
    ‖(∫ x, ψ (x:SquareUnitCircle) ∂actualSquareMeasure n) -
      (∫ x, ψ (x:SquareUnitCircle) ∂centeredSquareLimitMeasure)‖ ≤
      (∑' h : ℤ, ‖c h‖*squareFourierWeight h)/(Real.pi^2*(n:ℝ)) := by
  let L := circleTestCLM (actualSquareMeasure n) - circleTestCLM centeredSquareLimitMeasure
  let e : ℤ → ℂ := fun h => L (c h • fourier h)
  let b : ℤ → ℝ := fun h => (‖c h‖*squareFourierWeight h)/(Real.pi^2*(n:ℝ))
  have hb : Summable b := hc.div_const _
  have hpoint (h : ℤ) : ‖e h‖ ≤ b h := by
    dsimp only [e,b]
    rw [map_smul,norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (actualSquareMeasure_fourier_error n hn h) (norm_nonneg _)
  have hs : Summable (fun h : ℤ => ‖e h‖) := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  change ‖L ψ‖ ≤ _
  rw [← (L.hasSum hψ).tsum_eq]
  calc
    _ ≤ ∑' h : ℤ, ‖e h‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' h : ℤ, b h := hs.tsum_le_tsum hpoint hb
    _ = _ := by simp only [b,tsum_div_const]

#print axioms actualSquareMeasure_trig_poly_error
#print axioms actualSquareMeasure_fourier_series_error
end SineSquareTail
