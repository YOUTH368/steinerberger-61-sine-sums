/- SPDX-License-Identifier: MIT -/
import ShiftedPairCombined
import ShiftedTailInfinite

noncomputable section
open MeasureTheory
namespace SineSquareTail

theorem integral_cosineTail_mul_wave_error (m l n : ℕ) (hm : 0 < m) (hl : 0 < l)
    (hn : 0 < n) (h : ℤ) (hh : 2 * |h| ≤ (n:ℤ)) :
    |(n:ℝ)*(∫ x, cosineTail m n x * cosineTail l n x * wave h x ∂unitMeasure) -
      (if (Int.gcd m l : ℤ) ∣ h then (Int.gcd m l : ℝ)/(2*max (m:ℝ) l) else 0)| ≤
      (4+3*|(h:ℝ)|)/(n:ℝ) := by
  have hh' : |h| ≤ (n:ℤ) := by have hh0 := abs_nonneg h; omega
  rw [integral_cosineTail_mul_wave_shifted hm hl n h hh']
  exact shifted_pair_combined_error m l n hm hl hn h hh

#print axioms integral_cosineTail_mul_wave_error
end SineSquareTail
