/- SPDX-License-Identifier: MIT -/
import CosineTailShifted
import WaveMulCLM

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace SineSquareTail

theorem integral_cosineTerm_mul_wave {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n k j : ℕ) (h : ℤ) (hh : |h| ≤ (n:ℤ)) :
    (∫ x, cosineTerm a n k x * cosineTerm b n j x * wave h x ∂unitMeasure) =
       ((if ((a*(k+n+1):ℕ):ℤ)-((b*(j+n+1):ℕ):ℤ) = h then 1 else 0) +
        (if ((a*(k+n+1):ℕ):ℤ)-((b*(j+n+1):ℕ):ℤ) = -h then 1 else 0)) /
          (4*((k:ℝ)+n+1)*((j:ℝ)+n+1)) := by
  have hna : (n:ℤ) < ↑(a*(k+n+1)) := by
    exact_mod_cast (show n < a*(k+n+1) from
      lt_of_lt_of_le (show n < k+n+1 by omega) (by calc
        k+n+1 = 1*(k+n+1) := by simp
        _ ≤ a*(k+n+1) := Nat.mul_le_mul_right _ ha))
  have hnb : (0:ℤ) < ↑(b*(j+n+1)) := by exact_mod_cast Nat.mul_pos hb (by omega)
  have hgap : |h| < (↑(a*(k+n+1)):ℤ)+↑(b*(j+n+1)) := by omega
  have hcoe (c i : ℕ) : (cosineTerm c n i : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x => (1 / ((i : ℝ)+n+1)) * wave (↑(c*(i+n+1))) x := by
    unfold cosineTerm
    filter_upwards [Lp.coeFn_smul (1 / ((i : ℝ)+n+1)) (waveL2 (↑(c*(i+n+1)))),
      (wave_memLp (↑(c*(i+n+1)))).coeFn_toLp] with x hx hw
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
    congr 1
  calc
    _ = ∫ x, ((wave (↑(a*(k+n+1))) x * wave (↑(b*(j+n+1))) x * wave h x) /
                    (((k:ℝ)+n+1)*((j:ℝ)+n+1))) ∂unitMeasure := by
      apply integral_congr_ae
      filter_upwards [hcoe a k, hcoe b j] with x hx hy
      rw [hx,hy]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (∫ x in (0:ℝ)..1, wave (↑(a*(k+n+1))) x * wave (↑(b*(j+n+1))) x * wave h x) /
        (((k:ℝ)+n+1)*((j:ℝ)+n+1)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_div]
      rfl
    _ = _ := by
      rw [integral_wave_shifted _ _ _ hgap]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem integral_cosineTail_mul_wave_shifted {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (h : ℤ) (hh : |h| ≤ (n:ℤ)) :
    (∫ x, cosineTail a n x * cosineTail b n x * wave h x ∂unitMeasure) =
       ∑' k : ℕ, ∑' j : ℕ,
       ((if ((a*(k+n+1):ℕ):ℤ)-((b*(j+n+1):ℕ):ℤ) = h then 1 else 0) +
        (if ((a*(k+n+1):ℕ):ℤ)-((b*(j+n+1):ℕ):ℤ) = -h then 1 else 0)) /
          (4*((k:ℝ)+n+1)*((j:ℝ)+n+1)) := by
  rw [integral_cosineTail_mul_wave ha hb n h]
  simp_rw [integral_cosineTerm_mul_wave ha hb n _ _ h hh]

#print axioms integral_cosineTerm_mul_wave
#print axioms integral_cosineTail_mul_wave_shifted
end SineSquareTail
