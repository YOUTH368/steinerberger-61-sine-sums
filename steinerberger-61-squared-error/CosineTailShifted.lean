/- SPDX-License-Identifier: MIT -/
import CosineTailFinite

set_option warningAsError true
noncomputable section
open Real MeasureTheory

namespace SineSquareTail

theorem wave_mul_identity (a b : ℤ) (x : ℝ) :
    wave a x * wave b x = (wave (a+b) x + wave (a-b) x)/2 := by
  unfold wave
  push_cast
  rw [show x * ((↑a + ↑b) * (2 * π)) = x * (↑a * (2 * π)) + x * (↑b * (2 * π)) by ring,
    show x * ((↑a - ↑b) * (2 * π)) = x * (↑a * (2 * π)) - x * (↑b * (2 * π)) by ring,
    cos_add, cos_sub]
  ring

theorem integral_wave_triple (a b h : ℤ) :
    (∫ x in (0:ℝ)..1, wave a x * wave b x * wave h x) =
      ((if a+b+h = 0 then 1 else 0) + (if a+b-h = 0 then 1 else 0) +
       ((if a-b+h = 0 then 1 else 0) + (if a-b-h = 0 then 1 else 0)))/4 := by
  have e : (fun x => wave a x * wave b x * wave h x) =
      fun x => ((wave (a+b+h) x + wave (a+b-h) x) +
          (wave (a-b+h) x + wave (a-b-h) x))/4 := by
    funext x
    rw [wave_mul_identity a b, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
      wave_mul_identity (a+b) h, wave_mul_identity (a-b) h]
    ring
  rw [e, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      (f := fun x => wave (a+b+h) x + wave (a+b-h) x)
      (g := fun x => wave (a-b+h) x + wave (a-b-h) x)
      (((wave_continuous _).add (wave_continuous _)).intervalIntegrable _ _)
      (((wave_continuous _).add (wave_continuous _)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((wave_continuous _).intervalIntegrable _ _) ((wave_continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((wave_continuous _).intervalIntegrable _ _) ((wave_continuous _).intervalIntegrable _ _)]
  simp only [integral_wave]

theorem integral_wave_shifted (a b h : ℤ) (hh : |h| < a+b) :
    (∫ x in (0:ℝ)..1, wave a x * wave b x * wave h x) =
       ( (if a-b = h then 1 else 0) + (if a-b = -h then 1 else 0))/4 := by
  rw [integral_wave_triple]
  have h1 : a+b+h ≠ 0 := by
    by_cases hs : 0 ≤ h
    · rw [abs_of_nonneg hs] at hh; omega
    · rw [abs_of_neg (by omega : h < 0)] at hh; omega
  have h2 : a+b-h ≠ 0 := by
    by_cases hs : 0 ≤ h
    · rw [abs_of_nonneg hs] at hh; omega
    · rw [abs_of_neg (by omega : h < 0)] at hh; omega
  have h3 : a-b+h=0 ↔ a-b = -h := by omega
  have h4 : a-b-h=0 ↔ a-b = h := by omega
  simp only [if_neg h1, if_neg h2, h3, h4]
  ring

/-- Exact shifted finite covariance, including twice-counting at frequency zero. -/
theorem integral_partialCosTail_mul_wave {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n N M : ℕ) (h : ℤ) (hh : |h| ≤ (n : ℤ)) :
    (∫ x in (0:ℝ)..1, partialCosTail a n N x * partialCosTail b n M x * wave h x) =
       ∑ k ∈ Finset.Ioc n N, ∑ j ∈ Finset.Ioc n M,
         ((if (a*k : ℤ)-(b*j : ℤ) = h then 1 else 0) +
          (if (a*k : ℤ)-(b*j : ℤ) = -h then 1 else 0)) / (4*(k:ℝ)*(j:ℝ)) := by
  unfold partialCosTail
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hk₀ : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1
      have hj₀ : 0 < j := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hj).1
      have hnk : n < a*k := lt_of_lt_of_le (Finset.mem_Ioc.mp hk).1
        (by calc k = 1*k := by simp
                _ ≤ a*k := Nat.mul_le_mul_right _ ha)
      have hpos : |h| < (↑(a*k):ℤ)+↑(b*j) := by
        have hnk' : (n:ℤ) < ↑(a*k) := by exact_mod_cast hnk
        have hbj' : (0:ℤ) < ↑(b*j) := by exact_mod_cast Nat.mul_pos hb hj₀
        omega
      have e : (fun x => wave (↑(a*k)) x / (k : ℝ) * (wave (↑(b*j)) x / (j : ℝ)) * wave h x) =
           fun x => (wave (↑(a*k)) x * wave (↑(b*j)) x * wave h x) / ((k:ℝ)*(j:ℝ)) := by
        funext x
        ring
      rw [e, intervalIntegral.integral_div, integral_wave_shifted _ _ _ hpos]
      push_cast
      ring
    · intro j _
      exact ((((wave_continuous _).div_const _).mul
        ((wave_continuous _).div_const _)).mul (wave_continuous _)).intervalIntegrable _ _
  · intro k _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => ((((wave_continuous _).div_const _).mul
        ((wave_continuous _).div_const _)).mul (wave_continuous _))

#print axioms integral_wave_shifted
#print axioms integral_partialCosTail_mul_wave
end SineSquareTail
