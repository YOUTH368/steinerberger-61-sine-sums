/- SPDX-License-Identifier: MIT -/
import Mathlib

set_option warningAsError true
namespace SineSquareTail

/-- The frequency differences mk−lj realize precisely the multiples of gcd(m,l). -/
theorem shifted_frequency_exists (m l h : ℤ) :
    (∃ k j : ℤ, m*k-l*j = h) ↔ (↑(Int.gcd m l):ℤ) ∣ h := by
  constructor
  · rintro ⟨k,j,rfl⟩
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  · rintro ⟨t, ht⟩
    refine ⟨Int.gcdA m l*t, -(Int.gcdB m l*t), ?_⟩
    rw [ht, Int.gcd_eq_gcd_ab]
    ring

/-- The shifted common-frequency grid is a single congruence class modulo lcm. -/
theorem shifted_grid_class {m l h f0 f : ℤ} (hm0 : m ∣ f0) (hl0 : l ∣ f0-h) :
    (m ∣ f ∧ l ∣ f-h) ↔ ∃ z : ℤ, f = f0 + (Int.lcm m l : ℤ)*z := by
  constructor
  · rintro ⟨hm, hl⟩
    have hmd : m ∣ f-f0 := dvd_sub hm hm0
    have hld : l ∣ f-f0 := by
      rw [show f-f0 = (f-h)-(f0-h) by ring]
      exact dvd_sub hl hl0
    have hd : (↑(Int.lcm m l):ℤ) ∣ f-f0 := Int.natCast_dvd.2
      (Int.lcm_dvd (Int.dvd_natAbs.2 hmd) (Int.dvd_natAbs.2 hld))
    obtain ⟨z,hz⟩ := hd
    exact ⟨z, by linarith⟩
  · rintro ⟨z, rfl⟩
    exact ⟨dvd_add hm0 (dvd_mul_of_dvd_left (Int.dvd_lcm_left _ _) _), by
      rw [show f0 + (Int.lcm m l : ℤ)*z - h = (f0-h)+(Int.lcm m l : ℤ)*z by ring]
      exact dvd_add hl0 (dvd_mul_of_dvd_left (Int.dvd_lcm_right _ _) _)⟩

/-- Cutoffs on both indices are equivalent to a single lower bound on common frequency. -/
theorem shifted_grid_cutoff {m l : ℤ} (hm : 0 < m) (hl : 0 < l) (h n f : ℤ) :
    (∃ k j : ℤ, n < k ∧ n < j ∧ f = m*k ∧ f-h = l*j) ↔
      (m ∣ f ∧ l ∣ f-h ∧ max (m*n) (l*n+h) < f) := by
  constructor
  · rintro ⟨k,j,hk,hj,hf,hfj⟩
    refine ⟨⟨k,hf⟩, ⟨j,hfj⟩, max_lt_iff.2 ⟨?_,?_⟩⟩
    · rw [hf]
      exact mul_lt_mul_of_pos_left hk hm
    · have hj' := mul_lt_mul_of_pos_left hj hl
      omega
  · rintro ⟨⟨k,hk⟩, ⟨j,hj⟩,hf⟩
    obtain ⟨hfk,hfj⟩ := max_lt_iff.1 hf
    refine ⟨k,j,lt_of_mul_lt_mul_left ?_ hm.le,lt_of_mul_lt_mul_left ?_ hl.le,hk,hj⟩
    · simpa [hk] using hfk
    · rw [← hj]
      omega

#print axioms shifted_frequency_exists
#print axioms shifted_grid_class
#print axioms shifted_grid_cutoff
end SineSquareTail
