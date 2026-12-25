/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedDyadicInputs
set_option warningAsError true
namespace NormalizedQuarticGap
/-- Cast-compatible dyadic input facts, isolated from the analytic profile. -/
theorem fixedDyadic_input_facts (m j : ℕ) (hm : 0 < m) :
    0 < (m : ℤ)*2^j ∧ 0 < (m:ℤ) ∧ 0 < (fixedDyadicDen m : ℤ) ∧
    (((m : ℤ)*2^j : ℤ) : ℝ)/1048576 = (m:ℝ)*2^j/1048576 ∧
    1 ≤ ((m:ℤ):ℝ)/((fixedDyadicDen m:ℤ):ℝ) ∧
    ((m:ℤ):ℝ)/((fixedDyadicDen m:ℤ):ℝ) ≤ 2 ∧
    (((m:ℤ)*2^j:ℤ):ℝ)/1048576 = (2:ℝ)^(fixedDyadicExp m j)*(((m:ℤ):ℝ)/((fixedDyadicDen m:ℤ):ℝ)) := by
  have hn : 0 < (m : ℤ)*2^j := by positivity
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have hden : 0 < (fixedDyadicDen m : ℤ) := by unfold fixedDyadicDen; positivity
  have he : (((m : ℤ)*2^j : ℤ) : ℝ)/1048576 = (m:ℝ)*2^j/1048576 := by push_cast; rfl
  have hu := fixedDyadic_mantissa m hm
  have hu1 : 1 ≤ ((m:ℤ):ℝ)/((fixedDyadicDen m:ℤ):ℝ) := by simpa only [Int.cast_natCast] using hu.1
  have hu2 : ((m:ℤ):ℝ)/((fixedDyadicDen m:ℤ):ℝ) ≤ 2 := by simpa only [Int.cast_natCast] using hu.2
  have hid : (((m:ℤ)*2^j:ℤ):ℝ)/1048576 = (2:ℝ)^(fixedDyadicExp m j)*(((m:ℤ):ℝ)/((fixedDyadicDen m:ℤ):ℝ)) := by
    simpa only [Int.cast_natCast] using he.trans (fixedDyadic_identity m j)
  exact ⟨hn, hm', hden, he, hu1, hu2, hid⟩

theorem fixedDyadic_input_near (m j : ℕ) (h : (m:ℤ)*2^j ≤ 16*1048576) :
    (((m:ℤ)*2^j:ℤ):ℝ)/1048576 ≤ 16 :=
  (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast h)
#print axioms fixedDyadic_input_facts
#print axioms fixedDyadic_input_near
end NormalizedQuarticGap
