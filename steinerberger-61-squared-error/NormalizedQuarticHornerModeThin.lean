/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticHornerNearThin
import NormalizedQuarticFixedDyadicCombine
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap
def fixedModeScalarHorner (m j : ℕ) : FixedEnclosure :=
  if (m : ℤ)*2^j ≤ 16*1048576 then
    fixedScalarNearHorner ((m : ℤ)*2^j) 1048576 m (fixedDyadicDen m) (fixedDyadicExp m j)
  else fixedScalarFar ((m : ℤ)*2^j) 1048576

theorem fixedModeScalarHorner_contains (m j : ℕ) (hm : 0 < m) :
    (fixedModeScalarHorner m j).contains fixedLogD (originScalar ((m:ℝ)*2^j/1048576)) := by
  obtain ⟨hn, hm', hden, he, hu1, hu2, hid⟩ := fixedDyadic_input_facts m j hm
  have he' : (((m:ℤ)*2^j:ℤ):ℝ)/((1048576:ℤ):ℝ) = (m:ℝ)*2^j/1048576 := by
    simpa only [Int.cast_ofNat] using he
  by_cases h : (m : ℤ)*2^j ≤ 16*1048576
  · have hh := fixedScalarNearHorner_contains ((m:ℤ)*2^j) 1048576 m (fixedDyadicDen m) (fixedDyadicExp m j) hn (by decide) hm' hden (fixedDyadic_input_near m j h) hu1 hu2 hid
    rw [he'] at hh
    simpa only [fixedModeScalarHorner,if_pos h] using hh
  · have hh := fixedScalarFar_contains ((m:ℤ)*2^j) 1048576 hn (by decide)
    rw [he'] at hh
    simpa only [fixedModeScalarHorner,if_neg h] using hh
#print axioms fixedModeScalarHorner_contains

end NormalizedQuarticGap
