/- SPDX-License-Identifier: MIT -/
import AdaptiveResidueMoment
import Mathlib.NumberTheory.Harmonic.Bounds
set_option warningAsError true
noncomputable section
open Finset
namespace SineGeneralP

/-- The first circular reciprocal moment has precisely the harmonic growth,
rather than a power loss. -/
theorem nonzeroResidueSum_one_le (d s c : ℕ) (hs : 0<s) (hc : Nat.Coprime s c) :
    nonzeroResidueSum d s c (reducedResidueInverse s) ≤
      2*(d:ℝ)*(s:ℝ)*(1+Real.log s) := by
  have hN : ∀ j, 0≤reducedResidueInverse s j :=
    fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h := nonzeroResidueSum_le d s c hs hc _ hN
  have h₂ := circularResiduePowerSum_le s hs 1 (by norm_num)
  simp only [Real.rpow_one] at h₂
  have hsub : (range s).erase 0 ⊆ Icc 1 s := by
    intro j hj
    simp only [mem_erase,mem_range] at hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hH : (∑ j∈(range s).erase 0, (j:ℝ)⁻¹) ≤ 1+Real.log s := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg j))).trans ?_
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log s
  calc
    _ ≤ (d:ℝ)*∑ j∈(range s).erase 0,reducedResidueInverse s j := h
    _ ≤ (d:ℝ)*(2*(s:ℝ)*∑ j∈(range s).erase 0, (j:ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
    _ ≤ (d:ℝ)*(2*(s:ℝ)*(1+Real.log s)) := by gcongr
    _ = _ := by ring

#print axioms nonzeroResidueSum_one_le
end SineGeneralP
