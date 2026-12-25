/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticCoarseFineMeshData
set_option warningAsError true
namespace NormalizedQuarticGap
/-- Outward integer division, with no dependence on profile values. -/
theorem coarseFine_rounding (n d : ℕ) (hd : 0 < d) :
    n ≤ ((n+d-1)/d)*d := by
  have h := Nat.div_add_mod (n+d-1) d
  have hm := Nat.mod_lt (n+d-1) hd
  rw [Nat.mul_comm d] at h
  omega

theorem coarseFineCap_ge (j i : ℕ) :
    ((min (coarseFineLeft j i) (coarseFineRight j i):ℕ):ℝ) /
        ((coarseFineDen i:ℝ)*1000000) ≤ (coarseFineCap j i:ℝ)/1000000 := by
  have hd : 0 < coarseFineDen i := by unfold coarseFineDen; positivity
  have hc := coarseFine_rounding (min (coarseFineLeft j i) (coarseFineRight j i)) (coarseFineDen i) hd
  have hcR : ((min (coarseFineLeft j i) (coarseFineRight j i):ℕ):ℝ) ≤ (coarseFineCap j i:ℝ)*(coarseFineDen i:ℝ) := by
    unfold coarseFineCap
    exact_mod_cast hc
  have hdR : 0 < (coarseFineDen i:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ (coarseFineCap j i:ℝ)*(coarseFineDen i:ℝ)/((coarseFineDen i:ℝ)*1000000) :=
      div_le_div_of_nonneg_right hcR (by positivity)
    _ = _ := by field_simp [hdR.ne']
#print axioms coarseFine_rounding
#print axioms coarseFineCap_ge
end NormalizedQuarticGap
