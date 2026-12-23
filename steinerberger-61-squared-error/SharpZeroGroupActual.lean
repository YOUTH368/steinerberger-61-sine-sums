/- SPDX-License-Identifier: MIT -/
import SharpZeroGroupPointwise
set_option warningAsError true
noncomputable section
open Finset
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail

theorem coeff_nonneg_zeroGroup (i : ℕ) : 0≤coeff i := by
  unfold coeff
  have hi : 0≤(i:ℝ) := by positivity
  have hd : 0<4*((i:ℝ)+1)^2-1 := by nlinarith [sq_nonneg (i:ℝ)]
  positivity

theorem zero_group_coeff_mass (I : Finset ℕ) (h0 : 0∈I) :
    ∑ i∈I.erase 0,coeff i≤coeff 0/2 := by
  classical
  have hsum : (∑ i∈I,coeff i)≤2/Real.pi := by
    rw [←coeff_hasSum.tsum_eq]
    exact coeff_hasSum.summable.sum_le_tsum I (fun i _ => coeff_nonneg_zeroGroup i)
  have ha : 2/Real.pi=3*(coeff 0)/2 := by
    unfold coeff
    norm_num
    field_simp [Real.pi_ne_zero]
    ring
  have h := sum_erase_add I coeff h0
  linarith only [hsum,ha,h]

/-- Actual coefficient and half-cell version of the dominant zero-group
pointwise estimate. The finite group I may contain only frequencies for
which zero is their nearest grid root. A full integrated lower bound also
needs the positive-measure good phase set and global signed group bounds. -/
theorem zero_group_actual_lower (n : ℕ) (x : ℝ) (I : Finset ℕ)
    (h0 : 0∈I) (hx : 0<x) (hx2 : x≤1/2)
    (hsmall : abelW (n+1)≤x/10) (hgood : (9/10:ℝ)≤|abelU n x|)
    (hcell : ∀ i∈I, ((i:ℝ)+1)*x≤1/2) :
    (1/200)*coeff 0*abelW n/x ≤
      |∑ i∈I,coeff i*cosTailError n (((i:ℝ)+1)*x)| :=
  zero_group_dominance n x I h0 hx hx2 hsmall hgood hcell coeff
    (fun i _=>coeff_nonneg_zeroGroup i) (zero_group_coeff_mass I h0)
#print axioms zero_group_actual_lower
end SineSharpLower
