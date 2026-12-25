/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Totient
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace NormalizedQuarticGap

/-- Termwise limits commute with a totient-weighted denominator sum under a
summable uniform positive majorant. No specific power exponent assumed. -/
theorem weighted_totient_tsum_tendsto
    (b:ℕ→ℕ→ℝ) (a W:ℕ→ℝ)
    (hW : Summable (fun k:ℕ=>(Nat.totient (k+1):ℝ)*W (k+1)))
    (hlim : ∀q:ℕ,0<q→Tendsto (fun M=>b M q) atTop (𝓝 (a q)))
    (hB : ∀ᶠ M in atTop,∀q:ℕ,0<q→0≤b M q ∧ b M q≤W q) :
    Tendsto (fun M=>∑' k:ℕ,(Nat.totient (k+1):ℝ)*b M (k+1)) atTop
      (𝓝 (∑' k:ℕ,(Nat.totient (k+1):ℝ)*a (k+1))) := by
  apply tendsto_tsum_of_dominated_convergence (bound:=fun k:ℕ=>(Nat.totient (k+1):ℝ)*W (k+1)) hW
  · intro k
    exact (hlim (k+1) (Nat.succ_pos _)).const_mul _
  · filter_upwards [hB] with M hM
    intro k
    have h := hM (k+1) (Nat.succ_pos _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h.1)]
    exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)

#print axioms weighted_totient_tsum_tendsto
end NormalizedQuarticGap
