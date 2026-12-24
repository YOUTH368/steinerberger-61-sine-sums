/- SPDX-License-Identifier: MIT -/
import CriticalSupCutoff
import CriticalSeriesConstant
set_option warningAsError true
noncomputable section
open Filter Finset Set
open scoped Topology BigOperators
namespace CriticalOriginalConstant
open SineSquareTail

theorem criticalWeight_eq_actual_coeff (j : ℕ) :
    criticalWeight j = coeff j^2/(4*Real.pi^2*((j:ℝ)+1)) := by
  unfold criticalWeight coeff
  rfl

/-- Conditional on each finite-prefix sharp critical BL limit (diagonal
constant, cross-mode cancellation), the full original actual raw periodic
BL leading coefficient follows without any further cutoff hypothesis. -/
theorem full_actual_critical_BL_of_prefix
    (T : Set (ℝ→ℝ)) (hT : T⊆critMaxTests) (hT0 : T.Nonempty)
    (hprefix : ∀ M : ℕ, Tendsto (fun n : ℕ => critPrefixBL T n M) atTop
      (𝓝 (∑ j∈range M,criticalWeight j))) :
    Tendsto (critActualBL T) atTop (𝓝 ((6-8*Real.log 2)/Real.pi^4)) := by
  apply tendsto_of_uniform_cutoff (critActualBL T)
    (fun M n=>critPrefixBL T n M) (fun M=>∑ j∈range M,criticalWeight j)
    (fun M=>∑' z,pairTail critWeight M z)
  · exact criticalWeight_hasSum.tendsto_sum_nat
  · exact actual_critical_pair_cutoff_tendsto
  · exact hprefix
  · intro M
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact actual_critical_BL_cutoff T hT hT0 n M hn

theorem full_actual_critical_sum_BL_of_prefix
    (hprefix : ∀ M : ℕ, Tendsto (fun n : ℕ=>critPrefixBL critSumTests n M) atTop
      (𝓝 (∑ j∈range M,criticalWeight j))) :
    Tendsto (critActualBL critSumTests) atTop (𝓝 ((6-8*Real.log 2)/Real.pi^4)) :=
  full_actual_critical_BL_of_prefix critSumTests critSum_subset_max critSum_nonempty hprefix

theorem full_actual_critical_max_BL_of_prefix
    (hprefix : ∀ M : ℕ, Tendsto (fun n : ℕ=>critPrefixBL critMaxTests n M) atTop
      (𝓝 (∑ j∈range M,criticalWeight j))) :
    Tendsto (critActualBL critMaxTests) atTop (𝓝 ((6-8*Real.log 2)/Real.pi^4)) :=
  full_actual_critical_BL_of_prefix critMaxTests (fun _ h=>h) critMax_nonempty hprefix

#print axioms criticalWeight_eq_actual_coeff
#print axioms full_actual_critical_sum_BL_of_prefix
#print axioms full_actual_critical_max_BL_of_prefix
end CriticalOriginalConstant
