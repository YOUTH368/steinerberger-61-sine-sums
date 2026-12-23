/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Filter Topology
namespace SineSharpLower

/-- A summable majorant and individually eventual fixed-mode rates imply
a vanishing envelope for the entire sum. No growth control on cutoffs or
fixed-mode constants is necessary. -/
def eventualLogEnvelope {ι : Type*} (C D : ι→ℝ) (N : ι→ℕ) (n : ℕ) (i : ι) : ℝ :=
  if N i≤n then min (C i) (D i/Real.log (n:ℝ)) else C i

theorem eventualLogEnvelope_tendsto_zero {ι : Type*} (C D : ι→ℝ) (N : ι→ℕ)
    (hC : ∀ i,0≤C i) (hD : ∀ i,0≤D i) (hS : Summable C) :
    Tendsto (fun n : ℕ=>∑' i,eventualLogEnvelope C D N n i) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim (i : ι) : Tendsto (fun n : ℕ=>eventualLogEnvelope C D N n i) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=D i)).div_atTop hlog
    have hh := (tendsto_const_nhds (x:=C i)).min h
    have hmin : Tendsto (fun n : ℕ=>min (C i) (D i/Real.log (n:ℝ))) atTop (𝓝 0) := by
      simpa [min_eq_right (hC i)] using hh
    refine hmin.congr' ?_
    filter_upwards [eventually_ge_atTop (N i)] with n hn
    simp [eventualLogEnvelope,hn]
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ i,
      ‖eventualLogEnvelope C D N n i‖≤C i := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn i
    have hnR : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    by_cases h : N i≤n
    · rw [eventualLogEnvelope,if_pos h,Real.norm_eq_abs,
        abs_of_nonneg (le_min (hC i) (div_nonneg (hD i) (Real.log_nonneg hnR)))]
      exact min_le_left _ _
    · simp [eventualLogEnvelope,h,Real.norm_eq_abs,abs_of_nonneg (hC i)]
  simpa using tendsto_tsum_of_dominated_convergence hS hlim hdom

theorem test_family_tsum_le_eventualLogEnvelope {ι τ : Type*}
    (C D : ι→ℝ) (N : ι→ℕ) (hC : ∀ i,0≤C i) (hD : ∀ i,0≤D i) (hS : Summable C)
    (e : ℕ→τ→ι→ℝ) (n : ℕ) (hn : 2≤n) (t : τ)
    (he : ∀ i, |e n t i|≤C i ∧ (N i≤n→|e n t i|≤D i/Real.log (n:ℝ))) :
    |∑' i,e n t i| ≤ ∑' i,eventualLogEnvelope C D N n i := by
  have hnR : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hp (i : ι) : 0≤eventualLogEnvelope C D N n i := by
    unfold eventualLogEnvelope
    split_ifs
    · exact le_min (hC i) (div_nonneg (hD i) (Real.log_nonneg hnR))
    · exact hC i
  have hc (i : ι) : eventualLogEnvelope C D N n i≤C i := by
    unfold eventualLogEnvelope
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hb (i : ι) : |e n t i|≤eventualLogEnvelope C D N n i := by
    unfold eventualLogEnvelope
    split_ifs with h
    · exact le_min (he i).1 ((he i).2 h)
    · exact (he i).1
  have hs := hS.of_nonneg_of_le hp hc
  have hh := hs.of_nonneg_of_le (fun i=>abs_nonneg (e n t i)) hb
  have hnorm : Summable (fun i=>‖e n t i‖) := by
    simpa only [Real.norm_eq_abs] using hh
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans (by
    simp_rw [Real.norm_eq_abs]
    exact hh.tsum_le_tsum hb hs)

#print axioms eventualLogEnvelope_tendsto_zero
#print axioms test_family_tsum_le_eventualLogEnvelope
end SineSharpLower
