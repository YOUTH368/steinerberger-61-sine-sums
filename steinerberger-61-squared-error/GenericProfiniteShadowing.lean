/- SPDX-License-Identifier: MIT -/
import GenericCesaroCutoffs
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

/-- Uniform bounded cutoff and convergent residue arrays imply shadowing
of the full sequence by its continuous coherent-residue coefficient
at the actual integer residue vector. -/
theorem shadowing_of_periodic_approx (F H : ℕ→ℝ) (Q : ℕ→ℕ)
    (c : ℕ→ℕ→ℝ) (e : ℕ→ℝ) (M₀ : ℕ)
    (he : Tendsto e atTop (𝓝 0))
    (hcut : ∀ M≥M₀,∀ η>0,∀ᶠ n in atTop,|F n-c M (n%Q M)|≤e M+η)
    (hH : ∀ M≥M₀,∀ n,|H n-c M (n%Q M)|≤e M) :
    Tendsto (fun n=>F n-H n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨M,hm,he'⟩ := ((eventually_ge_atTop M₀).and
    (he.eventually_lt_const (show 0<η/4 by positivity))).exists
  filter_upwards [hcut M hm (η/4) (by positivity)] with n hn
  have h := hH M hm n
  have htri := abs_sub_le (F n) (c M (n%Q M)) (H n)
  rw [abs_sub_comm (c M (n%Q M)) (H n)] at htri
  rw [Real.dist_eq,sub_zero]
  linarith

/-- A cluster value that is approximated by coherent finite residues
is not only attained by some exceptional subsequence. Every neighborhood
contains the entire sufficiently late part of one fixed residue class. -/
theorem recurrent_residue_of_periodic_approx (F : ℕ→ℝ) (Q : ℕ→ℕ)
    (c : ℕ→ℕ→ℝ) (e : ℕ→ℝ) (M₀:ℕ) (L : ℝ) (r:ℕ→ℕ)
    (hQ : ∀ M≥M₀,0<Q M)
    (hr : ∀ M≥M₀,r M<Q M)
    (he : Tendsto e atTop (𝓝 0))
    (hcut : ∀ M≥M₀,∀ η>0,∀ᶠ n in atTop,|F n-c M (n%Q M)|≤e M+η)
    (hL : ∀ M≥M₀,|L-c M (r M)|≤e M) (η:ℝ) (hη:0<η) :
    ∃ M j:ℕ,0<Q M ∧ j<Q M ∧
      ∀ᶠ n in atTop,n%Q M=j → |F n-L|<η := by
  obtain ⟨M,hm,he'⟩ := ((eventually_ge_atTop M₀).and
    (he.eventually_lt_const (show 0<η/4 by positivity))).exists
  refine ⟨M,r M,hQ M hm,hr M hm,?_⟩
  filter_upwards [hcut M hm (η/4) (by positivity)] with n hn
  intro hres
  rw [hres] at hn
  have htri := abs_sub_le (F n) (c M (r M)) L
  rw [abs_sub_comm (c M (r M)) L] at htri
  have h := hL M hm
  linarith

#print axioms shadowing_of_periodic_approx
#print axioms recurrent_residue_of_periodic_approx
end QuarticProfiniteTransfer

