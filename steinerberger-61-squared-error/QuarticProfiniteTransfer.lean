/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace QuarticProfiniteTransfer

/-- Positive integer progressions escape to infinity, including the last
residue Q−1. -/
theorem progression_tendsto (Q j : ℕ) (hQ : 0<Q) :
    Tendsto (fun k : ℕ=>Q*k+j) atTop atTop := by
  apply tendsto_atTop_mono (fun k=>?_ ) tendsto_id
  change k≤Q*k+j
  exact (Nat.le_mul_of_pos_left k hQ).trans (Nat.le_add_right _ _)

/-- A uniformly small eventual approximation transfers a finite-cutoff
subsequence limit to within the cutoff error of any hypothetical full
limit. No compactness or attainment of a BL supremum is assumed. -/
theorem cutoff_subsequence_limit_close
    (F G : ℕ→ℝ) (p : ℕ→ℕ) (L c ε : ℝ)
    (hF : Tendsto F atTop (𝓝 L)) (hp : Tendsto p atTop atTop)
    (hG : Tendsto (G∘p) atTop (𝓝 c))
    (hcut : ∀ᶠ n in atTop, |F n-G n|≤ε) :
    |L-c|≤ε := by
  have h := ((hF.comp hp).sub hG).abs
  apply le_of_tendsto h
  exact hp.eventually hcut

/-- If arbitrarily accurate finite cutoffs each exhibit two subsequential
limits separated by one fixed positive gap, the full sequence cannot
converge to a finite real limit. -/
theorem no_limit_of_cutoff_subsequence_gap
    (F : ℕ→ℝ) (G : ℕ→ℕ→ℝ) (ε : ℕ→ℝ) (δ : ℝ)
    (hδ : 0<δ) (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ M in atTop, ∀ᶠ n in atTop, |F n-G M n|≤ε M)
    (hgap : ∀ᶠ M in atTop, ∃ p q : ℕ→ℕ, ∃ c d : ℝ,
      Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (G M∘p) atTop (𝓝 c) ∧ Tendsto (G M∘q) atTop (𝓝 d) ∧
      δ≤c-d) :
    ¬∃ L : ℝ,Tendsto F atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  obtain ⟨M,hMε,hMcut,hMgap⟩ := ((hε.eventually_lt_const (by linarith : (0:ℝ)<δ/2)).and (hcut.and hgap)).exists
  obtain ⟨p,q,c,d,hp,hq,hc,hd,hcd⟩ := hMgap
  have hc' := cutoff_subsequence_limit_close F (G M) p L c (ε M) hL hp hc hMcut
  have hd' := cutoff_subsequence_limit_close F (G M) q L d (ε M) hL hq hd hMcut
  have h1 := (abs_le.mp hc').1
  have h2 := (abs_le.mp hd').2
  linarith

/-- Residue 0 versus residue Q−1 of each finite prefix, with a uniform
positive separation and vanishing approximation error, are enough for
the original all-frequency no-limit conclusion. Q may depend on M and
need not be nested. -/
theorem no_limit_of_progression_cutoff_gap
    (F : ℕ→ℝ) (G : ℕ→ℕ→ℝ) (ε c d : ℕ→ℝ) (Q : ℕ→ℕ) (δ : ℝ)
    (hδ : 0<δ) (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ M in atTop, ∀ᶠ n in atTop, |F n-G M n|≤ε M)
    (hQ : ∀ᶠ M in atTop, 0<Q M)
    (hc : ∀ᶠ M in atTop, Tendsto (fun k=>G M (Q M*k)) atTop (𝓝 (c M)))
    (hd : ∀ᶠ M in atTop, Tendsto (fun k=>G M (Q M*k+(Q M-1))) atTop (𝓝 (d M)))
    (hgap : ∀ᶠ M in atTop, δ≤c M-d M) :
    ¬∃ L : ℝ,Tendsto F atTop (𝓝 L) := by
  apply no_limit_of_cutoff_subsequence_gap F G ε δ hδ hε hcut
  filter_upwards [hQ,hc,hd,hgap] with M hQM hcM hdM hgapM
  refine ⟨fun k=>Q M*k,fun k=>Q M*k+(Q M-1),c M,d M,?_,progression_tendsto _ _ hQM,hcM,hdM,hgapM⟩
  simpa only [add_zero] using progression_tendsto (Q M) 0 hQM

/-- Stronger quantitative statement: one fixed finite cutoff selects two
integer progressions along which the full sequence is eventually separated
by at least half the finite-limit gap. This makes oscillation visible
without selecting a new progression at every n. -/
theorem fixed_progression_gap_of_cutoff
    (F : ℕ→ℝ) (G : ℕ→ℕ→ℝ) (ε c d : ℕ→ℝ) (Q : ℕ→ℕ) (δ : ℝ)
    (hδ : 0<δ) (hε : Tendsto ε atTop (𝓝 0))
    (hcut : ∀ᶠ M in atTop, ∀ᶠ n in atTop, |F n-G M n|≤ε M)
    (hQ : ∀ᶠ M in atTop, 0<Q M)
    (hc : ∀ᶠ M in atTop, Tendsto (fun k=>G M (Q M*k)) atTop (𝓝 (c M)))
    (hd : ∀ᶠ M in atTop, Tendsto (fun k=>G M (Q M*k+(Q M-1))) atTop (𝓝 (d M)))
    (hgap : ∀ᶠ M in atTop, δ≤c M-d M) :
    ∃ M, 0<Q M ∧ ∀ᶠ k in atTop, δ/2≤F (Q M*k)-F (Q M*k+(Q M-1)) := by
  obtain ⟨M,hMε,hMcut,hMQ,hMc,hMd,hMgap⟩ :=
    ((hε.eventually_lt_const (by linarith : (0:ℝ)<δ/8)).and
      (hcut.and (hQ.and (hc.and (hd.and hgap))))).exists
  refine ⟨M,hMQ,?_⟩
  have hp : Tendsto (fun k : ℕ=>Q M*k) atTop atTop := by
    simpa only [add_zero] using progression_tendsto (Q M) 0 hMQ
  have hq := progression_tendsto (Q M) (Q M-1) hMQ
  have hC := (Metric.tendsto_nhds.1 hMc) (δ/8) (by positivity)
  have hD := (Metric.tendsto_nhds.1 hMd) (δ/8) (by positivity)
  filter_upwards [hp.eventually hMcut,hq.eventually hMcut,hC,hD] with k hk hk' hc hd
  simp only [Real.dist_eq] at hc hd
  have h1 := (abs_le.mp hk).1
  have h2 := (abs_le.mp hk').2
  have h3 := (abs_lt.mp hc).1
  have h4 := (abs_lt.mp hd).2
  linarith

#print axioms progression_tendsto
#print axioms cutoff_subsequence_limit_close
#print axioms no_limit_of_progression_cutoff_gap
#print axioms fixed_progression_gap_of_cutoff
end QuarticProfiniteTransfer
