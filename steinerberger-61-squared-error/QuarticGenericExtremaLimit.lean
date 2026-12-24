/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology
namespace QuarticProfiniteTransfer

/-- A single finite residue grid controls the eventual range of a sequence:
each residue limit lies in [a,b] and a uniform approximation costs ε.
The arbitrary positive η is the finite progression convergence slack. -/
theorem eventually_between_residue_bounds
    (F G : ℕ→ℝ) (Q : ℕ) (c : ℕ→ℝ) (a b ε η : ℝ)
    (hQ : 0<Q) (hη : 0<η)
    (hcut : ∀ᶠ n in atTop, |F n-G n|≤ε)
    (hlim : ∀ j<Q,Tendsto (fun k=>G (Q*k+j)) atTop (𝓝 (c j)))
    (hvals : ∀j<Q,a≤c j ∧ c j≤b) :
    ∀ᶠ n in atTop, a-ε-η≤F n ∧ F n≤b+ε+η := by
  have hE : ∀ᶠ k in atTop, ∀ j∈range Q, |G (Q*k+j)-c j|<η := by
    apply (eventually_all_finset (range Q)).2
    intro j hj
    have h := (Metric.tendsto_nhds.mp (hlim j (mem_range.mp hj))) η hη
    simpa only [Real.dist_eq] using h
  have hdiv : Tendsto (fun n:ℕ=>n/Q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (N*Q)] with n hn
    exact (Nat.le_div_iff_mul_le hQ).mpr hn
  filter_upwards [hcut,hdiv.eventually hE] with n hn hN
  have h := hN (n%Q) (mem_range.mpr (Nat.mod_lt _ hQ))
  have he : Q*(n/Q)+n%Q=n := by rw [add_comm,Nat.mod_add_div]
  rw [he] at h
  obtain ⟨hA,hB⟩ := hvals (n%Q) (Nat.mod_lt _ hQ)
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  obtain ⟨hl',hu'⟩ := abs_lt.mp h
  constructor <;> linarith

/-- Once the eventual range is arbitrarily close to two attained
subsequential limits, they are exactly liminf and limsup. -/
theorem liminf_limsup_of_attained_bounds (F : ℕ→ℝ) (A B : ℝ)
    (hbound : ∀ η>0, ∀ᶠ n in atTop, A-η≤F n ∧ F n≤B+η)
    (hA : ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧ Tendsto (fun k=>F (p k)) atTop (𝓝 A))
    (hB : ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧ Tendsto (fun k=>F (p k)) atTop (𝓝 B)) :
    liminf F atTop=A ∧ limsup F atTop=B := by
  have hLo : IsBoundedUnder (· ≥ ·) atTop F := ⟨A-1,(hbound 1 (by norm_num)).mono fun _ h=>h.1⟩
  have hHi : IsBoundedUnder (· ≤ ·) atTop F := ⟨B+1,(hbound 1 (by norm_num)).mono fun _ h=>h.2⟩
  have h1 : A≤liminf F atTop := by
    apply (le_liminf_iff' hHi.isCoboundedUnder_ge hLo).2
    intro y hy
    have h := hbound (A-y) (sub_pos.mpr hy)
    exact h.mono fun n hn=>by linarith [hn.1]
  have h2 : limsup F atTop≤B := by
    apply (limsup_le_iff' hLo.isCoboundedUnder_le hHi).2
    intro y hy
    have h := hbound (y-B) (sub_pos.mpr hy)
    exact h.mono fun n hn=>by linarith [hn.2]
  obtain ⟨p,hp,hpA⟩ := hA
  obtain ⟨q,hq,hqB⟩ := hB
  have h3 : liminf F atTop≤A := by
    apply liminf_le_of_le hLo
    intro b hb
    exact ge_of_tendsto hpA (hp.eventually hb)
  have h4 : B≤limsup F atTop := by
    apply le_limsup_of_le hHi
    intro b hb
    exact le_of_tendsto hqB (hq.eventually hb)
  exact ⟨le_antisymm h3 h1,le_antisymm h2 h4⟩

/-- A family of eventual finite-grid envelopes, with explicit vanishing
uniform error, gives exact liminf and limsup when both endpoints are attained. -/
theorem liminf_limsup_of_grid_approx (F : ℕ→ℝ) (a b ε : ℕ→ℝ) (A B : ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ M, |a M-A|≤ε M ∧ |b M-B|≤ε M)
    (henv : ∀ M η, 0<η → ∀ᶠ n in atTop, a M-ε M-η≤F n ∧ F n≤b M+ε M+η)
    (hA : ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧ Tendsto (fun k=>F (p k)) atTop (𝓝 A))
    (hB : ∃ p:ℕ→ℕ,Tendsto p atTop atTop ∧ Tendsto (fun k=>F (p k)) atTop (𝓝 B)) :
    liminf F atTop=A ∧ limsup F atTop=B := by
  apply liminf_limsup_of_attained_bounds F A B _ hA hB
  intro η hη
  obtain ⟨M,hM⟩ := (hε.eventually_lt_const (show 0<η/4 by positivity)).exists
  obtain ⟨ha,hb⟩ := happrox M
  have h1 := (abs_le.mp ha).1
  have h2 := (abs_le.mp hb).2
  filter_upwards [henv M (η/2) (by positivity)] with n hn
  constructor <;> linarith [hn.1,hn.2]

#print axioms eventually_between_residue_bounds
#print axioms liminf_limsup_of_attained_bounds
#print axioms liminf_limsup_of_grid_approx
end QuarticProfiniteTransfer
