/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

def meanSequence (f : ℕ→ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i∈range n, f i

/-- Unconditional Cesàro averaging of one periodic residue array. -/
theorem periodic_mean_tendsto (Q : ℕ) (hQ : 0<Q) (c : ℕ→ℝ) :
    Tendsto (meanSequence (fun n=>c (n%Q))) atTop (𝓝 (meanSequence c Q)) := by
  let μ := meanSequence c Q
  let g := fun n : ℕ => c (n%Q)-μ
  have hg : ∀ k i, g (Q*k+i)=g i := by
    intro k i
    simp only [g, Nat.mul_add_mod]
  have hQ' : (Q:ℝ)≠0 := by exact_mod_cast hQ.ne'
  have hblock : ∑ i∈range Q,g i=0 := by
    unfold g
    rw [sum_sub_distrib]
    have he : (∑ i∈range Q, c (i%Q))=∑ i∈range Q,c i := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [he, sum_const, card_range, nsmul_eq_mul]
    unfold μ meanSequence
    field_simp
    ring
  have hmul : ∀ k, ∑ i∈range (Q*k),g i=0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simpa only [hg] using hblock
  let B := ∑ i∈range Q, |g i|
  have hsum (n : ℕ) : |∑ i∈range n,g i|≤B := by
    have he : (∑ i∈range n,g i)=∑ i∈range (n%Q),g i := by
      conv_lhs => rw [← Nat.div_add_mod n Q]
      rw [sum_range_add, hmul, zero_add]
      apply sum_congr rfl
      intro i _
      exact hg _ _
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    unfold B
    apply sum_le_sum_of_subset_of_nonneg
    · exact range_mono (Nat.mod_lt _ hQ).le
    · intro i _ _
      exact abs_nonneg _
  have hmean : Tendsto (meanSequence g) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹*B) atTop (𝓝 0) := by
      simpa only [zero_mul] using hinv.mul_const B
    have habs : Tendsto (fun n=>|meanSequence g n|) atTop (𝓝 0) := by
      apply squeeze_zero (fun _=>abs_nonneg _) _ hb
      intro n
      unfold meanSequence
      rw [abs_mul, abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hsum n) (by positivity)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp habs ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hn
  have h : Tendsto (fun n=>meanSequence g n+μ) atTop (𝓝 μ) := by
    simpa only [zero_add] using hmean.add_const μ
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold meanSequence g
  rw [sum_sub_distrib, sum_const, card_range,nsmul_eq_mul]
  field_simp
  ring

/-- Finite-residue progression convergence implies an eventual pointwise
periodic approximation of the original sequence, at its exact cutoff error
plus arbitrary positive slack. -/
theorem eventual_periodic_approx (F G : ℕ→ℝ) (Q : ℕ) (c : ℕ→ℝ)
    (ε η : ℝ) (hQ : 0<Q) (hη : 0<η)
    (hcut : ∀ᶠ n in atTop, |F n-G n|≤ε)
    (hlim : ∀ j<Q,Tendsto (fun k=>G (Q*k+j)) atTop (𝓝 (c j))) :
    ∀ᶠ n in atTop, |F n-c (n%Q)|≤ε+η := by
  have hE : ∀ᶠ k in atTop, ∀ j∈range Q, |G (Q*k+j)-c j|<η := by
    apply (eventually_all_finset (range Q)).2
    intro j hj
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (hlim j (mem_range.mp hj))) η hη
  have hdiv : Tendsto (fun n:ℕ=>n/Q) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (N*Q)] with n hn
    exact (Nat.le_div_iff_mul_le hQ).mpr hn
  filter_upwards [hcut,hdiv.eventually hE] with n hn hN
  have he := hN (n%Q) (mem_range.mpr (Nat.mod_lt _ hQ))
  rw [Nat.div_add_mod] at he
  exact (abs_sub_le (F n) (G n) (c (n%Q))).trans (add_le_add hn he.le)

/-- Eventual pointwise approximation with arbitrary small slack is
preserved by Cesàro averaging, up to arbitrary small slack. -/
theorem mean_eventual_approx (F P : ℕ→ℝ) (ε : ℝ)
    (h : ∀ η>0,∀ᶠ n in atTop, |F n-P n|≤ε+η) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n in atTop, |meanSequence F n-meanSequence P n|≤ε+η := by
  let R := fun n=>max 0 (|F n-P n|-ε)
  have hr : Tendsto R atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro z hz
    filter_upwards [h (z/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    change max 0 (|F n-P n|-ε)<z
    exact max_lt_iff.mpr ⟨hz,by linarith⟩
  have hm : Tendsto (meanSequence R) atTop (𝓝 0) := hr.cesaro
  filter_upwards [hm.eventually_lt_const hη,eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hpoint (i : ℕ) : |F i-P i|≤ε+R i := by
    have := le_max_right 0 (|F i-P i|-ε)
    change |F i-P i|-ε≤R i at this
    linarith
  have hs : |∑ i∈range n,(F i-P i)|≤(n:ℝ)*ε+∑ i∈range n,R i := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i∈range n,(ε+R i) := sum_le_sum fun i _=>hpoint i
      _ = _ := by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hnonneg : 0≤(n:ℝ)⁻¹ := by positivity
  have ht := mul_le_mul_of_nonneg_left hs hnonneg
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul] at ht
  unfold meanSequence at *
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg hnonneg]
  linarith

#print axioms periodic_mean_tendsto
#print axioms eventual_periodic_approx
#print axioms mean_eventual_approx
end QuarticProfiniteTransfer
