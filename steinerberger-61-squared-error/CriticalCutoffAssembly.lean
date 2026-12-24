/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace CriticalOriginalConstant

def pairTail (w : ℕ×ℕ→ℝ) (M : ℕ) (z : ℕ×ℕ) : ℝ :=
  if z.1<M ∧ z.2<M then 0 else w z

theorem pairTail_summable (w : ℕ×ℕ→ℝ) (hw : Summable w) (hw0 : ∀ z,0≤w z) (M : ℕ) :
    Summable (pairTail w M) := by
  apply hw.of_nonneg_of_le
  · intro z; unfold pairTail; split; exact le_rfl; exact hw0 z
  · intro z; unfold pairTail; split <;> simp_all

theorem pairTail_tendsto_zero (w : ℕ×ℕ→ℝ) (hw : Summable w) (hw0 : ∀ z,0≤w z) :
    Tendsto (fun M : ℕ => ∑' z, pairTail w M z) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ => ∑' z, pairTail w M z) atTop (𝓝 (∑' _ : ℕ×ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (bound:=w) hw
    · intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max z.1 z.2 + 1)] with M hM
      have h1 : z.1 < M := by omega
      have h2 : z.2 < M := by omega
      simp [pairTail,h1,h2]
    · apply Eventually.of_forall
      intro M z
      rw [Real.norm_eq_abs]
      unfold pairTail
      split
      · simpa using hw0 z
      · rw [abs_of_nonneg (hw0 z)]
  simpa using ht

theorem pairTail_nonneg (w : ℕ×ℕ→ℝ) (hw0 : ∀ z,0≤w z) (M : ℕ) :
    0≤∑' z,pairTail w M z :=
  tsum_nonneg fun z=>by unfold pairTail; split; exact le_rfl; exact hw0 z

/-- Uniform cutoff error from a fixed summable source majorant. -/
theorem pair_tail_bound (w f : ℕ×ℕ→ℝ) (hw : Summable w) (hw0 : ∀ z,0≤w z)
    (hf : ∀ z,|f z|≤w z) (M : ℕ) :
    |∑' z,pairTail f M z|≤∑' z,pairTail w M z := by
  have hs := pairTail_summable w hw hw0 M
  have hh (z : ℕ×ℕ) : ‖pairTail f M z‖≤pairTail w M z := by
    rw [Real.norm_eq_abs]
    unfold pairTail
    split <;> simp_all
  have hnorm := hs.of_nonneg_of_le (fun z=>norm_nonneg (pairTail f M z)) hh
  have h := (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hh hs)
  simpa only [Real.norm_eq_abs] using h

/-- If each truncation converges and cutoff errors are uniformly small, pass
to full limit. This is applied to both BL norms after the uniformly scaled
pair discrepancy tail estimate. -/
theorem tendsto_of_uniform_cutoff
    (F : ℕ→ℝ) (Fcut : ℕ→ℕ→ℝ) (K η : ℕ→ℝ) (k : ℝ)
    (hK : Tendsto K atTop (𝓝 k)) (hη : Tendsto η atTop (𝓝 0))
    (hF : ∀ M, Tendsto (Fcut M) atTop (𝓝 (K M)))
    (herr : ∀ M, ∀ᶠ n in atTop, |F n-Fcut M n|≤η M) :
    Tendsto F atTop (𝓝 k) := by
  rw [Metric.tendsto_nhds] at hK hη ⊢
  intro ε hε
  obtain ⟨M,hM,hMη⟩ := ((hK (ε/3) (by positivity)).and (hη (ε/3) (by positivity))).exists
  have h := (Metric.tendsto_nhds.1 (hF M)) (ε/3) (by positivity)
  filter_upwards [h,herr M] with n hn he
  simp only [Real.dist_eq] at hM hMη hn ⊢
  rw [sub_zero] at hMη
  have hA : |F n-Fcut M n|<ε/3 := he.trans_lt ((le_abs_self _).trans_lt hMη)
  calc
    |F n-k| = |(F n-Fcut M n)+(Fcut M n-K M)+(K M-k)| := by ring_nf
    _ ≤ |F n-Fcut M n|+|Fcut M n-K M|+|K M-k| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < ε := by linarith

#print axioms pairTail_tendsto_zero
#print axioms pair_tail_bound
#print axioms tendsto_of_uniform_cutoff
end CriticalOriginalConstant
