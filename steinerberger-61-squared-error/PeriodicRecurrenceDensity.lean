/- SPDX-License-Identifier: MIT -/
import GenericProfiniteShadowing
set_option warningAsError true
noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace QuarticProfiniteTransfer

theorem meanSequence_mono {F G : ℕ → ℝ} (h : ∀ n, F n ≤ G n) (n : ℕ) :
    meanSequence F n ≤ meanSequence G n := by
  unfold meanSequence
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem meanSequence_const_add (F : ℕ → ℝ) (a : ℝ) :
    ∀ n : ℕ, 0 < n → meanSequence (fun i=>F i+a) n = meanSequence F n+a := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold meanSequence
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Eventual visits along a single congruence class give an explicit
positive lower bound on the eventual empirical frequency of a neighborhood. -/
theorem recurrence_positive_frequency (F : ℕ → ℝ) (L η : ℝ) (Q j : ℕ)
    (hQ : 0 < Q) (hj : j < Q)
    (h : ∀ᶠ n in atTop, n % Q = j → |F n-L|<η) :
    ∀ᶠ n in atTop, (2*(Q:ℝ))⁻¹ ≤ meanSequence
      (fun i=>if |F i-L|<η then (1:ℝ) else 0) n := by
  let A (i : ℕ) := if |F i-L|<η then (1:ℝ) else 0
  let c (i : ℕ) := if i=j then (1:ℝ) else 0
  let B (i : ℕ) := c (i%Q)
  let D (i : ℕ) := min (A i) (B i)
  have hDb : ∀ᶠ n in atTop, D n=B n := by
    filter_upwards [h] with n hn
    by_cases he : n%Q=j
    · simp [D,A,B,c,he,hn he]
    · simp only [D,B,c,if_neg he]
      apply min_eq_right
      unfold A
      split <;> norm_num
  have hmean : Tendsto (meanSequence B) atTop (𝓝 (meanSequence c Q)) :=
    periodic_mean_tendsto Q hQ c
  have hsum : meanSequence c Q=(Q:ℝ)⁻¹ := by
    unfold meanSequence c
    have he : ∑ i∈range Q, (if i=j then (1:ℝ) else 0)=1 := by
      rw [Finset.sum_ite_eq']
      simp [mem_range.mpr hj]
    rw [he,mul_one]
  rw [hsum] at hmean
  have hDdiff : ∀ ε>0, ∀ᶠ n in atTop, |D n-B n|≤0+ε := by
    intro ε hε
    filter_upwards [hDb] with n hn
    rw [hn,sub_self,abs_zero,zero_add]
    exact hε.le
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have he : 0 < (Q:ℝ)⁻¹/4 := by positivity
  filter_upwards [mean_eventual_approx D B 0 hDdiff _ he,
     (Metric.tendsto_nhds.mp hmean) _ he] with n hn hb
  have hd := (abs_le.mp hn).1
  rw [Real.dist_eq] at hb
  have hbc := (abs_lt.mp hb).1
  have hDA := meanSequence_mono (F:=D) (G:=A) (fun i=>min_le_left _ _) n
  have hconst : (2*(Q:ℝ))⁻¹=(Q:ℝ)⁻¹/2 := by field_simp
  rw [hconst]
  change _ ≤ meanSequence A n
  linarith

#print axioms recurrence_positive_frequency
end QuarticProfiniteTransfer
