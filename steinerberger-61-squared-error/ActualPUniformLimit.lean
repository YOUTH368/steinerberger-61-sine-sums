/- SPDX-License-Identifier: MIT -/
import ActualPDensityTransfer
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory
open scoped Topology
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier Stein61AlmostEverywhere

/-- Uniform-in-n truncation permits exchange of two consecutive limits. -/
theorem uniform_prefix_limit {F : ℕ→ℝ} {P : ℕ→ℕ→ℝ} {L : ℕ→ℝ} {z C : ℝ}
    (hF : ∀ n≥2, ∀ M, |F n-P M n|≤C/(2*(M:ℝ)+1))
    (hP : ∀ M, Tendsto (P M) atTop (𝓝 (L M)))
    (hL : Tendsto L atTop (𝓝 z)) : Tendsto F atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨M₀,hM₀⟩ := hL (ε/3) (by positivity)
  obtain ⟨M₁,hM₁⟩ := exists_nat_gt (3*|C|/ε)
  let M := max M₀ M₁
  have hMge : M₀ ≤ M := le_max_left _ _
  have hMgt : 3*|C|/ε < (M:ℝ) := hM₁.trans_le (by exact_mod_cast le_max_right M₀ M₁)
  have hd : C/(2*(M:ℝ)+1)<ε/3 := by
    apply (div_lt_iff₀ (by positivity)).2
    have h := (div_lt_iff₀ hε).mp hMgt
    have hMC : 0≤(M:ℝ) := Nat.cast_nonneg _
    nlinarith [le_abs_self C, mul_nonneg hMC hε.le]
  have hP' := hP M
  rw [Metric.tendsto_atTop] at hP'
  obtain ⟨N,hN⟩ := hP' (ε/3) (by positivity)
  refine ⟨max N 2,?_⟩
  intro n hn
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hn2 : 2≤n := (le_max_right _ _).trans hn
  have h1 := (hF n hn2 M).trans_lt hd
  have h2 := hN n hnN
  have h3 := hM₀ M hMge
  rw [Real.dist_eq] at h2 h3 ⊢
  calc
    _ = |(F n-P M n)+(P M n-L M)+(L M-z)| := by ring_nf
    _ ≤ |F n-P M n|+|P M n-L M|+|L M-z| := (abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)
    _ < ε := by linarith

theorem actual_density_limit_of_prefix_limits (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀x, |ψ x|≤G)
    {L : ℕ→ℝ} {z : ℝ}
    (hP : ∀ M, Tendsto (fun n : ℕ =>
      (n:ℝ)*(∫ x,ψ x*|centeredErrorPrefix n M x|^p ∂unitLebesgue)) atTop (𝓝 (L M)))
    (hL : Tendsto L atTop (𝓝 z)) :
    Tendsto (fun n : ℕ =>
      (n:ℝ)*(∫ x,ψ x*|centeredSine n x-rateLimit x|^p ∂unitLebesgue)) atTop (𝓝 z) := by
  apply uniform_prefix_limit (C:=G*p*actualLpUniformConst p*(3*actualLpUniformConst p)^(p-1)) ?_ hP hL
  intro n hn M
  exact actual_density_prefix_uniform_n n M hn p hp ψ hψ G hG hb

#print axioms uniform_prefix_limit
#print axioms actual_density_limit_of_prefix_limits
end SineSquareTail
