/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace SharpGrouping
/-- The cutoff-free prefix estimate passes to the limit when Q tends to
F and V tends to W. This strictly avoids artificial 1/M loss. -/
theorem sharpUniformPrefixLimit {Q V : ℕ→ℝ} {F W B : ℝ}
    (hQ : Tendsto Q atTop (𝓝 F)) (hV : Tendsto V atTop (𝓝 W))
    (hB : ∀ M, |Q M-V M|≤B) : |F-W|≤B := by
  exact le_of_tendsto ((hQ.sub hV).abs) (Eventually.of_forall hB)

theorem sharpUniformPrefixDensityLimit {Q : ℕ→ℝ} {F P : ℝ}
    (hQ : ∀ M, |F-Q M|≤P/(2*(M:ℝ)+1)) : Tendsto Q atTop (𝓝 F) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (P/ε)
  refine ⟨N,fun M hNM=>?_⟩
  have hnR : (N:ℝ)≤M := by exact_mod_cast hNM
  have hm0 : 0<(2*(M:ℝ)+1) := by positivity
  have hpε : P<ε*(2*(M:ℝ)+1) := by
    have h := (div_lt_iff₀ hε).mp hN
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) M),mul_nonneg hε.le (sub_nonneg.mpr hnR)]
  rw [Real.dist_eq,abs_sub_comm]
  exact (hQ M).trans_lt ((div_lt_iff₀ hm0).2 hpε)

#print axioms sharpUniformPrefixLimit
#print axioms sharpUniformPrefixDensityLimit
end SharpGrouping
