/- SPDX-License-Identifier: MIT -/
import EmpiricalWeakCompact
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EmpiricalWeakCompact

/-- The probability law assigning mass 1/N to each of the first N values
(counting multiplicity). At N=0 choose the point mass at F(0); this has no
effect on asymptotic limits. -/
def empiricalProbability (F : ℕ → ℝ) (N : ℕ) : ProbabilityMeasure ℝ :=
  if h : N=0 then ⟨Measure.dirac (F 0), Measure.dirac.isProbabilityMeasure⟩
  else ⟨(N:ℝ≥0∞)⁻¹ • ∑ k ∈ range N, Measure.dirac (F k), by
    constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), sum_const, card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top N)⟩

theorem empiricalProbability_coe (F : ℕ → ℝ) {N : ℕ} (hN : N≠0) :
    (empiricalProbability F N : Measure ℝ) =
      (N:ℝ≥0∞)⁻¹ • ∑ k ∈ range N, Measure.dirac (F k) := by
  simp [empiricalProbability,hN]

theorem empiricalProbability_integral (F : ℕ→ℝ) (f : ℝ→ℝ) {N:ℕ} (hN:N≠0) :
    (∫ x,f x ∂(empiricalProbability F N : Measure ℝ)) =
      (N:ℝ)⁻¹ * ∑ k∈Finset.range N, f (F k) := by
  rw [empiricalProbability_coe F hN,integral_smul_measure]
  rw [integral_finsetSum_measure (fun k _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, smul_eq_mul, integral_dirac]

theorem empiricalProbability_support (F : ℕ→ℝ) (a b : ℝ)
    (hF : ∀ k, F k ∈ Icc a b) {N:ℕ} (hN:N≠0) :
    empiricalProbability F N (Icc a b)ᶜ=0 := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero,
    empiricalProbability_coe F hN,Measure.smul_apply,Measure.finsetSum_apply]
  have hzero : ∀ k, Measure.dirac (F k) (Icc a b)ᶜ=0 := by
    intro k
    rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
    simp [hF k]
  simp [hzero]

/-- Existence of a genuine weak limit of the empirical probability laws
from common boundedness of F and Cesàro convergence for every real
bounded Lipschitz test. The final probability law is supported on the
same interval. -/
theorem empiricalProbability_weak_limit_of_cesaro (F : ℕ→ℝ) (a b : ℝ)
    (hF : ∀ k, F k∈Icc a b)
    (h : ∀ f : ℝ→ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y)≤C) →
      (∃ L,LipschitzWith L f) → ∃ A : ℝ,
      Tendsto (fun N : ℕ => (N:ℝ)⁻¹*∑ k∈Finset.range N,f (F k)) atTop (𝓝 A)) :
    ∃ μ : ProbabilityMeasure ℝ, μ (Icc a b)ᶜ=0 ∧
      Tendsto (empiricalProbability F) atTop (𝓝 μ) := by
  apply exists_probability_limit_of_lipschitz_tests a b (empiricalProbability F)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact empiricalProbability_support F a b hF (by omega)
  · intro f hb hl
    obtain ⟨A,hA⟩ := h f hb hl
    refine ⟨A,hA.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (empiricalProbability_integral F f (by omega)).symm

#print axioms empiricalProbability_integral
#print axioms empiricalProbability_support
#print axioms empiricalProbability_weak_limit_of_cesaro
end EmpiricalWeakCompact
