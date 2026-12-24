/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences
set_option warningAsError true
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace EmpiricalWeakCompact

/-- A sequence of real probability measures eventually supported in a fixed
compact interval, whose integrals of all bounded Lipschitz tests have
finite limits, converges weakly to a genuine probability measure supported
in that interval. No identification with Haar pushforward is asserted. -/
theorem exists_probability_limit_of_lipschitz_tests
    (a b : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (hsupp : ∀ᶠ n in atTop, μs n (Icc a b)ᶜ = 0)
    (h : ∀ f : ℝ → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) →
      (∃ L, LipschitzWith L f) → ∃ A : ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μs n : Measure ℝ)) atTop (𝓝 A)) :
    ∃ μ : ProbabilityMeasure ℝ, μ (Icc a b)ᶜ = 0 ∧
      Tendsto μs atTop (𝓝 μ) := by
  let S : Set (ProbabilityMeasure ℝ) := {ν | ν (Icc a b)ᶜ = 0}
  have hc : IsCompact S := by
    have hc' := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal)) (K := fun _ : ℕ => Icc a b)
      tendsto_const_nhds (fun _ => isCompact_Icc) (Or.inr monotone_const)
    simpa [S] using hc'
  have hm : ∀ᶠ n in atTop, μs n ∈ S := hsupp
  obtain ⟨μ, hμ, φ, hφ, hlim⟩ := hc.tendsto_subseq' hm.frequently
  refine ⟨μ, hμ, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  obtain ⟨A, hA⟩ := h f hb hl
  have hAlong := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hlim) f hb hl
  have he := tendsto_nhds_unique (hA.comp hφ.tendsto_atTop) hAlong
  rw [he] at hA
  exact hA

/-- The same limit can be expressed explicitly by bounded continuous tests,
not only by Lipschitz tests. -/
theorem exists_probability_limit_of_continuous_tests
    (a b : ℝ) (μs : ℕ → ProbabilityMeasure ℝ)
    (hsupp : ∀ᶠ n in atTop, μs n (Icc a b)ᶜ = 0)
    (h : ∀ f : ℝ → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) →
      (∃ L, LipschitzWith L f) → ∃ A : ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μs n : Measure ℝ)) atTop (𝓝 A)) :
    ∃ μ : ProbabilityMeasure ℝ, μ (Icc a b)ᶜ = 0 ∧
      ∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ x, f x ∂(μs n : Measure ℝ))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  obtain ⟨μ, hs, ht⟩ := exists_probability_limit_of_lipschitz_tests a b μs hsupp h
  exact ⟨μ, hs, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht⟩

#print axioms exists_probability_limit_of_lipschitz_tests
#print axioms exists_probability_limit_of_continuous_tests
end EmpiricalWeakCompact
