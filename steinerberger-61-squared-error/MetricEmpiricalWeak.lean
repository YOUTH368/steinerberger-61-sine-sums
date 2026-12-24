/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Sequences
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology ENNReal BigOperators
namespace MetricEmpiricalWeak
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The law of the first N observations, counting multiplicity. -/
def empiricalProbability (F : ℕ → X) (N : ℕ) : ProbabilityMeasure X :=
  if h : N=0 then ⟨Measure.dirac (F 0), Measure.dirac.isProbabilityMeasure⟩
  else ⟨(N:ℝ≥0∞)⁻¹ • ∑ k ∈ range N, Measure.dirac (F k), by
    constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), sum_const, card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top N)⟩

omit [MetricSpace X] [BorelSpace X] in
theorem empiricalProbability_coe (F : ℕ → X) {N : ℕ} (hN : N≠0) :
    (empiricalProbability F N : Measure X) =
      (N:ℝ≥0∞)⁻¹ • ∑ k ∈ range N, Measure.dirac (F k) := by
  simp [empiricalProbability,hN]

theorem empiricalProbability_integral (F : ℕ→X) (f : X→ℝ) {N:ℕ} (hN:N≠0) :
    (∫ x,f x ∂(empiricalProbability F N : Measure X)) =
      (N:ℝ)⁻¹ * ∑ k∈Finset.range N, f (F k) := by
  rw [empiricalProbability_coe F hN,integral_smul_measure]
  rw [integral_finsetSum_measure (fun k _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_inv, smul_eq_mul, integral_dirac]

omit [MetricSpace X] [BorelSpace X] in
theorem empiricalProbability_support (F : ℕ→X) (K : Set X)
    (hK : MeasurableSet K) (hF : ∀ k, F k ∈ K) {N:ℕ} (hN:N≠0) :
    empiricalProbability F N Kᶜ=0 := by
  apply ENNReal.coe_injective
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero,
    empiricalProbability_coe F hN,Measure.smul_apply,Measure.finsetSum_apply]
  have hzero : ∀ k, Measure.dirac (F k) Kᶜ=0 := by
    intro k
    rw [Measure.dirac_apply' _ hK.compl]
    simp [hF k]
  simp [hzero]

/-- Compactly supported metric empirical laws converge weakly whenever
all bounded Lipschitz empirical means converge. -/
theorem empirical_weak_of_lipschitz_cesaro [SecondCountableTopology X]
    (F : ℕ→X) (K : Set X) (hK : IsCompact K) (hF : ∀ k, F k∈K)
    (h : ∀ f : X→ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y)≤C) →
      (∃ L,LipschitzWith L f) → ∃ A : ℝ,
      Tendsto (fun N : ℕ => (N:ℝ)⁻¹*∑ k∈Finset.range N,f (F k)) atTop (𝓝 A)) :
    ∃ μ : ProbabilityMeasure X, μ Kᶜ=0 ∧
      Tendsto (empiricalProbability F) atTop (𝓝 μ) := by
  let S : Set (ProbabilityMeasure X) := {ν | ν Kᶜ = 0}
  have hc : IsCompact S := by
    have hc' := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal)) (K := fun _ : ℕ => K)
      tendsto_const_nhds (fun _ => hK) (Or.inr monotone_const)
    simpa [S] using hc'
  have hm : ∀ᶠ n in atTop, empiricalProbability F n ∈ S := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact empiricalProbability_support F K hK.isClosed.measurableSet hF (by omega)
  obtain ⟨μ, hμ, φ, hφ, hlim⟩ := hc.tendsto_subseq' hm.frequently
  refine ⟨μ, hμ, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  obtain ⟨A,hA⟩ := h f hb hl
  have hA' : Tendsto (fun N=>∫ x,f x ∂(empiricalProbability F N : Measure X)) atTop (𝓝 A) := by
    apply hA.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (empiricalProbability_integral F f (by omega)).symm
  have hAlong := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hlim) f hb hl
  have he := tendsto_nhds_unique (hA'.comp hφ.tendsto_atTop) hAlong
  rw [he] at hA'
  exact hA'

#print axioms empiricalProbability_integral
#print axioms empiricalProbability_support
#print axioms empirical_weak_of_lipschitz_cesaro
end MetricEmpiricalWeak
