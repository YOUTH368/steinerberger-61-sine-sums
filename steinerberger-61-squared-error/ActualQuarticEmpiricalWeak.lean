/- SPDX-License-Identifier: MIT -/
import ActualEmpiricalWeakMeasure
import QuarticEmpiricalActual
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace EmpiricalWeakCompact

theorem common_interval_of_eventual_bounds (F : ℕ→ℝ) (a b : ℝ)
    (h : ∀ᶠ n in atTop, a≤F n ∧ F n≤b) : ∃ A B : ℝ, ∀ n, F n∈Icc A B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := |a|+|b|+∑ i∈Finset.range N,|F i|
  refine ⟨-C,C,fun n=>abs_le.mp ?_⟩
  by_cases hn:n<N
  · have hsum : |F n|≤∑ i∈Finset.range N,|F i| :=
      Finset.single_le_sum (f:=fun i=>|F i|) (fun _ _=>abs_nonneg _) (mem_range.mpr hn)
    dsimp [C]
    linarith [abs_nonneg a,abs_nonneg b]
  · obtain ⟨ha,hb⟩ := hN n (le_of_not_gt hn)
    have hs : 0≤∑ i∈Finset.range N,|F i| := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    apply abs_le.mpr
    dsimp [C]
    constructor <;> linarith [abs_nonneg a,abs_nonneg b,neg_abs_le a,le_abs_self b]

/-- Actual empirical probabilities of a bounded real scalar sequence have a
weak probability limit if all of its Lipschitz Cesàro means converge. -/
theorem empirical_weak_of_lipschitz_cesaro (F : ℕ→ℝ) (a b : ℝ)
    (hB : ∀ᶠ n in atTop,a≤F n ∧ F n≤b)
    (h : ∀ (f : ℝ→ℝ) (K:ℝ), 0≤K → (∀ x y, |f x-f y|≤K*|x-y|) →
      ∃ L:ℝ,Tendsto (fun N:ℕ=>(N:ℝ)⁻¹ * ∑ k∈Finset.range N,f (F k)) atTop (𝓝 L)) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (empiricalProbability F) atTop (𝓝 μ) := by
  obtain ⟨A,B,hAB⟩ := common_interval_of_eventual_bounds F a b hB
  obtain ⟨μ,_,hμ⟩ := empiricalProbability_weak_limit_of_cesaro F A B hAB (by
    intro f _ hl
    obtain ⟨K,hK⟩ := hl
    apply h f (K:ℝ) K.coe_nonneg
    intro x y
    simpa only [Real.dist_eq] using hK.dist_le_mul x y)
  exact ⟨μ,hμ⟩

#print axioms common_interval_of_eventual_bounds
#print axioms empirical_weak_of_lipschitz_cesaro
end EmpiricalWeakCompact

namespace SineSquareTail
open SineMovingRing SingleModeSuperquadratic SineResonance QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Both actual probability-normalized quartic BL discrepancy sequences have
genuine limiting empirical probability measures under weak convergence. -/
theorem actualQuartic_normalized_empirical_weak_limit (sum : Bool) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (empiricalProbability (actualQuarticNormalizedScaledMeasure sum)) atTop (𝓝 μ) := by
  apply empirical_weak_of_lipschitz_cesaro _ _ _
    (actualQuartic_normalized_eventual_finite_bounds sum (max normalizedQuarticCutoff.M₀ 1)
      le_rfl 1 (by norm_num))
  intro f K hK hLip
  obtain ⟨L,hL,_⟩ := actualQuartic_normalized_cesaro_tests sum f K hK hLip
  exact ⟨L,hL⟩

#print axioms actualQuartic_normalized_empirical_weak_limit
end SineSquareTail

namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer EmpiricalWeakCompact

/-- Both actual raw quartic BL discrepancy sequences have genuine limiting
empirical probability measures, despite raw pointwise oscillation. -/
theorem actualQuartic_raw_empirical_weak_limit (sum : Bool) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (empiricalProbability (actualQuarticRawScaledMeasure sum)) atTop (𝓝 μ) := by
  apply empirical_weak_of_lipschitz_cesaro _ _ _
    (actualQuartic_raw_eventual_finite_bounds sum 0 1 (by norm_num))
  intro f K hK hLip
  obtain ⟨L,hL,_⟩ := actualQuartic_raw_cesaro_tests sum f K hK hLip
  exact ⟨L,hL⟩

#print axioms actualQuartic_raw_empirical_weak_limit
end SineResonance
