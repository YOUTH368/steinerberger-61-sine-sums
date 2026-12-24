/- SPDX-License-Identifier: MIT -/
import MetricEmpiricalWeak
import ActualQuarticEmpiricalWeak
import QuarticActualJointCesaro
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace SineResonance
open SineSquareTail SineMovingRing SingleModeSuperquadratic QuarticProfiniteTransfer

abbrev QuarticJointSpace := Bool × Bool → ℝ
def quarticJointSequence (n : ℕ) : QuarticJointSpace :=
  fun i => quarticJointActual i n

theorem jointSpace_dist_le_sum (x y : QuarticJointSpace) :
    dist x y ≤ ∑ i,|x i-y i| := by
  apply (dist_pi_le_iff (Finset.sum_nonneg (fun _ _=>abs_nonneg _))).2
  intro i
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f:=fun j=>|x j-y j|) (fun _ _=>abs_nonneg _) (mem_univ i)

theorem quarticJointCoordinate_bounded (i : Bool × Bool) :
    ∃ A B : ℝ, ∀ n, quarticJointActual i n ∈ Icc A B := by
  rcases i with ⟨b,s⟩
  cases b
  · exact EmpiricalWeakCompact.common_interval_of_eventual_bounds _ _ _
      (actualQuartic_raw_eventual_finite_bounds s 0 1 (by norm_num))
  · exact EmpiricalWeakCompact.common_interval_of_eventual_bounds _ _ _
      (actualQuartic_normalized_eventual_finite_bounds s (max normalizedQuarticCutoff.M₀ 1)
        le_rfl 1 (by norm_num))

/-- Genuine weak convergence of the joint empirical frequency law in R^4,
not just separate scalar marginal limits. -/
theorem actualQuartic_joint_empirical_weak_limit :
    ∃ μ : ProbabilityMeasure QuarticJointSpace,
      Tendsto (MetricEmpiricalWeak.empiricalProbability quarticJointSequence) atTop (𝓝 μ) := by
  choose A B hAB using quarticJointCoordinate_bounded
  let C := Set.pi Set.univ (fun i => Icc (A i) (B i))
  have hC : IsCompact C := isCompact_univ_pi (fun i=>isCompact_Icc)
  have hn : ∀ n, quarticJointSequence n ∈ C := by
    intro n i _
    exact hAB i n
  obtain ⟨μ,_,hμ⟩ := MetricEmpiricalWeak.empirical_weak_of_lipschitz_cesaro
    quarticJointSequence C hC hn (by
      intro f _ hf
      obtain ⟨L,hL⟩ := hf
      obtain ⟨V,hV,_⟩ := actualQuartic_joint_cesaro_tests f L L.coe_nonneg (by
        intro x y
        calc
          |f x-f y| ≤ (L:ℝ)*dist x y := by
            simpa only [Real.dist_eq] using hL.dist_le_mul x y
          _ ≤ (L:ℝ)*∑ i,|x i-y i| :=
            mul_le_mul_of_nonneg_left (jointSpace_dist_le_sum x y) L.coe_nonneg)
      exact ⟨V,hV⟩)
  exact ⟨μ,hμ⟩

#print axioms jointSpace_dist_le_sum
#print axioms quarticJointCoordinate_bounded
#print axioms actualQuartic_joint_empirical_weak_limit
end SineResonance
