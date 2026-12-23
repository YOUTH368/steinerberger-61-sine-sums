/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter Set
namespace SineSharpLower

/-- The favorable α^(2-p) term dominates the two competing losses
α and α^(2p-1), at a sufficiently small fixed test scale. -/
theorem subquadratic_choose_scale (p c C D : ℝ) (hp : 1<p)
    (hc : 0<c) :
    ∃ α : ℝ, 0<α ∧ α≤1/4 ∧
      c/2*α^(2-p) ≤ c*α^(2-p)-C*α-D*α^(2*p-1) := by
  let f : ℝ→ℝ := fun x=> C*x^(p-1)+D*x^(3*p-3)
  have hpA : 0<p-1 := by linarith
  have hpB : 0<3*p-3 := by linarith
  have hf : Continuous f :=
    ((Real.continuous_rpow_const hpA.le).const_mul C).add
      ((Real.continuous_rpow_const hpB.le).const_mul D)
  have hf0 : f 0=0 := by
    dsimp [f]
    rw [Real.zero_rpow hpA.ne',Real.zero_rpow hpB.ne']
    ring
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt (c/2) (by linarith)
  let α := min (ε/2) (1/4)
  have hα : 0<α := lt_min (by positivity) (by norm_num)
  have hαε : α<ε := (min_le_left _ _).trans_lt (by linarith)
  have hα1 : α≤1/4 := min_le_right _ _
  have hfα := hclose (x:=α) (by rw [Real.dist_eq,sub_zero,abs_of_pos hα]; exact hαε)
  rw [hf0,Real.dist_eq,sub_zero] at hfα
  have hfa : f α≤c/2 := (le_abs_self _).trans hfα.le
  have he1 : α^(2-p)*α^(p-1)=α := by
    rw [←Real.rpow_add hα,show 2-p+(p-1)=1 by ring,Real.rpow_one]
  have he2 : α^(2-p)*α^(3*p-3)=α^(2*p-1) := by
    rw [←Real.rpow_add hα,show 2-p+(3*p-3)=2*p-1 by ring]
  have hpos : 0<α^(2-p) := Real.rpow_pos_of_pos hα _
  have hmul := mul_le_mul_of_nonneg_left hfa hpos.le
  change α^(2-p)*(C*α^(p-1)+D*α^(3*p-3))≤_ at hmul
  have hr : α^(2-p)*(C*α^(p-1)+D*α^(3*p-3))=C*α+D*α^(2*p-1) := by
    rw [mul_add,show α^(2-p)*(C*α^(p-1))=C*(α^(2-p)*α^(p-1)) by ring,
      show α^(2-p)*(D*α^(3*p-3))=D*(α^(2-p)*α^(3*p-3)) by ring,he1,he2]
  rw [hr] at hmul
  exact ⟨α,hα,hα1,by linarith⟩

/-- Abstract signed-discrepancy assembly. Once its three analytic
estimates hold uniformly, a fixed test gives strict lower order
n^(1-p). The hypotheses are intentionally explicit. -/
theorem subquadratic_conditional_lower (p c C D : ℝ) (hp : 1<p)
    (hc : 0<c) (E : ℝ→ℕ→ℝ)
    (hE : ∀ α : ℝ, 0<α → α≤1/4 → ∃ N : ℕ, 0<N ∧
      ∀ n≥N, (c*α^(2-p)-C*α-D*α^(2*p-1))*(n:ℝ)^(1-p)≤E α n) :
    ∃ α k : ℝ, 0<α ∧ α≤1/4 ∧ 0<k ∧
      ∃ N : ℕ, 0<N ∧ ∀ n≥N, k*(n:ℝ)^(1-p)≤E α n := by
  obtain ⟨α,hα,hα1,h⟩ := subquadratic_choose_scale p c C D hp hc
  let k := c/2*α^(2-p)
  have hk : 0<k := mul_pos (by linarith) (Real.rpow_pos_of_pos hα _)
  obtain ⟨N,hN,hE'⟩ := hE α hα hα1
  refine ⟨α,k,hα,hα1,hk,N,hN,fun n hn=>?_⟩
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hE' n hn)
#print axioms subquadratic_choose_scale
#print axioms subquadratic_conditional_lower
end SineSharpLower
