/- SPDX-License-Identifier: MIT -/
import SharpSignedAtomPositive
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
set_option warningAsError true
noncomputable section
open Finset Filter
open scoped Topology
namespace SineSharpLower

/-- Square prefixes exhaust the product index space. -/
theorem signedAtom_squares_cofinal :
    Tendsto (fun N : ℕ => (range N) ×ˢ (range N)) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => empty_subset _
  | @insert z s hz ih =>
    filter_upwards [ih,eventually_ge_atTop (max z.1 z.2+1)] with n hn hz₁
    refine insert_subset_iff.mpr ⟨?_,hn⟩
    rw [mem_product,mem_range,mem_range]
    exact ⟨lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) hz₁,
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) hz₁⟩

theorem signedAtomKernel_summable_abs (w : ℕ→ℝ)
    (hw : Summable (fun i=>|w i|)) :
    Summable (fun z : ℕ×ℕ=>|signedAtomKernel w z.1 z.2|) := by
  have hm : Summable (fun z : ℕ×ℕ=>|w z.1| * |w z.2|) := by
    have h : Summable (fun i=>‖(|w i| : ℝ)‖) := by
      simpa only [Real.norm_eq_abs,abs_abs] using hw
    exact summable_mul_of_summable_norm h h
  refine hm.of_nonneg_of_le (fun _=>abs_nonneg _) (fun z=>?_ )
  unfold signedAtomKernel
  rw [abs_div,abs_mul]
  have hm₁ : (1:ℝ) ≤ |((max z.1 z.2 : ℕ):ℝ)+1| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) (max z.1 z.2)]
  exact div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hm₁

/-- Infinite signed rational-atom quadratic kernel is nonnegative.
Absolute summability of the input is enough; coefficients need not have one sign. -/
theorem signedAtomKernel_tsum_nonneg (w : ℕ→ℝ)
    (hw : Summable (fun i=>|w i|)) :
    0≤∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2 := by
  have hs : Summable (fun z : ℕ×ℕ=>signedAtomKernel w z.1 z.2) :=
    Summable.of_abs (signedAtomKernel_summable_abs w hw)
  have ht := hs.hasSum.comp signedAtom_squares_cofinal
  change Tendsto (fun N : ℕ=>∑ z∈(range N) ×ˢ range N,signedAtomKernel w z.1 z.2) atTop _ at ht
  simp_rw [sum_product] at ht
  change Tendsto (signedAtomPrefix w) atTop _ at ht
  exact ge_of_tendsto ht (Eventually.of_forall (signedAtomPrefix_nonneg w))

#print axioms signedAtomKernel_summable_abs
#print axioms signedAtomKernel_tsum_nonneg
end SineSharpLower
