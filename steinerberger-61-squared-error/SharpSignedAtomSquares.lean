/- SPDX-License-Identifier: MIT -/
import SharpSignedAtomStrictPositive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology
namespace SineSharpLower

def signedAtomSquareTerm (w : ℕ→ℝ) (i : ℕ) : ℝ :=
  (signedWeightPrefix w (i+1))^2/(((i:ℝ)+1)*((i:ℝ)+2))

theorem signedAtomRemainder_eq_sum (w : ℕ→ℝ) (N : ℕ) :
    signedAtomRemainder w N=∑ i∈range N,signedAtomSquareTerm w i := by
  induction N with
  | zero => simp [signedAtomRemainder,signedAtomPrefix,signedWeightPrefix]
  | succ N ih =>
    rw [signedAtomRemainder_succ,ih,sum_range_succ]
    rfl

/-- Exact infinite sum-of-squares decomposition of the atom kernel,
not merely a nonnegativity or strict-positivity bound. -/
theorem signedAtomKernel_tsum_eq_squares (w : ℕ→ℝ)
    (hw : Summable (fun i=>|w i|)) :
    HasSum (signedAtomSquareTerm w) (∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2) := by
  have hs : Summable (fun z : ℕ×ℕ=>signedAtomKernel w z.1 z.2) :=
    Summable.of_abs (signedAtomKernel_summable_abs w hw)
  have ht := hs.hasSum.comp signedAtom_squares_cofinal
  change Tendsto (fun N : ℕ=>∑ z∈(range N) ×ˢ range N,signedAtomKernel w z.1 z.2) atTop _ at ht
  simp_rw [sum_product] at ht
  change Tendsto (signedAtomPrefix w) atTop _ at ht
  have hwp : Tendsto (signedWeightPrefix w) atTop (𝓝 (∑' i,w i)) :=
    (Summable.of_abs hw).hasSum.tendsto_sum_nat
  have hden : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => (signedWeightPrefix w N)^2/((N:ℝ)+1)) atTop (𝓝 0) :=
    (hwp.pow 2).div_atTop hden
  have hR : Tendsto (signedAtomRemainder w) atTop (𝓝 (∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2)) := by
    change Tendsto (fun N => signedAtomPrefix w N-(signedWeightPrefix w N)^2/((N:ℝ)+1)) atTop _
    simpa only [sub_zero,Pi.sub_def] using ht.sub hzero
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i=> by unfold signedAtomSquareTerm; positivity) _).2
  simpa only [←signedAtomRemainder_eq_sum] using hR

#print axioms signedAtomRemainder_eq_sum
#print axioms signedAtomKernel_tsum_eq_squares
end SineSharpLower
