/- SPDX-License-Identifier: MIT -/
import SharpSignedAtomInfinite
set_option warningAsError true
noncomputable section
open Finset Filter
open scoped Topology
namespace SineSharpLower

def signedAtomRemainder (w : ℕ→ℝ) (N : ℕ) : ℝ :=
  signedAtomPrefix w N-(signedWeightPrefix w N)^2/((N:ℝ)+1)

theorem signedAtomRemainder_nonneg (w : ℕ→ℝ) (N : ℕ) :
    0≤signedAtomRemainder w N :=
  sub_nonneg.mpr (signedAtomPrefix_lower w N)

theorem signedAtomRemainder_succ (w : ℕ→ℝ) (N : ℕ) :
    signedAtomRemainder w (N+1)=signedAtomRemainder w N+
      (signedWeightPrefix w (N+1))^2/(((N:ℝ)+1)*((N:ℝ)+2)) := by
  unfold signedAtomRemainder
  rw [signedAtomPrefix_succ]
  push_cast
  field_simp; ring

theorem signedAtomRemainder_mono (w : ℕ→ℝ) :
    Monotone (signedAtomRemainder w) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [signedAtomRemainder_succ]
  exact le_add_of_nonneg_right (by positivity)

/-- A nonzero prefix supplies a strictly positive term to the limiting kernel. -/
theorem signedAtomKernel_tsum_ge_prefix (w : ℕ→ℝ)
    (hw : Summable (fun i=>|w i|)) (N : ℕ) :
    (signedWeightPrefix w (N+1))^2/(((N:ℝ)+1)*((N:ℝ)+2))
      ≤ ∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2 := by
  have hs : Summable (fun z : ℕ×ℕ=>signedAtomKernel w z.1 z.2) :=
    Summable.of_abs (signedAtomKernel_summable_abs w hw)
  have ht := hs.hasSum.comp signedAtom_squares_cofinal
  change Tendsto (fun M : ℕ=>∑ z∈(range M) ×ˢ range M,signedAtomKernel w z.1 z.2) atTop _ at ht
  simp_rw [sum_product] at ht
  change Tendsto (signedAtomPrefix w) atTop _ at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (N+1)] with M hM
  have hstep : (signedWeightPrefix w (N+1))^2/(((N:ℝ)+1)*((N:ℝ)+2)) ≤
      signedAtomRemainder w (N+1) := by
    rw [signedAtomRemainder_succ]
    exact le_add_of_nonneg_left (signedAtomRemainder_nonneg w N)
  have hbound : signedAtomRemainder w M≤signedAtomPrefix w M := by
    unfold signedAtomRemainder
    exact sub_le_self _ (by positivity)
  exact hstep.trans ((signedAtomRemainder_mono w hM).trans hbound)

theorem signedAtomKernel_tsum_pos (w : ℕ→ℝ)
    (hw : Summable (fun i=>|w i|)) (h : ∃ i,w i≠0) :
    0<∑' z : ℕ×ℕ,signedAtomKernel w z.1 z.2 := by
  obtain ⟨i,hi⟩ := h
  have hp : ∃ N,signedWeightPrefix w (N+1)≠0 := by
    by_contra hn
    push Not at hn
    have hzero : signedWeightPrefix w i=0 := by
      cases i with
      | zero => simp [signedWeightPrefix]
      | succ j => exact hn j
    have hstep : signedWeightPrefix w (i+1)=signedWeightPrefix w i+w i := by
      unfold signedWeightPrefix
      rw [sum_range_succ]
    rw [hzero,zero_add] at hstep
    exact hi (hstep ▸ hn i)
  obtain ⟨N,hN⟩ := hp
  refine lt_of_lt_of_le ?_ (signedAtomKernel_tsum_ge_prefix w hw N)
  positivity

#print axioms signedAtomRemainder_succ
#print axioms signedAtomKernel_tsum_ge_prefix
#print axioms signedAtomKernel_tsum_pos
end SineSharpLower
