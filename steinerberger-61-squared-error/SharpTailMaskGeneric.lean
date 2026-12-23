/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Filter Topology Set Finset
namespace SineSharpLower
def tailMask (M : ℕ) (f : ℕ→ℝ) (i : ℕ) : ℝ :=
  if i≤M then 0 else f i

theorem tailMask_summable (M : ℕ) (f : ℕ→ℝ) (hf : Summable f) : Summable (tailMask M f) := by
  have he : tailMask M f=({i : ℕ | ¬i≤M}:Set ℕ).indicator f := by
    funext i
    by_cases hi : i≤M <;> simp [tailMask,Set.indicator,hi]
  rw [he]
  exact hf.indicator _

theorem tsum_tailMask_eq_sub_prefix (M : ℕ) (f : ℕ→ℝ) (hf : Summable f) :
    (∑' i,tailMask M f i)=(∑' i,f i)-∑ i∈Finset.range (M+1),f i := by
  let P := fun i : ℕ=>if i≤M then f i else 0
  have heP : P=({i:ℕ | i≤M}:Set ℕ).indicator f := by
    funext i
    by_cases hi : i≤M <;> simp [P,Set.indicator,hi]
  have hp : Summable P := by rw [heP]; exact hf.indicator _
  have ht := tailMask_summable M f hf
  have he : f=(fun i=>P i+tailMask M f i) := by
    funext i
    by_cases hi : i≤M <;> simp [P,tailMask,hi]
  have hPsum : ∑' i,P i=∑ i∈Finset.range (M+1),f i := by
    rw [tsum_eq_sum (s:=Finset.range (M+1)) (fun i hi=>by
      simp [P,show ¬i≤M from fun h=>hi (Finset.mem_range.mpr (by omega))])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [P,show i≤M from by have h := Finset.mem_range.mp hi; omega]
  have hsum : (∑' i,f i)=(∑' i,P i)+(∑' i,tailMask M f i) := by
    conv_lhs => rw [he,Summable.tsum_add hp ht]
  rw [hPsum] at hsum
  linarith

#print axioms tsum_tailMask_eq_sub_prefix
end SineSharpLower
