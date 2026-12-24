/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace QuarticTupleSupport

def quarticIndexEquiv : (Fin 4→ℕ) ≃ ℕ×ℕ×ℕ×ℕ where
  toFun x := (x 0,x 1,x 2,x 3)
  invFun z := ![z.1,z.2.1,z.2.2.1,z.2.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv z := by rcases z with ⟨a,b,c,d⟩; rfl

theorem quartic_tuple_product_summable (w : Fin 4→ℕ→ℝ)
    (hw : ∀ i, Summable (w i)) (h0 : ∀ i n,0≤w i n) :
    Summable (fun a : Fin 4→ℕ=>∏ i,w i (a i)) := by
  have h23 := (hw 2).mul_of_nonneg (hw 3) (h0 2) (h0 3)
  have h123 := (hw 1).mul_of_nonneg h23 (h0 1)
    (fun z=>mul_nonneg (h0 2 z.1) (h0 3 z.2))
  have h0123 := (hw 0).mul_of_nonneg h123 (h0 0)
    (fun z=>mul_nonneg (h0 1 z.1) (mul_nonneg (h0 2 z.2.1) (h0 3 z.2.2)))
  apply (quarticIndexEquiv.symm.summable_iff (f:=fun a : Fin 4→ℕ=>∏ i,w i (a i))).mp
  apply h0123.congr
  intro z
  simp [Function.comp_apply,quarticIndexEquiv,Fin.prod_univ_four,mul_assoc]

/-- Sum of a nonnegative summable tuple majorant outside frequency box tends
to zero; reusable in the uniform quartic error cutoff. -/
theorem quartic_tuple_tail_tendsto (W : (Fin 4→ℕ)→ℝ) (hW : Summable W) (h0 : ∀ a,0≤W a) :
    Tendsto (fun M : ℕ=>∑' a : Fin 4→ℕ,if ∀ i,a i<M then 0 else W a)
      atTop (𝓝 0) := by
  classical
  have h : Tendsto (fun M : ℕ=>∑' a : Fin 4→ℕ,if ∀ i,a i<M then 0 else W a)
      atTop (𝓝 (∑' _ : Fin 4→ℕ,(0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (bound:=W) hW
    · intro a
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (univ.sup a+1)] with M hM
      have h : ∀ i,a i<M := fun i=>lt_of_le_of_lt (Finset.le_sup (f:=a) (mem_univ i)) (by omega)
      simp [h]
    · apply Eventually.of_forall
      intro M a
      rw [Real.norm_eq_abs]
      split
      · simpa using h0 a
      · rw [abs_of_nonneg (h0 a)]
  simpa using h

#print axioms quartic_tuple_product_summable
#print axioms quartic_tuple_tail_tendsto
end QuarticTupleSupport
