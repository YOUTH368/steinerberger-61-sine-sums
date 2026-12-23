/- SPDX-License-Identifier: MIT -/
import SubquadraticMixingGroups
set_option warningAsError true
noncomputable section
namespace SineSquareTail

/-- The signed subquadratic mixing estimate, refined back from finitely many
groups to ordered mode pairs with different group assignments. The signed
mode values may already include arbitrary coefficient weights. -/
theorem subquadratic_mode_mixing {ι κ : Type*} [DecidableEq κ]
    (M : Finset ι) (root : ι→κ) (v : ι→ℝ) (p : ℝ)
    (hp : 1<p) (hp2 : p<2) :
    let S := M.image root
    let U := fun a : κ => ∑ i∈M.filter (fun i => root i=a),v i
    abs (|∑ i∈M,v i|^p-(∑ a∈S,|U a|^p))≤
      (p*2^(p-1)+1)*
      (∑ i∈M,∑ j∈M,if root i=root j then 0 else (|v i| * |v j|)^(p/2)) := by
  classical
  dsimp only
  let S := M.image root
  let F (a : κ) := M.filter (fun i => root i=a)
  let U (a : κ) := ∑ i∈F a,v i
  let r := p/2
  let C := p*2^(p-1)+1
  have hr0 : 0<r := by unfold r; linarith
  have hr1 : r≤1 := by unfold r; linarith
  have hp0 : 0<p := by linarith
  have hC : 0≤C := by unfold C; positivity
  have hmap : ∀ i∈M,root i∈S := fun i hi => Finset.mem_image_of_mem root hi
  have htotal : ∑ a∈S,U a = ∑ i∈M,v i := Finset.sum_fiberwise_of_maps_to hmap v
  let W (i j : ι) : ℝ := if root i=root j then 0 else (|v i| * |v j|)^r
  have hUbound (a : κ) : |U a|^r≤∑ i∈F a,|v i|^r :=
    signed_sum_rpow_le (F a) v r hr0 hr1
  have hprod (a b : κ) : (|U a| * |U b|)^r≤
      ∑ i∈F a,∑ j∈F b,(|v i| * |v j|)^r := by
    calc
      _ = |U a|^r*|U b|^r := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
      _ ≤ (∑ i∈F a,|v i|^r)*(∑ j∈F b,|v j|^r) :=
        mul_le_mul (hUbound a) (hUbound b) (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (Real.mul_rpow (abs_nonneg _) (abs_nonneg _)).symm
  have hW (a b : κ) :
      (if a=b then 0 else ∑ i∈F a,∑ j∈F b,(|v i| * |v j|)^r) =
        ∑ i∈F a,∑ j∈F b,W i j := by
    classical
    by_cases hab : a=b
    · simp only [if_pos hab]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have he : root i=root j := hi'.trans (hab.trans hj'.symm)
      simp [W,he]
    · simp only [if_neg hab]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have he : root i≠root j := fun h => hab (hi'.symm.trans (h.trans hj'))
      simp [W,he]
  have hbudget : subquadraticPairBudget S U r≤∑ i∈M,∑ j∈M,W i j := by
    calc
      _ ≤ ∑ a∈S,∑ b∈S,∑ i∈F a,∑ j∈F b,W i j := by
        unfold subquadraticPairBudget
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        rw [←hW]
        by_cases hab : a=b
        · simp [hab]
        · simp only [if_neg hab]
          exact hprod a b
      _ = ∑ a∈S,∑ i∈F a,∑ b∈S,∑ j∈F b,W i j := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ a∈S,∑ i∈F a,∑ j∈M,W i j := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_fiberwise_of_maps_to hmap (W i)
      _ = _ := Finset.sum_fiberwise_of_maps_to hmap (fun i => ∑ j∈M,W i j)
  change abs (|∑ i∈M,v i|^p-(∑ a∈S,|U a|^p)) ≤ C*(∑ i∈M,∑ j∈M,W i j)
  rw [←htotal]
  exact (subquadratic_group_mixing S U p hp hp2).trans (mul_le_mul_of_nonneg_left hbudget hC)

#print axioms subquadratic_mode_mixing
end SineSquareTail
