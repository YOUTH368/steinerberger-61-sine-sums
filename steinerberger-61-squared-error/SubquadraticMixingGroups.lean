/- SPDX-License-Identifier: MIT -/
import SubquadraticMixingScalar
set_option warningAsError true
noncomputable section
namespace SineSquareTail

/-- The ordered cross-pair budget, with diagonal terms removed. -/
def subquadraticPairBudget {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι→ℝ) (r : ℝ) : ℝ :=
  ∑ i∈s,∑ j∈s,if i=j then 0 else (|v i| * |v j|)^r

private theorem subquadraticPairBudget_insert {ι : Type*} [DecidableEq ι]
    (i : ι) (s : Finset ι) (hi : i∉s) (v : ι→ℝ) (r : ℝ) :
    subquadraticPairBudget s v r + (∑ j∈s,(|v i| * |v j|)^r) ≤
      subquadraticPairBudget (insert i s) v r := by
  let W (a b : ι) : ℝ := if a=b then 0 else (|v a| * |v b|)^r
  have hwi : W i i=0 := by simp [W]
  have hWj (j : ι) (hj : j∈s) : W i j=(|v i| * |v j|)^r := by
    have hij : i≠j := fun h => hi (h.symm ▸ hj)
    simp [W,hij]
  have hWnonneg (a b : ι) : 0≤W a b := by
    unfold W
    split
    · rfl
    · positivity
  change (∑ a∈s,∑ b∈s,W a b)+(∑ j∈s,(|v i| * |v j|)^r) ≤
    ∑ a∈insert i s,∑ b∈insert i s,W a b
  rw [show (∑ j∈s,(|v i| * |v j|)^r) = ∑ j∈s,W i j by
    exact Finset.sum_congr rfl fun j hj => (hWj j hj).symm]
  simp only [Finset.sum_insert hi,Finset.sum_add_distrib,hwi,zero_add]
  linarith [Finset.sum_nonneg fun j (_ : j∈s) => hWnonneg j i]

/-- Signed subquadratic nonlinear mixing across finitely many groups.
No positivity assumption on the signed group values. -/
theorem subquadratic_group_mixing {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι→ℝ) (p : ℝ) (hp : 1<p) (hp2 : p<2) :
    abs (|∑ i∈s,v i|^p-(∑ i∈s,|v i|^p)) ≤
      (p*2^(p-1)+1)*subquadraticPairBudget s v (p/2) := by
  let C := p*2^(p-1)+1
  let r := p/2
  have hp0 : 0<p := by linarith
  have hC : 0≤C := by unfold C; positivity
  have hr0 : 0<r := by unfold r; linarith
  have hr1 : r≤1 := by unfold r; linarith
  change _ ≤ C*subquadraticPairBudget s v r
  induction s using Finset.induction_on with
  | empty => simp [subquadraticPairBudget,Real.zero_rpow (show p≠0 by linarith)]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      let T := ∑ j∈s,v j
      let P := ∑ j∈s,|v j|^p
      have htwo := subquadratic_two_mixing p (v i) T hp hp2
      change abs (|v i+T|^p-|v i|^p-|T|^p) ≤ C*(|v i| * |T|)^r at htwo
      have hprod : (|v i| * |T|)^r≤∑ j∈s,(|v i| * |v j|)^r := by
        have h := signed_sum_rpow_le s v r hr0 hr1
        change |T|^r≤_ at h
        calc
          _ = |v i|^r* |T|^r := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
          _ ≤ |v i|^r*(∑ j∈s,|v j|^r) := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            exact (Real.mul_rpow (abs_nonneg _) (abs_nonneg _)).symm
      change abs (|T|^p-P)≤C*subquadraticPairBudget s v r at ih
      change abs (|v i+T|^p-(|v i|^p+P))≤_
      calc
        _ = abs ((|v i+T|^p-|v i|^p-|T|^p)+(|T|^p-P)) := by congr 1; ring
        _ ≤ abs (|v i+T|^p-|v i|^p-|T|^p)+abs (|T|^p-P) := abs_add_le _ _
        _ ≤ C*(|v i| * |T|)^r+C*subquadraticPairBudget s v r := add_le_add htwo ih
        _ ≤ C*(∑ j∈s,(|v i| * |v j|)^r)+C*subquadraticPairBudget s v r :=
          add_le_add (mul_le_mul_of_nonneg_left hprod hC) le_rfl
        _ = C*(subquadraticPairBudget s v r+(∑ j∈s,(|v i| * |v j|)^r)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (subquadraticPairBudget_insert i s hi v r) hC

#print axioms subquadratic_group_mixing
end SineSquareTail
