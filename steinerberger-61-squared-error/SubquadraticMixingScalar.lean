/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
namespace SineSquareTail

private theorem mixing_rpow_difference_le {p x y B : ℝ} (hp : 1 ≤ p)
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) :
    |x^p-y^p| ≤ p*B^(p-1)* |x-y| := by
  have hderiv (z : ℝ) : HasDerivAt (fun a : ℝ => a^p) (p*z^(p-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inr hp)
  have hbound (z : ℝ) (hz : z ∈ Set.Icc 0 B) : ‖deriv (fun a : ℝ => a^p) z‖ ≤ p*B^(p-1) := by
    rw [(hderiv z).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity [hz.1])]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1 hz.2 (sub_nonneg.mpr hp)) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun a : ℝ => a^p) (s := Set.Icc 0 B)
    (fun z _ => (hderiv z).differentiableAt) hbound (convex_Icc 0 B) hy hx
  simpa only [Real.norm_eq_abs] using h


private theorem subquadratic_two_ordered (p u v : ℝ) (hp : 1<p) (hp2 : p<2)
    (huv : |v|≤|u|) :
    abs (|u+v|^p-|u|^p-|v|^p) ≤ (p*2^(p-1)+1)*(|u| * |v|)^(p/2) := by
  let U := |u|
  let V := |v|
  let r := p/2
  have hU : 0≤U := abs_nonneg _
  have hV : 0≤V := abs_nonneg _
  have hUV : V≤U := huv
  have hp0 : 0<p := by linarith
  have hr0 : 0<r := by unfold r; linarith
  have hr1 : r<1 := by unfold r; linarith
  have hm : |u+v| ∈ Set.Icc 0 (2*U) := ⟨abs_nonneg _, (abs_add_le _ _).trans (by dsimp [U,V] at *; linarith)⟩
  have hmu : |u| ∈ Set.Icc 0 (2*U) := ⟨abs_nonneg _, by change U≤2*U; linarith⟩
  have hdiff := mixing_rpow_difference_le hp.le hm hmu
  have hdist : abs (|u+v|-|u|)≤V := by
    have h := abs_abs_sub_abs_le_abs_sub (u+v) u
    rw [show u+v-u=v by ring] at h
    exact h
  have hVpow : V^p≤U^(p-1)*V := by
    calc
      V^p = V^((p-1)+1) := by congr 1; ring
      _ = V^(p-1)*V := by rw [Real.rpow_add_of_nonneg hV (by linarith) (by norm_num),Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hV hUV (by linarith)) hV
  have hprod : U^(p-1)*V≤(U*V)^r := by
    have hVsplit : V=V^r*V^(1-r) := by
      rw [←Real.rpow_add_of_nonneg hV hr0.le (by linarith),show r+(1-r)=1 by ring,Real.rpow_one]
    calc
      _ = U^(p-1)*V^r*V^(1-r) := by nth_rewrite 1 [hVsplit]; ring
      _ ≤ U^(p-1)*V^r*U^(1-r) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV huv (by linarith)) (by positivity)
      _ = U^r*V^r := by
        rw [show U^(p-1)*V^r*U^(1-r)=U^(p-1)*U^(1-r)*V^r by ring,
          ←Real.rpow_add_of_nonneg hU (by linarith) (by linarith),show p-1+(1-r)=r by unfold r; ring]
      _ = _ := (Real.mul_rpow hU hV).symm
  calc
    _ ≤ abs (|u+v|^p-|u|^p)+V^p := by
      change abs ((|u+v|^p-|u|^p)-V^p) ≤ _
      rw [show (|u+v|^p-|u|^p)-V^p=(|u+v|^p-|u|^p)+ -V^p by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hV _)])
    _ ≤ p*(2*U)^(p-1)*V+U^(p-1)*V :=
      add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hdist (by positivity))) hVpow
    _ = (p*2^(p-1)+1)*(U^(p-1)*V) := by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hU]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- Signed subquadratic nonlinear mixing for two terms. -/
theorem subquadratic_two_mixing (p u v : ℝ) (hp : 1<p) (hp2 : p<2) :
    abs (|u+v|^p-|u|^p-|v|^p) ≤ (p*2^(p-1)+1)*(|u| * |v|)^(p/2) := by
  rcases le_total |u| |v| with h|h
  · calc
      _ = abs (|v+u|^p-|v|^p-|u|^p) := by
        rw [add_comm v u]; congr 1; ring
      _ ≤ (p*2^(p-1)+1)*(|v| * |u|)^(p/2) := subquadratic_two_ordered p v u hp hp2 h
      _ = _ := by rw [mul_comm |v| |u|]
  · exact subquadratic_two_ordered p u v hp hp2 h

/-- A finite sum has r-power at most the sum of the r-powers, for 0<r≤1. -/
theorem signed_sum_rpow_le {ι : Type*} (s : Finset ι) (v : ι→ℝ)
    (r : ℝ) (hr : 0<r) (hr1 : r≤1) :
    |∑ i∈s,v i|^r≤∑ i∈s,|v i|^r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr.ne']
  | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      calc
        _ ≤ (|v i|+|∑ j∈s,v j|)^r := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hr.le
        _ ≤ |v i|^r+|∑ j∈s,v j|^r := Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hr.le hr1
        _ ≤ _ := add_le_add le_rfl ih

#print axioms subquadratic_two_mixing
#print axioms signed_sum_rpow_le
end SineSquareTail
