/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
namespace SharpGrouping

/-- For 1<p<2 the positive main contribution α^(2-p) beats any
fixed linear error in α. Explicit tent scale. -/
theorem tentScale_exists (p C D : ℝ) (hp : 1<p) (_hp2 : p<2)
    (hC : 0<C) (hD : 0≤D) :
    ∃ α : ℝ, 0<α ∧ α≤1 ∧ 0<C*α^(2-p)-D*α := by
  let t := min (1/2:ℝ) (C/(2*(D+1)))
  have ht : 0<t := lt_min (by norm_num) (by positivity)
  have ht1 : t≤1 := (min_le_left _ _).trans (by norm_num)
  let α := t^(1/(p-1))
  have hp1 : 0<p-1 := by linarith
  have hα : 0<α := Real.rpow_pos_of_pos ht _
  have hα1 : α≤1 := by
    unfold α
    exact Real.rpow_le_one ht.le ht1 (by positivity)
  have he : α^(p-1)=t := by
    unfold α
    rw [←Real.rpow_mul ht.le,show 1/(p-1)*(p-1)=1 by field_simp,Real.rpow_one]
  have hprod : α=α^(2-p)*α^(p-1) := by
    rw [←Real.rpow_add hα,show 2-p+(p-1)=1 by ring,Real.rpow_one]
  have hDt : D*t<C := by
    -- Directly use the simpler t ≤ C/(2(D+1)) to obtain D*t ≤ C/2.
    have htD : t≤C/(2*(D+1)) := min_le_right _ _
    have htd := (le_div_iff₀ (show 0<2*(D+1) by positivity)).1 htD
    have hDt0 := mul_nonneg hD ht.le
    nlinarith
  refine ⟨α,hα,hα1,?_⟩
  have heq : C*α^(2-p)-D*α=α^(2-p)*(C-D*t) := by
    rw [show D*α=D*(α^(2-p)*α^(p-1)) by rw [←hprod],he]
    ring
  rw [heq]
  exact mul_pos (Real.rpow_pos_of_pos hα _) (sub_pos.mpr hDt)

#print axioms tentScale_exists
end SharpGrouping
