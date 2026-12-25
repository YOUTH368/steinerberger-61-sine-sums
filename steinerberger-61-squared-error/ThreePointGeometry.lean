/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
namespace SineResonance

/-- For three planar points P,Q,R, if P and Q have the same second
coordinate, the signed determinant of P−Q and P−R has a positive
quantified lower bound from horizontal and vertical gaps. -/
theorem threePoint_determinant_lower
    (p₁ p₂ q₁ q₂ r₁ r₂ d ε : ℝ)
    (hd:0<d) (hε:0<ε) (hpq:d≤p₁-q₁) (heq:p₂=q₂) (hpr:ε<p₂-r₂) :
    d*ε < (p₁-q₁)*(p₂-r₂)-(p₂-q₂)*(p₁-r₁) := by
  rw [←heq,sub_self,zero_mul,sub_zero]
  exact (mul_lt_mul_of_pos_left hpr hd).trans_le
    (mul_le_mul_of_nonneg_right hpq (by linarith only [hε,hpr]))

/-- No affine line with nonzero normal can contain all three points under
the same gap and reflected-coordinate equality hypotheses. -/
theorem threePoint_not_affine_line
    (p₁ p₂ q₁ q₂ r₁ r₂ d ε a b c : ℝ)
    (hd:0<d) (hε:0<ε) (hpq:d≤p₁-q₁) (heq:p₂=q₂) (hpr:ε<p₂-r₂)
    (hn:a≠0∨b≠0) :
    a*p₁+b*p₂≠c ∨ a*q₁+b*q₂≠c ∨ a*r₁+b*r₂≠c := by
  by_contra! h
  obtain ⟨hp,hq,hr⟩ := h
  rw [←heq] at hq
  have haProd : a*(p₁-q₁)=0 := by rw [mul_sub]; linarith only [hp,hq]
  have ha : a=0 := (mul_eq_zero.mp haProd).resolve_right (by linarith only [hd,hpq])
  rw [ha,zero_mul,zero_add] at hp hr
  have hbProd : b*(p₂-r₂)=0 := by rw [mul_sub]; exact sub_eq_zero.mpr (hp.trans hr.symm)
  have hb : b=0 := (mul_eq_zero.mp hbProd).resolve_right (by linarith only [hε,hpr])
  exact hn.elim (fun h=>h ha) (fun h=>h hb)

end SineResonance
#print axioms SineResonance.threePoint_determinant_lower
#print axioms SineResonance.threePoint_not_affine_line
