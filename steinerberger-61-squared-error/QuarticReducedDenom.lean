/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.GCD.Basic
set_option warningAsError true
noncomputable section
namespace SineResonance

def gridReducedDenom (Q h : ℕ) : ℕ := Q / Nat.gcd Q h

theorem gridReducedDenom_pos (Q h : ℕ) (hQ : 0 < Q) :
    0 < gridReducedDenom Q h := by
  have hg : 0 < Nat.gcd Q h := Nat.gcd_pos_of_pos_left _ hQ
  exact Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_left _ _)) hg

theorem grid_resonance_iff_dvd (Q h m : ℕ) (hQ : 0 < Q) :
    (m*h)%Q=0 ↔ gridReducedDenom Q h∣m := by
  let g := Nat.gcd Q h
  let q := Q/g
  let a := h/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hQ
  have hq : g*q=Q := by
    unfold q g
    rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have ha : g*a=h := by
    unfold a g
    rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hc : Nat.Coprime q a := Nat.coprime_div_gcd_div_gcd hg
  rw [←Nat.dvd_iff_mod_eq_zero]
  change Q∣m*h ↔ q∣m
  rw [←hq,←ha,show m*(g*a)=g*(m*a) by ac_rfl,Nat.mul_dvd_mul_iff_left hg]
  exact ⟨hc.dvd_of_dvd_mul_right, fun hm=>dvd_mul_of_dvd_left hm _⟩

#print axioms grid_resonance_iff_dvd
end SineResonance
