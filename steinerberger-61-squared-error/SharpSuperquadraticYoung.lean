/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
namespace SuperquadraticMixing

/-- Scaled Young majorant adapted to a near grid cell of width 1/b.
The first power can be integrated over a full unit period, the second
over the selected cell. The scale balances their masses. -/
theorem localized_young {A B b r : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hb : 0<b) (hr : 1<r) :
    A^(r-1)*B ≤ (b^(-1/r))*A^r + b^(1-1/r)*B^r := by
  have hr0 : 0<r := by linarith
  let s := (r-1)/r
  let t := 1/r
  have hs : 0≤s := by dsimp [s]; positivity
  have ht : 0≤t := by positivity
  have hst : s+t=1 := by dsimp [s,t]; field_simp; ring
  have hs1 : s≤1 := by linarith
  have ht1 : t≤1 := by linarith
  let X := b^(-t)*A^r
  let Y := b^s*B^r
  have hX : 0≤X := by dsimp [X]; positivity
  have hY : 0≤Y := by dsimp [Y]; positivity
  have h := Real.geom_mean_le_arith_mean2_weighted hs ht hX hY hst
  have hmul : X^s*Y^t=A^(r-1)*B := by
    unfold X Y
    rw [Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hA _),
        Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hB _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul hA, ← Real.rpow_mul hb.le, ← Real.rpow_mul hB]
    have he₁ : r*s=r-1 := by dsimp [s]; field_simp
    have he₂ : r*t=1 := by dsimp [t]; field_simp
    rw [he₁,he₂,Real.rpow_one]
    have he₃ : b^(-t*s)*b^(s*t)=1 := by
      rw [← Real.rpow_add hb,show -t*s+s*t=0 by ring,Real.rpow_zero]
    calc
      _ = (b^(-t*s)*b^(s*t))*A^(r-1)*B := by ring
      _ = _ := by rw [he₃,one_mul]
  rw [hmul] at h
  have h' : A^(r-1)*B≤X+Y :=
    h.trans (add_le_add (mul_le_of_le_one_left hX hs1) (mul_le_of_le_one_left hY ht1))
  have hse : s=1-1/r := by dsimp [s]; field_simp
  have hte : -t = -1/r := by dsimp [t]; ring
  simpa only [X,Y,hse,hte] using h'

#print axioms localized_young
end SuperquadraticMixing
