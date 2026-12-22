/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
namespace SineGeneralP

/-- The individual mass threshold is within O(1/q) of its leading
power-law inversion. This is a generic numerical comparison. -/
theorem threshold_location_scalar {a κ M C q X B : ℝ}
    (ha : 1≤a) (hκ : 0<κ) (hq : 0<q) (hX : 0<X)
    (hC : 0<C) (hCbig : 2*M<κ*C) (hqC : C≤q^2)
    (herr : |q^a*B-κ|≤M/q^2) :
    (q+C/q≤X → κ/X^a<B) ∧ (X≤q-C/q → B<κ/X^a) := by
  have hqPow : 0<q^a := Real.rpow_pos_of_pos hq _
  have hXPow : 0<X^a := Real.rpow_pos_of_pos hX _
  have hCq : 0<C/q := div_pos hC hq
  have he : κ*(q/X)^a=κ/X^a*q^a := by
    rw [Real.div_rpow hq.le hX.le]
    ring
  have hbounds := abs_le.mp herr
  constructor
  · intro h
    have hqx : q≤X := by linarith
    have hbase : q/X≤1 := (div_le_one hX).2 hqx
    have hpow : (q/X)^a≤q/X := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hq hX) hbase ha
    have hrat : q/X≤q^2/(q^2+C) := by
      apply (div_le_div_iff₀ hX (by positivity)).2
      have hh := (div_le_iff₀ hq).1 (show C/q≤X-q by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hh hq.le]
    have hgap : M/q^2<κ*C/(q^2+C) := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos hq) (by positivity)).2
      have hM : 0≤M := by
        have hh := (abs_nonneg _).trans herr
        have hh' := (le_div_iff₀ (sq_pos_of_pos hq)).mp hh
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hqC hM,
        mul_lt_mul_of_pos_right hCbig (sq_pos_of_pos hq)]
    have hlead : κ*(q/X)^a<κ-M/q^2 := by
      have hh := mul_le_mul_of_nonneg_left (hpow.trans hrat) hκ.le
      have hid : κ*(q^2/(q^2+C))=κ-κ*C/(q^2+C) := by
        field_simp [show q^2+C≠0 by positivity] ; ring
      rw [hid] at hh
      linarith
    apply (mul_lt_mul_iff_right₀ hqPow).mp
    rw [mul_comm (q^a) (κ/X^a),← he]
    linarith [hbounds.1]
  · intro h
    have hqx : X<q := by linarith
    have hbase : 1≤q/X := (le_div_iff₀ hX).2 (by linarith)
    have hpow : q/X≤(q/X)^a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase ha
    have hqCt : C<q^2 := by
      have hh := (div_le_iff₀ hq).1 (show C/q≤q-X by linarith)
      nlinarith [mul_pos hq hX]
    have hrat : q^2/(q^2-C)≤q/X := by
      apply (div_le_div_iff₀ (sub_pos.mpr hqCt) hX).2
      have hh := (div_le_iff₀ hq).1 (show C/q≤q-X by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hh hq.le]
    have hgap : M/q^2<κ*C/(q^2-C) := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos hq) (sub_pos.mpr hqCt)).2
      have hMdiv := (abs_nonneg _).trans herr
      have hM : 0≤M := by
        have hh := (le_div_iff₀ (sq_pos_of_pos hq)).mp hMdiv
        linarith
      nlinarith [mul_nonneg hM hC.le,mul_lt_mul_of_pos_right hCbig (sq_pos_of_pos hq),
        mul_nonneg hM (sq_nonneg q)]
    have hlead : κ+M/q^2<κ*(q/X)^a := by
      have hh := mul_le_mul_of_nonneg_left (hrat.trans hpow) hκ.le
      have hid : κ*(q^2/(q^2-C))=κ+κ*C/(q^2-C) := by
        field_simp [(sub_pos.mpr hqCt).ne'] ; ring
      rw [hid] at hh
      linarith
    apply (mul_lt_mul_iff_right₀ hqPow).mp
    rw [mul_comm (q^a) (κ/X^a),← he]
    linarith [hbounds.2]

#print axioms threshold_location_scalar
end SineGeneralP
