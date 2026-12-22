/- SPDX-License-Identifier: MIT -/
import SquareGridAtomBridge
set_option warningAsError true
noncomputable section
open MeasureTheory
namespace SineSquareRational

private theorem scaled_coefficient_factor {q i : ℝ} (hq : 1 ≤ q) (hi : 1 ≤ i) :
    q^2 * coeff (q*i) = (1 + 1/(4*(q*i)^2-1)) * majorant i := by
  have hq0 : 0 < q := by linarith
  have hi0 : 0 < i := by linarith
  have hqi : 1 ≤ q*i := hq.trans (le_mul_of_one_le_right hq0.le hi)
  have hd : 0 < 4*(q*i)^2-1 := by nlinarith
  unfold coeff majorant
  rw [mul_pow] at hd ⊢
  field_simp [hd.ne', Real.pi_ne_zero, hi0.ne']
  ring_nf
  have hden : -1 + q^2*i^2*4 ≠ 0 := by nlinarith
  field_simp [hden]
  ring

private theorem scaled_coeff_strict {q r i : ℝ} (hq : 1 ≤ q) (hqr : q < r)
    (hi : 1 ≤ i) : r^2*coeff (r*i) < q^2*coeff (q*i) := by
  have hq0 : 0 < q := by linarith
  have hi0 : 0 < i := by linarith
  have hqi : 1 ≤ q*i := hq.trans (le_mul_of_one_le_right hq0.le hi)
  have hri : q*i < r*i := mul_lt_mul_of_pos_right hqr hi0
  have hlt : 0 < 4*(q*i)^2-1 := by nlinarith
  have hden : 4*(q*i)^2-1 < 4*(r*i)^2-1 := by
    nlinarith [mul_pos (sub_pos.mpr hri) (show 0 < r*i + q*i by linarith)]
  rw [scaled_coefficient_factor (hq.trans hqr.le) hi, scaled_coefficient_factor hq hi]
  exact mul_lt_mul_of_pos_right (add_lt_add_right (one_div_lt_one_div_of_lt hlt hden) _)
    (by unfold majorant; positivity)

private theorem scaled_weight_formula {q i j : ℝ} (hq : 1 ≤ q) (hi : 1 ≤ i) :
    q^5*weightTerm q i j = (q^2*coeff (q*i))*(q^2*coeff (q*j))/(2*max i j) := by
  have hq0 : 0 < q := by linarith
  have hm : 0 < max i j := lt_of_lt_of_le (by linarith) (le_max_left ..)
  have hm' : max (q*i) (q*j) = q * max i j := by
    rcases le_total i j with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hq0.le)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hq0.le)]
  unfold weightTerm
  rw [hm']
  field_simp [hq0.ne', hm.ne']

private theorem scaled_weight_strict {q r i j : ℝ} (hq : 1 ≤ q) (hqr : q < r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    r^5*weightTerm r i j < q^5*weightTerm q i j := by
  have hR : 1 ≤ r := hq.trans hqr.le
  have hp (u x : ℝ) (hu : 1 ≤ u) (hx : 1 ≤ x) : 0 < u^2*coeff (u*x) :=
    (show 0 < majorant x by unfold majorant; positivity).trans_le (coefficient_bounds hu hx).1
  have hm : 0 < max i j := lt_of_lt_of_le (by linarith) (le_max_left ..)
  rw [scaled_weight_formula hR hi, scaled_weight_formula hq hi]
  apply (div_lt_div_iff_of_pos_right (show 0 < 2*max i j by positivity)).2
  have h1 := mul_lt_mul_of_pos_right (scaled_coeff_strict hq hqr hi) (hp r j hR hj)
  have h2 := mul_lt_mul_of_pos_left (scaled_coeff_strict hq hqr hj) (hp q i hq hi)
  exact h1.trans h2

private theorem scaled_weight_summable {q : ℝ} (hq : 1 ≤ q) :
    Summable (fun z : ℕ × ℕ => q^5*weightTerm q (z.1+1) (z.2+1)) := by
  have hx (n : ℕ) : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have h (z : ℕ × ℕ) := weight_bounds hq (hx z.1) (hx z.2)
  exact (lead_summable.mul_left (factor q^2)).of_nonneg_of_le
    (fun z => (show 0 ≤ leadTerm (z.1+1) (z.2+1) by unfold leadTerm majorant; positivity).trans (h z).1)
    (fun z => (h z).2)

private theorem scaled_weight_sum_eq {q : ℝ} :
    (∑' z : ℕ × ℕ, q^5*weightTerm q (z.1+1) (z.2+1))=q^5*weightSum q := by
  rw [weightSum, tsum_mul_left]

/-- The scaled squared-error atom weight is strictly decreasing for all q ≥ 1. -/
theorem scaled_weightSum_strict {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) :
    r^5*weightSum r < q^5*weightSum q := by
  have hr : 1 ≤ r := hq.trans hqr.le
  rw [← scaled_weight_sum_eq (q:=q), ← scaled_weight_sum_eq (q:=r)]
  have hx (n : ℕ) : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hh (z : ℕ × ℕ) := scaled_weight_strict hq hqr (hx z.1) (hx z.2)
  exact Summable.tsum_lt_tsum (fun z => (hh z).le) (hh (0,0))
    (scaled_weight_summable hr) (scaled_weight_summable hq)

/-- The unscaled weight is also strictly decreasing on the same range. -/
theorem weightSum_strict {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) :
    weightSum r < weightSum q := by
  have hq0 : 0 < q := by linarith
  have hr1 : 1 ≤ r := hq.trans hqr.le
  have hr0 : 0 < r := by linarith
  have hpos : 0 < weightSum r :=
    pos_of_mul_pos_right (leadSum_pos.trans_le (infinite_weight_bounds hr1).1) (by positivity)
  have hpow : q^5 ≤ r^5 := by gcongr
  have h := (mul_le_mul_of_nonneg_right hpow hpos.le).trans_lt (scaled_weightSum_strict hq hqr)
  exact (mul_lt_mul_iff_right₀ (show 0 < q^5 by positivity)).mp h

#print axioms scaled_weightSum_strict
#print axioms weightSum_strict
end SineSquareRational

namespace SineSquareTail
/-- Among actual squared-error limit atoms, higher denominators have smaller mass. -/
theorem squareGridMeasure_coeff_atom_strict {a q b r : ℕ} (hq : 0 < q)
    (ha : a < q) (hqa : q.Coprime a) (hb : b < r) (hrb : r.Coprime b) (hqr : q < r) :
    (squareGridMeasure coeff).real {((b:ℝ)/(r:ℝ))} <
      (squareGridMeasure coeff).real {((a:ℝ)/(q:ℝ))} := by
  rw [squareGridMeasure_coeff_atom a q hq ha hqa,
    squareGridMeasure_coeff_atom b r (hq.trans hqr) hb hrb]
  exact SineSquareRational.weightSum_strict (by exact_mod_cast hq) (by exact_mod_cast hqr)
#print axioms squareGridMeasure_coeff_atom_strict
/-- Scaled atom masses strictly decrease as the reduced denominator grows. -/
theorem squareGridMeasure_coeff_atom_scaled_strict {a q b r : ℕ} (hq : 0 < q)
    (ha : a < q) (hqa : q.Coprime a) (hb : b < r) (hrb : r.Coprime b) (hqr : q < r) :
    (r:ℝ)^5*(squareGridMeasure coeff).real {((b:ℝ)/(r:ℝ))} <
      (q:ℝ)^5*(squareGridMeasure coeff).real {((a:ℝ)/(q:ℝ))} := by
  rw [squareGridMeasure_coeff_atom a q hq ha hqa,
    squareGridMeasure_coeff_atom b r (hq.trans hqr) hb hrb]
  exact SineSquareRational.scaled_weightSum_strict (by exact_mod_cast hq) (by exact_mod_cast hqr)
#print axioms squareGridMeasure_coeff_atom_scaled_strict
end SineSquareTail
