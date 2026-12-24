/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualB
import NormalizedQuarticPhaseFive
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap

def actualPhaseTerm (q a k : ℕ) : ℝ :=
  actualBTerm q k*phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))

def actualD2 (q a : ℕ) : ℝ := 2*∑' k,actualPhaseTerm q a k

theorem sin_rational_nonzero (q r : ℕ) (hq:0<q) (hr:¬q∣r) :
    Real.sin ((r:ℝ)*Real.pi/q) ≠ 0 := by
  intro hz
  obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp hz
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have he := (div_eq_iff hqR.ne').1 hz.symm
  have hi : (r:ℝ)=(q:ℝ)*(z:ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    calc
      _ = (z:ℝ)*Real.pi*(q:ℝ) := he
      _ = _ := by ring
  have hj : (r:ℤ)=(q:ℤ)*z := by exact_mod_cast hi
  exact hr (Int.natCast_dvd_natCast.mp ⟨z,hj⟩)

theorem actualPhaseTerm_abs_le_five (q a k : ℕ) (hq:0<q) :
    |actualPhaseTerm q a k|≤5*actualBTerm q k := by
  unfold actualPhaseTerm
  rw [abs_mul,abs_of_nonneg (actualBTerm_bounds q k hq).1,mul_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left (phaseFive_abs_le _) (actualBTerm_bounds q k hq).1

theorem actualPhaseTerm_summable (q a : ℕ) (hq:0<q) :
    Summable (actualPhaseTerm q a) := by
  apply ((actualBTerm_summable q hq).mul_left 5).of_norm_bounded
  intro k
  simpa only [Real.norm_eq_abs] using actualPhaseTerm_abs_le_five q a k hq

theorem actualD2_abs_le_five (q a : ℕ) (hq:0<q) :
    |actualD2 q a|≤5*actualB q := by
  unfold actualD2 actualB
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h := norm_tsum_le_tsum_norm (actualPhaseTerm_summable q a hq).norm
  simp only [Real.norm_eq_abs] at h
  have hA := ((actualBTerm_summable q hq).mul_left 5)
  have hS := hA.of_nonneg_of_le (fun k=>abs_nonneg (actualPhaseTerm q a k))
    (fun k=>actualPhaseTerm_abs_le_five q a k hq)
  have hT := hS.tsum_le_tsum (fun k=>actualPhaseTerm_abs_le_five q a k hq) hA
  rw [tsum_mul_left] at hT
  linarith

theorem actualD2_q2 (a : ℕ) (ha:Nat.Coprime 2 a) : actualD2 2 a=actualB 2 := by
  unfold actualD2 actualB
  congr 1
  apply tsum_congr
  intro k
  unfold actualPhaseTerm
  by_cases h : 2∣k+1
  · simp [actualBTerm,h]
  · have hn : ¬2∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
    norm_num only [Nat.cast_ofNat]
    rw [phaseFive_q2 _ (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 2 _ (by decide) hn),mul_one]

theorem actualD2_q3 (a : ℕ) (ha:Nat.Coprime 3 a) : actualD2 3 a= -actualB 3 := by
  unfold actualD2 actualB
  rw [←mul_neg,←tsum_neg]
  congr 1
  apply tsum_congr
  intro k
  unfold actualPhaseTerm
  by_cases h : 3∣k+1
  · simp [actualBTerm,h]
  · have hn : ¬3∣(k+1)*a := fun hh=>h (ha.dvd_mul_right.mp hh)
    norm_num only [Nat.cast_ofNat]
    rw [phaseFive_q3 _ (by simpa only [Nat.cast_ofNat] using sin_rational_nonzero 3 _ (by decide) hn),mul_neg_one]

theorem actualD2_small_abs (q a : ℕ) (h4 : 4≤q) (h6 : q≤6) :
    |actualD2 q a|≤actualB q := by
  have hq : 0<q := by omega
  have hphase (k : ℕ) : |phaseFive (((k+1)*a:ℕ)*Real.pi/(q:ℝ))|≤1 := by
    have h : q=4∨q=5∨q=6 := by omega
    rcases h with rfl|rfl|rfl
    · exact phaseFive_q4 _
    · norm_num only [Nat.cast_ofNat]
      rw [phaseFive_q5 _]
      norm_num
    · exact phaseFive_q6 _
  have hterm (k : ℕ) : |actualPhaseTerm q a k|≤actualBTerm q k := by
    unfold actualPhaseTerm
    rw [abs_mul,abs_of_nonneg (actualBTerm_bounds q k hq).1]
    exact mul_le_of_le_one_right (actualBTerm_bounds q k hq).1 (hphase k)
  have h := norm_tsum_le_tsum_norm (actualPhaseTerm_summable q a hq).norm
  simp only [Real.norm_eq_abs] at h
  have ht := ((actualBTerm_summable q hq).of_nonneg_of_le (fun _=>abs_nonneg _) hterm).tsum_le_tsum hterm (actualBTerm_summable q hq)
  unfold actualD2 actualB
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith

#print axioms actualD2_q2
#print axioms actualD2_q3
#print axioms actualD2_small_abs
#print axioms actualD2_abs_le_five
end NormalizedQuarticGap
