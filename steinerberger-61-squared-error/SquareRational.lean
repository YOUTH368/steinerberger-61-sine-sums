import Mathlib

namespace SineSquareRational

noncomputable def coeff (q : ℝ) : ℝ := 4 / (Real.pi * (4 * q^2 - 1))
noncomputable def majorant (i : ℝ) : ℝ := 1 / (Real.pi * i^2)
noncomputable def factor (q : ℝ) : ℝ := 1 + 1 / (4 * q^2 - 1)

theorem coefficient_bounds {q i : ℝ} (hq : 1 ≤ q) (hi : 1 ≤ i) :
    majorant i ≤ q^2 * coeff (q*i) ∧
    q^2 * coeff (q*i) ≤ factor q * majorant i := by
  have hpi := Real.pi_pos
  have hq' : 1 ≤ q^2 := by nlinarith
  have hi' : 1 ≤ i^2 := by nlinarith
  have hqi : 1 ≤ (q*i)^2 := by
    rw [mul_pow]
    exact le_trans hq' (le_mul_of_one_le_right (by positivity) hi')
  have hd : 0 < 4*(q*i)^2-1 := by linarith
  have he : 0 < 4*q^2-1 := by linarith
  have hid : 0 < Real.pi * i^2 := by positivity
  have hpid : 0 < Real.pi * (4*(q*i)^2-1) := mul_pos hpi hd
  constructor
  · unfold majorant coeff
    rw [← mul_div_assoc, div_le_div_iff₀ hid hpid]
    rw [mul_pow]
    nlinarith
  · have hv : q^2 * coeff (q*i) =
        (1 + 1/(4*(q*i)^2-1)) * majorant i := by
      unfold coeff majorant
      rw [mul_pow] at hd ⊢
      field_simp [hd.ne', hpi.ne', (show i ≠ 0 by linarith)]
      ring_nf
      have hden : -1 + q^2*i^2*4 ≠ 0 := by nlinarith
      field_simp [hden]
      ring
    rw [hv]
    apply mul_le_mul_of_nonneg_right _ (by unfold majorant; positivity)
    unfold factor
    gcongr
    exact le_mul_of_one_le_right (by linarith) hi

#print axioms coefficient_bounds
noncomputable def weightTerm (q i j : ℝ) : ℝ := coeff (q*i) * coeff (q*j) / (2 * max (q*i) (q*j))
noncomputable def leadTerm (i j : ℝ) : ℝ := majorant i * majorant j / (2 * max i j)

theorem weight_bounds {q i j : ℝ} (hq : 1 ≤ q) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    leadTerm i j ≤ q^5 * weightTerm q i j ∧
    q^5 * weightTerm q i j ≤ factor q ^ 2 * leadTerm i j := by
  have hq0 : 0 < q := by linarith
  have hm : 0 < max i j := lt_of_lt_of_le (by linarith) (le_max_left ..)
  have hm' : max (q*i) (q*j) = q * max i j := by
    rcases le_total i j with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hq0.le)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hq0.le)]
  have he : q^5 * weightTerm q i j =
      (q^2 * coeff (q*i)) * (q^2 * coeff (q*j)) / (2 * max i j) := by
    unfold weightTerm
    rw [hm']
    field_simp [hq0.ne', hm.ne']
  rw [he]
  have hi0 : 0 ≤ majorant i := by unfold majorant; positivity
  have hj0 : 0 ≤ majorant j := by unfold majorant; positivity
  have bi := coefficient_bounds hq hi
  have bj := coefficient_bounds hq hj
  unfold leadTerm
  constructor
  · exact div_le_div_of_nonneg_right
      (mul_le_mul bi.1 bj.1 hj0 (hi0.trans bi.1)) (by positivity)
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (factor q * majorant i) * (factor q * majorant j) :=
        mul_le_mul bi.2 bj.2 (hj0.trans bj.1) (hi0.trans (bi.1.trans bi.2))
      _ = _ := by ring

#print axioms weight_bounds

theorem finite_weight_bounds {q : ℝ} (hq : 1 ≤ q) (s : Finset (ℕ × ℕ)) :
    (∑ p ∈ s, leadTerm (p.1+1) (p.2+1)) ≤
        q^5 * ∑ p ∈ s, weightTerm q (p.1+1) (p.2+1) ∧
    q^5 * (∑ p ∈ s, weightTerm q (p.1+1) (p.2+1)) ≤
        factor q ^ 2 * ∑ p ∈ s, leadTerm (p.1+1) (p.2+1) := by
  simp only [Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun p _ => (weight_bounds hq (by exact le_add_of_nonneg_left (Nat.cast_nonneg p.1)) (by exact le_add_of_nonneg_left (Nat.cast_nonneg p.2))).1
  · exact Finset.sum_le_sum fun p _ => (weight_bounds hq (by exact le_add_of_nonneg_left (Nat.cast_nonneg p.1)) (by exact le_add_of_nonneg_left (Nat.cast_nonneg p.2))).2

#print axioms finite_weight_bounds
private theorem idx (i : ℕ) : (1:ℝ) ≤ (i:ℝ)+1 :=
  le_add_of_nonneg_left (Nat.cast_nonneg i)

private theorem lead_nonneg (p : ℕ × ℕ) :
    0 ≤ leadTerm (p.1+1) (p.2+1) := by
  unfold leadTerm majorant
  have hp : 0 < max ((p.1:ℝ)+1) ((p.2:ℝ)+1) :=
    lt_of_lt_of_le (by positivity) (le_max_left ..)
  positivity

theorem lead_summable : Summable (fun p : ℕ × ℕ => leadTerm (p.1+1) (p.2+1)) := by
  have hs : Summable (fun i : ℕ => 1 / (i:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have ht := (summable_nat_add_iff 1).2 hs
  have hu : Summable (fun i : ℕ => majorant (i+1)) := by
    simpa [majorant, Nat.cast_add, div_eq_mul_inv, mul_inv_rev, mul_comm] using
      ht.mul_left (1 / Real.pi)
  refine (hu.mul_of_nonneg hu (fun _ => by unfold majorant; positivity)
    (fun _ => by unfold majorant; positivity)).of_nonneg_of_le lead_nonneg ?_
  intro p
  unfold leadTerm
  have hp : (1:ℝ) ≤ 2 * max ((p.1:ℝ)+1) ((p.2:ℝ)+1) := by
    have := (idx p.1).trans (le_max_left _ ((p.2:ℝ)+1))
    linarith
  exact div_le_self (by unfold majorant; positivity) hp

noncomputable def leadSum : ℝ := ∑' p : ℕ × ℕ, leadTerm (p.1+1) (p.2+1)
noncomputable def weightSum (q : ℝ) : ℝ := ∑' p : ℕ × ℕ, weightTerm q (p.1+1) (p.2+1)

theorem infinite_weight_bounds {q : ℝ} (hq : 1 ≤ q) :
    leadSum ≤ q^5 * weightSum q ∧ q^5 * weightSum q ≤ factor q^2 * leadSum := by
  have hq0 : 0 < q := by linarith
  have hh (p : ℕ × ℕ) := weight_bounds hq (idx p.1) (idx p.2)
  have hb := lead_summable.mul_left (factor q ^ 2)
  have hw := hb.of_nonneg_of_le (fun p => (lead_nonneg p).trans (hh p).1) (fun p => (hh p).2)
  have hv := (hw.mul_left (q^5)⁻¹).congr fun p => by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
  unfold leadSum weightSum
  rw [← hv.tsum_mul_left, ← lead_summable.tsum_mul_left]
  exact ⟨lead_summable.tsum_le_tsum (fun p => (hh p).1) hw,
    hw.tsum_le_tsum (fun p => (hh p).2) hb⟩

#print axioms infinite_weight_bounds
theorem leadSum_pos : 0 < leadSum := by
  unfold leadSum
  apply lt_of_lt_of_le _ (lead_summable.le_tsum (0,0) (fun p _ => lead_nonneg p))
  norm_num [leadTerm, majorant]

#print axioms leadSum_pos
end SineSquareRational
