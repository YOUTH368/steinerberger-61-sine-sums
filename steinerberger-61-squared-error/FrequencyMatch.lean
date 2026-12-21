/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
set_option warningAsError true

namespace SineSquareTail

/-- For the coprime frequencies left after dividing by the common divisor,
the resonant pairs above the cutoff are exactly the multiples indexed
by integers strictly above n / min A B. -/
theorem frequency_match {A B k j n : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hab : A.Coprime B) :
    (A*k = B*j ∧ n < k ∧ n < j) ↔
    ∃ t : ℕ, k = B*t ∧ j = A*t ∧ n / min A B < t := by
  have hm : 0 < min A B := lt_min ha hb
  constructor
  · rintro ⟨he,hk,hj⟩
    have hdiv : A ∣ j := Nat.Coprime.dvd_of_dvd_mul_left hab ⟨k,he.symm⟩
    obtain ⟨t,ht⟩ := hdiv
    have hkt : k = B*t := Nat.eq_of_mul_eq_mul_left ha (by simpa [ht, mul_left_comm] using he)
    refine ⟨t,hkt,ht, (Nat.div_lt_iff_lt_mul hm).2 ?_⟩
    rw [mul_comm t, ← min_mul_mul_right]
    exact lt_min (ht ▸ hj) (hkt ▸ hk)
  · rintro ⟨t,rfl,rfl,ht⟩
    have hm' := (Nat.div_lt_iff_lt_mul hm).1 ht
    rw [mul_comm t, ← min_mul_mul_right] at hm'
    exact ⟨by ring, (lt_min_iff.mp hm').2, (lt_min_iff.mp hm').1⟩

#print axioms frequency_match
end SineSquareTail
