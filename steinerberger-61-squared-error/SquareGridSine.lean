/- SPDX-License-Identifier: MIT -/
import SquareGridTarget

open scoped BigOperators
namespace SineSquareTail

private theorem complex_grid_exp_sum_for_sin (g m : ℕ) (hg : g ≠ 0) :
    (∑ k ∈ Finset.range g, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g))^(m*k)) =
      if g ∣ m then (g:ℂ) else 0 := by
  simp only [pow_mul]
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g)
  change ∑ k ∈ Finset.range g, (z ^ m) ^ k = _
  have hz : IsPrimitiveRoot z g := Complex.isPrimitiveRoot_exp g hg
  split_ifs with h
  · have he : z ^ m = 1 := (hz.pow_eq_one_iff_dvd m).mpr h
    simp [he]
  · have he : z ^ m ≠ 1 := fun h1 => h ((hz.pow_eq_one_iff_dvd m).mp h1)
    have hpow : (z ^ m) ^ g = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hsum := geom_sum_mul (z ^ m) g
    rw [hpow, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr he)

theorem sine_grid_sum_nat (g m : ℕ) (hg : 0 < g) :
    (∑ r ∈ Finset.range g, Real.sin (2*Real.pi*(m:ℝ)*((r:ℝ)/(g:ℝ)))) = 0 := by
  have hc := congrArg Complex.im (complex_grid_exp_sum_for_sin g m hg.ne')
  rw [Complex.im_sum] at hc
  have hterm (r : ℕ) :
      (((Complex.exp (2 * (Real.pi : ℂ) * Complex.I / g))^(m*r))).im =
        Real.sin (2*Real.pi*(m:ℝ)*((r:ℝ)/(g:ℝ))) := by
    rw [← Complex.exp_nat_mul]
    have heq : (((m*r:ℕ):ℂ)*(2*(Real.pi:ℂ)*Complex.I/(g:ℂ))) =
        ((2*Real.pi*(m:ℝ)*((r:ℝ)/(g:ℝ)):ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [heq,Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm] at hc
  split_ifs at hc <;> simpa using hc

theorem sine_grid_sum (g : ℕ) (hg : 0 < g) (h : ℤ) :
    (∑ r ∈ Finset.range g, Real.sin (2*Real.pi*(h:ℝ)*((r:ℝ)/(g:ℝ)))) = 0 := by
  cases h with
  | ofNat m =>
    change (∑ r ∈ Finset.range g, Real.sin (2*Real.pi*((m:ℤ):ℝ)*((r:ℝ)/(g:ℝ)))) = 0
    simpa only [Int.cast_natCast] using sine_grid_sum_nat g m hg
  | negSucc m =>
    have h : (Int.negSucc m:ℤ) = -((m+1:ℕ):ℤ) := rfl
    rw [h]
    simp only [Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul,Real.sin_neg, Finset.sum_neg_distrib,
      sine_grid_sum_nat g (m+1) hg,neg_zero]

theorem squareGridEval_sin (a : ℕ → ℝ) (h : ℤ) :
    squareGridEval a (fun x => Real.sin (2*Real.pi*(h:ℝ)*x)) = 0 := by
  unfold squareGridEval
  have h0 (z : ℕ×ℕ) : (∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)),
      Real.sin (2*Real.pi*(h:ℝ)*((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ)))) = 0 :=
    sine_grid_sum _ (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) h
  simp_rw [h0,mul_zero,tsum_zero]

#print axioms sine_grid_sum
#print axioms squareGridEval_sin
end SineSquareTail
