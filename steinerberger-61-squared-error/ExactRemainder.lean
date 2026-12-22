/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import MinSum
set_option warningAsError true
noncomputable section
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61Rate
theorem centeredSquareRemainderConstant_eq : centeredSquareRemainderConstant = 9/4 := by
  change (9/2)* (∑' z : ℕ × ℕ, SineSquareMinSum.coeff z.1 *
    SineSquareMinSum.coeff z.2 * ((min (z.1+1) (z.2+1) : ℕ):ℝ)) = _
  exact SineSquareMinSum.exact_remainder_constant

theorem centeredSquare_second_order_explicit_error (n : ℕ) (hn : 0 < n) :
    |(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2) -
      (centeredSquareConstant/(n:ℝ)+centeredSquareOscillation n/(n:ℝ)^2)|
        ≤ 9/(4*(n:ℝ)^3) := by
  have h := centeredSquare_second_order_error n hn
  rw [centeredSquareRemainderConstant_eq] at h
  simpa only [div_div] using h

#print axioms centeredSquareRemainderConstant_eq
#print axioms centeredSquare_second_order_explicit_error
end SineSquareTail
