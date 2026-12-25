/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFixedPolynomial
set_option warningAsError true
noncomputable section
namespace NormalizedQuarticGap

/-- Evaluate the same 16 fixed-point log-polynomial intervals by a single
recurrence. Keeping both multiplications (rather than replacing them by
one multiplication by R²) preserves *exactly the old rounding*. -/
def fixedLogFastState (R : FixedEnclosure) : ℕ → FixedEnclosure × FixedEnclosure
  | 0 => ⟨FixedEnclosure.zero, R.pow fixedLogD 1⟩
  | i+1 =>
    let st := fixedLogFastState R i
    (st.1.add (st.2.scale fixedLogD 2 (2*(i:ℤ)+1)),
      (st.2.mul fixedLogD R).mul fixedLogD R)

theorem fixedLogFastState_eq (R : FixedEnclosure) (n : ℕ) :
    (fixedLogFastState R n).1 = FixedEnclosure.sum
      (fun i => (R.pow fixedLogD (2*i+1)).scale fixedLogD 2 (2*(i:ℤ)+1)) n ∧
    (fixedLogFastState R n).2 = R.pow fixedLogD (2*n+1) := by
  induction n with
  | zero => constructor <;> rfl
  | succ i ih =>
    constructor
    · rw [fixedLogFastState, FixedEnclosure.sum]
      change ((fixedLogFastState R i).1.add ((fixedLogFastState R i).2.scale fixedLogD 2 (2*(i:ℤ)+1))) = _
      rw [ih.1,ih.2]
    · rw [fixedLogFastState]
      change ((fixedLogFastState R i).2.mul fixedLogD R).mul fixedLogD R = _
      rw [ih.2,show 2*(i+1)+1 = (2*i+1)+1+1 by omega]; rfl

def fixedLogUnitPolyFast (n d : ℤ) : FixedEnclosure :=
  (fixedLogFastState (FixedEnclosure.ofFraction fixedLogD (n-d) (n+d)) 16).1

theorem fixedLogUnitPolyFast_eq (n d : ℤ) :
    fixedLogUnitPolyFast n d = fixedLogUnitPoly n d := by
  exact (fixedLogFastState_eq _ 16).1

def fixedLogDyadicFast (n d j : ℤ) : FixedEnclosure :=
  ((fixedLogUnitPolyFast n d).add ((fixedLogUnitPolyFast 2 1).scale fixedLogD j 1)).widen (1+(j.natAbs:ℤ))

theorem fixedLogDyadicFast_eq (n d j : ℤ) :
    fixedLogDyadicFast n d j = fixedLogDyadic n d j := by
  simp only [fixedLogDyadicFast, fixedLogDyadic, fixedLogUnitPolyFast_eq]

#print axioms fixedLogDyadicFast_eq
end NormalizedQuarticGap
