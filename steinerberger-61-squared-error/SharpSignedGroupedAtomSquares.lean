/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedMeasure
import SharpSignedAtomSquares
set_option warningAsError true
noncomputable section
open MeasureTheory
namespace SineSharpLower

/-- Actual mass of the positive recombined measure at a reduced rational
point is its denominator-selected prefix sum of squares. -/
theorem signedGroupedGridMeasure_atom_eq_squares (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (r : GroupedGridPoint)
    (p q : ℕ) (hq : 0<q) (hp : p<q) (hc : q.Coprime p)
    (hr : r.1=(p:ℝ)/(q:ℝ)) :
    (signedGroupedGridMeasure b).real {r.1} =
      (1/2)*(∑' i : ℕ,signedAtomSquareTerm (fun j=>if q∣j+1 then b j else 0) i) := by
  classical
  rw [signedGroupedGridMeasure_atom b hb r,groupedSignedMass_eq_kernel b hb r p q hq hp hc hr]
  have hw : Summable (fun i=>|(if q∣i+1 then b i else 0)|) := by
    apply hb.of_nonneg_of_le (fun i=>abs_nonneg _)
    intro i
    split_ifs <;> simp
  rw [(signedAtomKernel_tsum_eq_squares _ hw).tsum_eq]

#print axioms signedGroupedGridMeasure_atom_eq_squares
end SineSharpLower
