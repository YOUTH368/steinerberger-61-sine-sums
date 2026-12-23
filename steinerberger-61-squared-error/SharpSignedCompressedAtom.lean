/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedAtomSquares
import SharpSignedCompressedKernel
set_option warningAsError true
noncomputable section
open MeasureTheory Finset
namespace SineSharpLower

/-- Actual finite positive atomic measure, at a reduced p/q, has the
compressed multiples formula: (1/(2q)) times the sum of squared
cumulative weights on q,2q,... divided by k(k+1).
No sign assumption, no logarithmic-moment assumption. -/
theorem signedGroupedGridMeasure_atom_eq_compressed_squares (b : ℕ→ℝ)
    (hb : Summable (fun i=>|b i|)) (r : GroupedGridPoint)
    (p q : ℕ) (hq : 0<q) (hp : p<q) (hc : q.Coprime p)
    (hr : r.1=(p:ℝ)/(q:ℝ)) :
    (signedGroupedGridMeasure b).real {r.1} =
      (1/(2*(q:ℝ)))*(∑' i : ℕ,
        (∑ j∈range (i+1), b (q*(j+1)-1))^2/(((i:ℝ)+1)*((i:ℝ)+2))) := by
  rw [signedGroupedGridMeasure_atom b hb r,groupedSignedMass_eq_kernel b hb r p q hq hp hc hr,
    signedSparseAtomKernel_eq_compressed b q hq,
    ← (signedAtomKernel_tsum_eq_squares _ (compressedAtomWeights_summable b hb q hq)).tsum_eq]
  change (1/2)*((1/(q:ℝ))*(∑' i,signedAtomSquareTerm (compressedAtomWeights b q) i))=
    (1/(2*(q:ℝ)))*(∑' i,signedAtomSquareTerm (compressedAtomWeights b q) i)
  have hqR : (q:ℝ)≠0 := by positivity
  rw [← mul_assoc]
  congr 1
  field_simp [hqR]

#print axioms signedGroupedGridMeasure_atom_eq_compressed_squares
end SineSharpLower
