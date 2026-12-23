/- SPDX-License-Identifier: MIT -/
import SharpPairLogWeights
import Mathlib.Analysis.Normed.Ring.InfiniteSum
set_option warningAsError true
noncomputable section
namespace SineSharpPair

/-- An absolute weighted sum of pair errors with only logarithmic frequency
growth.  The estimate retains the exact weighted sum and no frequency cutoff. -/
theorem weightedAggregate (c : ℕ→ℝ) (A B : ℝ) (_hA : 0≤A) (_hB : 0≤B)
    (hc : ∀ j,0≤c j) (hs : Summable c)
    (hw : Summable (fun j=>c j*Real.log ((j:ℝ)+1)))
    (e : ℕ×ℕ→ℝ)
    (he : ∀ z, |e z|≤A+B*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1))) :
    Summable (fun z : ℕ×ℕ=>c z.1*c z.2*e z) ∧
    |∑' z : ℕ×ℕ,c z.1*c z.2*e z|≤
      A*(∑' j,c j)^2+B*(3*(∑' j,c j)^2+
        2*(∑' j,c j)*(∑' j,c j*Real.log ((j:ℝ)+1))) := by
  let w := fun j => c j*Real.log ((j:ℝ)+1)
  have hw0 (j : ℕ) : 0≤w j := mul_nonneg (hc j) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hc2 := hs.mul_of_nonneg hs hc hc
  have hwc := hw.mul_of_nonneg hs hw0 hc
  have hcw := hs.mul_of_nonneg hw hc hw0
  have hM := (((hc2.mul_left (A+3*B)).add (hwc.mul_left B)).add (hcw.mul_left B))
  let D := fun z : ℕ×ℕ => c z.1*c z.2*e z
  have hMb (z : ℕ×ℕ) : |D z|≤ (A+3*B)*(c z.1*c z.2)+B*(w z.1*c z.2)+B*(c z.1*w z.2) := by
    unfold D
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hc _) (hc _))]
    have h := mul_le_mul_of_nonneg_left (he z) (mul_nonneg (hc z.1) (hc z.2))
    refine h.trans ?_
    exact le_of_eq (by ring)
  have hDabs := hM.of_nonneg_of_le (fun z => abs_nonneg (D z)) hMb
  have hDnorm : Summable (fun z=>‖D z‖) := by simpa only [Real.norm_eq_abs] using hDabs
  refine ⟨hDnorm.of_norm,?_⟩
  change |∑' z,D z|≤_
  have hsum := hDabs.tsum_le_tsum hMb hM
  have hnorm : |∑' z,D z|≤∑' z,|D z| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hDnorm
  refine hnorm.trans (hsum.trans_eq ?_)
  rw [Summable.tsum_add ((hc2.mul_left (A+3*B)).add (hwc.mul_left B)) (hcw.mul_left B),
      Summable.tsum_add (hc2.mul_left (A+3*B)) (hwc.mul_left B),
      tsum_mul_left,tsum_mul_left,tsum_mul_left]
  rw [← hs.tsum_mul_tsum hs hc2,← hw.tsum_mul_tsum hs hwc,← hs.tsum_mul_tsum hw hcw]
  ring

#print axioms weightedAggregate
end SineSharpPair
