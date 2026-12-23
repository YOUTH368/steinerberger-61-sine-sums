/- SPDX-License-Identifier: MIT -/
import SharpSignedGroupedMeasure
import SharpSignedGroupedStrictAtom
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set
namespace SineSharpLower
open SineSquareTail
/-- Positive exact total mass of the true grouped atomic law. -/
def signedGroupedTotalMass (b : ℕ→ℝ) : ℝ :=
  ∫ _ : ℝ,(1:ℝ) ∂signedGroupedGridMeasure b

theorem signedGroupedTotalMass_eq_sum (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    signedGroupedTotalMass b=∑' r : GroupedGridPoint,groupedSignedMass b r := by
  unfold signedGroupedTotalMass
  rw [signedGroupedGridMeasure_integral b hb _ 1 zero_le_one (fun _=>by norm_num),
    signedGridEval_eq_grouped_tsum b hb _ 1 zero_le_one (fun _=>by norm_num)]
  simp only [mul_one]

theorem signedGroupedTotalMass_pos (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|))
    (hNZ : ∃ i,b i≠0) : 0<signedGroupedTotalMass b := by
  rw [signedGroupedTotalMass_eq_sum b hb]
  exact (groupedGridZero_mass_pos b hb hNZ).trans_le
    ((groupedSignedMass_abs_summable b hb).of_abs.le_tsum groupedGridZero
      (fun r _=>groupedSignedMass_kernel_nonneg b hb r))

theorem signedGroupedTotalMass_eq_real_univ (b : ℕ→ℝ) :
    signedGroupedTotalMass b=(signedGroupedGridMeasure b).real univ := by
  unfold signedGroupedTotalMass
  rw [MeasureTheory.integral_const,smul_eq_mul,mul_one]

#print axioms signedGroupedTotalMass_pos
end SineSharpLower
