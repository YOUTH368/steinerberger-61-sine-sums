/- SPDX-License-Identifier: MIT -/
import SharpBLUpper
import SharpBLGridPrefix
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set Finset intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- The abstract three properties of the omitted diagonal tail used in
the final squeeze. The actual masked-tail theorem supplies all three. -/
def BLDiagonalTailControl (T : ℕ→ℕ→ℝ) (C : ℕ→ℝ) : Prop :=
  (∀ (M n : ℕ), 2≤n → ∀ ψ : ℝ→ℝ, Measurable ψ → Function.Periodic ψ 1 →
      (∀ x, |ψ x|≤1) → (∀ x y, |ψ x-ψ y|≤|x-y|) →
      |(∑' i,scaledDiagonalPair n ψ i)-∑ i∈Finset.range (M+1),scaledDiagonalPair n ψ i|≤T M n) ∧
  (∀ M : ℕ, Tendsto (T M) atTop (𝓝 (C M))) ∧ Tendsto C atTop (𝓝 0)

def gridLowerEnvelope (T : ℕ→ℕ→ℝ) (B : ℕ→ℝ) (M n : ℕ) : ℝ :=
  gridPrefixValue M n-T M n-B n

theorem gridLowerEnvelope_tendsto (T : ℕ→ℕ→ℝ) (C : ℕ→ℝ)
    (hT : BLDiagonalTailControl T C) (B : ℕ→ℝ) (hB : BLOffdiagEnvelope B) (M : ℕ) :
    Tendsto (gridLowerEnvelope T B M) atTop (𝓝 (gridPrefixLimit M-C M)) := by
  have h := ((gridPrefixValue_tendsto M).sub (hT.2.1 M)).sub hB.1
  unfold gridLowerEnvelope
  simpa only [sub_zero,Pi.sub_def] using h

theorem gridLowerLimit_tendsto (T : ℕ→ℕ→ℝ) (C : ℕ→ℝ) (hT : BLDiagonalTailControl T C) :
    Tendsto (fun M=>gridPrefixLimit M-C M) atTop (𝓝 sharpBLConstant) := by
  simpa only [sub_zero] using gridPrefixLimit_tendsto.sub hT.2.2

theorem centered_scaled_grid_lower (T : ℕ→ℕ→ℝ) (C : ℕ→ℝ)
    (hT : BLDiagonalTailControl T C) (B : ℕ→ℝ) (hB : BLOffdiagEnvelope B)
    (M n : ℕ) (hn : 2≤n) :
    gridLowerEnvelope T B M n≤centeredScaledTestError n (normalizedGridTest M) := by
  let ψ := normalizedGridTest M
  have hadm : BLAdmissible ψ := normalizedGridTest_admissible M
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hadm
  have hLip (x y : ℝ) : |ψ x-ψ y|≤|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hL.dist_le_mul x y
  have htail := hT.1 M n hn ψ hL.continuous.measurable hp hb hLip
  have hoff := hB.2 n hn ψ hadm
  change gridPrefixValue M n-T M n-B n≤centeredScaledTestError n ψ
  rw [centered_scaled_test_split n (by omega) ψ hL.continuous.measurable 1 zero_le_one hb]
  unfold gridPrefixValue
  change (∑ i∈Finset.range (M+1),scaledDiagonalPair n ψ i)-T M n-B n≤_
  have htail' := (abs_le.mp htail).1
  have hoff' := (abs_le.mp hoff).1
  linarith only [htail',hoff']

theorem actualBLNorm_scaled_lower (T : ℕ→ℕ→ℝ) (C : ℕ→ℝ)
    (hT : BLDiagonalTailControl T C) (B : ℕ→ℝ) (hB : BLOffdiagEnvelope B) (M n : ℕ) (hn : 2≤n) :
    gridLowerEnvelope T B M n≤blScale n*actualBLNorm n :=
  (centered_scaled_grid_lower T C hT B hB M n hn).trans
    (scaled_test_le_actualBLNorm n hn (normalizedGridTest M) (normalizedGridTest_admissible M)
      (actualBLNorm_scaled_upper B hB n hn).1)

/-- Final exact BL norm squeeze, requiring only the actual diagonal-tail
bound and its two limits. -/
theorem actual_BL_norm_limit_of_tail (T : ℕ→ℕ→ℝ) (C : ℕ→ℝ) (hT : BLDiagonalTailControl T C) :
    Tendsto (fun n : ℕ=>blScale n*actualBLNorm n) atTop (𝓝 sharpBLConstant) := by
  obtain ⟨B,hB⟩ := blOffdiagEnvelope_exists
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨M,hM⟩ := ((gridLowerLimit_tendsto T C hT).eventually_const_lt ha).exists
    have h := (gridLowerEnvelope_tendsto T C hT B hB M).eventually_const_lt hM
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact hn1.trans_le (actualBLNorm_scaled_lower T C hT B hB M n hn)
  · intro b hb
    have h := (actualBLNorm_upper_envelope_tendsto B hB).eventually_lt_const hb
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact (actualBLNorm_scaled_upper B hB n hn).2.trans_lt hn1

#print axioms actual_BL_norm_limit_of_tail
#print axioms centered_scaled_grid_lower
#print axioms actualBLNorm_scaled_lower
end SineSharpLower
