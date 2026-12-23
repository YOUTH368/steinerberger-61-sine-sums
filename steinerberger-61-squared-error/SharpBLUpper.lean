/- SPDX-License-Identifier: MIT -/
import SharpBLNormBase
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- Unweighted common majorant for the true off-diagonal series on the
entire sum-norm test class. -/
def BLOffdiagEnvelope (B : ℕ→ℝ) : Prop :=
  Tendsto B atTop (𝓝 0) ∧ ∀ n : ℕ, 2≤n → ∀ ψ : ℝ→ℝ,
    BLAdmissible ψ → |∑' z,scaledOffdiagPair n ψ z|≤B n

theorem blOffdiagEnvelope_exists : ∃ B : ℕ→ℝ, BLOffdiagEnvelope B := by
  obtain ⟨B,hB,h⟩ := actual_offdiag_uniform_vanishing 1 zero_le_one 1
  refine ⟨B,hB,?_⟩
  intro n hn ψ hψ
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hψ
  exact h n hn ψ hL hp hb

def diagonalUniformBound (n : ℕ) : ℝ :=
  (4/Real.log (n:ℝ))*(∑' i,coeff i^2)+diagonalMomentScale n*(∑' i,sharpDiagonalCoeff i)

theorem diagonalMomentScale_nonneg (n : ℕ) (hn : 2≤n) : 0≤diagonalMomentScale n := by
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  unfold diagonalMomentScale
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg zero_le_one (fun x _=>mul_nonneg (circleGap_bounds x).1 (sq_nonneg _))

theorem diagonalUniformBound_tendsto : Tendsto diagonalUniformBound atTop (𝓝 sharpBLConstant) := by
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop hlog
  have h1 := hzero.mul_const (∑' i,coeff i^2)
  have h2 := diagonal_circle_limit.mul_const (∑' i,sharpDiagonalCoeff i)
  have he : (1/(4*Real.pi^2))*(∑' i,sharpDiagonalCoeff i)=sharpBLConstant := by unfold sharpBLConstant; ring
  rw [← he]
  convert h1.add h2 using 1
  · rfl
  · simp

theorem centered_scaled_uniform_test_upper (B : ℕ→ℝ) (hB : BLOffdiagEnvelope B)
    (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ) (hψ : BLAdmissible ψ) :
    |centeredScaledTestError n ψ|≤diagonalUniformBound n+B n := by
  obtain ⟨hp,hL,hb⟩ := blAdmissible_unit ψ hψ
  have hLip (x y : ℝ) : |ψ x-ψ y|≤(1:ℝ)*|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one] using hL.dist_le_mul x y
  rw [centered_scaled_test_split n (by omega) ψ hL.continuous.measurable 1 zero_le_one hb]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hB.2 n hn ψ hψ))
  simpa only [one_mul,mul_one,diagonalUniformBound] using
    (scaled_diagonal_sum_bound n hn ψ hL.continuous.measurable hp 1 1 zero_le_one zero_le_one hb hLip).2

/-- Genuine scaled BL supremum upper bound, valid in the whole
sum-norm test class. -/
theorem actualBLNorm_scaled_upper (B : ℕ→ℝ) (hB : BLOffdiagEnvelope B)
    (n : ℕ) (hn : 2≤n) :
    BddAbove (actualBLValues n) ∧ blScale n*actualBLNorm n≤diagonalUniformBound n+B n :=
  actualBLNorm_le_of_scaled_bound n hn _ (fun ψ hψ=>centered_scaled_uniform_test_upper B hB n hn ψ hψ)

theorem actualBLNorm_upper_envelope_tendsto (B : ℕ→ℝ) (hB : BLOffdiagEnvelope B) :
    Tendsto (fun n=>diagonalUniformBound n+B n) atTop (𝓝 sharpBLConstant) := by
  simpa using diagonalUniformBound_tendsto.add hB.1

#print axioms blOffdiagEnvelope_exists
#print axioms diagonalUniformBound_tendsto
#print axioms actualBLNorm_scaled_upper
#print axioms actualBLNorm_upper_envelope_tendsto
end SineSharpLower
