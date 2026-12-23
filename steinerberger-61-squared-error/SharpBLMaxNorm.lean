/- SPDX-License-Identifier: MIT -/
import SharpBLLimitClosed
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

/-- The alternative BL convention max(sup norm, Lipschitz seminorm)≤1. -/
def BLMaxAdmissible (ψ : ℝ→ℝ) : Prop :=
  Function.Periodic ψ 1 ∧ LipschitzWith 1 ψ ∧ ∀ x, |ψ x|≤1

def actualBLMaxValues (n : ℕ) : Set ℝ :=
  {r | ∃ ψ : ℝ→ℝ, BLMaxAdmissible ψ ∧ r=|actualBLTestError n ψ|}

def actualBLMaxNorm (n : ℕ) : ℝ := sSup (actualBLMaxValues n)

theorem actualBLMaxValues_nonempty (n : ℕ) : (actualBLMaxValues n).Nonempty :=
  ⟨_,fun _=>0,blAdmissible_unit _ blAdmissible_zero,rfl⟩

theorem actualBLMaxValues_subset (n : ℕ) : actualBLValues n⊆actualBLMaxValues n := by
  rintro r ⟨ψ,hψ,rfl⟩
  exact ⟨ψ,blAdmissible_unit ψ hψ,rfl⟩

/-- Same upper envelope holds for the larger max-norm unit ball. -/
theorem actualBLMax_uniform_upper :
    ∃ U : ℕ→ℝ, Tendsto U atTop (𝓝 sharpBLConstant) ∧
      ∀ n : ℕ, 2≤n → BddAbove (actualBLMaxValues n) ∧ blScale n*actualBLMaxNorm n≤U n := by
  obtain ⟨B,hB,hOff⟩ := actual_offdiag_uniform_vanishing 1 zero_le_one 1
  let U := fun n=>diagonalUniformBound n+B n
  have hU : Tendsto U atTop (𝓝 sharpBLConstant) := by
    simpa only [U,add_zero] using diagonalUniformBound_tendsto.add hB
  refine ⟨U,hU,?_⟩
  intro n hn
  have hs := blScale_pos n hn
  have htest (ψ : ℝ→ℝ) (hψ : BLMaxAdmissible ψ) : |blScale n*actualBLTestError n ψ|≤U n := by
    obtain ⟨hp,hL,hb⟩ := hψ
    have hLip (x y : ℝ) : |ψ x-ψ y|≤(1:ℝ)*|x-y| := by
      simpa only [Real.dist_eq,NNReal.coe_one] using hL.dist_le_mul x y
    unfold blScale actualBLTestError
    rw [← centered_scaled_test_measure n ψ 1 zero_le_one hL.continuous.measurable hb,
      centered_scaled_test_split n (by omega) ψ hL.continuous.measurable 1 zero_le_one hb]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hOff n hn ψ hL hp hb))
    simpa only [one_mul,mul_one,diagonalUniformBound] using
      (scaled_diagonal_sum_bound n hn ψ hL.continuous.measurable hp 1 1 zero_le_one zero_le_one hb hLip).2
  have hle : ∀ r∈actualBLMaxValues n, r≤U n/blScale n := by
    intro r hr
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have hh := htest ψ hψ
    rw [abs_mul,abs_of_pos hs] at hh
    exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hh)
  refine ⟨⟨_,hle⟩,?_⟩
  have hsup := csSup_le (actualBLMaxValues_nonempty n) hle
  unfold actualBLMaxNorm
  exact (mul_le_mul_of_nonneg_left hsup hs.le).trans_eq (by field_simp)

theorem actualBLNorm_le_maxNorm (n : ℕ) (hBdd : BddAbove (actualBLMaxValues n)) :
    actualBLNorm n≤actualBLMaxNorm n := by
  unfold actualBLNorm actualBLMaxNorm
  exact csSup_le (actualBLValues_nonempty n) (fun r hr=>le_csSup hBdd (actualBLMaxValues_subset n hr))

/-- Both standard BL normalization conventions have the same exact
leading constant for this problem. -/
theorem actual_BL_maxNorm_exact_limit_closed :
    Tendsto (fun n : ℕ=>((n:ℝ)/Real.log (n:ℝ))*actualBLMaxNorm n) atTop
      (𝓝 ((6-8*Real.log 2)/Real.pi^4)) := by
  rw [← sharpBLConstant_closed]
  obtain ⟨U,hU,hupper⟩ := actualBLMax_uniform_upper
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have h := actual_BL_norm_exact_limit.eventually_const_lt ha
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact hn1.trans_le (mul_le_mul_of_nonneg_left (actualBLNorm_le_maxNorm n (hupper n hn).1)
      (blScale_pos n hn).le)
  · intro b hb
    have h := hU.eventually_lt_const hb
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact (hupper n hn).2.trans_lt hn1

#print axioms actualBLMax_uniform_upper
#print axioms actual_BL_maxNorm_exact_limit_closed
end SineSharpLower
