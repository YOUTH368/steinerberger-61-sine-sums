/- SPDX-License-Identifier: MIT -/
import SharpSignedBLLimit
import SharpBLMaxNorm
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

def signedBLMaxValues (b : ℕ→ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ ψ : ℝ→ℝ, BLMaxAdmissible ψ ∧ r=|signedBLTestError b n ψ|}

def signedBLMaxNorm (b : ℕ→ℝ) (n : ℕ) : ℝ := sSup (signedBLMaxValues b n)

theorem signedBLMaxValues_nonempty (b : ℕ→ℝ) (n : ℕ) :
    (signedBLMaxValues b n).Nonempty :=
  ⟨_,fun _=>0,blAdmissible_unit _ blAdmissible_zero,rfl⟩

theorem signedBLMaxValues_subset (b : ℕ→ℝ) (n : ℕ) :
    signedBLValues b n⊆signedBLMaxValues b n := by
  rintro r ⟨ψ,hψ,rfl⟩
  exact ⟨ψ,blAdmissible_unit ψ hψ,rfl⟩

theorem signedBLMax_uniform_upper (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) :
    ∃ U : ℕ→ℝ, Tendsto U atTop (𝓝 (signedBLConstant b)) ∧
      ∀ n : ℕ, 2≤n → BddAbove (signedBLMaxValues b n) ∧
        blScale n*signedBLMaxNorm b n≤U n := by
  obtain ⟨B,hB,hOff⟩ := signed_offdiag_uniform_vanishing b hSb hLb 1 zero_le_one 1
  let U := fun n=>signedDiagonalUniformBound b n+B n
  have hU : Tendsto U atTop (𝓝 (signedBLConstant b)) := by
    simpa only [U,add_zero] using (signedDiagonalUniformBound_tendsto b).add hB
  refine ⟨U,hU,?_⟩
  intro n hn
  have hs := blScale_pos n hn
  have htest (ψ : ℝ→ℝ) (hψ : BLMaxAdmissible ψ) :
      |blScale n*signedBLTestError b n ψ|≤U n := by
    obtain ⟨hp,hL,hb⟩ := hψ
    have hLip (x y : ℝ) : |ψ x-ψ y|≤(1:ℝ)*|x-y| := by
      simpa only [Real.dist_eq,NNReal.coe_one] using hL.dist_le_mul x y
    change |signedCenteredScaledTestError b n ψ|≤_
    rw [signed_centered_scaled_test_split b hSb n ψ hL.continuous.measurable 1 zero_le_one hb]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hOff n hn ψ hL hp hb))
    simpa only [one_mul,mul_one,signedDiagonalUniformBound] using
      (signed_scaled_diagonal_sum_bound b hSb n hn ψ hL.continuous.measurable hp 1 1 zero_le_one zero_le_one hb hLip).2
  have hle : ∀ r∈signedBLMaxValues b n, r≤U n/blScale n := by
    intro r hr
    obtain ⟨ψ,hψ,rfl⟩ := hr
    have hh := htest ψ hψ
    rw [abs_mul,abs_of_pos hs] at hh
    exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hh)
  refine ⟨⟨_,hle⟩,?_⟩
  have hsup := csSup_le (signedBLMaxValues_nonempty b n) hle
  unfold signedBLMaxNorm
  exact (mul_le_mul_of_nonneg_left hsup hs.le).trans_eq (by field_simp)

theorem signedBLNorm_le_maxNorm (b : ℕ→ℝ) (n : ℕ)
    (hBdd : BddAbove (signedBLMaxValues b n)) :
    signedBLNorm b n≤signedBLMaxNorm b n := by
  unfold signedBLNorm signedBLMaxNorm
  exact csSup_le (signedBLValues_nonempty b n) (fun r hr=>le_csSup hBdd (signedBLMaxValues_subset b n hr))

/-- Signed-weight sharp BL functional asymptotic for the alternative max convention. -/
theorem signed_BL_maxNorm_exact_limit (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|))
    (hLb : Summable (fun i=>|b i| *Real.log ((i:ℝ)+1))) :
    Tendsto (fun n : ℕ=>blScale n*signedBLMaxNorm b n) atTop
      (𝓝 (signedBLConstant b)) := by
  obtain ⟨U,hU,hupper⟩ := signedBLMax_uniform_upper b hSb hLb
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have h := (signed_BL_norm_exact_limit b hSb hLb).eventually_const_lt ha
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact hn1.trans_le (mul_le_mul_of_nonneg_left (signedBLNorm_le_maxNorm b n (hupper n hn).1)
      (blScale_pos n hn).le)
  · intro a ha
    have h := hU.eventually_lt_const ha
    filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn1 hn
    exact (hupper n hn).2.trans_lt hn1

#print axioms signedBLMax_uniform_upper
#print axioms signed_BL_maxNorm_exact_limit
end SineSharpLower
