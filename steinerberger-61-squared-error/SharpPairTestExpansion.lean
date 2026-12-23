/- SPDX-License-Identifier: MIT -/
import CenteredSecondJoined
import SharpPairTestCLM

set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate

theorem sharp_mixed_inner_summable (F G : ℕ → UnitL2)
    (hF : Summable fun i => ‖F i‖) (hG : Summable fun i => ‖G i‖) :
    Summable (fun z : ℕ × ℕ => ⟪F z.1,G z.2⟫_ℝ) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_inner_le_norm (F z.1) (G z.2))
    (hF.mul_of_nonneg hG (fun _ => norm_nonneg _) fun _ => norm_nonneg _)

theorem sharp_mixed_inner_tsum (F G : ℕ → UnitL2)
    (hF : Summable fun i => ‖F i‖) (hG : Summable fun i => ‖G i‖) :
    ⟪∑' m,F m,∑' m,G m⟫_ℝ = ∑' z : ℕ × ℕ,⟪F z.1,G z.2⟫_ℝ := by
  have hsf := (Summable.of_norm hF).hasSum
  have hsg := (Summable.of_norm hG).hasSum
  have hs := (sharp_mixed_inner_summable F G hF hG).hasSum
  have hr (m : ℕ) : HasSum (fun j => ⟪F m,G j⟫_ℝ) ⟪F m,∑' i,G i⟫_ℝ :=
    (innerSL ℝ (F m)).hasSum hsg
  have hl : HasSum (fun j => ⟪F j,∑' i,G i⟫_ℝ) ⟪∑' i,F i,∑' i,G i⟫_ℝ :=
    (innerSLFlip ℝ (∑' i,G i)).hasSum hsf
  exact hl.unique (hs.prod_fiberwise hr)

theorem testMul_summable_norm (n : ℕ) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    Summable fun j => ‖testMulCLM ψ hψ G hG hb (centeredTermL2 n j)‖ := by
  apply ((centeredTermL2_summable_norm n).mul_left ‖testMulCLM ψ hψ G hG hb‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => (testMulCLM ψ hψ G hG hb).le_opNorm _)

theorem centeredMoment_test_eq_sum (n : ℕ) (hn : 0 < n) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    (∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2 * ψ x) =
      ∑' z : ℕ × ℕ, ⟪centeredTermL2 n z.1,testMulCLM ψ hψ G hG hb (centeredTermL2 n z.2)⟫_ℝ := by
  let F : UnitL2 := ∑' m, centeredTermL2 n m
  have hg : (∑' m, testMulCLM ψ hψ G hG hb (centeredTermL2 n m)) = testMulCLM ψ hψ G hG hb F :=
    ((testMulCLM ψ hψ G hG hb).hasSum (Summable.of_norm (centeredTermL2_summable_norm n)).hasSum).tsum_eq
  rw [← sharp_mixed_inner_tsum _ _ (centeredTermL2_summable_norm n) (testMul_summable_norm n ψ hψ G hG hb), hg]
  change _ = ⟪F,testMulCLM ψ hψ G hG hb F⟫_ℝ
  rw [inner_testMulCLM, intervalIntegral.integral_of_le zero_le_one]
  change (∫ x, (centeredSine n x-rateLimit x)^2 * ψ x ∂unitMeasure) = _
  apply integral_congr_ae
  filter_upwards [ae_centeredError_eq_weighted_cosineTail n hn] with x hx
  rw [hx]
  simp [pow_two,F]



#print axioms centeredMoment_test_eq_sum
end SineSquareTail
