/- SPDX-License-Identifier: MIT -/
import GeneralLpTail
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61Rate Stein61AlmostEverywhere

theorem general_inner_double_summable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : ℕ → E) (hf : Summable fun i => ‖F i‖) :
    Summable (fun z : ℕ × ℕ => ⟪F z.1, F z.2⟫_ℝ) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => norm_inner_le_norm (F z.1) (F z.2))
    (hf.mul_of_nonneg hf (fun _ => norm_nonneg _) fun _ => norm_nonneg _)

theorem general_inner_tsum_eq_double_tsum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : ℕ → E) (hf : Summable fun i => ‖F i‖) :
    ⟪∑' m, F m, ∑' m, F m⟫_ℝ =
      ∑' z : ℕ × ℕ, ⟪F z.1, F z.2⟫_ℝ := by
  have hF := (Summable.of_norm hf).hasSum
  have hs := (general_inner_double_summable F hf).hasSum
  have hr (m : ℕ) : HasSum (fun j => ⟪F m, F j⟫_ℝ) ⟪F m, ∑' i, F i⟫_ℝ :=
    (innerSL ℝ (F m)).hasSum hF
  have hl : HasSum (fun j => ⟪F j, ∑' i, F i⟫_ℝ) ⟪∑' i, F i, ∑' i, F i⟫_ℝ :=
    (innerSLFlip ℝ (∑' i, F i)).hasSum hF
  exact hl.unique (hs.prod_fiberwise hr)

theorem centeredTermL2_shift_summable_norm (n M : ℕ) :
    Summable (fun m => ‖centeredTermL2 n (m+M)‖) :=
  (centeredTermL2_summable_norm n).comp_injective (fun _ _ h => Nat.add_right_cancel h)

/-- The actual Fourier-prefix error is the representative of the Hilbert
tail with precisely the same omitted modes. -/
theorem ae_centered_error_minus_prefix_L2 (n M : ℕ) (hn : 0<n) :
    (fun x => centeredSine n x - rateLimit x - centeredErrorPrefix n M x)=ᵐ[unitMeasure]
      ((∑' m,centeredTermL2 n (m+M):UnitL2):ℝ→ℝ) := by
  have hcoe : ∀ m : ℕ,(centeredTermL2 n (m+M):ℝ→ℝ)=ᵐ[unitMeasure] fun x =>
      ((4/Real.pi)*sineWeight (m+M))*(-cosTailError n ((((m+M:ℕ):ℝ)+1)*x)) := by
    intro m
    unfold centeredTermL2
    filter_upwards [Lp.coeFn_smul ((4/Real.pi)*sineWeight (m+M)) (cosineTail (m+M+1) n),
      ae_cosineTail_eq_neg_cosTailError (m+M) n] with x h₁ h₂
    rw [h₁]
    change ((4/Real.pi)*sineWeight (m+M))*(cosineTail (m+M+1) n) x=_
    rw [h₂]
  have hs : (∑' m, ‖centeredTermL2 n (m+M)‖ₑ)≠∞ :=
    tsum_enorm_ne_top_iff_summable_norm.2 (centeredTermL2_shift_summable_norm n M)
  have hform := ae_centered_error_minus_prefix n M hn
  change (fun x => centeredSine n x - rateLimit x - centeredErrorPrefix n M x)=ᵐ[unitMeasure] _ at hform
  filter_upwards [hform,Lp.coeFn_tsum hs,ae_all_iff.2 hcoe] with x h₁ h₂ h₃
  rw [h₁,h₂]
  trans ∑' m : ℕ, (-(4/Real.pi))*(sineWeight (m+M)*cosTailError n ((((m+M:ℕ):ℝ)+1)*x))
  · rw [tsum_mul_left]
  · apply tsum_congr
    intro m
    rw [h₃ m]
    ring

theorem actual_centered_tail_sq_eq_sum_inner (n M : ℕ) (hn : 0<n) :
    (∫ x, (centeredSine n x - rateLimit x - centeredErrorPrefix n M x)^2 ∂unitMeasure)=
      ∑' z : ℕ×ℕ, ⟪centeredTermL2 n (z.1+M),centeredTermL2 n (z.2+M)⟫_ℝ := by
  let F : UnitL2 := ∑' m,centeredTermL2 n (m+M)
  rw [←general_inner_tsum_eq_double_tsum _ (centeredTermL2_shift_summable_norm n M)]
  change _ = ⟪F,F⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_centered_error_minus_prefix_L2 n M hn] with x hx
  rw [hx]
  simp [pow_two,F]


#print axioms ae_centered_error_minus_prefix_L2
#print axioms actual_centered_tail_sq_eq_sum_inner
end SineSquareTail
