/- SPDX-License-Identifier: MIT -/
import ActualL2TailIdentity
import WeightedCenteredCovariance
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61Rate Stein61AlmostEverywhere

/-- Actual high-frequency square-error estimate: normalized mass of the
omitted modes is O(M^(-2θ)), for every 0≤θ<3/2, uniformly in n>0. -/
theorem actual_centered_tail_sq_bound (n M : ℕ) (hn : 0<n) (hM : 0<M)
    (θ : ℝ) (hθ : 0≤θ) (hθ1 : θ<3/2) :
    (n:ℝ)*(∫ x, (centeredSine n x-rateLimit x-centeredErrorPrefix n M x)^2 ∂unitMeasure)≤
      4*(M:ℝ)^(-2*θ)*(∑' z,gcdMomentTerm θ z) := by
  let I (z : ℕ×ℕ) := (z.1+M,z.2+M)
  have hI : Function.Injective I := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a.1+M=b.1+M at h1
    change a.2+M=b.2+M at h2
    exact Prod.ext (by omega) (by omega)
  have hsum := gcdMoment_summable hθ1
  have hsum' := hsum.comp_injective hI
  have hsub : (∑' z,gcdMomentTerm θ (I z))≤∑' z,gcdMomentTerm θ z := by
    exact hsum'.tsum_le_tsum_of_inj I hI (fun z _ => gcdMomentTerm_nonneg θ z) (fun _ => le_rfl) hsum
  have hleft := (general_inner_double_summable _ (centeredTermL2_shift_summable_norm n M)).mul_left (n:ℝ)
  have hright := hsum'.mul_left (4*(M:ℝ)^(-2*θ))
  rw [actual_centered_tail_sq_eq_sum_inner n M hn,←tsum_mul_left]
  calc
    _ ≤ ∑' z,4*(M:ℝ)^(-2*θ)*gcdMomentTerm θ (I z) := by
      apply hleft.tsum_le_tsum _ hright
      intro z
      have h := (weightedCenteredTerm_inner_le_covariance hn (I z)).2
      have h' := gcdCovarianceMajorant_le_moment M hM θ hθ (I z)
        (by unfold I; omega) (by unfold I; omega)
      exact h.trans ((mul_le_mul_of_nonneg_left h' (by norm_num)).trans_eq (by simp only [Function.comp_apply]; ring))
    _ = 4*(M:ℝ)^(-2*θ)*(∑' z,gcdMomentTerm θ (I z)) := by rw [tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub (by positivity)

#print axioms coeff_le_two_inv_sq
#print axioms weightedCenteredTerm_inner_le_covariance
#print axioms ae_centered_error_minus_prefix_L2
#print axioms actual_centered_tail_sq_bound
end SineSquareTail
