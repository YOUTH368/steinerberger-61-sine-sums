/- SPDX-License-Identifier: MIT -/
import SharpSignedL2Identity
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral Finset
open scoped InnerProductSpace
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier Stein61Global Stein61AlmostEverywhere SineSquareTail SineSharpPair
def signedCenteredScaledTestError (b : ℕ→ℝ) (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ((n:ℝ)/Real.log (n:ℝ))*((n:ℝ)*(∫ x in (0:ℝ)..1,(signedTailError b n x)^2*ψ x)-
    squareGridEval b ψ)

def signedScaledAllPair (b : ℕ→ℝ) (n : ℕ) (ψ : ℝ→ℝ) (z : ℕ×ℕ) : ℝ :=
  b z.1*b z.2*((n:ℝ)/Real.log (n:ℝ))*rawPairTestError n ψ z

/-- Exact all-frequency identity, no periodicity or Lipschitz assumption. -/
theorem signed_centered_scaled_test_eq_tsum (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hGψ : ∀ x, |ψ x|≤G) :
    Summable (signedScaledAllPair b n ψ) ∧ signedCenteredScaledTestError b n ψ=∑' z,signedScaledAllPair b n ψ z := by
  let D := fun z : ℕ×ℕ => (n:ℝ)*⟪signedTailTermL2 b n z.1,testMulCLM ψ hψ G hG hGψ (signedTailTermL2 b n z.2)⟫_ℝ -
    squareGridWeight b z * ∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)),
      ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))
  have he (z : ℕ×ℕ) : D z = b z.1 * b z.2 *
      ((n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n (z.1+1) (z.2+1) x)-
        (((z.1+1).gcd (z.2+1)):ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))*
        SineSharpPair.reducedGridTest ((z.1+1).gcd (z.2+1)) ψ 0) := by
    have hg : (0:ℝ)<((z.1+1).gcd (z.2+1):ℕ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
    unfold D signedTailTermL2
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_testMulCLM]
    have hI : (∫ x, cosineTail (z.1+1) n x * cosineTail (z.2+1) n x * ψ x ∂unitMeasure) =
      ∫ x in (0:ℝ)..1, ψ x*actualTailPair n (z.1+1) (z.2+1) x := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      change _=∫ x, ψ x*actualTailPair n (z.1+1) (z.2+1) x ∂unitMeasure
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_cosineTail_eq_neg_cosTailError z.1 n,ae_cosineTail_eq_neg_cosTailError z.2 n] with x hx hy
      rw [hx,hy]
      simp only [actualTailPair,Nat.cast_succ]
      ring
    rw [hI]
    unfold SineSharpPair.reducedGridTest squareGridWeight
    simp only [zero_add]
    field_simp [hg.ne']


  have hDE : D=(fun z : ℕ×ℕ=>b z.1*b z.2*rawPairTestError n ψ z) := by
    funext z
    exact he z
  have hF := signedTailTermL2_summable_norm b hb n
  have hGnorm : Summable fun j => ‖testMulCLM ψ hψ G hG hGψ (signedTailTermL2 b n j)‖ := by
    apply (hF.mul_left ‖testMulCLM ψ hψ G hG hGψ‖).of_nonneg_of_le (fun _=>norm_nonneg _)
    exact fun j=>(testMulCLM ψ hψ G hG hGψ).le_opNorm _
  have hS : Summable D := by
    unfold D
    exact (((sharp_mixed_inner_summable _ _ hF
      hGnorm).mul_left (n:ℝ)).sub
      (signedGridEval_summable b hb ψ G hG hGψ))
  have hscaled : signedScaledAllPair b n ψ=(fun z=>((n:ℝ)/Real.log (n:ℝ))*D z) := by
    funext z
    unfold signedScaledAllPair
    rw [hDE]
    ring
  refine ⟨hscaled ▸ hS.mul_left _,?_⟩
  unfold signedCenteredScaledTestError
  rw [signedTailMoment_test_eq_sum b hb n ψ hψ G hG hGψ,← tsum_mul_left,squareGridEval, ← Summable.tsum_sub
    ((sharp_mixed_inner_summable _ _ hF
      hGnorm).mul_left (n:ℝ))
    (signedGridEval_summable b hb ψ G hG hGψ)]
  change ((n:ℝ)/Real.log (n:ℝ))*(∑' z,D z)=_
  rw [hscaled,tsum_mul_left]

/-- Separate the true diagonal and off-diagonal sums, exactly. -/
def signedScaledDiagonalPair (b : ℕ→ℝ) (n : ℕ) (ψ : ℝ→ℝ) (i : ℕ) : ℝ :=
  b i^2*((n:ℝ)/Real.log (n:ℝ))*rawPairTestError n ψ (i,i)

theorem signed_centered_scaled_test_split (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) (n : ℕ) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hGψ : ∀ x, |ψ x|≤G) :
    signedCenteredScaledTestError b n ψ=(∑' i,signedScaledDiagonalPair b n ψ i)+(∑' z,signedScaledOffdiagPair b n ψ z) := by
  obtain ⟨hS,hE⟩ := signed_centered_scaled_test_eq_tsum b hb n ψ hψ G hG hGψ
  let D := fun z : ℕ×ℕ=>if z.1=z.2 then signedScaledAllPair b n ψ z else 0
  have hD : Summable D := by
    have he : D=({z : ℕ×ℕ | z.1=z.2}:Set (ℕ×ℕ)).indicator (signedScaledAllPair b n ψ) := by
      funext z
      by_cases hz : z.1=z.2 <;> simp [D,Set.indicator,hz]
    rw [he]
    exact hS.indicator _
  have hO : Summable (signedScaledOffdiagPair b n ψ) := by
    have he : signedScaledOffdiagPair b n ψ=({z : ℕ×ℕ | z.1≠z.2}:Set (ℕ×ℕ)).indicator (signedScaledAllPair b n ψ) := by
      funext z
      by_cases hz : z.1=z.2 <;> simp [signedScaledOffdiagPair,signedScaledAllPair,Set.indicator,hz]
    rw [he]
    exact hS.indicator _
  have hsplit : signedScaledAllPair b n ψ=(fun z=>D z+signedScaledOffdiagPair b n ψ z) := by
    funext z
    by_cases hz : z.1=z.2 <;> simp [D,signedScaledOffdiagPair,signedScaledAllPair,hz]
  have hdiag : ∑' z,D z=∑' i,signedScaledDiagonalPair b n ψ i := by
    rw [hD.tsum_prod]
    apply tsum_congr
    intro i
    rw [tsum_eq_single i]
    · simp [D,signedScaledAllPair,signedScaledDiagonalPair,pow_two]
    · intro j hj
      simp [D,Ne.symm hj]
  rw [hE,hsplit,Summable.tsum_add hD hO,hdiag]

#print axioms signed_centered_scaled_test_eq_tsum
#print axioms signed_centered_scaled_test_split
end SineSharpLower
