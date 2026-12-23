/- SPDX-License-Identifier: MIT -/
import SharpDiagonalAggregate
import SquareGridMeasure
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral Finset
open scoped InnerProductSpace
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier Stein61Global Stein61AlmostEverywhere SineSquareTail SineSharpPair SineGeneralP

/-- The actual centered squared-error tested against the exact limiting
atomic grid measure, scaled on the n/log n convergence scale. -/
def centeredScaledTestError (n : ℕ) (ψ : ℝ→ℝ) : ℝ :=
  ((n:ℝ)/Real.log (n:ℝ))*((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x)-
    squareGridEval coeff ψ)

def scaledAllPair (n : ℕ) (ψ : ℝ→ℝ) (z : ℕ×ℕ) : ℝ :=
  coeff z.1*coeff z.2*((n:ℝ)/Real.log (n:ℝ))*rawPairTestError n ψ z

/-- Exact all-frequency identity, no periodicity or Lipschitz assumption. -/
theorem centered_scaled_test_eq_tsum (n : ℕ) (hn : 0<n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    Summable (scaledAllPair n ψ) ∧ centeredScaledTestError n ψ=∑' z,scaledAllPair n ψ z := by
  let D := fun z : ℕ×ℕ => (n:ℝ)*⟪centeredTermL2 n z.1,testMulCLM ψ hψ G hG hb (centeredTermL2 n z.2)⟫_ℝ -
    squareGridWeight coeff z * ∑ r ∈ Finset.range ((z.1+1).gcd (z.2+1)),
      ψ ((r:ℝ)/((z.1+1).gcd (z.2+1):ℕ))
  have he (z : ℕ×ℕ) : D z = coeff z.1 * coeff z.2 *
      ((n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n (z.1+1) (z.2+1) x)-
        (((z.1+1).gcd (z.2+1)):ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))*
        SineSharpPair.reducedGridTest ((z.1+1).gcd (z.2+1)) ψ 0) := by
    have hg : (0:ℝ)<((z.1+1).gcd (z.2+1):ℕ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left (z.2+1) (Nat.succ_pos z.1)
    unfold D centeredTermL2
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      sharp_centered_coeff, sharp_centered_coeff, inner_testMulCLM]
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


  have hDE : D=(fun z : ℕ×ℕ=>coeff z.1*coeff z.2*rawPairTestError n ψ z) := by
    funext z
    exact he z
  have hS : Summable D := by
    unfold D
    exact (((sharp_mixed_inner_summable _ _ (centeredTermL2_summable_norm n)
      (testMul_summable_norm n ψ hψ G hG hb)).mul_left (n:ℝ)).sub
      (squareGridEval_summable coeff sharp_coeff_nonneg coeff_hasSum.summable ψ G hG hb))
  have hscaled : scaledAllPair n ψ=(fun z=>((n:ℝ)/Real.log (n:ℝ))*D z) := by
    funext z
    unfold scaledAllPair
    rw [hDE]
    ring
  refine ⟨hscaled ▸ hS.mul_left _,?_⟩
  unfold centeredScaledTestError
  rw [centeredMoment_test_eq_sum n hn ψ hψ G hG hb,← tsum_mul_left,squareGridEval, ← Summable.tsum_sub
    ((sharp_mixed_inner_summable _ _ (centeredTermL2_summable_norm n)
      (testMul_summable_norm n ψ hψ G hG hb)).mul_left (n:ℝ))
    (squareGridEval_summable coeff sharp_coeff_nonneg coeff_hasSum.summable ψ G hG hb)]
  change ((n:ℝ)/Real.log (n:ℝ))*(∑' z,D z)=_
  rw [hscaled,tsum_mul_left]

/-- Separate the true diagonal and off-diagonal sums, exactly. -/
theorem centered_scaled_test_split (n : ℕ) (hn : 0<n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x, |ψ x|≤G) :
    centeredScaledTestError n ψ=(∑' i,scaledDiagonalPair n ψ i)+(∑' z,scaledOffdiagPair n ψ z) := by
  obtain ⟨hS,hE⟩ := centered_scaled_test_eq_tsum n hn ψ hψ G hG hb
  let D := fun z : ℕ×ℕ=>if z.1=z.2 then scaledAllPair n ψ z else 0
  have hD : Summable D := by
    have he : D=({z : ℕ×ℕ | z.1=z.2}:Set (ℕ×ℕ)).indicator (scaledAllPair n ψ) := by
      funext z
      by_cases hz : z.1=z.2 <;> simp [D,Set.indicator,hz]
    rw [he]
    exact hS.indicator _
  have hO : Summable (scaledOffdiagPair n ψ) := by
    have he : scaledOffdiagPair n ψ=({z : ℕ×ℕ | z.1≠z.2}:Set (ℕ×ℕ)).indicator (scaledAllPair n ψ) := by
      funext z
      by_cases hz : z.1=z.2 <;> simp [scaledOffdiagPair,scaledAllPair,Set.indicator,hz]
    rw [he]
    exact hS.indicator _
  have hsplit : scaledAllPair n ψ=(fun z=>D z+scaledOffdiagPair n ψ z) := by
    funext z
    by_cases hz : z.1=z.2 <;> simp [D,scaledOffdiagPair,scaledAllPair,hz]
  have hdiag : ∑' z,D z=∑' i,scaledDiagonalPair n ψ i := by
    rw [hD.tsum_prod]
    apply tsum_congr
    intro i
    rw [tsum_eq_single i]
    · simp [D,scaledAllPair,scaledDiagonalPair,pow_two]
    · intro j hj
      simp [D,Ne.symm hj]
  rw [hE,hsplit,Summable.tsum_add hD hO,hdiag]

/-- The same identity is the actual BL error against the atomic measure,
not merely a formal target series. -/
theorem centered_scaled_test_measure (n : ℕ) (ψ : ℝ→ℝ) (G : ℝ) (hG : 0≤G)
    (_hψ : Measurable ψ) (hb : ∀ x, |ψ x|≤G) :
    centeredScaledTestError n ψ=((n:ℝ)/Real.log (n:ℝ))*
      ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x)-
        (∫ x,ψ x ∂squareGridMeasure coeff)) := by
  unfold centeredScaledTestError
  rw [squareGridMeasure_integral coeff sharp_coeff_nonneg coeff_hasSum.summable ψ G hG hb]

#print axioms centered_scaled_test_eq_tsum
#print axioms centered_scaled_test_split
#print axioms centered_scaled_test_measure
end SineSharpLower
