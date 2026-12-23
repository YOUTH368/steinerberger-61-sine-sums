/- SPDX-License-Identifier: MIT -/
import SharpPairTestExpansion
import SharpPairTestsFullJoined
import SharpPairLogWeights
import SharpPairWeightedAggregate
import SquareGridTarget
set_option warningAsError true
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace SineSquareTail
open Stein61 Stein61Fourier Stein61Global Stein61AlmostEverywhere Stein61Rate
theorem sharp_coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  unfold coeff
  have hp := Real.pi_pos
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hd : 0 < 4*((j:ℝ)+1)^2-1 := by nlinarith
  positivity

theorem sharp_coeff_log_summable :
    Summable (fun j => coeff j * Real.log ((j:ℝ)+1)) := by
  apply SineSharpPair.summable_log_weight_of_inv_square coeff (4/Real.pi) (by positivity) sharp_coeff_nonneg
  intro j
  unfold coeff
  have hj : 1≤(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd : 0<4*((j:ℝ)+1)^2-1 := by nlinarith
  rw [← div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0≤(j:ℝ)+2 by positivity)]



theorem sharp_centered_coeff (j : ℕ) : (4/Real.pi)*sineWeight j = coeff j := by
  unfold sineWeight coeff
  rw [div_mul_div_comm]
  norm_num

/-- Sharp global upper bound: no mode cutoff. Exact actual centered error
and rational-grid target. The sum involving logarithms is an absolute constant. -/
theorem actual_sharp_test_upper (n : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hLip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2*ψ x)-squareGridEval coeff ψ|
    ≤ (4*G/(n:ℝ))*(2/Real.pi)^2+
        L*pairTailL1 n*(3*(2/Real.pi)^2+
          2*(2/Real.pi)*(∑' j,coeff j*Real.log ((j:ℝ)+1))) := by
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
      apply integral_congr_ae
      filter_upwards [ae_cosineTail_eq_neg_cosTailError z.1 n,ae_cosineTail_eq_neg_cosTailError z.2 n] with x hx hy
      rw [hx,hy]
      simp only [actualTailPair,Nat.cast_succ]
      ring
    rw [hI]
    unfold SineSharpPair.reducedGridTest squareGridWeight
    simp only [zero_add]
    field_simp [hg.ne']

  let e := fun z : ℕ×ℕ =>
      (n:ℝ)*(∫ x in (0:ℝ)..1, ψ x*actualTailPair n (z.1+1) (z.2+1) x)-
        (((z.1+1).gcd (z.2+1)):ℝ)/(2*max ((z.1:ℝ)+1) ((z.2:ℝ)+1))*
        SineSharpPair.reducedGridTest ((z.1+1).gcd (z.2+1)) ψ 0
  have hE (z : ℕ×ℕ) : |e z|≤
      4*G/(n:ℝ) + L*pairTailL1 n*(3+Real.log ((z.1:ℝ)+1)+Real.log ((z.2:ℝ)+1)) := by
    simpa only [e,Nat.cast_succ] using actual_all_pair_test n (z.1+1) (z.2+1) hn (Nat.succ_pos _) (Nat.succ_pos _)
      ψ hψ hper G L hG hL hb hLip
  rw [centeredMoment_test_eq_sum n (by omega) ψ hψ G hG hb,← tsum_mul_left,squareGridEval, ← Summable.tsum_sub
    ((sharp_mixed_inner_summable _ _ (centeredTermL2_summable_norm n)
      (testMul_summable_norm n ψ hψ G hG hb)).mul_left (n:ℝ))
    (squareGridEval_summable coeff sharp_coeff_nonneg coeff_hasSum.summable ψ G hG hb)]
  change |∑' z,D z|≤_
  have hDE : D=(fun z : ℕ×ℕ=>coeff z.1*coeff z.2*e z) := by
    funext z
    exact he z
  rw [hDE]
  have hA : 0≤4*G/(n:ℝ) := by positivity
  have hB : 0≤L*pairTailL1 n := mul_nonneg hL (pairTailL1_nonneg n)
  simpa only [coeff_hasSum.tsum_eq] using (SineSharpPair.weightedAggregate coeff
      (4*G/(n:ℝ)) (L*pairTailL1 n) hA hB sharp_coeff_nonneg coeff_hasSum.summable
      sharp_coeff_log_summable e hE).2

#print axioms actual_sharp_test_upper
end SineSquareTail
