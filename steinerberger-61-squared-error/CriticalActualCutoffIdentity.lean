/- SPDX-License-Identifier: MIT -/
import CriticalActualPairCutoff
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Interval InnerProductSpace BigOperators
namespace CriticalOriginalConstant
open SineSquareTail Stein61 Stein61Rate Stein61Fourier Stein61Global Stein61AlmostEverywhere

theorem critical_actual_test_eq_pair_sum (n : ℕ) (hn : 0<n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    (n:ℝ)*(∫ x in (0:ℝ)..1, (centeredSine n x-rateLimit x)^2*ψ x)-squareGridEval coeff ψ =
      ∑' z,coeff z.1*coeff z.2*criticalPairError n ψ z := by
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

  rw [centeredMoment_test_eq_sum n (by omega) ψ hψ G hG hb,← tsum_mul_left,squareGridEval, ← Summable.tsum_sub
    ((sharp_mixed_inner_summable _ _ (centeredTermL2_summable_norm n)
      (testMul_summable_norm n ψ hψ G hG hb)).mul_left (n:ℝ))
    (squareGridEval_summable coeff sharp_coeff_nonneg coeff_hasSum.summable ψ G hG hb)]
  change (∑' z,D z)=_
  apply tsum_congr
  exact he

theorem critical_actual_scaled_test_eq_pair_sum (n : ℕ) (hn : 0<n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (G : ℝ) (hG : 0≤G) (hb : ∀ x,|ψ x|≤G) :
    ((n:ℝ)/Real.log n)*
      ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x)-squareGridEval coeff ψ) =
      ∑' z,critScaledPair n ψ z := by
  rw [critical_actual_test_eq_pair_sum n hn ψ hψ G hG hb,←tsum_mul_left]
  apply tsum_congr
  intro z
  unfold critScaledPair
  ring

theorem pair_tail_eq_tsum_sub_front (w f : ℕ×ℕ→ℝ) (hw : Summable w)
    (hw0 : ∀ z,0≤w z) (hf : ∀ z,|f z|≤w z) (M : ℕ) :
    (∑' z,f z)-(∑ z∈(range M).product (range M),f z)=∑' z,pairTail f M z := by
  let front (z : ℕ×ℕ) := if z.1<M ∧ z.2<M then f z else 0
  let R := (range M).product (range M)
  have hzero (z : ℕ×ℕ) (hz : z∉R) : front z=0 := by
    unfold front R at *
    apply if_neg
    intro hz'
    exact hz (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz'.1,Finset.mem_range.mpr hz'.2⟩)
  have hfront : Summable front := summable_of_ne_finset_zero (s:=R) hzero
  have htail : Summable (pairTail f M) := by
    have hs := pairTail_summable w hw hw0 M
    apply Summable.of_norm
    apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro z
    rw [Real.norm_eq_abs]
    unfold pairTail
    split <;> simp_all
  have he : (fun z=>front z+pairTail f M z)=f := by
    funext z
    unfold front pairTail
    split <;> simp_all
  have h := hfront.tsum_add htail
  rw [he,tsum_eq_sum (s:=R) hzero] at h
  have hs : (∑ z∈R,front z)=∑ z∈R,f z := by
    apply sum_congr rfl
    intro z hz
    unfold front R at *
    apply if_pos
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    exact ⟨Finset.mem_range.mp h₁,Finset.mem_range.mp h₂⟩
  rw [hs] at h
  linarith

/-- Exact full actual tested error and finite pair-rectangle approximation,
uniformly controlled at critical logarithmic scale. -/
theorem critical_actual_test_cutoff (n M : ℕ) (hn : 2≤n) (ψ : ℝ→ℝ)
    (hψ : Measurable ψ) (hp : Function.Periodic ψ 1) (hb : ∀ x,|ψ x|≤1)
    (hL : ∀ x y,|ψ x-ψ y|≤|x-y|) :
    |((n:ℝ)/Real.log n)*
      ((n:ℝ)*(∫ x in (0:ℝ)..1,(centeredSine n x-rateLimit x)^2*ψ x)-squareGridEval coeff ψ)
      -(∑ z∈(range M).product (range M),critScaledPair n ψ z)| ≤
        ∑' z,pairTail critWeight M z := by
  rw [critical_actual_scaled_test_eq_pair_sum n (by omega) ψ hψ 1 (by norm_num) hb,
    pair_tail_eq_tsum_sub_front critWeight (critScaledPair n ψ) critWeight_summable critWeight_nonneg
      (critScaledPair_bound n hn ψ hψ hp hb hL) M]
  exact actual_critical_pair_cutoff n M hn ψ hψ hp hb hL

#print axioms critical_actual_test_eq_pair_sum
#print axioms critical_actual_scaled_test_eq_pair_sum
#print axioms critical_actual_test_cutoff
end CriticalOriginalConstant
