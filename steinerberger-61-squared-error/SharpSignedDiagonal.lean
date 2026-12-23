/- SPDX-License-Identifier: MIT -/
import SharpSignedDecomposition
import SharpDiagonalAggregate
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

def signedDiagonalCoeff (b : ℕ→ℝ) (i : ℕ) : ℝ := b i^2/((i:ℝ)+1)

def signedBLConstant (b : ℕ→ℝ) : ℝ := (∑' i,signedDiagonalCoeff b i)/(4*Real.pi^2)

theorem signedCoeffSquare_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    Summable (fun i=>b i^2) := by
  apply (hb.mul_left (∑' i,|b i|)).of_nonneg_of_le (fun _=>sq_nonneg _)
  intro i
  have h := hb.le_tsum i (fun j _=>abs_nonneg (b j))
  rw [← sq_abs (b i),pow_two]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem signedDiagonalCoeff_summable (b : ℕ→ℝ) (hb : Summable (fun i=>|b i|)) :
    Summable (signedDiagonalCoeff b) := by
  apply (signedCoeffSquare_summable b hb).of_nonneg_of_le (fun i=>by unfold signedDiagonalCoeff; positivity)
  intro i
  unfold signedDiagonalCoeff
  exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) i])

theorem signed_scaled_diagonal_pair_abs_bound (b : ℕ→ℝ) (n : ℕ) (hn : 2≤n) (i : ℕ)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hp : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hlip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |signedScaledDiagonalPair b n ψ i|≤(4*G/Real.log (n:ℝ))*b i^2+
      (L*diagonalMomentScale n)*signedDiagonalCoeff b i := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hln : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hi : 0<(i:ℝ)+1 := by positivity
  have h := actual_diagonal_pair_test_bound n (i+1) hn (Nat.succ_pos _) ψ hψ hp G L hG hL hb hlip
  have he : rawPairTestError n ψ (i,i) =
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(cosTailError n (((i:ℝ)+1)*x))^2) -
      (1/2)*reducedGridTest (i+1) ψ 0 := by
    unfold rawPairTestError
    simp only [Nat.gcd_self,max_self,Nat.cast_succ,actualTailPair,pow_two]
    have hcoef : ((i:ℝ)+1)/(2*((i:ℝ)+1))=1/2 := by field_simp
    rw [hcoef]
  unfold signedScaledDiagonalPair
  rw [he,abs_mul,abs_of_nonneg (show 0≤b i^2*((n:ℝ)/Real.log (n:ℝ)) by positivity)]
  simp only [Nat.cast_succ] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold diagonalMomentScale signedDiagonalCoeff
  field_simp

theorem signed_scaled_diagonal_sum_bound (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|)) (n : ℕ) (hn : 2≤n)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hp : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hlip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    Summable (fun i=>|signedScaledDiagonalPair b n ψ i|) ∧
    |∑' i,signedScaledDiagonalPair b n ψ i|≤(4*G/Real.log (n:ℝ))*(∑' i,b i^2)+
      (L*diagonalMomentScale n)*(∑' i,signedDiagonalCoeff b i) := by
  let A := 4*G/Real.log (n:ℝ)
  let B := L*diagonalMomentScale n
  let C := fun i : ℕ=>A*b i^2+B*signedDiagonalCoeff b i
  have hC := ((signedCoeffSquare_summable b hSb).mul_left A).add ((signedDiagonalCoeff_summable b hSb).mul_left B)
  have h := hC.of_nonneg_of_le (fun i=>abs_nonneg (signedScaledDiagonalPair b n ψ i))
    (fun i=>signed_scaled_diagonal_pair_abs_bound b n hn i ψ hψ hp G L hG hL hb hlip)
  refine ⟨h,?_⟩
  have hnrm : Summable (fun i=>‖signedScaledDiagonalPair b n ψ i‖) := by simpa only [Real.norm_eq_abs] using h
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnrm).trans ((h.tsum_le_tsum
    (fun i=>signed_scaled_diagonal_pair_abs_bound b n hn i ψ hψ hp G L hG hL hb hlip) hC).trans_eq ?_)
  rw [Summable.tsum_add ((signedCoeffSquare_summable b hSb).mul_left A) ((signedDiagonalCoeff_summable b hSb).mul_left B),
    tsum_mul_left,tsum_mul_left]

#print axioms signedCoeffSquare_summable
#print axioms signed_scaled_diagonal_pair_abs_bound
#print axioms signed_scaled_diagonal_sum_bound
end SineSharpLower
