/- SPDX-License-Identifier: MIT -/
import SharpOffdiagUniform
import SharpDiagonalWeightedBoundJoined
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair SineGeneralP

def scaledDiagonalPair (n : ℕ) (ψ : ℝ→ℝ) (i : ℕ) : ℝ :=
  coeff i^2*((n:ℝ)/Real.log (n:ℝ))*rawPairTestError n ψ (i,i)

def diagonalMomentScale (n : ℕ) : ℝ :=
  (n:ℝ)^2/Real.log (n:ℝ)*(∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2)

theorem sharpCoeffSquare_summable : Summable (fun i : ℕ=>coeff i^2) := by
  have hs := coeff_hasSum.summable
  apply (hs.mul_left (2/Real.pi)).of_nonneg_of_le (fun i=>sq_nonneg _) 
  intro i
  have hcb : coeff i≤2/Real.pi := by
    rw [← coeff_hasSum.tsum_eq]
    exact hs.le_tsum i (fun j _=>sharp_coeff_nonneg j)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hcb (sharp_coeff_nonneg i)

theorem scaled_diagonal_pair_abs_bound (n : ℕ) (hn : 2≤n) (i : ℕ)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hp : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hlip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |scaledDiagonalPair n ψ i|≤(4*G/Real.log (n:ℝ))*coeff i^2+
      (L*diagonalMomentScale n)*sharpDiagonalCoeff i := by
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
  unfold scaledDiagonalPair
  rw [he,abs_mul,abs_of_nonneg (show 0≤coeff i^2*((n:ℝ)/Real.log (n:ℝ)) by positivity)]
  simp only [Nat.cast_succ] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold diagonalMomentScale sharpDiagonalCoeff
  field_simp

theorem scaled_diagonal_sum_bound (n : ℕ) (hn : 2≤n)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hp : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hb : ∀ x, |ψ x|≤G)
    (hlip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    Summable (fun i=>|scaledDiagonalPair n ψ i|) ∧
    |∑' i,scaledDiagonalPair n ψ i|≤(4*G/Real.log (n:ℝ))*(∑' i,coeff i^2)+
      (L*diagonalMomentScale n)*(∑' i,sharpDiagonalCoeff i) := by
  let A := 4*G/Real.log (n:ℝ)
  let B := L*diagonalMomentScale n
  let C := fun i : ℕ=>A*coeff i^2+B*sharpDiagonalCoeff i
  have hC := (sharpCoeffSquare_summable.mul_left A).add (sharpDiagonalCoeff_summable.mul_left B)
  have h := hC.of_nonneg_of_le (fun i=>abs_nonneg (scaledDiagonalPair n ψ i))
    (fun i=>scaled_diagonal_pair_abs_bound n hn i ψ hψ hp G L hG hL hb hlip)
  refine ⟨h,?_⟩
  have hnrm : Summable (fun i=>‖scaledDiagonalPair n ψ i‖) := by simpa only [Real.norm_eq_abs] using h
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnrm).trans ((h.tsum_le_tsum
    (fun i=>scaled_diagonal_pair_abs_bound n hn i ψ hψ hp G L hG hL hb hlip) hC).trans_eq ?_)
  rw [Summable.tsum_add (sharpCoeffSquare_summable.mul_left A) (sharpDiagonalCoeff_summable.mul_left B),
    tsum_mul_left,tsum_mul_left]

#print axioms sharpCoeffSquare_summable
#print axioms scaled_diagonal_pair_abs_bound
#print axioms scaled_diagonal_sum_bound
end SineSharpLower
