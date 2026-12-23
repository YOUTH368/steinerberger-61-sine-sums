/- SPDX-License-Identifier: MIT -/
import SharpDiagonalAggregate
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set Finset intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

def gridPrefixValue (M n : ℕ) : ℝ :=
  ∑ i∈Finset.range (M+1),scaledDiagonalPair n (normalizedGridTest M) i

def gridPrefixLimit (M : ℕ) : ℝ :=
  (∑ i∈Finset.range (M+1),sharpDiagonalCoeff i)/(4*Real.pi^2*gridTestNorm M)

theorem grid_prefix_pair_exact (M i n : ℕ) (hi : i<M+1) :
    scaledDiagonalPair n (normalizedGridTest M) i=
    coeff i^2*((n:ℝ)^2/Real.log (n:ℝ)*
      (∫ x in (0:ℝ)..1,normalizedGridTest M x*(cosTailError n (((i:ℝ)+1)*x))^2)) := by
  have hiM : i+1≤M+1 := by omega
  have hzero : reducedGridTest (i+1) (normalizedGridTest M) 0=0 :=
    gridFoldTest_at_zero M (i+1) (Nat.succ_pos _) hiM
  unfold scaledDiagonalPair rawPairTestError
  simp only [Nat.gcd_self,max_self,Nat.cast_succ,hzero,mul_zero,sub_zero,actualTailPair,pow_two]
  ring

theorem gridPrefixValue_tendsto (M : ℕ) :
    Tendsto (gridPrefixValue M) atTop (𝓝 (gridPrefixLimit M)) := by
  unfold gridPrefixLimit
  refine (finite_grid_diagonal_sum_limit M).congr' ?_
  filter_upwards [] with n
  unfold gridPrefixValue
  apply Finset.sum_congr rfl
  intro i hi
  exact (grid_prefix_pair_exact M i n (Finset.mem_range.mp hi)).symm

theorem gridPrefixLimit_tendsto : Tendsto gridPrefixLimit atTop (𝓝 sharpBLConstant) :=
  finite_grid_coefficient_tendsto

#print axioms grid_prefix_pair_exact
#print axioms gridPrefixValue_tendsto
#print axioms gridPrefixLimit_tendsto
end SineSharpLower
