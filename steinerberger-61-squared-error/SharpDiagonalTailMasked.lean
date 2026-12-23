/- SPDX-License-Identifier: MIT -/
import SharpDiagonalAggregate
import SharpTailMaskGeneric
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set Finset intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

def diagonalTailBoundMasked (M n : ℕ) : ℝ :=
  (4/Real.log (n:ℝ))*(∑' i,tailMask M (fun i=>coeff i^2) i)+
    diagonalMomentScale n*(∑' i,tailMask M sharpDiagonalCoeff i)

def diagonalTailLimitMasked (M : ℕ) : ℝ :=
  (∑' i,tailMask M sharpDiagonalCoeff i)/(4*Real.pi^2)

theorem scaled_diagonal_tail_masked_bound (M n : ℕ) (hn : 2≤n)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hp : Function.Periodic ψ 1)
    (hb : ∀ x, |ψ x|≤1) (hlip : ∀ x y, |ψ x-ψ y|≤|x-y|) :
    |(∑' i,scaledDiagonalPair n ψ i)-∑ i∈Finset.range (M+1),scaledDiagonalPair n ψ i|≤
      diagonalTailBoundMasked M n := by
  let f := scaledDiagonalPair n ψ
  let A := 4/Real.log (n:ℝ)
  let B := diagonalMomentScale n
  let C := fun i : ℕ=>A*tailMask M (fun i=>coeff i^2) i+B*tailMask M sharpDiagonalCoeff i
  have hs1 := tailMask_summable M _ sharpCoeffSquare_summable
  have hs2 := tailMask_summable M _ sharpDiagonalCoeff_summable
  have hC : Summable C := (hs1.mul_left A).add (hs2.mul_left B)
  have hbound (i : ℕ) : |tailMask M f i|≤C i := by
    by_cases hi : i≤M
    · simp [C,tailMask,hi]
    · simpa only [C,A,B,f,tailMask,if_neg hi,mul_one,one_mul] using
        scaled_diagonal_pair_abs_bound n hn i ψ hψ hp 1 1 zero_le_one zero_le_one hb
          (by simpa only [one_mul] using hlip)
  have hsF := (scaled_diagonal_sum_bound n hn ψ hψ hp 1 1 zero_le_one zero_le_one hb
    (by simpa only [one_mul] using hlip)).1.of_abs
  rw [← tsum_tailMask_eq_sub_prefix M f hsF]
  have hs := hC.of_nonneg_of_le (fun i=>abs_nonneg (tailMask M f i)) hbound
  have hnrm : Summable (fun i=>‖tailMask M f i‖) := by
    simpa only [Real.norm_eq_abs] using hs
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnrm).trans ((hs.tsum_le_tsum hbound hC).trans_eq ?_)
  unfold diagonalTailBoundMasked
  unfold C
  rw [Summable.tsum_add (hs1.mul_left A) (hs2.mul_left B),tsum_mul_left,tsum_mul_left]

theorem diagonalTailBoundMasked_tendsto (M : ℕ) :
    Tendsto (diagonalTailBoundMasked M) atTop (𝓝 (diagonalTailLimitMasked M)) := by
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop hlog
  have hd : Tendsto diagonalMomentScale atTop (𝓝 (1/(4*Real.pi^2))) := diagonal_circle_limit
  have ht := (hz.mul_const (∑' i,tailMask M (fun i=>coeff i^2) i)).add
    (hd.mul_const (∑' i,tailMask M sharpDiagonalCoeff i))
  have he : (0:ℝ)*(∑' i,tailMask M (fun i=>coeff i^2) i)+
      (1/(4*Real.pi^2))*(∑' i,tailMask M sharpDiagonalCoeff i)=diagonalTailLimitMasked M := by
    unfold diagonalTailLimitMasked
    ring
  rw [he] at ht
  exact ht

theorem diagonalTailLimitMasked_tendsto_zero :
    Tendsto diagonalTailLimitMasked atTop (𝓝 0) := by
  have hs := sharpDiagonalCoeff_summable
  have hshift : Tendsto (fun M : ℕ=>M+1) atTop atTop := by
    refine tendsto_atTop.2 fun k=>?_
    filter_upwards [eventually_ge_atTop k] with M hM
    omega
  have h := (tendsto_const_nhds (x:=∑' i,sharpDiagonalCoeff i)).sub (hs.hasSum.tendsto_sum_nat.comp hshift)
  have h' : Tendsto (fun M : ℕ=>(∑' i,sharpDiagonalCoeff i)-∑ i∈range (M+1),sharpDiagonalCoeff i)
      atTop (𝓝 0) := by simpa only [sub_self,Function.comp_apply] using h
  have ht := h'.div_const (4*Real.pi^2)
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [] with M
  unfold diagonalTailLimitMasked
  rw [tsum_tailMask_eq_sub_prefix M _ hs]

#print axioms scaled_diagonal_tail_masked_bound
#print axioms diagonalTailBoundMasked_tendsto
#print axioms diagonalTailLimitMasked_tendsto_zero
end SineSharpLower
