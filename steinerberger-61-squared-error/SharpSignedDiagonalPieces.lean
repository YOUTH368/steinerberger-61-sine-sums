/- SPDX-License-Identifier: MIT -/
import SharpSignedDiagonal
import SharpTailMaskGeneric
set_option warningAsError true
noncomputable section
open Filter Topology MeasureTheory Set Finset intervalIntegral
namespace SineSharpLower
open Stein61 Stein61Rate Stein61Fourier SineSquareTail SineSharpPair

def signedDiagonalTailBound (b : ℕ→ℝ) (M n : ℕ) : ℝ :=
  (4/Real.log (n:ℝ))*(∑' i,tailMask M (fun i=>b i^2) i)+
    diagonalMomentScale n*(∑' i,tailMask M (signedDiagonalCoeff b) i)

def signedDiagonalTailLimit (b : ℕ→ℝ) (M : ℕ) : ℝ :=
  (∑' i,tailMask M (signedDiagonalCoeff b) i)/(4*Real.pi^2)

theorem signed_scaled_diagonal_tail_bound (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|)) (M n : ℕ) (hn : 2≤n)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hp : Function.Periodic ψ 1)
    (hb : ∀ x, |ψ x|≤1) (hlip : ∀ x y, |ψ x-ψ y|≤|x-y|) :
    |(∑' i,signedScaledDiagonalPair b n ψ i)-∑ i∈Finset.range (M+1),signedScaledDiagonalPair b n ψ i|≤
      signedDiagonalTailBound b M n := by
  let f := signedScaledDiagonalPair b n ψ
  let A := 4/Real.log (n:ℝ)
  let B := diagonalMomentScale n
  let C := fun i : ℕ=>A*tailMask M (fun i=>b i^2) i+B*tailMask M (signedDiagonalCoeff b) i
  have hs1 := tailMask_summable M _ (signedCoeffSquare_summable b hSb)
  have hs2 := tailMask_summable M _ (signedDiagonalCoeff_summable b hSb)
  have hC : Summable C := (hs1.mul_left A).add (hs2.mul_left B)
  have hbound (i : ℕ) : |tailMask M f i|≤C i := by
    by_cases hi : i≤M
    · simp [C,tailMask,hi]
    · simpa only [C,A,B,f,tailMask,if_neg hi,mul_one,one_mul] using
        signed_scaled_diagonal_pair_abs_bound b n hn i ψ hψ hp 1 1 zero_le_one zero_le_one hb
          (by simpa only [one_mul] using hlip)
  have hsF := (signed_scaled_diagonal_sum_bound b hSb n hn ψ hψ hp 1 1 zero_le_one zero_le_one hb
    (by simpa only [one_mul] using hlip)).1.of_abs
  rw [← tsum_tailMask_eq_sub_prefix M f hsF]
  have hs := hC.of_nonneg_of_le (fun i=>abs_nonneg (tailMask M f i)) hbound
  have hnrm : Summable (fun i=>‖tailMask M f i‖) := by
    simpa only [Real.norm_eq_abs] using hs
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnrm).trans ((hs.tsum_le_tsum hbound hC).trans_eq ?_)
  unfold signedDiagonalTailBound
  unfold C
  rw [Summable.tsum_add (hs1.mul_left A) (hs2.mul_left B),tsum_mul_left,tsum_mul_left]

theorem signedDiagonalTailBound_tendsto (b : ℕ→ℝ) (M : ℕ) :
    Tendsto (signedDiagonalTailBound b M) atTop (𝓝 (signedDiagonalTailLimit b M)) := by
  have hlog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop hlog
  have hd : Tendsto diagonalMomentScale atTop (𝓝 (1/(4*Real.pi^2))) := diagonal_circle_limit
  have ht := (hz.mul_const (∑' i,tailMask M (fun i=>b i^2) i)).add
    (hd.mul_const (∑' i,tailMask M (signedDiagonalCoeff b) i))
  have he : (0:ℝ)*(∑' i,tailMask M (fun i=>b i^2) i)+
      (1/(4*Real.pi^2))*(∑' i,tailMask M (signedDiagonalCoeff b) i)=signedDiagonalTailLimit b M := by
    unfold signedDiagonalTailLimit
    ring
  rw [he] at ht
  exact ht

theorem signedDiagonalTailLimit_tendsto_zero (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|)) :
    Tendsto (signedDiagonalTailLimit b) atTop (𝓝 0) := by
  have hs := (signedDiagonalCoeff_summable b hSb)
  have hshift : Tendsto (fun M : ℕ=>M+1) atTop atTop := by
    refine tendsto_atTop.2 fun k=>?_
    filter_upwards [eventually_ge_atTop k] with M hM
    omega
  have h := (tendsto_const_nhds (x:=∑' i,signedDiagonalCoeff b i)).sub (hs.hasSum.tendsto_sum_nat.comp hshift)
  have h' : Tendsto (fun M : ℕ=>(∑' i,signedDiagonalCoeff b i)-∑ i∈range (M+1),signedDiagonalCoeff b i)
      atTop (𝓝 0) := by simpa only [sub_self,Function.comp_apply] using h
  have ht := h'.div_const (4*Real.pi^2)
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [] with M
  unfold signedDiagonalTailLimit
  rw [tsum_tailMask_eq_sub_prefix M _ hs]

#print axioms signed_scaled_diagonal_tail_bound
#print axioms signedDiagonalTailBound_tendsto
#print axioms signedDiagonalTailLimit_tendsto_zero

def signedGridPrefixValue (b : ℕ→ℝ) (M n : ℕ) : ℝ :=
  ∑ i∈Finset.range (M+1),signedScaledDiagonalPair b n (normalizedGridTest M) i

def signedGridPrefixLimit (b : ℕ→ℝ) (M : ℕ) : ℝ :=
  (∑ i∈Finset.range (M+1),signedDiagonalCoeff b i)/(4*Real.pi^2*gridTestNorm M)

theorem signed_grid_prefix_pair_exact (b : ℕ→ℝ) (M i n : ℕ) (hi : i<M+1) :
    signedScaledDiagonalPair b n (normalizedGridTest M) i=
    b i^2*((n:ℝ)^2/Real.log (n:ℝ)*
      (∫ x in (0:ℝ)..1,normalizedGridTest M x*(cosTailError n (((i:ℝ)+1)*x))^2)) := by
  have hiM : i+1≤M+1 := by omega
  have hzero : reducedGridTest (i+1) (normalizedGridTest M) 0=0 :=
    gridFoldTest_at_zero M (i+1) (Nat.succ_pos _) hiM
  unfold signedScaledDiagonalPair rawPairTestError
  simp only [Nat.gcd_self,max_self,Nat.cast_succ,hzero,mul_zero,sub_zero,actualTailPair,pow_two]
  ring

theorem signedGridPrefixValue_tendsto (b : ℕ→ℝ) (M : ℕ) :
    Tendsto (signedGridPrefixValue b M) atTop (𝓝 (signedGridPrefixLimit b M)) := by
  have h (i : ℕ) (hi : i∈Finset.range (M+1)) :
      Tendsto (fun n=>signedScaledDiagonalPair b n (normalizedGridTest M) i) atTop
        (𝓝 (signedDiagonalCoeff b i/(4*Real.pi^2*gridTestNorm M))) := by
    have hiM : i+1≤M+1 := by have hh := Finset.mem_range.mp hi; omega
    have h := (actual_grid_diagonal_limit M (i+1) (Nat.succ_pos _) hiM).const_mul (b i^2)
    simp only [Nat.cast_succ] at h
    have hN := gridTestNorm_pos M
    have he : b i^2*(1/(4*Real.pi^2*((i:ℝ)+1)*gridTestNorm M))=
        signedDiagonalCoeff b i/(4*Real.pi^2*gridTestNorm M) := by
      unfold signedDiagonalCoeff
      field_simp
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [] with n
    exact (signed_grid_prefix_pair_exact b M i n (Finset.mem_range.mp hi)).symm
  have hf := tendsto_finsetSum _ h
  convert hf using 1
  · rfl
  · unfold signedGridPrefixLimit
    rw [Finset.sum_div]

theorem signedGridPrefixLimit_tendsto (b : ℕ→ℝ) (hSb : Summable (fun i=>|b i|)) :
    Tendsto (signedGridPrefixLimit b) atTop (𝓝 (signedBLConstant b)) := by
  have hs : Tendsto (fun M : ℕ=>∑ i∈Finset.range (M+1),signedDiagonalCoeff b i) atTop
      (𝓝 (∑' i,signedDiagonalCoeff b i)) := by
    have hshift : Tendsto (fun M : ℕ=>M+1) atTop atTop := by
      refine tendsto_atTop.2 fun k=>?_
      filter_upwards [eventually_ge_atTop k] with M hM
      omega
    exact (signedDiagonalCoeff_summable b hSb).hasSum.tendsto_sum_nat.comp hshift
  have hN : Tendsto gridTestNorm atTop (𝓝 1) := by
    have ha : Tendsto (fun M : ℕ=>2*((M:ℝ)+1)) atTop atTop := by
      exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ)<2)
    have hb := tendsto_inv_atTop_zero.comp ha
    unfold gridTestNorm
    simpa only [one_div,Function.comp_def,add_zero] using
      (tendsto_const_nhds (x:=1)).add hb
  have hD := hN.const_mul (4*Real.pi^2)
  have hD0 : 4*Real.pi^2*1≠0 := by positivity
  have ht := hs.div hD hD0
  unfold signedGridPrefixLimit
  simpa only [Pi.div_def,mul_one,signedBLConstant] using ht

#print axioms signedGridPrefixValue_tendsto
#print axioms signedGridPrefixLimit_tendsto
end SineSharpLower
