/- SPDX-License-Identifier: MIT -/
import SharpGridDiagonalFullJoined
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set Finset intervalIntegral
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineSharpPair

def sharpDiagonalCoeff (i : ℕ) : ℝ := coeff i^2/((i:ℝ)+1)
def sharpBLConstant : ℝ := (∑' i, sharpDiagonalCoeff i)/(4*Real.pi^2)

theorem diagonalCoeff_nonneg (i : ℕ) : 0≤sharpDiagonalCoeff i := by
  unfold sharpDiagonalCoeff
  positivity

theorem sharpDiagonalCoeff_summable : Summable sharpDiagonalCoeff := by
  have hs := coeff_hasSum.summable
  have hc (i : ℕ) : 0≤coeff i := by
    unfold coeff
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have hd : 0<4*((i:ℝ)+1)^2-1 := by nlinarith
    positivity
  have hcb (i : ℕ) : coeff i≤2/Real.pi := by
    rw [← coeff_hasSum.tsum_eq]
    exact hs.le_tsum i (fun j hj=>hc j)
  apply ((hs.mul_left (2/Real.pi))).of_nonneg_of_le diagonalCoeff_nonneg
  intro i
  unfold sharpDiagonalCoeff
  calc
    _ ≤ coeff i^2 := div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    _ ≤ (2/Real.pi)*coeff i := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcb i) (hc i)

/-- Sum of all included diagonal contributions of the finite-union BL
test. Each included diagonal target grid value is zero. -/
theorem finite_grid_diagonal_sum_limit (M : ℕ) :
    Tendsto (fun n : ℕ=> ∑ i∈Finset.range (M+1), coeff i^2 *
      ((n:ℝ)^2/Real.log (n:ℝ) *
      (∫ x in (0:ℝ)..1,normalizedGridTest M x*(cosTailError n (((i:ℝ)+1)*x))^2))) atTop
      (𝓝 ((∑ i∈Finset.range (M+1),sharpDiagonalCoeff i)/(4*Real.pi^2*gridTestNorm M))) := by
  have h (i : ℕ) (hi : i∈Finset.range (M+1)) :
      Tendsto (fun n : ℕ=>coeff i^2*((n:ℝ)^2/Real.log (n:ℝ) *
        (∫ x in (0:ℝ)..1,normalizedGridTest M x*(cosTailError n (((i:ℝ)+1)*x))^2))) atTop
        (𝓝 (sharpDiagonalCoeff i/(4*Real.pi^2*gridTestNorm M))) := by
    have hiM : i+1≤M+1 := by have hh := Finset.mem_range.mp hi; omega
    have h := (actual_grid_diagonal_limit M (i+1) (Nat.succ_pos _) hiM).const_mul (coeff i^2)
    simp only [Nat.cast_succ] at h
    convert h using 1
    congr 1
    unfold sharpDiagonalCoeff
    have hN := gridTestNorm_pos M
    field_simp
  have hf := tendsto_finsetSum _ h
  convert hf using 1
  rw [Finset.sum_div]

/-- As more rational grids are included, the weighted finite diagonal
coefficient tends to the claimed BL coefficient. No off-diagonal
cancellation is asserted in this theorem. -/
theorem finite_grid_coefficient_tendsto :
    Tendsto (fun M : ℕ=>(∑ i∈Finset.range (M+1),sharpDiagonalCoeff i)/(4*Real.pi^2*gridTestNorm M))
      atTop (𝓝 sharpBLConstant) := by
  have hs : Tendsto (fun M : ℕ=>∑ i∈Finset.range (M+1),sharpDiagonalCoeff i) atTop
      (𝓝 (∑' i,sharpDiagonalCoeff i)) := by
    have hshift : Tendsto (fun M : ℕ=>M+1) atTop atTop := by
      refine tendsto_atTop.2 fun k=>?_
      filter_upwards [eventually_ge_atTop k] with M hM
      omega
    exact sharpDiagonalCoeff_summable.hasSum.tendsto_sum_nat.comp hshift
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
  simpa only [Pi.div_def,mul_one,sharpBLConstant] using ht

#print axioms sharpDiagonalCoeff_summable
#print axioms finite_grid_diagonal_sum_limit
#print axioms finite_grid_coefficient_tendsto
end SineSharpLower

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set intervalIntegral
open scoped Topology
namespace SineSharpLower
open Stein61 Stein61Rate SineSquareTail SineSharpPair

/-- Exact diagonal-test upper bound in terms of the single sharp triangular
moment, rather than an arbitrary log-frequency envelope. -/
theorem actual_diagonal_pair_test_bound (n m : ℕ) (hn : 2≤n) (hm : 0<m)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1)
    (G L : ℝ) (hG : 0≤G) (hL : 0≤L) (hbψ : ∀ x, |ψ x|≤G)
    (hlip : ∀ x y, |ψ x-ψ y|≤L*|x-y|) :
    |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(cosTailError n ((m:ℝ)*x))^2) -
        (1/2)*reducedGridTest m ψ 0| ≤
    4*G/(n:ℝ)+(L/(m:ℝ))*(n:ℝ)*(∫ x in (0:ℝ)..1,circleGap x*cosTailError n x^2) := by
  let P := reducedGridTest m ψ
  let T := fun x : ℝ=>cosTailError n x^2
  let U := fun x : ℝ=>circleGap x*T x
  have hK : Function.Periodic T 1 := by
    simpa [actualTailPair,pow_two,T] using actualTailPair_periodic n 1 1
  have hI (a b : ℝ) : IntervalIntegrable (fun x=>ψ x*T ((m:ℝ)*x)) volume a b := by
    simpa [actualTailPair,pow_two,T] using
      actualTailPair_test_integrable n m m hn hm hm ψ hψ G hbψ a b
  have hI' (j : ℕ) (_hj : j<m) : IntervalIntegrable (fun x=>ψ ((x+(j:ℝ))/(m:ℝ))*T x) volume 0 1 := by
    simpa [actualTailPair,pow_two,T] using actualTailPair_test_integrable n 1 1 hn (by norm_num) (by norm_num)
      (fun x=>ψ ((x+(j:ℝ))/(m:ℝ))) (hψ.comp (by fun_prop)) G (fun _=>hbψ _) 0 1
  have hfold := reducedGridTest_fold m hm ψ T hK hI hI'
  have hbP := reducedGridTest_abs_le m hm ψ G hG hbψ
  have hPm : Measurable P := reducedGridTest_measurable m ψ hψ
  have hgap (x : ℝ) : |P x-P 0|≤(L/(m:ℝ))*circleGap x :=
    reducedTest_gap_bound m hm ψ hper L hL hlip x
  have hIp : IntervalIntegrable (fun x=>P x*T x) volume 0 1 := by
    simpa [actualTailPair,pow_two,T] using
      actualTailPair_test_integrable n 1 1 hn (by norm_num) (by norm_num) P hPm G hbP 0 1
  have hJ : IntervalIntegrable (fun x=>P 0*T x) volume 0 1 := by
    simpa [actualTailPair,pow_two,T] using
      actualTailPair_test_integrable n 1 1 hn (by norm_num) (by norm_num) (fun _=>P 0) measurable_const G (fun _=>hbP 0) 0 1
  have hUm : Measurable circleGap := by unfold circleGap; fun_prop
  have hUi : IntervalIntegrable U volume 0 1 := by
    simpa [actualTailPair,pow_two,T,U] using
      actualTailPair_test_integrable n 1 1 hn (by norm_num) (by norm_num) circleGap hUm (1/2)
        (fun x=>by rw [abs_of_nonneg (circleGap_bounds _).1]; exact (circleGap_bounds _).2) 0 1
  have hMass := actualTailPair_mass n 1 1 (by omega) (by norm_num) (by norm_num) (by norm_num)
  have hmass : |P 0*((n:ℝ)*(∫ x in (0:ℝ)..1,T x)-1/2)|≤4*G/(n:ℝ) := by
    rw [abs_mul]
    have hMass' : |(n:ℝ)*(∫ x in (0:ℝ)..1,T x)-1/2|≤4/(n:ℝ) := by
      simpa [actualTailPair,pow_two,T] using hMass
    calc
      _ ≤ G*(4/(n:ℝ)) := mul_le_mul (hbP 0) hMass' (abs_nonneg _) hG
      _ = _ := by ring
  have hF (x : ℝ) : |(n:ℝ)*((P x-P 0)*T x)|≤(L/(m:ℝ))*(n:ℝ)*U x := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_mul,abs_of_nonneg (sq_nonneg (cosTailError n x))]
    unfold U T
    have h := mul_le_mul_of_nonneg_right (hgap x) (show 0≤(n:ℝ)*cosTailError n x^2 by positivity)
    nlinarith
  have hDiff : |(n:ℝ)*(∫ x in (0:ℝ)..1,(P x-P 0)*T x)| ≤ (L/(m:ℝ))*(n:ℝ)*(∫ x in (0:ℝ)..1,U x) := by
    rw [← intervalIntegral.integral_const_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f:=fun x : ℝ=>(n:ℝ)*((P x-P 0)*T x)) zero_le_one
      (Eventually.of_forall fun x _=>by simpa only [Real.norm_eq_abs] using hF x)
      (hUi.const_mul ((L/(m:ℝ))*(n:ℝ)))
    rw [Real.norm_eq_abs] at h
    refine h.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
  change |(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*T ((m:ℝ)*x))-(1/2)*P 0|≤_
  rw [hfold]
  have hd : (n:ℝ)*(∫ x in (0:ℝ)..1,P x*T x)-(1/2)*P 0 =
      (n:ℝ)*(∫ x in (0:ℝ)..1,(P x-P 0)*T x) + P 0*((n:ℝ)*(∫ x in (0:ℝ)..1,T x)-1/2) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hIp hJ,intervalIntegral.integral_const_mul]
    ring
  rw [hd]
  exact (abs_add_le _ _).trans (by linarith)

#print axioms actual_diagonal_pair_test_bound
end SineSharpLower
