/- SPDX-License-Identifier: MIT -/
import QuarticTupleCommonError
import SharpSuperMidpointNarrow
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Interval BigOperators
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

theorem quartet_actual_midpoint (n : ℕ) (hn : 2≤n) (t : ℝ) (ht : t≠0) (hcell : |t|≤(n:ℝ)/2) :
    |cosTailError n (t/(n:ℝ))-cosTailErrorProfile t|≤sharpGroupMidpointConst/(n:ℝ) := by
  have hnR : 0<(n:ℝ) := by positivity
  have h := SuperquadraticMidpointActual.cosineTailError_uniform_midpoint n (by omega) t ht
    ((div_le_iff₀ hnR).2 (by linarith))
  exact h.trans (div_le_div_of_nonneg_right (by unfold sharpGroupMidpointConst; linarith) hnR.le)

theorem quartet_prod_abs_le_sum (v : Fin 4→ℝ) :
    |∏ i,v i|≤∑ i,|v i|^4 := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image univ (fun i : Fin 4=>|v i|) univ_nonempty
  calc
    _≤|v i|^4 := four_product_abs_le v _ (fun j=>hmax j (mem_univ _))
    _≤_ := single_le_sum (f:=fun j : Fin 4=>|v j|^4) (fun j _=>by positivity) hi

theorem quartet_prod_intervalIntegrable (n : ℕ) (hn : 2≤n) (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (v : Fin 4→ℝ→ℝ) (hv : ∀ i,Measurable (v i))
    (hbound : ∀ i x,|v i x|≤|cosTailError n ((a i:ℝ)*x)|)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) :
    IntervalIntegrable (fun x=>ψ x*(∏ i,v i x)) volume 0 1 := by
  let K (x : ℝ) := ∑ i,pairTailPower n (a i) 4 x
  have hK : IntervalIntegrable K volume 0 1 := by
    have hh := IntervalIntegrable.sum univ (fun i _=>
      pairTailPower_intervalIntegrable n (a i) hn (ha i) 4 (by norm_num) 0 1)
    rw [show (∑ i,pairTailPower n (a i) 4)=(fun x=>∑ i,pairTailPower n (a i) 4 x) by funext x; rw [Finset.sum_apply] ] at hh
    exact hh
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hK |>.mono'
  · exact (show Measurable (fun x=>ψ x*(∏ i,v i x)) by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul]
    refine ((mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
    exact (quartet_prod_abs_le_sum (fun i=>v i x)).trans (sum_le_sum fun i _=>by
      unfold pairTailPower
      rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound i x) 4)

theorem quartetSelected_measurable (n a : ℕ) (r : ℝ) :
    Measurable (quartetSelected n a r) := by
  unfold quartetSelected
  exact sharpGroupValue_measurable n {a} (fun _=>1) r

theorem quartetSelected_abs_le (n a : ℕ) (r x : ℝ) :
    |quartetSelected n a r x|≤|cosTailError n ((a:ℝ)*x)| := by
  rw [quartetSelected_eq]
  split <;> simp

theorem quartetMix_test_integrable (n : ℕ) (hn : 2≤n) (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) :
    IntervalIntegrable (fun x=>ψ x*actualQuarticTupleMix n a x) volume 0 1 := by
  have hi := quartet_prod_intervalIntegrable n hn a ha (fun i x=>cosTailError n ((a i:ℝ)*x))
    (fun i=>by unfold cosTailError Stein61.cosHarmonic;fun_prop) (fun _ _=>le_rfl) ψ hψ hb
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  apply (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi).norm.const_mul (n:ℝ)).mono'
  · have hm := actualQuarticTupleMix_measurable n a
    exact (show Measurable (fun x=>ψ x*actualQuarticTupleMix n a x) by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    unfold actualQuarticTupleMix
    rw [Real.norm_eq_abs]
    split
    · rw [show ψ x*((n:ℝ)*∏ i,cosTailError n ((a i:ℝ)*x))=(n:ℝ)*(ψ x*∏ i,cosTailError n ((a i:ℝ)*x)) by ring,
        abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
    · rw [mul_zero,abs_zero]
      positivity

theorem quartet_integrated_partition (n : ℕ) (hn : 2≤n) (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hb : ∀x,|ψ x|≤1) :
    (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,cosTailError n ((a i:ℝ)*x))) =
      (∫ x in (0:ℝ)..1,ψ x*actualQuarticTupleMix n a x) +
        ∑ r∈quartetCommonRoots a,(n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,quartetSelected n (a i) r x)) := by
  let R := quartetCommonRoots a
  let F (r : ℝ) (x : ℝ) := (n:ℝ)*(ψ x*(∏ i,quartetSelected n (a i) r x))
  have hF (r : ℝ) : IntervalIntegrable (F r) volume 0 1 :=
    (quartet_prod_intervalIntegrable n hn a ha (fun i=>quartetSelected n (a i) r)
      (fun i=>quartetSelected_measurable n (a i) r)
      (fun i x=>quartetSelected_abs_le n (a i) r x) ψ hψ hb).const_mul _
  have hsum : IntervalIntegrable (fun x=>∑ r∈R,F r x) volume 0 1 := by
    have hh := IntervalIntegrable.sum R (fun r _=>hF r)
    rw [show (∑ r∈R,F r)=(fun x=>∑ r∈R,F r x) by funext x; rw [Finset.sum_apply] ] at hh
    exact hh
  rw [←intervalIntegral.integral_const_mul]
  calc
    _ = ∫ x in (0:ℝ)..1,ψ x*actualQuarticTupleMix n a x+∑ r∈R,F r x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      unfold F R
      -- distributivity gives the exact finite sum; isolate it with calc.
      calc
        _ = ψ x*((n:ℝ)*(∏ i,cosTailError n ((a i:ℝ)*x))) := by ring
        _ = ψ x*(actualQuarticTupleMix n a x+(n:ℝ)*∑ r∈quartetCommonRoots a,∏ i,quartetSelected n (a i) r x) :=
          congrArg (fun z : ℝ=>ψ x*z) (quartet_actual_partition n a ha x hx)
        _ = _ := by
          rw [mul_add,mul_left_comm (ψ x),Finset.mul_sum]
          rw [Finset.mul_sum]
    _ = _ := by
      rw [intervalIntegral.integral_add (quartetMix_test_integrable n hn a ha ψ hψ hb) hsum,
        intervalIntegral.integral_finsetSum (fun r _=>hF r)]
      congr 1
      apply sum_congr rfl
      intro r hr
      exact intervalIntegral.integral_const_mul _ _

/-- The actual quartic ordered tuple's tested error, including n-scaled
density and the extra sharp-rate factor n. -/
def quartetGlobalError (n : ℕ) (a : Fin 4→ℕ) (ψ : ℝ→ℝ) : ℝ :=
    (n:ℝ)*((n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,cosTailError n ((a i:ℝ)*x)))-
      ∑ r∈quartetCommonRoots a, ψ r*(∫ y,∏ i,quartetProfile (a i) y))

def quartetPairMajorant (a : Fin 4→ℕ) : ℝ :=
    scalarTailMassConst 3*∑ i,∑ j,(2*(1+Real.log (a i:ℝ))+
        4*(a j:ℝ)^(1-1/3:ℝ)*(1+Real.log (a j:ℝ)))

def quartetGlobalMajorant (a : Fin 4→ℕ) : ℝ :=
    quartetPairMajorant a + quartetLocalConst*(min (a 0) (a 1):ℝ)

theorem quartetGlobalError_bound (n : ℕ) (hn : 2≤n) (a : Fin 4→ℕ) (ha : ∀i,0<a i)
    (ψ : ℝ→ℝ) (hψ : Measurable ψ) (hper : Function.Periodic ψ 1) (hb : ∀x,|ψ x|≤1)
    (hl : ∀x z,|ψ x-ψ z|≤|x-z|) :
    |quartetGlobalError n a ψ|≤quartetGlobalMajorant a := by
  let R := quartetCommonRoots a
  let U (r : ℝ) := (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x*(∏ i,quartetSelected n (a i) r x))
  let V (r : ℝ) := ψ r*(∫ y,∏ i,quartetProfile (a i) y)
  let X := ∫ x in (0:ℝ)..1,ψ x*actualQuarticTupleMix n a x
  have hnR : 0<(n:ℝ) := by positivity
  have hX : (n:ℝ)*|X|≤quartetPairMajorant a := by
    unfold X quartetPairMajorant
    have hi := quartetMix_test_integrable n hn a ha ψ hψ hb
    have h := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun x=>ψ x*actualQuarticTupleMix n a x) zero_le_one
    have hh : (∫ x in (0:ℝ)..1,|ψ x*actualQuarticTupleMix n a x|)≤
      ∫ x in (0:ℝ)..1,|actualQuarticTupleMix n a x| := by
      have hmix : IntervalIntegrable (fun x=>|actualQuarticTupleMix n a x|) volume 0 1 := by
        simpa only [one_mul] using (quartetMix_test_integrable n hn a ha (fun _=>1) measurable_const (by simp)).abs
      apply intervalIntegral.integral_mono_on zero_le_one hi.abs hmix
      intro x hx
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_left (h.trans hh) hnR.le).trans
      (actualQuarticTupleMix_integral_bound n hn a ha)
  have hUV (r : ℝ) (hr : r∈R) : (n:ℝ)*|U r-V r|≤quartetLocalConst := by
    have hh := quartetCommon_test_error_bound n a hn ha (quartet_actual_midpoint n hn) ψ hψ hper hb hl r hr
    exact (mul_le_mul_of_nonneg_left hh hnR.le).trans_eq (by field_simp)
  have hC : 0≤quartetLocalConst := by
    unfold quartetLocalConst
    have h := sharpGroupMidpointConst_ge_two
    unfold sharpProfileConst
    have hD := logSinRateConst_nonneg
    positivity
  unfold quartetGlobalError
  rw [quartet_integrated_partition n hn a ha ψ hψ hb]
  change |(n:ℝ)*(X+∑ r∈R,U r-∑ r∈R,V r)|≤_
  rw [show X+∑ r∈R,U r-∑ r∈R,V r = X+((∑ r∈R,U r)-(∑ r∈R,V r)) by ring,
    ←Finset.sum_sub_distrib,abs_mul,abs_of_pos hnR]
  calc
    _≤(n:ℝ)*(|X|+∑ r∈R,|U r-V r|) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)) hnR.le
    _ = _ := by rw [mul_add,Finset.mul_sum]
    _≤quartetPairMajorant a+∑ _r∈R,quartetLocalConst := add_le_add hX (sum_le_sum hUV)
    _≤_ := by
      unfold quartetGlobalMajorant
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm (R.card:ℝ)]
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_min (quartetCommonRoots_card a 0) (quartetCommonRoots_card a 1)) hC

#print axioms quartet_actual_midpoint
#print axioms quartet_integrated_partition
#print axioms quartetGlobalError_bound
end SineSquareTail
