/- SPDX-License-Identifier: MIT -/
import ActualQuarticUnconditionalCutoff
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

def quartetSize (z : QuartetIndex) (i : Fin 4) : ℝ := (z i:ℝ)+1

theorem quartetSize_one_le (z : QuartetIndex) (i : Fin 4) : 1≤quartetSize z i := by
  unfold quartetSize
  linarith [Nat.cast_nonneg (α:=ℝ) (z i)]

def quartetGrowth (z : QuartetIndex) (i : Fin 4) : ℝ :=
  (quartetSize z i)^(2/3:ℝ)*(1+Real.log (quartetSize z i))

def quartetGrowthProduct (z : QuartetIndex) : ℝ := ∏ i,quartetGrowth z i

def quartetQuarterProduct (z : QuartetIndex) : ℝ := ∏ i,(quartetSize z i)^(1/4:ℝ)

theorem quartetGrowth_one_le (z : QuartetIndex) (i : Fin 4) : 1≤quartetGrowth z i := by
  unfold quartetGrowth
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (quartetSize_one_le z i) (by norm_num))
    (by linarith [Real.log_nonneg (quartetSize_one_le z i)])

private theorem real_one_le_finset_prod {ι : Type*} (f : ι→ℝ) (s : Finset ι)
    (hf : ∀ i∈s,1≤f i) : 1≤∏ i∈s,f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (mem_insert_self _ _))
      (ih (fun i hi=>hf i (mem_insert_of_mem hi)))

private theorem real_single_le_univ_prod (f : Fin 4→ℝ) (hf : ∀ i,1≤f i)
    (i : Fin 4) : f i≤∏ j,f j := by
  rw [←Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (by linarith [hf i])
    (real_one_le_finset_prod f _ (fun j _=>hf j))

theorem quartetGrowth_le_product (z : QuartetIndex) (i : Fin 4) :
    quartetGrowth z i≤quartetGrowthProduct z := by
  unfold quartetGrowthProduct
  exact real_single_le_univ_prod _ (quartetGrowth_one_le z) i

theorem quartetLog_le_growth (z : QuartetIndex) (i : Fin 4) :
    1+Real.log (quartetSize z i)≤quartetGrowth z i := by
  unfold quartetGrowth
  exact le_mul_of_one_le_left (by linarith [Real.log_nonneg (quartetSize_one_le z i)])
    (Real.one_le_rpow (quartetSize_one_le z i) (by norm_num))

theorem quartetHalf_le_growth (z : QuartetIndex) (i : Fin 4) :
    (quartetSize z i)^(1/2:ℝ)≤quartetGrowth z i := by
  apply (Real.rpow_le_rpow_of_exponent_le (quartetSize_one_le z i) (by norm_num : (1/2:ℝ)≤2/3)).trans
  unfold quartetGrowth
  exact le_mul_of_one_le_right (Real.rpow_nonneg (by linarith [quartetSize_one_le z i]) _)
    (by linarith [Real.log_nonneg (quartetSize_one_le z i)])

def quartetTailRateBase : ℝ := 96*scalarTailMassConst 3+quartetLocalConst

theorem quartetScalarTailConst_nonneg : 0 ≤ scalarTailMassConst 3 := by
  unfold scalarTailMassConst
  have hD := logSinRateConst_nonneg
  positivity

theorem quartetTailRateBase_nonneg : 0≤quartetTailRateBase :=
  add_nonneg (mul_nonneg (by norm_num) quartetScalarTailConst_nonneg) quartetLocalConst_nonneg

theorem quartetMin_le_growthProduct (z : QuartetIndex) :
    min (quartetSize z 0) (quartetSize z 1)≤quartetGrowthProduct z := by
  apply (min_le_half_product _ _ (by linarith [quartetSize_one_le z 0])
      (by linarith [quartetSize_one_le z 1])).trans
  have h0 := quartetGrowth_one_le z 0
  have h1 := quartetGrowth_one_le z 1
  have h2 := quartetGrowth_one_le z 2
  have h3 := quartetGrowth_one_le z 3
  calc
    (quartetSize z 0)^(1/2:ℝ)*(quartetSize z 1)^(1/2:ℝ)
      ≤ quartetGrowth z 0*quartetGrowth z 1 := by
        exact mul_le_mul (quartetHalf_le_growth z 0) (quartetHalf_le_growth z 1)
          (Real.rpow_nonneg (by linarith [quartetSize_one_le z 1]) _) (by linarith)
    _≤(quartetGrowth z 0*quartetGrowth z 1)*quartetGrowth z 2 :=
      le_mul_of_one_le_right (by positivity) h2
    _≤((quartetGrowth z 0*quartetGrowth z 1)*quartetGrowth z 2)*quartetGrowth z 3 :=
      le_mul_of_one_le_right (by positivity) h3
    _=quartetGrowthProduct z := by unfold quartetGrowthProduct; rw [Fin.prod_univ_four]

/-- The actual quartet discrepancy majorant is dominated by a product
of four weak polynomial-logarithmic frequency weights. -/
theorem quartetActualMajorant_le_growthProduct (z : QuartetIndex) :
    quarticActualMajorant z≤quartetTailRateBase*quartetGrowthProduct z := by
  have hPair :
      (∑ i:Fin 4,∑ j:Fin 4,(2*(1+Real.log (quartetSize z i))+4*quartetGrowth z j))≤
        96*quartetGrowthProduct z := by
    calc
      _≤∑ i:Fin 4,∑ j:Fin 4,6*quartetGrowthProduct z := by
        apply sum_le_sum; intro i hi
        apply sum_le_sum; intro j hj
        linarith [(quartetLog_le_growth z i).trans (quartetGrowth_le_product z i),quartetGrowth_le_product z j]
      _=96*quartetGrowthProduct z := by simp [Finset.sum_const]; ring
  have hPair0 : (∑ i:Fin 4,∑ j:Fin 4,
      (2*(1+Real.log (quartetSize z i))+4*(quartetSize z j)^(1-1/3:ℝ)*(1+Real.log (quartetSize z j))))≤
        96*quartetGrowthProduct z := by
    simpa only [quartetGrowth,←mul_assoc,show (1-1/3:ℝ)=2/3 by norm_num] using hPair
  have hPair' := mul_le_mul_of_nonneg_left hPair0 quartetScalarTailConst_nonneg
  have hMin := mul_le_mul_of_nonneg_left (quartetMin_le_growthProduct z) quartetLocalConst_nonneg
  unfold quarticActualMajorant quartetGlobalMajorant quartetPairMajorant quartetTailRateBase quartetFrequencies
  simp only [Nat.cast_add,Nat.cast_one]
  change scalarTailMassConst 3*(∑ i:Fin 4,∑ j:Fin 4,
    (2*(1+Real.log (quartetSize z i))+4*(quartetSize z j)^(1-1/3:ℝ)*(1+Real.log (quartetSize z j))))+
      quartetLocalConst*min (quartetSize z 0) (quartetSize z 1)≤_
  nlinarith

/-- Sum of the actual coefficient product with a polynomial-log envelope
of exponent 11/12<1; the 1/4 frequency moment fits inside summability. -/
def quartetPowerEnvelope (z : QuartetIndex) : ℝ :=
  ∏ i,coeff (z i)*(quartetSize z i)^(11/12:ℝ)*(1+Real.log (quartetSize z i))

theorem quartetPowerEnvelope_nonneg (z : QuartetIndex) : 0≤quartetPowerEnvelope z := by
  unfold quartetPowerEnvelope
  apply prod_nonneg
  intro i hi
  have hz := quartetSize_one_le z i
  have hc := sharp_coeff_nonneg (z i)
  have hlog := Real.log_nonneg hz
  positivity

theorem quartetPowerEnvelope_summable : Summable quartetPowerEnvelope := by
  unfold quartetPowerEnvelope
  apply QuarticTupleSupport.quartic_tuple_product_summable
    (fun (_:Fin 4) (m:ℕ)=>coeff m*((m:ℝ)+1)^(11/12:ℝ)*(1+Real.log ((m:ℝ)+1)))
  · intro i
    exact coeff_power_log_summable (11/12) (by norm_num)
  · intro i m
    exact coeff_power_log_nonneg _ _

theorem quartetGrowth_quarter_coeff_eq (z : QuartetIndex) :
    quartetGrowthProduct z*quartetQuarterProduct z*quarticActualCoeff z=quartetPowerEnvelope z := by
  unfold quartetGrowthProduct quartetQuarterProduct quartetPowerEnvelope
  rw [quarticActualCoeff_eq_quartetCoeff]
  unfold quartetCoeff
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  unfold quartetGrowth
  have hpos : 0<quartetSize z i := by linarith [quartetSize_one_le z i]
  calc
    ((quartetSize z i)^(2/3:ℝ)*(1+Real.log (quartetSize z i)))*((quartetSize z i)^(1/4:ℝ))*coeff (z i)
      = coeff (z i)*((quartetSize z i)^(2/3:ℝ)*(quartetSize z i)^(1/4:ℝ))*(1+Real.log (quartetSize z i)) := by ring
    _ = _ := by rw [←Real.rpow_add hpos,show (2/3:ℝ)+1/4=11/12 by norm_num]

theorem quartetOutside_weight_le_quarter (z : QuartetIndex) (M : ℕ)
    (hz : z∉quartetBox M) :
    ((M:ℝ)+1)^(1/4:ℝ)≤quartetQuarterProduct z := by
  have hfail : ¬∀ i,z i<M := fun h=>hz ((quartetBox_mem M z).2 h)
  push Not at hfail
  obtain ⟨i,hi⟩ := hfail
  have hM : (M:ℝ)+1≤quartetSize z i := by
    unfold quartetSize
    have hcast : (M:ℝ)≤(z i:ℝ) := by exact_mod_cast hi
    linarith
  apply (Real.rpow_le_rpow (by positivity : 0≤(M:ℝ)+1) hM (by norm_num : 0≤(1/4:ℝ))).trans
  unfold quartetQuarterProduct
  exact real_single_le_univ_prod _ (fun j=>Real.one_le_rpow (quartetSize_one_le z j) (by norm_num)) i

def quarticCutoffPolynomialConst : ℝ := quartetTailRateBase*(∑' z,quartetPowerEnvelope z)

theorem quarticCutoffPolynomialConst_nonneg : 0≤quarticCutoffPolynomialConst :=
  mul_nonneg quartetTailRateBase_nonneg (tsum_nonneg quartetPowerEnvelope_nonneg)

/-- Uniform cutoff tail has an explicit finite polynomial-rate bound:
epsilon_M <= C/(M+1)^(1/4), for all M>=0. No analytic assumptions. -/
theorem actualQuartic_cutoff_polynomial_rate (M : ℕ) :
    quarticMajorantTail quarticActualMajorant M≤
      quarticCutoffPolynomialConst/((M:ℝ)+1)^(1/4:ℝ) := by
  let W := ((M:ℝ)+1)^(1/4:ℝ)
  have hW : 0<W := by unfold W; positivity
  have hC := quartetTailRateBase_nonneg
  let f (z:QuartetIndex) := if z∈quartetBox M then 0 else quarticActualCoeff z*quarticActualMajorant z
  let g (z:QuartetIndex) := (quartetTailRateBase/W)*quartetPowerEnvelope z
  have hg : Summable g := quartetPowerEnvelope_summable.mul_left _
  have hf0 (z:QuartetIndex) : 0≤f z := by
    unfold f
    by_cases hz : z∈quartetBox M
    · simp [hz]
    · rw [if_neg hz,quarticActualCoeff_eq_quartetCoeff]
      exact quartetWeightedMajorant_nonneg z
  have hfg (z:QuartetIndex) : f z≤g z := by
    unfold f g
    by_cases hz : z∈quartetBox M
    · rw [if_pos hz]
      exact mul_nonneg (div_nonneg hC hW.le) (quartetPowerEnvelope_nonneg z)
    · rw [if_neg hz]
      have hc : 0≤quarticActualCoeff z := by rw [quarticActualCoeff_eq_quartetCoeff]; exact quartetCoeff_nonneg z
      have hA := quartetActualMajorant_le_growthProduct z
      have hP : 0≤quartetGrowthProduct z := prod_nonneg (fun i _=>by linarith [quartetGrowth_one_le z i])
      have hQ : W≤quartetQuarterProduct z := quartetOutside_weight_le_quarter z M hz
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hW).2
      calc
        quarticActualCoeff z*quarticActualMajorant z*W
          ≤ (quarticActualCoeff z*(quartetTailRateBase*quartetGrowthProduct z))*W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hc) hW.le
        _≤(quarticActualCoeff z*(quartetTailRateBase*quartetGrowthProduct z))*quartetQuarterProduct z :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hc (mul_nonneg hC hP))
        _=quartetTailRateBase*quartetPowerEnvelope z := by
          rw [←quartetGrowth_quarter_coeff_eq z]
          ring
  have hf := hg.of_nonneg_of_le hf0 hfg
  change (∑' z,f z)≤_
  calc
    _≤∑' z,g z := hf.tsum_le_tsum hfg hg
    _=quarticCutoffPolynomialConst/W := by
      unfold g quarticCutoffPolynomialConst
      rw [tsum_mul_left]
      ring

#print axioms quartetActualMajorant_le_growthProduct
#print axioms quartetPowerEnvelope_summable
#print axioms actualQuartic_cutoff_polynomial_rate
end SineSquareTail
