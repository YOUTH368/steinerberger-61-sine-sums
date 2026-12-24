/- SPDX-License-Identifier: MIT -/
import QuarticSharpScalarTail
import QuarticCutoffPolynomialRate
import SharpPrefixMassDirect
import QuarticNormalizedPolynomialTail
import QuarticNormalizedProfiniteClusterMap
set_option warningAsError true
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace SineSquareTail
open Stein61 Stein61Rate Stein61Fourier

/-- One-dimensional factor of the actual quartet growth envelope. -/
def quartetSharpWeight (m : ℕ) : ℝ :=
  coeff m*((m:ℝ)+1)^(2/3:ℝ)*(1+Real.log ((m:ℝ)+1))

theorem quartetSharpWeight_nonneg (m : ℕ) : 0≤quartetSharpWeight m :=
  coeff_power_log_nonneg (2/3) m

theorem quartetSharpWeight_summable : Summable quartetSharpWeight :=
  coeff_power_log_summable (2/3) (by norm_num)

theorem quartetSharpWeight_le_scalar (m : ℕ) :
    quartetSharpWeight m≤2*QuarticSharpScalarTail.f ((m:ℝ)+1) := by
  let x : ℝ := (m:ℝ)+1
  have hx1 : 1≤x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hx0 : 0<x := by linarith
  have hc := sharpFourierWeight_inv_square (m+1) (Nat.succ_pos _)
  rw [←coeff_shift_weight,Nat.cast_add,Nat.cast_one] at hc
  have hpi : 4/Real.pi≤2 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_three]
  have hc' : coeff m≤2*x^(-2:ℝ) := hc.trans
    (mul_le_mul_of_nonneg_right hpi (Real.rpow_nonneg hx0.le _))
  have hlog : 0≤1+Real.log x := by linarith [Real.log_nonneg hx1]
  unfold quartetSharpWeight QuarticSharpScalarTail.f
  change coeff m*x^(2/3:ℝ)*(1+Real.log x)≤2*(x^(-4/3:ℝ)*(1+Real.log x))
  calc
    _≤(2*x^(-2:ℝ))*x^(2/3:ℝ)*(1+Real.log x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hx0.le _)) hlog
    _=2*(x^(-2:ℝ)*x^(2/3:ℝ))*(1+Real.log x) := by ring
    _=_ := by rw [←Real.rpow_add hx0,show (-2:ℝ)+2/3=-4/3 by norm_num]; ring

/-- Actual one-dimensional tail is O(N^(-1/3) log N), with explicit
constant, by the exact scalar MVT/telescoping estimate. -/
theorem quartetSharpWeight_tail_le (M : ℕ) :
    (∑' i : ℕ,quartetSharpWeight (i+M))≤
      2*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) := by
  let N : ℕ := M+1
  have hN : 1≤N := by unfold N; omega
  have hs : Summable (fun i:ℕ=>QuarticSharpScalarTail.f ((N:ℝ)+(i:ℝ))) := by
    apply (summable_nat_add_iff 1).mp
    apply (QuarticSharpScalarTail.f_tsum_tail_summable N hN).congr
    intro i
    simp only [Nat.cast_add,Nat.cast_one]
    ring_nf
  have hw : Summable (fun i:ℕ=>quartetSharpWeight (i+M)) :=
    (summable_nat_add_iff M).2 quartetSharpWeight_summable
  have hle (i : ℕ) : quartetSharpWeight (i+M)≤
      2*QuarticSharpScalarTail.f ((N:ℝ)+(i:ℝ)) := by
    apply (quartetSharpWeight_le_scalar (i+M)).trans
    rw [show (((i+M:ℕ):ℝ)+1)=(N:ℝ)+(i:ℝ) by unfold N; push_cast; ring]
  calc
    _≤∑' i:ℕ,2*QuarticSharpScalarTail.f ((N:ℝ)+(i:ℝ)) :=
      hw.tsum_le_tsum hle (hs.mul_left 2)
    _=2*(∑' i:ℕ,QuarticSharpScalarTail.f ((N:ℝ)+(i:ℝ))) := tsum_mul_left
    _≤2*((N:ℝ)^(-1/3:ℝ)*(13+4*Real.log (N:ℝ))) :=
      mul_le_mul_of_nonneg_left (QuarticSharpScalarTail.f_tsum_tail_le N hN) (by norm_num)
    _=_ := by unfold N; push_cast; ring

theorem quartetSharpWeight_total_le : (∑' m,quartetSharpWeight m)≤26 := by
  have h := quartetSharpWeight_tail_le 0
  norm_num at h
  exact h

def quartetSharpEnvelope (z : QuartetIndex) : ℝ := ∏ i,quartetSharpWeight (z i)

theorem quartetSharpEnvelope_nonneg (z : QuartetIndex) : 0≤quartetSharpEnvelope z :=
  prod_nonneg (fun i _=>quartetSharpWeight_nonneg (z i))

theorem quartetSharpEnvelope_summable : Summable quartetSharpEnvelope :=
  QuarticTupleSupport.quartic_tuple_product_summable (fun _=>quartetSharpWeight)
    (fun _=>quartetSharpWeight_summable) (fun _=>quartetSharpWeight_nonneg)

theorem quartetSharpEnvelope_eq (z : QuartetIndex) :
    quartetSharpEnvelope z=quarticActualCoeff z*quartetGrowthProduct z := by
  unfold quartetSharpEnvelope quartetSharpWeight quartetGrowthProduct quartetGrowth quartetSize
  rw [quarticActualCoeff_eq_quartetCoeff]
  unfold quartetCoeff
  rw [←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  ring

theorem quartetSharpEnvelope_sum_box (M : ℕ) :
    (∑ z∈quartetBox M,quartetSharpEnvelope z)=(∑ i∈range M,quartetSharpWeight i)^4 := by
  unfold quartetSharpEnvelope quartetBox
  exact (Finset.sum_pow' (range M) quartetSharpWeight 4).symm

theorem quartetSharpEnvelope_tsum :
    (∑' z,quartetSharpEnvelope z)=(∑' m,quartetSharpWeight m)^4 := by
  have h := quartetSharpEnvelope_summable.hasSum.comp quartetBox_tendsto
  change Tendsto (fun M=>∑ z∈quartetBox M,quartetSharpEnvelope z) atTop
    (𝓝 (∑' z,quartetSharpEnvelope z)) at h
  have hw := (quartetSharpWeight_summable.hasSum.comp tendsto_finset_range).pow 4
  simp_rw [quartetSharpEnvelope_sum_box] at h
  exact tendsto_nhds_unique h hw

/-- Exact product-box tail then fourth-power difference bound.
This avoids independent union estimates and yields the same factor 4. -/
theorem quartetSharpEnvelope_tail_le (M : ℕ) :
    (∑' z : QuartetIndex,if z∈quartetBox M then 0 else quartetSharpEnvelope z)≤
      8*(26:ℝ)^3*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) := by
  classical
  let S := ∑' m,quartetSharpWeight m
  let s := ∑ i∈range M,quartetSharpWeight i
  have hs0 : 0 ≤ s := sum_nonneg (fun i _=>quartetSharpWeight_nonneg i)
  have hs : s ≤ S := quartetSharpWeight_summable.sum_le_tsum _ (fun i _=>quartetSharpWeight_nonneg i)
  have hS0 : 0 ≤ S := hs0.trans hs
  have hS : S ≤ 26 := quartetSharpWeight_total_le
  have htail : S-s=∑' i:ℕ,quartetSharpWeight (i+M) := by
    have h := quartetSharpWeight_summable.sum_add_tsum_nat_add M
    change s+(∑' i:ℕ,quartetSharpWeight (i+M))=S at h
    linarith
  have htail' := quartetSharpWeight_tail_le M
  rw [←htail] at htail'
  have hpow : S^3+S^2*s+S*s^2+s^3≤4*S^3 := by
    have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg S)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) hS0
    have h3 := pow_le_pow_left₀ hs0 hs 3
    nlinarith
  have hdiff : S^4-s^4≤4*S^3*(S-s) := by
    have h := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hs)
    nlinarith
  rw [quartic_tsum_tail_eq quartetSharpEnvelope_summable M,quartetSharpEnvelope_tsum,
    quartetSharpEnvelope_sum_box]
  change S^4-s^4≤_
  calc
    _≤4*S^3*(S-s) := hdiff
    _≤4*(26:ℝ)^3*(S-s) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hs)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS0 hS 3) (by norm_num)
    _≤4*(26:ℝ)^3*(2*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left htail' (by norm_num)
    _=_ := by ring

/-- Stronger rate for every nonnegative majorant bounded by the actual
frequency growth product, with completely explicit numeric factor and
the logarithmic inverse-third rate. -/
theorem quartic_cutoff_sharp_of_majorant (D : QuartetIndex→ℝ) (C : ℝ)
    (hC : 0≤C) (hD0 : ∀z,0≤D z)
    (hD : ∀z,D z≤C*quartetGrowthProduct z) (M : ℕ) :
    quarticMajorantTail D M≤
      (8*C*(26:ℝ)^3)*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) := by
  classical
  let f (z:QuartetIndex) := if z∈quartetBox M then 0 else quarticActualCoeff z*D z
  let u (z:QuartetIndex) := if z∈quartetBox M then 0 else quartetSharpEnvelope z
  let g (z:QuartetIndex) := C*u z
  have hu0 (z:QuartetIndex) : 0≤u z := by
    unfold u
    split
    · exact le_rfl
    · exact quartetSharpEnvelope_nonneg z
  have hu : Summable u := quartetSharpEnvelope_summable.of_nonneg_of_le hu0 (fun z=>by
    unfold u; split; exact quartetSharpEnvelope_nonneg z; exact le_rfl)
  have hg : Summable g := hu.mul_left C
  have hf0 (z:QuartetIndex) : 0≤f z := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (quarticActualCoeff_nonneg z) (hD0 z)
  have hfg (z:QuartetIndex) : f z≤g z := by
    unfold f g u
    by_cases hz : z∈quartetBox M
    · simp [hz]
    · simp only [hz,if_false,quartetSharpEnvelope_eq]
      have h := mul_le_mul_of_nonneg_left (hD z) (quarticActualCoeff_nonneg z)
      nlinarith
  have hf := hg.of_nonneg_of_le hf0 hfg
  change (∑' z,f z)≤_
  calc
    _≤∑' z,g z := hf.tsum_le_tsum hfg hg
    _=C*(∑' z,u z) := tsum_mul_left
    _≤C*(8*(26:ℝ)^3*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (quartetSharpEnvelope_tail_le M) hC
    _=_ := by ring

theorem actualQuartic_cutoff_sharp_rate (M : ℕ) :
    quarticMajorantTail quarticActualMajorant M≤
      (8*quartetTailRateBase*(26:ℝ)^3)*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) :=
  quartic_cutoff_sharp_of_majorant quarticActualMajorant quartetTailRateBase
    quartetTailRateBase_nonneg
    (fun z=>by
      unfold quarticActualMajorant quartetGlobalMajorant
      exact add_nonneg (quartetPairMajorant_nonneg _ (fun i=>Nat.succ_pos _))
        (mul_nonneg quartetLocalConst_nonneg (by positivity)))
    quartetActualMajorant_le_growthProduct M

theorem actualQuartic_atom_cutoff_sharp_rate (M : ℕ) :
    quarticMajorantTail quarticAtomMajorant M≤
      (8*quartetLimitConst*(26:ℝ)^3)*((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) :=
  quartic_cutoff_sharp_of_majorant quarticAtomMajorant quartetLimitConst
    quartetLimitConst_nonneg quarticAtomMajorant_nonneg quarticAtomMajorant_le_growthProduct M

theorem actualQuartic_H_sharp_rate (M : ℕ) :
    quarticH M≤
      (8*(quartetTailRateBase+quartetLimitConst)*(26:ℝ)^3)*
        ((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) := by
  have h1 := actualQuartic_cutoff_sharp_rate M
  have h2 := actualQuartic_atom_cutoff_sharp_rate M
  unfold quarticH
  calc
    _≤_ := add_le_add h1 h2
    _=_ := by ring

def normalizedQuarticSharpRateConst : ℝ :=
  |normalizedQuarticCutoff.K| * (8*(quartetTailRateBase+quartetLimitConst)*(26:ℝ)^3)

theorem actualQuartic_normalized_tail_sharp_rate (M : ℕ) :
    normalizedQuarticTail M≤normalizedQuarticSharpRateConst*
      ((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1)) := by
  have hH : 0≤quarticH M := by
    unfold quarticH
    exact add_nonneg (quarticH_bounds M).1 (quarticH_bounds M).2
  unfold normalizedQuarticTail normalizedQuarticSharpRateConst
  calc
    _≤|normalizedQuarticCutoff.K| * quarticH M :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hH
    _≤|normalizedQuarticCutoff.K| *
      ((8*(quartetTailRateBase+quartetLimitConst)*(26:ℝ)^3)*
        ((M:ℝ)+1)^(-1/3:ℝ)*(13+4*Real.log ((M:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (actualQuartic_H_sharp_rate M) (abs_nonneg _)
    _=_ := by ring

#print axioms quartetSharpWeight_tail_le
#print axioms quartetSharpWeight_total_le
#print axioms quartetSharpEnvelope_tail_le
#print axioms quartic_cutoff_sharp_of_majorant
#print axioms actualQuartic_cutoff_sharp_rate
#print axioms actualQuartic_atom_cutoff_sharp_rate
#print axioms actualQuartic_H_sharp_rate
#print axioms actualQuartic_normalized_tail_sharp_rate
end SineSquareTail
