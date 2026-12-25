/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticActualResonantLink
import NormalizedQuarticWeightMassExact
import SingleModeActualProfileDerivative
import QuarticProfileSharpBounds
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

def originScalar (z:ℝ):ℝ := -cosTailErrorProfile (z/(2*Real.pi))
def originWeight (k:ℕ):ℝ := Real.pi*qWeight 1 k
def originProfile (z:ℝ):ℝ := Real.pi*actualResProfile 1 (z/(2*Real.pi))

theorem originWeight_nonneg (k:ℕ) : 0≤originWeight k :=
  mul_nonneg Real.pi_pos.le (qWeight_nonneg 1 k (by decide))

theorem originWeight_eq (k:ℕ) :
    originWeight k=4/(4*((k+1:ℕ):ℝ)^2-1) := by
  unfold originWeight
  have h := qWeight_positive_label 1 (k+1) (by decide) (by omega)
  simp only [Nat.add_sub_cancel,Nat.cast_one,one_pow,mul_one] at h
  rw [h]
  have hd : 0<4*((k+1:ℕ):ℝ)^2-1 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  field_simp

theorem originWeight_summable : Summable originWeight :=
  (qWeight_summable 1 (by decide)).mul_left _

theorem originWeight_sum : (∑' k:ℕ,originWeight k)=2 := by
  unfold originWeight
  rw [tsum_mul_left,←show qWeightMass 1=∑' k:ℕ,qWeight 1 k from rfl,qWeightMass_one_exact]
  field_simp

theorem originWeight_prefix (N:ℕ) :
    (∑ k∈range N,originWeight k)=2*(1-1/(2*(N:ℝ)+1)) := by
  unfold originWeight
  rw [←Finset.mul_sum,q1Weight_prefix]
  field_simp

theorem originWeight_tail (N:ℕ) :
    (∑' k:ℕ,originWeight (k+N))=2/(2*(N:ℝ)+1) := by
  have h := originWeight_summable.sum_add_tsum_nat_add N
  rw [originWeight_prefix,originWeight_sum] at h
  calc
    _ = 2-2*(1-1/(2*(N:ℝ)+1)) := by linarith
    _ = _ := by ring

theorem originProfile_eq_tsum (z:ℝ) :
    originProfile z=∑' k:ℕ,originWeight k*originScalar (((k+1:ℕ):ℝ)*z) := by
  unfold originProfile actualResProfile originWeight originScalar
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [qWeight_eq_actual 1 k (by decide)]
  unfold positiveProfile
  simp only [one_mul]
  rw [show ((k+1:ℕ):ℝ)*(z/(2*Real.pi))=((k+1:ℕ):ℝ)*z/(2*Real.pi) by ring]
  ring

theorem originScalar_far (z:ℝ) (hz:0<z) : |originScalar z|≤2/z := by
  unfold originScalar
  rw [abs_neg]
  have h := actual_positive_profile_abs_far (z/(2*Real.pi)) (by positivity)
  rw [abs_of_pos (by positivity : 0<z/(2*Real.pi)),show Real.pi*(z/(2*Real.pi))=z/2 by field_simp] at h
  exact h.trans_eq (by field_simp)

theorem originTerm_summable (z:ℝ) (hz:0<z) :
    Summable (fun k:ℕ=>originWeight k*originScalar (((k+1:ℕ):ℝ)*z)) := by
  apply ((originWeight_summable.mul_right (2/z)).of_norm_bounded (fun k=>?_))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (originWeight_nonneg k)]
  apply mul_le_mul_of_nonneg_left _ (originWeight_nonneg k)
  refine (originScalar_far _ (by positivity)).trans ?_
  apply div_le_div_of_nonneg_left (by norm_num) hz
  have hk : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos k)
  nlinarith

theorem originProfile_prefix_error (z:ℝ) (hz:0<z) (N:ℕ) :
    |originProfile z-(∑ k∈range N,originWeight k*originScalar (((k+1:ℕ):ℝ)*z))|≤
      4/((2*(N:ℝ)+1)*((N+1:ℕ):ℝ)*z) := by
  rw [originProfile_eq_tsum,←(originTerm_summable z hz).sum_add_tsum_nat_add N,add_sub_cancel_left]
  let C := 2/(((N+1:ℕ):ℝ)*z)
  have hS : Summable (fun k:ℕ=>originWeight (k+N)) := (summable_nat_add_iff N).2 originWeight_summable
  have hM := hS.mul_right C
  have hle : ∀ k:ℕ, |originWeight (k+N)*originScalar (((k+N+1:ℕ):ℝ)*z)|≤originWeight (k+N)*C := by
    intro k
    rw [abs_mul,abs_of_nonneg (originWeight_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (originWeight_nonneg _)
    refine (originScalar_far _ (by positivity)).trans ?_
    unfold C
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
    omega
  have hs := hM.of_nonneg_of_le (fun _=>abs_nonneg _) hle
  have h := norm_tsum_le_tsum_norm (f:=fun k:ℕ=>originWeight (k+N)*originScalar (((k+N+1:ℕ):ℝ)*z))
    (by simpa only [Real.norm_eq_abs] using hs)
  simp only [Real.norm_eq_abs] at h
  refine h.trans ?_
  refine (hs.tsum_le_tsum hle hM).trans_eq ?_
  rw [tsum_mul_right,originWeight_tail]
  unfold C
  rw [div_mul_div_comm]
  ring_nf

#print axioms originProfile_prefix_error
end NormalizedQuarticGap
