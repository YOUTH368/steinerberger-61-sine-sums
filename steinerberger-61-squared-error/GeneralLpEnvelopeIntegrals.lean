/- SPDX-License-Identifier: MIT -/
import GeneralLpWindow
set_option warningAsError true
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace SineSquareTail
open Stein61Rate

theorem localLpEnvelope_neg_half_integral (p R : ℝ) :
    (∫ y in Iio (-R), localLpEnvelope p y) = ∫ y in Ioi R, localLpEnvelope p y := by
  rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self ((Iio (-R)).indicator (localLpEnvelope p)) volume]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (Iio (-R)).indicator (localLpEnvelope p) (-y) = (Ioi R).indicator (localLpEnvelope p) y
  by_cases h : R<y
  · rw [indicator_of_mem (show -y∈Iio (-R) from neg_lt_neg h),
      indicator_of_mem (show y∈Ioi R from h),localLpEnvelope_even p y]
  · rw [indicator_of_notMem (show -y∉Iio (-R) from fun hh => h (neg_lt_neg_iff.mp hh)),
      indicator_of_notMem (show y∉Ioi R from h)]

theorem localLpEnvelope_pos_tail_integral (p R : ℝ) (hp : 1<p) (hR : 1≤R) :
    (∫ y in Ioi R, localLpEnvelope p y) = R^(1-p)/(p-1) := by
  have hR0 : 0<R := by linarith
  rw [show (∫ y in Ioi R, localLpEnvelope p y) = ∫ y in Ioi R, y^(-p) by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1<y := hR.trans_lt hy
    unfold localLpEnvelope
    rw [abs_of_pos (by linarith),if_neg (not_le_of_gt hy1)]]
  rw [integral_Ioi_rpow_of_lt (by linarith : -p< -1) hR0]
  rw [show -p+1=1-p by ring]
  field_simp [show p-1≠0 by linarith,show 1-p≠0 by linarith]
  ring

theorem localLpEnvelope_tail_integral (p R : ℝ) (hp : 1<p) (hR : 1≤R) :
    (∫ y in (Icc (-R) R)ᶜ, localLpEnvelope p y) = 2*R^(1-p)/(p-1) := by
  have he : (Icc (-R) R)ᶜ=Iio (-R) ∪ Ioi R := by
    ext x
    simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi,not_and_or,not_le]
  have hd : Disjoint (Iio (-R)) (Ioi R) := Set.disjoint_left.mpr (by
    intro x hx hx'
    exact (not_lt_of_ge (show -R≤R by linarith)) (hx'.trans hx))
  rw [he,setIntegral_union hd measurableSet_Ioi (localLpEnvelope_integrable p hp).integrableOn
    (localLpEnvelope_integrable p hp).integrableOn,localLpEnvelope_neg_half_integral,
    localLpEnvelope_pos_tail_integral p R hp hR]
  ring

theorem localLpEnvelope_integral_eq (p : ℝ) (hp : 1<p) :
    (∫ y, localLpEnvelope p y) = 4*(logSinRateConst+2*p)^p+2/(p-1) := by
  let A := (logSinRateConst+2*p)^p
  have hmid : (∫ y in Ioc (0:ℝ) 1, localLpEnvelope p y)=2*A := by
    rw [show (∫ y in Ioc (0:ℝ) 1, localLpEnvelope p y) =
      ∫ y in Ioc (0:ℝ) 1,A*y^(-(1/2):ℝ) by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      unfold localLpEnvelope
      rw [abs_of_nonneg hy.1.le,if_pos hy.2]]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : -1< -(1/2:ℝ)))]
    norm_num [Real.zero_rpow (by norm_num : -(1/2:ℝ)+1≠0)]
    ring
  have hpos : (∫ y in Ioi (0:ℝ), localLpEnvelope p y)=2*A+1/(p-1) := by
    have he : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor <;> intro h
      · rcases h with h|h <;> linarith
      · by_cases hx : x≤1
        · exact Or.inl ⟨h,hx⟩
        · exact Or.inr (lt_of_not_ge hx)
    have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr (fun _ hx hx' => (not_lt_of_ge hx.2) hx')
    rw [← he,setIntegral_union hd measurableSet_Ioi (localLpEnvelope_integrable p hp).integrableOn
      (localLpEnvelope_integrable p hp).integrableOn,hmid,
      localLpEnvelope_pos_tail_integral p 1 hp (by norm_num),Real.one_rpow]
  have htotal := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic (localLpEnvelope_integrable p hp)
  rw [compl_Iic,integral_Iic_eq_integral_Iio,show (0:ℝ)= -(0:ℝ) by norm_num,
    localLpEnvelope_neg_half_integral p 0,neg_zero,hpos] at htotal
  dsimp only [A] at htotal
  rw [← htotal]
  ring

#print axioms localLpEnvelope_tail_integral
#print axioms localLpEnvelope_integral_eq
end SineSquareTail
