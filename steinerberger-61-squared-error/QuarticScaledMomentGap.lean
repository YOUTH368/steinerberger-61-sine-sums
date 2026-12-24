/- SPDX-License-Identifier: MIT -/
import QuarticNormalizedWeightMoment
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace SineResonance
open SineSquareTail Stein61 Stein61Rate Stein61Fourier

def resonantWeightSum (q : ℕ) (K : Finset ℕ) : ℝ :=
  ∑ k∈K,sharpFourierWeight (q*k)

theorem resonantWeightSum_pos (q : ℕ) (K : Finset ℕ) (h1 : 1∈K) :
    0<resonantWeightSum q K := by
  exact (positive_sharpFourierWeight (q*1)).trans_le
    (single_le_sum (fun j _=>sharpPrefix_weight_nonneg (q*j)) h1)

theorem finiteResProfile_image_eq (q : ℕ) (K : Finset ℕ) (hq : 0<q) (h1 : 1∈K) (y : ℝ) :
    finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y =
      resonantWeightSum q K * normalizedResProfile q K ((q:ℝ)*y) := by
  unfold finiteResProfile normalizedResProfile
  rw [Finset.sum_image (fun a _ b _ hab=>Nat.eq_of_mul_eq_mul_left hq hab),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold normalizedResWeight resonantWeightSum
  have hw := resonantWeightSum_pos q K h1
  unfold resonantWeightSum at hw
  rw [Nat.cast_mul,show (q:ℝ)*(k:ℝ)*y=(k:ℝ)*((q:ℝ)*y) by ring]
  field_simp

theorem quartic_scaled_moment_gap (q : ℕ) (K : Finset ℕ) (hq : 0<q)
    (hK : ∀ k∈K,0 < k) (h1 : 1∈K) :
    (resonantWeightSum q K)^4/(q:ℝ)/1000 ≤
      (∫ y,finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y^4)/2 -
      ∫ y,|y| *finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y^4 := by
  let W := resonantWeightSum q K
  let f := normalizedResProfile q K
  have hqP : 0<(q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hM : (∫ y,finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y^4) =
      W^4/(q:ℝ)*(∫ y,f y^4) := by
    simp_rw [finiteResProfile_image_eq q K hq h1,mul_pow]
    change (∫ y,W^4*f ((q:ℝ)*y)^4)=_
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun y=>f y^4)]
    simp [abs_of_pos (inv_pos.mpr hqP),div_eq_mul_inv]
    ring
  have hI : (∫ y,|y| *finiteResProfile (K.image (fun k=>q*k)) sharpFourierWeight y^4) =
      W^4/(q:ℝ)^2*(∫ y,|y| *f y^4) := by
    simp_rw [finiteResProfile_image_eq q K hq h1,mul_pow]
    change (∫ y,|y| *(W^4*f ((q:ℝ)*y)^4))=_
    have he : (fun y=>|y| *(W^4*f ((q:ℝ)*y)^4))=
        (fun y=>W^4/(q:ℝ)*(|(q:ℝ)*y| *f ((q:ℝ)*y)^4)) := by
      funext y
      rw [abs_mul,abs_of_pos hqP]
      field_simp
    rw [he,integral_const_mul,Measure.integral_comp_mul_left (fun y=>|y| *f y^4)]
    simp [abs_of_pos (inv_pos.mpr hqP),div_eq_mul_inv]
    ring
  rw [hM,hI]
  change W^4/(q:ℝ)/1000 ≤ _
  have hg := normalizedResProfile_moment_gap q K hq hK h1
  change 1/1000≤(∫ y,f y^4)/2-∫ y,|y| *f y^4 at hg
  have hI0 : 0≤∫ y,|y| *f y^4 := integral_nonneg (fun _=>by positivity)
  have hq2 : (q:ℝ)≤(q:ℝ)^2 := by nlinarith
  have hcoef : W^4/(q:ℝ)^2≤ W^4/(q:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hqP hq2
  have h := mul_le_mul_of_nonneg_left hg (show 0≤W^4/(q:ℝ) by positivity)
  have h' := mul_le_mul_of_nonneg_right hcoef hI0
  nlinarith

#print axioms finiteResProfile_image_eq
#print axioms quartic_scaled_moment_gap
end SineResonance
