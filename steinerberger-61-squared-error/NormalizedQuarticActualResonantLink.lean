/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticFullCubicQ2
import QuarticNormalizedWeightLog
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
namespace NormalizedQuarticGap
open SineResonance NormalizedQuarticBox SineSquareTail Stein61Rate Stein61Fourier

theorem qWeight_eq_actual (q k : ℕ) (hq : 0 < q) :
    qWeight q k=sharpFourierWeight (q*(k+1)) := by
  have h := qWeight_positive_label q (k+1) hq (by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [h,actual_mode_weight_formula _ (Nat.mul_pos hq (by omega)),Nat.cast_mul]
  ring_nf

theorem qWeightMass_eq_actual (q : ℕ) (hq : 0 < q) :
    qWeightMass q=∑' k : ℕ,sharpFourierWeight (q*(k+1)) := by
  unfold qWeightMass
  exact tsum_congr (fun k=>qWeight_eq_actual q k hq)

def actualResProfile (q : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ,sharpFourierWeight (q*(k+1))*positiveProfile (q*(k+1)) y

theorem actualResProfile_eq_scaled (q : ℕ) (hq : 0 < q) (y : ℝ) :
    actualResProfile q y=qWeightMass q*fullResProfile q ((q:ℝ)*y) := by
  unfold actualResProfile fullResProfile
  rw [←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [fullResWeight_succ,←qWeight_eq_actual q k hq]
  unfold positiveProfile
  rw [Nat.cast_mul,show (q:ℝ)*((k+1:ℕ):ℝ)*y=((k+1:ℕ):ℝ)*((q:ℝ)*y) by ring]
  have hW := qWeightMass_pos q hq
  field_simp

theorem actualResProfile_cubic_cos_eq (q m : ℕ) (hq : 0 < q) :
    (∫ y,actualResProfile q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)) =
      (qWeightMass q)^3/(q:ℝ)*
        (∫ t,fullResProfile q t^3*Real.cos (2*Real.pi*((m:ℝ)/(q:ℝ))*t)) := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  let f (t : ℝ) := fullResProfile q t^3*Real.cos (2*Real.pi*((m:ℝ)/(q:ℝ))*t)
  have he : (fun y=>actualResProfile q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)) =
      (fun y=>(qWeightMass q)^3*f ((q:ℝ)*y)) := by
    funext y
    rw [actualResProfile_eq_scaled q hq,mul_pow]
    unfold f
    rw [show 2*Real.pi*((m:ℝ)/(q:ℝ))*((q:ℝ)*y)=2*Real.pi*(m:ℝ)*y by field_simp]
    ring
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f]
  simp only [abs_of_pos (inv_pos.mpr hqR),smul_eq_mul,div_eq_mul_inv]
  unfold f
  ring

theorem actualResProfile_cubic_cos_nonneg (q m : ℕ) (hq : 0 < q) :
    0≤∫ y,actualResProfile q y^3*Real.cos (2*Real.pi*(m:ℝ)*y) := by
  rw [actualResProfile_cubic_cos_eq q m hq]
  exact mul_nonneg (by have h:=qWeightMass_pos q hq; positivity) (fullResCube_nonneg q hq _)

theorem actualResProfile_q3_cubic_lower (m : ℕ) (hm : m=1∨m=2) :
    (qWeightMass 3)^3/9≤∫ y,actualResProfile 3 y^3*Real.cos (2*Real.pi*(m:ℝ)*y) := by
  rw [actualResProfile_cubic_cos_eq 3 m (by decide)]
  have h := fullResCube_q3_lower (m:ℤ) (by rcases hm with rfl|rfl <;> simp)
  norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h ⊢
  calc
    _ = (qWeightMass 3)^3/3*(1/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by have hW:=qWeightMass_pos 3 (by decide); positivity)

theorem actualResProfile_q2_cubic_lower :
    (qWeightMass 2)^3/20≤∫ y,actualResProfile 2 y^3*Real.cos (2*Real.pi*y) := by
  have h := actualResProfile_cubic_cos_eq 2 1 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,mul_one] at h
  rw [h]
  calc
    _ = (qWeightMass 2)^3/2*(1/10) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fullResCube_q2_lower (by have hW:=qWeightMass_pos 2 (by decide); positivity)

#print axioms actualResProfile_q2_cubic_lower
#print axioms qWeightMass_eq_actual
#print axioms actualResProfile_cubic_cos_eq
#print axioms actualResProfile_q3_cubic_lower
end NormalizedQuarticGap
