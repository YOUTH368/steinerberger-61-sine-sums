/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticMixtureUpper
import NormalizedQuarticWeightMassExact
import NormalizedQuarticGapRational
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate

theorem fullResPower_integrable (q n : ℕ) (hq:0<q) (hn:1<n) :
    Integrable (fun y=>|fullResProfile q y|^n) := by
  have hM : Measurable (fullResProfile q) := by
    unfold fullResProfile
    apply Measurable.tsum
    intro k
    unfold positiveProfile
    exact measurable_const.mul ((cosTailErrorProfile_measurable.comp (by fun_prop)).neg)
  apply (localLpEnvelope_integrable (n:ℝ) (by exact_mod_cast hn)).mono'
  · exact (hM.abs.pow_const _).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    apply le_of_tendsto ((prefixResProfile_tendsto q hq y hy).abs.pow n)
    exact Eventually.of_forall (fun N=>prefixPower_dom q N n hq hn y hy)

theorem actualResPower_integrable (q n : ℕ) (hq:0<q) (hn:1<n) :
    Integrable (fun y=>|actualResProfile q y|^n) := by
  have hW := qWeightMass_pos q hq
  have he : (fun y=>|actualResProfile q y|^n) =
      fun y=>(qWeightMass q)^n*|fullResProfile q ((q:ℝ)*y)|^n := by
    funext y
    rw [actualResProfile_eq_scaled q hq,abs_mul,abs_of_pos hW,mul_pow]
  rw [he]
  exact ((integrable_comp_mul_left_iff (fun y=>|fullResProfile q y|^n)
    (R:=(q:ℝ)) (by exact_mod_cast hq.ne')).2 (fullResPower_integrable q n hq hn)).const_mul _

def actualCubicCoefficient (q m : ℕ) : ℝ :=
  ∫ y,actualResProfile q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)

theorem actualCubicCoefficient_upper (q m : ℕ) (hq : 0<q) :
    0≤actualCubicCoefficient q m ∧
      actualCubicCoefficient q m≤(21/10)*(qWeightMass q)^3/(q:ℝ) := by
  constructor
  · exact actualResProfile_cubic_cos_nonneg q m hq
  · unfold actualCubicCoefficient
    have hI := actualResPower_integrable q 3 hq (by decide)
    have h := hI.mono'
        (by
          have hm : Measurable (actualResProfile q) := by
            unfold actualResProfile
            apply Measurable.tsum
            intro k
            unfold positiveProfile
            exact measurable_const.mul ((cosTailErrorProfile_measurable.comp (by fun_prop)).neg)
          exact (show Measurable (fun y=>actualResProfile q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)) by fun_prop).aestronglyMeasurable)
        (Eventually.of_forall (fun y=>by
          rw [Real.norm_eq_abs,abs_mul,abs_pow]
          exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)))
    refine (integral_mono h hI (fun y=>?_)).trans (actualResProfile_L3_upper q hq)
    exact (le_abs_self _).trans (by rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _))

def actualBTerm (q k : ℕ) : ℝ :=
  if q∣k+1 then 0 else qWeight 1 k*actualCubicCoefficient q (k+1)

def actualB (q : ℕ) : ℝ := 2*∑' k,actualBTerm q k

theorem actualBTerm_bounds (q k : ℕ) (hq:0<q) :
    0≤actualBTerm q k ∧ actualBTerm q k≤qWeight 1 k*((21/10)*(qWeightMass q)^3/(q:ℝ)) := by
  have hW1 : 0≤qWeight 1 k := (mul_nonneg (by positivity) (by positivity)).trans (qWeight_pointwise 1 k (by decide)).1
  have hWq := qWeightMass_pos q hq
  have h:= actualCubicCoefficient_upper q (k+1) hq
  unfold actualBTerm
  split
  · exact ⟨le_rfl,by positivity⟩
  · exact ⟨mul_nonneg hW1 h.1,mul_le_mul_of_nonneg_left h.2 hW1⟩

theorem actualBTerm_summable (q : ℕ) (hq:0<q) : Summable (actualBTerm q) :=
  ((qWeight_summable 1 (by decide)).mul_right _).of_nonneg_of_le
    (fun k=>(actualBTerm_bounds q k hq).1) (fun k=>(actualBTerm_bounds q k hq).2)

theorem actualB_upper (q : ℕ) (hq : 0<q) :
    0≤actualB q ∧ actualB q ≤(27/10)*(qWeightMass q)^3/(q:ℝ) := by
  unfold actualB
  constructor
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun k=>(actualBTerm_bounds q k hq).1)
  · have h := (actualBTerm_summable q hq).tsum_le_tsum
          (fun k=>(actualBTerm_bounds q k hq).2) ((qWeight_summable 1 (by decide)).mul_right _)
    rw [tsum_mul_right,←qWeightMass,qWeightMass_one_exact] at h
    have hW := qWeightMass_pos q hq
    have hC : 2*(2/Real.pi)*(21/10)≤27/10 := by
      have h : (2:ℝ)/Real.pi≤100/157 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_d4]
      linarith
    calc
      _ ≤ 2*((2/Real.pi)*((21/10)*(qWeightMass q)^3/(q:ℝ))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (2*(2/Real.pi)*(21/10))*((qWeightMass q)^3/(q:ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)

#print axioms actualCubicCoefficient_upper
#print axioms actualB_upper
end NormalizedQuarticGap
