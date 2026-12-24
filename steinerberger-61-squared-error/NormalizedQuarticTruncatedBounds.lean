/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticTruncatedProfile
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic NormalizedQuarticBox

theorem truncatedResProfile_Lp_scaling (M q n : ℕ) (hq:0<q) :
    (∫ y,|truncatedResProfile M q y|^n)=
      (qWeightMass q)^n/(q:ℝ)*
        (∫ t,|finiteResProfile (prefixModes (M/q)) (fullResWeight q) t|^n) := by
  have hW := qWeightMass_pos q hq
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  let f := fun t=>|finiteResProfile (prefixModes (M/q)) (fullResWeight q) t|^n
  have he : (fun y=>|truncatedResProfile M q y|^n) =
      fun y=>(qWeightMass q)^n*f ((q:ℝ)*y) := by
    funext y
    rw [truncatedResProfile_eq_scaled M q hq,abs_mul,abs_of_pos hW,mul_pow]
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f,
    abs_of_pos (inv_pos.mpr hqR),smul_eq_mul]
  unfold f
  ring

theorem truncatedM_nonneg (M q : ℕ) : 0≤truncatedM M q :=
  integral_nonneg (fun _=>by positivity)

theorem truncatedM_upper (M q : ℕ) (hq:0<q) :
    truncatedM M q≤(13/2)*(qWeightMass q)^4/(q:ℝ) := by
  have he : truncatedM M q=(∫ y,|truncatedResProfile M q y|^4) := by
    unfold truncatedM
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change truncatedResProfile M q y^4=|truncatedResProfile M q y|^4
    rw [←abs_pow,abs_of_nonneg (by positivity)]
  rw [he,truncatedResProfile_Lp_scaling M q 4 hq]
  have hh := (resPrefixPower_integral_le q (M/q) 4 hq (by decide)).trans scalarProfile_L4
  calc
    _≤(qWeightMass q)^4/(q:ℝ)*(13/2) := mul_le_mul_of_nonneg_left hh (by have h:=qWeightMass_pos q hq; positivity)
    _=_ := by ring

theorem truncatedResProfile_L3_upper (M q : ℕ) (hq:0<q) :
    (∫ y,|truncatedResProfile M q y|^3)≤(21/10)*(qWeightMass q)^3/(q:ℝ) := by
  rw [truncatedResProfile_Lp_scaling M q 3 hq]
  have hh := (resPrefixPower_integral_le q (M/q) 3 hq (by decide)).trans scalarProfile_L3
  calc
    _≤(qWeightMass q)^3/(q:ℝ)*(21/10) := mul_le_mul_of_nonneg_left hh (by have h:=qWeightMass_pos q hq; positivity)
    _=_ := by ring

theorem truncatedResPower_integrable (M q n : ℕ) (hq:0<q) (hn:1<n) :
    Integrable (fun y=>|truncatedResProfile M q y|^n) := by
  unfold truncatedResProfile
  have hS : ∀ k∈(sharpPositivePrefix (M/q)).image (fun k=>q*k),0<k := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact Nat.mul_pos hq ((sharpPositivePrefix_mem _ _).1 hj).1
  have h := finiteResProfile_power_integrable _ sharpFourierWeight hS
      (n:ℝ) (by exact_mod_cast hn)
  simpa only [Real.rpow_natCast] using h

theorem truncatedCubicCoefficient_nonneg (M q m : ℕ) (hq:0<q) :
    0≤truncatedCubicCoefficient M q m := by
  rw [truncatedCubicCoefficient_eq_scaled M q m hq]
  apply mul_nonneg (by have h:=qWeightMass_pos q hq; positivity)
  rw [finiteResProfile_fourier_cube_eq _ _ (fun k hk=>(prefixModes_mem _ _).1 hk |>.1)]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro k hk
  exact mixedWeightedTerm_integral_nonneg _ _ _ _ ((prefixModes_mem _ _).1 hi |>.1)
    ((prefixModes_mem _ _).1 hj |>.1) ((prefixModes_mem _ _).1 hk |>.1)
    (fullResWeight_nonneg _ _ hq) (fullResWeight_nonneg _ _ hq) (fullResWeight_nonneg _ _ hq) _

theorem truncatedCubicCoefficient_upper (M q m : ℕ) (hq:0<q) :
    0≤truncatedCubicCoefficient M q m ∧
      truncatedCubicCoefficient M q m≤(21/10)*(qWeightMass q)^3/(q:ℝ) := by
  refine ⟨truncatedCubicCoefficient_nonneg M q m hq,?_⟩
  unfold truncatedCubicCoefficient
  have hI := truncatedResPower_integrable M q 3 hq (by decide)
  have hm : Measurable (truncatedResProfile M q) := by
    unfold truncatedResProfile
    simp_rw [finiteResProfile_eq_positive_sum,positiveProfile]
    have h := cosTailErrorProfile_measurable
    fun_prop
  have h := hI.mono'
    ((show Measurable (fun y=>truncatedResProfile M q y^3*Real.cos (2*Real.pi*(m:ℝ)*y)) by fun_prop).aestronglyMeasurable)
    (Eventually.of_forall (fun y=>by
      rw [Real.norm_eq_abs,abs_mul,abs_pow]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)))
  refine (integral_mono h hI (fun y=>?_)).trans (truncatedResProfile_L3_upper M q hq)
  exact (le_abs_self _).trans (by rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _))

theorem truncatedCubicCoefficient_q2_lower (M : ℕ) (hM:260≤M) :
    (qWeightMass 2)^3/20≤truncatedCubicCoefficient M 2 1 := by
  rw [truncatedCubicCoefficient_eq_scaled M 2 1 (by decide)]
  norm_num only [Nat.cast_ofNat,Nat.cast_one]
  have hN : 130≤M/2 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have h := (actual_finite_q2_cubic_lower (prefixModes (M/2)) (fullResWeight 2)
    (fun k hk=>(prefixModes_mem _ _).1 hk |>.1) (fun k _=>fullResWeight_nonneg _ _ (by decide))
    (fun k hk hkN=>(prefixModes_mem _ _).2 ⟨hk,hkN.trans hN⟩)
    (fun k _ hk=>fullResWeight_q2_floor k hk)).le
  calc
    _ = (qWeightMass 2)^3/2*(1/10) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by have hW:=qWeightMass_pos 2 (by decide); positivity)

theorem truncatedCubicCoefficient_q3_lower (M m : ℕ) (hM:390≤M) (hm:m=1∨m=2) :
    (qWeightMass 3)^3/9≤truncatedCubicCoefficient M 3 m := by
  rw [truncatedCubicCoefficient_eq_scaled M 3 m (by decide)]
  norm_num only [Nat.cast_ofNat]
  have hN : 130≤M/3 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have h := (actual_finite_q3_cubic_lower (m:ℤ) (by rcases hm with rfl|rfl <;> simp)
    (prefixModes (M/3)) (fullResWeight 3)
    (fun k hk=>(prefixModes_mem _ _).1 hk |>.1) (fun k _=>fullResWeight_nonneg _ _ (by decide))
    (fun k hk hkN=>(prefixModes_mem _ _).2 ⟨hk,hkN.trans hN⟩)
    (fun k _ hk=>fullResWeight_q3_floor k hk)).le
  norm_num only [Int.cast_natCast] at h
  calc
    _ = (qWeightMass 3)^3/3*(1/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by have hW:=qWeightMass_pos 3 (by decide); positivity)

theorem truncatedM_tendsto_one :
    Tendsto (fun M=>truncatedM M 1) atTop (𝓝 (actualM 1)) := by
  have ht := fullResPower_tendsto 1 4 (by decide) (by decide)
  have he (M : ℕ) : truncatedM M 1=(qWeightMass 1)^4*
      ∫ y,|finiteResProfile (prefixModes M) (fullResWeight 1) y|^4 := by
    unfold truncatedM
    have h := truncatedResProfile_Lp_scaling M 1 4 (by decide)
    simp only [Nat.div_one,Nat.cast_one,div_one] at h
    convert h using 2
    funext y
    rw [←abs_pow,abs_of_nonneg (by positivity)]
  have he' : actualM 1=(qWeightMass 1)^4*∫ y,|fullResProfile 1 y|^4 := by
    unfold actualM
    have hf : (fun y=>actualResProfile 1 y^4)=
      (fun y=>(qWeightMass 1)^4*|fullResProfile 1 y|^4) := by
      funext y
      rw [actualResProfile_eq_scaled 1 (by decide),Nat.cast_one,one_mul,mul_pow,←abs_pow,abs_of_nonneg (by positivity)]
    rw [hf,integral_const_mul]
  simp_rw [he,he']
  exact ht.const_mul _

theorem truncatedM_one_eventually_lower :
    ∀ᶠ M in atTop, (3:ℝ)/8 < truncatedM M 1 :=
  (tendsto_order.1 truncatedM_tendsto_one).1 _ actualResProfile_one_M1_lower

#print axioms truncatedM_upper
#print axioms truncatedCubicCoefficient_upper
#print axioms truncatedCubicCoefficient_q2_lower
#print axioms truncatedCubicCoefficient_q3_lower
#print axioms truncatedM_one_eventually_lower
end NormalizedQuarticGap
