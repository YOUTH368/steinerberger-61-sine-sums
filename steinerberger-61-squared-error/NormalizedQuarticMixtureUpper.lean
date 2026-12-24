/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticScalarMoments
import NormalizedQuarticActualResonantLink
import Mathlib.Analysis.Convex.Jensen
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate SingleModeSuperquadratic

theorem profilePower_integrable_nat (n : ℕ) (hn:1<n) :
    Integrable (fun y=>|cosTailErrorProfile y|^n) := by
  have h := profile_power_integrable (n:ℝ) (by exact_mod_cast hn)
  simpa only [Real.rpow_natCast] using h

theorem resPrefix_jensen (q N n : ℕ) (hq : 0<q) (hn : 0<n) (y : ℝ) :
    |finiteResProfile (prefixModes N) (fullResWeight q) y|^n≤
      ∑ k∈prefixModes N,fullResWeight q k*|positiveProfile k y|^n := by
  let S := prefixModes N
  let w := fullResWeight q
  let A := ∑ k∈S,w k
  have hA : A≤1 := by
    have h:=prefixCoeffMass_le_one q N hq
    unfold finiteModeCoeffMass at h
    simp_rw [abs_of_nonneg (fullResWeight_nonneg _ _ hq)] at h
    exact h
  have hv : 0≤1-A := by linarith
  have hsum : (1-A)+∑ k∈S,w k=1 := by unfold A; ring
  have h := (convexOn_pow (𝕜:=ℝ) n).map_add_sum_le
    (t:=S) (w:=w) (v:=1-A) (q:=(0:ℝ)) (p:=fun k=>|positiveProfile k y|)
    (fun k _=>fullResWeight_nonneg _ _ hq) hsum
    (fun k _=>mem_Ici.mpr (abs_nonneg _)) hv (mem_Ici.mpr le_rfl)
  simp only [smul_eq_mul,mul_zero,zero_add,zero_pow (Nat.ne_of_gt hn)] at h
  rw [finiteResProfile_eq_positive_sum]
  have ha : |∑ k∈S,w k*positiveProfile k y|≤∑ k∈S,w k*|positiveProfile k y| := by
    refine (Finset.abs_sum_le_sum_abs (fun k=>w k*positiveProfile k y) S).trans_eq ?_
    apply Finset.sum_congr rfl
    intro k _
    rw [abs_mul,abs_of_nonneg (fullResWeight_nonneg q k hq)]
  exact (pow_le_pow_left₀ (abs_nonneg _) ha n).trans h

theorem prefixPower_dom (q N n : ℕ) (hq : 0<q) (hn:1<n) (y:ℝ) (hy:y≠0) :
    |finiteResProfile (prefixModes N) (fullResWeight q) y|^n ≤
      localLpEnvelope (n:ℝ) y := by
  have hp : (1:ℝ)<n := by exact_mod_cast hn
  have h := weighted_finset_power_bound (prefixModes N) (fullResWeight q)
    (fun k=>positiveProfile k y) (n:ℝ) (localLpEnvelope (n:ℝ) y) (by linarith)
    (localLpEnvelope_nonneg _ _ (by linarith)) (fun k hk=>by
      unfold positiveProfile
      rw [abs_neg]
      exact profile_power_bound_dilated _ _ hp hy k ((prefixModes_mem _ _).1 hk |>.1))
  rw [←finiteResProfile_eq_positive_sum] at h
  simp only [Real.rpow_natCast] at h
  exact h.trans (mul_le_of_le_one_left (localLpEnvelope_nonneg _ _ (by linarith))
    ((pow_le_pow_left₀ (finiteModeCoeffMass_nonneg _ _) (prefixCoeffMass_le_one q N hq) n).trans_eq (by simp)))

theorem fullResPower_tendsto (q n : ℕ) (hq : 0<q) (hn:1<n) :
    Tendsto (fun N=>∫ y,|finiteResProfile (prefixModes N) (fullResWeight q) y|^n)
      atTop (𝓝 (∫ y,|fullResProfile q y|^n)) := by
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (localLpEnvelope (n:ℝ))
  · apply Eventually.of_forall
    intro N
    simp_rw [finiteResProfile_eq_positive_sum,positiveProfile]
    have hh := cosTailErrorProfile_measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro N
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact prefixPower_dom q N n hq hn y hy
  · exact localLpEnvelope_integrable _ (by exact_mod_cast hn)
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    exact ((prefixResProfile_tendsto q hq y hy).abs.pow n)

theorem profile_modePower_integral (k n : ℕ) (hk:0<k) :
    (∫ y,|positiveProfile k y|^n) = (∫ y,|cosTailErrorProfile y|^n)/(k:ℝ) := by
  unfold positiveProfile
  simp only [abs_neg]
  have h := Measure.integral_comp_mul_left (fun y=>|cosTailErrorProfile y|^n) (k:ℝ)
  rw [abs_of_pos (inv_pos.mpr (by exact_mod_cast hk)),smul_eq_mul,mul_comm] at h
  simpa only [div_eq_mul_inv] using h

theorem profile_modePower_integrable (k n : ℕ) (hk : 0<k) (hn:1<n) :
    Integrable (fun y=>|positiveProfile k y|^n) := by
  unfold positiveProfile
  simp only [abs_neg]
  exact (integrable_comp_mul_left_iff _ (R:=(k:ℝ)) (by exact_mod_cast hk.ne')).2
    (profilePower_integrable_nat n hn)

theorem resPrefixPower_integral_le (q N n : ℕ) (hq : 0<q) (hn:1<n) :
    (∫ y,|finiteResProfile (prefixModes N) (fullResWeight q) y|^n)≤
      ∫ y,|cosTailErrorProfile y|^n := by
  let S := prefixModes N
  let U := ∫ y,|cosTailErrorProfile y|^n
  have hU : 0≤U := integral_nonneg (fun _=>pow_nonneg (abs_nonneg _) _)
  have hI : ∀ k∈S,Integrable (fun y=>fullResWeight q k*|positiveProfile k y|^n) :=
    fun k hk=>(profile_modePower_integrable k n ((prefixModes_mem _ _).1 hk |>.1) hn).const_mul _
  have hF : Integrable (fun y=>|finiteResProfile S (fullResWeight q) y|^n) := by
    have h := finiteResProfile_power_integrable S (fullResWeight q)
      (fun k hk=> (prefixModes_mem _ _).1 hk |>.1) (n:ℝ) (by exact_mod_cast hn)
    simpa only [Real.rpow_natCast] using h
  have h := integral_mono hF (integrable_finsetSum S hI) (resPrefix_jensen q N n hq (by omega))
  rw [integral_finsetSum S hI] at h
  simp_rw [integral_const_mul] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ k∈S,fullResWeight q k*U := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (fullResWeight_nonneg _ _ hq)
      rw [profile_modePower_integral k n ((prefixModes_mem _ _).1 hk |>.1)]
      exact div_le_self hU (by exact_mod_cast (prefixModes_mem _ _).1 hk |>.1)
    _ = (∑ k∈S,fullResWeight q k)*U := by rw [Finset.sum_mul]
    _≤1*U := by
      apply mul_le_mul_of_nonneg_right _ hU
      have h:=prefixCoeffMass_le_one q N hq
      unfold finiteModeCoeffMass at h
      simp_rw [abs_of_nonneg (fullResWeight_nonneg _ _ hq)] at h
      exact h
    _=_ := one_mul _

theorem fullResPower_integral_le (q n : ℕ) (hq:0<q) (hn:1<n) :
    (∫ y,|fullResProfile q y|^n)≤ ∫ y,|cosTailErrorProfile y|^n :=
  le_of_tendsto (fullResPower_tendsto q n hq hn)
    (Eventually.of_forall (fun N=>resPrefixPower_integral_le q N n hq hn))

theorem actualResProfile_L4_upper (q : ℕ) (hq:0<q) :
    (∫ y,actualResProfile q y^4)≤(13/2)*(qWeightMass q)^4/(q:ℝ) := by
  have he : (fun y=>actualResProfile q y^4)=
      fun y=>(qWeightMass q)^4*|fullResProfile q ((q:ℝ)*y)|^4 := by
    funext y
    rw [actualResProfile_eq_scaled q hq,mul_pow,show |fullResProfile q ((q:ℝ)*y)|^4=(fullResProfile q ((q:ℝ)*y))^4 by
      rw [← abs_pow,abs_of_nonneg (by positivity)]]
  rw [he,integral_const_mul]
  have hscale := Measure.integral_comp_mul_left (fun y=>|fullResProfile q y|^4) (q:ℝ)
  change (qWeightMass q)^4*(∫ y, (fun y=>|fullResProfile q y|^4) ((q:ℝ)*y))≤_
  rw [hscale,abs_of_pos (inv_pos.mpr (by exact_mod_cast hq)),smul_eq_mul]
  have h := (fullResPower_integral_le q 4 hq (by decide)).trans scalarProfile_L4
  calc
    _ ≤ (qWeightMass q)^4*((q:ℝ)⁻¹*(13/2)) := by gcongr
    _ = _ := by ring

theorem actualResProfile_L3_upper (q : ℕ) (hq:0<q) :
    (∫ y,|actualResProfile q y|^3)≤(21/10)*(qWeightMass q)^3/(q:ℝ) := by
  have hW : 0<qWeightMass q := qWeightMass_pos q hq
  have he : (fun y=>|actualResProfile q y|^3)=
      fun y=>(qWeightMass q)^3*|fullResProfile q ((q:ℝ)*y)|^3 := by
    funext y
    rw [actualResProfile_eq_scaled q hq,abs_mul,abs_of_pos hW,mul_pow]
  rw [he,integral_const_mul]
  have hscale := Measure.integral_comp_mul_left (fun y=>|fullResProfile q y|^3) (q:ℝ)
  change (qWeightMass q)^3*(∫ y, (fun y=>|fullResProfile q y|^3) ((q:ℝ)*y))≤_
  rw [hscale,abs_of_pos (inv_pos.mpr (by exact_mod_cast hq)),smul_eq_mul]
  have h := (fullResPower_integral_le q 3 hq (by decide)).trans scalarProfile_L3
  calc
    _ ≤ (qWeightMass q)^3*((q:ℝ)⁻¹*(21/10)) := by gcongr
    _ = _ := by ring

#print axioms resPrefix_jensen
#print axioms fullResPower_integral_le
#print axioms actualResProfile_L3_upper
#print axioms actualResProfile_L4_upper
end NormalizedQuarticGap
