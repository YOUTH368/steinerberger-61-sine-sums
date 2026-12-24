/- SPDX-License-Identifier: MIT -/
import NormalizedQuarticM1LogWeight
import NormalizedQuarticLogIntegral
import NormalizedQuarticActualResonantLink
import NormalizedQuarticProfileLocal
import NormalizedQuarticScalarMoments
set_option warningAsError true
noncomputable section
open Filter Set Finset MeasureTheory
open scoped Topology BigOperators
namespace NormalizedQuarticGap
open SineResonance SineSquareTail Stein61Rate NormalizedQuarticBox

/-- Lower logarithm profile for the actual full denominator-one normalized
resonant mixture, using weighted logarithmic mass <11/20. -/
theorem fullResProfile_one_log_lower (y : ℝ) (hy : y≠0) :
    -Real.log |y|-3≤fullResProfile 1 y := by
  let A := -Real.log |y|-Real.eulerMascheroniConstant-Real.log (2*Real.pi)
  have hL := fullResWeight_one_log_sum_lt
  have hc : -Real.log |y|-3 ≤ A-(∑' k : ℕ,fullResWeight 1 (k+1)*Real.log ((k+1:ℕ):ℝ)) := by
    unfold A
    linarith [gamma_lt_three_fifths,log_two_pi_lt]
  have hsA := (fullResWeight_summable 1 (by decide)).mul_right A
  have hsL := fullResWeight_one_log_summable
  have hs := hsA.sub hsL
  have hm : ∀ k : ℕ,fullResWeight 1 (k+1)*A-fullResWeight 1 (k+1)*Real.log ((k+1:ℕ):ℝ)≤
      fullResWeight 1 (k+1)*positiveProfile (k+1) y := by
    intro k
    have hk : 0<((k+1:ℕ):ℝ) := by positivity
    rw [←mul_sub]
    apply mul_le_mul_of_nonneg_left _ (fullResWeight_nonneg _ _ (by decide))
    unfold positiveProfile A
    have h := actual_positive_profile_log_lower (((k+1:ℕ):ℝ)*y) (mul_ne_zero hk.ne' hy)
    rw [abs_mul,abs_of_pos hk,show 2*Real.pi*(((k+1:ℕ):ℝ)*|y|)=(2*Real.pi)*(((k+1:ℕ):ℝ)*|y|) by ring,
      Real.log_mul (by positivity : (2*Real.pi:ℝ)≠0) (mul_ne_zero hk.ne' (abs_ne_zero.mpr hy)),
      Real.log_mul hk.ne' (abs_ne_zero.mpr hy)] at h
    linarith
  have h := hs.tsum_le_tsum hm (fullResProfile_summable 1 (by decide) y hy)
  rw [Summable.tsum_sub hsA hsL,tsum_mul_right,fullResWeight_tsum 1 (by decide),one_mul] at h
  exact hc.trans h

theorem fullResProfile_even (q : ℕ) (y : ℝ) :
    fullResProfile q (-y)=fullResProfile q y := by
  unfold fullResProfile
  apply tsum_congr
  intro k
  unfold positiveProfile
  rw [show ((k+1:ℕ):ℝ)*(-y)=-(((k+1:ℕ):ℝ)*y) by ring,scalarProfile_even]

theorem fullResPower4_integrable (q : ℕ) (hq:0<q) :
    Integrable (fun y:ℝ=>fullResProfile q y^4) := by
  have hM : Measurable (fullResProfile q) := by
    unfold fullResProfile
    apply Measurable.tsum
    intro k
    unfold positiveProfile
    exact measurable_const.mul ((cosTailErrorProfile_measurable.comp (by fun_prop)).neg)
  apply (localLpEnvelope_integrable 4 (by norm_num)).mono'
  · exact (hM.pow_const _).aestronglyMeasurable
  · filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    have hpow : |fullResProfile q y|^4 ≤ localLpEnvelope 4 y := by
      apply le_of_tendsto ((prefixResProfile_tendsto q hq y hy).abs.pow 4)
      apply Eventually.of_forall
      intro N
      have h := weighted_finset_power_bound (prefixModes N) (fullResWeight q)
        (fun k=>positiveProfile k y) 4 (localLpEnvelope 4 y) (by norm_num)
        (localLpEnvelope_nonneg _ _ (by norm_num)) (fun k hk=>by
          unfold positiveProfile
          rw [abs_neg]
          exact profile_power_bound_dilated _ _ (by norm_num) hy k ((prefixModes_mem _ _).1 hk |>.1))
      rw [←finiteResProfile_eq_positive_sum] at h
      simp only [Real.rpow_ofNat] at h
      have hN := prefixCoeffMass_le_one q N hq
      have hN' := finiteModeCoeffMass_nonneg (prefixModes N) (fullResWeight q)
      have hN4 : finiteModeCoeffMass (prefixModes N) (fullResWeight q)^4≤1 := by
        simpa only [one_pow] using (pow_le_pow_left₀ hN' hN 4)
      exact h.trans (mul_le_of_le_one_left (localLpEnvelope_nonneg _ _ (by norm_num)) hN4)
    simpa only [Real.norm_eq_abs,abs_pow] using hpow

theorem fullResProfile_one_fourth_lower :
    48*Real.exp (-3) ≤ ∫ y,fullResProfile 1 y^4 := by
  let F := fun y : ℝ=>fullResProfile 1 y^4
  have hF : Integrable F := fullResPower4_integrable 1 (by decide)
  let A := Ioo (0:ℝ) (Real.exp (-3))
  have hA : A⊆Ioi (0:ℝ) := fun _ hx=>hx.1
  have hlog := shiftedLogIntegrable 3 4
  have hle : (∫ y in A,(-Real.log y-3)^4)≤∫ y in A,F y := by
    apply setIntegral_mono_on hlog hF.integrableOn measurableSet_Ioo
    intro y hy
    have hy0 : 0<y := hy.1
    have hyy := Real.log_lt_log hy0 hy.2
    rw [Real.log_exp] at hyy
    have hp := fullResProfile_one_log_lower y hy0.ne'
    rw [abs_of_pos hy0] at hp
    exact pow_le_pow_left₀ (by linarith) hp 4
  have hpos : (∫ y in A,F y)≤∫ y in Ioi (0:ℝ),F y := by
    apply setIntegral_mono_set hF.integrableOn
    · apply Eventually.of_forall
      intro y
      dsimp [F]
      positivity
    · exact Filter.Eventually.of_forall hA
  have hhalf : (∫ y,F y) = 2*(∫ y in Ioi (0:ℝ),F y) := by
    have he : (fun y=>F |y|)=F := by
      funext y
      by_cases hy : 0≤y
      · rw [abs_of_nonneg hy]
      · unfold F
        rw [abs_of_neg (lt_of_not_ge hy),fullResProfile_even]
    calc
      _ = (∫ y,F |y|) := by rw [he]
      _ = _ := integral_comp_abs
  have hh := shiftedLogIntegral 3 4
  norm_num at hh
  change (∫ y in A,(-Real.log y-3)^4) = _ at hh
  rw [hh] at hle
  rw [hhalf]
  linarith

/-- Actual unnormalized denominator-one mass M1 is strictly larger than
3/8. The logarithmic near-zero lower is integrated exactly and both half
axes are retained. -/
theorem actualResProfile_one_M1_lower :
    (3/8:ℝ)< ∫ y,actualResProfile 1 y^4 := by
  have he : (fun y=>actualResProfile 1 y^4) =
      fun y=>(qWeightMass 1)^4*(fullResProfile 1 y)^4 := by
    funext y
    rw [actualResProfile_eq_scaled 1 (by decide),Nat.cast_one,one_mul,mul_pow]
  rw [he,integral_const_mul,qWeightMass_one_exact]
  have hW : (7/11:ℝ)<2/Real.pi := by
    apply (lt_div_iff₀ Real.pi_pos).2
    linarith [pi_lt22over7]
  have hE : (4/11:ℝ)^3<Real.exp (-3) := by
    rw [Real.exp_neg,show Real.exp (3:ℝ)=Real.exp 1^3 by rw [←Real.exp_nat_mul]; norm_num,←one_div,div_pow]
    apply (div_lt_div_iff₀ (by norm_num : (0:ℝ)<(11:ℝ)^3) (by positivity)).2
    have h1 : Real.exp 1<11/4 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : (3:ℕ)≠0)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left fullResProfile_one_fourth_lower (by positivity : 0≤(2/Real.pi)^4)
  refine lt_of_lt_of_le ?_ h1
  calc
    (3/8:ℝ) < 48*(4/11:ℝ)^3*(7/11:ℝ)^4 := by norm_num
    _ < 48*Real.exp (-3)*(2/Real.pi)^4 := by gcongr
    _ = _ := by ring

#print axioms fullResProfile_one_log_lower
#print axioms fullResProfile_one_fourth_lower
#print axioms actualResProfile_one_M1_lower
end NormalizedQuarticGap
