/- SPDX-License-Identifier: MIT -/
import CriticalFrequencyLimits
import OneModeFrequencyMeasures
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval BigOperators ENNReal
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier
theorem oneModeProfileMass_pos_gt_one (p : ℝ) (hp : 1<p) : 0<oneModeProfileMass p := by
  obtain ⟨y,hy,hyP⟩ : ∃ y : ℝ,y≠0 ∧ cosTailErrorProfile y≠0 := by
    by_contra! h
    have hd := actualProfile_hasDerivAt 1 one_ne_zero
    have he : cosTailErrorProfile =ᶠ[𝓝 (1:ℝ)] fun _=>0 := by
      filter_upwards [isOpen_ne.eventually_mem (show (1:ℝ)≠0 by norm_num)] with z hz
      exact h z hz
    have hz := hd.congr_of_eventuallyEq he.symm
    have hzero := hz.unique (hasDerivAt_const (1:ℝ) (0:ℝ))
    norm_num [Real.cos_two_pi] at hzero
  unfold oneModeProfileMass
  rw [integral_pos_iff_support_of_nonneg (fun _=>Real.rpow_nonneg (abs_nonneg _) _) (profile_power_integrable p (by linarith))]
  apply Measure.measure_pos_of_mem_nhds volume (x:=y)
  have hc : ContinuousAt (fun z=>|cosTailErrorProfile z|^p) y := by
    unfold ContinuousAt
    exact (Real.continuousAt_rpow_const (|cosTailErrorProfile y|) p (Or.inr (by linarith))).tendsto.comp
      ((actualProfile_hasDerivAt y hy).continuousAt.abs).tendsto
  have hpos : 0< |cosTailErrorProfile y|^p := Real.rpow_pos_of_pos (abs_pos.mpr hyP) _
  filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with z hz
  exact ne_of_gt hz

theorem modeDensity_integrable_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    Integrable (modeDensity n m p) modeLebesgue := by
  unfold modeDensity modeLebesgue
  have h := pairTailPower_intervalIntegrable n m hn hm p (by linarith) 0 1
  exact h.1.const_mul _

theorem modeFiniteMeasure_integral_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeFiniteMeasure n m p) = (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x* |cosTailError n ((m:ℝ)*x)|^p) := by
  have hf := modeDensity_integrable_gt_one n m hn hm p hp
  unfold modeFiniteMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  simp_rw [ENNReal.toReal_ofReal (modeDensity_nonneg n m p _),smul_eq_mul]
  have he (x : ℝ) : modeDensity n m p x*ψ x=(n:ℝ)*(ψ x* |cosTailError n ((m:ℝ)*x)|^p) := by unfold modeDensity; ring
  simp_rw [he]
  rw [integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rfl

theorem modeAtomMeasure_integral_gt_one (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeAtomMeasure m p)=oneModeProfileMass p*modeAverage m ψ 0 := by
  have hC := oneModeProfileMass_pos_gt_one p hp
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAtomMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_finsetSum_measure (fun _ _=>integrable_dirac (by simp))]
  simp only [integral_dirac,modeAverage,zero_add]
  ring

theorem modeFiniteMeasure_univ_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    modeFiniteMeasure n m p univ=ENNReal.ofReal (halfMass n p) := by
  rw [modeFiniteMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (modeDensity_integrable_gt_one n m hn hm p hp)
      (Eventually.of_forall (modeDensity_nonneg n m p))]
  unfold modeDensity modeLebesgue
  rw [integral_const_mul,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change ENNReal.ofReal ((n:ℝ)*(∫ x in (0:ℝ)..1,pairTailPower n m p x))=_
  rw [pairTailPower_integral_unit n m hn hm p (by linarith),halfMass_eq_circle]
  rfl

theorem modeAtomMeasure_univ_gt_one (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    modeAtomMeasure m p univ=ENNReal.ofReal (oneModeProfileMass p) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAtomMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (show 0≤oneModeProfileMass p/(m:ℝ) from div_nonneg (oneModeProfileMass_pos_gt_one p hp).le hmR.le)]
  congr 1
  exact div_mul_cancel₀ _ hmR.ne'

theorem modeFiniteProbability_isProbability_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (hMass : 0<halfMass n p) : IsProbabilityMeasure (modeFiniteProbability n m p) := by
  refine ⟨?_⟩
  unfold modeFiniteProbability
  rw [Measure.smul_apply,smul_eq_mul,modeFiniteMeasure_univ_gt_one n m hn hm p hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/halfMass n p),one_div_mul_cancel hMass.ne',ENNReal.ofReal_one]

theorem modeAtomProbability_isProbability_gt_one (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    IsProbabilityMeasure (modeAtomProbability m p) := by
  have hC := oneModeProfileMass_pos_gt_one p hp
  refine ⟨?_⟩
  unfold modeAtomProbability
  rw [Measure.smul_apply,smul_eq_mul,modeAtomMeasure_univ_gt_one m hm p hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/oneModeProfileMass p),one_div_mul_cancel hC.ne',ENNReal.ofReal_one]

theorem modeMeasure_test_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeFiniteMeasure n m p)-(∫ x,ψ x ∂modeAtomMeasure m p)=freqTest n m p ψ := by
  rw [modeFiniteMeasure_integral_gt_one n m hn hm p hp ψ,modeAtomMeasure_integral_gt_one m hm p hp ψ]
  rfl

theorem modeProbability_test_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p)
    (hMass : 0<halfMass n p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeFiniteProbability n m p)-(∫ x,ψ x ∂modeAtomProbability m p)=freqNormalTest n m p ψ := by
  have hC := oneModeProfileMass_pos_gt_one p hp
  unfold modeFiniteProbability modeAtomProbability freqNormalTest
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤1/halfMass n p),
    ENNReal.toReal_ofReal (by positivity : 0≤1/oneModeProfileMass p),smul_eq_mul,smul_eq_mul,
    modeFiniteMeasure_integral_gt_one n m hn hm p hp ψ,modeAtomMeasure_integral_gt_one m hm p hp ψ]
  field_simp

theorem modeMeasureMaxBL_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    measureMaxBL (modeFiniteMeasure n m p) (modeAtomMeasure m p)=freqMaxBL n m p := by
  unfold measureMaxBL freqMaxBL freqMaxBLValues
  simp_rw [modeMeasure_test_eq_gt_one n m hn hm p hp]

theorem modeMeasureSumBL_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) :
    measureSumBL (modeFiniteMeasure n m p) (modeAtomMeasure m p)=freqSumBL n m p := by
  unfold measureSumBL freqSumBL freqSumBLValues
  simp_rw [modeMeasure_test_eq_gt_one n m hn hm p hp]

theorem modeProbabilityMaxBL_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) (hMass : 0<halfMass n p) :
    measureMaxBL (modeFiniteProbability n m p) (modeAtomProbability m p)=freqNormalMaxBL n m p := by
  unfold measureMaxBL freqNormalMaxBL freqNormalMaxBLValues
  simp_rw [modeProbability_test_eq_gt_one n m hn hm p hp hMass]

theorem modeProbabilitySumBL_eq_gt_one (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 1<p) (hMass : 0<halfMass n p) :
    measureSumBL (modeFiniteProbability n m p) (modeAtomProbability m p)=freqNormalSumBL n m p := by
  unfold measureSumBL freqNormalSumBL freqNormalSumBLValues
  simp_rw [modeProbability_test_eq_gt_one n m hn hm p hp hMass]


/-- True square-tail finite measures and their actual probability laws
have the following four exact critical periodic BL coefficients
for arbitrary fixed positive integer frequency. -/
theorem genuine_criticalModeMeasureMaxBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureMaxBL (modeFiniteMeasure n m 2) (modeAtomMeasure m 2)/Real.log (n:ℝ)) atTop
      (𝓝 ((1/(2*Real.pi)^2)/(m:ℝ))) := by
  apply (criticalFreqMaxBL_tendsto m hm).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [modeMeasureMaxBL_eq_gt_one n m hn hm 2 (by norm_num)]
theorem genuine_criticalModeMeasureSumBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureSumBL (modeFiniteMeasure n m 2) (modeAtomMeasure m 2)/Real.log (n:ℝ)) atTop
      (𝓝 ((1/(2*Real.pi)^2)/(m:ℝ))) := by
  apply (criticalFreqSumBL_tendsto m hm).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [modeMeasureSumBL_eq_gt_one n m hn hm 2 (by norm_num)]
theorem genuine_criticalModeProbabilityMaxBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureMaxBL (modeFiniteProbability n m 2) (modeAtomProbability m 2)/Real.log (n:ℝ)) atTop
      (𝓝 ((2/(2*Real.pi)^2)/(m:ℝ))) := by
  apply (criticalFreqNormalMaxBL_tendsto m hm).congr'
  filter_upwards [(tendsto_order.1 criticalHalfMass_tendsto).1 0 (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (2:ℕ)] with n hn h2
  rw [modeProbabilityMaxBL_eq_gt_one n m h2 hm 2 (by norm_num) hn]
theorem genuine_criticalModeProbabilitySumBL_tendsto (m : ℕ) (hm : 0<m) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureSumBL (modeFiniteProbability n m 2) (modeAtomProbability m 2)/Real.log (n:ℝ)) atTop
      (𝓝 ((2/(2*Real.pi)^2)/(m:ℝ))) := by
  apply (criticalFreqNormalSumBL_tendsto m hm).congr'
  filter_upwards [(tendsto_order.1 criticalHalfMass_tendsto).1 0 (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (2:ℕ)] with n hn h2
  rw [modeProbabilitySumBL_eq_gt_one n m h2 hm 2 (by norm_num) hn]

theorem genuine_critical_probabilities_eventual (m : ℕ) (hm : 0<m) :
    IsProbabilityMeasure (modeAtomProbability m 2) ∧
      ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (modeFiniteProbability n m 2) := by
  refine ⟨modeAtomProbability_isProbability_gt_one m hm 2 (by norm_num),?_⟩
  filter_upwards [(tendsto_order.1 criticalHalfMass_tendsto).1 0 (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop (2:ℕ)] with n hn h2
  exact modeFiniteProbability_isProbability_gt_one n m h2 hm 2 (by norm_num) hn

#print axioms genuine_criticalModeMeasureMaxBL_tendsto
#print axioms genuine_criticalModeMeasureSumBL_tendsto
#print axioms genuine_criticalModeProbabilityMaxBL_tendsto
#print axioms genuine_criticalModeProbabilitySumBL_tendsto
#print axioms genuine_critical_probabilities_eventual
end SingleModeSuperquadratic
