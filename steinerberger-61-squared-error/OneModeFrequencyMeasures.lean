/- SPDX-License-Identifier: MIT -/
import OneModeFrequencySumBL
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology Interval BigOperators ENNReal
namespace SingleModeSuperquadratic
open SineSquareTail Stein61Rate Stein61 Stein61Fourier

def modeLebesgue : Measure ℝ := volume.restrict (Ioc 0 1)
def modeDensity (n m : ℕ) (p x : ℝ) : ℝ := (n:ℝ)* |cosTailError n ((m:ℝ)*x)|^p
def modeFiniteMeasure (n m : ℕ) (p : ℝ) : Measure ℝ :=
  modeLebesgue.withDensity (fun x=>ENNReal.ofReal (modeDensity n m p x))
def modeAtomMeasure (m : ℕ) (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (oneModeProfileMass p/(m:ℝ)) •
    (∑ j∈Finset.range m, Measure.dirac ((j:ℝ)/(m:ℝ)))
def modeFiniteProbability (n m : ℕ) (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/halfMass n p) • modeFiniteMeasure n m p
def modeAtomProbability (m : ℕ) (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/oneModeProfileMass p) • modeAtomMeasure m p

theorem modeDensity_integrable (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Integrable (modeDensity n m p) modeLebesgue := by
  unfold modeDensity modeLebesgue
  have h := pairTailPower_intervalIntegrable n m hn hm p (by linarith) 0 1
  exact h.1.const_mul _

theorem modeDensity_nonneg (n m : ℕ) (p x : ℝ) : 0≤modeDensity n m p x := by unfold modeDensity; positivity

theorem modeFiniteMeasure_integral (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeFiniteMeasure n m p) = (n:ℝ)*(∫ x in (0:ℝ)..1,ψ x* |cosTailError n ((m:ℝ)*x)|^p) := by
  have hf := modeDensity_integrable n m hn hm p hp
  unfold modeFiniteMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  simp_rw [ENNReal.toReal_ofReal (modeDensity_nonneg n m p _),smul_eq_mul]
  have he (x : ℝ) : modeDensity n m p x*ψ x=(n:ℝ)*(ψ x* |cosTailError n ((m:ℝ)*x)|^p) := by unfold modeDensity; ring
  simp_rw [he]
  rw [integral_const_mul,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rfl

theorem modeAtomMeasure_integral (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeAtomMeasure m p)=oneModeProfileMass p*modeAverage m ψ 0 := by
  have hC := oneModeProfileMass_pos p hp
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAtomMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_finsetSum_measure (fun _ _=>integrable_dirac (by simp))]
  simp only [integral_dirac,modeAverage,zero_add]
  ring

theorem modeFiniteMeasure_univ (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    modeFiniteMeasure n m p univ=ENNReal.ofReal (halfMass n p) := by
  rw [modeFiniteMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (modeDensity_integrable n m hn hm p hp)
      (Eventually.of_forall (modeDensity_nonneg n m p))]
  unfold modeDensity modeLebesgue
  rw [integral_const_mul,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change ENNReal.ofReal ((n:ℝ)*(∫ x in (0:ℝ)..1,pairTailPower n m p x))=_
  rw [pairTailPower_integral_unit n m hn hm p (by linarith),halfMass_eq_circle]
  rfl

theorem modeAtomMeasure_univ (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    modeAtomMeasure m p univ=ENNReal.ofReal (oneModeProfileMass p) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  unfold modeAtomMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (show 0≤oneModeProfileMass p/(m:ℝ) from div_nonneg (oneModeProfileMass_pos p hp).le hmR.le)]
  congr 1
  exact div_mul_cancel₀ _ hmR.ne'

theorem modeFiniteProbability_isProbability (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (hMass : 0<halfMass n p) : IsProbabilityMeasure (modeFiniteProbability n m p) := by
  refine ⟨?_⟩
  unfold modeFiniteProbability
  rw [Measure.smul_apply,smul_eq_mul,modeFiniteMeasure_univ n m hn hm p hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/halfMass n p),one_div_mul_cancel hMass.ne',ENNReal.ofReal_one]

theorem modeAtomProbability_isProbability (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    IsProbabilityMeasure (modeAtomProbability m p) := by
  have hC := oneModeProfileMass_pos p hp
  refine ⟨?_⟩
  unfold modeAtomProbability
  rw [Measure.smul_apply,smul_eq_mul,modeAtomMeasure_univ m hm p hp,
    ←ENNReal.ofReal_mul (by positivity : 0≤1/oneModeProfileMass p),one_div_mul_cancel hC.ne',ENNReal.ofReal_one]

theorem modeMeasure_test_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeFiniteMeasure n m p)-(∫ x,ψ x ∂modeAtomMeasure m p)=freqTest n m p ψ := by
  rw [modeFiniteMeasure_integral n m hn hm p hp ψ,modeAtomMeasure_integral m hm p hp ψ]
  rfl

theorem modeProbability_test_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p)
    (hMass : 0<halfMass n p) (ψ : ℝ→ℝ) :
    (∫ x,ψ x ∂modeFiniteProbability n m p)-(∫ x,ψ x ∂modeAtomProbability m p)=freqNormalTest n m p ψ := by
  have hC := oneModeProfileMass_pos p hp
  unfold modeFiniteProbability modeAtomProbability freqNormalTest
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤1/halfMass n p),
    ENNReal.toReal_ofReal (by positivity : 0≤1/oneModeProfileMass p),smul_eq_mul,smul_eq_mul,
    modeFiniteMeasure_integral n m hn hm p hp ψ,modeAtomMeasure_integral m hm p hp ψ]
  field_simp

/-- Generic periodic bounded-Lipschitz expectation distance, max budget. -/
def measureMaxBL (μ ν : Measure ℝ) : ℝ := sSup
  {v|∃ ψ : ℝ→ℝ, Continuous ψ ∧ Function.Periodic ψ 1 ∧ (∀ x, |ψ x|≤1) ∧
    (∀ x y, |ψ x-ψ y|≤|x-y|) ∧ v=|(∫ x,ψ x ∂μ)-(∫ x,ψ x ∂ν)|}
/-- Generic periodic bounded-Lipschitz expectation distance, sum budget. -/
def measureSumBL (μ ν : Measure ℝ) : ℝ := sSup
  {v|∃ (ψ : ℝ→ℝ) (G L : ℝ), Continuous ψ ∧ Function.Periodic ψ 1 ∧ 0≤G ∧ 0≤L ∧ G+L≤1 ∧
    (∀ x, |ψ x|≤G) ∧ (∀ x y, |ψ x-ψ y|≤L*|x-y|) ∧ v=|(∫ x,ψ x ∂μ)-(∫ x,ψ x ∂ν)|}

theorem modeMeasureMaxBL_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    measureMaxBL (modeFiniteMeasure n m p) (modeAtomMeasure m p)=freqMaxBL n m p := by
  unfold measureMaxBL freqMaxBL freqMaxBLValues
  simp_rw [modeMeasure_test_eq n m hn hm p hp]

theorem modeMeasureSumBL_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    measureSumBL (modeFiniteMeasure n m p) (modeAtomMeasure m p)=freqSumBL n m p := by
  unfold measureSumBL freqSumBL freqSumBLValues
  simp_rw [modeMeasure_test_eq n m hn hm p hp]

theorem modeProbabilityMaxBL_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) (hMass : 0<halfMass n p) :
    measureMaxBL (modeFiniteProbability n m p) (modeAtomProbability m p)=freqNormalMaxBL n m p := by
  unfold measureMaxBL freqNormalMaxBL freqNormalMaxBLValues
  simp_rw [modeProbability_test_eq n m hn hm p hp hMass]

theorem modeProbabilitySumBL_eq (n m : ℕ) (hn : 2≤n) (hm : 0<m) (p : ℝ) (hp : 2<p) (hMass : 0<halfMass n p) :
    measureSumBL (modeFiniteProbability n m p) (modeAtomProbability m p)=freqNormalSumBL n m p := by
  unfold measureSumBL freqNormalSumBL freqNormalSumBLValues
  simp_rw [modeProbability_test_eq n m hn hm p hp hMass]

theorem genuine_modeMeasureMaxBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureMaxBL (modeFiniteMeasure n m p) (modeAtomMeasure m p)) atTop
      (𝓝 (oneModeProfileMass p/2+(∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))) := by
  apply (freqMaxBL_tendsto m hm p hp).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [modeMeasureMaxBL_eq n m hn hm p hp]

theorem genuine_modeMeasureSumBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureSumBL (modeFiniteMeasure n m p) (modeAtomMeasure m p)) atTop
      (𝓝 (max (oneModeProfileMass p/2) ((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ)))) := by
  apply (freqSumBL_tendsto m hm p hp).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [modeMeasureSumBL_eq n m hn hm p hp]

theorem genuine_modeProbabilityMaxBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureMaxBL (modeFiniteProbability n m p) (modeAtomProbability m p)) atTop
      (𝓝 (((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))/oneModeProfileMass p)) := by
  apply (freqNormalMaxBL_tendsto m hm p hp).congr'
  filter_upwards [(tendsto_order.1 (oneModeHalfMass_tendsto p hp)).1 0 (oneModeProfileMass_pos p hp),eventually_ge_atTop (2:ℕ)] with n hn h2
  rw [modeProbabilityMaxBL_eq n m h2 hm p hp hn]

theorem genuine_modeProbabilitySumBL_tendsto (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    Tendsto (fun n : ℕ=>(n:ℝ)*measureSumBL (modeFiniteProbability n m p) (modeAtomProbability m p)) atTop
      (𝓝 (((∫ y,|y| * |cosTailErrorProfile y|^p)/(m:ℝ))/oneModeProfileMass p)) := by
  apply (freqNormalSumBL_tendsto m hm p hp).congr'
  filter_upwards [(tendsto_order.1 (oneModeHalfMass_tendsto p hp)).1 0 (oneModeProfileMass_pos p hp),eventually_ge_atTop (2:ℕ)] with n hn h2
  rw [modeProbabilitySumBL_eq n m h2 hm p hp hn]

theorem modeProbability_eventually (m : ℕ) (hm : 0<m) (p : ℝ) (hp : 2<p) :
    IsProbabilityMeasure (modeAtomProbability m p) ∧
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (modeFiniteProbability n m p) := by
  refine ⟨modeAtomProbability_isProbability m hm p hp,?_⟩
  filter_upwards [(tendsto_order.1 (oneModeHalfMass_tendsto p hp)).1 0 (oneModeProfileMass_pos p hp),eventually_ge_atTop (2:ℕ)] with n hn h2
  exact modeFiniteProbability_isProbability n m h2 hm p hp hn

#print axioms genuine_modeMeasureMaxBL_tendsto
#print axioms genuine_modeMeasureSumBL_tendsto
#print axioms genuine_modeProbabilityMaxBL_tendsto
#print axioms genuine_modeProbabilitySumBL_tendsto
#print axioms modeProbability_eventually
end SingleModeSuperquadratic
